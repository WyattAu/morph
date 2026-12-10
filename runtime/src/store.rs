//! The store: blocks with rights, the Rust mirror of `Morph.Memory`.
//!
//! The Lean store ([`crate`]'s counterpart `Morph.Memory`) is the authority of
//! the verified model: a list of blocks, each carrying an id, a size, its
//! bytes, an allocation state, an alignment, and the list of access rights
//! held on it (ADR-042). This module is the runtime's representation of the
//! same object, with the same accessor discipline:
//!
//! * a read needs the block allocated, the read right (shared `Val` or
//!   exclusive `Iso`), and an in-bounds offset;
//! * a write needs the exclusive right (`Iso`);
//! * freeing scrubs the bytes and marks the block freed;
//! * a capability cast only ever attenuates the rights.
//!
//! The bytes are the model's three-state [`MemByte`], so the runtime can tell
//! an uninitialized read from an initialized one, as the model does.

/// A block identifier: the store's allocation cursor mints them in order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub usize);

/// A memory byte: the model's three-state byte.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MemByte {
    /// An initialized byte.
    Value(u8),
    /// Uninitialized memory (read before write).
    Undef,
    /// Poisoned by an undefined operation.
    Poison,
}

impl MemByte {
    /// The byte's numeric value, `0` for [`MemByte::Undef`] and
    /// [`MemByte::Poison`] (the model's `toUInt8`).
    pub fn to_u8(self) -> u8 {
        match self {
            MemByte::Value(v) => v,
            MemByte::Undef | MemByte::Poison => 0,
        }
    }
}

/// An access right on a block (ADR-042): `Iso` is exclusive, `Val` shared
/// read, `Ref` the reference itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Capability {
    /// Exclusive access: read and write.
    Iso,
    /// Shared access: read only.
    Val,
    /// The reference right.
    Ref,
}

/// A block's allocation state (use-after-free is a state, not a crash).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlockState {
    /// Live and accessible.
    Allocated,
    /// Freed: unreadable and unwritable, its bytes scrubbed.
    Freed,
}

/// One memory block: the model's `Block`.
#[derive(Debug, Clone)]
pub struct Block {
    /// The block's id (unique in a store).
    pub id: BlockId,
    /// The block's size in bytes.
    pub size: usize,
    /// The block's contents, one [`MemByte`] per byte.
    pub bytes: Vec<MemByte>,
    /// The allocation state.
    pub state: BlockState,
    /// The alignment the block was allocated with.
    pub alignment: usize,
    /// The rights held on the block (ADR-042).
    pub rights: Vec<Capability>,
}

impl Block {
    /// Creates a live block with the allocating actor's full rights
    /// (`Iso`, `Val`, `Ref`) and uninitialized bytes.
    pub fn new(id: BlockId, size: usize, alignment: usize) -> Self {
        Block {
            id,
            size,
            bytes: vec![MemByte::Undef; size],
            state: BlockState::Allocated,
            alignment,
            rights: vec![Capability::Iso, Capability::Val, Capability::Ref],
        }
    }

    /// Whether the block is live.
    pub fn is_allocated(&self) -> bool {
        self.state == BlockState::Allocated
    }

    /// Whether the block is freed.
    pub fn is_freed(&self) -> bool {
        self.state == BlockState::Freed
    }

    /// Whether the read right is held (shared or exclusive).
    pub fn can_read(&self) -> bool {
        self.rights.contains(&Capability::Val) || self.rights.contains(&Capability::Iso)
    }

    /// Whether the write right is held (exclusive only).
    pub fn can_write(&self) -> bool {
        self.rights.contains(&Capability::Iso)
    }

    /// Whether `offset` is inside the block.
    pub fn in_bounds(&self, offset: usize) -> bool {
        offset < self.size
    }

    /// Reads one byte, ignoring rights (the raw accessor; [`Store::read_byte`]
    /// is the checked one).
    pub fn read(&self, offset: usize) -> MemByte {
        if self.in_bounds(offset) {
            self.bytes[offset]
        } else {
            MemByte::Poison
        }
    }

    /// Writes one byte, ignoring rights (the raw accessor; [`Store::write_byte`]
    /// is the checked one).
    pub fn write(&mut self, offset: usize, byte: MemByte) {
        if self.in_bounds(offset) {
            self.bytes[offset] = byte;
        }
    }

    /// Marks the block freed and scrubs its bytes to [`MemByte::Undef`].
    pub fn free(&mut self) {
        self.state = BlockState::Freed;
        for b in &mut self.bytes {
            *b = MemByte::Undef;
        }
    }

    /// Whether the block's backing is intact: its byte vector is exactly
    /// `size` long.
    pub fn backed(&self) -> bool {
        self.bytes.len() == self.size
    }

    /// Whether no defined byte lingers in a freed block.
    pub fn scrubbed(&self) -> bool {
        !self.is_freed() || self.bytes.iter().all(|b| matches!(b, MemByte::Undef))
    }
}

/// The global store: blocks addressed by id, with a minting cursor.
#[derive(Debug, Clone, Default)]
pub struct Store {
    blocks: Vec<(BlockId, Block)>,
    next_block_id: usize,
}

impl Store {
    /// Creates an empty store with its cursor at zero.
    pub fn new() -> Self {
        Store {
            blocks: Vec::new(),
            next_block_id: 0,
        }
    }

    /// The allocation cursor: the id the next [`Store::allocate`] mints.
    pub fn next_block_id(&self) -> usize {
        self.next_block_id
    }

    /// The live block list (ids unique by construction).
    pub fn blocks(&self) -> &[(BlockId, Block)] {
        &self.blocks
    }

    /// Looks a block up by id (the model's `getBlock?`; ids are unique, so
    /// the first-match order of the Lean list is irrelevant).
    pub fn get(&self, id: BlockId) -> Option<&Block> {
        self.blocks.iter().find(|(bid, _)| *bid == id).map(|(_, b)| b)
    }

    /// Mutable lookup (the accessors below are the checked interface).
    fn get_mut(&mut self, id: BlockId) -> Option<&mut Block> {
        self.blocks
            .iter_mut()
            .find(|(bid, _)| *bid == id)
            .map(|(_, b)| b)
    }

    /// Allocates a block of `size` bytes with `alignment`, returning its id.
    pub fn allocate(&mut self, size: usize, alignment: usize) -> BlockId {
        let id = BlockId(self.next_block_id);
        self.next_block_id += 1;
        self.blocks.push((id, Block::new(id, size, alignment)));
        id
    }

    /// Frees a block: scrubs it and marks it freed. A missing id is a no-op.
    pub fn free(&mut self, id: BlockId) {
        if let Some(b) = self.get_mut(id) {
            b.free();
        }
    }

    /// Reads one byte under the access discipline: `Some` only when the block
    /// exists, is allocated, carries the read right, and `offset` is inside.
    pub fn read_byte(&self, id: BlockId, offset: usize) -> Option<MemByte> {
        let b = self.get(id)?;
        if b.is_allocated() && b.can_read() && b.in_bounds(offset) {
            Some(b.read(offset))
        } else {
            None
        }
    }

    /// Writes one byte under the access discipline: returns `true` only when
    /// the block exists, is allocated, carries the exclusive right, and
    /// `offset` is inside (otherwise the store is unchanged).
    pub fn write_byte(&mut self, id: BlockId, offset: usize, byte: MemByte) -> bool {
        match self.get_mut(id) {
            Some(b) if b.is_allocated() && b.can_write() && b.in_bounds(offset) => {
                b.write(offset, byte);
                true
            }
            _ => false,
        }
    }

    /// Attenuates a block's rights to `cap` alone (ADR-042: a cast never
    /// escalates). Returns `false` (and changes nothing) when the block is
    /// missing or does not already hold `cap`.
    pub fn cast(&mut self, id: BlockId, cap: Capability) -> bool {
        match self.get_mut(id) {
            Some(b) if b.rights.contains(&cap) => {
                b.rights = vec![cap];
                true
            }
            _ => false,
        }
    }

    /// The store's safety invariant (the model's `HeapSafe`): every block is
    /// backed, freed blocks are scrubbed, and every id is below the cursor.
    pub fn heap_safe(&self) -> bool {
        self.blocks
            .iter()
            .all(|(id, b)| b.backed() && b.scrubbed() && id.0 < self.next_block_id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allocate_mints_increasing_ids_with_full_rights() {
        let mut s = Store::new();
        let a = s.allocate(4, 1);
        let b = s.allocate(1, 1);
        assert_eq!(a, BlockId(0));
        assert_eq!(b, BlockId(1));
        assert_eq!(s.next_block_id(), 2);
        let blk = s.get(a).unwrap();
        assert!(blk.can_read() && blk.can_write());
        assert!(blk.is_allocated());
        assert_eq!(blk.bytes, vec![MemByte::Undef; 4]);
    }

    #[test]
    fn write_then_read_roundtrips() {
        let mut s = Store::new();
        let a = s.allocate(1, 1);
        assert!(s.write_byte(a, 0, MemByte::Value(7)));
        assert_eq!(s.read_byte(a, 0), Some(MemByte::Value(7)));
    }

    #[test]
    fn out_of_bounds_access_is_refused() {
        let mut s = Store::new();
        let a = s.allocate(1, 1);
        assert_eq!(s.read_byte(a, 1), None);
        assert!(!s.write_byte(a, 1, MemByte::Value(1)));
    }

    #[test]
    fn read_after_free_is_none_and_write_is_a_noop() {
        let mut s = Store::new();
        let a = s.allocate(2, 1);
        assert!(s.write_byte(a, 0, MemByte::Value(9)));
        s.free(a);
        assert_eq!(s.read_byte(a, 0), None);
        assert!(!s.write_byte(a, 0, MemByte::Value(1)));
        let blk = s.get(a).unwrap();
        assert!(blk.is_freed());
        // the scrub: no defined byte lingers
        assert!(blk.bytes.iter().all(|b| *b == MemByte::Undef));
    }

    #[test]
    fn free_of_a_missing_id_is_a_noop() {
        let mut s = Store::new();
        s.free(BlockId(42));
        assert_eq!(s.next_block_id(), 0);
    }

    #[test]
    fn cast_attenuates_never_escalates() {
        let mut s = Store::new();
        let a = s.allocate(1, 1);
        assert!(s.cast(a, Capability::Val));
        let blk = s.get(a).unwrap();
        assert!(blk.can_read());
        assert!(!blk.can_write());
        // the exclusive right is gone: a cast to it is refused
        assert!(!s.cast(a, Capability::Iso));
        assert_eq!(s.get(a).unwrap().rights, vec![Capability::Val]);
        // and a write is now refused
        assert!(!s.write_byte(a, 0, MemByte::Value(1)));
    }

    #[test]
    fn cast_of_a_missing_block_is_refused() {
        let mut s = Store::new();
        assert!(!s.cast(BlockId(0), Capability::Val));
    }

    #[test]
    fn heap_safe_survives_the_operations() {
        let mut s = Store::new();
        assert!(s.heap_safe());
        let a = s.allocate(3, 1);
        assert!(s.heap_safe());
        assert!(s.write_byte(a, 1, MemByte::Value(5)));
        assert!(s.heap_safe());
        s.free(a);
        assert!(s.heap_safe());
        let b = s.allocate(1, 1);
        assert!(s.heap_safe());
        s.free(b);
        assert!(s.heap_safe());
    }
}
