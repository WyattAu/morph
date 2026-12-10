//! The C ABI over the store (ADR-043, the reference lowering's first slice).
//!
//! The five reference operations the compiled pipeline will call, over the
//! process's store ([`crate::store::Store`]):
//!
//! * `morph_ref_create(size) -> id` -- allocates a block, returning its id
//!   (`-1` for a negative size);
//! * `morph_ref_load(id, offset) -> value` -- the byte at the offset,
//!   zero-extended, or `-1` when the access is refused;
//! * `morph_ref_store(id, offset, value) -> status` -- writes the low byte,
//!   `0` on success and `1` on refusal;
//! * `morph_ref_free(id) -> status` -- frees the block, `0`/`1`;
//! * `morph_ref_cast(id, cap) -> status` -- attenuates the rights to one
//!   capability (`0` = `iso`, `1` = `val`, `2` = `ref`), `0`/`1`.
//!
//! Refusals are values, not crashes: the Lean store's `Option` outcomes are
//! the model, and a `-1`/`1` return is exactly a `none` there. The store is
//! global behind a mutex for the first slice (ADR-043 §2); the concurrency
//! refinement is where that choice is revisited.

use std::sync::{Mutex, OnceLock};

use crate::store::{BlockId, Capability, MemByte, Store};

/// The process's store, created on first use.
fn store() -> &'static Mutex<Store> {
    static STORE: OnceLock<Mutex<Store>> = OnceLock::new();
    STORE.get_or_init(|| Mutex::new(Store::new()))
}

/// Creates a block of `size` bytes and returns its id, or `-1` for a
/// negative size.
#[no_mangle]
pub extern "C" fn morph_ref_create(size: i64) -> i64 {
    if size < 0 {
        return -1;
    }
    let mut s = store().lock().unwrap();
    s.allocate(size as usize, 1).0 as i64
}

/// Loads the byte at `offset` zero-extended, or `-1` when the block is
/// missing, freed, out of bounds, or lacks the read right.
#[no_mangle]
pub extern "C" fn morph_ref_load(id: i64, offset: i64) -> i64 {
    if id < 0 || offset < 0 {
        return -1;
    }
    let s = store().lock().unwrap();
    match s.read_byte(BlockId(id as usize), offset as usize) {
        Some(b) => b.to_u8() as i64,
        None => -1,
    }
}

/// Writes the low byte of `value` at `offset`: `0` on success, `1` when the
/// block is missing, freed, out of bounds, or lacks the exclusive right.
#[no_mangle]
pub extern "C" fn morph_ref_store(id: i64, offset: i64, value: i64) -> i32 {
    if id < 0 || offset < 0 {
        return 1;
    }
    let mut s = store().lock().unwrap();
    let byte = MemByte::Value(value as u8);
    if s.write_byte(BlockId(id as usize), offset as usize, byte) {
        0
    } else {
        1
    }
}

/// Frees the block: `0` on success, `1` when no block has the id.
#[no_mangle]
pub extern "C" fn morph_ref_free(id: i64) -> i32 {
    if id < 0 {
        return 1;
    }
    let mut s = store().lock().unwrap();
    let bid = BlockId(id as usize);
    if s.get(bid).is_some() {
        s.free(bid);
        0
    } else {
        1
    }
}

/// Attenuates the block's rights to one capability (`0` = `iso`, `1` =
/// `val`, `2` = `ref`): `0` on success, `1` when the block is missing or
/// does not already hold the capability (a cast never escalates).
#[no_mangle]
pub extern "C" fn morph_ref_cast(id: i64, cap: i32) -> i32 {
    if id < 0 {
        return 1;
    }
    let capability = match cap {
        0 => Capability::Iso,
        1 => Capability::Val,
        2 => Capability::Ref,
        _ => return 1,
    };
    let mut s = store().lock().unwrap();
    if s.cast(BlockId(id as usize), capability) {
        0
    } else {
        1
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn create_store_load_roundtrip() {
        let id = morph_ref_create(4);
        assert!(id >= 0);
        assert_eq!(morph_ref_store(id, 1, 7), 0);
        assert_eq!(morph_ref_load(id, 1), 7);
        // uninitialized reads are 0 through the model's to_u8
        assert_eq!(morph_ref_load(id, 0), 0);
        assert_eq!(morph_ref_free(id), 0);
    }

    #[test]
    fn create_with_negative_size_is_refused() {
        assert_eq!(morph_ref_create(-1), -1);
    }

    #[test]
    fn out_of_bounds_is_refused() {
        let id = morph_ref_create(1);
        assert_eq!(morph_ref_load(id, 1), -1);
        assert_eq!(morph_ref_store(id, 1, 3), 1);
        morph_ref_free(id);
    }

    #[test]
    fn read_after_free_is_refused() {
        let id = morph_ref_create(2);
        assert_eq!(morph_ref_store(id, 0, 9), 0);
        assert_eq!(morph_ref_free(id), 0);
        assert_eq!(morph_ref_load(id, 0), -1);
        assert_eq!(morph_ref_store(id, 0, 1), 1);
    }

    #[test]
    fn free_of_a_missing_id_is_refused() {
        assert_eq!(morph_ref_free(-1), 1);
        assert_eq!(morph_ref_free(1 << 40), 1);
    }

    #[test]
    fn cast_attenuates_and_refuses_escalation() {
        let id = morph_ref_create(1);
        assert_eq!(morph_ref_cast(id, 1), 0); // to shared read
        assert_eq!(morph_ref_store(id, 0, 1), 1); // no exclusive right
        assert_eq!(morph_ref_cast(id, 0), 1); // cannot re-acquire iso
        assert_eq!(morph_ref_cast(id, 9), 1); // unknown capability
        morph_ref_free(id);
    }
}
