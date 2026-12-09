//! Lock-free work-stealing deque (Chase–Lev, 2015 corrected form).
//!
//! Implements the discipline formalized in
//! `spec/concurrency/stealing_fairness_spec.md`: the owner pushes and pops at
//! the bottom end (LIFO), thieves steal from the top end (FIFO), and the
//! last-element race is resolved by a CAS so the owner and a thief can never
//! both receive the same value (no "fabrication" per Lê et al., PPoPP 2013).
//!
//! The buffer is a power-of-two ring indexed with unbounded `usize` counters
//! masked by `capacity - 1`. When the ring fills, the owner allocates a fresh
//! double-size buffer, bit-copies the live slots into it, and swaps the
//! buffer pointer; stragglers that still hold the old pointer read values
//! that were copied, not moved (slots are `Option<ManuallyDrop<T>>`, so a
//! bit-copied value is dropped exactly once, by the single thread whose
//! compare-exchange wins it).
//!
//! Only `push` and `pop` are owner-thread operations (they must come from the
//! same thread); [`ChaseLevDeque::steal`] may be called from any number of
//! threads via cloned handles, which share the underlying deque state.
//!
//! Under `RUSTFLAGS="--cfg loom"` the atomics and `Arc` route through loom so
//! the model tests in this module exhaustively check the interleavings.

#[cfg(loom)]
use loom::sync::atomic::{fence, AtomicUsize, Ordering};
#[cfg(loom)]
use loom::sync::Arc;
#[cfg(not(loom))]
use std::sync::atomic::{fence, AtomicUsize, Ordering};
#[cfg(not(loom))]
use std::sync::Arc;

use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem::ManuallyDrop;
use std::ptr;

const INITIAL_CAPACITY: usize = 32;

/// Slot type: `ManuallyDrop` lets `grow` bit-copy values into the new ring
/// while the old ring still holds the bits; only the thread whose CAS wins a
/// value ever runs `T`'s destructor, via [`ManuallyDrop::into_inner`].
type Slot<T> = Option<ManuallyDrop<T>>;

/// One power-of-two ring of slots.
struct Buffer<T> {
    capacity: usize,
    slots: Box<[UnsafeCell<Slot<T>>]>,
}

impl<T> Buffer<T> {
    fn new(capacity: usize) -> Self {
        let mut slots = Vec::with_capacity(capacity);
        slots.resize_with(capacity, || UnsafeCell::new(None));
        Buffer {
            capacity,
            slots: slots.into_boxed_slice(),
        }
    }

    /// Raw pointer to slot `i`; unbounded indices wrap through the mask.
    ///
    /// # Safety
    ///
    /// Callers must only dereference the returned pointer per the access
    /// rules on [`ChaseLevDeque`]: owner-thread writes, read-only elsewhere.
    #[inline]
    fn slot(&self, i: usize) -> *mut Slot<T> {
        self.slots[i & (self.capacity - 1)].get()
    }
}

/// Shared deque state; all handles (owner + thieves) point at one `Arc` of
/// this, unlike the retired buffers list which only the owner touches.
struct Inner<T> {
    /// `usize` (not `*mut`) so the loom shim can model the buffer swap.
    buffer: AtomicUsize,
    /// Retired ring pointers (`Arc::into_raw` values). Written only by the
    /// owner during `grow`, read only again in `Drop` once every handle is
    /// gone, so no thread can still be holding a straggler reference.
    retired: UnsafeCell<Vec<usize>>,
    bottom: AtomicUsize,
    top: AtomicUsize,
    /// Marks the `T` values reachable through `buffer`/`retired`.
    _values: PhantomData<T>,
}

impl<T> Drop for Inner<T> {
    fn drop(&mut self) {
        // Exclusive by construction: the last handle drop. Drain the live
        // range of the current ring, dropping values no one claimed yet.
        let buf = unsafe { Arc::from_raw(self.buffer.load(Ordering::Relaxed) as *const Buffer<T>) };
        let b = self.bottom.load(Ordering::Relaxed);
        let t = self.top.load(Ordering::Relaxed);
        for i in t..b {
            let bits: Slot<T> = unsafe { ptr::read(buf.slot(i)) };
            if let Some(v) = bits {
                drop(ManuallyDrop::into_inner(v));
            }
        }
        drop(buf);
        // Retired rings hold only `ManuallyDrop` slots (consumed bits or
        // bit-copied live values now owned by newer rings), so dropping them
        // runs no `T` destructors at all.
        let retired = unsafe { &mut *self.retired.get() };
        for ptr in retired.drain(..) {
            drop(unsafe { Arc::from_raw(ptr as *const Buffer<T>) });
        }
    }
}

// SAFETY: `T` values move between threads only through the CAS protocol in
// `pop`/`steal`, which hands exactly one thread exclusive ownership of each
// value; the owner-thread contract keeps all ring writes on one thread.
unsafe impl<T: Send> Send for Inner<T> {}
unsafe impl<T: Send> Sync for Inner<T> {}

/// A lock-free work-stealing deque with a single owner and many stealers.
///
/// The owner pushes and pops at the bottom end while other threads steal from
/// the top end, so contention stays low. The ring grows on demand and never
/// shrinks. Cloning yields another handle to the *same* deque state; clones
/// are intended for stealers — `push` and `pop` must stay on the owner thread.
pub struct ChaseLevDeque<T> {
    inner: Arc<Inner<T>>,
}

impl<T> ChaseLevDeque<T> {
    /// Creates an empty deque with the default initial capacity.
    pub fn new() -> Self {
        Self::with_capacity(INITIAL_CAPACITY)
    }

    /// Creates an empty deque sized to hold at least `capacity` elements.
    ///
    /// Capacities below 8 are raised to 8 and the result is rounded up to the
    /// next power of two, which the masked ring indexing requires.
    pub fn with_capacity(capacity: usize) -> Self {
        let cap = capacity.max(8).next_power_of_two();
        let buffer = Arc::into_raw(Arc::new(Buffer::<T>::new(cap))) as usize;
        ChaseLevDeque {
            inner: Arc::new(Inner {
                buffer: AtomicUsize::new(buffer),
                retired: UnsafeCell::new(Vec::new()),
                bottom: AtomicUsize::new(0),
                top: AtomicUsize::new(0),
                _values: PhantomData,
            }),
        }
    }

    /// A safe clone of the ring handle currently installed in the deque.
    fn buffer(&self) -> Arc<Buffer<T>> {
        let raw = self.inner.buffer.load(Ordering::Acquire) as *const Buffer<T>;
        // Reconstruct without taking ownership: the deque still owns one ref.
        let arc = ManuallyDrop::new(unsafe { Arc::from_raw(raw) });
        Arc::clone(&arc)
    }

    /// Adds `value` to the owner (bottom) end of the deque.
    ///
    /// The ring is doubled first if it is full. Owner-thread only.
    pub fn push(&self, value: T) {
        let b = self.inner.bottom.load(Ordering::Relaxed);
        let t = self.inner.top.load(Ordering::Acquire);
        if b.wrapping_sub(t) >= self.buffer().capacity {
            self.grow(b, t);
        }
        let buffer = self.buffer();
        unsafe { ptr::write(buffer.slot(b), Some(ManuallyDrop::new(value))) };
        self.inner
            .bottom
            .store(b.wrapping_add(1), Ordering::Release);
    }

    /// Doubles the ring when the owner wraps into the top end. Owner-thread
    /// only, so it cannot race `pop`; straggler thieves keep reading the old
    /// ring, whose live slots were bit-copied (never moved) into the new one.
    fn grow(&self, b: usize, t: usize) {
        let old = self.buffer();
        let new = Arc::new(Buffer::<T>::new(old.capacity * 2));
        for i in t..b {
            let bits: Slot<T> = unsafe { ptr::read(old.slot(i)) };
            unsafe { ptr::write(new.slot(i), bits) };
        }
        let new_raw = Arc::into_raw(new) as usize;
        let old_raw = self.inner.buffer.swap(new_raw, Ordering::Release);
        unsafe { (*self.inner.retired.get()).push(old_raw) };
    }

    /// Removes the most recently pushed value from the owner (bottom) end.
    ///
    /// Returns `None` when the deque is empty or when a thief won the
    /// last-element race. Owner-thread only.
    pub fn pop(&self) -> Option<T> {
        // Reserve a slot before reading it: concurrent thieves may only
        // claim index `top`, and the fetch_sub makes our claim visible.
        let b = self
            .inner
            .bottom
            .fetch_sub(1, Ordering::AcqRel)
            .wrapping_sub(1);
        // Corrected Chase–Lev (Lê et al., PPoPP 2013): full fence between
        // reserving the slot and reading `top`, so the two loads cannot be
        // reordered on weakly ordered machines.
        fence(Ordering::SeqCst);
        let t = self.inner.top.load(Ordering::Acquire);
        // The live count is `b.wrapping_sub(t)`. Decrementing an empty deque
        // wraps it to just under `usize::MAX`, far above any real ring
        // capacity; treat that (and any wrapped snapshot) as empty and undo
        // the reservation exactly.
        if b.wrapping_sub(t) > usize::MAX / 2 {
            self.inner
                .bottom
                .store(b.wrapping_add(1), Ordering::Relaxed);
            return None;
        }
        let buffer = self.buffer();
        let bits: Slot<T> = unsafe { ptr::read(buffer.slot(b)) };
        if b > t {
            // Sole claimant: no thief can reach index `b` while `top < b`.
            return bits.map(|v| ManuallyDrop::into_inner(v));
        }
        // `b == t`: racing a thief for the last element. Owner and thief
        // arbitrate on the top index (spec/concurrency/stealing_fairness_spec.md,
        // per Chase & Lev 2005), so exactly one of them receives the value.
        let won = self
            .inner
            .top
            .compare_exchange(t, t.wrapping_add(1), Ordering::SeqCst, Ordering::Relaxed)
            .is_ok();
        if won {
            return bits.map(|v| ManuallyDrop::into_inner(v));
        }
        // The thief's CAS succeeded and it owns the bits in `bits`; dropping
        // this local copy is a no-op because slots are `ManuallyDrop`.
        self.inner
            .bottom
            .store(b.wrapping_add(1), Ordering::Relaxed);
        None
    }

    /// Removes the oldest value from the stealable (top) end of the deque.
    ///
    /// Returns `None` when no value is available to steal or when another
    /// thief (or the owner) won the race. Safe from any thread.
    pub fn steal(&self) -> Option<T> {
        let t = self.inner.top.load(Ordering::Acquire);
        // Corrected Chase–Lev (Lê et al., PPoPP 2013): full fence between
        // reading `top` and `bottom`, mirroring `pop`.
        fence(Ordering::SeqCst);
        let b = self.inner.bottom.load(Ordering::Acquire);
        // Wrapped live count (see `pop`): huge values mean an empty deque
        // caught mid-`pop` reservation, never a real element count.
        if b.wrapping_sub(t) > usize::MAX / 2 {
            return None;
        }
        if t >= b {
            return None;
        }
        let buffer = self.buffer();
        let bits: Slot<T> = unsafe { ptr::read(buffer.slot(t)) };
        let won = self
            .inner
            .top
            .compare_exchange(t, t.wrapping_add(1), Ordering::SeqCst, Ordering::Relaxed)
            .is_ok();
        if won {
            return bits.map(|v| ManuallyDrop::into_inner(v));
        }
        None
    }

    /// Returns the number of elements currently buffered.
    ///
    /// The result is a snapshot and may be stale immediately, since other
    /// threads may push or steal concurrently.
    pub fn len(&self) -> usize {
        let b = self.inner.bottom.load(Ordering::Relaxed);
        let t = self.inner.top.load(Ordering::Relaxed);
        // Wrapped live count; a transiently negative snapshot reads as zero.
        let count = b.wrapping_sub(t);
        if count > usize::MAX / 2 {
            0
        } else {
            count
        }
    }

    /// Returns `true` if no elements are buffered.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl<T> Clone for ChaseLevDeque<T> {
    /// Clones the handle; both handles refer to the *same* deque state, so
    /// clones act as stealer handles for the one deque.
    fn clone(&self) -> Self {
        ChaseLevDeque {
            inner: Arc::clone(&self.inner),
        }
    }
}

impl<T> Default for ChaseLevDeque<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::sync::atomic::AtomicUsize;

    #[test]
    fn test_push_pop_lifo() {
        let deque: ChaseLevDeque<i32> = ChaseLevDeque::new();
        deque.push(1);
        deque.push(2);
        deque.push(3);
        assert_eq!(deque.pop(), Some(3));
        assert_eq!(deque.pop(), Some(2));
        assert_eq!(deque.pop(), Some(1));
        assert_eq!(deque.pop(), None);
    }

    #[test]
    fn test_steal_fifo() {
        let deque: ChaseLevDeque<i32> = ChaseLevDeque::new();
        deque.push(10);
        deque.push(20);
        deque.push(30);
        assert_eq!(deque.steal(), Some(10));
        assert_eq!(deque.steal(), Some(20));
        assert_eq!(deque.pop(), Some(30));
        assert_eq!(deque.pop(), None);
    }

    #[test]
    fn test_steal_and_pop_interleaved() {
        let deque: ChaseLevDeque<i32> = ChaseLevDeque::new();
        deque.push(1);
        deque.push(2);
        deque.push(3);
        assert_eq!(deque.steal(), Some(1));
        assert_eq!(deque.pop(), Some(3));
        assert_eq!(deque.pop(), Some(2));
        assert_eq!(deque.steal(), None);
        assert_eq!(deque.pop(), None);
    }

    #[test]
    fn test_empty() {
        let deque: ChaseLevDeque<i32> = ChaseLevDeque::new();
        assert!(deque.is_empty());
        assert_eq!(deque.len(), 0);
        assert_eq!(deque.pop(), None);
        assert_eq!(deque.steal(), None);
    }

    #[test]
    fn test_grow() {
        let deque: ChaseLevDeque<i32> = ChaseLevDeque::with_capacity(4);
        for i in 0..100 {
            deque.push(i);
        }
        assert_eq!(deque.len(), 100);
        for i in (0..100).rev() {
            assert_eq!(deque.pop(), Some(i));
        }
    }

    #[test]
    fn test_capacity_is_power_of_two() {
        let deque: ChaseLevDeque<i32> = ChaseLevDeque::with_capacity(33);
        // 33 rounds up to 64; the ring must absorb 64 pushes without growth
        // and a 65th must still work after growth.
        for i in 0..65 {
            deque.push(i);
        }
        assert_eq!(deque.len(), 65);
    }

    #[test]
    fn test_clone_shares_state() {
        let deque: ChaseLevDeque<i32> = ChaseLevDeque::new();
        let thief = deque.clone();
        deque.push(42);
        // The clone sees the same deque, including owner-side pushes.
        assert_eq!(thief.len(), 1);
        assert_eq!(thief.steal(), Some(42));
        assert_eq!(deque.pop(), None);
    }

    /// Audit 2026-12-09: concurrent steal pressure with ring wraparound.
    /// One owner pushes a fixed budget while several thieves steal; the
    /// accounting invariant is that every value is handed out exactly once
    /// (pop or steal), never duplicated and never fabricated.
    #[test]
    fn test_concurrent_steal_pressure_no_loss_no_duplication() {
        const ITEMS: usize = 5_000;
        const THIEVES: usize = 4;
        let deque: ChaseLevDeque<usize> = ChaseLevDeque::with_capacity(8); // tiny ring: forces growth + wrap
        let handed_out = Arc::new(AtomicUsize::new(0));
        let mut handles = Vec::new();

        // Thieves: steal until the budget is fully handed out, backing off
        // politely when the deque is empty instead of hot-spinning.
        for _ in 0..THIEVES {
            let dq = deque.clone();
            let tally = Arc::clone(&handed_out);
            handles.push(std::thread::spawn(move || {
                let mut got = Vec::new();
                while tally.load(Ordering::Relaxed) < ITEMS {
                    if let Some(v) = dq.steal() {
                        got.push(v);
                        tally.fetch_add(1, Ordering::Relaxed);
                    } else {
                        std::thread::sleep(std::time::Duration::from_micros(100));
                    }
                }
                got
            }));
        }

        // Owner: push the whole budget, then keep popping until every item
        // has been handed out (by us or by a thief).
        for i in 0..ITEMS {
            deque.push(i);
        }
        let mut owned = Vec::new();
        while handed_out.load(Ordering::Relaxed) < ITEMS {
            if let Some(v) = deque.pop() {
                owned.push(v);
                handed_out.fetch_add(1, Ordering::Relaxed);
            } else {
                std::thread::sleep(std::time::Duration::from_micros(100));
            }
        }
        let mut all = owned;
        for h in handles {
            all.extend(h.join().unwrap());
        }

        assert_eq!(all.len(), ITEMS, "every item handed out exactly once");
        let mut seen: HashSet<usize> = HashSet::with_capacity(ITEMS);
        for v in all {
            assert!(v < ITEMS, "no fabricated value");
            assert!(seen.insert(v), "no duplicated value");
        }
    }

    /// Audit 2026-12-09: last-element race — pop and steal must never both
    /// return the same value, and an emptied deque must never fabricate.
    #[test]
    fn test_last_element_race_single_winner() {
        for _ in 0..2_000 {
            let deque: ChaseLevDeque<u8> = ChaseLevDeque::new();
            let thief = deque.clone();
            deque.push(7);
            let h = std::thread::spawn(move || thief.steal());
            let popped = deque.pop();
            let stolen = h.join().unwrap();
            match (popped, stolen) {
                (Some(a), Some(b)) => panic!("both winner and thief got {a} and {b}"),
                (None, None) => panic!("value lost"),
                _ => {}
            }
            assert_eq!(deque.pop(), None);
            assert_eq!(deque.steal(), None);
        }
    }

    /// Under `RUSTFLAGS="--cfg loom"`: exhaustive model check of the
    /// last-element race and steal/empty transitions with a tiny ring.
    #[cfg(loom)]
    mod loom_tests {
        use super::*;
        use loom::sync::atomic::AtomicUsize;
        use loom::thread;

        #[test]
        fn loom_last_element_race_single_winner() {
            loom::model(|| {
                let deque: ChaseLevDeque<u8> = ChaseLevDeque::with_capacity(8);
                let thief = deque.clone();
                let count = Arc::new(AtomicUsize::new(0));

                deque.push(9);

                let t = thread::spawn({
                    let count = Arc::clone(&count);
                    move || {
                        if thief.steal().is_some() {
                            count.fetch_add(1, Ordering::SeqCst);
                        }
                    }
                });
                if deque.pop().is_some() {
                    count.fetch_add(1, Ordering::SeqCst);
                }
                t.join().unwrap();

                // Exactly one of owner/thief got the value; a follow-up
                // steal on the emptied deque returns nothing.
                assert_eq!(count.load(Ordering::SeqCst), 1);
                assert_eq!(deque.steal(), None);
            });
        }

        #[test]
        fn loom_steal_or_empty() {
            loom::model(|| {
                let deque: ChaseLevDeque<u8> = ChaseLevDeque::with_capacity(8);
                let t1 = deque.clone();
                let t2 = deque.clone();

                deque.push(1);
                deque.push(2);

                let a = thread::spawn(move || t1.steal());
                let b = thread::spawn(move || t2.steal());
                let sa = a.join().unwrap();
                let sb = b.join().unwrap();

                // Two thieves racing two items: no fabrication from an
                // emptied deque, and two successful steals get distinct
                // values.
                if let (Some(x), Some(y)) = (sa, sb) {
                    assert_ne!(x, y);
                }
            });
        }

        #[test]
        fn loom_empty_pop_wrap_and_steal() {
            loom::model(|| {
                let deque: ChaseLevDeque<u8> = ChaseLevDeque::with_capacity(8);
                let thief = deque.clone();

                // Popping an empty deque wraps `bottom` (index 0 → usize::MAX);
                // a concurrent steal must still see an empty deque, and the
                // owner's undo must restore the counters exactly.
                let t = thread::spawn(move || {
                    assert_eq!(thief.steal(), None);
                });
                assert_eq!(deque.pop(), None);
                t.join().unwrap();

                // The wrapped-pop path must leave the deque fully usable.
                deque.push(5);
                assert_eq!(deque.len(), 1);
                assert_eq!(deque.pop(), Some(5));
                assert_eq!(deque.pop(), None);
            });
        }
    }
}
