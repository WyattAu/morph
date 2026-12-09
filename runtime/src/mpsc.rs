use std::collections::VecDeque;
use std::sync::{Arc, Condvar, Mutex};

/// Default capacity applied by [`MpscQueue::new`].
///
/// Audit 2026-12-09: the queue is bounded so a runaway producer applies
/// backpressure instead of growing without limit. Tune per call site with
/// [`MpscQueue::with_capacity`].
pub const DEFAULT_CHANNEL_CAPACITY: usize = 1024;

/// A bounded multi-producer, single-consumer queue backed by a shared FIFO
/// buffer.
///
/// Cloning the queue yields another handle to the *same* buffer, which is how a
/// queue is handed to producers. Ordering is guaranteed FIFO within the buffer,
/// but interleaving between concurrent producers is unspecified.
///
/// The capacity is fixed at construction. [`MpscQueue::push`] applies
/// backpressure: it blocks while the buffer is full until a consumer frees a
/// slot. Callers that cannot afford to block (single-threaded runtimes, fiber
/// executors) should use [`MpscQueue::try_push`] and handle the full case.
pub struct MpscQueue<T> {
    shared: Arc<Shared<T>>,
}

struct Shared<T> {
    queue: Mutex<VecDeque<T>>,
    /// Signalled whenever a slot is freed by `pop` or `clear`.
    available: Condvar,
    capacity: usize,
}

impl<T> MpscQueue<T> {
    /// Creates an empty queue with the [`DEFAULT_CHANNEL_CAPACITY`] bound.
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_CHANNEL_CAPACITY)
    }

    /// Creates an empty queue that holds at most `capacity` buffered values.
    ///
    /// A capacity of zero is raised to one, so a queue always accepts at
    /// least one buffered value.
    pub fn with_capacity(capacity: usize) -> Self {
        MpscQueue {
            shared: Arc::new(Shared {
                queue: Mutex::new(VecDeque::new()),
                available: Condvar::new(),
                capacity: capacity.max(1),
            }),
        }
    }

    /// Returns the maximum number of buffered values.
    pub fn capacity(&self) -> usize {
        self.shared.capacity
    }

    /// Appends `value` to the back of the queue.
    ///
    /// Blocks while the queue is at capacity until a consumer frees a slot
    /// (backpressure). Use [`MpscQueue::try_push`] for non-blocking sends.
    pub fn push(&self, value: T) {
        let mut queue = self.shared.queue.lock().unwrap();
        while queue.len() >= self.shared.capacity {
            queue = self
                .shared
                .available
                .wait(queue)
                .expect("condvar poisoned while waiting for capacity");
        }
        queue.push_back(value);
    }

    /// Appends `value` to the back of the queue without blocking.
    ///
    /// Returns `Err(value)` unchanged when the queue is at capacity.
    pub fn try_push(&self, value: T) -> Result<(), T> {
        let mut queue = self.shared.queue.lock().unwrap();
        if queue.len() >= self.shared.capacity {
            return Err(value);
        }
        queue.push_back(value);
        Ok(())
    }

    /// Removes and returns the front element, or `None` if the queue is empty.
    pub fn pop(&self) -> Option<T> {
        let value = {
            let mut queue = self.shared.queue.lock().unwrap();
            queue.pop_front()
        };
        if value.is_some() {
            // Free slot; wake a producer blocked in `push`.
            self.shared.available.notify_one();
        }
        value
    }

    /// Returns the number of buffered elements.
    pub fn len(&self) -> usize {
        self.shared.queue.lock().unwrap().len()
    }

    /// Returns `true` if no elements are buffered.
    pub fn is_empty(&self) -> bool {
        self.shared.queue.lock().unwrap().is_empty()
    }

    /// Returns a lock guard over the queue if it is non-empty, otherwise `None`.
    ///
    /// The returned guard keeps the queue locked until it is dropped, so no
    /// other thread can push or pop for the guard's lifetime.
    pub fn peek(&self) -> Option<std::sync::MutexGuard<'_, VecDeque<T>>> {
        let guard = self.shared.queue.lock().unwrap();
        if guard.is_empty() {
            None
        } else {
            Some(guard)
        }
    }

    /// Discards all buffered elements.
    pub fn clear(&self) {
        let freed = {
            let mut queue = self.shared.queue.lock().unwrap();
            let freed = queue.len();
            queue.clear();
            freed
        };
        if freed > 0 {
            self.shared.available.notify_all();
        }
    }
}

impl<T> Clone for MpscQueue<T> {
    /// Clones the handle; both handles refer to the same underlying buffer.
    fn clone(&self) -> Self {
        MpscQueue {
            shared: Arc::clone(&self.shared),
        }
    }
}

impl<T> Default for MpscQueue<T> {
    /// Creates an empty queue, exactly as [`MpscQueue::new`] does.
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    #[test]
    fn test_mpsc_push_pop() {
        let q: MpscQueue<i32> = MpscQueue::new();
        assert!(q.is_empty());
        q.push(1);
        q.push(2);
        q.push(3);
        assert_eq!(q.len(), 3);
        assert_eq!(q.pop(), Some(1));
        assert_eq!(q.pop(), Some(2));
        assert_eq!(q.pop(), Some(3));
        assert_eq!(q.pop(), None);
        assert!(q.is_empty());
    }

    #[test]
    fn test_mpsc_fifo_order() {
        let q: MpscQueue<&str> = MpscQueue::new();
        q.push("first");
        q.push("second");
        q.push("third");
        assert_eq!(q.pop(), Some("first"));
        assert_eq!(q.pop(), Some("second"));
        assert_eq!(q.pop(), Some("third"));
    }

    #[test]
    fn test_mpsc_multi_producer() {
        let q: MpscQueue<usize> = MpscQueue::new();
        let n: usize = 100;

        let mut handles = Vec::new();
        for i in 0..4 {
            let qc = q.clone();
            handles.push(thread::spawn(move || {
                for j in 0..n {
                    qc.push(i * n + j);
                }
            }));
        }

        for h in handles {
            h.join().unwrap();
        }

        assert_eq!(q.len(), 4 * n);

        let mut values: Vec<usize> = Vec::new();
        while let Some(v) = q.pop() {
            values.push(v);
        }
        assert_eq!(values.len(), 4 * n);
    }

    #[test]
    fn test_mpsc_clone_shares_state() {
        let q1: MpscQueue<i32> = MpscQueue::new();
        let q2 = q1.clone();
        q1.push(42);
        assert_eq!(q2.pop(), Some(42));
    }

    /// Audit 2026-12-09: bounded capacity — `try_push` reports fullness with
    /// a documented error and leaves the value with the caller.
    #[test]
    fn test_mpsc_try_push_rejects_when_full() {
        let q: MpscQueue<usize> = MpscQueue::with_capacity(2);
        assert_eq!(q.capacity(), 2);
        assert!(q.try_push(1).is_ok());
        assert!(q.try_push(2).is_ok());
        assert_eq!(q.try_push(3), Err(3));
        assert_eq!(q.len(), 2);
        // A free slot lets the rejected value back in.
        assert_eq!(q.pop(), Some(1));
        assert!(q.try_push(3).is_ok());
        assert_eq!(q.pop(), Some(2));
        assert_eq!(q.pop(), Some(3));
    }

    /// Audit 2026-12-09: blocking `push` applies backpressure until a
    /// consumer frees a slot.
    #[test]
    fn test_mpsc_push_backpressure_wakes_on_pop() {
        let q: MpscQueue<usize> = MpscQueue::with_capacity(1);
        q.push(1);
        let qc = q.clone();
        let producer = thread::spawn(move || {
            // Blocks until the consumer drains slot 1.
            qc.push(2);
        });
        // Give the producer a chance to block on the full queue.
        thread::yield_now();
        thread::sleep(std::time::Duration::from_millis(20));
        assert_eq!(q.len(), 1);
        assert_eq!(q.pop(), Some(1));
        producer.join().unwrap();
        assert_eq!(q.pop(), Some(2));
    }

    /// Audit 2026-12-09: `clear` frees slots, releasing blocked producers.
    #[test]
    fn test_mpsc_clear_releases_backpressure() {
        let q: MpscQueue<usize> = MpscQueue::with_capacity(1);
        q.push(1);
        let qc = q.clone();
        let producer = thread::spawn(move || {
            qc.push(2);
        });
        thread::sleep(std::time::Duration::from_millis(20));
        q.clear();
        producer.join().unwrap();
        assert_eq!(q.pop(), Some(2));
    }

    #[test]
    fn test_mpsc_peek_works_when_bounded() {
        let q: MpscQueue<i32> = MpscQueue::with_capacity(4);
        assert!(q.peek().is_none());
        q.push(7);
        assert_eq!(*q.peek().unwrap().front().unwrap(), 7);
    }
}
