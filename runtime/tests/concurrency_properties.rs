//! Property and stress tests for the concurrent structures (workshop items
//! R3/R4): the MPSC queue, the Chase-Lev deque, and the work-stealing
//! scheduler's victim rotation.
//!
//! These are integration tests: they exercise the public API only, so they
//! stay valid across internal rework of the runtime.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

use morph_runtime::chase_lev::ChaseLevDeque;
use morph_runtime::fiber::{Fiber, FiberYield};
use morph_runtime::mpsc::MpscQueue;
use morph_runtime::scheduler::{Scheduler, WorkStealingScheduler};

fn fiber() -> Fiber {
    Fiber::new(|_ctx| FiberYield::Complete(Ok(())))
}

// ---------------------------------------------------------------------------
// MPSC queue
// ---------------------------------------------------------------------------

#[test]
fn mpsc_fifo_single_threaded() {
    let q = MpscQueue::new();
    for i in 0..1_000 {
        q.push(i);
    }
    assert_eq!(q.len(), 1_000);
    for i in 0..1_000 {
        assert_eq!(q.pop(), Some(i));
    }
    assert!(q.is_empty());
    assert_eq!(q.pop(), None);
}

#[test]
fn mpsc_bounded_try_push_backpressure() {
    let q = MpscQueue::with_capacity(2);
    assert_eq!(q.capacity(), 2);
    assert_eq!(q.try_push(1), Ok(()));
    assert_eq!(q.try_push(2), Ok(()));
    assert_eq!(q.try_push(3), Err(3));
    assert_eq!(q.pop(), Some(1));
    assert_eq!(q.try_push(3), Ok(()));
    assert_eq!(q.pop(), Some(2));
    assert_eq!(q.pop(), Some(3));
}

#[test]
fn mpsc_clone_shares_the_queue() {
    let q = MpscQueue::new();
    let q2 = q.clone();
    q2.push(7);
    assert_eq!(q.pop(), Some(7));
}

#[test]
fn mpsc_concurrent_producers_lose_nothing() {
    const THREADS: usize = 4;
    const PER_THREAD: usize = 250;
    let q: Arc<MpscQueue<usize>> = Arc::new(MpscQueue::new());
    let handles: Vec<_> = (0..THREADS)
        .map(|t| {
            let q = Arc::clone(&q);
            thread::spawn(move || {
                for i in 0..PER_THREAD {
                    q.push(t * PER_THREAD + i);
                }
            })
        })
        .collect();
    for h in handles {
        h.join().unwrap();
    }
    let mut got = Vec::new();
    while let Some(v) = q.pop() {
        got.push(v);
    }
    got.sort_unstable();
    assert_eq!(got, (0..THREADS * PER_THREAD).collect::<Vec<_>>());
}

#[test]
fn mpsc_blocking_push_wakes_after_pop() {
    let q: Arc<MpscQueue<usize>> = Arc::new(MpscQueue::with_capacity(1));
    q.push(0);
    let q2 = Arc::clone(&q);
    let producer = thread::spawn(move || q2.push(1));
    // The producer blocks at capacity; freeing the slot lets it finish.
    assert_eq!(q.pop(), Some(0));
    producer.join().unwrap();
    assert_eq!(q.pop(), Some(1));
}

// ---------------------------------------------------------------------------
// Chase-Lev deque
// ---------------------------------------------------------------------------

#[test]
fn deque_owner_pops_lifo() {
    let dq = ChaseLevDeque::new();
    for i in 0..3 {
        dq.push(i);
    }
    assert_eq!(dq.pop(), Some(2));
    assert_eq!(dq.pop(), Some(1));
    assert_eq!(dq.pop(), Some(0));
    assert_eq!(dq.pop(), None);
}

#[test]
fn deque_thief_steals_fifo() {
    let dq = ChaseLevDeque::new();
    for i in 0..3 {
        dq.push(i);
    }
    // The thief takes from the oldest end; the owner from the newest.
    assert_eq!(dq.steal(), Some(0));
    assert_eq!(dq.pop(), Some(2));
    assert_eq!(dq.steal(), Some(1));
    assert_eq!(dq.steal(), None);
}

#[test]
fn deque_concurrent_steal_exactly_once() {
    const ITEMS: usize = 10_000;
    const THIEVES: usize = 3;
    let dq: Arc<ChaseLevDeque<usize>> = Arc::new(ChaseLevDeque::new());
    let owner_done = Arc::new(AtomicBool::new(false));

    let owner = {
        let dq = Arc::clone(&dq);
        thread::spawn(move || {
            for i in 0..ITEMS {
                dq.push(i);
            }
        })
    };

    let stolen: Arc<Mutex<Vec<usize>>> = Arc::new(Mutex::new(Vec::new()));
    let thieves: Vec<_> = (0..THIEVES)
        .map(|_| {
            let dq = Arc::clone(&dq);
            let stolen = Arc::clone(&stolen);
            let owner_done = Arc::clone(&owner_done);
            thread::spawn(move || {
                let mut mine = Vec::new();
                loop {
                    if let Some(v) = dq.steal() {
                        mine.push(v);
                    } else if owner_done.load(Ordering::Acquire) && dq.is_empty() {
                        break;
                    } else {
                        thread::yield_now();
                    }
                }
                stolen.lock().unwrap().extend(mine);
            })
        })
        .collect();

    owner.join().unwrap();
    owner_done.store(true, Ordering::Release);
    for t in thieves {
        t.join().unwrap();
    }

    let mut got = stolen.lock().unwrap().clone();
    got.sort_unstable();
    assert_eq!(got, (0..ITEMS).collect::<Vec<_>>());
}

// ---------------------------------------------------------------------------
// Work-stealing scheduler
// ---------------------------------------------------------------------------

#[test]
fn scheduler_single_worker_never_steals() {
    let sched = WorkStealingScheduler::new(1);
    sched.spawn(fiber());
    assert_eq!(sched.num_workers(), 1);
    assert!(sched.steal(0).is_none());
}

#[test]
fn scheduler_steal_rotates_victims() {
    let sched = WorkStealingScheduler::new(3);
    sched.spawn(fiber());
    sched.spawn(fiber());
    // `spawn` lands on worker 0; the victim counter rotates 0, 1, 2, 0, ...
    assert!(sched.steal(1).is_some(), "first victim is worker 0");
    assert!(sched.steal(1).is_none(), "second victim is worker 1 (empty)");
    assert!(sched.steal(1).is_none(), "third victim is worker 2 (empty)");
    assert!(sched.steal(1).is_some(), "back to worker 0 (the second fiber)");
    assert!(sched.steal(1).is_none(), "worker 1 again");
    assert!(sched.steal(1).is_none(), "worker 2 again");
    assert!(sched.steal(1).is_none(), "worker 0 is drained");
}

#[test]
fn scheduler_owner_never_steals_from_itself() {
    let sched = WorkStealingScheduler::new(2);
    sched.spawn(fiber());
    // The first victim is worker 0; thief 0 is the victim itself.
    assert!(sched.steal(0).is_none());
}
