// SPDX-License-Identifier: AGPL-3.0-or-later
//! Physical admission for a batch of frontier expansions. The coordinator
//! creates one window and removes a result only at its canonical cursor.
//! Workers hold an exclusive writer for one private slot.

use std::cell::Cell;
use std::mem::size_of;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex};

use ix_trace_rs::implements;

use super::ExpansionStop;

enum Slot<D, T> {
    Queued(D),
    Writing,
    Ready(T),
    Taken,
    Abandoned,
    Discarded,
}

struct ParentSlot<D, T> {
    state: Mutex<Slot<D, T>>,
    ready: Condvar,
}

/// A single admitted writer. Its descriptor and reserved workspace are
/// committed to this parent until the coordinator consumes its result.
pub(super) struct ParentWriter<'a, D, T> {
    slot: &'a ParentSlot<D, T>,
    closed: &'a AtomicBool,
    ordinal: usize,
    descriptor: D,
    scratch_bytes: usize,
}

impl<D, T> ParentWriter<'_, D, T> {
    pub(super) const fn ordinal(&self) -> usize {
        self.ordinal
    }

    pub(super) fn descriptor(&self) -> &D {
        &self.descriptor
    }

    pub(super) const fn scratch_bytes(&self) -> usize {
        self.scratch_bytes
    }

    /// Publish privately, to this parent's reserved slot. The caller's
    /// producer must retain no more than the granted scratch capacity. A
    /// cutoff may already have discarded the slot; then it accepts nothing.
    pub(super) fn complete(self, result: T) -> bool {
        let mut slot = self.slot.state.lock().expect("frontier slot lock");
        match *slot {
            Slot::Writing if self.closed.load(Ordering::Acquire) => {
                *slot = Slot::Discarded;
                self.slot.ready.notify_one();
                false
            }
            Slot::Writing => {
                *slot = Slot::Ready(result);
                self.slot.ready.notify_one();
                true
            }
            Slot::Discarded => false,
            _ => unreachable!("a frontier writer completes once"),
        }
    }
}

impl<D, T> Drop for ParentWriter<'_, D, T> {
    fn drop(&mut self) {
        // Holding the borrow through destruction fences a writer even if
        // it never produces a result. A completed slot remains private and
        // ready; an abandoned one cannot be restarted or mistaken for ready.
        let mut slot = self.slot.state.lock().expect("frontier slot lock");
        if matches!(*slot, Slot::Writing) {
            *slot = if self.closed.load(Ordering::Acquire) {
                Slot::Discarded
            } else {
                Slot::Abandoned
            };
            self.slot.ready.notify_one();
        }
    }
}

/// The route's one physical admission owner. It lends its capacity to one
/// batch at a time, so no separate queue can open another window while any
/// queued descriptor, unmerged result or writer remains in the first.
pub(super) struct FrontierAdmission {
    workers: NonZeroUsize,
}

impl FrontierAdmission {
    pub(super) const fn new(workers: NonZeroUsize) -> Self {
        Self { workers }
    }

    pub(super) fn reserve<D, T>(
        &mut self,
        first: usize,
        scratch_bytes: usize,
        minimum_parent_scratch: usize,
        descriptor_heap_bytes: usize,
        descriptors: impl ExactSizeIterator<Item = D>,
    ) -> Result<FrontierWindow<'_, D, T>, ExpansionStop> {
        FrontierWindow::reserve(
            self,
            first,
            scratch_bytes,
            minimum_parent_scratch,
            descriptor_heap_bytes,
            descriptors,
        )
    }
}

/// A shared start window across all queues. It never replenishes until the
/// batch's writers are drained: scopes borrowing writers cannot reclaim or
/// reuse its slot allocation. Physical allowances include descriptor/result
/// slots, active writer handles, and the parent producer's staging/sort bytes.
pub(super) struct FrontierWindow<'admission, D, T> {
    _admission: &'admission mut FrontierAdmission,
    slots: Vec<ParentSlot<D, T>>,
    first: usize,
    next_start: Cell<usize>,
    next_commit: Cell<usize>,
    parent_scratch: usize,
    closed: AtomicBool,
}

/// The coordinator closes admission before the surrounding thread scope
/// drains its writers, even when it returns an error or unwinds.
pub(super) struct CloseWindow<'window, 'admission, D, T>(&'window FrontierWindow<'admission, D, T>);

impl<D, T> Drop for CloseWindow<'_, '_, D, T> {
    fn drop(&mut self) {
        self.0.close();
    }
}

impl<'admission, D, T> FrontierWindow<'admission, D, T> {
    fn fixed_overhead() -> usize {
        size_of::<Self>() + size_of::<FrontierAdmission>() + size_of::<CloseWindow<'_, '_, D, T>>()
    }

    fn slot_overhead(descriptor_heap_bytes: usize) -> usize {
        size_of::<ParentSlot<D, T>>()
            .saturating_add(size_of::<ParentWriter<'_, D, T>>())
            .saturating_add(descriptor_heap_bytes)
    }

    /// Reserve the whole window before pulling any descriptor. A known
    /// minimum physical allowance for one parent reduces the width before
    /// any start; if it can fit only one, execute one. No route counter or
    /// logical grant is consulted here. `descriptor_heap_bytes` is an upper
    /// bound on additional owned backing for each descriptor, beyond its
    /// inline representation; a borrowed descriptor has none.
    #[implements("FR-101-AC-16", "FR-101-AC-17")]
    fn reserve(
        admission: &'admission mut FrontierAdmission,
        first: usize,
        scratch_bytes: usize,
        minimum_parent_scratch: usize,
        descriptor_heap_bytes: usize,
        descriptors: impl ExactSizeIterator<Item = D>,
    ) -> Result<Self, ExpansionStop> {
        let fixed = Self::fixed_overhead();
        let overhead = Self::slot_overhead(descriptor_heap_bytes);
        let per_parent = overhead.saturating_add(minimum_parent_scratch).max(1);
        let ready = descriptors.len();
        let mut width = admission
            .workers
            .get()
            .min(ready)
            .min(scratch_bytes.saturating_sub(fixed) / per_parent);
        if ready != 0 && width == 0 {
            return Err(ExpansionStop::allocation(fixed.saturating_add(per_parent)));
        }
        if first.checked_add(width).is_none() {
            return Err(ExpansionStop::allocation(usize::MAX));
        }
        let (mut slots, overhead) = loop {
            let mut slots = Vec::new();
            if slots.try_reserve_exact(width).is_err() {
                if width > 1 {
                    width = 1;
                    continue;
                }
                return Err(ExpansionStop::allocation(
                    fixed.saturating_add(width.saturating_mul(overhead)),
                ));
            }
            let actual_slot_bytes = slots
                .capacity()
                .saturating_mul(size_of::<ParentSlot<D, T>>());
            let active_overhead = width.saturating_mul(
                size_of::<ParentWriter<'_, D, T>>().saturating_add(descriptor_heap_bytes),
            );
            let actual_overhead = fixed
                .saturating_add(actual_slot_bytes)
                .saturating_add(active_overhead);
            let required =
                actual_overhead.saturating_add(width.saturating_mul(minimum_parent_scratch));
            if required > scratch_bytes || required == usize::MAX {
                if width > 1 {
                    width = 1;
                    continue;
                }
                return Err(ExpansionStop::allocation(required));
            }
            break (slots, actual_overhead);
        };
        let parent_scratch = if width == 0 {
            0
        } else {
            (scratch_bytes - overhead) / width
        };
        slots.extend(descriptors.take(width).map(|descriptor| ParentSlot {
            state: Mutex::new(Slot::Queued(descriptor)),
            ready: Condvar::new(),
        }));
        Ok(Self {
            _admission: admission,
            slots,
            first,
            next_start: Cell::new(0),
            next_commit: Cell::new(0),
            parent_scratch,
            closed: AtomicBool::new(false),
        })
    }

    pub(super) fn len(&self) -> usize {
        self.slots.len()
    }

    pub(super) fn close_on_exit(&self) -> CloseWindow<'_, 'admission, D, T> {
        CloseWindow(self)
    }

    /// Stop accepting starts and completions at the canonical cutoff. The
    /// allocation remains exclusively borrowed until the last outstanding
    /// writer has returned, so a late writer cannot target a reused slot.
    #[implements("FR-101-AC-18")]
    fn close(&self) {
        if self.closed.swap(true, Ordering::AcqRel) {
            return;
        }
        for slot in &self.slots {
            let mut state = slot.state.lock().expect("frontier slot lock");
            if !matches!(*state, Slot::Taken | Slot::Abandoned | Slot::Discarded) {
                *state = Slot::Discarded;
                slot.ready.notify_one();
            }
        }
    }

    /// Issue the next start in order, at most once per reserved slot. Even
    /// if a later worker finishes, it cannot admit work past this window.
    pub(super) fn start_next(&self) -> Option<ParentWriter<'_, D, T>> {
        if self.closed.load(Ordering::Acquire) {
            return None;
        }
        let index = self.next_start.get();
        let slot = self.slots.get(index)?;
        let mut state = slot.state.lock().expect("frontier slot lock");
        let Slot::Queued(descriptor) = std::mem::replace(&mut *state, Slot::Writing) else {
            unreachable!("a frontier slot starts once")
        };
        self.next_start.set(index + 1);
        Some(ParentWriter {
            slot,
            closed: &self.closed,
            ordinal: self.first + index,
            descriptor,
            scratch_bytes: self.parent_scratch,
        })
    }

    /// Consume the next complete parent, if ready. No result from a later
    /// parent can cross the cursor.
    #[implements("FR-101-AC-16", "FR-101-AC-18")]
    pub(super) fn take_next(&self) -> Option<(usize, T)> {
        self.take_at_cursor(false)
    }

    /// Wait for the canonical cursor, even when another parent is ready.
    /// Abandonment wakes the coordinator so a failed writer cannot strand it.
    pub(super) fn wait_next(&self) -> Option<(usize, T)> {
        self.take_at_cursor(true)
    }

    fn take_at_cursor(&self, wait: bool) -> Option<(usize, T)> {
        if self.closed.load(Ordering::Acquire) {
            return None;
        }
        let index = self.next_commit.get();
        let slot = self.slots.get(index)?;
        let mut state = slot.state.lock().expect("frontier slot lock");
        if wait {
            state = slot
                .ready
                .wait_while(state, |state| matches!(state, Slot::Writing))
                .expect("frontier slot lock");
        }
        if !matches!(*state, Slot::Ready(_)) {
            return None;
        }
        let Slot::Ready(result) = std::mem::replace(&mut *state, Slot::Taken) else {
            unreachable!("a ready frontier slot yields its result")
        };
        self.next_commit.set(index + 1);
        Some((self.first + index, result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::mpsc::channel;

    struct Tracked<'a>(&'a AtomicUsize);

    impl Drop for Tracked<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    #[trace("FR-101-AC-16", "FR-101-AC-18")]
    #[test]
    fn cutoff_rejects_late_completion_and_fences_slot_reuse() {
        type Window = FrontierWindow<'static, u64, Tracked<'static>>;
        let mut admission = FrontierAdmission::new(NonZeroUsize::new(4).expect("four workers"));
        let minimum = 1024;
        let limit = Window::fixed_overhead() + 4 * (Window::slot_overhead(0) + minimum);
        let dropped = AtomicUsize::new(0);
        let batch: FrontierWindow<'_, u64, Tracked<'_>> = admission
            .reserve(17, limit, minimum, 0, [0, 1, 2, 3].into_iter())
            .expect("four parents fit");
        let first = batch.start_next().expect("first parent");
        let ready = batch.start_next().expect("second parent");
        let late = batch.start_next().expect("third parent");
        assert!(first.complete(Tracked(&dropped)));
        assert!(ready.complete(Tracked(&dropped)));
        let (ordinal, committed_result) = batch.take_next().expect("commit the first parent");
        assert_eq!(ordinal, 17);
        std::thread::scope(|scope| {
            let close = batch.close_on_exit();
            let (release, wait) = channel();
            let dropped = &dropped;
            scope.spawn(move || {
                wait.recv().expect("coordinator closed admission");
                assert!(!late.complete(Tracked(dropped)), "late result was rejected");
            });
            // The second parent is already Ready, the third is Writing and
            // the fourth is still Queued. None may survive this cutoff.
            drop(close);
            assert!(batch.start_next().is_none());
            assert!(batch.take_next().is_none());
            assert_eq!(dropped.load(Ordering::Relaxed), 1);
            release.send(()).expect("release the delayed writer");
        });
        assert_eq!(dropped.load(Ordering::Relaxed), 2);
        drop(committed_result);
        assert_eq!(dropped.load(Ordering::Relaxed), 3);
        // Only now can the borrow of admission end. This is a fresh window
        // even if the new parent has the same ordinal as the discarded one.
        drop(batch);
        let next: FrontierWindow<'_, u64, Tracked<'_>> = admission
            .reserve(19, limit, minimum, 0, [2].into_iter())
            .expect("all physical capacity returned");
        let writer = next.start_next().expect("fresh writer");
        assert_eq!(writer.ordinal(), 19);
        assert!(writer.complete(Tracked(&dropped)));
        let (ordinal, result) = next.take_next().expect("fresh result");
        assert_eq!(ordinal, 19);
        drop(result);
        assert_eq!(dropped.load(Ordering::Relaxed), 4);
    }

    #[trace("FR-101-AC-18")]
    #[test]
    fn abandoned_writer_wakes_the_cursor_without_publishing_the_suffix() {
        type Window = FrontierWindow<'static, u64, u64>;
        let mut admission = FrontierAdmission::new(NonZeroUsize::new(2).expect("two workers"));
        let minimum = 1024;
        let limit = Window::fixed_overhead() + 2 * (Window::slot_overhead(0) + minimum);
        let batch: FrontierWindow<'_, u64, u64> = admission
            .reserve(4, limit, minimum, 0, [0, 1].into_iter())
            .expect("two parents fit");
        let close = batch.close_on_exit();
        let first = batch.start_next().expect("first writer");
        let second = batch.start_next().expect("second writer");
        assert!(second.complete(1));
        drop(first);
        assert!(
            batch.wait_next().is_none(),
            "abandonment stops at the cursor"
        );
        drop(close);
        assert!(batch.take_next().is_none());
        drop(batch);
        let fresh: FrontierWindow<'_, u64, u64> = admission
            .reserve(4, limit, minimum, 0, [0].into_iter())
            .expect("abandoned slot no longer owns capacity");
        let writer = fresh.start_next().expect("fresh writer");
        assert!(writer.complete(0));
        assert_eq!(fresh.take_next(), Some((4, 0)));
    }

    // CPU-only reference for a variable-length batch's committed successor
    // ranges. Each descriptor is one parent's already known output count.
    // Completion order is deliberately reversed; offsets belong to the
    // coordinator, not the worker that happens to finish first.
    #[trace("FR-101-AC-16", "FR-101-AC-17", "FR-101-AC-18")]
    #[test]
    fn cpu_reference_batch_offsets_and_serial_fallback() {
        type Window = FrontierWindow<'static, usize, usize>;
        let counts = [3usize, 0, 4, 1, 2, 5, 0, 3, 2, 1, 4];
        let offsets = [0usize, 3, 3, 7, 8, 10, 15, 15, 18, 20, 21, 25];
        let minimum = 1024;
        let slot = Window::slot_overhead(0) + minimum;
        for (workers, capacity) in [(1, 64), (2, 64), (4, 64), (64, 64), (64, 1)] {
            let mut admission = FrontierAdmission::new(NonZeroUsize::new(workers).unwrap());
            let limit = Window::fixed_overhead() + capacity * slot;
            let mut parent = 0;
            let mut offset = 0usize;
            while parent < counts.len() {
                let window: FrontierWindow<'_, usize, usize> = admission
                    .reserve(parent, limit, minimum, 0, counts[parent..].iter().copied())
                    .expect("bounded CPU batch");
                let width = workers.min(capacity).min(counts.len() - parent);
                assert_eq!(window.len(), width);
                let writers: Vec<_> = (0..width)
                    .map(|_| window.start_next().expect("admitted writer"))
                    .collect();
                for writer in writers.into_iter().rev() {
                    let count = *writer.descriptor();
                    assert!(writer.complete(count));
                }
                assert!(window.start_next().is_none());
                for _ in 0..width {
                    let (ordinal, count) = window.take_next().expect("canonical parent result");
                    assert_eq!(ordinal, parent);
                    assert_eq!(offset, offsets[parent]);
                    offset = offset.checked_add(count).expect("CPU prefix offset fits");
                    parent += 1;
                    assert_eq!(offset, offsets[parent]);
                }
                assert!(window.take_next().is_none());
            }
            assert_eq!(parent, counts.len());
            assert_eq!(offset, 25);
        }
    }

    #[trace("FR-101-AC-17", "FR-101-AC-18")]
    #[test]
    fn cpu_reference_rejects_prefix_overflow_before_admission() {
        type Window = FrontierWindow<'static, usize, usize>;
        let minimum = 1024;
        let limit = Window::fixed_overhead() + 2 * (Window::slot_overhead(0) + minimum);
        let first = usize::MAX - 1;
        let mut admission = FrontierAdmission::new(NonZeroUsize::new(2).unwrap());
        let pulled = Cell::new(0);
        let descriptors = [1usize, 1].into_iter().map(|count| {
            pulled.set(pulled.get() + 1);
            count
        });
        let denied = match admission.reserve::<usize, usize>(first, limit, minimum, 0, descriptors)
        {
            Err(stop) => stop,
            Ok(_) => panic!("overflowing parent prefix was admitted"),
        };
        assert_eq!(denied, ExpansionStop::allocation(usize::MAX));
        assert_eq!(pulled.get(), 0);
        // Successor offsets obey the same checked arithmetic independently
        // of the device's representation or the number of parents admitted.
        assert_eq!(
            [1usize, 1].into_iter().try_fold(first, usize::checked_add),
            None
        );
        let window: FrontierWindow<'_, usize, usize> = admission
            .reserve(first, limit, minimum, 0, [1usize].into_iter())
            .expect("the exact one-parent prefix fits");
        let writer = window
            .start_next()
            .expect("admitted last representable parent");
        assert!(writer.complete(1));
        let (ordinal, count) = window.take_next().expect("bounded result");
        assert_eq!(ordinal, first);
        assert_eq!(first.checked_add(count), Some(usize::MAX));
    }

    #[trace("FR-101-AC-16", "FR-101-AC-17", "FR-101-AC-18")]
    #[test]
    fn slow_first_parent_holds_the_global_start_window_and_private_scratch() {
        type Window = FrontierWindow<'static, u64, u64>;
        let workers = NonZeroUsize::new(4).expect("four workers");
        let mut admission = FrontierAdmission::new(workers);
        let minimum = 1024;
        let slot = Window::slot_overhead(0) + minimum;
        let fixed = Window::fixed_overhead();
        let limit = fixed + 2 * slot;
        let pulled = Cell::new(0);
        let descriptors = [0u64, 1, 2, 3, 4].into_iter().map(|parent| {
            pulled.set(pulled.get() + 1);
            parent
        });
        let batch: FrontierWindow<'_, u64, u64> = admission
            .reserve(10, limit, minimum, 0, descriptors)
            .expect("two parents fit");
        assert_eq!(
            pulled.get(),
            2,
            "descriptors beyond the window are untouched"
        );
        let first = batch.start_next().expect("the first slot");
        let second = batch.start_next().expect("the second slot");
        assert_eq!(first.ordinal(), 10);
        assert_eq!(second.ordinal(), 11);
        assert_eq!(first.scratch_bytes(), minimum);
        assert_eq!(second.scratch_bytes(), minimum);
        assert!(batch.start_next().is_none());
        assert!(
            fixed
                + batch.slots.capacity() * size_of::<ParentSlot<u64, u64>>()
                + 2 * (size_of::<ParentWriter<'_, u64, u64>>() + minimum)
                <= limit
        );

        let grants = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let (release_first, wait_first) = channel();
            let (second_finished, wait_second) = channel();
            let grants = &grants;
            scope.spawn(move || {
                wait_first.recv().expect("first parent released");
                grants.fetch_add(1, Ordering::Relaxed);
                let parent = *first.descriptor();
                first.complete(parent);
            });
            scope.spawn(move || {
                grants.fetch_add(1, Ordering::Relaxed);
                let parent = *second.descriptor();
                second.complete(parent);
                second_finished.send(()).expect("second parent completed");
            });
            wait_second.recv().expect("second finished first");
            assert_eq!(grants.load(Ordering::Relaxed), 1);
            assert!(batch.take_next().is_none(), "later results remain private");
            assert!(
                batch.start_next().is_none(),
                "completion cannot reopen admission"
            );
            release_first.send(()).expect("release the first worker");
        });
        assert_eq!(grants.load(Ordering::Relaxed), 2);
        assert_eq!(batch.take_next(), Some((10, 0)));
        assert_eq!(batch.take_next(), Some((11, 1)));
        assert_eq!(batch.take_next(), None);
        drop(batch);

        let serial: FrontierWindow<'_, u64, u64> = admission
            .reserve(12, fixed + slot, minimum, 0, [2u64, 3, 4].into_iter())
            .expect("one parent fits under scratch pressure");
        let parent = serial.start_next().expect("serial fallback starts");
        assert_eq!(*parent.descriptor(), 2);
        assert_eq!(parent.scratch_bytes(), minimum);
        assert!(serial.start_next().is_none());
        grants.fetch_add(1, Ordering::Relaxed);
        parent.complete(2);
        assert_eq!(serial.take_next(), Some((12, 2)));
        drop(serial);

        let pulled = Cell::new(0);
        let descriptors = [2u64, 3, 4].into_iter().map(|parent| {
            pulled.set(pulled.get() + 1);
            parent
        });
        let denied =
            match admission.reserve::<u64, u64>(12, fixed + slot - 1, minimum, 0, descriptors) {
                Err(stop) => stop,
                Ok(_) => panic!("even a serial parent cannot fit"),
            };
        assert_eq!(
            pulled.get(),
            0,
            "scratch refusal cannot start a chargeable trial"
        );
        assert_eq!(denied.allocation_requested, Some(fixed + slot));
        assert!(denied.limit.is_none());
        assert_eq!(
            grants.load(Ordering::Relaxed),
            3,
            "physical refusal spends no grant"
        );
    }
}
