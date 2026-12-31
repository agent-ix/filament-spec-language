// SPDX-License-Identifier: AGPL-3.0-or-later
//! The canonical order of successful occurrences within one C3 visit.

use std::{cmp::Ordering, sync::Arc};

use filament_exact::StorageLease;
use fsl_eval_kernel::exact_key_index::ExactKeyView;
use ix_trace_rs::implements;

use super::canonical::CanonicalKeyProjection;
use super::{stop, EvalContext, ExpansionFailure, NativeRowOrdinal, BROKEN};

const PREFERRED_MEMORY_BYTES: usize = 32 * 1024;

#[cfg(test)]
thread_local! {
    static MEMORY_BOUND: std::cell::Cell<usize> = const { std::cell::Cell::new(PREFERRED_MEMORY_BYTES) };
}

#[cfg(test)]
pub(super) fn with_memory_bound_for_test<T>(bytes: usize, run: impl FnOnce() -> T) -> T {
    struct Reset(usize);
    impl Drop for Reset {
        fn drop(&mut self) {
            MEMORY_BOUND.set(self.0);
        }
    }
    let _reset = Reset(MEMORY_BOUND.replace(bytes));
    run()
}

pub(super) struct OrderedSuccessors<T> {
    entries: Vec<Successor<T>>,
    resident_bytes: usize,
}

struct Successor<T> {
    transition: Arc<[u8]>,
    occurrence: NativeRowOrdinal,
    original: usize,
    data: T,
    _lease: StorageLease,
}

impl<T> OrderedSuccessors<T> {
    pub(super) fn new() -> Self {
        Self {
            entries: Vec::new(),
            resident_bytes: 0,
        }
    }

    pub(super) fn needs_run(&self, next_payload: usize, eval: &EvalContext<'_>) -> bool {
        #[cfg(test)]
        let preferred = MEMORY_BOUND.get();
        #[cfg(not(test))]
        let preferred = PREFERRED_MEMORY_BYTES;
        let entry = std::mem::size_of::<Successor<T>>().saturating_add(next_payload);
        let needed = entry.saturating_add(super::ordered_runs::OrderedRuns::WORKSPACE_BYTES) as u64;
        !self.entries.is_empty()
            && (self.resident_bytes.saturating_add(entry) > preferred
                || eval.builder().bound().saturating_sub(eval.builder().live()) < needed)
    }

    pub(super) fn account_payload(&mut self, bytes: usize) {
        self.resident_bytes = self.resident_bytes.saturating_add(bytes);
    }

    pub(super) fn into_unsorted(self) -> impl Iterator<Item = (Arc<[u8]>, NativeRowOrdinal, T)> {
        self.entries
            .into_iter()
            .map(|item| (item.transition, item.occurrence, item.data))
    }

    pub(super) fn push(
        &mut self,
        transition: Arc<[u8]>,
        occurrence: NativeRowOrdinal,
        retained_bytes: usize,
        eval: &EvalContext<'_>,
        prepare: impl FnOnce() -> Result<T, ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let bytes = std::mem::size_of::<Successor<T>>()
            .checked_add(retained_bytes)
            .ok_or_else(|| ExpansionFailure::allocation(retained_bytes))?;
        let amount = u64::try_from(bytes).map_err(|_| ExpansionFailure::allocation(bytes))?;
        let lease = eval
            .builder()
            .reserve(amount)
            .map_err(ExpansionFailure::from_stop)?;
        self.entries
            .try_reserve(1)
            .map_err(|_| ExpansionFailure::allocation(bytes))?;
        self.entries.push(Successor {
            transition,
            occurrence,
            original: self.entries.len(),
            data: prepare()?,
            _lease: lease,
        });
        self.account_payload(bytes);
        Ok(())
    }

    /// Resolve post-state ordering only among equal transition labels.
    #[implements("FR-1097-AC-9", "FR-126-AC-26")]
    pub(super) fn publish<E: From<ExpansionFailure>>(
        mut self,
        eval: &mut EvalContext<'_>,
        mut project: impl FnMut(
            &T,
            &mut EvalContext<'_>,
        ) -> Result<CanonicalKeyProjection, ExpansionFailure>,
        mut emit: impl FnMut(T, &Arc<[u8]>, &mut EvalContext<'_>) -> Result<(), E>,
    ) -> Result<(), E> {
        self.entries
            .sort_unstable_by(|left, right| left.transition.cmp(&right.transition));
        for group in self
            .entries
            .chunk_by_mut(|left, right| left.transition == right.transition)
        {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            order_post_keys(group, eval, &mut project)?;
        }
        for item in self.entries {
            emit(item.data, &item.transition, eval)?;
        }
        Ok(())
    }
}

/// Insert each tied label into the ordered prefix, propagating any comparison
/// failure before lending a step to the sink.
fn order_post_keys<T>(
    items: &mut [Successor<T>],
    eval: &mut EvalContext<'_>,
    project: &mut impl FnMut(
        &T,
        &mut EvalContext<'_>,
    ) -> Result<CanonicalKeyProjection, ExpansionFailure>,
) -> Result<(), ExpansionFailure> {
    for next in 1..items.len() {
        let item = &items[next];
        let post = project(&item.data, eval)?;
        let (mut left, mut right) = (0, next);
        while left < right {
            let middle = left + (right - left) / 2;
            let other = &items[middle];
            let other_post = project(&other.data, eval)?;
            let order = compare_post_keys(&post, &other_post, eval)?
                .then_with(|| item.occurrence.cmp(&other.occurrence))
                .then_with(|| item.original.cmp(&other.original));
            if order.is_lt() {
                right = middle;
            } else {
                left = middle + 1;
            }
        }
        items[left..=next].rotate_right(1);
    }
    Ok(())
}

/// Compare the shared projections through bounded read windows. The windows
/// expire with each comparison, leaving the segmented projections as owners.
fn compare_post_keys(
    left: &CanonicalKeyProjection,
    right: &CanonicalKeyProjection,
    eval: &EvalContext<'_>,
) -> Result<Ordering, ExpansionFailure> {
    const WINDOW: usize = 256;
    let left_len = left.exact_len().map_err(|_| stop(BROKEN))?;
    let right_len = right.exact_len().map_err(|_| stop(BROKEN))?;
    let common = left_len.min(right_len);
    let mut left_bytes = [0; WINDOW];
    let mut right_bytes = [0; WINDOW];
    let mut offset = 0;
    while offset < common {
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let requested = (common - offset).min(WINDOW as u64);
        let count = requested as usize;
        let lhs = &mut left_bytes[..count];
        let rhs = &mut right_bytes[..count];
        if left.read_at(offset, lhs).map_err(|_| stop(BROKEN))? != count
            || right.read_at(offset, rhs).map_err(|_| stop(BROKEN))? != count
        {
            return Err(stop(BROKEN));
        }
        let order = lhs[..].cmp(&rhs[..]);
        if order != Ordering::Equal {
            return Ok(order);
        }
        offset += requested;
    }
    Ok(left_len.cmp(&right_len))
}
