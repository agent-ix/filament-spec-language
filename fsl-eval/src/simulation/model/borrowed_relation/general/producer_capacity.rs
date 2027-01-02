// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resident custody of the fixed-stride output page and its candidate row.

use super::*;
use fsl_foundation::native_execution_limits::NativeExecutionLimit;

type Occurrence = (u128, u128);

pub(super) fn output_pressure(failure: &ExpansionFailure) -> bool {
    matches!(failure, ExpansionFailure::Stopped(record)
        if matches!(NativeExecutionLimit::from_stop(record),
            Some(NativeExecutionLimit::StagedOutputSlots | NativeExecutionLimit::StagedOutputBytes)))
}

/// The staged parent shares the coordinator's existing producer lease.
/// Growth admits the complete replacement while the old allocation is live.
pub(super) struct StageCapacity<'a> {
    pub(super) usage: &'a mut ResidentUsage,
    pub(super) resize: &'a mut dyn FnMut(ResidentUsage) -> Result<(), ExpansionFailure>,
}

impl StageCapacity<'_> {
    pub(super) fn restore(&mut self, usage: ResidentUsage) -> Result<(), ExpansionFailure> {
        (self.resize)(usage)?;
        *self.usage = usage;
        Ok(())
    }

    pub(super) fn add(&mut self, slots: u128, bytes: u128) -> Result<(), ExpansionFailure> {
        let mut next = *self.usage;
        next.staged_output_slots += slots;
        next.staged_output_bytes += bytes;
        (self.resize)(next)?;
        *self.usage = next;
        Ok(())
    }

    pub(super) fn release(&mut self, slots: u128, bytes: u128) -> Result<(), ExpansionFailure> {
        let mut next = *self.usage;
        next.staged_output_slots -= slots;
        next.staged_output_bytes -= bytes;
        self.restore(next)
    }

    pub(super) fn reserve_merge(&mut self, bytes: u128) -> Result<(), ExpansionFailure> {
        let mut next = *self.usage;
        next.merge_workspace_bytes += bytes;
        self.restore(next)
    }

    pub(super) fn set_merge(&mut self, bytes: u128) -> Result<(), ExpansionFailure> {
        let mut next = *self.usage;
        next.merge_workspace_bytes = bytes;
        self.restore(next)
    }

    pub(super) fn with_transient_merge<T>(
        &mut self,
        visit: impl FnOnce(&mut Self) -> Result<T, ExpansionFailure>,
    ) -> Result<T, ExpansionFailure> {
        let before = self.usage.merge_workspace_bytes;
        let result = visit(self);
        let released = self.set_merge(before);
        let value = result?;
        released?;
        Ok(value)
    }

    pub(super) fn release_merge(&mut self, bytes: u128) -> Result<(), ExpansionFailure> {
        let mut next = *self.usage;
        next.merge_workspace_bytes -= bytes;
        self.restore(next)
    }

    pub(super) fn reserve<T>(
        &mut self,
        buffer: &mut Scratch<T>,
        needed: usize,
        counts_slots: bool,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let previous = buffer.retained_bytes();
        let slots = |bytes| {
            if counts_slots {
                u128::from(bytes) / std::mem::size_of::<T>() as u128
            } else {
                0
            }
        };
        let prior = *self.usage;
        let result = buffer.reserve_admitted(needed, eval, |bytes| {
            self.add(slots(bytes), u128::from(bytes))
        });
        let retained = buffer.retained_bytes();
        let mut current = prior;
        current.staged_output_bytes += u128::from(retained - previous);
        current.staged_output_slots += slots(retained) - slots(previous);
        let released = if *self.usage != current {
            self.restore(current)
        } else {
            Ok(())
        };
        result?;
        released
    }

    pub(super) fn push<T>(
        &mut self,
        buffer: &mut Scratch<T>,
        value: T,
        counts_slots: bool,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        self.reserve(buffer, buffer.len().saturating_add(1), counts_slots, eval)?;
        buffer.push(value, eval)
    }
}

impl FixedStageWorkspace {
    /// The last row is scratch for checking a candidate after the page fills.
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub(super) fn retained_usage(&self) -> ResidentUsage {
        let bytes = u128::from(self.rows.retained_bytes());
        let candidate = bytes.min(self.stride as u128);
        ResidentUsage {
            candidate_tile_rows: u128::from(candidate != 0),
            candidate_tile_bytes: candidate,
            staged_output_slots: self.page_capacity as u128,
            staged_output_bytes: bytes - candidate + u128::from(self.occurrences.retained_bytes()),
            ..ResidentUsage::default()
        }
    }

    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub(super) fn prepare<S: SuccessorSink>(
        &mut self,
        stride: usize,
        positions: usize,
        eval: &EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(), ExpansionFailure> {
        let owner = eval
            .builder()
            .reserve(0)
            .map_err(ExpansionFailure::from_stop)?;
        let new_owner = match &mut self.owner {
            Some(previous) => previous.merge(owner).err(),
            None => Some(owner),
        };
        let target = positions.min(order::WINDOW_EDGES);
        if new_owner.is_none() && self.stride == stride && self.page_capacity >= target {
            sink.resize_producer(self.retained_usage())?;
            self.occurrences.clear();
            return Ok(());
        }
        let retained = self.retained_usage();
        let available = eval.builder().bound().saturating_sub(eval.builder().live());
        let per_position = stride
            .checked_add(std::mem::size_of::<Occurrence>())
            .ok_or_else(allocation::<u8>)?;
        let allowance = usize::try_from(available / 4).unwrap_or(usize::MAX);
        let mut capacity = target.min(allowance.saturating_sub(stride) / per_position);
        if let Some(room) = sink.producer_room() {
            let slots = room
                .staged_output_slots
                .min(room.staged_output_bytes / per_position as u128);
            // Keep the minimum slot request explicit so an empty ledger
            // returns its original slot/byte refusal before the continuation.
            capacity = capacity.min(usize::try_from(slots).unwrap_or(usize::MAX).max(1));
            if new_owner.is_none() && self.stride == stride && self.page_capacity >= capacity {
                sink.resize_producer(retained)?;
                self.occurrences.clear();
                return Ok(());
            }
        }
        loop {
            let bytes = capacity
                .checked_add(1)
                .and_then(|count| count.checked_mul(stride))
                .ok_or_else(allocation::<u8>)?;
            let mut peak = retained;
            peak.candidate_tile_rows += 1;
            peak.candidate_tile_bytes += stride as u128;
            peak.staged_output_slots += capacity as u128;
            peak.staged_output_bytes += capacity as u128 * per_position as u128;
            // Keep both pages admitted until the replacement is ready. A stop
            // at either owner leaves the two original buffers untouched.
            sink.resize_producer(peak)?;
            match Self::allocate(capacity, bytes, eval) {
                Ok((rows, occurrences)) => {
                    self.rows = rows;
                    self.occurrences = occurrences;
                    self.stride = stride;
                    self.page_capacity = capacity;
                    if let Some(owner) = new_owner {
                        self.owner = Some(owner);
                    }
                    return sink.resize_producer(self.retained_usage());
                }
                Err(error) => {
                    sink.resize_producer(retained)?;
                    if capacity == 0 || !reselection::builder_pressure(&error) {
                        return Err(error);
                    }
                    capacity /= 2;
                }
            }
        }
    }

    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    fn allocate(
        capacity: usize,
        bytes: usize,
        eval: &EvalContext<'_>,
    ) -> Result<(Scratch<u8>, Scratch<Occurrence>), ExpansionFailure> {
        let occurrences = Scratch::with_exact_capacity(capacity, eval)?;
        let mut rows = Scratch::with_exact_capacity(bytes, eval)?;
        rows.resize(bytes, 0, eval)?;
        Ok((rows, occurrences))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::test_route::with_ctx;
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentLease,
    };
    use ix_trace_rs::trace;

    struct Owner<'a>(ResidentLease<'a>);

    impl SuccessorSink for Owner<'_> {
        type Error = ExpansionFailure;

        fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), ExpansionFailure> {
            self.0
                .resize(usage)
                .map_err(|record| ExpansionFailure::Stopped(*record))
        }

        fn producer_room(&self) -> Option<ResidentUsage> {
            Some(self.0.available())
        }

        fn observe(
            &mut self,
            _: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            panic!("a capacity check cannot deliver a step")
        }
    }

    #[test]
    #[trace("FR-1070-AC-14", "FR-1097-AC-9")]
    fn fixed_stage_pages_under_shared_slot_and_byte_pressure() {
        with_ctx(|eval| {
            let stride = 16;
            let per_step = stride + std::mem::size_of::<Occurrence>();
            for slots in [1, 3] {
                let limits = NativeExecutionLimitsV1 {
                    candidate_tile_rows: 1,
                    candidate_tile_bytes: stride as u64,
                    staged_output_slots: slots + 1,
                    staged_output_bytes: slots * per_step as u64,
                    merge_workspace_bytes: 0,
                    parent_task_descriptors: 0,
                };
                let budget = NativeExecutionBudget::new(limits);
                let _other = budget
                    .reserve(ResidentUsage {
                        staged_output_slots: 1,
                        ..ResidentUsage::default()
                    })
                    .unwrap();
                let mut owner = Owner(budget.reserve(ResidentUsage::default()).unwrap());
                let mut stage = FixedStageWorkspace::default();
                stage.prepare(stride, 17, eval, &mut owner).unwrap();
                assert_eq!(stage.page_capacity as u64, slots);
                assert_eq!(owner.0.available(), ResidentUsage::default());
                let storage = stage.rows.as_ptr();
                owner.resize_producer(stage.retained_usage()).unwrap();
                stage.prepare(stride, 17, eval, &mut owner).unwrap();
                assert_eq!(stage.rows.as_ptr(), storage);
                assert_eq!(owner.0.available(), ResidentUsage::default());
            }
        });
    }

    #[test]
    #[trace("FR-1070-AC-14", "FR-1097-AC-9")]
    fn fixed_stage_admits_actual_stride_and_slots_before_growth() {
        let stride = 16;
        let count = 1;
        let charged = (stride + std::mem::size_of::<Occurrence>()) * count;
        let exact = NativeExecutionLimitsV1 {
            candidate_tile_rows: 1,
            candidate_tile_bytes: stride as u64,
            staged_output_slots: count as u64,
            staged_output_bytes: charged as u64,
            merge_workspace_bytes: 0,
            parent_task_descriptors: 0,
        };
        with_ctx(|eval| {
            for (resource, limits) in [
                (
                    NativeExecutionLimit::CandidateTileRows,
                    NativeExecutionLimitsV1 {
                        candidate_tile_rows: 0,
                        candidate_tile_bytes: 0,
                        staged_output_slots: 0,
                        staged_output_bytes: 0,
                        ..exact
                    },
                ),
                (
                    NativeExecutionLimit::CandidateTileBytes,
                    NativeExecutionLimitsV1 {
                        candidate_tile_bytes: exact.candidate_tile_bytes - 1,
                        ..exact
                    },
                ),
                (
                    NativeExecutionLimit::StagedOutputSlots,
                    NativeExecutionLimitsV1 {
                        staged_output_slots: exact.staged_output_slots - 1,
                        ..exact
                    },
                ),
                (
                    NativeExecutionLimit::StagedOutputBytes,
                    NativeExecutionLimitsV1 {
                        staged_output_bytes: exact.staged_output_bytes - 1,
                        ..exact
                    },
                ),
            ] {
                let budget = NativeExecutionBudget::new(limits);
                let mut owner = Owner(budget.reserve(ResidentUsage::default()).unwrap());
                let mut stage = FixedStageWorkspace::default();
                let before = eval.builder().live();
                let Err(ExpansionFailure::Stopped(record)) =
                    stage.prepare(stride, count, eval, &mut owner)
                else {
                    panic!("expected an ordered resident refusal");
                };
                assert_eq!(NativeExecutionLimit::from_stop(&record), Some(resource));
                assert_eq!(stage.retained_usage(), ResidentUsage::default());
                assert_eq!(eval.builder().live(), before);
            }
            let budget = NativeExecutionBudget::new(exact);
            let mut owner = Owner(budget.reserve(ResidentUsage::default()).unwrap());
            let mut stage = FixedStageWorkspace::default();
            stage.prepare(stride, count, eval, &mut owner).unwrap();
            let expected = ResidentUsage {
                candidate_tile_rows: 1,
                candidate_tile_bytes: stride as u128,
                staged_output_slots: count as u128,
                staged_output_bytes: charged as u128,
                ..ResidentUsage::default()
            };
            assert_eq!(stage.retained_usage(), expected);
            let retained = eval.builder().live();
            let original = stage.rows.as_ptr();
            let Err(ExpansionFailure::Stopped(record)) =
                stage.prepare(stride + 1, count, eval, &mut owner)
            else {
                panic!("both live candidate rows require admission");
            };
            assert_eq!(
                NativeExecutionLimit::from_stop(&record),
                Some(NativeExecutionLimit::CandidateTileRows)
            );
            assert_eq!(stage.rows.as_ptr(), original);
            assert_eq!(eval.builder().live(), retained);
            assert!(budget.reserve(expected).is_err());
            stage.prepare(stride, count, eval, &mut owner).unwrap();
            assert_eq!(stage.rows.as_ptr(), original);
            drop(stage);
            drop(owner);
            assert!(budget.reserve(expected).is_ok());
        });
    }
}
