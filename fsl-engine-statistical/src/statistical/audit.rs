// SPDX-License-Identifier: AGPL-3.0-or-later
//! The committed sample prefix and deterministic interpreter rechecks (FR-1055).

use std::mem::size_of;
use std::num::{NonZeroU64, NonZeroUsize};

use filament_exact::{Stop, StorageLease};
use fsl_eval::simulation::{uniform_choice, ChoicePoint, WeightsRefusal};
use fsl_replay_base::statistical::verdict::TestProvenance;
use ix_trace_rs::implements;

pub use fsl_replay_base::statistical::vocabulary::{AuditDifference, AuditSample};
use fsl_replay_base::statistical::vocabulary::{AuditFault, AuditSampleCount, StatisticalRefusal};

use super::numbers::allocation_stop;
use super::{internal_refusal, Drawn, Flow, Numbers};

/// The sampling route's independent interpreter replay owner.
pub trait InterpreterAudit {
    /// Retain the primary evaluation and its recorded inputs for one logically
    /// merged sample, using the request's storage and value limits.
    ///
    /// The sampler may finish additional draws speculatively. The engine
    /// invokes this method only for the admitted trace-index prefix.
    ///
    /// # Errors
    ///
    /// An allocation, resource or cancellation stop while retaining the record.
    fn record_committed(
        &mut self,
        sample: AuditSample,
        drawn: &Drawn,
        numbers: &Numbers<'_>,
    ) -> Result<(), Stop>;

    /// Re-evaluate the same recorded choices on the interpreter. Compare the
    /// sample's evaluation and all applicable FR-295 parity members.
    ///
    /// # Errors
    ///
    /// The original interpreter stop or the two differing evaluations.
    fn recheck(
        &mut self,
        sample: AuditSample,
        numbers: &Numbers<'_>,
    ) -> Result<(), AuditReplayFailure>;
}

/// A selected sample could not be certified by its interpreter recheck.
#[derive(Debug)]
pub enum AuditReplayFailure {
    /// The recheck exhausted a resource bound or was cancelled.
    Stopped(Stop),
    /// A semantic member of the interpreter and primary evaluations differed.
    Different(Box<AuditDifference>),
}

const fn invalid_count(requested: Option<u64>, available: Option<u64>) -> StatisticalRefusal {
    StatisticalRefusal::AuditCount(AuditSampleCount {
        requested,
        available,
    })
}

#[implements("FR-1055-AC-2")]
pub(super) fn audit_count(
    requested: Option<u64>,
    required: bool,
) -> Result<Option<NonZeroU64>, StatisticalRefusal> {
    match requested.and_then(NonZeroU64::new) {
        None if required || requested.is_some() => Err(invalid_count(requested, None)),
        count => Ok(count),
    }
}

pub(super) struct Audit<'a> {
    count: NonZeroU64,
    replay: &'a mut dyn InterpreterAudit,
}

impl<'a> Audit<'a> {
    pub(super) fn new(
        requested: Option<u64>,
        replay: &'a mut dyn InterpreterAudit,
    ) -> Result<Self, StatisticalRefusal> {
        let count = audit_count(requested, true)?.ok_or_else(|| invalid_count(requested, None))?;
        Ok(Self { count, replay })
    }

    #[implements("FR-1055-AC-2")]
    pub(super) fn admit(&self, available: u64) -> Result<(), StatisticalRefusal> {
        if self.count.get() > available {
            return Err(invalid_count(Some(self.count.get()), Some(available)));
        }
        Ok(())
    }

    #[implements("FR-1055-AC-2")]
    pub(super) fn record(
        &mut self,
        sample: AuditSample,
        drawn: &Drawn,
        numbers: &Numbers<'_>,
    ) -> Result<(), Stop> {
        self.replay.record_committed(sample, drawn, numbers)
    }

    #[implements("FR-1055-AC-2", "FR-1055-AC-3")]
    pub(super) fn recheck(
        &mut self,
        seed: u64,
        tests: &[TestProvenance],
        numbers: &Numbers<'_>,
    ) -> Result<(), Flow> {
        numbers.poll()?;
        // An out-of-range setting is a request refusal, before any recheck.
        for test in tests {
            self.admit(test.traces.count)?;
        }
        for test in tests {
            let eligible =
                usize::try_from(test.traces.count).map_err(|_| allocation_stop(usize::MAX))?;
            let count =
                usize::try_from(self.count.get()).map_err(|_| allocation_stop(usize::MAX))?;
            let (indices, _lease) = select(seed, test.index, eligible, count, numbers)?;
            for index in indices {
                numbers.poll()?;
                let trace = u64::try_from(index)
                    .ok()
                    .and_then(|index| index.checked_mul(test.traces.step))
                    .and_then(|offset| test.traces.first.checked_add(offset))
                    .ok_or_else(|| internal_refusal("audit-selected-trace-is-admitted"))?;
                let sample = AuditSample {
                    seed,
                    test: test.index,
                    trace,
                };
                let rechecked = self.replay.recheck(sample, numbers);
                numbers.poll()?;
                match rechecked {
                    Ok(()) => {}
                    Err(AuditReplayFailure::Stopped(stop)) => return Err(stop.into()),
                    Err(AuditReplayFailure::Different(difference)) => {
                        return Err(StatisticalRefusal::AuditFault(Box::new(AuditFault {
                            sample,
                            difference: *difference,
                        }))
                        .into());
                    }
                }
            }
        }
        Ok(())
    }
}

fn index_buffer(len: usize, numbers: &Numbers<'_>) -> Result<(Vec<usize>, StorageLease), Stop> {
    let bytes = len.saturating_mul(size_of::<usize>());
    let lease = numbers
        .storage()
        .reserve(u64::try_from(bytes).map_err(|_| allocation_stop(bytes))?)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(len)
        .map_err(|_| allocation_stop(bytes))?;
    Ok((values, lease))
}

fn low_bit(index: usize) -> usize {
    index & index.wrapping_neg()
}

/// Select and remove a rank from the ascending set. Each one-based tree
/// entry counts available indices in the interval ending there with length
/// `low_bit(entry)`. Binary descent selects a rank in logarithmic work.
fn remove_rank(tree: &mut [usize], mut rank: usize) -> usize {
    let mut prefix = 0_usize;
    let mut width = 1_usize << (usize::BITS - 1 - tree.len().leading_zeros());
    while width > 0 {
        if let Some(end) = prefix.checked_add(width).filter(|end| *end <= tree.len()) {
            let count = tree[end - 1];
            if count <= rank {
                prefix = end;
                rank -= count;
            }
        }
        width >>= 1;
    }
    let mut end = prefix + 1;
    while let Some(count) = tree.get_mut(end - 1) {
        *count -= 1;
        let Some(next) = end.checked_add(low_bit(end)) else {
            break;
        };
        end = next;
    }
    prefix
}

#[implements("FR-1055-AC-2")]
fn select(
    seed: u64,
    test: u32,
    eligible: usize,
    count: usize,
    numbers: &Numbers<'_>,
) -> Result<(Vec<usize>, StorageLease), Flow> {
    let (mut selected, selected_lease) = index_buffer(count, numbers)?;
    let (mut tree, _tree_lease) = index_buffer(eligible, numbers)?;
    for index in 1..=eligible {
        numbers.poll()?;
        tree.push(low_bit(index));
    }
    for (step, remaining) in (0_u64..).zip((1..=eligible).rev()).take(count) {
        let remaining = NonZeroUsize::new(remaining)
            .ok_or_else(|| internal_refusal("audit-selects-from-nonempty-remaining-samples"))?;
        let at = ChoicePoint {
            seed,
            trace: u64::from(test),
            step,
            choice: 0,
        };
        let rank = uniform_choice(at, remaining, numbers.bounds(), numbers.storage()).map_err(
            |error| match error {
                WeightsRefusal::Stopped(stop) => Flow::from(stop),
                WeightsRefusal::Empty
                | WeightsRefusal::NotPositive { .. }
                | WeightsRefusal::TotalAboveDrawRange(_) => {
                    Flow::from(internal_refusal("audit-unit-weights-admit"))
                }
            },
        )?;
        selected.push(remove_rank(&mut tree, rank));
    }
    selected.sort_unstable();
    Ok((selected, selected_lease))
}
