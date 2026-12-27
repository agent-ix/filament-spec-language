// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-621 selection of the instance record that settles a multi-instance item.
//!
//! Consumers of the base record can use its public failed-result constructor.
//!
//! ```
//! # use ix_trace_rs::trace;
//! # #[trace("FR-289-AC-3")]
//! # fn direct_base_failed_control() {
//! use fsl_foundation::{BackendId, RequestIndex};
//! use fsl_replay_base::proof_result::TerminalRecord;
//!
//! let _ = TerminalRecord::failed(RequestIndex::new(0), BackendId::new("backend"));
//! # }
//! # direct_base_failed_control();
//! ```
//!
//! The base record's general constructor remains crate-private, including
//! when a consumer tries to select a refuted result directly.
//!
//! ```compile_fail,E0624
//! # use ix_trace_rs::trace;
//! # #[trace("FR-289-AC-3")]
//! # fn direct_base_constructor_is_private() {
//! use fsl_foundation::{BackendId, RequestIndex};
//! use fsl_replay_base::proof_result::{TerminalRecord, TerminalValue};
//!
//! let _ = TerminalRecord::with_backend(
//!     RequestIndex::new(0),
//!     BackendId::new("backend"),
//!     TerminalValue::Refuted,
//! );
//! # }
//! # direct_base_constructor_is_private();
//! ```

use std::num::NonZeroUsize;

use filament_exact::Rational;
use ix_trace_rs::implements;

use fsl_replay_base::instance_records::vocabulary::{
    Combined, InstanceRecordStep, InstanceVerdict,
};
pub use fsl_replay_base::instance_records::InstanceRecord;
use fsl_replay_base::proof_result::{Certification, ProofBasis, TerminalValue};

/// The fold read fewer instances than it was given and was not stopped.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the instance fold finished before every instance was pushed")]
pub struct UnfinishedFold;

/// FSpec FR-361 "Instancing" and FR-126 "TP-4 items": the one streaming
/// combination of per-instance verdicts. A refutation wins and stops the
/// loop; a run-level end stops it and reports the first not-proved instance
/// (the stopped one when none), a cancellation reporting itself; otherwise
/// the first not-proved instance settles the item, and when every instance is
/// proved the item holds the proofs in canonical order.
#[derive(Debug)]
pub struct InstanceFold<O> {
    count: usize,
    read: usize,
    proofs: Vec<O>,
    first_not_proved: Option<(usize, O)>,
    settled: Option<Combined<O>>,
}

impl<O> InstanceFold<O> {
    /// A fold over `count` instances in canonical order.
    pub fn new(count: NonZeroUsize) -> Self {
        Self {
            count: count.get(),
            read: 0,
            proofs: Vec::new(),
            first_not_proved: None,
            settled: None,
        }
    }

    /// Take the next instance's verdict.
    #[implements("FR-126-AC-30", "FR-126-AC-31", "FSpec-FR-361-AC-10")]
    pub fn push(&mut self, verdict: InstanceVerdict<O>) -> InstanceRecordStep {
        if self.settled.is_some() {
            return InstanceRecordStep::Stop;
        }
        let index = self.read;
        self.read += 1;
        match verdict {
            InstanceVerdict::Refuted(outcome) => {
                self.settled = Some(Combined::Refuted { index, outcome });
                InstanceRecordStep::Stop
            }
            InstanceVerdict::RunStop { outcome, cancel } => {
                self.settled = Some(match self.first_not_proved.take() {
                    Some((first, kept)) if !cancel => Combined::NotProved {
                        index: first,
                        outcome: kept,
                    },
                    _ => Combined::Stopped { index, outcome },
                });
                InstanceRecordStep::Stop
            }
            InstanceVerdict::NotProved(outcome) => {
                if self.first_not_proved.is_none() {
                    self.first_not_proved = Some((index, outcome));
                }
                InstanceRecordStep::Next
            }
            InstanceVerdict::Proved(outcome) => {
                self.proofs.push(outcome);
                InstanceRecordStep::Next
            }
        }
    }

    /// The item's settlement.
    pub fn finish(self) -> Result<Combined<O>, UnfinishedFold> {
        if let Some(settled) = self.settled {
            return Ok(settled);
        }
        if self.read < self.count {
            return Err(UnfinishedFold);
        }
        Ok(match self.first_not_proved {
            Some((index, outcome)) => Combined::NotProved { index, outcome },
            None => Combined::Proved {
                proofs: self.proofs,
            },
        })
    }
}

/// Select the item record from per-instance records in canonical instance order.
/// A replay-confirmed refutation wins; otherwise the first non-proof wins; if
/// every record proves the item, report the weakest proof basis. A thin user
/// of [`InstanceFold`]: a record is settled per instance, so none is a run
/// stop.
#[implements("FR-621-AC-9", "FR-621-AC-23", "FR-621-AC-24", "FR-621-AC-25")]
#[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
///
/// # Errors
/// The kernel stop comparing two proofs' time horizons under the caller's
/// bounds.
pub fn combine_instance_records<T: InstanceRecord>(
    records: &[T],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<usize, filament_exact::Stop> {
    let Some(count) = NonZeroUsize::new(records.len()) else {
        return Ok(0);
    };
    let mut fold = InstanceFold::new(count);
    for (index, record) in records.iter().enumerate() {
        let verdict = match record.terminal_value().native_value() {
            TerminalValue::Refuted => InstanceVerdict::Refuted(index),
            value if value.proof_view().is_some() => InstanceVerdict::Proved(index),
            _ => InstanceVerdict::NotProved(index),
        };
        if fold.push(verdict) == InstanceRecordStep::Stop {
            break;
        }
    }
    match fold.finish() {
        Ok(Combined::Refuted { outcome, .. } | Combined::NotProved { outcome, .. }) => Ok(outcome),
        Ok(Combined::Stopped { index, .. }) => Ok(index),
        Ok(Combined::Proved { proofs }) => {
            let proofs: Vec<_> = proofs
                .into_iter()
                .filter_map(|index| {
                    let record = records.get(index)?;
                    record
                        .terminal_value()
                        .proof_view()
                        .map(|(basis, certification)| {
                            (basis, certification, record.state_constraint())
                        })
                })
                .collect();
            weakest(&proofs, bounds, storage)
        }
        Err(UnfinishedFold) => Ok(0),
    }
}

enum Bound<'a> {
    Steps(u64),
    Seconds(&'a Rational),
}

fn bound(basis: &ProofBasis) -> Option<Bound<'_>> {
    match basis {
        ProofBasis::BoundedComplete { depth } => Some(Bound::Steps(*depth)),
        ProofBasis::BoundedSolver { horizon, .. } => Some(Bound::Seconds(horizon.seconds())),
        ProofBasis::Checks { .. }
        | ProofBasis::Verus { .. }
        | ProofBasis::Linked { .. }
        | ProofBasis::Exhaustive
        | ProofBasis::ZoneCertified
        | ProofBasis::ExactValue { .. }
        | ProofBasis::ValueBounds { .. }
        | ProofBasis::Inductive { .. }
        | ProofBasis::ClosedForm { .. }
        | ProofBasis::InductiveSolver { .. }
        | ProofBasis::Witness { .. }
        | ProofBasis::Reduced { .. } => None,
    }
}

fn weakness(certification: Certification) -> u8 {
    match certification {
        Certification::Certified => 0,
        Certification::Uncertified => 1,
        Certification::Trusted => 2,
    }
}

fn narrow(kept: &mut Vec<usize>, wanted: impl Fn(usize) -> bool) {
    if kept.iter().any(|index| wanted(*index)) {
        kept.retain(|index| wanted(*index));
    }
}

#[implements("FR-621-AC-25")]
fn weakest(
    proofs: &[(&ProofBasis, Certification, bool)],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<usize, filament_exact::Stop> {
    let Some(worst_certification) = proofs.iter().map(|(_, c, _)| weakness(*c)).max() else {
        return Ok(0);
    };
    let basis = |i: usize| proofs.get(i).map(|(basis, _, _)| *basis);
    let certification = |i: usize| proofs.get(i).map(|(_, certification, _)| *certification);
    let mut kept: Vec<usize> = (0..proofs.len())
        .filter(|&i| certification(i).is_some_and(|c| weakness(c) == worst_certification))
        .collect();
    narrow(&mut kept, |i| basis(i).and_then(bound).is_some());
    let candidates: Vec<_> = kept
        .iter()
        .filter_map(|&i| basis(i).and_then(bound))
        .collect();
    let steps: Vec<_> = candidates
        .iter()
        .filter_map(|b| match b {
            Bound::Steps(n) => Some(*n),
            _ => None,
        })
        .collect();
    let seconds: Vec<_> = candidates
        .iter()
        .filter_map(|b| match b {
            Bound::Seconds(n) => Some(*n),
            _ => None,
        })
        .collect();
    if seconds.is_empty() {
        if let Some(minimum) = steps.iter().min() {
            kept.retain(
                |&i| matches!(basis(i).and_then(bound), Some(Bound::Steps(n)) if n == *minimum),
            );
        }
    } else if steps.is_empty() {
        if let Some(minimum) = least_rational(&seconds, bounds, storage)? {
            kept.retain(
                |&i| matches!(basis(i).and_then(bound), Some(Bound::Seconds(n)) if n == minimum),
            );
        }
    }
    narrow(&mut kept, |i| {
        proofs[i].2 || basis(i).is_some_and(|basis| matches!(basis, ProofBasis::Reduced { .. }))
    });
    Ok(kept.first().copied().unwrap_or(0))
}

/// The least of `values` under the caller's bounds, `None` for none.
fn least_rational<'r>(
    values: &[&'r Rational],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<&'r Rational>, filament_exact::Stop> {
    let mut least: Option<&Rational> = None;
    for value in values {
        let smaller = match least {
            None => true,
            Some(current) => match filament_exact::order_numbers(
                filament_exact::OrderingOperator::Less,
                filament_exact::OrderedOperands::Rationals(value, current),
                bounds,
                storage,
            ) {
                filament_exact::Outcome::Completed(smaller) => smaller,
                filament_exact::Outcome::Stopped(stop) => return Err(stop),
            },
        };
        if smaller {
            least = Some(value);
        }
    }
    Ok(least)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::model_check::state_graph::WitnessSource;
    use fsl_replay_base::proof_result::solver_basis::{SolverHorizon, SolverMethod};
    use fsl_replay_base::proof_result::InconclusiveCause;
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;

    /// Generous bounds and a builder owner that stop nothing.
    fn fixture() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
        use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
        let bounds = Bounds::new(
            ValueLimits {
                integer_bits: 65_536,
                decimal_digits: 65_536,
                scale_expansion: 65_536,
                text_input_bytes: 1_048_576,
                text_scalars: 1_048_576,
                normalized_scalars: 18_874_368,
                unit_edges: 65_536,
                value_occurrences: 1_000_000,
            },
            Cancel::new(),
        );
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 20);
        (bounds, storage)
    }

    /// The combined instance under the fixture bounds.
    fn combine<T: InstanceRecord>(records: &[T]) -> usize {
        let (bounds, storage) = fixture();
        combine_instance_records(records, &bounds, &storage)
            .expect("the fixture bounds stop nothing")
    }

    struct Record {
        value: TerminalValue,
        state_constraint: bool,
    }

    impl InstanceRecord for Record {
        fn terminal_value(&self) -> &TerminalValue {
            &self.value
        }
        fn state_constraint(&self) -> bool {
            self.state_constraint
        }
    }

    fn record(value: TerminalValue) -> Record {
        Record {
            value,
            state_constraint: false,
        }
    }

    #[trace("TC-3219", "FR-621-AC-9")]
    #[test]
    fn refutation_beats_an_earlier_incomplete_record() {
        let records = [
            record(TerminalValue::Inconclusive(InconclusiveCause::NoInstance)),
            record(TerminalValue::Refuted),
        ];
        assert_eq!(combine(&records), 1);
    }

    fn bounded(depth: u64) -> ProofBasis {
        ProofBasis::BoundedComplete { depth }
    }

    fn reduced() -> ProofBasis {
        ProofBasis::Reduced {
            reductions: Vec::new(),
        }
    }

    /// The instance, 0 for `p` and 1 for `q`, a proved item over the two
    /// takes its record from.
    fn pick(p: (ProofBasis, Certification, bool), q: (ProofBasis, Certification, bool)) -> usize {
        let records = [p, q].map(|(basis, certification, state_constraint)| {
            let mut record = record(TerminalValue::Proved {
                basis,
                certification,
            });
            record.state_constraint = state_constraint;
            record
        });
        combine(&records)
    }

    #[trace("TC-3219", "FR-621-AC-25")]
    #[test]
    fn a_proved_item_rests_on_its_weakest_instance() {
        use Certification::{Certified, Trusted, Uncertified};
        let exhaustive = || ProofBasis::Exhaustive;
        let inductive = || ProofBasis::Inductive { depth: 1 };
        let witness = || ProofBasis::Witness {
            sources: vec![WitnessSource::Explored],
        };
        let (bounds, storage) = fixture();
        let solver = ProofBasis::BoundedSolver {
            method: SolverMethod::FlowpipeOutwardRounded,
            horizon: SolverHorizon::new(
                Rational::from_parts(&3_i64.into(), &1_i64.into(), &bounds, &storage)
                    .expect("nonzero"),
                &bounds,
                &storage,
            )
            .expect("a horizon"),
            jumps: 1,
            exhaustive: BTreeSet::new(),
        };
        // (a) to (j) and (l) of FR-621-AC-25, `p` first.
        // (a)
        assert_eq!(
            pick(
                (exhaustive(), Certified, false),
                (exhaustive(), Uncertified, false)
            ),
            1
        );
        // (b)
        assert_eq!(
            pick(
                (bounded(3), Certified, false),
                (exhaustive(), Uncertified, false)
            ),
            1
        );
        // (c)
        assert_eq!(
            pick(
                (exhaustive(), Uncertified, false),
                (exhaustive(), Trusted, false)
            ),
            1
        );
        // (d)
        assert_eq!(
            pick(
                (reduced(), Uncertified, false),
                (bounded(5), Uncertified, false)
            ),
            1
        );
        // (e)
        assert_eq!(
            pick(
                (bounded(5), Uncertified, false),
                (bounded(3), Uncertified, false)
            ),
            1
        );
        // (f)
        assert_eq!(
            pick(
                (exhaustive(), Uncertified, false),
                (reduced(), Uncertified, false)
            ),
            1
        );
        // (g)
        assert_eq!(
            pick(
                (exhaustive(), Certified, false),
                (exhaustive(), Certified, false)
            ),
            0
        );
        // (h)
        assert_eq!(
            pick(
                (exhaustive(), Uncertified, false),
                (inductive(), Uncertified, false)
            ),
            0
        );
        // (i)
        assert_eq!(
            pick(
                (inductive(), Uncertified, false),
                (bounded(5), Uncertified, false)
            ),
            1
        );
        // (j)
        assert_eq!(
            pick(
                (witness(), Certified, false),
                (bounded(5), Certified, false)
            ),
            1
        );
        // (l)
        assert_eq!(
            pick(
                (bounded(5), Uncertified, false),
                (solver, Uncertified, false)
            ),
            0
        );
    }

    #[trace("TC-3219", "FR-621-AC-25")]
    #[test]
    fn a_state_constrained_proof_is_selected_over_an_unconstrained_one() {
        use Certification::Uncertified;

        assert_eq!(
            pick(
                (ProofBasis::Exhaustive, Uncertified, false),
                (ProofBasis::Exhaustive, Uncertified, true),
            ),
            1,
            "FR-621-AC-25(k) selects q's state-constrained proof record"
        );
    }

    #[trace("FR-621-AC-25")]
    #[test]
    fn reduced_proof_is_selected_when_all_instances_prove() {
        let records = [
            record(TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Certified,
            }),
            record(TerminalValue::Proved {
                basis: ProofBasis::Reduced {
                    reductions: Vec::new(),
                },
                certification: Certification::Certified,
            }),
        ];
        assert_eq!(combine(&records), 1);
    }

    #[trace("FR-621-AC-25")]
    #[test]
    fn weaker_certification_is_selected_when_all_instances_prove() {
        let records = [
            record(TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Certified,
            }),
            record(TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Uncertified,
            }),
        ];
        assert_eq!(combine(&records), 1);
    }

    fn push_all(
        verdicts: Vec<InstanceVerdict<&'static str>>,
    ) -> (Vec<InstanceRecordStep>, Combined<&'static str>) {
        let count = NonZeroUsize::new(verdicts.len()).expect("a non-empty instance list");
        let mut fold = InstanceFold::new(count);
        let mut steps = Vec::new();
        for verdict in verdicts {
            let step = fold.push(verdict);
            steps.push(step);
            if step == InstanceRecordStep::Stop {
                break;
            }
        }
        (steps, fold.finish().expect("the fold is settled"))
    }

    /// FSpec FR-361-AC-10: the item is refuted exactly when some instance is
    /// refuted, in both orders, and the first refuted instance is reported.
    #[trace("FR-621-AC-9", "FSpec-TC-290", "FSpec-FR-361-AC-10")]
    #[test]
    fn the_fold_reports_the_first_refuted_instance_in_either_order() {
        use InstanceVerdict::{NotProved, Proved, Refuted};
        let (steps, combined) = push_all(vec![NotProved("x0"), Proved("p1"), Refuted("r2")]);
        assert_eq!(
            steps,
            [
                InstanceRecordStep::Next,
                InstanceRecordStep::Next,
                InstanceRecordStep::Stop
            ]
        );
        assert_eq!(
            combined,
            Combined::Refuted {
                index: 2,
                outcome: "r2"
            }
        );
        let (steps, combined) = push_all(vec![Refuted("r0"), NotProved("x1")]);
        assert_eq!(steps, [InstanceRecordStep::Stop]);
        assert_eq!(
            combined,
            Combined::Refuted {
                index: 0,
                outcome: "r0"
            }
        );
        let (_, combined) = push_all(vec![NotProved("x0"), Refuted("r1")]);
        assert_eq!(
            combined,
            Combined::Refuted {
                index: 1,
                outcome: "r1"
            }
        );
    }

    /// FR-126 "TP-4 items": with no refutation the first not-proved instance
    /// settles the item, and a proof needs every instance proved.
    #[trace("FR-621-AC-9", "FSpec-TC-290", "FSpec-FR-361-AC-10")]
    #[test]
    fn the_fold_settles_the_first_not_proved_instance_or_every_proof() {
        use InstanceVerdict::{NotProved, Proved};
        let (_, combined) = push_all(vec![Proved("p0"), NotProved("x1"), NotProved("x2")]);
        assert_eq!(
            combined,
            Combined::NotProved {
                index: 1,
                outcome: "x1"
            }
        );
        let (_, combined) = push_all(vec![Proved("p0"), Proved("p1")]);
        assert_eq!(
            combined,
            Combined::Proved {
                proofs: vec!["p0", "p1"]
            }
        );
    }

    /// Arch Q1: a run-level end after an earlier not-proved instance reports
    /// that instance; with none earlier it reports the stopped instance; a
    /// cancellation reports itself whatever came before.
    #[trace("FR-621-AC-9", "FSpec-TC-290", "FSpec-FR-361-AC-10")]
    #[test]
    fn a_run_stop_reports_the_first_not_proved_instance_unless_cancelled() {
        use InstanceVerdict::{NotProved, Proved, RunStop};
        let stop = |outcome, cancel| RunStop { outcome, cancel };
        let (steps, combined) = push_all(vec![NotProved("x0"), stop("s1", false), Proved("p2")]);
        assert_eq!(steps, [InstanceRecordStep::Next, InstanceRecordStep::Stop]);
        assert_eq!(
            combined,
            Combined::NotProved {
                index: 0,
                outcome: "x0"
            }
        );
        let (_, combined) = push_all(vec![Proved("p0"), stop("s1", false)]);
        assert_eq!(
            combined,
            Combined::Stopped {
                index: 1,
                outcome: "s1"
            }
        );
        let (_, combined) = push_all(vec![NotProved("x0"), stop("s1", true)]);
        assert_eq!(
            combined,
            Combined::Stopped {
                index: 1,
                outcome: "s1"
            }
        );
    }

    #[test]
    fn a_fold_finished_before_every_instance_is_a_fault() {
        let mut fold = InstanceFold::new(NonZeroUsize::new(2).expect("two"));
        fold.push(InstanceVerdict::Proved("p0"));
        assert_eq!(fold.finish(), Err(UnfinishedFold));
    }
}
