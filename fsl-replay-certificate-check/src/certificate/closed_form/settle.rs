// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-248's verdict map: what a closed-form outcome settles as once the
//! checker has answered.

use filament_semantic_value::catalog::Category;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use ix_trace_rs::implements;

use crate::certificate::closed_form::recompute::{recompute, ClosedFormCheck};
use crate::certificate::closed_form::task_set::{analysis, ScheduleSubject};
use crate::result::{DisagreementCause, ReplayResultVerdict};
use filament_exact::Stop;
use fsl_replay_base::proof_result::closed_form_outcome::ClosedFormOutcome;
use fsl_replay_base::proof_result::{Certification, InconclusiveCause, ProofBasis, TerminalValue};

/// What the checker settled one closed-form outcome as: the verdict, the
/// outcome it recomputed, the check's answer and the claim occurrence of the
/// subject the checker admitted itself. Only
/// [`CheckedSchedule::settle`](super::check::CheckedSchedule::settle) makes one,
/// so a `Proved` or `Refuted` value here is the checker's verdict for that
/// claim (FR-248-AC-6).
#[derive(Debug)]
pub struct ClosedFormSettlement {
    settled: Box<Settled>,
}

/// The members of a [`ClosedFormSettlement`], held behind one box so a
/// denied retention hands the settlement back without moving them.
#[derive(Debug)]
struct Settled {
    value: TerminalValue,
    outcome: Option<ClosedFormOutcome>,
    check: Option<ClosedFormCheck>,
    claim: OccurrenceKey,
}

impl ClosedFormSettlement {
    fn new(settled: Settled) -> Self {
        Self {
            settled: Box::new(settled),
        }
    }

    /// The settled value.
    pub fn value(&self) -> &TerminalValue {
        &self.settled.value
    }

    /// The checker's answer on the outcome; `None` for a stop, which holds no
    /// evidence to check.
    pub fn check(&self) -> Option<&ClosedFormCheck> {
        self.settled.check.as_ref()
    }

    /// The claim occurrence the checker admitted the subject for.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.settled.claim
    }

    /// The value, the outcome it settled (`None` for a stop, whose cause moved
    /// into the value) and the admitted claim.
    pub fn into_parts(self) -> (TerminalValue, Option<ClosedFormOutcome>, OccurrenceKey) {
        let Settled {
            value,
            outcome,
            claim,
            ..
        } = *self.settled;
        (value, outcome, claim)
    }

    /// Consume the checked value while retaining a stopped outcome under the
    /// original output owner. A denial returns this exact checked settlement.
    #[implements("FR-289-AC-3", "FR-248-AC-6", "FSpec-FR-331-AC-87")]
    pub fn into_retained_parts(
        self,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        (TerminalValue, ClosedFormOutcome, OccurrenceKey),
        (Self, fsl_foundation::budget::OutputAdmissionFailure),
    > {
        let Settled {
            value,
            outcome,
            check,
            claim,
        } = *self.settled;
        if let Some(outcome) = outcome {
            return Ok((value, outcome, claim));
        }
        match value.try_split_for_retention(owner) {
            Ok((value, original)) => {
                let outcome = match original {
                    TerminalValue::Incomplete(cause) => ClosedFormOutcome::Stopped(cause),
                    TerminalValue::IncompleteShared(cause) => {
                        ClosedFormOutcome::StoppedShared(cause)
                    }
                    _ => unreachable!("only a checked stop omits its outcome"),
                };
                Ok((value, outcome, claim))
            }
            Err((value, failure)) => Err((
                Self::new(Settled {
                    value,
                    outcome: None,
                    check,
                    claim,
                }),
                failure,
            )),
        }
    }
}

/// The settlement of `outcome` once [`recompute`] has checked it over
/// `subject` (FR-248), so no caller can settle an outcome the checker did not
/// see: `Proved{ClosedForm{analysis}, Certified}` for a schedule the checker
/// agrees with, `Refuted` for a miss it agrees with, `Inconclusive(
/// SufficientTestFailed)` for a failed sufficient test it agrees with,
/// `Inconclusive(ReplayParity)` for any outcome it disagrees with, and
/// `Incomplete` for a stop of EN-7's or of the check. A semantic or physical
/// kernel stop of the check, which has no record, is returned unchanged.
#[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3")]
pub(super) fn settle(
    subject: &ScheduleSubject,
    claim: OccurrenceKey,
    outcome: ClosedFormOutcome,
    exec: &EvalContext<'_>,
) -> Result<ClosedFormSettlement, Stop> {
    let kind = match outcome {
        ClosedFormOutcome::Stopped(cause) => {
            return Ok(stopped(TerminalValue::Incomplete(cause), claim));
        }
        ClosedFormOutcome::StoppedShared(cause) => {
            return Ok(stopped(TerminalValue::IncompleteShared(cause), claim));
        }
        ClosedFormOutcome::Schedulable(_) => Claim::Schedulable,
        ClosedFormOutcome::Miss(_) => Claim::Miss,
        ClosedFormOutcome::SufficientTestFailed(_) => Claim::SufficientTestFailed,
    };
    let (value, check) = check_claim(subject, &outcome, kind, exec)?;
    Ok(ClosedFormSettlement::new(Settled {
        value,
        outcome: Some(outcome),
        check: Some(check),
        claim,
    }))
}

/// The settlement of a stop: it holds no evidence, so nothing is checked.
fn stopped(value: TerminalValue, claim: OccurrenceKey) -> ClosedFormSettlement {
    ClosedFormSettlement::new(Settled {
        value,
        outcome: None,
        check: None,
        claim,
    })
}

enum Claim {
    Schedulable,
    Miss,
    SufficientTestFailed,
}

/// The claimed verdict, kept only when the checker agrees.
#[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3")]
fn check_claim(
    subject: &ScheduleSubject,
    outcome: &ClosedFormOutcome,
    claim: Claim,
    exec: &EvalContext<'_>,
) -> Result<(TerminalValue, ClosedFormCheck), Stop> {
    let (claimed, agreed) = match claim {
        Claim::Schedulable => (
            Category::Success,
            TerminalValue::Proved {
                basis: ProofBasis::ClosedForm {
                    analysis: analysis(subject),
                },
                certification: Certification::Certified,
            },
        ),
        Claim::Miss => (Category::Violation, TerminalValue::Refuted),
        Claim::SufficientTestFailed => (
            Category::Inconclusive,
            TerminalValue::Inconclusive(InconclusiveCause::SufficientTestFailed),
        ),
    };
    let check = recompute(subject, outcome, exec);
    let value = match &check {
        ClosedFormCheck::Agrees => agreed,
        ClosedFormCheck::Stopped(record) => {
            TerminalValue::Incomplete(crate::certificate::exact_ops::stopped_cause(record.clone()))
        }
        // A stop with no record settles nothing: it is the caller's.
        ClosedFormCheck::Kernel(stop) => return Err(stop.clone()),
        // The checker reproduced no value for the evidence, so the replayed
        // verdict is the inconclusive one.
        ClosedFormCheck::Disagrees(_) => TerminalValue::Inconclusive(
            InconclusiveCause::ReplayParity(DisagreementCause::NoValue {
                proved: ReplayResultVerdict::from_category(claimed),
                replayed: ReplayResultVerdict::from_category(Category::Inconclusive),
            }),
        ),
    };
    Ok((value, check))
}
