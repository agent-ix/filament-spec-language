// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-248's verdict map: what a closed-form outcome settles as once the
//! checker has answered.

use filament_exact::Cancel;
use filament_semantic_value::catalog::Category;
use ix_trace_rs::implements;

use crate::certificate::closed_form::outcome::ClosedFormOutcome;
use crate::certificate::closed_form::recompute::{recompute, ClosedFormCheck};
use crate::certificate::closed_form::task_set::ScheduleSubject;
use crate::proof_result::{
    Certification, IncompleteCause, InconclusiveCause, ProofBasis, TerminalValue,
};
use crate::result::{DisagreementCause, ReplayResultVerdict};

#[cfg(test)]
mod retention_tests;
#[cfg(test)]
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};

/// The terminal value `outcome` settles as once [`recompute`] has checked
/// it (FR-248), so no caller can settle an outcome the checker did not see:
/// `Proved{ClosedForm{analysis}, Certified}` for a schedule the checker
/// agrees with, `Refuted` for a miss it agrees with, `Inconclusive(
/// SufficientTestFailed)` for a failed sufficient test it agrees with,
/// `Inconclusive(ReplayParity)` for any outcome it disagrees with, and
/// `Incomplete` for a stop of EN-7's or of the check.
#[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3")]
pub fn settle(
    subject: &ScheduleSubject,
    outcome: ClosedFormOutcome,
    cancel: &Cancel,
) -> TerminalValue {
    match outcome {
        ClosedFormOutcome::Stopped(cause) => TerminalValue::Incomplete(cause),
        ClosedFormOutcome::StoppedShared(cause) => TerminalValue::IncompleteShared(cause),
        outcome @ ClosedFormOutcome::Schedulable(_) => {
            check_claim(subject, &outcome, Claim::Schedulable, cancel)
        }
        outcome @ ClosedFormOutcome::Miss(_) => check_claim(subject, &outcome, Claim::Miss, cancel),
        outcome @ ClosedFormOutcome::SufficientTestFailed(_) => {
            check_claim(subject, &outcome, Claim::SufficientTestFailed, cancel)
        }
    }
}

/// Settle the original outcome while retaining it for native evidence output.
/// Only an owned, noncopy stop cause requires new admitted source storage.
/// Denial returns the original outcome and original admission failure.
#[allow(
    clippy::result_large_err,
    reason = "Preserve the original native outcome on denial"
)]
#[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3", "FSpec-FR-331-AC-87")]
#[cfg(test)]
pub(crate) fn settle_retaining(
    subject: &ScheduleSubject,
    outcome: ClosedFormOutcome,
    owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<(TerminalValue, ClosedFormOutcome), (ClosedFormOutcome, OutputAdmissionFailure)> {
    match outcome {
        ClosedFormOutcome::Stopped(cause) => {
            match TerminalValue::Incomplete(cause).try_split_for_retention(owner) {
                Ok((terminal, original)) => Ok((terminal, stopped_outcome(original))),
                Err((original, failure)) => Err((stopped_outcome(original), failure)),
            }
        }
        ClosedFormOutcome::StoppedShared(cause) => Ok((
            TerminalValue::IncompleteShared(std::sync::Arc::clone(&cause)),
            ClosedFormOutcome::StoppedShared(cause),
        )),
        outcome @ ClosedFormOutcome::Schedulable(_) => {
            let value = check_claim(subject, &outcome, Claim::Schedulable, cancel);
            Ok((value, outcome))
        }
        outcome @ ClosedFormOutcome::Miss(_) => {
            let value = check_claim(subject, &outcome, Claim::Miss, cancel);
            Ok((value, outcome))
        }
        outcome @ ClosedFormOutcome::SufficientTestFailed(_) => {
            let value = check_claim(subject, &outcome, Claim::SufficientTestFailed, cancel);
            Ok((value, outcome))
        }
    }
}

#[implements("FSpec-FR-331-AC-87")]
#[cfg(test)]
fn stopped_outcome(value: TerminalValue) -> ClosedFormOutcome {
    match value {
        TerminalValue::Incomplete(cause) => ClosedFormOutcome::Stopped(cause),
        TerminalValue::IncompleteShared(cause) => ClosedFormOutcome::StoppedShared(cause),
        _ => unreachable!("the canonical splitter preserves an incomplete source's storage forms"),
    }
}

enum Claim {
    Schedulable,
    Miss,
    SufficientTestFailed,
}

/// Both owning routes use the same claimed-verdict and checker mapping.
#[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3")]
fn check_claim(
    subject: &ScheduleSubject,
    outcome: &ClosedFormOutcome,
    claim: Claim,
    cancel: &Cancel,
) -> TerminalValue {
    let (claimed, agreed) = match claim {
        Claim::Schedulable => (
            Category::Success,
            TerminalValue::Proved {
                basis: ProofBasis::ClosedForm {
                    analysis: subject.analysis(),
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
    match recompute(subject, outcome, cancel) {
        ClosedFormCheck::Agrees => agreed,
        ClosedFormCheck::Cancelled(source) => {
            TerminalValue::Incomplete(IncompleteCause::Cancelled { source })
        }
        // The checker reproduced no value for the evidence, so the replayed
        // verdict is the inconclusive one.
        ClosedFormCheck::Disagrees(_) => TerminalValue::Inconclusive(
            InconclusiveCause::ReplayParity(DisagreementCause::NoValue {
                proved: ReplayResultVerdict::from_category(claimed),
                replayed: ReplayResultVerdict::from_category(Category::Inconclusive),
            }),
        ),
    }
}
