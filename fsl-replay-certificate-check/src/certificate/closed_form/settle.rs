// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-248's verdict map: what a closed-form outcome settles as once the
//! checker has answered.

use filament_exact::Cancel;
use filament_semantic_value::catalog::Category;
use ix_trace_rs::implements;

use crate::certificate::closed_form::recompute::{recompute, ClosedFormCheck};
use crate::certificate::closed_form::task_set::{analysis, ScheduleSubject};
use fsl_replay_base::proof_result::closed_form_outcome::ClosedFormOutcome;
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, TerminalValue,
};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use crate::result::{DisagreementCause, ReplayResultVerdict};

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
    cancel: &Cancel,
) -> TerminalValue {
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
