// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1390: the `execute` row.

use filament_eval::{CallFailure, FamilyOutcome, UnsupportedCause};
use filament_exact::{CancelCause, LimitKind, Outcome, Stop};
use fsl_qualification::{run_case, CaseInput, CaseOutcome, OutcomeKind, Verb};
use ix_trace_rs::trace;

use crate::support::{case_of, diagnostic, outcome_of, written};

/// The typed `CallFailure` of an `execute` case, which must have failed.
fn failure_of(outcome: &CaseOutcome) -> &CallFailure {
    outcome
        .execution()
        .expect("an execute case holds its typed result")
        .result()
        .as_ref()
        .expect_err("the cell's call fails")
}

/// The kernel's actual incomplete arm, rather than its Debug rendering.
fn stop_of(outcome: &CaseOutcome) -> &Stop {
    let evaluated = outcome
        .execution()
        .expect("typed result")
        .result()
        .as_ref()
        .expect("an incomplete evaluation is not a call failure");
    match &evaluated.outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => stop,
        other => panic!("expected the kernel incomplete arm, got {other:?}"),
    }
}

/// FR-564-AC-3: each of `execute`'s seven applicable cells returns its kind,
/// as the typed `execute` result and as the FR-286 document.
#[trace("TC-1390", "FR-564-AC-3", "FR-286-AC-5")]
#[test]
fn execute_returns_each_applicable_kind() {
    let success = outcome_of(Verb::Execute, OutcomeKind::Success);
    assert_eq!(success.exit_code(), 0);
    assert!(success.execution().expect("typed result").result().is_ok());
    let written_success = written(&success);
    assert_eq!(written_success["operation"], "execute");
    assert_eq!(written_success["result"]["kind"], "completed");
    assert_eq!(written_success["result"]["value"]["integer"], "7");

    let refusal = outcome_of(Verb::Execute, OutcomeKind::Refusal);
    assert_eq!(refusal.exit_code(), 20);
    assert!(matches!(failure_of(&refusal), CallFailure::Input(_)));
    assert_eq!(written(&refusal)["category"], "refusal");

    let unsupported = outcome_of(Verb::Execute, OutcomeKind::Unsupported);
    assert_eq!(unsupported.exit_code(), 21);
    assert!(
        matches!(
            failure_of(&unsupported),
            CallFailure::Unsupported(entry) if entry.cause == UnsupportedCause::NotSupplied
        ),
        "{:?}",
        failure_of(&unsupported)
    );
    assert_eq!(written(&unsupported)["category"], "unsupported");

    for (kind, cause, source) in [
        (OutcomeKind::Timeout, CancelCause::Deadline, "deadline"),
        (
            OutcomeKind::Cancellation,
            CancelCause::Requested,
            "requested",
        ),
    ] {
        let cancelled = outcome_of(Verb::Execute, kind);
        assert_eq!(cancelled.exit_code(), 22, "{kind:?}");
        assert!(
            matches!(failure_of(&cancelled), CallFailure::Cancelled(got) if *got == cause),
            "{kind:?}: {:?}",
            failure_of(&cancelled)
        );
        assert_eq!(written(&cancelled)["category"], "incomplete");
        assert_eq!(
            diagnostic(&cancelled),
            ("cancelled".to_owned(), Some(source.to_owned())),
            "{kind:?}"
        );
    }

    let incomplete = outcome_of(Verb::Execute, OutcomeKind::Incomplete);
    assert_eq!(incomplete.exit_code(), 22);
    let incomplete_document = written(&incomplete);
    assert_eq!(incomplete_document["result"]["kind"], "incomplete");
    assert_eq!(
        incomplete_document["result"]["limit"]["field"],
        "value.value_occurrences"
    );
    assert!(matches!(
        stop_of(&incomplete),
        Stop::ValueLimit {
            limit: LimitKind::ValueOccurrences,
            bound: 0,
            ..
        }
    ));

    let fault = outcome_of(Verb::Execute, OutcomeKind::ToolFailure);
    assert_eq!(fault.exit_code(), 30);
    assert!(matches!(failure_of(&fault), CallFailure::Fault(_)));
    assert!(written(&fault)
        .get("result")
        .is_none_or(|result| result.is_null()));
}

/// An integer magnitude bound supplied by the case reaches both execution paths.
#[trace("TC-1390", "FR-286-AC-5")]
#[test]
fn execute_preserves_the_cases_integer_magnitude_bound() {
    let mut case = case_of(Verb::Execute, OutcomeKind::Success);
    let CaseInput::Execute(input) = &mut case.input else {
        panic!("an execute case holds execution input");
    };
    input.unit.bytes = br#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function seven using v(): Integer pure { 3 + 4 }
"#;
    let baseline = run_case(&case).expect("the arithmetic case runs");
    assert_eq!(baseline.exit_code(), 0);
    assert_eq!(written(&baseline)["result"]["value"]["integer"], "7");

    case.parameters.accounting.integer_bits = 0;
    let limited = run_case(&case).expect("the limited case runs");
    assert_eq!(limited.exit_code(), 22);
    assert!(matches!(
        stop_of(&limited),
        Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: 0,
            ..
        }
    ));
    let document = written(&limited);
    assert_eq!(document["result"]["kind"], "incomplete", "{document}");
    assert_eq!(document["result"]["limit"]["field"], "value.integer_bits");
    assert_eq!(document["result"]["limit"]["bound"], "0");
}
