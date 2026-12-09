// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native source identity and denial controls for closed-form retention.

use super::*;
use crate::certificate::closed_form::outcome::ClosedFormEvidence;
use crate::{
    ClosedFormScheduleClaim, ClosedFormTask, ExactRational, JobIterates, QualifiedName,
    TaskFixpoint, TaskSet,
};
use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_exact::{Identifier, Integer, Rational};
use fsl_foundation::budget::OutputAdmissionLimits;
use ix_trace_rs::trace;

fn integer(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

fn subject() -> ScheduleSubject {
    let name = Identifier::new("task").unwrap();
    let task = ClosedFormTask {
        name,
        arrival: Arrival::Periodic { period: integer(4) },
        deadline: integer(4),
        wcet: Wcet::Single(integer(2)),
        priority: Some(1),
        criticality: Criticality::Lo,
        jitter: integer(0),
        blocking: integer(0),
    };
    let set = TaskSet::new(
        QualifiedName::new(vec![Identifier::new("set").unwrap()]).unwrap(),
        vec![task],
    )
    .unwrap();
    ScheduleSubject::new(
        set,
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority),
    )
    .unwrap()
}

fn owner(bytes: u64) -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        work_units: 1024,
        output_bytes: bytes,
    })
}

fn dynamic_stop() -> ClosedFormOutcome {
    ClosedFormOutcome::Stopped(IncompleteCause::PrecisionBudget {
        lower: Box::new(ExactRational::new(integer(0))),
        upper: Box::new(ExactRational::new(integer(1))),
    })
}

fn lower(cause: &IncompleteCause) -> &ExactRational {
    let IncompleteCause::PrecisionBudget { lower, .. } = cause else {
        panic!("original precision stop")
    };
    lower
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn closed_form_retaining_denial_returns_original_native_cause() {
    let original = dynamic_stop();
    let identity = lower(original.stopped_cause().unwrap()) as *const ExactRational;
    let mut output = owner(0);
    let (returned, failure) = settle_retaining(&subject(), original, &mut output, &Cancel::new())
        .expect_err("retention must precede source allocation");
    assert!(matches!(returned, ClosedFormOutcome::Stopped(_)));
    assert!(std::ptr::eq(
        lower(returned.stopped_cause().unwrap()),
        identity
    ));
    assert_eq!(
        lower(returned.stopped_cause().unwrap()).value(),
        &integer(0)
    );
    assert!(
        matches!(failure, OutputAdmissionFailure::OutputBytes { limit: 0, consumed: 0, requested } if requested > 0)
    );
    assert_eq!(output.output_bytes(), 0);
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn closed_form_retaining_shares_one_original_cause_and_reuses_owner() {
    let original = dynamic_stop();
    let identity = lower(original.stopped_cause().unwrap()) as *const ExactRational;
    let mut output = owner(65536);
    let subject = subject();
    let (terminal, native) =
        settle_retaining(&subject, original, &mut output, &Cancel::new()).unwrap();
    let used = output.output_bytes();
    assert!(used > 0);
    let (
        TerminalValue::IncompleteShared(terminal_cause),
        ClosedFormOutcome::StoppedShared(native_cause),
    ) = (&terminal, &native)
    else {
        panic!("one shared cause, not a shared whole outcome")
    };
    assert!(std::sync::Arc::ptr_eq(terminal_cause, native_cause));
    assert!(std::ptr::eq(lower(native_cause), identity));
    assert_eq!(
        recompute(&subject, &native, &Cancel::new()),
        ClosedFormCheck::Agrees
    );
    let (second, native) = settle_retaining(&subject, native, &mut output, &Cancel::new()).unwrap();
    assert_eq!(
        output.output_bytes(),
        used,
        "reuse already admitted storage on the same owner"
    );
    assert!(std::ptr::eq(
        second.incomplete_cause().unwrap(),
        terminal.incomplete_cause().unwrap()
    ));
    drop(terminal);
    let moved = settle(&subject, native, &Cancel::new());
    assert!(std::ptr::eq(
        moved.incomplete_cause().unwrap(),
        second.incomplete_cause().unwrap()
    ));
    assert!(std::ptr::eq(
        lower(moved.incomplete_cause().unwrap()),
        identity
    ));
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn closed_form_retaining_fixed_stops_stay_inline_without_storage() {
    let mut output = owner(0);
    let (terminal, native) = settle_retaining(
        &subject(),
        ClosedFormOutcome::Stopped(IncompleteCause::TimedOut),
        &mut output,
        &Cancel::new(),
    )
    .unwrap();
    assert!(matches!(
        terminal,
        TerminalValue::Incomplete(IncompleteCause::TimedOut)
    ));
    assert!(matches!(
        native,
        ClosedFormOutcome::Stopped(IncompleteCause::TimedOut)
    ));
    assert_eq!(output.output_bytes(), 0);
}

fn evidence(last: i64) -> ClosedFormOutcome {
    ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(vec![TaskFixpoint {
        task: Identifier::new("task").unwrap(),
        jobs: vec![JobIterates(vec![integer(2), integer(last)])],
    }]))
}

#[test]
#[trace("FR-248-AC-1", "FR-248-AC-2", "FSpec-FR-331-AC-87")]
fn closed_form_retaining_uses_same_classifier_and_keeps_evidence_storage() {
    let subject = subject();
    let cancel = Cancel::new();
    let mut output = owner(0);
    for last in [2, 1] {
        let original = evidence(last);
        let ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(points)) = &original
        else {
            unreachable!()
        };
        let points_identity = points.as_ptr();
        let iterates_identity = points[0].jobs[0].0.as_ptr();
        let expected = settle(&subject, evidence(last), &cancel);
        let (terminal, native) =
            settle_retaining(&subject, original, &mut output, &cancel).unwrap();
        assert_eq!(terminal.category(), expected.category());
        assert_eq!(
            terminal.inconclusive_cause().map(|cause| cause.as_str()),
            expected.inconclusive_cause().map(|cause| cause.as_str())
        );
        if last == 2 {
            assert!(matches!(
                terminal.native_value(),
                TerminalValue::Proved {
                    basis: ProofBasis::ClosedForm { .. },
                    certification: Certification::Certified
                }
            ));
        } else {
            assert!(matches!(
                terminal.native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
            ));
        }
        let ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(points)) = native else {
            panic!("the complete original evidence stays native")
        };
        assert_eq!(points.as_ptr(), points_identity);
        assert_eq!(points[0].jobs[0].0.as_ptr(), iterates_identity);
        assert_eq!(output.output_bytes(), 0);
    }
}
