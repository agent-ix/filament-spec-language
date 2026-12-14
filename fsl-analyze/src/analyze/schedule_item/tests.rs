// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-248's settlement of EN-7's outcome: the checker's recomputation gates
//! every claimed verdict, and an owned stop is retained without copying.

use super::{settle_analyzed, stopped_outcome, ClosedFormRetentionError};
use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_exact::{Cancel, CancelCause, Identifier, Integer, Rational};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
use fsl_replay::{
    admit_schedule_subject, admit_task_set, settle, Certification, ClosedFormCheck,
    ClosedFormEvidence, ClosedFormOutcome, ClosedFormScheduleClaim, ClosedFormTask, ExactRational,
    IncompleteCause, InconclusiveCause, JobIterates, ProofBasis, QualifiedName, ScheduleSubject,
    TaskFixpoint, TaskSet, TerminalValue,
};
use ix_trace_rs::trace;

fn integer(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

fn subject() -> ScheduleSubject {
    let task = ClosedFormTask {
        name: Identifier::new("task").unwrap(),
        arrival: Arrival::Periodic { period: integer(4) },
        deadline: integer(4),
        wcet: Wcet::Single(integer(2)),
        priority: Some(1),
        criticality: Criticality::Lo,
        jitter: integer(0),
        blocking: integer(0),
    };
    let set = admit_task_set(
        QualifiedName::new(vec![Identifier::new("set").unwrap()]).unwrap(),
        vec![task],
    )
    .unwrap();
    admit_schedule_subject(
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

fn evidence(last: i64) -> ClosedFormOutcome {
    ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(vec![TaskFixpoint {
        task: Identifier::new("task").unwrap(),
        jobs: vec![JobIterates(vec![integer(2), integer(last)])],
    }]))
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn retaining_denial_returns_original_native_cause() {
    let original = dynamic_stop();
    let identity = lower(original.stopped_cause().unwrap()) as *const ExactRational;
    let mut output = owner(0);
    let ClosedFormRetentionError::OutputAdmission {
        original: returned,
        failure,
    } = settle_analyzed(&subject(), original, &mut output, &Cancel::new())
        .expect_err("retention must precede source allocation")
    else {
        panic!("the configured output limit must refuse retention")
    };
    assert!(std::ptr::eq(
        lower(returned.stopped_cause().unwrap()),
        identity
    ));
    assert!(
        matches!(failure, OutputAdmissionFailure::OutputBytes { limit: 0, consumed: 0, requested } if requested > 0)
    );
    assert_eq!(output.output_bytes(), 0);
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn non_incomplete_retention_terminal_is_returned_as_typed_error() {
    assert!(matches!(
        stopped_outcome(TerminalValue::Refuted).map_err(|terminal| *terminal),
        Err(TerminalValue::Refuted)
    ));
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn retaining_shares_one_original_cause_and_reuses_owner() {
    let original = dynamic_stop();
    let identity = lower(original.stopped_cause().unwrap()) as *const ExactRational;
    let mut output = owner(65536);
    let subject = subject();
    let (terminal, native) =
        settle_analyzed(&subject, original, &mut output, &Cancel::new()).unwrap();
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
        fsl_replay::recompute(&subject, &native, &Cancel::new()),
        ClosedFormCheck::Agrees
    );
    let (second, native) = settle_analyzed(&subject, native, &mut output, &Cancel::new()).unwrap();
    assert_eq!(output.output_bytes(), used);
    assert!(std::ptr::eq(
        second.incomplete_cause().unwrap(),
        terminal.incomplete_cause().unwrap()
    ));
    drop(terminal);
    let moved = settle(&subject, native, &Cancel::new());
    assert!(std::ptr::eq(
        lower(moved.incomplete_cause().unwrap()),
        identity
    ));
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn retaining_fixed_stops_stay_inline_without_storage() {
    let mut output = owner(0);
    let (terminal, native) = settle_analyzed(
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

#[test]
#[trace("FR-248-AC-1", "FR-248-AC-2")]
fn agreeing_schedulable_settles_certified_and_keeps_its_evidence() {
    let subject = subject();
    let original = evidence(2);
    let ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(points)) = &original else {
        unreachable!()
    };
    let points_identity = points.as_ptr();
    let mut output = owner(0);
    let (terminal, native) =
        settle_analyzed(&subject, original, &mut output, &Cancel::new()).unwrap();
    assert!(matches!(
        terminal,
        TerminalValue::Proved {
            basis: ProofBasis::ClosedForm { .. },
            certification: Certification::Certified
        }
    ));
    let ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(points)) = native else {
        panic!("the complete original evidence stays native")
    };
    assert_eq!(points.as_ptr(), points_identity);
    assert_eq!(output.output_bytes(), 0);
}

#[test]
#[trace("FR-248-AC-1", "FR-248-AC-2")]
fn tampered_schedulable_settles_inconclusive_replay_parity() {
    let subject = subject();
    let mut output = owner(0);
    let expected = settle(&subject, evidence(1), &Cancel::new());
    let (terminal, _) =
        settle_analyzed(&subject, evidence(1), &mut output, &Cancel::new()).unwrap();
    assert!(matches!(
        terminal.native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
    ));
    assert_eq!(terminal.category(), expected.category());
}

#[test]
#[trace("FR-248-AC-3")]
fn pre_tripped_cancel_settles_incomplete_cancelled() {
    let subject = subject();
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let mut output = owner(0);
    let (terminal, _) = settle_analyzed(&subject, evidence(2), &mut output, &cancel).unwrap();
    assert!(matches!(
        terminal.native_value(),
        TerminalValue::Incomplete(IncompleteCause::Cancelled { .. })
    ));
}

fn pair_task(name: &str, wcet: i64, period: i64, priority: u64) -> ClosedFormTask {
    ClosedFormTask {
        name: Identifier::new(name).unwrap(),
        arrival: Arrival::Periodic {
            period: integer(period),
        },
        deadline: integer(period),
        wcet: Wcet::Single(integer(wcet)),
        priority: Some(priority),
        criticality: Criticality::Lo,
        jitter: integer(0),
        blocking: integer(0),
    }
}

/// The producer-built subject of `a` (C 2, T = D 5) over `b` (C `second`,
/// T = D 7), fixed priority, written as a struct literal.
fn pair(second: i64) -> ScheduleSubject {
    ScheduleSubject {
        task_set: TaskSet {
            name: QualifiedName::new(vec![Identifier::new("Pair").unwrap()]).unwrap(),
            tasks: vec![pair_task("a", 2, 5, 1), pair_task("b", second, 7, 2)],
        },
        claim: ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority),
    }
}

fn analysed(subject: &ScheduleSubject) -> ClosedFormOutcome {
    crate::schedulability::analyze(
        subject,
        &crate::schedulability::ScheduleLimits::default(),
        &Cancel::new(),
    )
}

/// FR-248-AC-6: the source declares `schedulable PairFp on Pair under
/// fixed_priority;` over `b` with WCET 4, which misses (`R_b = 8 > 7`). A
/// producer that hands the settlement the schedulable neighbour (`b` at WCET
/// 3) and its genuine outcome must not obtain `Proved`.
#[test]
#[trace("FR-248-AC-6")]
fn a_substituted_schedulable_subject_does_not_settle_proved() {
    let substituted = pair(3);
    let outcome = analysed(&substituted);
    assert!(matches!(outcome, ClosedFormOutcome::Schedulable(_)));
    let (terminal, _) =
        settle_analyzed(&substituted, outcome, &mut owner(0), &Cancel::new()).unwrap();
    assert!(
        !matches!(terminal, TerminalValue::Proved { .. }),
        "PairFp misses, so no verdict over the substituted set may prove it: {terminal:?}"
    );
}

/// FR-248-AC-6, mirror: the source declares the schedulable `b` at WCET 3.
/// The producer hands the settlement the missing neighbour (`b` at WCET 4)
/// and its genuine `Miss`, and must not obtain `Refuted`.
#[test]
#[trace("FR-248-AC-6")]
fn a_substituted_missing_subject_does_not_settle_refuted() {
    let substituted = pair(4);
    let outcome = analysed(&substituted);
    assert!(matches!(outcome, ClosedFormOutcome::Miss(_)));
    let (terminal, _) =
        settle_analyzed(&substituted, outcome, &mut owner(0), &Cancel::new()).unwrap();
    assert!(
        !matches!(terminal, TerminalValue::Refuted),
        "PairOk holds, so no verdict over the substituted set may refute it: {terminal:?}"
    );
}
