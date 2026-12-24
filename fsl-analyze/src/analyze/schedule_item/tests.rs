// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-248's settlement of EN-7's outcome: the checker's recomputation gates
//! every claimed verdict, and an owned stop is retained without copying.

use super::stopped_outcome;
use crate::schedule_source::{
    checked_schedule, claim_key, claim_source, package_of, taskset_source, HEADER,
};
use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_exact::{Cancel, CancelCause, Rational};
use filament_semantic_value::catalog::Category;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_replay::{
    CertificateRefusal, Certification, CheckedSchedule, ClosedFormCheck, ClosedFormDisagreement,
    ClosedFormEvidence, ClosedFormOutcome, ClosedFormScheduleClaim, ClosedFormTask, ExactRational,
    IncompleteCause, InconclusiveCause, JobIterates, ProofBasis, QualifiedName, ScheduleSubject,
    TaskFixpoint, TaskSet, TerminalValue,
};
use fsl_replay::{DisagreementCause, ReplayResultVerdict};
use ix_trace_rs::trace;

fn integer(value: i64) -> Rational {
    fsl_replay_base::test_support::prelude::fixture_rational(value, 1_i64)
}

fn subject() -> ScheduleSubject {
    let task = ClosedFormTask {
        name: fsl_replay_base::test_support::fixture_identifier("task"),
        arrival: Arrival::Periodic { period: integer(4) },
        deadline: integer(4),
        wcet: Wcet::Single(integer(2)),
        priority: Some(1),
        criticality: Criticality::Lo,
        jitter: integer(0),
        blocking: integer(0),
    };
    ScheduleSubject {
        task_set: TaskSet {
            name: QualifiedName::new(vec![fsl_replay_base::test_support::fixture_identifier(
                "set",
            )])
            .unwrap(),
            tasks: vec![task],
        },
        claim: ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority),
    }
}

/// The schedule the checker admits from the source `subject()` is written as.
fn schedule() -> CheckedSchedule {
    checked_schedule(&subject())
}

#[trace("FR-248-AC-6")]
#[test]
fn unexpected_terminal_retention_message_omits_debug_payload() {
    let refusal = super::super::AnalyzeRefusal::ClosedFormRetentionInvariant {
        subject: Box::new(subject()),
        terminal: Box::new(TerminalValue::Tested),
        miss: None,
        accounting: Box::new(Err(
            fsl_replay::outcome::accounting::AccountingError::OutputOwnerRequired,
        )),
    };
    let document = refusal.document_for(fsl_replay::Operation::Analyze);
    let message = document.diagnostics()[0].message();
    assert!(
        message.contains("terminal outcome that does not represent a stop"),
        "{message}"
    );
    assert!(!message.contains("Tested"), "{message}");
    assert!(
        !message.contains('{') && !message.contains('}'),
        "{message}"
    );
}

fn output_owner() -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
    })
}

fn with_storage<T>(bytes: u64, run: impl FnOnce(&fsl_eval::context::EvalContext<'_>) -> T) -> T {
    let cancel = Cancel::new();
    let bounds =
        fsl_replay_spine::route::route_bounds(crate::test_context::value_limits(), &cancel);
    let exec = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            pending_bytes: bytes,
            builder_bytes: bytes,
        },
    );
    run(&exec)
}

fn dynamic_stop() -> ClosedFormOutcome {
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    let lower = match ExactRational::new(integer(0), exec.bounds(), exec.builder()) {
        Ok(value) => value,
        Err(stop) => std::panic::panic_any(stop),
    };
    let upper = match ExactRational::new(integer(1), exec.bounds(), exec.builder()) {
        Ok(value) => value,
        Err(stop) => std::panic::panic_any(stop),
    };
    ClosedFormOutcome::Stopped(IncompleteCause::PrecisionBudget {
        lower: Box::new(lower),
        upper: Box::new(upper),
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
        task: fsl_replay_base::test_support::fixture_identifier("task"),
        jobs: vec![JobIterates(vec![integer(2), integer(last)])],
    }]))
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn retaining_denial_returns_original_native_cause() {
    let ClosedFormOutcome::Stopped(cause) = dynamic_stop() else {
        unreachable!()
    };
    let identity = lower(&cause) as *const ExactRational;
    with_storage(0, |exec| {
        let Err((returned, stop)) =
            TerminalValue::Incomplete(cause).try_split_for_retention(exec.bounds(), exec.builder())
        else {
            panic!("the configured builder bound must refuse retention")
        };
        let TerminalValue::Incomplete(returned) = returned else {
            panic!("the original cause remains owned after refusal")
        };
        assert!(std::ptr::eq(lower(&returned), identity));
        assert!(matches!(
            stop,
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. })
        ));
    });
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
    let ClosedFormOutcome::Stopped(cause) = dynamic_stop() else {
        unreachable!()
    };
    let identity = lower(&cause) as *const ExactRational;
    with_storage(65_536, |exec| {
        let (terminal, native) = TerminalValue::Incomplete(cause)
            .try_split_for_retention(exec.bounds(), exec.builder())
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let (
            TerminalValue::IncompleteShared(terminal_cause),
            TerminalValue::IncompleteShared(native_cause),
        ) = (&terminal, &native)
        else {
            panic!("one shared cause, not a shared whole outcome")
        };
        assert!(std::sync::Arc::ptr_eq(terminal_cause, native_cause));
        assert!(std::ptr::eq(lower(native_cause), identity));
        let second = native
            .try_split_for_retention(exec.bounds(), exec.builder())
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .0;
        assert!(std::ptr::eq(
            second.incomplete_cause().unwrap(),
            terminal.incomplete_cause().unwrap()
        ));
        drop(terminal);
        assert!(std::ptr::eq(
            lower(second.incomplete_cause().unwrap()),
            identity
        ));
    });
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn retaining_fixed_stops_stay_inline_without_storage() {
    with_storage(0, |exec| {
        let stopped = crate::analyze::interrupted_cause(filament_exact::CancelCause::Deadline);
        let (terminal, retained) = TerminalValue::Incomplete(stopped)
            .try_split_for_retention(exec.bounds(), exec.builder())
            .unwrap_or_else(|error| std::panic::panic_any(error));
        assert!(
            matches!(terminal, TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.cause == fsl_foundation::stop_record::StopCause::Deadline)
        );
        assert!(
            matches!(retained, TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if stop.cause == fsl_foundation::stop_record::StopCause::Deadline)
        );
    });
}

#[test]
#[trace("FR-248-AC-1", "FR-248-AC-2")]
fn agreeing_schedulable_settles_certified_and_keeps_its_evidence() {
    let schedule = schedule();
    let original = evidence(2);
    let ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(points)) = &original else {
        unreachable!()
    };
    let points_identity = points.as_ptr();
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    let (terminal, native, _) = schedule
        .settle(original, &exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_parts();
    assert!(matches!(
        terminal,
        TerminalValue::Proved {
            basis: ProofBasis::ClosedForm { .. },
            certification: Certification::Certified
        }
    ));
    let Some(ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(points))) = native
    else {
        panic!("the complete original evidence stays native")
    };
    assert_eq!(points.as_ptr(), points_identity);
}

#[test]
#[trace("FR-248-AC-1", "FR-248-AC-2")]
fn tampered_schedulable_settles_inconclusive_replay_parity() {
    let schedule = schedule();
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    let expected = match schedule.settle(evidence(1), &exec) {
        Ok(settlement) => settlement.into_parts().0,
        Err(stop) => std::panic::panic_any(stop),
    };
    let (terminal, _, _) = schedule
        .settle(evidence(1), &exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_parts();
    assert!(matches!(
        terminal.native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
    ));
    assert_eq!(terminal.category(), expected.category());
}

#[test]
#[trace("FR-248-AC-3")]
fn pre_tripped_cancel_settles_incomplete_cancelled() {
    let schedule = schedule();
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let root = crate::test_context::TestRoot::with_cancel(&cancel);
    let exec = root.exec();
    let (terminal, _, _) = schedule
        .settle(evidence(2), &exec)
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_parts();
    assert!(matches!(
        terminal.native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
}

fn pair_task(name: &str, wcet: i64, period: i64, priority: u64) -> ClosedFormTask {
    ClosedFormTask {
        name: fsl_replay_base::test_support::fixture_identifier(name),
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

fn pair_tasks(second: i64) -> Vec<ClosedFormTask> {
    vec![pair_task("a", 2, 5, 1), pair_task("b", second, 7, 2)]
}

/// The producer's subject of `a` (C 2, T = D 5) over `b` (C `second`,
/// T = D 7), fixed priority: EN-7's input, built as a struct literal.
fn pair(second: i64) -> ScheduleSubject {
    ScheduleSubject {
        task_set: TaskSet {
            name: QualifiedName::new(vec![fsl_replay_base::test_support::fixture_identifier(
                "Pair",
            )])
            .unwrap(),
            tasks: pair_tasks(second),
        },
        claim: ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority),
    }
}

fn analysed(subject: &ScheduleSubject) -> ClosedFormOutcome {
    let cancel = Cancel::new();
    let root = crate::analyze::AnalyzeLimits::published(crate::analyze::DeadlineSupply::Unbounded)
        .route_root(&cancel);
    let exec = root.exec();
    crate::schedulability::analyze(
        subject,
        &crate::schedulability::ScheduleLimits::default(),
        exec.route(),
    )
}

/// One package holding `PairOk` over `b` at WCET 3 (schedulable) and
/// `PairFp` over `b` at WCET 4 (`R_b = 8 > 7`, a miss).
fn pair_package() -> fsl_package::CheckedPackage {
    let mut source = HEADER.to_owned();
    source.push_str(&taskset_source("Pair3", &pair_tasks(3)));
    source.push_str(&taskset_source("Pair4", &pair_tasks(4)));
    let fixed = ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority);
    source.push_str(&claim_source("PairOk", "Pair3", &fixed));
    source.push_str(&claim_source("PairFp", "Pair4", &fixed));
    package_of(&source)
}

fn parity_of(value: &TerminalValue, proved: Category) -> bool {
    matches!(
        value,
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
            DisagreementCause::NoValue { proved: claimed, replayed }
        )) if *claimed == ReplayResultVerdict::from_category(proved)
            && *replayed == ReplayResultVerdict::from_category(Category::Inconclusive)
    )
}

fn chain_start_of_b() -> ClosedFormCheck {
    ClosedFormCheck::Disagrees(ClosedFormDisagreement::Iterate {
        task: fsl_replay_base::test_support::fixture_identifier("b"),
        job: 0,
        index: 0,
    })
}

/// FR-248-AC-6: `PairFp` misses, and the schedulable neighbour's genuine
/// outcome settled for it is `inconclusive`, never `proved`.
#[test]
#[trace("FR-248-AC-6")]
fn a_substituted_schedulable_outcome_does_not_settle_proved() {
    let package = pair_package();
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    let schedule =
        match CheckedSchedule::from_checked(&package, &claim_key(&package, "PairFp"), &exec) {
            Ok(Ok(schedule)) => schedule,
            Ok(Err(refusal)) => panic!("the fixture claim admits: {refusal:?}"),
            Err(stop) => std::panic::panic_any(stop),
        };
    let outcome = analysed(&pair(3));
    assert!(matches!(outcome, ClosedFormOutcome::Schedulable(_)));
    let settlement = match schedule.settle(outcome, &exec) {
        Ok(settlement) => settlement,
        Err(stop) => std::panic::panic_any(stop),
    };
    assert!(
        parity_of(settlement.value(), Category::Success),
        "{:?}",
        settlement.value()
    );
    assert_eq!(settlement.check(), Some(&chain_start_of_b()));
}

/// FR-248-AC-6, mirror: `PairOk` holds, and the neighbour's genuine miss
/// settled for it is `inconclusive`, never `refuted`.
#[test]
#[trace("FR-248-AC-6")]
fn a_substituted_miss_does_not_settle_refuted() {
    let package = pair_package();
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    let schedule =
        match CheckedSchedule::from_checked(&package, &claim_key(&package, "PairOk"), &exec) {
            Ok(Ok(schedule)) => schedule,
            Ok(Err(refusal)) => panic!("the fixture claim admits: {refusal:?}"),
            Err(stop) => std::panic::panic_any(stop),
        };
    let outcome = analysed(&pair(4));
    assert!(matches!(outcome, ClosedFormOutcome::Miss(_)));
    let settlement = match schedule.settle(outcome, &exec) {
        Ok(settlement) => settlement,
        Err(stop) => std::panic::panic_any(stop),
    };
    assert!(
        parity_of(settlement.value(), Category::Violation),
        "{:?}",
        settlement.value()
    );
    assert_eq!(settlement.check(), Some(&chain_start_of_b()));
}

/// FR-248-AC-6: within one package, `PairOk`'s genuine outcome is settled
/// for `PairFp` and the settlement names the claim the checker admitted, so
/// the value cannot be attached to the other item.
#[test]
#[trace("FR-248-AC-6")]
fn the_settlement_names_the_claim_the_checker_admitted() {
    let package = pair_package();
    let (ok, fp) = (claim_key(&package, "PairOk"), claim_key(&package, "PairFp"));
    assert_ne!(ok, fp);
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    let for_fp = match CheckedSchedule::from_checked(&package, &fp, &exec) {
        Ok(Ok(schedule)) => schedule,
        Ok(Err(refusal)) => panic!("the fixture claim admits: {refusal:?}"),
        Err(stop) => std::panic::panic_any(stop),
    };
    let wrong = match for_fp.settle(analysed(&pair(3)), &exec) {
        Ok(settlement) => settlement,
        Err(stop) => std::panic::panic_any(stop),
    };
    assert!(parity_of(wrong.value(), Category::Success));
    assert_eq!(wrong.claim(), &fp);

    let for_ok = match CheckedSchedule::from_checked(&package, &ok, &exec) {
        Ok(Ok(schedule)) => schedule,
        Ok(Err(refusal)) => panic!("the fixture claim admits: {refusal:?}"),
        Err(stop) => std::panic::panic_any(stop),
    };
    let right = match for_ok.settle(analysed(&pair(3)), &exec) {
        Ok(settlement) => settlement,
        Err(stop) => std::panic::panic_any(stop),
    };
    assert!(matches!(
        right.value(),
        TerminalValue::Proved {
            certification: Certification::Certified,
            ..
        }
    ));
    assert_eq!(right.claim(), &ok);
}

#[test]
#[trace("FR-289-AC-3", "FR-248-AC-6")]
fn closed_form_terminal_keeps_native_miss_and_binds_the_original_claim() {
    use fsl_replay::settle::{closed_form_terminal, ClosedFormTerminalRefusal};
    let package = pair_package();
    let ok = claim_key(&package, "PairOk");
    let miss = claim_key(&package, "PairFp");
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    let storage = exec.builder();
    for (claim, subject, expected) in [
        (&ok, pair(3), Category::Success),
        (&miss, pair(4), Category::Violation),
    ] {
        let checked = match CheckedSchedule::from_checked(&package, claim, &exec) {
            Ok(Ok(schedule)) => schedule,
            Ok(Err(refusal)) => panic!("the fixture claim admits: {refusal:?}"),
            Err(stop) => std::panic::panic_any(stop),
        };
        let settlement = match checked.settle(analysed(&subject), &exec) {
            Ok(settlement) => settlement,
            Err(stop) => std::panic::panic_any(stop),
        };
        let (record, outcome) = closed_form_terminal(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-7"),
            claim,
            settlement,
            exec.bounds(),
            storage,
        )
        .unwrap();
        assert_eq!(record.value().category(), expected);
        assert_eq!(
            matches!(outcome, ClosedFormOutcome::Miss(_)),
            expected == Category::Violation
        );
    }
    let checked = match CheckedSchedule::from_checked(&package, &miss, &exec) {
        Ok(Ok(schedule)) => schedule,
        Ok(Err(refusal)) => panic!("the fixture claim admits: {refusal:?}"),
        Err(stop) => std::panic::panic_any(stop),
    };
    let settlement = match checked.settle(analysed(&pair(4)), &exec) {
        Ok(settlement) => settlement,
        Err(stop) => std::panic::panic_any(stop),
    };
    let error = closed_form_terminal(
        fsl_foundation::RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-7"),
        &ok,
        settlement,
        exec.bounds(),
        storage,
    )
    .unwrap_err();
    let ClosedFormTerminalRefusal::ForeignClaim(original) = error else {
        panic!("a foreign checked occurrence refuses before retention");
    };
    assert_eq!(original.claim(), &miss);
    assert!(matches!(original.value(), TerminalValue::Refuted));
}

/// FR-248-AC-5: a claim occurrence the package does not hold is refused as
/// unresolved, and an item whose claim the checker cannot admit settles
/// `Failed` rather than over the producer's subject.
#[test]
#[trace("FR-248-AC-5")]
fn an_occurrence_the_package_lacks_is_unresolved_and_its_item_fails() {
    let package = pair_package();
    let mut other = claim_key(&package, "PairFp");
    other = filament_semantic_value::provenance::OccurrenceKey::new(
        other.node().clone(),
        fsl_replay_base::test_support::fixture_origin("claim", 99),
    );
    let root = crate::test_context::TestRoot::new();
    let exec = root.exec();
    assert!(matches!(
        CheckedSchedule::from_checked(&package, &other, &exec),
        Ok(Err(CertificateRefusal::ClaimRootUnresolved))
    ));

    let selected = match CheckedSchedule::from_checked(&package, &other, &exec) {
        Ok(Ok(selected)) => Some(selected),
        Ok(Err(CertificateRefusal::ClaimRootUnresolved)) => None,
        Ok(Err(refusal)) => panic!("unexpected fixture claim refusal: {refusal:?}"),
        Err(stop) => std::panic::panic_any(stop),
    };
    let item = super::subject_item(
        fsl_foundation::RequestIndex::new(0),
        other,
        pair(3),
        selected,
        "PairFp".to_owned(),
        "ms".to_owned(),
        1_000,
        crate::analyze::AnalyzeLimits::published(crate::analyze::DeadlineSupply::Unbounded),
    );
    let mut owner = output_owner();
    let cancel = Cancel::new();
    let root = crate::test_context::TestRoot::with_cancel(&cancel);
    let exec = root.exec();
    let records = crate::analyze::analyze_items(
        &crate::analyze::Engines::fsl().unwrap(),
        vec![item],
        &cancel,
        &exec,
        Default::default(),
        &mut owner,
    )
    .unwrap();
    let value = records[0]
        .terminal_holder()
        .expect("a terminal record")
        .value();
    assert!(
        matches!(value.native_value(), TerminalValue::Failed),
        "{value:?}"
    );
}
