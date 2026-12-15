// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native allocation refusal of the same history read on both routes.

use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_exact::{Cancel, Value};
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_eval::simulation::model::{
    with_history_update_allocation_probe, ClauseOutcome, ModelSimulationRequest,
};
use fsl_replay::{
    check_simulation_certificate, settle_refinement_safety, CertificateLocus, CertificateRule,
    EvalFailure, EvaluationOutcome, FailedStep, InconclusiveCause, ModelCheckLimits,
    RefinementReplayRequest, ResultLabel, SafetyOutcome, SafetyUndecided, SimulationCertificate,
    TemporalCertificateCheck, TerminalValue, Undetermined,
};
use ix_trace_rs::trace;

use super::{certified, run, run_package, with_package_history};
use crate::refinement_aux::{register_history, Unit, World, LAST, UNLIMITED};
use crate::refinement_auxiliary::{history_row, register_key};

#[global_allocator]
static TEST_ALLOCATOR: fsv_failing_allocator::FailingAllocator =
    fsv_failing_allocator::FailingAllocator;

fn fail_allocation<T>(run: impl FnOnce() -> T) -> (T, usize) {
    let result = with_history_update_allocation_probe(|_| fsv_failing_allocator::arm(0), run);
    let denied = fsv_failing_allocator::disarm().expect("the native allocator denied the request");
    (result, denied)
}

fn assert_allocation(
    unit: &Unit,
    cause: &Undetermined,
    denied: usize,
    origin: &ExpressionOwner,
) -> ExpressionLocation {
    let Undetermined::Mapping(mapping) = cause else {
        panic!("the update records the mapping outcome: {cause:?}");
    };
    assert_eq!(mapping.row, history_row(unit, "captured"));
    assert_eq!(mapping.object, Some(register_key(unit)));
    let EvalFailure::Evaluation(evaluation) = &mapping.cause else {
        panic!("the update was evaluated: {:?}", mapping.cause);
    };
    let ClauseOutcome::Allocation {
        requested,
        location: Some(location),
    } = evaluation.as_ref()
    else {
        panic!("the history read retains its native allocation diagnostic: {evaluation:?}");
    };
    assert_eq!(*requested, denied);
    assert_eq!(&location.origin, origin);
    location.clone()
}

fn assert_route(
    unit: &Unit,
    world: &World<'_>,
    simulation: &ModelSimulationRequest<'_>,
    certificate: &SimulationCertificate,
    origin: &ExpressionOwner,
    run: impl FnOnce() -> SafetyOutcome,
) -> (ExpressionLocation, usize, serde_json::Value) {
    let (outcome, denied) = fail_allocation(run);
    let SafetyOutcome::Undecided {
        cause: SafetyUndecided::Undetermined(cause),
        ..
    } = &outcome
    else {
        panic!("allocation during a history update leaves the safety half undecided: {outcome:?}");
    };
    let decision_location = assert_allocation(unit, cause, denied, origin);
    let cancel = Cancel::new();
    let limits = ModelCheckLimits::default();
    let replay = RefinementReplayRequest {
        subject: certified(world, simulation),
        limits,
        cancel: &cancel,
        retained: None,
    };
    let mut output = crate::analyze_cli_support::output_admission_for_limits(
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
    );
    let record = settle_refinement_safety(outcome, &replay, &mut output)
        .expect("the analyze safety result settles");
    assert_eq!(record.label, ResultLabel::Inconclusive);
    assert!(matches!(
        record.value,
        TerminalValue::Inconclusive(InconclusiveCause::MappingUndetermined)
    ));
    assert!(record.counterexample.is_none());

    let (checked, checker_denied) = fail_allocation(|| {
        check_simulation_certificate(&replay.subject, certificate, &limits, &cancel)
    });
    assert_eq!(checker_denied, denied);
    let checked = checked.expect("the independent checker reads the certificate");
    let TemporalCertificateCheck::Rejected(rejection) = checked else {
        panic!("the checker did not accept the unevaluated step: {checked:?}");
    };
    assert_eq!(rejection.rule, CertificateRule::StepFails);
    let CertificateLocus::SimulationStep {
        verdict: Some(verdict),
        ..
    } = &rejection.at
    else {
        panic!(
            "the independent diagnostic names the refused step: {:?}",
            rejection.at
        );
    };
    let FailedStep::Undetermined(step) = verdict.as_ref() else {
        panic!("the certificate step is undecided: {verdict:?}");
    };
    assert_eq!(step.evaluation(), EvaluationOutcome::Refused);
    assert_eq!(
        assert_allocation(unit, step.cause(), denied, origin),
        decision_location
    );
    (
        decision_location,
        denied,
        serde_json::to_value(rejection.at).expect("the certificate diagnostic encodes"),
    )
}

#[trace("FR-138-AC-11")]
#[test]
fn register_history_preserves_the_native_allocation_refusal_on_both_routes() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!(
        "{LAST}\nhistory Impl::Register.captured : Int[0, 1] = 0 {{\n\
         on Impl::Register::write : 340282366920938463463374607431768211456 mod (x + 2);\n\
         }}"
    )));
    let SafetyOutcome::Holds { certificate, .. } = run(&world) else {
        panic!("the heap-backed history update works before allocation injection");
    };
    let row = world.package().checked().refinements()[0]
        .history()
        .iter()
        .find(|row| row.field() == "captured")
        .expect("the source checked history row");
    let root = row.updates()[0].expression().body().root();
    let mut pending = vec![root];
    let expected = loop {
        let node = pending
            .pop()
            .expect("the history update reads its authored integer");
        if matches!(node.kind(), NodeKind::Literal(CheckedLiteral(Value::Integer(value)))
            if value.copy_footprint().bytes > 0)
        {
            break node.location();
        }
        pending.extend(node.children_iter());
    };
    let (location, source_denied, source_diagnostic) = assert_route(
        &unit,
        &world,
        &world.concrete_request(UNLIMITED),
        &certificate,
        &expected.origin,
        || run(&world),
    );
    assert_eq!(&location, expected);
    let object = unit.concrete_key("Register");
    let operation = unit.concrete_key("Register/write");
    let owner = ExpressionOwner::TypeDeclaration {
        name: format!(
            "refinement RegisterHistory history {}::{}.captured on {}::{}",
            object.package, object.node, operation.package, operation.node
        ),
    };
    with_package_history(&world, |input, refinement| {
        let simulation = ModelSimulationRequest {
            input: input.input(),
            ..world.concrete_request(UNLIMITED)
        };
        let (location, denied, diagnostic) =
            assert_route(&unit, &world, &simulation, &certificate, &owner, || {
                run_package(&world, input, refinement)
            });
        assert!(!location.path().is_empty());
        assert_eq!(denied, source_denied);
        assert_eq!(diagnostic, source_diagnostic);
    });
}
