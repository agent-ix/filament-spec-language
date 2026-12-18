// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native allocation refusal of the same history read on both routes.

use filament_checked::node::NodeKind;
use filament_exact::Cancel;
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
use serde_json::json;

use super::{certified, run, run_package, with_package_history};
use crate::analyze_cli_support::{analyze, request_members, HANDOFF};
use crate::refinement_aux::{register_history, Shape, Unit, World, LAST, UNLIMITED};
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
    assert_eq!(record.label(), ResultLabel::Inconclusive);
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::MappingUndetermined)
    ));
    assert!(record.counterexample().is_none());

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

fn assert_delivered_analysis(unit: &Unit, world: &World<'_>, body: &str, denied: usize) {
    let dir = tempfile::tempdir().expect("a scratch Analyze workspace");
    let write = |name: &str, bytes: &[u8]| {
        let path = dir.path().join(name);
        std::fs::write(&path, bytes).expect("write the Analyze fixture");
        path
    };
    write("program.fsl", unit.text(body).as_bytes());
    let (abstract_model, concrete_model) = unit.model_documents();
    write("spec.json", abstract_model);
    write("model.json", concrete_model);
    let simulation = world.concrete_request(UNLIMITED);
    let concrete_start = &simulation.initial[0];
    let abstract_start = world.abstract_initial();
    write("start.json", &simulation.snapshots[concrete_start]);
    write("spec-start.json", &simulation.snapshots[&abstract_start]);
    let start = json!({"authority": concrete_start.authority, "identity": concrete_start.identity});
    let mut source = request_members(Some(json!([{
        "claim": "RegisterHistory", "kind": "refinement", "temporal": {
            "item_kind": "refinement", "abstract_subject": {"identity": unit.abstract_package,
            "initial_states": [{"authority": abstract_start.authority, "identity": abstract_start.identity}]}
        }
    }])));
    source["models"]
        .as_array_mut()
        .expect("model list")
        .push(json!({
            "format": "semantic-ir/2.0.0", "source": {"file": "spec.json", "authority": "test",
                "identity": "register-spec-model", "document": "RegisterSpec", "formal_revision": 1}
        }));
    source["documents"] = json!([{"file": "start.json"}, {"file": "spec-start.json"}]);
    source["subject"] =
        json!({"initial_states": [start], "universes": [start], "proof_bounds": []});
    let compile = json!({"format":"native-compile/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "program": source["program"], "models": source["models"],
        "handoff": {"directory": HANDOFF, "package_name": "analyze-unit",
            "native_join": {"work_units": 1_u64 << 40, "storage": 1_u64 << 24}}
    }});
    let compile = write("compile.json", compile.to_string().as_bytes());
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&compile))
        .expect("the register program compiles to an Analyze handoff");
    let source_path = write(
        "source-analyze.json",
        json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": source})
            .to_string()
            .as_bytes(),
    );
    source
        .as_object_mut()
        .expect("the request object")
        .remove("program");
    source["package"] = json!({"directory": HANDOFF});
    let package_path = write(
        "package-analyze.json",
        json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": source})
            .to_string()
            .as_bytes(),
    );

    let (source, source_denied) = fail_allocation(|| analyze(&source_path));
    let (package, package_denied) = fail_allocation(|| analyze(&package_path));
    assert_eq!(source_denied, denied);
    assert_eq!(package_denied, denied);
    assert_eq!(source.exit, package.exit);
    let source = source.document();
    let package = package.document();
    for document in [&source, &package] {
        let item = &document["items"][0];
        assert_eq!(item["record"]["result"], "inconclusive", "{document}");
        assert_eq!(
            item["record"]["cause"]["kind"], "mapping-undetermined",
            "{document}"
        );
        assert_eq!(document["diagnostics"], json!([]), "{document}");
        assert!(
            item.get("diagnostics")
                .is_none_or(|diagnostics| diagnostics.as_array().is_some_and(Vec::is_empty)),
            "{item}"
        );
    }
    assert_eq!(source["items"][0]["record"], package["items"][0]["record"]);
    assert_eq!(
        source["items"][0].get("diagnostics"),
        package["items"][0].get("diagnostics")
    );
}

#[trace("FR-138-AC-11")]
#[test]
fn register_history_preserves_the_native_allocation_refusal_on_both_routes() {
    let unit = Unit::registers(&["r"], &["r"], Shape::Heap);
    let body = register_history(&format!(
        "{LAST}\nhistory Impl::Register.captured : Int[0, 1] = 0 {{\n\
         on Impl::Register::write : self.payload mod 2;\n\
         }}"
    ));
    let world = unit.world(&body);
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
            .expect("the history update reads its authored attribute");
        if matches!(node.kind(), NodeKind::Attribute { .. }) {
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
    assert_delivered_analysis(&unit, &world, &body, source_denied);
}
