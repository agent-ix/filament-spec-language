// SPDX-License-Identifier: AGPL-3.0-or-later

use crate::analyze_cli_support::{
    analyze, package_selection_named_with_mode, request_members, Workspace, HANDOFF,
};
use crate::model_settle_support::{envelope_at, kernel_case, request, trace_subject};
use filament_exact::{Cancel, Undefined};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::{simulation::model::ModelSystem, temporal::UndefinedCause};
use fsl_replay::{
    CounterexampleKind, ModelCheckItem, ModelCheckOutcome, ModelTraceObservation, ModelTraceValue,
    ReplayLimits, UndefinedLocus,
};
use fsl_replay_base::outcome::counterexample::ModelCounterexampleWireExt;
use fsl_replay_base::test_support::FixtureCheckedCopy;
use ix_trace_rs::trace;
use serde_json::json;

const HELPER: &str = "function q using v(x: Integer): Rational[-4,4;1,4] pure { 1 / x }";
const BOUNDED: &str = r#"
profile t0 = "filament.temporal.event-position.false-extension/v1";
pre CanInc using v on M::Counter::inc { self.value < 3 }
post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }
temporal Reached using t0 over (c: M::Counter) clock "model-steps" on origin {
    always[0,1] holds(q(1 - c.value) >= rational(0,1))
}
temporal Guarded using t0 over (c: M::Counter) clock "model-steps" on origin {
    always[0,1] holds(c.value = 1 or q(1 - c.value) >= rational(0,1))
}
"#;

#[test]
#[trace("FR-128-AC-20", "FR-850-AC-2")]
fn original_kernel_helper_is_undefined_in_bounded_package_analysis_and_cold_replay() {
    let case = kernel_case(BOUNDED, HELPER, &[0]);
    let node = &case.checked.checked().temporal_clauses()[0];
    let claim = fsl_replay::node_occurrence(node);
    let clocks = fsl_replay::spine::request_model_selections(&case.checked)
        .expect("model-step clocks derive from the original model");
    let subject =
        || crate::counter::subject(&case.checked, &case.documents, case.initial.clone(), &["c"]);
    let root = crate::route::TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(subject().simulation, &mut ctx).expect("original native model");
    let letters = system
        .clause_letters_with_context(node, &mut ctx)
        .expect("original authored atom");
    let native = check_model(
        ModelCheckRequest {
            native_execution_limits: Default::default(),
            subject: subject(),
            item: ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            workers: 1,
            temporal_clock_selections: &clocks,
            max_depth: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            limits: Default::default(),
            reductions: Default::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut ctx,
    )
    .expect("native bounded analysis completes");
    let ModelCheckOutcome::Violated { counterexample, .. } = native else {
        panic!("the original native result must be a violation: {native:?}");
    };
    let CounterexampleKind::UndefinedEvaluation(expected) = &counterexample.kind else {
        panic!("the native helper must be undefined: {counterexample:?}");
    };
    assert_eq!(expected.site.position, 1);
    assert!(matches!(&expected.site.locus, UndefinedLocus::Atom(_)));
    assert_eq!(
        expected.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
    assert_eq!(counterexample.prefix.len(), 1);
    assert_eq!(
        counterexample.prefix[0].transition.operation(),
        crate::counter::key("Counter/inc").node.as_str()
    );

    let ws = Workspace::new("bounded-kernel-helper-handoff");
    ws.write("counter.native", &case.unit);
    ws.write("model.json", &case.documents.document);
    let (_, initial) = case
        .documents
        .snapshot_bytes()
        .next()
        .expect("one original snapshot");
    ws.write("start.json", initial);
    let mut members = request_members(Some(json!([
        {"claim":"Reached","kind":"temporal-satisfaction","backend":"en-1"},
        {"claim":"Guarded","kind":"temporal-satisfaction","backend":"en-1"}
    ])));
    members["program"]["source"] = json!({
        "file":"counter.native", "authority":"agent-ix", "identity":"counter",
        "document":"Counter", "formal_revision":1
    });
    let (members, bytes) =
        package_selection_named_with_mode(&ws, &members, "package", CheckMode::Kernel);
    let path = ws.write(
        "analyze-package.json",
        json!({"format":"native-analyze/1","request":members})
            .to_string()
            .as_bytes(),
    );
    let run = analyze(&path);
    let reached = run.item(0);
    assert_eq!(reached["record"]["result"], "refuted", "{}", run.document());
    assert_eq!(
        reached["record"]["cause"]["kind"], "undefined-evaluation",
        "{reached}"
    );
    assert_eq!(
        reached["record"]["cause"]["where"]["position"], 1,
        "{reached}"
    );
    assert_eq!(
        reached["counterexample"]["kind"]["cause"], "division-by-zero",
        "{reached}"
    );
    assert_eq!(
        reached["counterexample"]["prefix"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(reached["replay"]["reproduced"], true, "{reached}");
    assert_eq!(
        run.item(1)["record"]["result"],
        "proved",
        "{}",
        run.document()
    );

    let operations = fsl_replay::OperationIdentities::from_identity_texts(
        counterexample
            .prefix
            .iter()
            .map(|step| step.transition.operation()),
    );
    let written =
        fsl_replay::read_model_counterexample_wire(&reached["counterexample"], &operations)
            .expect("read the original package analysis witness");
    assert_eq!(written.undefined_claim(), Some(&claim));
    assert_eq!(
        written.counterexample().initial_state,
        counterexample.initial_state
    );
    assert_eq!(written.counterexample().prefix, counterexample.prefix);
    assert_eq!(written.counterexample().kind, counterexample.kind);

    // Cold FR-128 recompiles the original source using the function modes in
    // the actual command-emitted package and re-evaluates the original atom.
    let mut wire = request(
        &case.checked,
        &clocks,
        &case.documents.document,
        case.documents.snapshot_bytes(),
        &case.unit,
    );
    let original_bytes =
        std::fs::read(ws.path(&format!("{HANDOFF}/checked-package.json"))).unwrap();
    assert_eq!(original_bytes, bytes);
    wire.package =
        fsl_replay::ReplayPackage::read(&original_bytes, ReplayLimits::default().input_bytes)
            .expect("read the actual emitted Kernel handoff");
    let envelope = envelope_at(
        counterexample.as_ref().fixture_copy(),
        node.identity().clone(),
        claim,
    );
    let replay = crate::model_intake_support::replay_model_trace_with_temporal_selections(
        wire,
        &trace_subject(&case),
        &envelope,
        None,
        &clocks,
        ReplayLimits::default(),
        &Cancel::new(),
    )
    .expect("cold replay of the original package and source");
    let ModelTraceObservation::Reproduced {
        value: ModelTraceValue::Undefined(found),
        trace_position: Some(1),
    } = replay.settlement()
    else {
        panic!("cold replay must reproduce the undefined atom: {replay:?}");
    };
    assert_eq!(found, expected);
}
