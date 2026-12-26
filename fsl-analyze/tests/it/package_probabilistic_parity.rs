// SPDX-License-Identifier: AGPL-3.0-or-later
//! Probabilistic satisfaction retains its source outcome and predicate evaluation from bytes.

use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ReachTarget;
use filament_exact::Value;
use fsl_eval::simulation::model::{ModelEvaluator, ProbabilityPredicateInput};
use fsl_package::{BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows};
use fsl_replay_base::test_support::{fixture_bounds, fixture_origin, fixture_storage};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{
    admit_trace_snapshot, document_reference, DocumentProvision, ObservationLimits,
};
use ix_trace_rs::trace;
use serde_json::json;

fn bounded_object_reference(
    reference: &filament_exact::ObjectReference,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> filament_exact::ObjectReference {
    let universe = filament_exact::UniverseId::construct(
        reference.universe().root_type().clone(),
        bounds,
        storage,
    )
    .expect("the fixture universe fits route bounds");
    let object_type = reference
        .object_type()
        .checked_copy(bounds, storage)
        .expect("the fixture object type fits route bounds");
    let object = filament_exact::ObjectId::construct(
        reference.object().as_str().to_owned(),
        bounds,
        storage,
    )
    .expect("the fixture object identity fits route bounds");
    filament_exact::ObjectReference::construct(universe, object_type, object, bounds, storage)
        .expect("the fixture object reference fits route bounds")
}

use crate::analyze_cli_support::{
    analyze, label, package_selection, request_over, Workspace, HANDOFF,
};

const LINK_UNIT: &str =
    include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native");
const LINK_MODEL: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
const LINK_START: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
const EVENTUALLY: &str =
    "probabilistic Eventually using inf on M over (m: M::Msg) under Even on origin \
     { probability >= rational(9, 10) [ eventually holds(m.delivered) ] }";

pub(super) fn read_package_claim(
    bare: &BarePackage<'_>,
    name: &str,
    preparation: &mut fsl_package::input_preparation::InputPreparation<'_>,
) -> filament_checked::model::probabilistic::CheckedProbabilisticClaim {
    let selected = fsl_package::AnalysisView::claim_name(bare, name)
        .expect("the package names its probabilistic claim");
    let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
        bare.node_key(&selected.declaration, fixture_bounds(), fixture_storage())
            .expect("bounded structural key")
            .expect("the claim has a structural key"),
        fixture_origin("claim", selected.occurrence.ordinal),
    );
    let timed_keys = fsl_package_base::wire_id::WireGraph::try_of_admitted_package_native(
        bare.package(),
        preparation,
    )
    .expect("the original graph prepares");
    let timed_nodes =
        fsl_package::TimedModelNodes::from_admitted_funded(bare.package(), preparation)
            .expect("the original timed projection prepares");
    let form = bare
        .probability_claim_form(&occurrence, &timed_nodes, &timed_keys, preparation)
        .expect("the exact eventuality form reads from the package");
    let (claim, _) = fsl_semantics::check::package_claim(form);
    assert_eq!(claim.occurrence(), Some(&occurrence));
    claim
}

pub(super) fn assert_predicate_parity(
    expected: &filament_eval::Evaluation,
    actual: &filament_eval::Evaluation,
) {
    assert!(matches!(
        &expected.outcome,
        filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
            Value::Boolean(false)
        ))
    ));
    assert_eq!(
        format!("{:?}", actual.outcome),
        format!("{:?}", expected.outcome)
    );
    assert_eq!(actual.location, expected.location);
}

/// A finite-window probability formula retains its exact source outcome
/// after the source files have been removed.
#[trace("FR-940-AC-58")]
#[test]
fn a_bounded_probability_package_form_settles_without_sources() {
    let ws = Workspace::new("probabilistic-package-bounded");
    let unit = LINK_UNIT.replace(
        "profile inf = \"filament.temporal.infinite-trace/v1\";",
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";",
    );
    let path = request_over(
        &ws,
        &format!(
            "{unit}\nprobabilistic Bounded using ev on M over (m: M::Msg) under every scheduler on origin \
            {{ probability >= rational(9, 10) [ eventually[0,2] holds(m.delivered) ] }}\n"
        ),
        LINK_MODEL,
        &[LINK_START.to_vec()],
        json!({"items": [{"claim": "Bounded", "kind": "probabilistic-satisfaction",
            "probabilistic": {"evidence": "exact"}}]}),
    );
    let source = analyze(&path);
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(source.item(0)["record"]["backend"], "en-5");
    let request: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).expect("source request"))
            .expect("request JSON");
    let (members, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("delete source program");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("delete retained sources");
    let package = analyze(
        &ws.write(
            "bounded-package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    let document = package.document();
    assert_eq!(package.exit, 0, "{document}");
    assert_eq!(package.item(0), source.item(0));
    assert_eq!(document["diagnostics"], source.document()["diagnostics"]);
}

fn assert_missing_profile_without_sources(ws: &Workspace, members: &serde_json::Value) {
    let (members, _) = package_selection(ws, members);
    std::fs::remove_file(ws.path("program.fsl")).expect("delete source program");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("delete retained sources");
    let package = analyze(
        &ws.write(
            "excluded-package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    let document = package.document();
    assert_eq!(package.exit, 21, "{document}");
    assert_eq!(document["diagnostics"][0]["code"], "unsupported_construct");
    assert_eq!(document["diagnostics"][0]["cause"], "not-yet-implemented");
    assert!(
        document["diagnostics"][0]["message"]
            .as_str()
            .is_some_and(|message| message.contains("missing-claim-profile")),
        "{document}"
    );
    // FR-940 Behavior retains the selected refusal without evaluated evidence.
    let items = document["items"].as_array().expect("an items array");
    assert_eq!(items.len(), 1);
    let item = &items[0];
    assert_eq!(item["request_index"], 0);
    assert_eq!(item["claim_name"], "Eventually");
    assert_eq!(item["category"], "unsupported");
    assert_eq!(item.get("request"), Some(&serde_json::Value::Null));
    assert_eq!(item["record"]["result"], "unsupported");
    assert_eq!(item["record"]["settled_by"], "disposition");
    for field in ["certificate", "counterexample", "measurement", "replay"] {
        assert!(item.get(field).is_none());
    }
    assert!(document.get("certificate").is_none());
    assert!(document.get("counterexample").is_none());
}

/// The unbounded exact-form derivation never authorizes a statistical item.
#[trace("FR-940-AC-6", "FR-741-AC-4", "FSpec-FR-641-AC-3")]
#[test]
fn a_statistical_package_item_refuses_the_missing_claim_profile() {
    let ws = Workspace::new("probabilistic-package-statistical-refusal");
    let path = request_over(
        &ws,
        &format!("{LINK_UNIT}\n{EVENTUALLY}\n"),
        LINK_MODEL,
        &[LINK_START.to_vec()],
        json!({"items": [{"claim": "Eventually", "kind": "probabilistic-satisfaction",
            "probabilistic": {"evidence": "statistical", "method": {"type": "okamoto"},
                "seed": "0", "max_witnesses": 0}}]}),
    );
    let source = analyze(&path);
    assert_eq!(source.exit, 21, "{}", source.document());
    assert_eq!(label(&source.item(0)), "unsupported");
    assert!(source.item(0).to_string().contains("exact-only-form"));
    assert!(source.item(0).get("measurement").is_none());
    let request: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).expect("source request"))
            .expect("request JSON");
    assert_missing_profile_without_sources(&ws, &request["request"]);
}

/// AC-39's admitted exact forms preserve the complete source item after
/// removing source files, including the independently accepted certificate.
#[trace("FR-940-AC-39", "FR-741-AC-2")]
#[test]
fn exact_probability_forms_preserve_the_source_item_without_sources() {
    for (name, profile, body) in [
        (
            "Compare",
            "ev",
            "probability >= 0.5 [ steps from holds(true) until holds(m.delivered) within 2 <= 2 ]",
        ),
        (
            "Quantile",
            "ev",
            "quantile 0.4 of (steps from holds(true) until holds(m.delivered) within 4) <= 3",
        ),
        (
            "Mean",
            "ev",
            "mean of (fraction holds(m.delivered) over [0, 2]) >= 0.1",
        ),
        (
            "LongRun",
            "inf",
            "long_run_fraction holds(m.delivered) >= rational(391, 400)",
        ),
        (
            "LongRunEv",
            "ev",
            "long_run_fraction holds(m.delivered) >= rational(391, 400)",
        ),
        ("Always", "inf", "probability >= rational(9,10) [ always holds(m.attempts <= 2) ]"),
        ("Until", "inf", "probability >= rational(9,10) [ holds(not m.delivered) until holds(m.delivered) ]"),
        ("Reward", "inf", "expected accumulate cost until holds(m.delivered or m.attempts = 2) <= rational(6,5)"),
        ("Accumulate", "ev", "quantile 0.4 of (accumulate cost from holds(true) until holds(m.delivered) within 4) <= 3"),
        ("WeightedMean", "ev", "mean of (fraction holds(not m.delivered) over [0,2] weighted by cost) >= rational(9,10)"),
        ("WeightedLongRun", "inf", "long_run_fraction holds(m.delivered) weighted by cost >= rational(391,400)"),
    ] {
        let ws = Workspace::new(&format!("probabilistic-package-excluded-{name}"));
        let unit = LINK_UNIT.replace(
            "profile inf = \"filament.temporal.infinite-trace/v1\";",
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile ev = \"filament.temporal.event-position.false-extension/v1\";",
        );
        let path = request_over(
            &ws,
            &format!(
                "{unit}\nprobabilistic {name} using {profile} on M over (m: M::Msg) under Even on origin {{ {body} }}\n"
            ),
            LINK_MODEL,
            &[LINK_START.to_vec()],
            json!({"items": [{"claim": name, "kind": "probabilistic-satisfaction",
                "probabilistic": {"evidence": "exact"}}]}),
        );
        let source = analyze(&path);
        assert_eq!(source.exit, 0, "{name}: {}", source.document());
        assert_eq!(
            label(&source.item(0)),
            "proved",
            "{name}: {}",
            source.document()
        );
        assert_eq!(source.item(0)["record"]["backend"], "en-5", "{name}");
        assert_eq!(source.item(0)["certificate"]["accepted"], true, "{name}");
        let request: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&path).expect("source request"))
                .expect("request JSON");
        let (members, _) = package_selection(&ws, &request["request"]);
        std::fs::remove_file(ws.path("program.fsl")).expect("delete source program");
        std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
            .expect("delete retained sources");
        let package = analyze(&ws.write(
            "exact-package.json",
            json!({"format": "native-analyze/1", "request": members}).to_string().as_bytes(),
        ));
        assert_eq!(package.exit, source.exit, "{name}: {}", package.document());
        assert_eq!(package.item(0), source.item(0), "{name}");
        assert_eq!(package.document()["diagnostics"], source.document()["diagnostics"], "{name}");
    }
}

fn paired_model_case(model: &crate::prob_world::Model, name: &str, exit: i32) -> serde_json::Value {
    let (unit, document) = model.unit_and_document();
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "start"},
        "observation": "current", "model": {"identity": model.package},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": model.ident(model.population), "complete": true,
            "objects": [{"key": model.key, "type": model.ident(model.object), "fields": model.initial}]}],
    }).to_string().into_bytes();
    paired_input_case(&unit, &document, snapshot, name, exit)
}

fn paired_input_case(
    unit: &str,
    document: &[u8],
    snapshot: Vec<u8>,
    name: &str,
    exit: i32,
) -> serde_json::Value {
    let ws = Workspace::new(&format!("probabilistic-package-named-{name}"));
    let path = request_over(
        &ws,
        unit,
        document,
        &[snapshot],
        json!({"items": [{"claim": name, "kind": "probabilistic-satisfaction", "probabilistic": {"evidence": "exact"}}]}),
    );
    let source = analyze(&path);
    assert_eq!(source.exit, exit, "{name}: {}", source.document());
    let request: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let (members, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    let package = analyze(
        &ws.write(
            "package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(package.exit, exit, "{name}: {}", package.document());
    assert_eq!(package.item(0), source.item(0), "{name}");
    assert_eq!(
        package.document()["diagnostics"],
        source.document()["diagnostics"],
        "{name}"
    );
    source.item(0).clone()
}

/// The timed measure route uses the same admitted claim list on both inputs.
#[trace("FR-940-AC-39", "TC-2169")]
#[test]
fn timed_steps_and_elapsed_measure_events_preserve_the_source_certificate() {
    for form in [
        "probability >= 0.5 [ steps from holds(true) until holds(c.late) within 5 ms <= 2 ]",
        "probability >= 0.5 [ elapsed from holds(true) until holds(c.late) within 5 ms <= 3 ms ]",
    ] {
        let body = format!(
            "dimension Time; unit ms : Time = rational(1,1);\n\
             time M dense unit ms;\n\
             pre Send using v on M::Call::send {{ not self.late and self.x >= 1 ms }}\n\
             post Sent using v on M::Call::send {{ self.late = not lost and self.x = 0 ms }}\n\
             random M::Call::send(lost) ~ {{ true:1, false:9 }};\n\
             time invariant Deadline when {{ not self.late }} {{ self.x <= 2 ms }}\n\
             probabilistic Q using ev on M over (c:M::Call) under every scheduler on origin {{ {form} }}"
        );
        let unit = crate::timed_world::unit_text(
            "test/timed",
            "profile ev = \"filament.temporal.timed/v1\";\n",
            &body,
        );
        let mut document: serde_json::Value = serde_json::from_slice(
            &crate::timed_world::document(&["x"], &[("send", &["late", "x"])]),
        )
        .expect("the timed model is JSON");
        let call = document["types"]
            .as_array_mut()
            .expect("types")
            .iter_mut()
            .find(|ty| ty["kind"]["name"] == "object_type")
            .expect("Call");
        call["operations"][0]["params"] = json!([{
            "identity": format!("{}/lost", crate::timed_world::ident("Call/send")),
            "name":"lost", "typeRef":"ix://filament/native/Boolean",
            "presence":"required", "nullable":false, "defaultKind":"none",
            "multiplicity":{"lower":1,"upper":1,"ordered":false,"unique":true},
            "origin":{"source":{"sourceIdentity":crate::timed_world::ident("spec"),
                "path":"spec.fspec","startLine":1,"startColumn":1}}
        }]);
        let snapshot = json!({
            "format":"filament.state.snapshot/v1",
            "identity":{"authority":"test","identity":"start"},
            "observation":"current", "model":{"identity":crate::timed_world::PACKAGE},
            "anchor":{"kind":"initialization","name":"start"},
            "populations":[{"population":crate::timed_world::ident("calls"),"complete":true,
                "objects":[{"key":"c","type":crate::timed_world::ident("Call"),
                    "fields":{"phase":{"integer":"0"},"inflight":{"boolean":false},
                        "late":{"boolean":false},"retried":{"boolean":false}}}]}]
        })
        .to_string()
        .into_bytes();
        let item = paired_input_case(
            &unit,
            &serde_json::to_vec(&document).unwrap(),
            snapshot,
            "Q",
            0,
        );
        assert_eq!(item["certificate"]["accepted"], true, "{item}");
    }
}

fn retry_model(body: &str) -> crate::prob_world::Model {
    crate::prob_world::Model {
        package: "test/retry",
        object: "Msg",
        population: "msgs",
        key: "m",
        integers: vec![],
        fields: vec![("delivered", crate::prob_world::BOOLEAN.to_owned())],
        operations: vec![crate::prob_world::Operation {
            name: "try",
            parameters: vec![("lost", crate::prob_world::BOOLEAN.to_owned())],
            modifies: vec!["delivered"],
            deletes: false,
        }],
        body: format!(
            "pre Ready using v on M::Msg::try {{ not self.delivered }}\n\
            post Tried using v on M::Msg::try {{ self.delivered = not lost }}\n\
            random Msg::try(lost) ~ {{ true: 1, false: 1 }};\n\
            workload Even on M {{ weight Msg::try = 1; }}\n\
            terminal Done using v on M when {{ self.delivered }};\n\
            probabilistic Q using ev on M over (m: M::Msg) under Even on origin {{ {body} }}"
        ),
        initial: json!({"delivered": {"boolean": false}}),
    }
}

/// Retry reaches delivery within two steps with mass 1/2 + 1/4 = 3/4.
/// Across positions 0,1,2 the expected delivered fraction is (0+1/2+3/4)/3 = 5/12.
#[trace("FR-940-AC-39", "FR-1043-AC-1", "FR-1043-AC-5", "TC-3152")]
#[test]
fn retry_quantile_event_and_mean_preserve_hand_values_on_both_routes() {
    for (body, numerator, denominator) in [
        (
            "quantile 0.5 of (steps from holds(true) until holds(m.delivered) within 4) <= 2",
            "3",
            "4",
        ),
        (
            "probability >= 0.7 [ steps from holds(true) until holds(m.delivered) within 4 <= 2 ]",
            "3",
            "4",
        ),
        (
            "mean of (fraction holds(m.delivered) over [0,2]) >= rational(2,5)",
            "5",
            "12",
        ),
    ] {
        let item = paired_model_case(&retry_model(body), "Q", 0);
        assert_eq!(
            item["record"]["basis"]["value"],
            json!({"numerator": numerator, "denominator": denominator}),
            "{item}"
        );
        assert_eq!(item["certificate"]["accepted"], true, "{item}");
    }
    paired_model_case(
        &retry_model("mean of (fraction holds(m.delivered) over [0,2]) >= rational(1,2)"),
        "Q",
        10,
    );
}

/// FR-1043's exact service convolution is 24233/25000 at 5 ms.
#[trace("FR-940-AC-39", "FR-1043-AC-4", "TC-2066")]
#[test]
fn service_reward_quantile_preserves_quantity_and_refutation_from_package_nodes() {
    for (threshold, exit) in [("5 ms", 0), ("0.005 s", 0), ("2 ms", 10)] {
        let claim = format!("probabilistic Q using ev on M over (s: M::Server) under Steady on origin {{ quantile 0.95 of (accumulate duration from holds(s.phase = 1) until holds(s.phase = 2) within 10) <= {threshold} }}");
        let mut model = crate::prob_world::quantity_service("1 ms:90,3 ms:7,12 ms:3", &claim);
        model.body = model.body.replace(
            "random Server::attempt(ok) ~ { true: 1 };",
            "random Server::attempt(ok) ~ { true: 98, false: 2 };",
        );
        let item = paired_model_case(&model, "Q", exit);
        if exit == 0 {
            assert_eq!(
                item["record"]["basis"]["value"],
                json!({"numerator": "24233", "denominator": "25000"}),
                "{item}"
            );
        }
    }
}

#[trace("FR-940-AC-39", "FR-1043-AC-11", "TC-3152")]
#[test]
fn the_package_replays_the_zero_weight_fraction_value_cause() {
    let mut model = crate::prob_world::coin("probabilistic Q using ev on M over (c:M::Coin) under Even on origin { mean of (fraction holds(c.v = 0) over [0,0] weighted by R) >= rational(1,2) }");
    model.body.push_str("\nreward R on Coin::drop = 0;\n");
    let item = paired_model_case(&model, "Q", 10);
    assert_eq!(
        item["counterexample"]["evidence"]["undefined"]["cause"], "division-by-zero",
        "{item}"
    );
    assert_eq!(
        item["counterexample"]["evidence"]["undefined"]["where"]["position"], 1,
        "{item}"
    );
}

/// The worst scheduler chooses send_b: cost 1 plus failure 1/5 times one
/// further send, exactly 6/5, with the terminal reached almost surely.
#[trace("FR-940-AC-39", "FR-195-AC-2", "FR-198-AC-2", "TC-633")]
#[test]
fn the_expected_reward_package_retains_the_hand_derived_scheduler_maximum() {
    let model = crate::prob_world::link("probabilistic Q using inf on M over (m:M::Msg) under every scheduler on origin { expected accumulate cost until holds(m.delivered or m.attempts = 2) <= rational(6,5) }");
    let item = paired_model_case(&model, "Q", 0);
    assert_eq!(
        item["record"]["basis"]["value"],
        json!({"numerator": "6", "denominator": "5"}),
        "{item}"
    );
}

/// With only fast repair selected, pi(up)=1800/1801. Weighting repair by 3
/// and tick by 1 gives 1800/1803=600/601; zero weights restore 1800/1801.
#[trace("FR-940-AC-39", "FR-199-AC-3", "FR-199-AC-4", "TC-634", "TC-2177")]
#[test]
fn weighted_and_zero_weight_long_run_packages_retain_hand_stationary_values() {
    for (tick, repair, threshold, numerator, denominator) in [
        ("1", "3", "rational(600,601)", "600", "601"),
        ("0", "0", "0.999", "1800", "1801"),
    ] {
        let declarations = format!("reward duration on Server::tick = {tick};\nreward duration on Server::repair_fast = {repair};\nreward duration on Server::repair_slow = {repair};\nprobabilistic Q using inf on M over (s:M::Server) under Steady on origin {{ long_run_fraction holds(s.up) weighted by duration >= {threshold} }}");
        let mut model = crate::prob_world::avail2(&declarations);
        let slow = "weight Server::repair_slow = 1;";
        assert!(model.body.contains(slow));
        model.body = model.body.replace(slow, "weight Server::repair_slow = 0;");
        let item = paired_model_case(&model, "Q", 0);
        assert_eq!(
            item["record"]["basis"]["value"],
            json!({"numerator": numerator, "denominator": denominator}),
            "{item}"
        );
    }
}

/// EN-5's exact probability is 391/400, with a checked certificate. The
/// package request has only the compiled handoff, domain model and snapshot.
#[trace("FR-940-AC-6", "FR-741-AC-2")]
#[test]
fn probabilistic_package_preserves_whole_result_exit_and_predicate_evaluation() {
    let ws = Workspace::new("probabilistic-package-whole-parity");
    let source_path = request_over(
        &ws,
        &format!("{LINK_UNIT}\n{EVENTUALLY}\n"),
        LINK_MODEL,
        &[LINK_START.to_vec()],
        json!({"items": [{"claim": "Eventually", "kind": "probabilistic-satisfaction",
            "probabilistic": {"evidence": "exact"}}]}),
    );
    let source = analyze(&source_path);
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    assert_eq!(source.item(0)["record"]["backend"], "en-5");
    assert_eq!(source.item(0)["certificate"]["accepted"], true);
    assert_eq!(source.item(0)["certificate"]["kind"], "exact");
    let request: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("request JSON");
    let (members, bytes) = package_selection(&ws, &request["request"]);
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("source handoff compiles for evaluator comparison");
    let packages =
        fsl_model_intake::package_input([LINK_MODEL], fixture_bounds(), fixture_storage())
            .expect("the Link model admits");
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted = fsl_package::admit_checked_package(&bytes, &packages, limits)
        .expect("the actual producer package admits");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = limits.execution_resources(witness_bounds.cancel());
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("handoff identities"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("identity rows admit");
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
        .ok()
        .map(|bytes| {
            ReadEqualityRows::read(&bytes, &admitted, witness_bounds, &witness_storage)
                .expect("equality admits")
        });
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: equality.as_ref(),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("the handoff supply joins");
    let package_form = {
        let mut preparation = fsl_package::input_preparation::InputPreparation::new(
            witness_bounds,
            &witness_storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        read_package_claim(&bare, "Eventually", &mut preparation)
    };
    let ProbForm::Reach {
        target: ReachTarget::Eventually(package_predicate),
        ..
    } = package_form.form()
    else {
        panic!("the fixture is a package eventuality");
    };
    assert!(package_predicate.body().is_none());
    assert_eq!(package_predicate.package_claim(), package_form.occurrence());
    let package_predicate = package_predicate
        .package_node()
        .expect("package predicate node");

    std::fs::remove_file(ws.path("program.fsl")).expect("delete the source program");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("delete retained source copies");
    assert!(!ws.path("program.fsl").exists());
    assert!(!ws.path(&format!("{HANDOFF}/sources")).exists());
    let package = analyze(
        &ws.write(
            "analyze-package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(package.stdout, source.stdout, "whole serialized result");

    let checked = compiled.checked();
    let claim = crate::claims::claim_ref(checked.checker_record(), "Eventually");
    let ProbForm::Reach {
        target: ReachTarget::Eventually(predicate),
        ..
    } = claim.form()
    else {
        panic!("the fixture is an exact eventuality");
    };
    let selected = document_reference(LINK_START).expect("snapshot identity");
    let provision = DocumentProvision::from([(selected.clone(), LINK_START.to_vec())]);
    let (objects, _) = admit_trace_snapshot(
        checked.checked().model_selections(),
        checked.checked().scope().types(),
        compiled.packages(),
        ModelNormalizationLimits::default(),
        &provision,
        &selected,
        ObservationLimits::default(),
        &[],
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the Link snapshot admits");
    let over = objects
        .references()
        .iter()
        .find(|reference| reference.object().as_str() == "m")
        .expect("the message is present");
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let expected = checked
        .evaluate_state_predicate(
            predicate,
            checked.checked().scope().types(),
            &objects,
            Some(bounded_object_reference(
                over,
                fixture_bounds(),
                fixture_storage(),
            )),
            Vec::new(),
            &mut exec,
        )
        .expect("the source probability predicate evaluates");
    let actual = bare
        .evaluate_probability_predicate(ProbabilityPredicateInput {
            claim: package_form.occurrence().unwrap(),
            predicate: package_predicate,
            types: bare
                .world(fixture_bounds(), fixture_storage())
                .expect("the package world")
                .types(),
            objects: &objects,
            over: Some(bounded_object_reference(
                over,
                fixture_bounds(),
                fixture_storage(),
            )),
            further: Vec::new(),
            ctx: &mut exec,
        })
        .expect("the package probability predicate evaluates");
    assert_predicate_parity(&expected, &actual);
}

/// The caller's `exact_prob.max_states` bounds an exact probabilistic item
/// on the source route; an item that states the same bound in its own
/// `limits` member is refused whichever is larger (FR-255 "Lifecycle
/// caller-limit coverage").
#[trace("TC-721", "FR-255-AC-24", "FR-255-AC-25")]
#[test]
fn caller_exact_prob_max_states_bounds_the_item_and_refuses_a_duplicate() {
    use fsl_foundation::Setting;

    let ws = Workspace::new("caller-exact-prob-max-states");
    let path = request_over(
        &ws,
        &format!("{LINK_UNIT}\n{EVENTUALLY}\n"),
        LINK_MODEL,
        &[LINK_START.to_vec()],
        json!({"items": [{"claim": "Eventually", "kind": "probabilistic-satisfaction",
            "probabilistic": {"evidence": "exact"}}]}),
    );
    let run = crate::analyze_cli_support::analyze_under(&path, &[(Setting::ExactProbMaxStates, 1)]);
    let text = run.document().to_string();
    assert_ne!(run.exit, 0, "{text}");
    assert!(text.contains("exact_prob.max_states"), "{text}");

    let stated = Workspace::new("caller-exact-prob-max-states-stated");
    let stated_path = request_over(
        &stated,
        &format!("{LINK_UNIT}\n{EVENTUALLY}\n"),
        LINK_MODEL,
        &[LINK_START.to_vec()],
        json!({"items": [{"claim": "Eventually", "kind": "probabilistic-satisfaction",
            "probabilistic": {"evidence": "exact", "limits": {"max_states": 100000}}}]}),
    );
    let refused = crate::analyze_cli_support::analyze_under(
        &stated_path,
        &[(Setting::ExactProbMaxStates, 1)],
    );
    assert_eq!(refused.exit, 20, "{}", refused.document());
    assert!(refused
        .document()
        .to_string()
        .contains("exact_prob.max_states"));
}

/// FR-255-AC-25 on the package route: the caller's `exact_prob.max_states`
/// bounds the item over the compiled handoff alone, and a stated duplicate
/// is refused there too.
#[trace("TC-721", "FR-255-AC-25")]
#[test]
fn caller_exact_prob_max_states_bounds_the_package_route_too() {
    use fsl_foundation::Setting;

    for (name, members, refused) in [
        (
            "silent",
            json!({"items": [{"claim": "Eventually", "kind": "probabilistic-satisfaction",
                "probabilistic": {"evidence": "exact"}}]}),
            false,
        ),
        (
            "stated",
            json!({"items": [{"claim": "Eventually", "kind": "probabilistic-satisfaction",
                "probabilistic": {"evidence": "exact", "limits": {"max_states": 100000}}}]}),
            true,
        ),
    ] {
        let ws = Workspace::new(&format!("caller-exact-prob-package-{name}"));
        let path = request_over(
            &ws,
            &format!("{LINK_UNIT}\n{EVENTUALLY}\n"),
            LINK_MODEL,
            &[LINK_START.to_vec()],
            members,
        );
        let request: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&path).expect("source request"))
                .expect("request JSON");
        let (selection, _) = package_selection(&ws, &request["request"]);
        std::fs::remove_file(ws.path("program.fsl")).expect("delete source program");
        std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
            .expect("delete retained sources");
        let package_path = ws.write(
            "package.json",
            json!({"format": "native-analyze/1", "request": selection})
                .to_string()
                .as_bytes(),
        );
        let run = crate::analyze_cli_support::analyze_under(
            &package_path,
            &[(Setting::ExactProbMaxStates, 1)],
        );
        let text = run.document().to_string();
        if refused {
            assert_eq!(run.exit, 20, "{name}: {text}");
        } else {
            assert_ne!(run.exit, 0, "{name}: {text}");
            assert_ne!(run.exit, 20, "{name}: {text}");
        }
        assert!(text.contains("exact_prob.max_states"), "{name}: {text}");
    }
}

/// FR-255-AC-25: a statistical item that states a limit in its own member
/// while the caller passes the same setting is refused `invalid-request`
/// naming the setting; this covers `limits.max_samples`, `max_draws`,
/// `max_cycle_steps` and `timed_sampling.max_sample_steps`.
#[trace("TC-721", "FR-255-AC-25")]
#[test]
fn a_statistical_item_and_the_caller_may_not_both_state_a_limit() {
    use fsl_foundation::Setting;

    for (member, value, setting) in [
        (
            "limits",
            json!({"max_samples": 100}),
            Setting::StatisticalMaxSamples,
        ),
        (
            "limits",
            json!({"max_draws": 100}),
            Setting::StatisticalMaxDraws,
        ),
        (
            "limits",
            json!({"max_cycle_steps": 100}),
            Setting::StatisticalMaxCycleSteps,
        ),
        (
            "timed_sampling",
            json!({"q": 8, "max_sample_steps": 100}),
            Setting::StatisticalMaxSampleSteps,
        ),
    ] {
        let ws = Workspace::new(&format!("caller-statistical-stated-{setting}"));
        let mut probabilistic = json!({"evidence": "statistical",
            "method": {"type": "okamoto"}, "seed": "0", "max_witnesses": 0});
        probabilistic[member] = value;
        let path = request_over(
            &ws,
            &format!("{LINK_UNIT}\n{EVENTUALLY}\n"),
            LINK_MODEL,
            &[LINK_START.to_vec()],
            json!({"items": [{"claim": "Eventually", "kind": "probabilistic-satisfaction",
                "probabilistic": probabilistic}]}),
        );
        let refused = crate::analyze_cli_support::analyze_under(&path, &[(setting, 3)]);
        let text = refused.document().to_string();
        assert_eq!(refused.exit, 20, "{setting}: {text}");
        assert!(text.contains(&setting.to_string()), "{setting}: {text}");
    }
}
