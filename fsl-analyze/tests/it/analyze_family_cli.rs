// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-630 to FR-633 and FR-635 (TC-1590 to TC-1593, TC-1595): one accepting
//! and one refuted `fsl analyze` item for the refinement, hyperproperty,
//! timed zone and schedulability families, and an item settled on an
//! external provider, each from source plus a `native-analyze/1` request
//! through the driver binary (`$FSL_BIN`).

use crate::analyze_family_support::{rpc_snapshot, rpc_unit};
use fsl_semantics::check::capability_wire;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, analyze_with_unused_temporal, counter_request, label, request_members, request_over,
    Workspace,
};

/// The two items' results, in request order.
fn results(run: &crate::analyze_cli_support::Run, count: usize) -> Vec<String> {
    (0..count)
        .map(|index| label(&run.item(index)).to_owned())
        .collect()
}

/// A refinement of the Counter by an abstract Counter selected as `Spec`,
/// with the extra rows `rows` and the abstract value given by `mapped`.
fn refinement(name: &str, mapped: &str, rows: &str) -> String {
    refinement_stepping(name, mapped, "Spec::Counter::inc(self)", rows)
}

/// [`refinement`] with the concrete `inc` mapped to the abstract `step`.
fn refinement_stepping(name: &str, mapped: &str, step: &str, rows: &str) -> String {
    format!(
        "refinement {name} using t0 abstract Spec concrete M {{\n\
         population Spec::counters from M::counters;\n\
         object Spec::Counter from M::Counter {{ value = {mapped}; }}\n\
         step M::Counter::inc -> {step};\n{rows}}}\n"
    )
}

/// The abstract Counter package: the Counter domain package under its own
/// identity, which the unit selects as `Spec`.
const SPEC: &str = "test/counter-spec";

/// FSpec FR-368's `abstract_subject` starting at the [`SPEC`] snapshot
/// `identity`: `spec-start` holds counter `a` at 0, `spec-start-one` at 1.
fn abstract_start(identity: &str) -> Value {
    json!({"identity": SPEC, "initial_states": [{"authority": "test", "identity": identity}]})
}

/// The Counter request with the abstract `Spec` model, a copy of the Counter
/// domain package under [`SPEC`], selected in the unit header. The concrete
/// subject is counter `a` at 0; each item's `abstract_subject` (FSpec
/// FR-368) names the abstract snapshot, `spec-start` unless the item names
/// one.
fn refinement_request(ws: &Workspace, body: &str, items: Value) -> std::path::PathBuf {
    // The abstract `inc` carries the concrete one's contract.
    let contract = crate::counter::CONTRACT
        .replace("M::", "Spec::")
        .replace("CanInc", "SpecCanInc")
        .replace("post Inc", "post SpecInc");
    let unit = crate::counter::unit_text(&format!("{}{contract}{body}", crate::counter::CONTRACT))
        .replacen(
            "model M = \"test/counter\";\n",
            &format!("model M = \"test/counter\";\nmodel Spec = \"{SPEC}\";\n"),
            1,
        );
    let spec = |bytes: Vec<u8>| -> Vec<u8> {
        String::from_utf8(bytes)
            .expect("the fixture is UTF-8")
            .replace("test/counter", SPEC)
            .into_bytes()
    };
    let snapshot = crate::analyze_cli_support::counter_snapshot(&[("a", 0)]);
    let spec_snapshot = |value: i64, identity: &str| -> Vec<u8> {
        String::from_utf8(spec(crate::analyze_cli_support::counter_snapshot(&[(
            "a", value,
        )])))
        .expect("the fixture is UTF-8")
        .replace(
            "\"identity\":\"start\"",
            &format!("\"identity\":\"{identity}\""),
        )
        .into_bytes()
    };
    ws.write("program.fsl", unit.as_bytes());
    ws.write("model.json", &crate::counter::document(false));
    ws.write("spec.json", &spec(crate::counter::document(false)));
    ws.write("start.json", &snapshot);
    ws.write("spec-start.json", &spec_snapshot(0, "spec-start"));
    ws.write("spec-start-one.json", &spec_snapshot(1, "spec-start-one"));
    let mut items = items;
    for item in items.as_array_mut().expect("items") {
        // An item whose `abstract_subject` is JSON null names none, which
        // FR-630 defaults to the mapping's image of the concrete initial states.
        match item["temporal"].get("abstract_subject") {
            None => item["temporal"]["abstract_subject"] = abstract_start("spec-start"),
            Some(Value::Null) => {
                item["temporal"]
                    .as_object_mut()
                    .expect("temporal")
                    .remove("abstract_subject");
            }
            Some(_) => {}
        }
    }
    let mut request = request_members(Some(items));
    request["models"].as_array_mut().expect("models").push(
        json!({"format": "semantic-ir/2.0.0", "source": {"file": "spec.json",
            "authority": "test", "identity": "counter-spec-model", "document": "Counter",
            "formal_revision": 1}}),
    );
    request["documents"] = json!([{"file": "start.json"}, {"file": "spec-start.json"},
        {"file": "spec-start-one.json"}]);
    let start = json!([{"authority": "test", "identity": "start"}]);
    request["subject"] = json!({"initial_states": start, "universes": start, "proof_bounds": []});
    let document = json!({"format": "native-analyze/1", "request": request});
    ws.write("analyze.json", document.to_string().as_bytes())
}

/// FR-630-AC-1: a correct mapping proves and a wrong one refutes with a
/// replayed counterexample carrying per-step records. The wrong mapping
/// sends the empty counter (`value = 0`) to a non-empty one (`value = 1`);
/// its abstract subject starts at that image, as FR-630's default does, so
/// the first concrete `inc` maps to an abstract `inc` the abstract contract
/// rejects: `abstract-step-disabled` (RS-4, `AbstractStepRejected`).
#[trace("TC-1590", "FR-630-AC-1")]
#[trace("FR-621-AC-37")]
#[test]
fn a_refinement_proves_and_a_wrong_mapping_refutes() {
    let body = refinement("Same", "self.value", "")
        + &refinement("Off", "if self.value = 0 then 1 else self.value", "");
    let ws = Workspace::new("family-refinement");
    let run = analyze(&refinement_request(
        &ws,
        &body,
        json!([{"claim": "Same", "kind": "refinement", "temporal": {"item_kind": "refinement"}},
            {"claim": "Off", "kind": "refinement", "temporal": {"item_kind": "refinement",
                "abstract_subject": abstract_start("spec-start-one")}}]),
    ));
    assert_eq!(results(&run, 2), ["proved", "refuted"]);
    assert_eq!(run.item(0)["record"]["certification"], "certified");
    let refuted = run.item(1);
    assert_eq!(
        refuted["replay"]["status"],
        "reproduced-with-evaluated-witness"
    );
    assert!(refuted["counterexample"]["steps"].is_array(), "{refuted}");
    assert_eq!(
        refuted["counterexample"]["refinement_failure"]["kind"], "AbstractStepRejected",
        "{refuted}"
    );
}

/// "Request item", FR-144: with no `abstract_subject` the abstract
/// initial states are the states the mapping gives the concrete initial
/// states, so the wrong mapping of the test above refutes the same way
/// without naming the abstract snapshot (`value = 1`), which the concrete
/// subject's snapshot (`value = 0`) is not.
#[trace("TC-1590")]
#[test]
fn an_absent_abstract_subject_starts_at_the_mapped_concrete_initial_states() {
    let body = refinement("Same", "self.value", "")
        + &refinement("Off", "if self.value = 0 then 1 else self.value", "");
    let ws = Workspace::new("family-refinement-mapped-initial");
    let run = analyze(&refinement_request(
        &ws,
        &body,
        json!([{"claim": "Same", "kind": "refinement", "temporal": {"item_kind": "refinement", "abstract_subject": null}},
            {"claim": "Off", "kind": "refinement", "temporal": {"item_kind": "refinement",
                "abstract_subject": null}}]),
    ));
    assert_eq!(results(&run, 2), ["proved", "refuted"]);
    assert_eq!(run.item(0)["record"]["certification"], "certified");
    let refuted = run.item(1);
    assert_eq!(
        refuted["replay"]["status"], "reproduced-with-evaluated-witness",
        "{refuted}"
    );
    assert_eq!(
        refuted["counterexample"]["refinement_failure"]["kind"], "AbstractStepRejected",
        "{refuted}"
    );
}

/// FR-630 "Outputs": the refuted item's counterexample carries the abstract
/// image of each position, from the initial state to the first failing
/// edge, and the refinement's FR-146 step records; it is refuted at that
/// first edge, the concrete `inc` the wrong row maps to a stutter.
#[trace("TC-1590", "FR-630-AC-1")]
#[test]
fn a_refuted_refinement_names_its_first_failing_edge_and_abstract_images() {
    let ws = Workspace::new("family-refinement-images");
    let run = analyze(&refinement_request(
        &ws,
        &refinement_stepping("Off", "self.value", "stutter", ""),
        json!([{"claim": "Off", "kind": "refinement", "temporal": {"item_kind": "refinement"}}]),
    ));
    let refuted = run.item(0);
    assert_eq!(label(&refuted), "refuted", "{refuted}");
    let counterexample = &refuted["counterexample"];
    assert_eq!(
        counterexample["prefix"].as_array().map(Vec::len),
        Some(1),
        "the first edge fails: {counterexample}"
    );
    let steps = counterexample["steps"].as_array().expect("steps");
    assert_eq!(steps.len(), 2, "positions 0 and 1: {counterexample}");
    for (position, step) in steps.iter().enumerate() {
        assert_eq!(step["position"], position, "{step}");
        assert_eq!(step["abstract_state"]["type"], "simulation-state", "{step}");
    }
    assert!(
        counterexample["step_simulations"].is_array(),
        "{counterexample}"
    );
}

/// "Budgets" (FR-625): a refinement item whose product reaches
/// `max_states` 1 settles `incomplete` naming the limit, never `proved`.
#[trace("TC-1590")]
#[trace("FR-621-AC-37")]
#[test]
fn a_refinement_budget_of_one_state_is_incomplete() {
    let ws = Workspace::new("family-refinement-budget");
    let run = analyze(&refinement_request(
        &ws,
        &refinement("Same", "self.value", ""),
        json!([{"claim": "Same", "kind": "refinement",
            "temporal": {"item_kind": "refinement", "limits": {"max_states": 1}}}]),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "limit-reached", "{item}");
    assert_eq!(item["record"]["cause"]["limit"], "max_states", "{item}");
    assert_eq!(item["record"]["cause"]["value"], 1, "{item}");
    assert_eq!(
        item["record"]["cause"]["setting"], "model_check.max_states",
        "{item}"
    );
}

/// FR-143: a strong abstract fairness constraint gives the
/// liveness half the typed result the library gives it, through the wire. The
/// only concrete step maps to the strongly fair abstract `inc`, so no
/// abstract-unfair loop exists and the claim is decided `proved`; the refuted
/// reading is covered by the refinement liveness tests.
#[trace("TC-1590")]
#[test]
fn a_strong_abstract_fairness_refinement_settles_the_library_result() {
    let ws = Workspace::new("family-refinement-strong");
    let run = analyze(&refinement_request(
        &ws,
        &refinement(
            "Strong",
            "self.value",
            "ensure fair strong each Spec::Counter::inc;\n",
        ),
        json!([{"claim": "Strong", "kind": "refinement",
            "temporal": {"item_kind": "refinement"}}]),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
}

fn native_fairness_regression_request(ws: &Workspace, program: &str) -> std::path::PathBuf {
    let spec = include_str!("native_model_oracle/fixtures/tank.semantic-ir.json")
        .replace("example/tank", "example/tank-spec");
    ws.write("tank-spec.semantic-ir.json", spec.as_bytes());
    ws.write(
        "tank.semantic-ir.json",
        include_str!("native_model_oracle/fixtures/tank.semantic-ir.json").as_bytes(),
    );
    ws.write(
        "tank-0.json",
        include_str!("native_model_oracle/fixtures/tank-0.json").as_bytes(),
    );
    ws.write("native-refinement-finding.fsl", program.as_bytes());
    ws.write(
        "analyze.json",
        json!({"format": "native-analyze/1", "request": {
            "models": [
                {"format": "semantic-ir/2.0.0", "source": {"file": "tank-spec.semantic-ir.json",
                    "authority": "example", "identity": "example:engines/tank-spec",
                    "document": "model", "formal_revision": 1}},
                {"format": "semantic-ir/2.0.0", "source": {"file": "tank.semantic-ir.json",
                    "authority": "example", "identity": "example:engines/tank",
                    "document": "model", "formal_revision": 1}}
            ],
            "program": {"source": {"file": "native-refinement-finding.fsl", "authority": "example",
                "identity": "example:tests/native-refinement-finding", "document": "nativefinding",
                "formal_revision": 1}},
            "documents": [{"file": "tank-0.json"}],
            "items": [{"claim": "TankRefinesSpec", "kind": "refinement",
                "temporal": {"item_kind": "refinement"}}],
            "deadline_ms": 20000
        }}).to_string().as_bytes(),
    )
}

// Focused and independently authored to exercise native refinement finding retention.
const NATIVE_FAIRNESS_REGRESSION_RULE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile inf = "filament.temporal.infinite-trace/v1";
model Spec = "example/tank-spec";
model K = "example/tank";
pre SpecFillBelowTop using v on Spec::Tank::fill { self.level < 3 }
post SpecFillAddsOne using v on Spec::Tank::fill { self.level = pre(self.level) + 1 }
pre SpecDrainAboveZero using v on Spec::Tank::drain { self.level > 0 }
post SpecDrainSubtractsOne using v on Spec::Tank::drain { self.level = pre(self.level) - 1 }
pre FillBelowTop using v on K::Tank::fill { self.level < 3 }
post FillAddsOne using v on K::Tank::fill { self.level = pre(self.level) + 1 }
pre DrainAlways using v on K::Tank::drain { true }
post DrainFlips using v on K::Tank::drain { self.level = 3 - pre(self.level) }
refinement TankRefinesSpec using inf abstract Spec concrete K {
  population Spec::tanks from K::tanks;
  object Spec::Tank from K::Tank { level = self.level; }
  step K::Tank::fill -> Spec::Tank::fill(self);
  step K::Tank::drain -> Spec::Tank::drain(self);
  assume fair weak each K::Tank::drain;
  ensure fair strong each Spec::Tank::drain;
}
"#;

#[trace("TC-1590", "FR-286-AC-14")]
#[test]
fn native_strong_fairness_refinement_finding_is_retained_at_the_public_entry() {
    let ws = Workspace::new("family-refinement-strong-fairness-native-finding");
    let run = analyze(&native_fairness_regression_request(
        &ws,
        NATIVE_FAIRNESS_REGRESSION_RULE,
    ));
    let document = run.document();
    assert_eq!(run.exit, 10, "{document}");
    let item = &document["items"][0];
    assert_eq!(label(item), "refuted", "{item}");
    assert_eq!(item["record"]["settled_by"], "result", "{item}");
    let history = &item["counterexample"];
    assert_eq!(history["initial_state"], 0, "{history}");
    assert_eq!(history["trace_position"], 1, "{history}");
    assert_eq!(history["loop"], json!([]), "{history}");
    assert_eq!(
        history["refinement_failure"]["kind"],
        "AbstractStepRejected",
        "{item}"
    );
    assert_eq!(
        item["counterexample"]["refinement_failure"]["cause"]["clause"],
        "SpecDrainAboveZero",
        "{item}"
    );
    assert_eq!(
        item["counterexample"]["prefix"].as_array().map(Vec::len),
        Some(1),
        "{item}"
    );
    assert_eq!(
        item["counterexample"]["prefix"][0]["transition"]["operation"],
        "ix://example/tank/Tank/drain",
        "the native finding must retain the concrete drain operation: {item}"
    );
    let post = crate::analyze_cli_support::decoded_state(
        &item["counterexample"]["prefix"][0]["post_state"],
    );
    assert_eq!(
        post["semantic"]["entries"][0]["value"]["entries"][0]["value"]["fields"][0]
            ["value"]["value"],
        "3",
        "the concrete drain jumps 0 -> 3, so the abstract drain is rejected: {item}"
    );
}

#[trace("TC-1590", "FR-286-AC-14")]
#[test]
fn strong_fairness_refinement_controls_separate_fairness_from_drain_mapping() {
    let no_fairness = NATIVE_FAIRNESS_REGRESSION_RULE
        .replace("  assume fair weak each K::Tank::drain;\n", "")
        .replace("  ensure fair strong each Spec::Tank::drain;\n", "");
    let bad_drain_without_fairness = Workspace::new("family-refinement-no-fairness-bad-drain");
    let run = analyze(&native_fairness_regression_request(
        &bad_drain_without_fairness,
        &no_fairness,
    ));
    let item = &run.document()["items"][0];
    assert_eq!(run.exit, 10, "{}", run.document());
    assert_eq!(label(item), "refuted", "{item}");
    assert_eq!(item["record"]["settled_by"], "result", "{item}");
    assert_eq!(item["counterexample"]["trace_position"], 1, "{item}");
    assert_eq!(item["counterexample"]["loop"], json!([]), "{item}");
    assert_eq!(
        item["counterexample"]["refinement_failure"]["cause"]["clause"],
        "SpecDrainAboveZero",
        "{item}"
    );

    let matched_drain = NATIVE_FAIRNESS_REGRESSION_RULE
        .replace(
            "pre DrainAlways using v on K::Tank::drain { true }",
            "pre DrainAboveZero using v on K::Tank::drain { self.level > 0 }",
        )
        .replace(
            "post DrainFlips using v on K::Tank::drain { self.level = 3 - pre(self.level) }",
            "post DrainSubtractsOne using v on K::Tank::drain { self.level = pre(self.level) - 1 }",
        );
    let matched_with_fairness = Workspace::new("family-refinement-matched-drain-fairness");
    let run = analyze(&native_fairness_regression_request(
        &matched_with_fairness,
        &matched_drain,
    ));
    assert_eq!(run.exit, 0, "{}", run.document());
    assert_eq!(label(&run.document()["items"][0]), "proved");

    let matched_without_fairness = Workspace::new("family-refinement-matched-drain-no-fairness");
    let run = analyze(&native_fairness_regression_request(
        &matched_without_fairness,
        &matched_drain
            .replace("  assume fair weak each K::Tank::drain;\n", "")
            .replace("  ensure fair strong each Spec::Tank::drain;\n", ""),
    ));
    assert_eq!(run.exit, 0, "{}", run.document());
    assert_eq!(label(&run.document()["items"][0]), "proved");
}

/// FSpec FR-368: an `abstract_subject` whose `identity` is not the
/// refinement's abstract model package settles `invalid-request`.
#[trace("TC-1590")]
#[test]
fn an_abstract_subject_of_another_package_is_an_invalid_request() {
    let ws = Workspace::new("family-refinement-identity");
    let path = refinement_request(
        &ws,
        &refinement("Same", "self.value", ""),
        json!([{"claim": "Same", "kind": "refinement", "temporal": {"item_kind": "refinement"}}]),
    );
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request reads"))
            .expect("the request is JSON");
    request["request"]["items"][0]["temporal"]["abstract_subject"]["identity"] =
        json!("test/counter");
    let path = ws.write("analyze.json", request.to_string().as_bytes());
    let run = analyze(&path);
    let item = run.item(0);
    assert_eq!(item["category"], "refusal", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["member"], "temporal.abstract_subject.identity",
        "{item}"
    );
}

/// FR-630-AC-2: `refinement_internals` reaches compilation.
#[trace("TC-1590", "FR-630-AC-2")]
#[test]
fn refinement_internals_are_a_request_member() {
    // FR-147's shape: an array of `{refinement, internal}` objects.
    let with_internals = |name: &str, internals: Value| {
        let ws = Workspace::new(name);
        let path = refinement_request(
            &ws,
            &refinement("Same", "self.value", ""),
            json!([{"claim": "Same", "kind": "refinement",
                "temporal": {"item_kind": "refinement"}}]),
        );
        let mut request: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("the request reads"))
                .expect("the request is JSON");
        request["request"]["refinement_internals"] = internals;
        let path = ws.write("analyze.json", request.to_string().as_bytes());
        analyze(&path)
    };
    // The member naming the program's refinement compiles with it.
    let named = with_internals(
        "family-refinement-internals",
        json!([{"refinement": "Same", "internal": []}]),
    );
    assert_eq!(named.exit, 0, "{}", String::from_utf8_lossy(&named.stdout));
    assert_eq!(label(&named.item(0)), "proved");
    // It reaches compilation: a name that is no refinement of the program
    // refuses there (FR-147 "Defects").
    let unknown = with_internals(
        "family-refinement-internals-unknown",
        json!([{"refinement": "Nope", "internal": []}]),
    );
    assert_ne!(
        unknown.exit,
        0,
        "{}",
        String::from_utf8_lossy(&unknown.stdout)
    );
    assert_eq!(
        unknown.document()["last_stage"],
        "S3",
        "{}",
        unknown.document()
    );
}

/// FR-630-AC-3, FR-138-AC-9: decimal and enum history rows check and the
/// refinement item over each proves.
#[trace("TC-1590", "FR-630-AC-3")]
#[trace("TC-1590", "FR-138-AC-9")]
#[test]
fn decimal_and_enum_history_rows_check_and_prove() {
    for (name, rows) in [
        (
            "DecimalHistory",
            "history M::Counter.last : Decimal[0, 100; 0, 2; nearest-even] = decimal(0, 0) \
             { on M::Counter::inc : decimal(1, 0); }\n",
        ),
        (
            "EnumHistory",
            "history M::Counter.last : Phase = Phase::idle { on M::Counter::inc : Phase::busy; }\n",
        ),
    ] {
        let body = "enum Phase { idle, busy }\n".to_owned() + &refinement(name, "self.value", rows);
        let ws = Workspace::new(&format!("family-history-{name}"));
        let run = analyze(&refinement_request(
            &ws,
            &body,
            json!([{"claim": name, "kind": "refinement", "temporal": {"item_kind": "refinement"}}]),
        ));
        // The run reaches its last analysis stage: no compile refusal ended it.
        assert_eq!(
            run.document()["last_stage"],
            "S6c",
            "{name}: no compile refusal: {}",
            run.document()["diagnostics"]
        );
        assert_eq!(label(&run.item(0)), "proved", "{name}");
    }
}

/// FR-630-AC-3, FR-138-AC-9: an `Option` history row with an absent or a
/// present initial proves through the package route, and an initial outside
/// the payload type refuses at compile.
#[trace("TC-1590", "FR-630-AC-3")]
#[trace("TC-1590", "FR-138-AC-9")]
#[test]
fn option_history_initials_prove_or_refuse() {
    let run_with = |declared: &str, initial: &str| {
        let rows = format!("history M::Counter.last : {declared} = {initial} {{ }}\n");
        let body =
            "enum Phase { idle, busy }\n".to_owned() + &refinement("Opt", "self.value", &rows);
        let ws = Workspace::new("family-history-present-option");
        analyze(&refinement_request(
            &ws,
            &body,
            json!([{"claim": "Opt", "kind": "refinement", "temporal": {"item_kind": "refinement"}}]),
        ))
    };
    for (declared, initial) in [
        ("Option<Phase>", "none"),
        ("Option<Int[0, 1]>", "none"),
        ("Option<Decimal[0, 100; 0, 2; nearest-even]>", "none"),
        ("Option<Phase>", "Phase::idle"),
        ("Option<Int[0, 1]>", "1"),
        (
            "Option<Decimal[0, 100; 0, 2; nearest-even]>",
            "decimal(150, 1)",
        ),
    ] {
        let run = run_with(declared, initial);
        assert_eq!(
            run.document()["last_stage"],
            "S6c",
            "{declared} = {initial}: {}",
            run.document()["diagnostics"]
        );
        assert_eq!(label(&run.item(0)), "proved", "{declared} = {initial}");
    }
    for (declared, initial) in [
        ("Option<Int[0, 1]>", "5"),
        ("Option<Phase>", "Phase::missing"),
        (
            "Option<Decimal[0, 100; 0, 2; nearest-even]>",
            "decimal(101, 0)",
        ),
    ] {
        let run = run_with(declared, initial);
        assert_ne!(run.exit, 0, "{declared} = {initial}");
        assert_eq!(run.document()["last_stage"], "S3", "{declared} = {initial}");
    }
}

/// Give the Counter of every model and snapshot in `ws` the field `chain:
/// Sequence<Reference<Counter>>[0, 2]`, holding the one reference `[a]` in
/// each snapshot.
fn add_counter_chain(ws: &Workspace) {
    let edit = |name: &str, change: &dyn Fn(&mut Value)| {
        let path = ws.path(name);
        let mut document: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("the file reads"))
                .expect("the file is JSON");
        change(&mut document);
        ws.write(name, document.to_string().as_bytes());
    };
    for name in ["model.json", "spec.json"] {
        edit(name, &|document| {
            let package = document["package"]["identity"]
                .as_str()
                .expect("a package")
                .to_owned();
            let counter = document["types"]
                .as_array_mut()
                .expect("types")
                .iter_mut()
                .find(|declared| declared["identity"] == format!("ix://{package}/Counter"))
                .expect("the Counter type");
            let fields = counter["fields"].as_array_mut().expect("fields");
            let mut chain = fields[0].clone();
            chain["identity"] = json!(format!("ix://{package}/Counter/chain"));
            chain["name"] = json!("chain");
            chain["typeRef"] = json!(format!("ix://{package}/Counter"));
            chain["multiplicity"] =
                json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
            chain["origin"]["generated"]["inputIdentities"] =
                json!([format!("ix://{package}/Counter/chain")]);
            fields.push(chain);
        });
    }
    for name in ["start.json", "spec-start.json", "spec-start-one.json"] {
        edit(name, &|document| {
            let package = document["model"]["identity"]
                .as_str()
                .expect("a model")
                .to_owned();
            let population = format!("ix://{package}/counters");
            for object in document["populations"][0]["objects"]
                .as_array_mut()
                .expect("objects")
            {
                object["fields"]["chain"] = json!({"sequence": [
                    {"reference": {"population": population, "key": "a"}}
                ]});
            }
        });
    }
}

/// FR-630-AC-4, FR-135-AC-6: a `Sequence<Reference<Counter>>[0, 2]` row
/// mapped to the abstract `Sequence<Reference<Counter>>[0, 2]` checks, its
/// reference lifted element by element, and the refinement item settles
/// `proved` and `certified`.
#[trace("TC-1590", "FR-630-AC-4")]
#[trace("TC-1590", "FR-135-AC-6")]
#[test]
fn a_nested_reference_row_checks_and_proves() {
    let ws = Workspace::new("family-nested-reference");
    let path = refinement_request(
        &ws,
        &refinement("Nested", "self.value; chain = self.chain", ""),
        json!([{"claim": "Nested", "kind": "refinement", "temporal": {"item_kind": "refinement"}}]),
    );
    add_counter_chain(&ws);
    let run = analyze(&path);
    assert_eq!(run.document()["aggregate"]["status"], "complete");
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["record"]["certification"], "certified", "{item}");
}

/// FR-631-AC-1: non-interference proves for the secure vault and refutes
/// for the leaky one with a two-trace counterexample.
#[trace("TC-1591", "FR-631-AC-1")]
#[trace("FR-621-AC-37")]
#[test]
fn non_interference_proves_and_refutes() {
    use crate::hyper_world::{
        non_interference, request_files_over_starts, Vault, EQUAL_INPUTS, STARTS,
    };
    for (vault, expected) in [(Vault::Secure, "proved"), (Vault::Leaky, "refuted")] {
        let (unit, model, snapshots) =
            request_files_over_starts(vault, false, &STARTS, &non_interference(EQUAL_INPUTS));
        let ws = Workspace::new(&format!("family-hyper-{expected}"));
        let mut invocation = crate::analyze_cli_support::function_invocation();
        invocation["authority"] = json!("test");
        invocation["identity"] = json!(format!("hyper-{expected}"));
        let run = analyze(&request_over(
            &ws,
            &unit,
            &model,
            &snapshots,
            json!({"items": [{"claim": "NonInterference"}],
                "invocation":invocation}),
        ));
        let item = run.item(0);
        assert_eq!(item["record"]["result"], expected, "{}", run.document());
        if expected == "refuted" {
            assert_eq!(
                item["counterexample"]["traces"].as_array().map(Vec::len),
                Some(2)
            );
            assert_eq!(item["replay"]["reproduced"], true);
        }
    }
}

/// FR-631-AC-4: a hyper clause with no object parameter is analyzable.
#[trace("TC-1591", "FR-631-AC-4")]
#[test]
fn an_object_free_hyper_clause_is_analyzed() {
    use crate::hyper_world::{request_files, Vault};
    let declaration = "hyper Whole using inf over behaviours () \
                       forall trace a of V forall trace b of V { always holds(true) }";
    let (unit, model, snapshot) = request_files(Vault::Secure, false, (1, 0), declaration);
    let ws = Workspace::new("family-hyper-object-free");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &[snapshot],
        json!({"items": [{"claim": "Whole"}]}),
    ));
    assert_eq!(label(&run.item(0)), "proved");
}

/// FR-632-AC-1: the no-late-reply claim proves with a zone certificate at
/// timeout 4 and refutes with exact delays at timeout 3.
#[trace("TC-1592", "FR-632-AC-1")]
#[trace("FR-621-AC-37")]
#[test]
fn zone_items_prove_with_certificates_and_refute_with_exact_delays() {
    let claim = "temporal NoLateReply using tt over (c: M::Call) clock \"model-time\" on origin \
                 { always holds(not c.late) }\n";
    for (t, expected) in [(4, "proved"), (3, "refuted")] {
        let ws = Workspace::new(&format!("family-zone-{t}"));
        let run = analyze(&request_over(
            &ws,
            &rpc_unit(t, claim),
            &crate::zone_search::rpc_document(),
            &[rpc_snapshot()],
            json!({"items": [{"claim": "NoLateReply"}]}),
        ));
        let item = run.item(0);
        assert_eq!(label(&item), expected, "T = {t}");
        if expected == "proved" {
            assert_eq!(item["record"]["basis"]["type"], "zone-certified");
            assert_eq!(item["record"]["certification"], "certified");
        } else {
            assert_eq!(item["replay"]["reproduced"], true);
        }
    }
}

/// ADR-026 §12's `Ctl` with third WCET `c` and the claims after it.
fn ctl_body(c: u32, claims: &str) -> String {
    format!(
        "dimension Time;\nunit ms : Time = rational(1, 1);\n\
         taskset Ctl {{\n\
         task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
         task b periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
         task c periodic 12 ms deadline 12 ms wcet {c} ms priority 3 lo;\n\
         }}\n{claims}"
    )
}

/// The request must agree with EN-7's actual manifest before the settlement
/// double runs; the double alone does not check negotiation modes.
struct ClosedFormNegotiation(std::cell::Cell<usize>);

impl fsl_analyze::analyze::document::Negotiate for ClosedFormNegotiation {
    fn negotiate(
        &mut self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        assert_eq!(
            item.extent,
            fsl_route::request::ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            "closed-form schedule requests must reach negotiation as unbounded"
        );
        let engines = fsl_analyze::analyze::Engines::fsl().expect("linked manifests");
        let en7 = engines
            .registrations()
            .find(|descriptor| descriptor.id().as_str() == "en-7")
            .expect("EN-7 is registered");
        assert!(en7
            .advertises()
            .any(|pair| pair == (item.kind, fsl_route::Mode::Unbounded)));
        assert!(!en7
            .advertises()
            .any(|pair| pair == (item.kind, fsl_route::Mode::Bounded)));
        assert_eq!(item.candidates.len(), 1);
        assert_eq!(item.candidates[0].id().as_str(), "en-7");
        self.0.set(self.0.get() + 1);
        crate::analyze_cli_support::Fr290.negotiate(item, candidates, _bounds, _storage, _cancel)
    }
}

/// Check one claim-only route from source before and after negotiation.
fn closed_form_schedule_request(claim: &str, expected: &str, exit: i32, analysis: &str) {
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile t = \"filament.temporal.complete/v1\";\n\
        dimension Time;\nunit ms : Time = rational(1, 1);\n\
        taskset Full {\n\
        task a periodic 10 ms deadline 10 ms wcet 5 ms priority 1 lo;\n\
        task b periodic 20 ms deadline 20 ms wcet 10 ms priority 2 lo;\n}\n\
        taskset Over {\n\
        task a periodic 10 ms deadline 10 ms wcet 6 ms priority 1 lo;\n\
        task b periodic 20 ms deadline 20 ms wcet 10 ms priority 2 lo;\n}\n\
        taskset Ctl {\n\
        task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
        task b periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
        task c periodic 12 ms deadline 12 ms wcet 5 ms priority 3 lo;\n}\n\
        schedulable FullEdf on Full under edf;\n\
        schedulable CtlFp on Ctl under fixed_priority;\n\
        schedulable OverEdf on Over under edf;\n\
        response AResponse5 on Full.a <= 5 ms under fixed_priority;\n\
        response AResponse4 on Full.a <= 4 ms under fixed_priority;\n";
    let ws = Workspace::new(&format!("schedule-negotiation-{claim}"));
    let path = request_over(
        &ws,
        source,
        &crate::counter::document(false),
        &[],
        json!({"models": [], "items": [{"claim": claim}]}),
    );
    let mut negotiation = ClosedFormNegotiation(std::cell::Cell::new(0));
    let result =
        fsl_command::command::analyze(&path, &mut negotiation, &filament_exact::Cancel::new())
            .expect("a valid schedule request");
    assert_eq!(negotiation.0.get(), 1, "{claim}");
    assert_eq!(i32::from(result.exit_code), exit, "{}", result.value);
    let document: Value =
        serde_json::from_str(&result.value.to_string()).expect("an outcome document");
    let item = &document["items"][0];
    assert_eq!(label(item), expected, "{item}");
    assert_eq!(item["request"]["extent"]["classification"], "unbounded");
    assert_eq!(item["request"]["candidates"]["backends"], json!(["en-7"]));
    assert!(item["request"].get("backend").is_none());
    if expected == "proved" {
        assert_eq!(item["record"]["backend"], "en-7");
        assert_eq!(item["record"]["basis"]["type"], "closed-form");
        assert_eq!(item["record"]["basis"]["analysis"], analysis);
        assert_eq!(item["record"]["certification"], "certified");
    } else {
        let miss = &item["counterexample"]["counterexample"];
        assert_eq!(miss["type"], "schedulability-miss", "{miss}");
        if claim == "OverEdf" {
            assert_eq!(miss["miss"]["utilization"]["numerator"], "11");
            assert_eq!(miss["miss"]["utilization"]["denominator"], "10");
        } else {
            assert_eq!(miss["miss"]["task"], "a");
            assert_eq!(miss["miss"]["response"]["numerator"], "5");
            assert_eq!(miss["miss"]["bound"]["numerator"], "4");
        }
    }
}

#[trace("TC-1593", "FR-633-AC-3")]
#[test]
fn schedulability_edf_full_matches_en7_before_negotiation() {
    closed_form_schedule_request("FullEdf", "proved", 0, "edf");
}

#[trace("TC-1593", "FR-247-AC-2")]
#[test]
fn schedulability_edf_over_matches_en7_before_negotiation() {
    closed_form_schedule_request("OverEdf", "refuted", 10, "edf");
}

#[trace("TC-1593", "FR-633-AC-2")]
#[test]
fn schedulability_response_meets_matches_en7_before_negotiation() {
    closed_form_schedule_request("AResponse5", "proved", 0, "fixed-priority");
}

#[trace("TC-1593", "FR-633-AC-2")]
#[test]
fn schedulability_response_misses_matches_en7_before_negotiation() {
    closed_form_schedule_request("AResponse4", "refuted", 10, "fixed-priority");
}

#[trace("TC-1593", "FR-633-AC-1")]
#[test]
fn fixed_priority_schedulable_matches_en7_before_negotiation() {
    closed_form_schedule_request("CtlFp", "proved", 0, "fixed-priority");
}

/// FR-633-AC-1, AC-2: `Ctl` proves on EN-7 and a response bound one below
/// the fixpoint refutes with the miss evidence.
#[trace("TC-1593", "FR-633-AC-1")]
#[trace("TC-1593", "FR-633-AC-2")]
#[trace("FR-621-AC-37")]
#[test]
fn schedulability_proves_on_en7_and_a_tight_response_refutes() {
    let claims = "schedulable CtlFp on Ctl under fixed_priority;\n\
                  response Twelve on Ctl.c <= 12 ms under fixed_priority;\n\
                  response Eleven on Ctl.c <= 11 ms under fixed_priority;\n";
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile t = \"filament.temporal.complete/v1\";\n{}",
        ctl_body(5, claims)
    );
    let ws = Workspace::new("family-schedulability");
    let run = analyze(&request_over(
        &ws,
        &unit,
        &crate::counter::document(false),
        &[],
        json!({"models": [], "items": [{"claim": "CtlFp"}, {"claim": "Twelve"},
            {"claim": "Eleven"}]}),
    ));
    assert_eq!(results(&run, 3), ["proved", "proved", "refuted"]);
    let proved = run.item(0);
    assert_eq!(proved["record"]["basis"]["type"], "closed-form");
    assert_eq!(proved["record"]["basis"]["analysis"], "fixed-priority");
    assert_eq!(proved["record"]["backend"], "en-7");
    assert!(proved.get("axes").is_none());
    let miss = &run.item(2)["counterexample"]["counterexample"];
    assert_eq!(miss["type"], "schedulability-miss", "{miss}");
    assert_eq!(miss["miss"]["task"], "c", "{miss}");
    assert_eq!(miss["miss"]["response"]["numerator"], "12", "{miss}");
    assert_eq!(miss["miss"]["bound"]["numerator"], "11", "{miss}");
}

/// FR-633, FR-247: EDF and AMC each settle their holding and low-mode or
/// utilization miss cases through the native-analyze request wire.
#[trace("TC-1593", "FR-633-AC-3", "FR-247-AC-2", "FR-247-AC-3")]
#[test]
fn edf_and_amc_schedulability_items_settle_through_the_wire() {
    fn schedule_source(task_set: &str, claims: &str) -> String {
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile t = \"filament.temporal.complete/v1\";\n\
             dimension Time;\nunit ms : Time = rational(1, 1);\n\
             {task_set}\n{claims}"
        )
    }

    fn run_schedule(name: &str, source: &str, claim: &str) -> crate::analyze_cli_support::Run {
        let ws = Workspace::new(name);
        let path = request_over(
            &ws,
            source,
            &crate::counter::document(false),
            &[],
            json!({"models": [], "items": [{"claim": claim}]}),
        );
        analyze(&path)
    }

    let edf_task_set = |third| {
        format!(
            "taskset Ctl {{\n\
             task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
             task b periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
             task c periodic 12 ms deadline 12 ms wcet {third} ms priority 3 lo;\
             }}"
        )
    };
    let edf_claim = "schedulable CtlEdf on Ctl under edf;";
    let edf_holds = run_schedule(
        "schedulability-edf-holds",
        &schedule_source(&edf_task_set(5), edf_claim),
        "CtlEdf",
    );
    let edf_item = edf_holds.item(0);
    assert_eq!(label(&edf_item), "proved", "{}", edf_holds.document());
    assert_eq!(edf_item["record"]["basis"]["analysis"], "edf");
    assert_eq!(edf_item["record"]["certification"], "certified");

    let edf_refuted = run_schedule(
        "schedulability-edf-refuted",
        &schedule_source(&edf_task_set(6), edf_claim),
        "CtlEdf",
    );
    let edf_miss = &edf_refuted.item(0)["counterexample"]["counterexample"];
    assert_eq!(label(&edf_refuted.item(0)), "refuted", "{edf_miss}");
    assert_eq!(edf_miss["type"], "schedulability-miss");
    assert_eq!(edf_miss["miss"]["utilization"]["numerator"], "13");
    assert_eq!(edf_miss["miss"]["utilization"]["denominator"], "12");

    let amc_task_set = |low, high| {
        format!(
            "taskset Mc {{\n\
             task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
             task b periodic 6 ms deadline 6 ms wcet {low} ms priority 2 hi wcet_hi {high} ms;\
             }}"
        )
    };
    let amc_claim = "schedulable McAmc on Mc under amc;";
    let amc_holds = run_schedule(
        "schedulability-amc-holds",
        &schedule_source(&amc_task_set(1, 3), amc_claim),
        "McAmc",
    );
    let amc_item = amc_holds.item(0);
    assert_eq!(label(&amc_item), "proved", "{}", amc_holds.document());
    assert_eq!(amc_item["record"]["basis"]["analysis"], "amc-rtb");
    assert_eq!(amc_item["record"]["certification"], "certified");

    let amc_refuted = run_schedule(
        "schedulability-amc-refuted",
        &schedule_source(&amc_task_set(5, 5), amc_claim),
        "McAmc",
    );
    let amc_miss = &amc_refuted.item(0)["counterexample"]["counterexample"];
    assert_eq!(label(&amc_refuted.item(0)), "refuted", "{amc_miss}");
    assert_eq!(amc_miss["type"], "schedulability-miss");
    assert_eq!(amc_miss["miss"]["task"], "b");
    assert_eq!(amc_miss["miss"]["mode"], "lo");
}

/// budgets: EDF's default QPA demand-point cap settles
/// incomplete through the native-analyze request path.
#[trace("TC-1593")]
#[trace("FR-621-AC-37")]
#[test]
fn edf_qpa_default_demand_point_cap_settles_incomplete_through_analyze() {
    let period = 1_048_580_u64;
    let long_period = period * period + 1;
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         dimension Time;\nunit ms : Time = rational(1, 1);\n\
         taskset Many {{\n\
         task a periodic {period} ms deadline {period} ms wcet {} ms priority 1 lo;\n\
         task b periodic {long_period} ms deadline {long_period} ms wcet {period} ms priority 2 lo;\n\
         }}\n\
         schedulable ManyEdf on Many under edf;\n",
        period - 1
    );
    let ws = Workspace::new("family-edf-demand-point-limit");
    let request = request_over(
        &ws,
        &unit,
        &crate::counter::document(false),
        &[],
        json!({"models": [], "items": [{"claim": "ManyEdf"}]}),
    );
    let run = analyze(&request);
    let item = run.item(0);
    assert_eq!(run.exit, 22, "{}", run.document());
    assert_eq!(label(&item), "incomplete", "{item}");
    let cause = &item["record"]["cause"];
    assert_eq!(cause["kind"], "limit-reached", "{item}");
    assert_eq!(cause["limit"], "max_demand_points", "{item}");
    assert_eq!(cause["value"], 1_048_576, "{item}");
    assert_eq!(cause["setting"], "schedule.max_demand_points", "{item}");
}

/// FR-635-AC-1, AC-2: an item naming a process provider handed to
/// `analyze_with_providers` settles on it, the registry lists it, and another
/// item is unchanged by it. The provider stands where the driver passes a
/// started plugin session (FR-635 "One rule for every provider-routing
/// entry"); starting the plugin process is the driver's transport.
#[trace("TC-1595", "FR-635-AC-1")]
#[trace("TC-1595", "FR-635-AC-2")]
#[test]
fn an_item_naming_a_registered_provider_settles_on_it() {
    use fsl_analyze::provider::ProviderVerdict;
    let provider = PROCESS_PROVIDER.to_owned();
    let body = "function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n".to_owned()
        + &crate::analyze_cli_support::bounded();
    let ws = Workspace::new("family-provider");
    let request = counter_request(
        &ws,
        &body,
        json!([{"claim": "Even", "kind": "value-validity", "backend": provider},
            {"claim": "Bounded"}]),
    );
    let run = crate::analyze_cli_support::analyze_with_providers(
        &request,
        vec![process_provider(PROCESS_PROVIDER, ProviderVerdict::Proved)],
    );
    let item = run.item(0);
    assert_eq!(label(&item), "proved");
    assert_eq!(item["record"]["backend"], provider.as_str());
    // FR-635: the test provider is a process plugin, so its proof is trusted.
    assert_eq!(item["record"]["certification"], "trusted");
    let registry: Vec<Value> = run.document()["registry"]
        .as_array()
        .expect("registry")
        .iter()
        .map(|entry| entry["backend"].clone())
        .collect();
    assert!(registry.contains(&json!(provider)));
    assert!(registry.contains(&json!("en-1")) && registry.contains(&json!("en-7")));
    // FR-635 "Outputs": each entry carries its backend's FSpec FR-331 tool.
    assert!(run.document()["registry"]
        .as_array()
        .expect("registry")
        .iter()
        .all(|entry| entry["tool"]["name"]
            .as_str()
            .is_some_and(|name| !name.is_empty())));
    assert_eq!(label(&run.item(1)), "proved");
}

/// A process provider double: a `Process`-origin descriptor advertising
/// (`value-validity`, `unbounded`) over `Integer`, whose handle always
/// answers `verdict`. It stands where the driver passes a started plugin
/// session; the real plugin process is the driver's test (QSL-2283).
#[derive(Debug)]
pub(crate) struct AnsweringProvider(pub(crate) fsl_analyze::provider::ProviderVerdict);

impl fsl_analyze::provider::ExternalProvider for AnsweringProvider {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            assert_eq!(request.backend().as_str(), PROCESS_PROVIDER);
            for (item, target) in request.items().iter().zip(request.targets()) {
                assert_eq!(item.occurrence(), target.claim());
            }
            crate::provider_test_support::answers(
                request,
                request
                    .items()
                    .iter()
                    .map(|_| crate::provider_test_support::copy_verdict(&self.0)),
            )
        })
    }
}

pub(crate) const PROCESS_PROVIDER: &str = "fsl.test-process-provider";

pub(crate) fn process_descriptor(backend: &str) -> fsl_route::BackendDescriptor {
    use filament_checked::model::capability::Capability;
    fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(backend)),
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        vec![(
            Some(capability_wire(Capability::ValueValidity)),
            Some(fsl_route::Mode::Unbounded.to_wire()),
        )],
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the descriptor advertises the external value arm")
}

pub(crate) fn process_provider(
    backend: &str,
    verdict: fsl_analyze::provider::ProviderVerdict,
) -> fsl_analyze::analyze::Engine {
    fsl_analyze::analyze::Engine::external(
        process_descriptor(backend),
        fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
        Box::new(AnsweringProvider(verdict)),
    )
    .expect("the descriptor is unbounded")
}

/// FR-635 "One rule for every provider-routing entry": a process provider
/// handed to `analyze_with_providers` registers beside `Engines::fsl()`, an
/// item naming it settles on it with certification `trusted`, the registry
/// lists it, and an item that does not negotiate to it is unchanged.
#[trace("TC-1595", "FR-635-AC-2")]
#[test]
fn analyze_with_providers_registers_a_process_provider() {
    use fsl_analyze::provider::ProviderVerdict;
    let body = "function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n".to_owned()
        + &crate::analyze_cli_support::bounded();
    let ws = Workspace::new("family-process-provider");
    let request = counter_request(
        &ws,
        &body,
        json!([{"claim": "Even", "kind": "value-validity", "backend": PROCESS_PROVIDER},
            {"claim": "Bounded"}]),
    );
    let run = crate::analyze_cli_support::analyze_with_providers(
        &request,
        vec![process_provider(PROCESS_PROVIDER, ProviderVerdict::Proved)],
    );
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["record"]["certification"], "trusted", "{item}");
    // FR-635 "Outputs": the sorted `{backend, tool}` of every registered
    // backend, the provider's with the tool it was registered with.
    let entries = run.document()["registry"]
        .as_array()
        .expect("registry")
        .clone();
    let registry: Vec<Value> = entries
        .iter()
        .map(|entry| entry["backend"].clone())
        .collect();
    assert!(registry.contains(&json!(PROCESS_PROVIDER)), "{registry:?}");
    assert!(registry.contains(&json!("en-1")), "{registry:?}");
    let mut sorted: Vec<&str> = registry.iter().filter_map(Value::as_str).collect();
    sorted.sort_unstable();
    let listed: Vec<&str> = registry.iter().filter_map(Value::as_str).collect();
    assert_eq!(listed, sorted, "the registry is sorted by backend");
    let provider = entries
        .iter()
        .find(|entry| entry["backend"] == PROCESS_PROVIDER)
        .expect("the provider is listed");
    assert_eq!(
        provider["tool"],
        json!({"name": "test-provider", "version": "1"}),
        "{provider}"
    );
    let en1 = entries
        .iter()
        .find(|entry| entry["backend"] == "en-1")
        .expect("en-1 is listed");
    assert_eq!(en1["tool"]["name"], "fsl-analyze", "{en1}");
    let without = analyze(&request);
    assert_eq!(run.item(1), without.item(1));
}

/// A provider that records the FSpec FR-331 `request` member `analyze`
/// built for it, as the typed request serializes it, with the negotiated
/// manifest entry's backend, and answers `proved`.
#[derive(Debug, Default)]
struct RecordingProvider(std::sync::Arc<std::sync::Mutex<Vec<(Value, String)>>>);

impl fsl_analyze::provider::ExternalProvider for RecordingProvider {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            // The package member is the v2 document's own bytes.
            let document: Value =
                serde_json::from_slice(request.package().bytes()).expect("the package is JSON");
            assert!(document.is_object());
            // The manifest is the registry snapshot, and the negotiated entry is
            // one of its descriptors.
            let snapshot: Vec<&str> = request
                .manifest()
                .iter()
                .map(|descriptor| descriptor.id().as_str())
                .collect();
            assert!(
                snapshot.contains(&request.backend().as_str()),
                "{snapshot:?}"
            );
            assert!(snapshot.contains(&"en-1"), "{snapshot:?}");
            let wire = serde_json::to_value(request).expect("the request serializes");
            self.0
                .lock()
                .expect("the record")
                .push((wire, request.descriptor().id().to_string()));
            crate::provider_test_support::answers(
                request,
                request
                    .items()
                    .iter()
                    .map(|_| fsl_analyze::provider::ProviderVerdict::Proved),
            )
        })
    }
}

/// FSpec FR-331's `Request` definition with the checked-package schema it refers to.
fn fr331_request_schema() -> jsonschema::JSONSchema {
    let schema = crate::published_fspec::json("proposals/backend-provider-v1/schema.json");
    let package = crate::published_fspec::json("proposals/checked-package-v2/schema.json");
    let request = json!({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/Request",
    });
    jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .with_document("urn:filament:checked-package:v2".to_owned(), package)
        .compile(&request)
        .expect("the schema compiles")
}

/// FR-635 "How a process provider runs an item", FSpec FR-331: for the
/// `Boolean` value clause `Even`, which has no requirement record, the
/// request `analyze` builds carries the package's emitted bytes, the
/// caller's `deadline_ms`, and one item at the analyze request index whose
/// claim is the clause occurrence, whose extent is unbounded over the
/// parameter's integer domain, and whose backend is the negotiated
/// provider, its one candidate; the request validates against FSpec's
/// `Request` schema, and the negotiated manifest entry is the provider's.
#[trace("TC-1595", "FR-635-AC-1")]
#[test]
fn analyze_builds_the_fr331_request_for_a_boolean_value_clause() {
    let body = "function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n".to_owned()
        + &crate::analyze_cli_support::bounded();
    let ws = Workspace::new("family-provider-request");
    let request = counter_request(
        &ws,
        &body,
        json!([{"claim": "Bounded"},
            {"claim": "Even", "kind": "value-validity", "backend": PROCESS_PROVIDER}]),
    );
    let recording = RecordingProvider::default();
    let sent = std::sync::Arc::clone(&recording.0);
    let limits = fsl_analyze::provider::ProviderLimits {
        deadline_ms: 250,
        ..fsl_analyze::provider::ProviderLimits::default()
    };
    let engine = fsl_analyze::analyze::Engine::external(
        process_descriptor(PROCESS_PROVIDER),
        fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
        Box::new(recording),
    )
    .expect("the descriptor is unbounded");
    let options = fsl_analyze::provider::ProviderOptions {
        provider_limits: limits,
        ..Default::default()
    };
    let run =
        crate::analyze_cli_support::analyze_with_providers_under(&request, vec![engine], &options);
    assert_eq!(label(&run.item(1)), "proved", "{}", run.document());
    let sent = sent.lock().expect("the record").clone();
    let [(sent, manifest_entry)] = sent.as_slice() else {
        panic!("one request: {sent:?}");
    };
    assert_eq!(manifest_entry, PROCESS_PROVIDER);
    let schema = fr331_request_schema();
    if let Err(errors) = schema.validate(sent) {
        let errors: Vec<_> = errors.map(|error| error.to_string()).collect();
        panic!("the request violates FR-331: {errors:?}\n{sent}");
    }
    assert_eq!(sent["deadline_ms"], 250);
    let items = sent["items"].as_array().expect("items");
    assert_eq!(items.len(), 1, "{sent}");
    let item = &items[0];
    // The item's position in this one-item request, not its analyze index
    // (1), which the verdict is joined back to.
    assert_eq!(item["request_index"], 0);
    assert_eq!(item["kind"], "value-validity");
    assert_eq!(item["backend"], PROCESS_PROVIDER);
    assert_eq!(
        item["candidates"],
        json!({"type": "set", "backends": [PROCESS_PROVIDER]})
    );
    assert_eq!(item["extent"]["classification"], "unbounded", "{item}");
    let domains = item["extent"]["domains"].as_array().expect("domains");
    assert_eq!(domains.len(), 1, "{item}");
    assert_eq!(domains[0]["kind"], "integer", "{item}");
    // The claim is the clause occurrence: `Even`'s body at its declaration.
    assert!(
        matches!(
            item["claim"]["occurrence"]["role"].as_str(),
            Some("claim" | "declaration")
        ),
        "{item}"
    );
    // A request whose item has lost its domain is not an FR-331 request,
    // so the validation above is not vacuous.
    let mut defective = sent.clone();
    defective["items"][0]["extent"]["domains"] = json!([]);
    assert!(!schema.is_valid(&defective));
}

/// A process provider repeating a linked `BackendId` refuses the request
/// `invalid-request` naming `providers` before any item runs.
#[test]
fn analyze_with_providers_refuses_a_repeated_backend() {
    use fsl_analyze::provider::ProviderVerdict;
    let ws = Workspace::new("family-provider-repeat");
    let request = counter_request(
        &ws,
        &crate::analyze_cli_support::bounded(),
        json!([{"claim": "Bounded"}]),
    );
    let run = crate::analyze_cli_support::analyze_with_providers(
        &request,
        vec![process_provider("en-1", ProviderVerdict::Proved)],
    );
    assert_eq!(run.exit, 20);
    let document = run.document();
    assert_eq!(document["items"], json!([]), "{document}");
    assert!(document.to_string().contains("providers"), "{document}");
}

/// The `Rpc` request at timeout `t` with `claim` and the request members
/// `extra`.
pub(crate) fn rpc_request(ws: &Workspace, t: u32, claim: &str, extra: Value) -> std::path::PathBuf {
    request_over(
        ws,
        &rpc_unit(t, claim),
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        extra,
    )
}

/// The `Ctl` request (third WCET 5) with `claims` and `items`.
pub(crate) fn ctl_request(ws: &Workspace, claims: &str, items: Value) -> std::path::PathBuf {
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile t = \"filament.temporal.complete/v1\";\n{}",
        ctl_body(5, claims)
    );
    request_over(
        ws,
        &unit,
        &crate::counter::document(false),
        &[],
        json!({"models": [], "items": items}),
    )
}

/// FR-640-AC-12 (TC-2243), analyze and replay half: an event-position hyper
/// clause whose two traces range over two models carries one clock row per
/// trace, so it compiles, analyzes to a verdict and, when refuted, replays
/// under the two rows' configurations; it is never `not-yet-implemented`.
#[trace("TC-2243", "FR-640-AC-12")]
#[test]
fn a_hyper_clause_over_two_models_analyzes_and_replays_per_trace() {
    let declaration = "hyper Saves using e over behaviours (v: V::Vault, w: N::Vault) \
                       forall trace a of V forall trace b of N \
                       { always[0,3] holds(v.l @ a = w.l @ b) }";
    let (unit, model, other, snapshot) =
        crate::hyper_world::two_model_request_files((1, 0), declaration);
    let unit = unit.replace(
        "profile p =",
        "profile e = \"filament.temporal.event-position.false-extension/v1\";\nprofile p =",
    );
    let ws = Workspace::new("family-hyper-two-models");
    ws.write("other.json", &other);
    let mut models = request_members(None)["models"].clone();
    models.as_array_mut().expect("models").push(
        json!({"format": "semantic-ir/2.0.0", "source": {"file": "other.json",
            "authority": "test", "identity": "vault-other-model", "document": "VaultOther",
            "formal_revision": 1}}),
    );
    let run = analyze(&request_over(
        &ws,
        &unit,
        &model,
        &[snapshot],
        json!({"models": models, "items": [{"claim": "Saves"}]}),
    ));
    let item = run.item(0);
    assert_ne!(
        item["record"]["diagnostic"]["cause"], "not-yet-implemented",
        "{item}"
    );
    let verdict = label(&item);
    // FR-173-AC-6's HP-2 `l` body: the two vaults' `l` differ, so it is refuted.
    assert_eq!(verdict, "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

/// FR-640-AC-12 (TC-2243): the hyper model checker refutes a two-model
/// event-position hyper clause over the two-alias Vault world, and its
/// counterexample, one trace per trace variable, replays through
/// `fsl_replay` and settles `refuted`.
#[trace("TC-2243", "FR-640-AC-12")]
#[test]
fn a_two_model_hyper_counterexample_replays_through_the_engine() {
    use filament_exact::Cancel;
    use fsl_replay::{
        replay_hyper_trace_tuple, settle_hyper_check, HyperOutcome, ModelCheckLimits, TerminalValue,
    };

    let declaration = "hyper Saves using ep over behaviours (v: V::Vault, w: N::Vault) \
         forall trace s of V forall trace n of N \
         { always[0,3] holds(v.l @ s <= w.l @ n) }";
    let world = crate::hyper_world::World::with_second_vaults(
        crate::hyper_world::Vault::Secure,
        &[("saving", (0, 1))],
        &[("normal", (0, 0))],
        declaration,
    );
    let limits = ModelCheckLimits::default();
    let outcome = world
        .run_selecting(fsl_route::reductions::Reductions::default())
        .expect("the two-model hyper item runs");
    let HyperOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("Saves is refuted by the initial model values: {outcome:?}");
    };

    let cancel = Cancel::new();
    let root = crate::route::TestRoot::with_cancel(&cancel);
    let mut exec = root.exec();
    let mut replay = world.replay_request(&cancel);
    replay.instance = vec![
        ("v".to_owned(), "saving".to_owned()),
        ("w".to_owned(), "normal".to_owned()),
    ];
    replay.max_witness_set = limits.max_witness_set;
    replay.max_states = u64::try_from(limits.limits.max_states).unwrap_or(u64::MAX);
    replay.identity = limits.identity;
    assert!(matches!(
        replay_hyper_trace_tuple(&replay, counterexample, &mut exec)
            .map(fsl_replay::ModelTraceSettlement::into_observation),
        Ok(fsl_replay::ModelTraceObservation::Reproduced { .. })
    ));
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = settle_hyper_check(
        outcome,
        &fsl_replay::HyperSettlementRequest {
            replay,
            limits,
            requested: &[],
        },
        &mut output_admission,
        &mut exec,
    )
    .expect("the replayed counterexample settles");
    assert!(matches!(record.value(), TerminalValue::Refuted));
}

/// [`refinement_request`] with every item's `abstract_subject` removed, so
/// the item takes FR-630's default abstract initial states, over the concrete
/// snapshots of counter `a` at each of `values`.
fn refinement_request_without_abstract(
    ws: &Workspace,
    body: &str,
    items: Value,
    values: &[i64],
) -> std::path::PathBuf {
    let path = refinement_request(ws, body, items);
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("json");
    let request = &mut document["request"];
    for item in request["items"].as_array_mut().expect("items") {
        item["temporal"]
            .as_object_mut()
            .expect("temporal")
            .remove("abstract_subject");
    }
    let mut starts = Vec::new();
    for value in values {
        let identity = format!("start-{value}");
        let snapshot = String::from_utf8(crate::analyze_cli_support::counter_snapshot(&[(
            "a", *value,
        )]))
        .expect("the fixture is UTF-8")
        .replace(
            "\"identity\":\"start\"",
            &format!("\"identity\":\"{identity}\""),
        );
        ws.write(&format!("{identity}.json"), snapshot.as_bytes());
        request["documents"]
            .as_array_mut()
            .expect("documents")
            .push(json!({"file": format!("{identity}.json")}));
        starts.push(json!({"authority": "test", "identity": identity}));
    }
    request["subject"]["initial_states"] = json!(starts);
    request["subject"]["universes"] = json!(starts);
    ws.write("analyze.json", document.to_string().as_bytes())
}

/// The refinement item for `claim` with no `abstract_subject`, under
/// `max_candidates` when given.
fn default_initial_item(claim: &str, max_candidates: Option<u64>) -> Value {
    let mut item = json!({"claim": claim, "kind": "refinement",
        "temporal": {"item_kind": "refinement"}});
    if let Some(cap) = max_candidates {
        item["temporal"]["limits"] = json!({"max_candidates": cap});
    }
    item
}

/// FR-630-AC-5 (completions and cap): with no `abstract_subject`, a field the
/// mapping does not fix ranges over its type (`Int[0, 3]`, four completions)
/// and the enumeration is charged to one `max_candidates` total across every
/// concrete initial state.
#[trace("TC-2964", "FR-630-AC-5")]
#[test]
fn default_abstract_initial_states_are_every_admissible_completion() {
    let body = "refinement Hidden using t0 abstract Spec concrete M {\n\
        population Spec::counters from M::counters;\n\
        object Spec::Counter from M::Counter { }\n\
        step M::Counter::inc -> stutter;\n}\n";

    let ws = Workspace::new("family-refinement-default-initial");
    let run = analyze(&refinement_request_without_abstract(
        &ws,
        body,
        json!([
            default_initial_item("Hidden", None),
            default_initial_item("Hidden", Some(3)),
        ]),
        &[0],
    ));
    assert_eq!(results(&run, 2), ["proved", "incomplete"]);
    let stopped = run.item(1);
    assert_eq!(stopped["category"], "incomplete", "{stopped}");
    assert_eq!(
        stopped["record"]["cause"]["kind"], "limit-reached",
        "{stopped}"
    );
    assert_eq!(
        stopped["record"]["cause"]["limit"], "max_candidates",
        "{stopped}"
    );
    assert_eq!(
        stopped["record"]["cause"]["setting"], "expansion.max_candidates",
        "{stopped}"
    );

    let ws = Workspace::new("family-refinement-default-initial-two");
    let run = analyze(&refinement_request_without_abstract(
        &ws,
        body,
        json!([
            default_initial_item("Hidden", Some(4)),
            default_initial_item("Hidden", Some(8)),
        ]),
        &[0, 1],
    ));
    assert_eq!(results(&run, 2), ["incomplete", "proved"]);
    assert_eq!(run.item(0)["record"]["cause"]["limit"], "max_candidates");
}

/// FR-630-AC-5 (TC-2964): the refinement row `value = self.value + 3` types
/// `Int[3, 6]`, which does not conform to the abstract field type `Int[0, 3]`
/// (ADR-016 SC-2), so S3 refuses it `ill_typed`/`type-mismatch` and no item
/// is analyzed.
#[trace("TC-2964", "FR-630-AC-5")]
#[test]
fn a_mapping_that_does_not_conform_to_the_abstract_field_is_refused() {
    let body = refinement_stepping("Shifted", "self.value + 3", "stutter", "");
    let ws = Workspace::new("family-refinement-shifted-refused");
    let run = analyze(&refinement_request_without_abstract(
        &ws,
        &body,
        json!([default_initial_item("Shifted", None)]),
        &[1],
    ));
    let document = run.document();
    let diagnostic = &document["diagnostics"][0];
    assert_eq!(diagnostic["code"], "ill_typed", "{document}");
    assert_eq!(diagnostic["cause"], "type-mismatch", "{document}");
    let unit = std::fs::read(ws.path("program.fsl")).expect("the unit");
    let (start, end) = (
        usize::try_from(diagnostic["locus"]["start"].as_u64().expect("a start"))
            .expect("an offset"),
        usize::try_from(diagnostic["locus"]["end"].as_u64().expect("an end")).expect("an offset"),
    );
    assert_eq!(&unit[start..end], b"self.value + 3", "{document}");
    assert_eq!(document["items"], json!([]), "{document}");
}

/// Add the field `elapsed: Quantity<ms>` to the Counter document at `path`,
/// under the unit bound `max 3` when `bounded`.
fn add_elapsed(ws: &Workspace, path: &str, package: &str, bounded: bool) {
    let file = ws.path(path);
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&file).expect("the model document")).expect("JSON");
    let counter = format!("ix://{package}/Counter");
    let elapsed = format!("{counter}/elapsed");
    let origin = json!({"generated": {"generatorIdentity": elapsed, "generatorVersion": "1.0.0",
        "inputIdentities": [elapsed]}});
    for node in document["types"].as_array_mut().expect("types") {
        if node["identity"] != json!(counter) {
            continue;
        }
        node["fields"].as_array_mut().expect("fields").push(json!({
            "identity": elapsed, "name": "elapsed", "typeRef": "ix://filament/unit/ms",
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin,
        }));
        if bounded {
            node["constraints"]
                .as_array_mut()
                .expect("constraints")
                .push(json!({
                    "identity": format!("{counter}/constraints/elapsedMax"), "keyword": "max",
                    "operands": {"value": "3"}, "appliesTo": "ix://filament/unit/ms",
                    "diagnosticCode": "bound.elapsed", "origin": origin,
                }));
        }
    }
    std::fs::write(&file, document.to_string()).expect("write");
}

/// Set `elapsed` to `ms` milliseconds in each Counter object of the snapshot
/// at `path`.
fn set_elapsed(ws: &Workspace, path: &str, ms: i64) {
    let file = ws.path(path);
    let mut snapshot: Value =
        serde_json::from_slice(&std::fs::read(&file).expect("the snapshot")).expect("JSON");
    for population in snapshot["populations"].as_array_mut().expect("populations") {
        for object in population["objects"].as_array_mut().expect("objects") {
            object["fields"]["elapsed"] = json!({"kind": "quantity", "unit": "ms",
                "magnitude": {"kind": "rational", "numerator": ms.to_string(),
                    "denominator": "1"}});
        }
    }
    std::fs::write(&file, snapshot.to_string()).expect("write");
}

/// FR-630-AC-6 (TC-2971): a well-typed mapping whose image violates an
/// abstract unit bound has no admissible completion: `Late` over `elapsed`
/// 2 ms maps to 4 ms above the bound `max 3` and is `InitialNotAbstract` at
/// position 0, a replayed one-state counterexample; over `elapsed` 1 ms (3 ms,
/// the bound itself) it is proved.
#[trace("TC-2971", "FR-630-AC-6")]
#[test]
fn an_image_outside_an_abstract_unit_bound_is_initial_not_abstract() {
    let body = "dimension Time;\nunit s : Time = rational(1, 1);\nunit ms : Time = rational(1, 1000) * s;\n\
         refinement Late using t0 abstract Spec concrete M {\n\
         population Spec::counters from M::counters;\n\
         object Spec::Counter from M::Counter { value = self.value; elapsed = self.elapsed + 2 ms; }\n\
         step M::Counter::inc -> Spec::Counter::inc(self);\n}\n";
    for (elapsed, expected) in [(2, "refuted"), (1, "proved")] {
        let ws = Workspace::new(&format!("family-refinement-unit-bound-{elapsed}"));
        let request = refinement_request_without_abstract(
            &ws,
            body,
            json!([default_initial_item("Late", None)]),
            &[0],
        );
        add_elapsed(&ws, "model.json", "test/counter", false);
        add_elapsed(&ws, "spec.json", SPEC, true);
        for snapshot in [
            "start.json",
            "start-0.json",
            "spec-start.json",
            "spec-start-one.json",
        ] {
            if ws.path(snapshot).exists() {
                set_elapsed(&ws, snapshot, elapsed);
            }
        }
        let run = analyze(&request);
        let item = run.item(0);
        assert_eq!(label(&item), expected, "{}", run.document());
        if expected == "refuted" {
            assert_eq!(
                item["counterexample"]["refinement_failure"],
                json!({"kind": "InitialNotAbstract", "initial": "0"}),
                "{item}"
            );
            assert_eq!(
                item["replay"]["status"], "reproduced-with-evaluated-witness",
                "{item}"
            );
        }
    }
}

/// Check all item bytes, including certificate decision and replay evidence.
/// Only the admitted ceiling itself differs between the two documents.
fn native_spill_parity(
    prepare: impl Fn(&Workspace) -> std::path::PathBuf,
    selected: fsl_analyze::model_check::FingerprintOptions,
) -> Value {
    use crate::analyze_cli_support::native_with_search_controls;
    let execute = |fp, ceiling| {
        let ws = Workspace::new("native-spill-parity");
        let path = prepare(&ws);
        native_with_search_controls(&ws, &path, fp, ceiling)
    };
    // FR-621-AC-37: the item's accounting retains the spill ceiling it was run
    // under, so the in-memory document has no such member; every other byte of
    // an item is the same under both strategies (FR-126-AC-34).
    let without_ceiling = |document: &Value| {
        let mut items = document["items"].clone();
        for item in items.as_array_mut().into_iter().flatten() {
            if let Some(accounting) = item["accounting"].as_object_mut() {
                accounting.remove("spill_memory_ceiling_bytes");
            }
        }
        serde_json::to_vec(&items).unwrap()
    };
    let run = |fp| {
        let memory = execute(fp, None);
        let disk = execute(fp, Some(1024));
        assert!(
            memory["items"]
                .as_array()
                .into_iter()
                .flatten()
                .all(|item| item["accounting"].get("spill_memory_ceiling_bytes").is_none()),
            "the in-memory run records no spill ceiling: {memory}"
        );
        // The first item is the claim's state search: the disk run ran it under
        // the 1024-byte ceiling and its accounting says so; no item carries any
        // other ceiling.
        assert_eq!(
            disk["items"][0]["accounting"]["spill_memory_ceiling_bytes"], 1024,
            "the disk run's state search retains its spill ceiling: {disk}"
        );
        assert!(
            disk["items"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|item| item["accounting"].get("spill_memory_ceiling_bytes"))
                .all(|ceiling| *ceiling == 1024),
            "an item names the ceiling it ran under: {disk}"
        );
        assert_eq!(without_ceiling(&disk), without_ceiling(&memory));
        disk
    };
    run(None);
    run(Some(selected))
}

fn measured_search_results(document: &Value, seed: &str, selected_items: usize) {
    let items = document["items"].as_array().expect("native items");
    assert!(
        items.len() >= selected_items,
        "caller-selected items are retained: {document}"
    );
    for item in items.iter().take(selected_items) {
        if item["record"]["result"] == "inconclusive" {
            let cause = &item["record"]["cause"];
            assert_eq!(cause["kind"], "fingerprint-collision-bound");
            assert!(
                cause["fingerprint_bits"] == 64,
                "the selected fingerprint width is retained: {item}"
            );
            assert_eq!(cause["fingerprint_seed"], seed, "{item}");
            assert!(
                cause["fingerprint_key_inputs"]
                    .as_u64()
                    .is_some_and(|count| count > 0),
                "the collision bound retains its input count: {item}"
            );
        }
    }
    fsl_replay::read_outcome_document(&serde_json::to_vec(document).expect("native document JSON"))
        .expect("strict native outcome read");
}

#[trace("FR-621-AC-37", "FR-621-AC-38", "FR-126-AC-33", "FR-126-AC-34")]
#[test]
fn native_hyper_search_controls_survive_complete_and_refuted_graphs() {
    use crate::hyper_world::{
        non_interference, request_files_over_starts, Vault, EQUAL_INPUTS, STARTS,
    };
    use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
    for (vault, expected) in [(Vault::Secure, "inconclusive"), (Vault::Leaky, "refuted")] {
        let (unit, model, snapshots) =
            request_files_over_starts(vault, false, &STARTS, &non_interference(EQUAL_INPUTS));
        let prepare = |ws: &Workspace| {
            request_over(
                ws,
                &unit,
                &model,
                &snapshots,
                json!({"items":[{"claim":"NonInterference"}],"invocation":crate::analyze_cli_support::function_invocation()}),
            )
        };
        let document = native_spill_parity(
            prepare,
            FingerprintOptions {
                bits: FingerprintBits::Bits64,
                seed: FingerprintSeed::from_hex(&"54".repeat(32)).expect("selected seed"),
            },
        );
        assert_eq!(
            document["items"][0]["record"]["result"], expected,
            "{document}"
        );
        measured_search_results(&document, &"54".repeat(32), 1);
        if expected == "refuted" {
            assert_eq!(document["items"][0]["replay"]["reproduced"], true);
        }
    }
}

#[trace("FR-621-AC-37", "FR-621-AC-38", "FR-126-AC-33", "FR-126-AC-34")]
#[trace("FR-630-AC-14")]
#[test]
fn native_refinement_search_controls_survive_complete_and_refuted_graphs() {
    use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
    let body = refinement("Same", "self.value", "")
        + &refinement("Off", "if self.value = 0 then 1 else self.value", "");
    let prepare = |ws: &Workspace| {
        refinement_request(
            ws,
            &body,
            json!([{"claim":"Same","kind":"refinement","temporal":{"item_kind":"refinement"}},{"claim":"Off","kind":"refinement","temporal":{"item_kind":"refinement","abstract_subject":abstract_start("spec-start-one")}}]),
        )
    };
    let document = native_spill_parity(
        prepare,
        FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"55".repeat(32)).expect("selected seed"),
        },
    );
    assert_eq!(
        document["items"][0]["record"]["result"], "inconclusive",
        "{document}"
    );
    assert_eq!(
        document["items"][1]["record"]["result"], "refuted",
        "{document}"
    );
    measured_search_results(&document, &"55".repeat(32), 2);
    assert_eq!(
        document["items"][1]["replay"]["status"], "reproduced-with-evaluated-witness",
        "{document}"
    );
}

#[trace("FR-621-AC-37", "FR-621-AC-38", "FR-126-AC-33", "FR-126-AC-34")]
#[test]
fn native_relation_search_controls_survive_complete_and_refuted_graphs() {
    use crate::hyper_world::{request_files_over_starts, Vault, STARTS};
    use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
    let body = format!(
        "{}\nrelation No using v over (x: V::Vault::step, y: V::Vault::step) {{ false }}",
        crate::relation_claims_support::DETERMINISTIC
    );
    let (unit, model, snapshots) = request_files_over_starts(Vault::Secure, false, &STARTS, &body);
    let prepare = |ws: &Workspace| {
        request_over(
            ws,
            &unit,
            &model,
            &snapshots,
            json!({"items":[{"claim":"Det"},{"claim":"No"}],"invocation":crate::analyze_cli_support::function_invocation()}),
        )
    };
    let document = native_spill_parity(
        prepare,
        FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"56".repeat(32)).expect("selected seed"),
        },
    );
    assert_eq!(
        document["items"][0]["record"]["result"], "inconclusive",
        "{document}"
    );
    assert_eq!(
        document["items"][1]["record"]["result"], "refuted",
        "{document}"
    );
    measured_search_results(&document, &"56".repeat(32), 2);
    assert_eq!(document["items"][1]["replay"]["reproduced"], true);
}

/// FR-940-AC-65, FR-940-AC-66: a program request that selects only relation,
/// refinement and universal hyper claims settles over the one strict read-back
/// of the program's own emission, through the package settlement a package
/// selection reaches. The same unit whose emission only its graph survives
/// settles over the checked source with the same result and starts no strict
/// read, so no source capability narrows. A hyper clause whose `match` row
/// reads an operation's argument has no package form yet: it keeps settling
/// over the checked source.
#[trace("FR-940-AC-65", "FR-940-AC-66")]
#[test]
fn relation_refinement_and_hyper_items_settle_over_the_program_read_back() {
    use crate::hyper_world::{
        non_interference, request_files, request_files_over_starts, Vault, EQUAL_INPUTS, STARTS,
    };
    use crate::relation_claims_support::DETERMINISTIC;
    let mut invocation = crate::analyze_cli_support::function_invocation();
    invocation["authority"] = json!("test");
    invocation["identity"] = json!("family-read-back");

    let body = refinement("Same", "self.value", "");
    let whole = "hyper Whole using inf over behaviours () \
                 forall trace a of V forall trace b of V { always holds(true) }";
    let (whole_unit, whole_model, whole_snapshot) =
        request_files(Vault::Secure, false, (1, 0), whole);
    let (match_unit, match_model, match_snapshots) = request_files_over_starts(
        Vault::Secure,
        false,
        &STARTS,
        &non_interference(EQUAL_INPUTS),
    );
    let (operation_match_unit, operation_match_model, operation_match_snapshots) =
        request_files_over_starts(
            Vault::Secure,
            false,
            &STARTS,
            "hyper Matched using inf over behaviours (v: V::Vault) \
             forall trace a of V forall trace b of V match { a.step.op = b.step.op } \
             { always holds(v.l @ a = v.l @ a) }",
        );
    let (relation_unit, relation_model, relation_snapshots) =
        request_files_over_starts(Vault::Secure, false, &STARTS, DETERMINISTIC);
    type Prepare<'a> = Box<dyn Fn(&Workspace) -> std::path::PathBuf + 'a>;
    // Each family, whether its admitted forms cover the item, and its request.
    let families: [(&str, bool, Prepare<'_>); 5] = [
        (
            "refinement",
            true,
            Box::new(|ws| {
                refinement_request(
                    ws,
                    &body,
                    json!([{"claim": "Same", "kind": "refinement",
                        "temporal": {"item_kind": "refinement"}}]),
                )
            }),
        ),
        (
            "hyper",
            true,
            Box::new(|ws| {
                request_over(
                    ws,
                    &whole_unit,
                    &whole_model,
                    std::slice::from_ref(&whole_snapshot),
                    json!({"items": [{"claim": "Whole"}]}),
                )
            }),
        ),
        (
            "hyper-match-operation",
            true,
            Box::new(|ws| {
                request_over(
                    ws,
                    &operation_match_unit,
                    &operation_match_model,
                    &operation_match_snapshots,
                    json!({"items": [{"claim": "Matched"}]}),
                )
            }),
        ),
        (
            "hyper-match",
            false,
            Box::new(|ws| {
                request_over(
                    ws,
                    &match_unit,
                    &match_model,
                    &match_snapshots,
                    json!({"items": [{"claim": "NonInterference"}], "invocation": invocation}),
                )
            }),
        ),
        (
            "relation",
            true,
            Box::new(|ws| {
                request_over(
                    ws,
                    &relation_unit,
                    &relation_model,
                    &relation_snapshots,
                    json!({"items": [{"claim": "Det", "temporal": {}}]}),
                )
            }),
        ),
    ];
    for (family, admitted, prepare) in &families {
        let complete_ws = Workspace::new(&format!("family-read-back-{family}-complete"));
        let request = prepare(&complete_ws);
        let (complete, complete_reads) = analyze_with_unused_temporal(&complete_ws, &request, true);
        assert!(
            !complete.item(0).is_null(),
            "{family}: {}",
            complete.document()
        );
        assert_eq!(
            label(&complete.item(0)),
            "proved",
            "{family}: {}",
            complete.document()
        );
        if *admitted {
            assert_eq!(
                complete_reads, 1,
                "{family}: one strict read, reused by the settlement"
            );
        }

        let graph_ws = Workspace::new(&format!("family-read-back-{family}-graph-only"));
        let request = prepare(&graph_ws);
        let (graph_only, graph_only_reads) =
            analyze_with_unused_temporal(&graph_ws, &request, false);
        assert!(
            !graph_only.item(0).is_null(),
            "{family} (graph-only): {}",
            graph_only.document()
        );
        assert_eq!(
            graph_only_reads, 0,
            "{family}: no admitted read, the source graph settles"
        );
        for member in ["record", "counterexample", "replay", "certificate"] {
            assert_eq!(
                graph_only.item(0)[member],
                complete.item(0)[member],
                "{family}: {member}: {}",
                graph_only.document()
            );
        }
    }
}

const LINK_UNIT: &str =
    include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native");
const LINK_MODEL: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
const LINK_START: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");

/// The link unit with an exact-only claim `Bounded` (`under every scheduler`)
/// and a claim `Sampled` with confidence parameters, whose unstated evidence
/// is statistical.
fn probability_unit() -> String {
    let unit = LINK_UNIT.replace(
        "profile inf = \"filament.temporal.infinite-trace/v1\";",
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";",
    );
    format!(
        "{unit}\nprobabilistic Bounded using ev on M over (m: M::Msg) under every scheduler on origin \
         {{ probability >= rational(9, 10) [ eventually[0,2] holds(m.delivered) ] }}\n\
         probabilistic Sampled using ev on M over (m: M::Msg) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         {{ probability >= rational(9, 10) [ eventually[0,2] holds(m.delivered) ] }}\n"
    )
}

#[trace("FR-741-AC-9", "FR-741-AC-10")]
#[test]
fn malformed_probability_item_preserves_three_independent_sibling_settlements() {
    let unit = format!(
        "{}\nprobabilistic P95 using ev on M over (m: M::Msg) under every scheduler on origin \
         {{ probability >= rational(9, 10) [ eventually[0,2] holds(m.delivered) ] }}\n",
        probability_unit()
    );
    let ws = Workspace::new("probability-item-independence");
    let siblings = json!([
        {"claim": "Bounded"},
        {"claim": "Sampled", "probabilistic": {"evidence": "exact"}},
        {"claim": "Missing"}
    ]);
    let baseline_path = request_over(
        &ws,
        &unit,
        LINK_MODEL,
        &[LINK_START.to_vec()],
        json!({"items": siblings}),
    );
    let baseline = analyze(&baseline_path);
    assert_eq!(
        baseline.document()["items"]
            .as_array()
            .expect("three items")
            .len(),
        3
    );
    for malformed in [
        json!(7),
        json!({"unknown": true}),
        json!({"evidence": "exact", "limits": {"max_states": "bad"}}),
    ] {
        let mut items = siblings.as_array().expect("siblings").clone();
        items.push(json!({"claim": "P95", "probabilistic": malformed}));
        let path = request_over(
            &ws,
            &unit,
            LINK_MODEL,
            &[LINK_START.to_vec()],
            json!({"items": items}),
        );
        let mixed = analyze(&path);
        for index in 0..3 {
            assert_eq!(mixed.item(index), baseline.item(index), "sibling {index}");
        }
        let item = mixed.item(3);
        assert_eq!(item["request_index"], 3, "{item}");
        assert_eq!(item["claim_name"], "P95", "{item}");
        assert_eq!(
            item["record"]["diagnostic"]["code"], "invalid_runtime_input",
            "{item}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "invalid-value",
            "{item}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["detail"]["member"], "probabilistic",
            "{item}"
        );
        for member in ["result", "certificate", "counterexample", "replay"] {
            assert!(
                item.get(member).is_none(),
                "invalid item carries {member}: {item}"
            );
        }
    }
}

/// `member` as the one item over the probability unit, run over the program
/// route with a complete emission and over the same program whose emission
/// only its graph survives (the source settlement, FR-940-AC-61/66): the two
/// runs, and the strict reads the complete one started.
fn probability_runs(
    name: &str,
    member: &Value,
) -> (
    crate::analyze_cli_support::Run,
    usize,
    crate::analyze_cli_support::Run,
    Workspace,
) {
    let request = |ws: &Workspace| {
        request_over(
            ws,
            &probability_unit(),
            LINK_MODEL,
            &[LINK_START.to_vec()],
            json!({"items": [member]}),
        )
    };
    let complete_ws = Workspace::new(&format!("probability-read-back-{name}-complete"));
    let path = request(&complete_ws);
    let (complete, reads) = analyze_with_unused_temporal(&complete_ws, &path, true);
    let graph_ws = Workspace::new(&format!("probability-read-back-{name}-graph-only"));
    let path = request(&graph_ws);
    let (graph_only, graph_reads) = analyze_with_unused_temporal(&graph_ws, &path, false);
    assert_eq!(graph_reads, 0, "{name}: the source graph settles");
    assert_eq!(complete.exit, graph_only.exit, "{name}");
    assert_eq!(
        complete.document()["items"],
        graph_only.document()["items"],
        "{name}: the program route equals the source settlement"
    );
    (complete, reads, graph_only, complete_ws)
}

/// FR-940-AC-65, FR-940-AC-66: a program request that selects an exact
/// probabilistic claim, with exact evidence stated or left to an exact-only
/// claim's own default, settles over the one strict read-back of the program's
/// own emission through the package settlement. Its item equals the source
/// settlement's (the same program whose emission only its graph survives,
/// which starts no strict read) and the item of the package selection the
/// program compiles to. A claim whose unstated evidence is statistical, an
/// explicit statistical request, and an item with an option and no backend
/// (which the source settlement refuses) keep the source settlement and its
/// result.
#[trace("FR-940-AC-65", "FR-940-AC-66")]
#[test]
fn exact_probability_items_settle_over_the_program_read_back() {
    for (name, member) in [
        (
            "stated",
            json!({"claim": "Bounded", "probabilistic": {"evidence": "exact"}}),
        ),
        ("default", json!({"claim": "Bounded"})),
    ] {
        let (complete, reads, graph_only, complete_ws) = probability_runs(name, &member);
        assert_eq!(complete.exit, 0, "{name}: {}", complete.document());
        assert_eq!(complete.item(0)["record"]["backend"], "en-5", "{name}");
        assert_eq!(reads, 1, "{name}: one strict read, reused");

        // The source settlement against the package selection the same
        // program compiles to.
        let document: Value = serde_json::from_slice(
            &std::fs::read(complete_ws.path("analyze.json")).expect("request"),
        )
        .expect("request JSON");
        let (members, _) =
            crate::analyze_cli_support::package_selection(&complete_ws, &document["request"]);
        let package = analyze(
            &complete_ws.write(
                "package.json",
                json!({"format": "native-analyze/1", "request": members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        assert_eq!(package.exit, 0, "{name}: {}", package.document());
        assert_eq!(package.item(0), graph_only.item(0), "{name}");
    }

    // Statistical by default or by request, and a refused option: the source
    // settlement's result, not an exact one.
    for (name, member) in [
        ("sampled-default", json!({"claim": "Sampled"})),
        (
            "sampled-statistical",
            json!({"claim": "Sampled", "probabilistic": {"evidence": "statistical"}}),
        ),
        (
            "bounded-statistical",
            json!({"claim": "Bounded", "probabilistic": {"evidence": "statistical"}}),
        ),
        (
            "option-no-backend",
            json!({"claim": "Bounded", "options": {"unrouted": "value"}}),
        ),
    ] {
        let (complete, _, _, _) = probability_runs(name, &member);
        assert_ne!(
            complete.item(0)["record"]["backend"],
            "en-5",
            "{name}: {}",
            complete.document()
        );
    }
}

/// FR-940-AC-65, FR-940-AC-66, FR-634: a claimless `simulation` item with only
/// its settings (alone, or beside a relation claim) settles over the one strict
/// read-back of the program's own emission, and its item document equals the
/// source settlement's (the same program whose emission only its graph
/// survives, which starts no strict read). A simulation item that states a
/// member the gate does not carry (`temporal`) starts no strict read on the
/// complete emission: it keeps the source settlement.
#[trace("FR-940-AC-65", "FR-940-AC-66")]
#[test]
fn simulation_items_settle_over_the_program_read_back() {
    use crate::hyper_world::{request_files_over_starts, Vault, STARTS};
    use crate::relation_claims_support::DETERMINISTIC;
    let (unit, model, snapshots) =
        request_files_over_starts(Vault::Secure, false, &STARTS, DETERMINISTIC);
    let enumerate = json!({"kind": "simulation", "simulation": {"mode": "enumerate"}});
    let sample = json!({"kind": "simulation",
        "simulation": {"mode": "sample", "seed": 7, "samples": 2, "max_steps": 3}});
    // The strict-read counter includes readers beyond this gate, so the
    // negative controls rely on the direct gate test for routing evidence.
    let requests = [
        ("enumerate", json!([enumerate]), Some(1)),
        ("sample", json!([sample]), Some(1)),
        (
            "beside-relation",
            json!([{"claim": "Det"}, sample]),
            Some(1),
        ),
        (
            "own-temporal",
            json!([{"kind": "simulation", "temporal": {},
                "simulation": {"mode": "enumerate"}}]),
            None,
        ),
        (
            "no-backend-option",
            json!([{"kind": "simulation", "options": {"unrouted": "value"},
                "simulation": {"mode": "enumerate"}}]),
            None,
        ),
    ];
    for (name, items, expected_strict_reads) in requests {
        let run = |dir: &str, with_clock: bool| {
            let ws = Workspace::new(&format!("simulation-read-back-{name}-{dir}"));
            let path = request_over(&ws, &unit, &model, &snapshots, json!({"items": items}));
            analyze_with_unused_temporal(&ws, &path, with_clock)
        };
        let (complete, reads) = run("complete", true);
        let (graph_only, graph_reads) = run("graph-only", false);
        assert_eq!(graph_reads, 0, "{name}: the source graph settles");
        assert_eq!(complete.exit, graph_only.exit, "{name}");
        assert_eq!(
            complete.document()["items"],
            graph_only.document()["items"],
            "{name}: the program route equals the source settlement"
        );
        if let Some(expected) = expected_strict_reads {
            assert_eq!(reads, expected, "{name}: strict read count");
        }
        if expected_strict_reads == Some(1) {
            assert_eq!(complete.exit, 0, "{name}: {}", complete.document());
        }
    }
}
