// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-447 (TC-1187, TC-1220), FSpec FR-481: a checked hybrid model and its
//! claims emit as `hybrid` nodes and `temporal_clause` nodes, and FSL's I2
//! read admits them.

use filament_semantic_value::checking::CheckMode;
use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::{
    CheckedPackageRefusal, CheckedPackageRefusalCause, CheckedPackageRefusalCode,
};
use fsl_semantics::check::{CheckedHybridClaim, CheckedHybridModel, HybridHorizon};

use super::*;

use crate::read::{read_checked_package_v2, read_hybrids, HybridRead, V2ReadRefusal};

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     profile p = \"filament.temporal.infinite-trace/v1\";\n\
     profile t = \"filament.temporal.timed/v1\";\n\
     profile e = \"filament.temporal.event-position.false-extension/v1\";\n\
     dimension Time;\n\
     unit s : Time = rational(1, 1);\n\
     unit ms : Time = rational(1, 1000) * s;\n";

/// FR-447's `Braking`, with `flow` the flow of `Moving`.
pub(super) fn braking(flow: &str) -> String {
    format!(
        "hybrid Braking using p {{\n\
           mode Moving invariant {{ v >= 0 and v <= 20 and a >= 1 and a <= 2 }}\n\
             flow {{ {flow} }}\n\
             transition to Stopped when {{ v = 0 }} reset {{ v = 0 }};\n\
           mode Stopped invariant {{ v = 0 }}\n\
             flow {{ v' = 0; a' = 0; t' = 1; }}\n\
         }}\n"
    )
}

pub(super) const FLOW: &str = "v' = -a; a' = 0; t' = 1;";

/// `SlowEnough` under the profile alias `profile`, with `body`.
pub(super) fn slow_enough(profile: &str, body: &str) -> String {
    slow_enough_named("SlowEnough", profile, body)
}

pub(super) fn slow_enough_named(name: &str, profile: &str, body: &str) -> String {
    format!(
        "temporal {name} using {profile} over (h: Braking) clock \"model-time\" \
         on origin {{ {body} }}\n"
    )
}

const BODY: &str = "always [0, 10] holds(h.v < 30)";

/// FR-447's `Braking2`, `Slows` and `Recent`.
const BRAKING2: &str = r#"hybrid Braking2 using p {
  initial {
    mode Moving when { v = 20 and a >= 1 and a <= 2 and t = 0 };
    mode Stopped when { v = 0 and t = 0 };
  }
    mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }
    flow { v' = -a; a' = 0; t' = 1; }
    transition to Stopped when { v = 0 } reset { v = 0 and a >= 1 };
  mode Stopped invariant { v = 0 }
    flow { v' = 0; a' = 0; t' = 1; }
}
temporal Slows using t over (h: Braking2) clock "model-time"
    on each (q: Braking2) when (q.v > 10) {
  fair Moving::Stopped;
  capture v0: Rational[0, 20; 1, 1] = q.v;
    eventually [0 s, 10500 ms] holds(h.v < v0 and h.v <= 10)
}
temporal Recent using p over (h: Braking2) clock "model-steps" on origin {
  once [0, 2] holds(h.v = 20)
}
"#;

/// The checked hybrid models and claims of a compiled unit.
struct Checked {
    package: crate::CheckedPackage,
}

impl Checked {
    fn models(&self) -> &[CheckedHybridModel] {
        self.package.checker_record().hybrid_models()
    }

    fn claims(&self) -> &[CheckedHybridClaim] {
        self.package.checker_record().hybrid_claims()
    }

    fn sites(&self) -> &[fsl_semantics::check::ClauseSite] {
        self.package.checker_record().hybrid_claim_sites()
    }
}

/// `declarations` through S1, S2, the assembler, check, link and the v2
/// emitter; nothing may be omitted.
pub(super) fn compile(declarations: &str) -> (Emission, Value) {
    let (emission, wire, _) = compile_checked(declarations);
    (emission, wire)
}

/// [`compile`], with the checked models and claims the emission was made from.
fn compile_checked(declarations: &str) -> (Emission, Value, Checked) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let unit = format!("{HEADER}{declarations}");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "example"),
        "program.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    assert_eq!(parsed.diagnostics(), []);
    let raw = parsed.source().reference().clone();
    let form = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let (graph, owner) = crate::emit::tests::check_prepared(
        PackageDeclarations::assemble(
            raw,
            "example".to_owned(),
            form,
            fsl_semantics::model::intake::SelectedModels::default(),
            Vec::new(),
            &execution().0,
            &execution().1,
        )
        .expect("the unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let selections = graph
        .checked()
        .temporal_clauses()
        .iter()
        .filter(|temporal| {
            temporal.clause().profile()
                == filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
        })
        .map(|temporal| {
            crate::emit::temporal_clock_selection(
                graph.source().clone(),
                crate::emit::tests::temporal_span(&graph, temporal),
                filament_contract_model::ClockConfiguration::EventPosition {
                    sequence_authority: "test-hybrid-events".into(),
                },
            )
        })
        .collect::<Vec<_>>();
    let checked = Checked {
        package: crate::link_prepared(graph, owner).expect("the original source owner links"),
    };
    let emission = super::temporal_clause::emit_selected(
        &checked.package,
        &selections,
        crate::EmitLimits::fixture(),
    )
    .expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    (emission, wire, checked)
}

/// `emission` after FSL's full I2 read, which runs IR's FR-481 reader.
fn admitted(emission: &Emission) {
    let read = || {
        read_v2(
            emission.package().bytes(),
            library(),
            V2ReadLimits::fixture(),
            &read_evidence(emission),
        )
    };
    let Read::Verified { .. } = read() else {
        panic!("the I2 read admits the package: {:?}", read());
    };
}

/// The package the FSpec vectors are keyed under.
fn library() -> LibraryName {
    LibraryName::new("example").unwrap()
}

fn idtext(id: &Value) -> String {
    id.to_string()
}

fn node_with(wire: &Value, digest: impl AsRef<str>) -> &Value {
    nodes(wire)
        .iter()
        .find(|node| idtext(&node["node_id"]) == digest.as_ref())
        .unwrap_or_else(|| panic!("a node {}", digest.as_ref()))
}

fn target(term: &Value) -> String {
    assert_eq!(term["term"], "reference", "{term}");
    idtext(&term["target"])
}

/// The nodes of `wire` with the form `form`, in graph order.
fn of_form<'w>(wire: &'w Value, form: &str) -> Vec<&'w Value> {
    nodes(wire)
        .iter()
        .filter(|node| node["semantic_form"] == form)
        .collect()
}

/// The node `declared` names: `["Braking"]` or `["Braking", "Moving"]`.
fn declared<'w>(wire: &'w Value, form: &str, name: &[&str]) -> &'w Value {
    let matching: Vec<_> = of_form(wire, form)
        .into_iter()
        .filter(|node| node["declaration"]["qualified_name"] == json!(name))
        .collect();
    let [node] = matching[..] else {
        panic!("one {form} node {name:?}: {matching:?}");
    };
    node
}

/// The body binding `name` of the aggregate `body`.
fn binding<'w>(body: &'w Value, name: &str) -> &'w Value {
    body["members"]
        .as_array()
        .expect("an aggregate")
        .iter()
        .find(|member| member["name"] == name)
        .map(|member| &member["value"])
        .unwrap_or_else(|| panic!("a binding {name} in {body}"))
}

/// The node an aggregate `entries` reference at `index`.
fn entry<'w>(wire: &'w Value, entries: &Value, index: usize) -> &'w Value {
    node_with(wire, target(&entries["members"][index]))
}

/// `(name, level)` of the `value`/`parameter` node `node`.
fn parameter(node: &Value) -> (String, String) {
    assert_eq!(node["semantic_form"], "parameter", "{node}");
    (
        binding(&node["body"], "name")["value"]
            .as_str()
            .unwrap()
            .to_owned(),
        binding(&node["body"], "level")["value"]
            .as_str()
            .unwrap()
            .to_owned(),
    )
}

/// The operation identity of the expression node `node`.
fn operation(node: &Value) -> &str {
    node["body"]["operation"]["identity"].as_str().unwrap()
}

/// The digest set of every `reference` target in `body`.
fn targets(body: &Value, found: &mut BTreeSet<String>) {
    match body {
        Value::Object(map) => {
            if map.get("term") == Some(&json!("reference")) {
                found.insert(idtext(&map["target"]));
            } else {
                map.values().for_each(|value| targets(value, found));
            }
        }
        Value::Array(items) => items.iter().for_each(|value| targets(value, found)),
        _ => {}
    }
}

/// The one `temporal_clause` node whose `over` parameter is named `over`.
fn clause<'w>(wire: &'w Value, over: &str) -> &'w Value {
    let matching: Vec<_> = of_form(wire, "temporal_clause")
        .into_iter()
        .filter(|node| {
            let over_node = node_with(wire, target(&node["body"]["arguments"][0]));
            parameter(over_node).0 == over
        })
        .collect();
    let [node] = matching[..] else {
        panic!("one clause over {over}");
    };
    node
}

fn formula_root<'w>(wire: &'w Value, clause: &Value) -> &'w Value {
    node_with(wire, target(&clause["body"]["arguments"][5]))
}

fn operand<'w>(wire: &'w Value, formula: &Value, index: usize) -> &'w Value {
    node_with(wire, target(&formula["body"]["arguments"][index]))
}

fn law(clause: &Value) -> &str {
    clause["body"]["operation"]["laws"][0]["definition"]["identity"]
        .as_str()
        .unwrap()
}

/// FR-447-AC-5 (FR-481-AC-1): `Braking` and `SlowEnough` emit the
/// model, mode and transition nodes and the claim node FR-481 states, and
/// FSL's I2 read admits the package.
#[trace("TC-1187", "FR-447-AC-5")]
#[test]
fn braking_and_slow_enough_emit_as_hybrid_nodes_the_i2_read_admits() {
    let (emission, wire) = compile(&format!("{}{}", braking(FLOW), slow_enough("p", BODY)));
    admitted(&emission);

    let model = declared(&wire, "hybrid_model", &["Braking"]);
    assert_eq!(model["node_tag"], "hybrid");
    assert_eq!(model["owner"]["kind"], "source");
    assert_eq!(model["occurrences"].as_array().unwrap().len(), 1);
    assert_eq!(model["occurrences"][0]["role"], "declaration");
    // Every `hybrid` node is its own `semantic_type`, and its dependencies
    // are exactly its body's targets.
    for node in nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "hybrid")
    {
        assert_eq!(node["semantic_type"], node["node_id"], "{node}");
        let mut expected = BTreeSet::new();
        targets(&node["body"], &mut expected);
        let dependencies: BTreeSet<String> = node["dependencies"]
            .as_array()
            .unwrap()
            .iter()
            .map(idtext)
            .collect();
        assert_eq!(dependencies, expected, "{node}");
    }

    // `v`, `a` and `t` at levels 0 to 2, classed `hybrid`, `hybrid`, `clock`,
    // typed by the `rational` scalar node.
    let variables = binding(&model["body"], "variables");
    let rational = nodes(&wire)
        .iter()
        .find(|node| node["node_tag"] == "scalar_type" && node["semantic_form"] == "rational")
        .expect("the rational scalar node");
    let mut variable_nodes = Vec::new();
    for (position, (name, class)) in [("v", "hybrid"), ("a", "hybrid"), ("t", "clock")]
        .into_iter()
        .enumerate()
    {
        let member = &variables["members"][position];
        let node = node_with(&wire, target(binding(member, "parameter")));
        assert_eq!(parameter(node), (name.to_owned(), position.to_string()));
        assert_eq!(node["semantic_type"], rational["node_id"]);
        assert_eq!(binding(member, "class")["value"], class);
        variable_nodes.push(node);
    }

    // The modes, in declared order.
    let modes = binding(&model["body"], "modes");
    let moving = entry(&wire, modes, 0);
    let stopped = entry(&wire, modes, 1);
    assert_eq!(
        moving["declaration"]["qualified_name"],
        json!(["Braking", "Moving"])
    );
    assert_eq!(
        stopped["declaration"]["qualified_name"],
        json!(["Braking", "Stopped"])
    );
    assert_eq!(moving["owner"], model["owner"]);

    // `Moving`'s rates are the nodes of `-a`, `0` and `1`.
    let rates = binding(&moving["body"], "rates");
    let negated = entry(&wire, rates, 0);
    assert_eq!(operation(negated), "filament.op.rational.negate");
    assert_eq!(
        target(&negated["body"]["arguments"][0]),
        idtext(&variable_nodes[1]["node_id"])
    );
    assert_eq!(entry(&wire, rates, 1)["body"]["value"], "0");
    assert_eq!(entry(&wire, rates, 2)["body"]["value"], "1");

    // Its one transition: target 1, the guard `v = 0` and the reset (0, 0),
    // with no `declaration` and an `expression` occurrence.
    let transitions = binding(&moving["body"], "transitions");
    let transition = entry(&wire, transitions, 0);
    assert_eq!(transition["semantic_form"], "hybrid_transition");
    assert!(transition.get("declaration").is_none() && transition.get("owner").is_none());
    assert_eq!(transition["occurrences"][0]["role"], "expression");
    assert_eq!(binding(&transition["body"], "target")["value"], "1");
    let guard = node_with(&wire, target(binding(&transition["body"], "guard")));
    assert_eq!(operation(guard), "filament.op.rational.eq");
    let resets = binding(&transition["body"], "resets");
    assert_eq!(resets["members"].as_array().unwrap().len(), 1);
    let reset = &resets["members"][0];
    assert_eq!(binding(reset, "variable")["value"], "0");
    assert_eq!(
        node_with(&wire, target(binding(reset, "value")))["body"]["value"],
        "0"
    );
    assert!(reset["members"]
        .as_array()
        .unwrap()
        .iter()
        .all(|member| member["name"] != "relation"));
    // `Stopped` has no transition.
    assert_eq!(
        binding(&stopped["body"], "transitions")["members"],
        json!([])
    );

    // One clause over a parameter typed by the model node, clock
    // `model-time`, origin activation, no capture, no fairness.
    let claim = clause(&wire, "h");
    let over = node_with(&wire, target(&claim["body"]["arguments"][0]));
    assert_eq!(over["semantic_type"], model["node_id"]);
    assert_eq!(parameter(over).1, "0");
    assert_eq!(claim["body"]["arguments"][1]["value"], "model-time");
    assert_eq!(law(claim), "filament.temporal.infinite-trace/v1");
    assert_eq!(
        claim["body"]["arguments"][2]["members"][0]["value"]["value"],
        "origin"
    );
    assert_eq!(claim["body"]["arguments"][3]["members"], json!([]));
    assert_eq!(claim["body"]["arguments"][4]["members"], json!([]));
    let always = formula_root(&wire, claim);
    assert_eq!(operation(always), "filament.op.temporal.always");
    assert_eq!(
        always["body"]["operation"]["member"],
        json!({"kind": "temporal_interval", "interval": {"lower": "0", "upper": "10"}})
    );
    let holds = operand(&wire, always, 0);
    assert_eq!(operation(holds), "filament.op.temporal.holds");
    let comparison = operand(&wire, holds, 0);
    assert_eq!(operation(comparison), "filament.op.rational.lt");
    assert_eq!(
        target(&comparison["body"]["arguments"][0]),
        idtext(&variable_nodes[0]["node_id"])
    );
}

/// FR-447-AC-12 (FR-481-AC-8, AC-9): `Braking2`, `Slows` and `Recent` emit
/// the initial entries, the resets, the `each` activation with its guard and
/// capture, the fairness member and both interval forms; the FSpec reader
/// admits the package, and `Braking`'s model node has no `initial` binding.
#[trace("TC-1220", "FR-447-AC-12")]
#[test]
fn braking2_slows_and_recent_emit_initial_entries_resets_activation_and_fairness() {
    let (emission, wire) = compile(&format!("{}{BRAKING2}", braking(FLOW)));
    admitted(&emission);

    // `Braking` writes no `initial`, so its model carries no binding for it.
    let default = declared(&wire, "hybrid_model", &["Braking"]);
    assert_eq!(default["body"]["members"].as_array().unwrap().len(), 2);

    let model = declared(&wire, "hybrid_model", &["Braking2"]);
    let initial = binding(&model["body"], "initial");
    assert_eq!(initial["members"].as_array().unwrap().len(), 2);
    for (position, mode) in ["0", "1"].into_iter().enumerate() {
        let item = &initial["members"][position];
        assert_eq!(binding(item, "mode")["value"], mode);
        let condition = node_with(&wire, target(binding(item, "condition")));
        assert_eq!(operation(condition), "filament.op.boolean.and");
    }

    // The resets `(0, 0)` and `(1, 1, ge)` of `Moving`'s transition.
    let moving = declared(&wire, "hybrid_mode", &["Braking2", "Moving"]);
    let transition = entry(&wire, binding(&moving["body"], "transitions"), 0);
    let resets = binding(&transition["body"], "resets");
    assert_eq!(resets["members"].as_array().unwrap().len(), 2);
    assert_eq!(binding(&resets["members"][0], "variable")["value"], "0");
    assert!(resets["members"][0]["members"]
        .as_array()
        .unwrap()
        .iter()
        .all(|member| member["name"] != "relation"));
    assert_eq!(binding(&resets["members"][1], "variable")["value"], "1");
    assert_eq!(binding(&resets["members"][1], "relation")["value"], "ge");

    // `Slows`: the `each` activation, guard, capture, fairness and interval.
    let (slows, recent) = {
        let both: Vec<_> = of_form(&wire, "temporal_clause");
        assert_eq!(both.len(), 2);
        let timed = both
            .iter()
            .copied()
            .find(|node| law(node) == "filament.temporal.timed/v1")
            .expect("Slows");
        let steps = both
            .iter()
            .copied()
            .find(|node| law(node) == "filament.temporal.infinite-trace/v1")
            .expect("Recent");
        (timed, steps)
    };
    let activation = &slows["body"]["arguments"][2];
    assert_eq!(binding(activation, "kind")["value"], "each");
    let trigger = node_with(&wire, target(binding(activation, "trigger")));
    assert_eq!(parameter(trigger), ("q".to_owned(), "1".to_owned()));
    assert_eq!(trigger["semantic_type"], model["node_id"]);
    let guard = node_with(&wire, target(binding(activation, "guard")));
    assert_eq!(operation(guard), "filament.op.rational.gt");
    let read = node_with(&wire, target(&guard["body"]["arguments"][0]));
    assert_eq!(parameter(read), ("v".to_owned(), "3".to_owned()));
    // The capture `v0` holds the activation read of `v`.
    let capture = &slows["body"]["arguments"][3];
    assert_eq!(target(binding(capture, "v0")), idtext(&read["node_id"]));
    // Fairness: weak whole over `[Braking2, Moving]` and `Stopped`.
    let fairness = &slows["body"]["arguments"][4];
    let fair = node_with(&wire, target(&fairness["members"][0]));
    let member = &fair["body"]["operation"]["member"];
    assert_eq!(member["fairness_kind"], "weak");
    assert_eq!(member["granularity"], "whole");
    assert_eq!(member["target"]["kind"], "hybrid_transition");
    assert_eq!(member["target"]["declaration"], moving["node_id"]);
    assert_eq!(member["target"]["name"], "Stopped");
    // The timed interval `[0, 21/2]` over `holds`, whose operand reads the
    // capture at level 6 typed by the `rational_range` node.
    let eventually = formula_root(&wire, slows);
    assert_eq!(operation(eventually), "filament.op.temporal.eventually");
    assert_eq!(
        eventually["body"]["operation"]["member"],
        json!({"kind": "temporal_interval", "interval": {
            "lower": {"numerator": "0", "denominator": "1"}, "lower_end": "closed",
            "upper": {"numerator": "21", "denominator": "2"}, "upper_end": "closed"}})
    );
    let holds = operand(&wire, eventually, 0);
    let conjunction = operand(&wire, holds, 0);
    assert_eq!(operation(conjunction), "filament.op.boolean.and");
    let below = node_with(&wire, target(&conjunction["body"]["arguments"][0]));
    let v0 = node_with(&wire, target(&below["body"]["arguments"][1]));
    assert_eq!(parameter(v0), ("v0".to_owned(), "6".to_owned()));
    let range = node_with(&wire, idtext(&v0["semantic_type"]));
    assert_eq!(range["semantic_form"], "rational_range");

    // `Recent`: clock `model-steps`, an integer `once` interval `[0, 2]`.
    assert_eq!(recent["body"]["arguments"][1]["value"], "model-steps");
    let once = formula_root(&wire, recent);
    assert_eq!(operation(once), "filament.op.temporal.once");
    assert_eq!(
        once["body"]["operation"]["member"],
        json!({"kind": "temporal_interval", "interval": {"lower": "0", "upper": "2"}})
    );
}

/// FR-531-AC-65: a checked hybrid `Each` guard and capture retain distinct
/// consuming-use roots through strict I2 admission.
#[trace("FR-531-AC-65")]
#[test]
fn hybrid_each_guard_and_capture_use_location_slots_are_admitted() {
    use filament_contract_model::CheckedUseLocationSlot as Slot;

    let declarations = BRAKING2.replace(
        "capture v0: Rational[0, 20; 1, 1] = q.v;",
        "capture v0: Rational[0, 21; 1, 1] = q.v + 1;",
    );
    assert_ne!(declarations, BRAKING2, "the capture use is row-bearing");
    let (emission, _) = compile(&format!("{}{declarations}", braking(FLOW)));
    let admitted = admitted_package(&emission);
    let slows = admitted
        .temporal_clause_names()
        .expect("admitted hybrid claim names")
        .iter()
        .find(|name| name.name.as_ref() == "Slows")
        .expect("Slows hybrid claim");
    let rows = admitted
        .checked_term_data()
        .and_then(|data| data.use_locations.as_deref())
        .expect("strict reader admits the use-location sidecar");
    let slots = rows
        .iter()
        .filter(|row| {
            row.root.declaration == slows.declaration && row.root.occurrence == slows.occurrence
        })
        .map(|row| row.root.slot)
        .collect::<BTreeSet<_>>();

    assert!(slots.contains(&Slot::ActivationGuard));
    assert!(slots.contains(&Slot::Capture { index: 0 }));
}

/// FR-447-AC-12 (FSpec FR-481-AC-8, AC-9): every restored hybrid node is
/// equal to the FSpec vector, not merely the members named in the example.
#[trace("TC-1220", "FR-447-AC-12", "FSpec-FR-481-AC-8", "FSpec-FR-481-AC-9")]
#[test]
fn braking2_restored_nodes_match_fspec_vectors() {
    let fixture: Value = serde_json::from_slice(
        filament_specification::published_file(
            "proposals/checked-package-v2/hybrid-node-vectors.json",
        )
        .expect("pinned FSpec publishes hybrid-node vectors"),
    )
    .expect("FSpec vector JSON");
    let expected = fixture["restored_nodes"]
        .as_array()
        .expect("FSpec restored nodes");
    let (emission, wire) = compile(BRAKING2);
    admitted(&emission);
    // FR-322 derived paths are identity labels, not a prescribed derivation
    // from node content. Compare the complete graphs with a bijection of
    // their local references, preserving declarations and node sharing.
    use crate::wire_id::WireGraph;
    let base = fixture["nodes"].as_array().expect("FSpec base nodes");
    let vector_nodes: Vec<Value> = base.iter().chain(expected).cloned().collect();
    let vector_rows: Vec<Value> = fixture["operand_rows"]
        .as_array()
        .expect("FSpec base operand rows")
        .iter()
        .chain(
            fixture["restored_operand_rows"]
                .as_array()
                .expect("FSpec restored operand rows"),
        )
        .cloned()
        .collect();
    let mut vector_document = json!({
        "semantic_graph": { "nodes": vector_nodes, "operand_rows": vector_rows }
    });
    crate::wire_id::resolve_operand_slots(
        &mut vector_document,
        &filament_contract_model::NativeJoinBudget::new(u64::MAX, u64::MAX),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &filament_exact::Cancel::new(),
    )
    .expect("vector references resolve in their published holders");
    let vector_nodes = vector_document["semantic_graph"]["nodes"]
        .as_array()
        .unwrap();
    let (base, expected) = vector_nodes.split_at(base.len());
    let vectors = WireGraph::of_package_value(&vector_document, &execution().0, &execution().1)
        .expect("resolved vector graph");
    let emitted = WireGraph::of_package_value(&wire, &execution().0, &execution().1)
        .expect("the emitted graph");
    let key_text = |graph: &WireGraph, id: &Value| {
        crate::emit::tests::key_text(
            &graph
                .key_of_value(id, &execution().0, &execution().1)
                .unwrap(),
        )
    };
    let expected_ids: BTreeSet<String> = expected
        .iter()
        .map(|node| key_text(&vectors, &node["node_id"]))
        .collect();
    let base_ids: BTreeSet<String> = base
        .iter()
        .map(|node| key_text(&vectors, &node["node_id"]))
        .collect();
    let model = declared(&wire, "hybrid_model", &["Braking2"]);
    let mut pending: Vec<(Value, Value)> = std::iter::once(model)
        .chain(of_form(&wire, "temporal_clause"))
        .map(|node| {
            let id = node["node_id"].clone();
            let key = key_text(&emitted, &id);
            let matches: Vec<_> = expected
                .iter()
                .filter(|vector| {
                    if node["declaration"].is_object() {
                        key_text(&vectors, &vector["node_id"]) == key
                    } else {
                        vector["semantic_form"] == "temporal_clause"
                            && vector["body"]["arguments"][1] == node["body"]["arguments"][1]
                            && binding(&vector["body"]["arguments"][2], "kind")["value"]
                                == binding(&node["body"]["arguments"][2], "kind")["value"]
                    }
                })
                .collect();
            let [vector] = matches.as_slice() else {
                panic!("one restored root for {key}; found {}", matches.len());
            };
            (id, vector["node_id"].clone())
        })
        .collect();

    fn compare_values(actual: &Value, expected: &Value, pending: &mut Vec<(Value, Value)>) {
        match (actual, expected) {
            (Value::Object(actual), Value::Object(expected)) => {
                assert_eq!(
                    actual.keys().collect::<Vec<_>>(),
                    expected.keys().collect::<Vec<_>>()
                );
                if actual.len() == 3
                    && actual.contains_key("package")
                    && actual.contains_key("path")
                    && actual.contains_key("ordinal")
                {
                    pending.push((
                        Value::Object(actual.clone()),
                        Value::Object(expected.clone()),
                    ));
                } else {
                    for (key, actual) in actual {
                        compare_values(actual, &expected[key], pending);
                    }
                }
            }
            (Value::Array(actual), Value::Array(expected)) => {
                assert_eq!(actual.len(), expected.len());
                for (actual, expected) in actual.iter().zip(expected) {
                    compare_values(actual, expected, pending);
                }
            }
            _ => assert_eq!(actual, expected),
        }
    }

    let mut paired = BTreeMap::new();
    let mut reverse = BTreeMap::new();
    while let Some((actual_id, expected_id)) = pending.pop() {
        let key = key_text(&emitted, &actual_id);
        let vector_key = key_text(&vectors, &expected_id);
        if let Some(previous) = paired.insert(key.clone(), vector_key.clone()) {
            assert_eq!(
                previous, vector_key,
                "shared emitted node has one vector counterpart"
            );
            continue;
        }
        assert!(
            reverse.insert(vector_key.clone(), key.clone()).is_none(),
            "distinct emitted nodes cannot replace one shared vector node"
        );
        let actual = node_with(&wire, idtext(&actual_id));
        let expected = vector_nodes
            .iter()
            .find(|node| key_text(&vectors, &node["node_id"]) == vector_key)
            .unwrap();
        // Declared identities remain exact; derived identities may differ.
        assert_eq!(
            actual_id["package"], expected_id["package"],
            "reference package"
        );
        if actual["declaration"].is_object()
            || expected["declaration"].is_object()
            || actual_id["package"] != model["node_id"]["package"]
        {
            assert_eq!(key, vector_key, "declared node identity");
        }
        let mut actual = actual.clone();
        let mut expected = expected.clone();
        for node in [&mut actual, &mut expected] {
            let node = node.as_object_mut().unwrap();
            node.remove("node_id");
            node.remove("occurrences");
            node.remove("dependencies");
        }
        compare_values(&actual, &expected, &mut pending);
    }
    let actual_ids: BTreeSet<String> = reverse
        .keys()
        .filter(|key| !base_ids.contains(*key))
        .cloned()
        .collect();
    assert_eq!(actual_ids, expected_ids, "complete restored node set");
    for (actual_key, expected_key) in &paired {
        let actual = nodes(&wire)
            .iter()
            .find(|node| key_text(&emitted, &node["node_id"]) == *actual_key)
            .unwrap();
        let expected = vector_nodes
            .iter()
            .find(|node| key_text(&vectors, &node["node_id"]) == *expected_key)
            .unwrap();
        let actual: BTreeSet<_> = actual["dependencies"]
            .as_array()
            .unwrap()
            .iter()
            .map(|id| paired[&key_text(&emitted, id)].clone())
            .collect();
        let expected: BTreeSet<_> = expected["dependencies"]
            .as_array()
            .unwrap()
            .iter()
            .map(|id| key_text(&vectors, id))
            .collect();
        assert_eq!(actual, expected, "complete dependencies of {expected_key}");
    }
}

/// FSpec FR-481: `fair Moving` and `fair Moving::Stopped` name different
/// declarations even when all of Moving's transitions target Stopped.
#[trace("TC-1187", "FR-447-AC-5", "FSpec-FR-481-AC-9")]
#[test]
fn fairness_member_preserves_the_source_mode_or_target_form() {
    for (source, declaration, name) in [
        ("fair Moving;", "model", "Moving"),
        ("fair Moving::Stopped;", "mode", "Stopped"),
    ] {
        let claim = format!(
            "temporal MovingFair using p over (h: Braking) clock \"model-time\" \
             on origin {{ {source} always [0, 10] true }}"
        );
        let (emission, wire, checked) = compile_checked(&format!("{}{}", braking(FLOW), claim));
        admitted(&emission);
        assert_read_back_equals(&read_back_hybrids(&emission, &wire), &checked);
        let model = declared(&wire, "hybrid_model", &["Braking"]);
        let mode = declared(&wire, "hybrid_mode", &["Braking", "Moving"]);
        let claim = clause(&wire, "h");
        let fair = node_with(&wire, target(&claim["body"]["arguments"][4]["members"][0]));
        let member = &fair["body"]["operation"]["member"];
        let expected = if declaration == "model" { model } else { mode };
        assert_eq!(member["target"]["kind"], "hybrid_transition", "{source}");
        assert_eq!(
            member["target"]["declaration"], expected["node_id"],
            "{source}"
        );
        assert_eq!(member["target"]["name"], name, "{source}");
    }
}

/// FR-447-AC-14: `always [0, 10] true` emits `filament.op.temporal.true` under
/// the `always` node and no `holds` node; `SlowEnough` emits the
/// `temporal_profile` law its `using` alias selects.
#[trace("TC-1187", "FR-447-AC-14")]
#[test]
fn a_constant_formula_emits_true_and_false_nodes_and_the_alias_law() {
    for (body, constant) in [
        ("always [0, 10] true", "filament.op.temporal.true"),
        ("always [0, 10] false", "filament.op.temporal.false"),
    ] {
        let (emission, wire) = compile(&format!("{}{}", braking(FLOW), slow_enough("p", body)));
        admitted(&emission);
        let claim = clause(&wire, "h");
        let always = formula_root(&wire, claim);
        assert_eq!(operation(operand(&wire, always, 0)), constant);
        assert!(of_form(&wire, "formula")
            .iter()
            .all(|node| operation(node) != "filament.op.temporal.holds"));
    }
    for (alias, identity) in [
        ("p", "filament.temporal.infinite-trace/v1"),
        ("t", "filament.temporal.timed/v1"),
    ] {
        let (_, wire) = compile(&format!("{}{}", braking(FLOW), slow_enough(alias, BODY)));
        assert_eq!(law(clause(&wire, "h")), identity);
    }
}

/// FR-447-AC-15 (FR-481-AC-11, AC-12): the claim under `timed/v1` emits the
/// timed interval `[0, 10]` with both ends closed in exact rational seconds,
/// and `[0, *]` its `upper` `null` with `upper_end` `open`; under
/// `infinite-trace` the same claim emits the integer `[0, 10]`, and `[2, *]`
/// the integer `{lower: "2", upper: null}`. The reader admits each.
#[trace("TC-1187", "FR-447-AC-15")]
#[test]
fn interval_forms_follow_the_claims_profile() {
    let interval = |profile: &str, body: &str| {
        let (emission, wire) = compile(&format!("{}{}", braking(FLOW), slow_enough(profile, body)));
        admitted(&emission);
        let always = formula_root(&wire, clause(&wire, "h")).clone();
        always["body"]["operation"]["member"].clone()
    };
    let rational = |numerator: &str| json!({"numerator": numerator, "denominator": "1"});
    assert_eq!(
        interval("t", BODY),
        json!({"kind": "temporal_interval", "interval": {
            "lower": rational("0"), "lower_end": "closed",
            "upper": rational("10"), "upper_end": "closed"}})
    );
    assert_eq!(
        interval("t", "always [0, *] holds(h.v < 30)"),
        json!({"kind": "temporal_interval", "interval": {
            "lower": rational("0"), "lower_end": "closed",
            "upper": null, "upper_end": "open"}})
    );
    assert_eq!(
        interval("t", "always holds(h.v < 30)"),
        json!({"kind": "temporal_interval", "interval": null})
    );
    assert_eq!(
        interval("p", BODY),
        json!({"kind": "temporal_interval", "interval": {"lower": "0", "upper": "10"}})
    );
    assert_eq!(
        interval("p", "always [2, *] holds(h.v < 30)"),
        json!({"kind": "temporal_interval", "interval": {"lower": "2", "upper": null}})
    );
}

// ------------------------------------------------------------- read-back

/// FSL's I2 read-back of the hybrid models and claims of `emission`.
fn read_back_hybrids(emission: &Emission, wire: &Value) -> HybridRead {
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    let read = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits the package: {failure:?}"));
    read_hybrids(
        &read.into_value().admitted,
        100_000,
        &execution().0,
        &execution().1,
    )
    .expect("the package reads back")
}

/// Each read model equals the checked model of its name, and each read claim
/// equals a checked claim once its `model` index is the read model's.
fn assert_read_back_equals(read: &HybridRead, checked: &Checked) {
    assert_eq!(read.models.len(), checked.models().len());
    let mut remap = Vec::new();
    for model in checked.models() {
        let position = read
            .models
            .iter()
            .position(|read| read.model.name == model.name)
            .unwrap_or_else(|| panic!("a read model {}", model.name.as_str()));
        assert_eq!(&read.models[position].model, model);
        remap.push(position);
    }
    assert_eq!(read.claims.len(), checked.claims().len());
    for claim in checked.claims() {
        // The read claim equals the checked one in every field but the model
        // index, which names the read model.
        let CheckedHybridClaim {
            model,
            profile,
            over,
            clock,
            activation,
            captures,
            fairness,
            formula,
            horizon,
        } = claim;
        let model = fsl_semantics::check::HybridModelIndex::new(remap[model.get()]);
        assert!(
            read.claims.iter().any(|read| {
                read.claim.model == model
                    && read.claim.profile == *profile
                    && read.claim.over == *over
                    && read.claim.clock == *clock
                    && read.claim.activation == *activation
                    && read.claim.captures == *captures
                    && read.claim.fairness == *fairness
                    && read.claim.formula == *formula
                    && read.claim.horizon == *horizon
            }),
            "no read claim equals {claim:?} under {model:?} in {:?}",
            read.claims
        );
    }
}

fn rational(numerator: i64, denominator: i64) -> filament_exact::Rational {
    let (bounds, storage) = execution();
    filament_exact::Rational::from_parts(&numerator.into(), &denominator.into(), &bounds, &storage)
        .expect("an admissible rational")
}

/// FR-447-AC-13: FSL's I2 read-back of AC-5's package returns `Braking`'s
/// `CheckedHybridModel` and `SlowEnough`'s `CheckedHybridClaim` with horizon
/// `Seconds(10)`, each equal to the checked one.
#[trace("TC-1187", "FR-447-AC-13")]
#[test]
fn braking_and_slow_enough_read_back_equal_to_the_checked_ones() {
    let (emission, wire, checked) =
        compile_checked(&format!("{}{}", braking(FLOW), slow_enough("p", BODY)));
    let read = read_back_hybrids(&emission, &wire);
    assert_read_back_equals(&read, &checked);
    let [claim] = read.claims.as_slice() else {
        panic!("one claim");
    };
    assert_eq!(
        claim.claim.horizon,
        Some(HybridHorizon::Seconds(rational(10, 1)))
    );
}

/// FR-447-AC-16: FSL's I2 read-back of AC-12's package returns `Braking2`
/// with its two initial entries and its `Eq` and `Ge` reset constraints, and
/// `Slows` and `Recent` with their clocks, the `Each` activation and its
/// guard, the capture `v0` and its type, the fairness constraint, the `Once`
/// operator and the intervals, each equal to the checked one.
#[trace("TC-1220", "FR-447-AC-16")]
#[test]
fn braking2_slows_and_recent_read_back_equal_to_the_checked_ones() {
    let (emission, wire, checked) = compile_checked(&format!("{}{BRAKING2}", braking(FLOW)));
    let read = read_back_hybrids(&emission, &wire);
    assert_read_back_equals(&read, &checked);
    // The read-back is the declaration's content, not a shape the test
    // restates: spot-check the parts AC-16 names.
    let braking2 = &read
        .models
        .iter()
        .find(|read| read.model.name.as_str() == "Braking2")
        .expect("Braking2")
        .model;
    assert_eq!(braking2.initial.len(), 2);
    assert_eq!(
        braking2.modes[0].transitions[0]
            .resets
            .iter()
            .map(|reset| reset.relation)
            .collect::<Vec<_>>(),
        [
            fsl_semantics::check::CompareOp::Eq,
            fsl_semantics::check::CompareOp::Ge
        ]
    );
    let slows = &read
        .claims
        .iter()
        .find(|read| !read.claim.captures.is_empty())
        .expect("Slows")
        .claim;
    assert_eq!(slows.captures[0].name.as_str(), "v0");
    assert_eq!(slows.fairness.len(), 1);
    assert_eq!(slows.horizon, None);
}

/// A copy of `wire` after `edit` of the node `digest`, rekeyed and with the
/// package identity recomputed.
fn edited(wire: &Value, digest: &str, edit: impl FnOnce(&mut Value)) -> Value {
    let mut envelope = wire.clone();
    let node = envelope["semantic_graph"]["nodes"]
        .as_array_mut()
        .expect("nodes")
        .iter_mut()
        .find(|node| idtext(&node["node_id"]) == digest)
        .expect("the edited node");
    edit(node);
    envelope
}

/// FSL's I2 read of `envelope`, expected to refuse in IR's reader.
fn refused(emission: &Emission, wire: &Value, envelope: &Value) -> (CheckedPackageRefusal, String) {
    let read = read_v2(&jcs(envelope), library(), V2ReadLimits::fixture(), &{
        let mut evidence = CheckedPackageEvidence::new();
        for feature in wire["lock"]["required_features"].as_array().unwrap() {
            evidence.support_feature(feature.as_str().unwrap());
        }
        evidence
    });
    let _ = emission;
    match read {
        Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) => {
            let path = refusal.loci[0]
                .path
                .as_ref()
                .map(|pointer| pointer.as_str().to_owned())
                .unwrap_or_default();
            (*refusal, path)
        }
        other => panic!("an IR refusal, not {other:?}"),
    }
}

/// FR-447-AC-13, AC-16 (FSpec FR-481 "Reader order"): with `dependencies`,
/// keys rebuilt after each edit, FSL's I2 read refuses a
/// mode with a fourth rate, every variable classed `clock`, a claim clock
/// `wall`, a model body with `modes` before `variables`, a written default
/// `initial` and a fairness member naming `Halted`, each at its FR-481 locus.
#[trace("TC-1187", "FR-447-AC-13")]
#[trace("TC-1220", "FR-447-AC-16")]
#[test]
fn the_i2_read_refuses_each_fr_481_defect_at_its_locus() {
    let (emission, wire) = compile(&format!(
        "{}{BRAKING2}{}",
        braking(FLOW),
        slow_enough("p", BODY)
    ));
    let digest =
        |form: &str, name: &[&str]| -> String { idtext(&declared(&wire, form, name)["node_id"]) };
    let refuse = |envelope: &Value| refused(&emission, &wire, envelope);

    // A fourth rate in `Braking.Moving`: `invalid_model_binding` at `rates`.
    let moving = digest("hybrid_mode", &["Braking", "Moving"]);
    let (refusal, path) = refuse(&edited(&wire, &moving, |node| {
        let rates = node["body"]["members"][1]["value"]["members"]
            .as_array_mut()
            .unwrap();
        let first = rates[0].clone();
        rates.push(first);
    }));
    assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidModelBinding);
    assert_eq!(
        refusal.cause,
        Some(CheckedPackageRefusalCause::MalformedDeclaration)
    );
    assert!(path.ends_with("/body/members/1/value"), "{path}");

    // Every variable classed `clock`: `invalid_package`/`invalid-value` at
    // `v`'s class literal, `v`'s rate `-a` not being the literal `1`.
    let model = digest("hybrid_model", &["Braking"]);
    let (refusal, path) = refuse(&edited(&wire, &model, |node| {
        for variable in node["body"]["members"][0]["value"]["members"]
            .as_array_mut()
            .unwrap()
        {
            variable["members"][1]["value"]["value"] = json!("clock");
        }
    }));
    assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidPackage);
    assert_eq!(
        refusal.cause,
        Some(CheckedPackageRefusalCause::InvalidValue)
    );
    assert!(
        path.ends_with("/body/members/0/value/members/0/members/1/value/value"),
        "{path}"
    );

    // A clock `wall`: `invalid_package`/`invalid-value` at the argument.
    let claim = of_form(&wire, "temporal_clause")
        .into_iter()
        .find(|node| {
            law(node) == "filament.temporal.infinite-trace/v1"
                && node["body"]["arguments"][1]["value"] == "model-time"
        })
        .expect("SlowEnough");
    let (refusal, path) = refuse(&edited(&wire, &idtext(&claim["node_id"]), |node| {
        node["body"]["arguments"][1]["value"] = json!("wall")
    }));
    assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidPackage);
    assert_eq!(
        refusal.cause,
        Some(CheckedPackageRefusalCause::InvalidValue)
    );
    assert!(path.ends_with("/body/arguments/1"), "{path}");

    // `modes` before `variables`: `malformed_wire`, before the hybrid step.
    let mut swapped = wire.clone();
    let position = nodes(&swapped)
        .iter()
        .position(|node| idtext(&node["node_id"]) == model)
        .unwrap();
    swapped["semantic_graph"]["nodes"][position]["body"]["members"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    let (refusal, _) = refuse(&swapped);
    assert_eq!(refusal.code, CheckedPackageRefusalCode::MalformedWire);

    // A written default `initial` (mode 0, condition `true`): refused
    // `invalid_semantic_graph` at `initial`.
    let boolean = nodes(&wire)
        .iter()
        .find(|node| node["node_tag"] == "scalar_type" && node["semantic_form"] == "boolean")
        .expect("the boolean scalar node")["node_id"]
        .clone();
    let integer = nodes(&wire)
        .iter()
        .find(|node| node["node_tag"] == "scalar_type" && node["semantic_form"] == "integer")
        .expect("the integer scalar node")["node_id"]
        .clone();
    let placeholder = fsl_foundation::node_wire::node_key_to_json(
        &node_key(
            boolean["package"].as_str().unwrap(),
            vec![filament_exact::PathSegment::Text("placeholder".to_owned())],
            0,
        ),
        &execution().0,
        &execution().1,
    )
    .unwrap();
    let mut with_literal = wire.clone();
    with_literal["semantic_graph"]["nodes"]
        .as_array_mut()
        .unwrap()
        .push(json!({
            "node_id": placeholder,
            "schema_version": "filament.checked-semantic-graph/v2",
            "node_tag": "value",
            "semantic_form": "literal",
            "semantic_type": boolean,
            "dependencies": [],
            "occurrences": [{"role": "expression", "ordinal": 0}],
            "body": {"term": "literal", "type": boolean, "value": true, "value_kind": "boolean"},
        }));
    let (refusal, path) = refuse(&edited(&with_literal, &model, |node| {
        node["body"]["members"].as_array_mut().unwrap().push(json!({
            "term": "binding",
            "name": "initial",
            "value": {"term": "aggregate", "members": [{"term": "aggregate", "members": [
                {"term": "binding", "name": "mode", "value": {
                    "term": "literal", "type": integer, "value": "0", "value_kind": "integer"}},
                {"term": "binding", "name": "condition", "value": {
                    "term": "reference",
                    "target": placeholder}},
            ]}]},
        }));
        let dependencies = node["dependencies"].as_array_mut().unwrap();
        dependencies.push(placeholder.clone());
        // The reader takes dependencies in ascending node-id order.
        dependencies.sort_by_key(|dependency| {
            serde_json::from_value::<filament_contract_model::CheckedNodeId>(dependency.clone())
                .expect("a node id")
        });
    }));
    assert_eq!(
        refusal.code,
        CheckedPackageRefusalCode::InvalidSemanticGraph
    );
    assert!(path.ends_with("/body/members/2/value"), "{path}");

    // A fairness member naming `Halted`: `missing_declaration`/`missing-name`.
    let fair = of_form(&wire, "fairness");
    let [fair] = fair[..] else {
        panic!("one fairness node");
    };
    let (refusal, _) = refuse(&edited(&wire, &idtext(&fair["node_id"]), |node| {
        node["body"]["operation"]["member"]["target"]["name"] = json!("Halted")
    }));
    assert_eq!(refusal.code, CheckedPackageRefusalCode::MissingDeclaration);
    assert_eq!(refusal.cause, Some(CheckedPackageRefusalCause::MissingName));
}

/// FR-322-AC-344, FR-322-AC-346: a hybrid claim's node carries one name row at
/// its `claim` occurrence's ordinal with the declared name, and the claim has
/// no clock binding because its profile selects no clock.
#[trace("TC-233", "FSpec-FR-322-AC-344", "FSpec-FR-322-AC-346")]
#[test]
fn a_hybrid_claim_has_one_name_row_and_no_binding() {
    let (emission, wire, checked) =
        compile_checked(&format!("{}{}", braking(FLOW), slow_enough("t", BODY)));
    let [site] = checked.sites() else {
        panic!("one hybrid claim site");
    };
    assert_eq!(site.name, "SlowEnough");
    let clause: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "temporal_clause")
        .collect();
    let [clause] = clause.as_slice() else {
        panic!("one temporal_clause node");
    };
    let names = wire["temporal_clause_names"].as_array().expect("names");
    let [row] = names.as_slice() else {
        panic!("one name row: {names:?}");
    };
    assert_eq!(row["declaration"], clause["node_id"]);
    assert_eq!(row["occurrence"].as_u64(), Some(site.claim.ordinal()));
    assert_eq!(row["name"], "SlowEnough");
    assert!(wire.get("temporal_bindings").is_none());
    admitted(&emission);
}

/// FR-447-AC-18: equal hybrid clause bodies share their temporal node while
/// retaining the name and population authority of each claim occurrence.
#[trace("FR-447-AC-18", "FSpec-FR-322-AC-676", "FSpec-FR-322-AC-677")]
#[test]
fn equal_hybrid_claim_bodies_keep_both_occurrence_names() {
    let declarations = format!(
        "{}{}{}",
        braking(FLOW),
        slow_enough_named("First", "t", BODY),
        slow_enough_named("Second", "t", BODY),
    );
    let (emission, wire, checked) = compile_checked(&declarations);
    let clauses: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "temporal_clause")
        .collect();
    let [clause] = clauses.as_slice() else {
        panic!("one shared temporal_clause node");
    };
    let [first, second] = checked.sites() else {
        panic!("two claim occurrences");
    };
    assert_ne!(first.claim.ordinal(), second.claim.ordinal());
    let rows = wire["temporal_clause_names"].as_array().expect("name rows");
    assert_eq!(rows.len(), 2);
    let term_data = &wire["checked_term_data"];
    let domains = term_data["clause_population_domains"]
        .as_array()
        .expect("hybrid clause census rows");
    let bounds = term_data["clause_population_bounds"]
        .as_array()
        .expect("hybrid clause bounds rows");
    assert_eq!(domains.len(), 2);
    assert_eq!(bounds.len(), 2);
    let mut expected = vec![
        (first.claim.ordinal(), "First"),
        (second.claim.ordinal(), "Second"),
    ];
    expected.sort_by_key(|(ordinal, _)| *ordinal);
    for (at, (row, (ordinal, name))) in rows.iter().zip(expected).enumerate() {
        assert_eq!(row["declaration"], clause["node_id"]);
        assert_eq!(row["occurrence"].as_u64(), Some(ordinal));
        assert_eq!(row["name"], name);
        let occurrence = json!({"role": "claim", "ordinal": ordinal});
        assert_eq!(
            domains[at],
            json!({"clause": clause["node_id"], "occurrence": occurrence, "domains": []})
        );
        assert_eq!(
            bounds[at],
            json!({"clause": clause["node_id"], "occurrence": occurrence, "bounds": []})
        );
    }
    assert!(wire.get("temporal_bindings").is_none());
    admitted(&emission);
}

/// Hybrid claims keep actual selected records before equal formula/application
/// nodes share their key. The existing hybrid source owner maps these terms to
/// the claim name; no more precise child/source location is fabricated.
#[trace("FR-531-AC-65", "FR-531-AC-66")]
#[test]
fn hybrid_consuming_uses_keep_repeated_formula_guard_and_capture_records() {
    let declarations = BRAKING2.replace("= q.v;", "= q.v + 0;").replace(
        "eventually [0 s, 10500 ms] holds(h.v < v0 and h.v <= 10)",
        "holds(h.v < v0) and holds(h.v < v0)",
    );
    let (emission, wire, checked) = compile_checked(&declarations);
    let site = checked
        .sites()
        .iter()
        .find(|site| site.name == "Slows")
        .expect("the real hybrid claim");
    let name = wire["temporal_clause_names"]
        .as_array()
        .expect("names")
        .iter()
        .find(|row| row["name"] == "Slows")
        .expect("Slows name");
    assert_eq!(name["occurrence"].as_u64(), Some(site.claim.ordinal()));
    let rows = wire["checked_term_data"]["use_locations"]
        .as_array()
        .expect("the complete use carrier");
    let selected: Vec<_> = rows
        .iter()
        .filter(|row| {
            row["root"]["declaration"] == name["declaration"]
                && row["root"]["occurrence"] == name["occurrence"]
        })
        .collect();
    assert_eq!(selected.len(), 7, "formula3, holds2, guard1, capture1");
    let kind = |kind: &str| -> Vec<&Value> {
        selected
            .iter()
            .copied()
            .filter(|row| row["root"]["slot"]["kind"] == kind)
            .collect()
    };
    let formula = kind("formula");
    assert_eq!(
        formula
            .iter()
            .map(|row| row["visit"].as_u64().unwrap())
            .collect::<Vec<_>>(),
        vec![0, 1, 2]
    );
    assert_eq!(formula[1]["application"], formula[2]["application"]);
    assert_eq!(formula[1]["occurrence"]["ordinal"], 0);
    assert_eq!(formula[2]["occurrence"]["ordinal"], 1);
    let holds = kind("holds");
    assert_eq!(
        holds
            .iter()
            .map(|row| { row["root"]["slot"]["formula_ordinal"].as_u64().unwrap() })
            .collect::<Vec<_>>(),
        vec![1, 2]
    );
    assert_eq!(holds[0]["application"], holds[1]["application"]);
    assert_eq!(holds[0]["occurrence"]["ordinal"], 0);
    assert_eq!(holds[1]["occurrence"]["ordinal"], 1);
    assert!(holds
        .iter()
        .all(|row| row["visit"] == 0 && row["term_ordinal"] == 0));
    assert_eq!(kind("activation_guard").len(), 1);
    let capture = kind("capture");
    assert_eq!(capture.len(), 1);
    assert_eq!(capture[0]["root"]["slot"]["index"], 0);
    let source = format!("{HEADER}{declarations}");
    let start = source.find("temporal Slows").expect("authored name") + "temporal ".len();
    for row in selected {
        assert_eq!(row["occurrence"]["role"], "expression");
        assert_eq!(row["region"]["start"], start);
        assert_eq!(row["region"]["end"], start + "Slows".len());
        assert_eq!(row["location"], json!({"up":0,"down":[]}));
    }
    admitted(&emission);
    let mut missing = wire.clone();
    let missing_rows = missing["checked_term_data"]["use_locations"]
        .as_array_mut()
        .expect("rows");
    let remove = missing_rows
        .iter()
        .position(|row| {
            row["root"]["declaration"] == name["declaration"]
                && row["root"]["slot"]["kind"] == "holds"
        })
        .expect("a covered real use");
    missing_rows.remove(remove);
    let (refusal, path) = refused(&emission, &wire, &missing);
    assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidPackage);
    assert_eq!(
        refusal.cause,
        Some(CheckedPackageRefusalCause::InvalidValue)
    );
    assert_eq!(path, "/checked_term_data/use_locations");
}

// ------------------------------------------------- one type reading (F7)

/// The I2-admitted package of `emission`.
fn admitted_package(
    emission: &Emission,
) -> std::sync::Arc<filament_contract_model::CheckedPackageV2> {
    admitted_bytes(emission, emission.package().bytes())
}

/// The I2-admitted package `bytes`, read against `emission`'s lock.
fn admitted_bytes(
    emission: &Emission,
    bytes: &[u8],
) -> std::sync::Arc<filament_contract_model::CheckedPackageV2> {
    let wire = wire(emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    read_checked_package_v2(
        bytes,
        LibraryName::new(emission.package().name()).expect("the package name"),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits the package: {failure:?}"))
    .into_value()
    .admitted
}

/// The id of the first node of `package` with the form `form`.
fn node_of_form(
    package: &filament_contract_model::CheckedPackageV2,
    form: &str,
) -> filament_contract_model::CheckedNodeId {
    package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.semantic_form.as_ref() == form)
        .unwrap_or_else(|| panic!("a {form} node"))
        .node_id
        .clone()
}

/// Design 10c, the hybrid route against the shared reader (F7): the hybrid
/// reader's `value_type` on the EMITTED integer-range and rational-range
/// nodes equals the type the protocol reader and the literal route read from
/// the same node, and is the declared type. A hybrid route that stopped using
/// the shared range readers would change one of these.
#[test]
fn the_hybrid_route_and_the_reader_routes_read_an_emitted_range_alike() {
    use crate::read::hybrid_value_type_of;
    use crate::reader_protocol_projection::route_types_of;
    use filament_exact::{Integer, IntegerInterval, RationalDomain, ValueType};

    let source = format!("{}{BRAKING2}", braking(FLOW));
    let (emission, _wire, _checked) = compile_checked(&source);
    let package = admitted_package(&emission);
    let rational = node_of_form(&package, "rational_range");
    let bound = |low: i64, high: i64| {
        let (bounds, storage) = execution();
        IntegerInterval::construct(Integer::from(low), Integer::from(high), &bounds, &storage)
            .unwrap()
    };
    let (bounds, storage) = execution();
    let expected = ValueType::Rational(
        RationalDomain::construct(bound(0, 20), bound(1, 1), &bounds, &storage).unwrap(),
    );
    let hybrid = hybrid_value_type_of(&package, &rational, &execution().0, &execution().1)
        .expect("the hybrid route reads it");
    assert_eq!(hybrid, expected);
    // The reader route types a node declared by the range: the capture
    // parameter `v0` is `Rational[0, 20; 1, 1]`.
    let capture = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.semantic_type == rational && node.semantic_form.as_ref() == "parameter")
        .expect("the capture parameter typed by the range")
        .node_id
        .clone();
    let read = route_types_of(&package, &emission, Default::default(), &capture)
        .expect("the admitted package has a projection index");
    assert_eq!(read.node.as_ref(), Some(&expected));
    let read = route_types_of(&package, &emission, Default::default(), &rational)
        .expect("the admitted package has a projection index");
    assert_eq!(read.literal, Some(expected));

    let (_, integer_package) =
        package_from_text("function f using v(x: Int[0, 9]): Boolean pure { x = 0 }\n");
    let integer_emission = emit_checked(&integer_package).expect("the package emits");
    let package = admitted_package(&integer_emission);
    let integer = node_of_form(&package, "integer_range");
    let expected = ValueType::Int(bound(0, 9));
    assert_eq!(
        hybrid_value_type_of(&package, &integer, &execution().0, &execution().1)
            .expect("the hybrid route reads it"),
        expected
    );
    let read = route_types_of(&package, &integer_emission, Default::default(), &integer)
        .expect("the admitted package has a projection index");
    assert_eq!(read.declared, Some(expected));
    // The declared-type reader is the shared one; the node's own exact type
    // and a literal's type are the base `Integer`, which the range bounds.
}

/// A rational range whose bound member is renamed still reads as a node, and
/// the hybrid route refuses it as its shape fault: the shared reader's
/// `Unsupported` as `Fault(SHAPE)`.
#[test]
fn a_forged_range_node_is_the_hybrid_shape_fault() {
    use crate::read::hybrid_value_type_of;

    let source = format!("{}{BRAKING2}", braking(FLOW));
    let (emission, _wire, _checked) = compile_checked(&source);
    let honest = admitted_package(&emission);
    let rational = node_of_form(&honest, "rational_range");
    assert!(hybrid_value_type_of(&honest, &rational, &execution().0, &execution().1).is_ok());

    let bytes = String::from_utf8(emission.package().bytes().to_vec())
        .unwrap()
        .replace("numerator_min", "numerator_least");
    let package = admitted_bytes(&emission, bytes.as_bytes());
    let rational = node_of_form(&package, "rational_range");
    assert!(matches!(
        hybrid_value_type_of(&package, &rational, &execution().0, &execution().1),
        Err(crate::read::HybridReadError::Fault(fault))
            if fault == filament_semantic_value::catalog::InternalFault::new(
                "I2",
                "admitted-hybrid-shape"
            )
    ));
}
