// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230-AC-50, FR-230-AC-54, FSpec FR-322 "Clause nodes"
//! (FR-322-AC-261, FR-322-AC-263, FR-322-AC-265), FR-342-AC-11: a dense
//! model's guards, resets, time invariants and `Clock` parameters reach S4
//! as `clock_guard`, `clock_reset`, `time_invariant` and `clock_constraint`
//! nodes, each located at its source and listed in declared order, and the
//! members S4 does not write yet refuse `not-yet-implemented` at the member.

use super::clock_places::{
    assert_element_presence, clocked_document_with, clocked_unit, member, vector_document,
};
use super::*;
use filament_semantic_value::checking::CheckMode;

const CLOCK: &str = "ix://filament/native/Clock";

/// ConfigVersion with the clock `x`, `attemptUpdate`'s frame naming `x`
/// too, and, when `parameter` holds, `attemptUpdate(c: Clock)`.
pub(super) fn document(parameter: bool) -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(&clocked_document_with(false)).expect("JSON");
    let operation = &mut document["types"][1]["operations"][0];
    operation["frame"]["modifies"]
        .as_array_mut()
        .expect("modifies")
        .push(json!("ix://example/config-version/ConfigVersion/x"));
    if parameter {
        let identity = "ix://example/config-version/ConfigVersion/attemptUpdate/c";
        operation["params"] = json!([{
            "identity": identity, "name": "c", "typeRef": CLOCK, "presence": "required",
            "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
            "origin": {"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
                "inputIdentities": [identity]}},
        }]);
    }
    crate::emit::tests::wire_bytes(&document).expect("JSON")
}

/// The checked unit over `document` with `body`, and the unit's text.
fn checked(
    document: &[u8],
    body: &str,
) -> (
    String,
    Result<
        fsl_semantics::check::SourceCheckedGraph,
        Vec<fsl_semantics::check::SemanticCheckRefusal>,
    >,
) {
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = clocked_unit(body);
    let checked = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        );
    (unit, checked)
}

/// The emitter's typed nodes and source map, in structural ids.
type TypedGraph = (
    Vec<filament_contract_model::CheckedSemanticNodeV2>,
    Vec<filament_contract_model::CheckedSourceMapEntry>,
);

/// The emitted wire of the unit over `document` with `body`, and the
/// unit's text.
pub(super) fn emitted(document: &[u8], body: &str) -> (String, Value) {
    let (unit, wire, _) = emitted_with_graph(document, body);
    (unit, wire)
}

/// [`emitted`], and the typed graph the emitter built for that wire.
fn emitted_with_graph(document: &[u8], body: &str) -> (String, Value, TypedGraph) {
    let (unit, checked) = checked(document, body);
    let graph = checked.unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"));
    let (emission, typed) = emit_checked_with_typed_graph(&CheckedPackage::link(graph));
    (unit, wire(&emission), typed)
}

/// The node of `wire` that `reference` names.
fn target<'w>(wire: &'w Value, reference: &Value) -> &'w Value {
    let key = &reference["target"];
    nodes(wire)
        .iter()
        .find(|node| &node["node_id"] == key)
        .unwrap_or_else(|| panic!("{reference} names a node"))
}

/// Every node of `wire` of the timed form `form`.
fn timed<'w>(wire: &'w Value, form: &str) -> Vec<&'w Value> {
    nodes(wire)
        .iter()
        .filter(|node| node["node_tag"] == "timed_model" && node["semantic_form"] == form)
        .collect()
}

/// The text a node's first source-map region covers in `unit`.
fn located<'u>(wire: &Value, node: &Value, unit: &'u str) -> &'u str {
    let entry = wire["source_map"]
        .as_array()
        .expect("source map")
        .iter()
        .find(|entry| entry["node_id"] == node["node_id"])
        .unwrap_or_else(|| panic!("{} is located", node["semantic_form"]));
    let region = &entry["regions"][0];
    let at = |name: &str| region[name].as_u64().expect("a position") as usize;
    &unit[at("start")..at("end")]
}

/// A literal member's value, as text.
fn literal(node: &Value, name: &str) -> String {
    match &member(node, name)["value"] {
        Value::String(text) => text.clone(),
        other => other.to_string(),
    }
}

/// The names of a node's body members, in order.
fn names(body: &Value) -> Vec<&str> {
    body["members"]
        .as_array()
        .expect("an aggregate")
        .iter()
        .map(|member| member["name"].as_str().unwrap_or("-"))
        .collect()
}

/// The `true` predicate: an `expression`/`reference` node over the
/// `value`/`literal` node `true`.
fn assert_true(wire: &Value, node: &Value) {
    assert_eq!(node["node_tag"], "expression");
    assert_eq!(node["semantic_form"], "reference");
    let literal = target(wire, &node["body"]);
    assert_eq!(
        (
            &literal["node_tag"],
            &literal["semantic_form"],
            &literal["body"]["value"]
        ),
        (&json!("value"), &json!("literal"), &json!(true))
    );
}

/// `self`: a level-0 `parameter` node.
fn assert_self(wire: &Value, reference: &Value) {
    let node = target(wire, reference);
    assert_eq!(node["semantic_form"], "parameter");
    assert_eq!(literal(&node["body"], "name"), "self");
    assert_eq!(literal(&node["body"], "level"), "0");
}

/// The emitted package's timed aggregates are in FSpec FR-322's declared
/// order.
fn assert_declared_order((nodes, source_map): &TypedGraph) {
    let (bounds, storage) = crate::emit::tests::execution();
    assert!(matches!(
        crate::emit::timed_order::first_out_of_order(nodes, source_map, &bounds, &storage),
        Ok(None)
    ));
}

/// FR-230-AC-54, FSpec FR-322-AC-261, FR-322-AC-263 and
/// FR-342-AC-11: over `x: Clock`, the precondition `self.x >= 1 ms and
/// self.versionNumber > 0 or self.x < 5 ms` is one `clock_guard` of
/// `attemptUpdate`'s no-point `operation_anchor`, with two parts: the first
/// the expression node of `self.versionNumber > 0` and the constraint `ge
/// 1/1`, the second `true` and `lt 5/1`. The postcondition `self.x = 0 ms`
/// is one `clock_reset` of kind `place`, owner `self`, no slot or binder and
/// the condition `true`. `time invariant Bounded when {
/// self.versionNumber >= 0 } { self.x <= 9 ms }` is one `time_invariant`
/// with the bound `le 9/1`, and `urgent Always when { true }` names the `true` expression. A
/// place is exactly `model`, `path`, `resolved_path`. The root lists every
/// clause and every constraint once, in declared order, and each clause
/// node is located at its own source.
#[trace("TC-685", "FR-230-AC-50", "FR-230-AC-54")]
#[trace(
    "FSpec-FR-322-AC-261",
    "FSpec-FR-322-AC-263",
    "FSpec-FR-322-AC-265",
    "FSpec-FR-342-AC-11"
)]
#[test]
fn guards_resets_and_invariants_emit_clause_nodes() {
    let (unit, wire, graph) = emitted_with_graph(
        &document(false),
        "pre Late using v on Config::ConfigVersion::attemptUpdate { \
         self.x >= 1 ms and self.versionNumber > 0 or self.x < 5 ms }\n\
         post Reset using v on Config::ConfigVersion::attemptUpdate { self.x = 0 ms }\n\
         time invariant Bounded when { self.versionNumber >= 0 } { self.x <= 9 ms }\n\
         urgent Always when { true };\n",
    );
    let [place] = timed(&wire, "clock_place")[..] else {
        panic!("one place");
    };
    assert_eq!(names(&place["body"]), ["model", "path", "resolved_path"]);

    let [guard] = timed(&wire, "clock_guard")[..] else {
        panic!("one guard");
    };
    assert_eq!(names(&guard["body"]), ["operation", "parts"]);
    assert!(located(&wire, guard, &unit).starts_with("pre Late"));
    let anchor = target(&wire, member(&guard["body"], "operation"));
    assert_eq!(anchor["semantic_form"], "operation_anchor");
    assert_eq!(literal(&anchor["body"], "operation"), "attemptUpdate");
    assert_eq!(names(&anchor["body"]), ["context", "operation", "frame"]);
    let parts = member(&guard["body"], "parts")["members"]
        .as_array()
        .expect("parts");
    let [first, second] = parts.as_slice() else {
        panic!("two parts: {parts:?}");
    };
    let part = |part: &Value| -> (Value, Vec<Value>) {
        let members = part["members"].as_array().expect("a part");
        assert_eq!(members[0]["name"], "predicate");
        (
            target(&wire, &members[0]["value"]).clone(),
            members[1..]
                .iter()
                .map(|reference| target(&wire, reference).clone())
                .collect(),
        )
    };
    let (data, constraints) = part(first);
    assert_eq!(data["node_tag"], "expression");
    assert_eq!(data["body"]["term"], "application");
    assert_eq!(located(&wire, &data, &unit), "self.versionNumber > 0");
    let [constraint] = constraints.as_slice() else {
        panic!("one constraint");
    };
    assert_eq!(
        names(&constraint["body"]),
        ["kind", "place", "owner", "slots", "comparison", "bound"]
    );
    assert_eq!(literal(&constraint["body"], "kind"), "place");
    assert_eq!(literal(&constraint["body"], "comparison"), "ge");
    assert_eq!(literal(&constraint["body"], "bound"), "1/1");
    assert_eq!(
        member(&constraint["body"], "place")["target"],
        place["node_id"]
    );
    assert_self(&wire, member(&constraint["body"], "owner"));
    assert_eq!(member(&constraint["body"], "slots")["members"], json!([]));
    assert_eq!(located(&wire, constraint, &unit), "self.x >= 1 ms");
    let (data, constraints) = part(second);
    assert_true(&wire, &data);
    let [constraint] = constraints.as_slice() else {
        panic!("one constraint");
    };
    assert_eq!(literal(&constraint["body"], "comparison"), "lt");
    assert_eq!(literal(&constraint["body"], "bound"), "5/1");

    let [reset] = timed(&wire, "clock_reset")[..] else {
        panic!("one reset");
    };
    assert_eq!(
        names(&reset["body"]),
        [
            "kind",
            "operation",
            "place",
            "owner",
            "slots",
            "binders",
            "condition",
            "value"
        ]
    );
    assert_eq!(
        member(&reset["body"], "operation"),
        member(&guard["body"], "operation"),
        "a guard and a reset name one anchor"
    );
    assert_self(&wire, member(&reset["body"], "owner"));
    assert_eq!(member(&reset["body"], "binders")["members"], json!([]));
    assert_true(&wire, target(&wire, member(&reset["body"], "condition")));
    assert_eq!(literal(&reset["body"], "value"), "0/1");
    assert_eq!(located(&wire, reset, &unit), "self.x = 0 ms");

    let [invariant] = timed(&wire, "time_invariant")[..] else {
        panic!("one invariant");
    };
    assert_eq!(names(&invariant["body"]), ["predicate", "bounds"]);
    let predicate = target(&wire, member(&invariant["body"], "predicate"));
    assert_eq!(located(&wire, predicate, &unit), "self.versionNumber >= 0");
    let [bound] = member(&invariant["body"], "bounds")["members"]
        .as_array()
        .expect("bounds")
        .as_slice()
    else {
        panic!("one bound");
    };
    let bound = target(&wire, bound);
    assert_eq!(literal(&bound["body"], "comparison"), "le");
    assert_eq!(literal(&bound["body"], "bound"), "9/1");
    assert!(located(&wire, invariant, &unit).starts_with("time invariant Bounded"));

    let [urgency] = timed(&wire, "urgency")[..] else {
        panic!("one urgency");
    };
    assert_true(&wire, target(&wire, member(&urgency["body"], "predicate")));

    let [root] = timed(&wire, "timed_model")[..] else {
        panic!("one root");
    };
    let listed = |name: &str| {
        member(&root["body"], name)["members"]
            .as_array()
            .unwrap()
            .len()
    };
    assert_eq!(
        ["resets", "guards", "invariants", "urgencies", "constraints"].map(listed),
        [1, 1, 1, 1, 3]
    );
    assert_eq!(timed(&wire, "clock_constraint").len(), 3);
    assert_declared_order(&graph);
}

#[trace("FR-093-CON-2", "FR-230-AC-50", "FR-230-AC-54")]
#[test]
fn timed_clauses_preserve_checked_owner_bytes() {
    mod old {
        include!("checked_owner_bytes/timed_clauses.rs");
    }
    let (_, graph) = checked(
        &document(false),
        "pre Late using v on Config::ConfigVersion::attemptUpdate { \
         self.x >= 1 ms and self.versionNumber > 0 or self.x < 5 ms }\n\
         post Reset using v on Config::ConfigVersion::attemptUpdate { self.x = 0 ms }\n\
         time invariant Bounded when { self.versionNumber >= 0 } { self.x <= 9 ms }\n\
         urgent Always when { true };\n",
    );
    let package = CheckedPackage::link(graph.expect("the timed clauses check"));
    super::emission::assert_checked_owner_bytes(&package, old::BYTES);
}

/// FSpec FR-322 "Clause nodes": the comparison `eq` is a guard's, and a
/// constraint written twice is one node with an occurrence at each source,
/// listed once by the root.
#[trace("TC-685", "FR-230-AC-54", "FSpec-FR-322-AC-261")]
#[test]
fn an_equal_constraint_is_one_node_located_at_each_source() {
    let (unit, wire, graph) = emitted_with_graph(
        &document(false),
        "pre Exact using v on Config::ConfigVersion::attemptUpdate { \
         self.x = 2 ms or self.versionNumber > 0 and self.x = 2 ms }\n",
    );
    let [constraint] = timed(&wire, "clock_constraint")[..] else {
        panic!("one constraint");
    };
    assert_eq!(literal(&constraint["body"], "comparison"), "eq");
    let regions: Vec<&str> = wire["source_map"]
        .as_array()
        .expect("source map")
        .iter()
        .filter(|entry| entry["node_id"] == constraint["node_id"])
        .map(|entry| {
            let region = &entry["regions"][0];
            &unit[region["start"].as_u64().unwrap() as usize
                ..region["end"].as_u64().unwrap() as usize]
        })
        .collect();
    assert_eq!(regions, ["self.x = 2 ms", "self.x = 2 ms"]);
    assert_eq!(constraint["occurrences"].as_array().unwrap().len(), 2);
    assert_declared_order(&graph);
}

/// FR-230 "Operation parameters", FSpec FR-322 "Clause nodes" and
/// FR-342-AC-11: over `attemptUpdate(c: Clock)`, `c >= 1 ms` is a
/// `clock_constraint` of kind `parameter` naming the operation's anchor and
/// `c`, and `c = 0 ms` a `clock_reset` of kind `parameter` with no
/// `condition`: the `Clock` parameter is an inline name, no node.
#[trace("TC-685", "FR-230-AC-54", "FSpec-FR-322-AC-261", "FSpec-FR-322-AC-262")]
#[test]
fn a_clock_parameter_is_an_inline_name_of_its_operation() {
    let (_, wire, graph) = emitted_with_graph(
        &document(true),
        "pre Late using v on Config::ConfigVersion::attemptUpdate { c >= 1 ms }\n\
         post Reset using v on Config::ConfigVersion::attemptUpdate { c = 0 ms }\n",
    );
    let [constraint] = timed(&wire, "clock_constraint")[..] else {
        panic!("one constraint");
    };
    assert_eq!(
        names(&constraint["body"]),
        ["kind", "operation", "parameter", "comparison", "bound"]
    );
    assert_eq!(literal(&constraint["body"], "kind"), "parameter");
    assert_eq!(literal(&constraint["body"], "parameter"), "c");
    let anchor = target(&wire, member(&constraint["body"], "operation"));
    assert_eq!(anchor["semantic_form"], "operation_anchor");
    let [reset] = timed(&wire, "clock_reset")[..] else {
        panic!("one reset");
    };
    assert_eq!(
        names(&reset["body"]),
        ["kind", "operation", "parameter", "value"]
    );
    assert_eq!(literal(&reset["body"], "parameter"), "c");
    assert_eq!(
        member(&reset["body"], "operation"),
        member(&constraint["body"], "operation")
    );
    let [guard] = timed(&wire, "clock_guard")[..] else {
        panic!("one guard");
    };
    assert_eq!(
        member(&guard["body"], "operation"),
        member(&constraint["body"], "operation")
    );
    assert_declared_order(&graph);
}

/// FSpec FR-322 "Clause nodes": a model has one `clock_guard` for each
/// operation anchor, so two guarded preconditions of one operation,
/// `self.x >= 1 ms or self.x > 7 ms` and `self.versionNumber > 0 and
/// self.x < 5 ms`,
/// are the one guard of their conjunction: each part of the one a part of
/// each part of the other, its predicate the `and` of theirs (the data
/// predicate alone where the other's is `true`) and its constraints both
/// lists, in declared order.
#[trace("TC-685", "FR-230-AC-50", "FR-230-AC-54", "FSpec-FR-322-AC-261")]
#[test]
fn two_guarded_preconditions_are_one_guard_of_their_conjunction() {
    let (unit, wire, graph) = emitted_with_graph(
        &document(false),
        "pre A using v on Config::ConfigVersion::attemptUpdate { \
         self.x >= 1 ms or self.x > 7 ms }\n\
         pre B using v on Config::ConfigVersion::attemptUpdate { \
         self.versionNumber > 0 and self.x < 5 ms }\n",
    );
    let [guard] = timed(&wire, "clock_guard")[..] else {
        panic!("one guard");
    };
    assert!(located(&wire, guard, &unit).starts_with("pre A"));
    let parts = member(&guard["body"], "parts")["members"]
        .as_array()
        .expect("parts");
    let read: Vec<(String, Vec<String>)> = parts
        .iter()
        .map(|part| {
            let members = part["members"].as_array().expect("a part");
            let predicate = target(&wire, &members[0]["value"]);
            (
                located(&wire, predicate, &unit).to_owned(),
                members[1..]
                    .iter()
                    .map(|reference| located(&wire, target(&wire, reference), &unit).to_owned())
                    .collect(),
            )
        })
        .collect();
    let data = "self.versionNumber > 0".to_owned();
    assert_eq!(
        read,
        [
            (
                data.clone(),
                vec!["self.x >= 1 ms".to_owned(), "self.x < 5 ms".to_owned()]
            ),
            (
                data,
                vec!["self.x > 7 ms".to_owned(), "self.x < 5 ms".to_owned()]
            ),
        ]
    );
    let [root] = timed(&wire, "timed_model")[..] else {
        panic!("one root");
    };
    assert_eq!(
        member(&root["body"], "guards")["members"]
            .as_array()
            .map(Vec::len),
        Some(1)
    );
    assert_eq!(timed(&wire, "clock_constraint").len(), 3);
    assert_declared_order(&graph);

    let (unit, wire, graph) = emitted_with_graph(
        &document(false),
        "pre A using v on Config::ConfigVersion::attemptUpdate { \
         self.versionNumber > 0 and self.x >= 1 ms }\n\
         pre B using v on Config::ConfigVersion::attemptUpdate { \
         self.versionNumber < 9 and self.x < 5 ms }\n",
    );
    let [guard] = timed(&wire, "clock_guard")[..] else {
        panic!("one guard");
    };
    let [part] = member(&guard["body"], "parts")["members"]
        .as_array()
        .expect("parts")
        .as_slice()
    else {
        panic!("one part");
    };
    let predicate = target(&wire, &part["members"][0]["value"]);
    assert_eq!(
        predicate["body"]["operation"]["identity"],
        "filament.op.boolean.and"
    );
    let operands: Vec<&str> = predicate["body"]["arguments"]
        .as_array()
        .expect("arguments")
        .iter()
        .map(|argument| located(&wire, target(&wire, argument), &unit))
        .collect();
    assert_eq!(
        operands,
        ["self.versionNumber > 0", "self.versionNumber < 9"]
    );
    assert_eq!(part["members"].as_array().map(Vec::len), Some(3));
    assert_declared_order(&graph);
}

/// [`document`] with the required field `peer: ConfigVersion`, a
/// reference to another object of the type.
fn peer_document() -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(&document(false)).expect("JSON");
    let config = &mut document["types"][1];
    let owner = config["identity"].as_str().expect("an identity").to_owned();
    let identity = format!("{owner}/peer");
    let mut peer = config["fields"][0].clone();
    peer["identity"] = json!(identity);
    peer["name"] = json!("peer");
    peer["typeRef"] = json!(owner);
    peer["presence"] = json!("required");
    peer["multiplicity"] = json!({"lower": 1, "upper": 1, "ordered": false, "unique": true});
    peer["origin"]["generated"]["generatorIdentity"] = json!(identity);
    peer["origin"]["generated"]["inputIdentities"] = json!([identity]);
    config["fields"].as_array_mut().expect("fields").push(peer);
    crate::emit::tests::wire_bytes(&document).expect("JSON")
}

/// FR-230-AC-10, FSpec FR-322 "Clause nodes" and "Presence": a constraint
/// on another object's clock, `peer_clock(self) <= 2 ms` with `peer_clock`
/// reading `o.peer.x`, is a `clock_constraint`
/// of kind `place` on the template of `x` whose owner term is the
/// expression `self.peer`: the `record.project` of `peer` over the
/// `filament.op.model.deref` of `self`, as S3 lowers an attribute read.
#[trace("TC-685", "FR-230-AC-10", "FR-230-AC-54", "FSpec-FR-322-AC-261")]
#[test]
fn a_constraint_on_another_objects_clock_names_its_owner_term() {
    let (unit, wire, graph) = emitted_with_graph(
        &peer_document(),
        "function peer_clock using v(o: Config::ConfigVersion): Clock pure { o.peer.x }\n\
         pre Near using v on Config::ConfigVersion::attemptUpdate { peer_clock(self) <= 2 ms }\n",
    );
    let [place] = timed(&wire, "clock_place")[..] else {
        panic!("one place");
    };
    let [constraint] = timed(&wire, "clock_constraint")[..] else {
        panic!("one constraint");
    };
    assert_eq!(literal(&constraint["body"], "kind"), "place");
    assert_eq!(
        member(&constraint["body"], "place")["target"],
        place["node_id"]
    );
    assert_eq!(
        located(&wire, constraint, &unit),
        "peer_clock(self) <= 2 ms"
    );
    let owner = target(&wire, member(&constraint["body"], "owner"));
    assert_eq!(owner["node_tag"], "expression");
    assert_eq!(
        owner["body"]["operation"]["identity"],
        "filament.op.record.project"
    );
    assert_eq!(owner["body"]["operation"]["member"]["name"], "peer");
    let [dereferenced] = owner["body"]["arguments"]
        .as_array()
        .expect("arguments")
        .as_slice()
    else {
        panic!("one argument");
    };
    let dereferenced = target(&wire, dereferenced);
    assert_eq!(
        dereferenced["body"]["operation"]["identity"],
        "filament.op.model.deref"
    );
    assert_self(&wire, &dereferenced["body"]["arguments"][0]);
    assert_declared_order(&graph);
}

/// [`peer_document`] with `v: Option<Clock>`.
fn presence_document() -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(&peer_document()).expect("JSON");
    let config = &mut document["types"][1];
    let owner = config["identity"].as_str().expect("an identity").to_owned();
    let fields = config["fields"].as_array_mut().expect("fields");
    let mut v = fields
        .iter()
        .find(|field| field["name"] == "x")
        .expect("x")
        .clone();
    let identity = format!("{owner}/v");
    v["identity"] = json!(identity);
    v["name"] = json!("v");
    v["presence"] = json!("optional");
    v["origin"]["generated"]["generatorIdentity"] = json!(identity);
    v["origin"]["generated"]["inputIdentities"] = json!([identity]);
    fields.push(v);
    crate::emit::tests::wire_bytes(&document).expect("JSON")
}

/// `present(p)` of the place `name`: a `presence_read` application of
/// `filament.op.option.present`, typed Boolean, over the place's template and
/// the owner term; returns the owner term's node.
fn assert_presence<'w>(wire: &'w Value, read: &Value, place: &Value) -> &'w Value {
    assert_eq!(
        (&read["node_tag"], &read["semantic_form"]),
        (&json!("expression"), &json!("presence_read"))
    );
    assert_eq!(
        read["body"]["operation"]["identity"],
        "filament.op.option.present"
    );
    assert_eq!(read["body"]["operator"], "present");
    assert_eq!(
        target(wire, &json!({"target": read["body"]["result_type"]}))["semantic_form"],
        "boolean"
    );
    let [template, owner, ..] = read["body"]["arguments"]
        .as_array()
        .expect("arguments")
        .as_slice()
    else {
        panic!("a place and an owner term: {read}");
    };
    assert_eq!(template["target"], place["node_id"]);
    target(wire, owner)
}

/// The `clock_place` of `wire` whose path is the one field `name`.
fn place_of<'w>(wire: &'w Value, name: &str) -> &'w Value {
    timed(wire, "clock_place")
        .into_iter()
        .find(|place| {
            member(&place["body"], "path")["members"][0]["members"][1]["value"]["value"] == name
        })
        .unwrap_or_else(|| panic!("the place {name}"))
}

/// FSpec FR-322 "Presence" (FR-322-AC-155), FR-230 "Presence is derived":
/// `present(self.v)` over `v: Option<Clock>` is a `presence_read` of
/// `filament.op.option.present` over `v`'s `clock_place` template and the
/// owner `self`, in a guard part beside the part's constraint on `v`, as a
/// time invariant's whole predicate and conjoined with an `urgent when`'s
/// data predicate; `present(self.peer.v)` takes the owner term `self.peer`.
/// Each place is S3's template, keyed as IR keys it, and no place or model
/// node carries a presence member.
#[trace("TC-685", "FR-230-AC-50", "FR-230-AC-53", "FR-230-AC-54")]
#[trace("FSpec-FR-322-AC-155", "FSpec-FR-322-AC-261")]
#[test]
fn a_presence_reads_the_place_template_at_its_owner() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (unit, wire, typed) = emitted_with_graph(
        &presence_document(),
        "pre Armed using v on Config::ConfigVersion::attemptUpdate { \
         present(self.v) and value(self.v) >= 1 ms }\n\
         time invariant Held when { present(self.v) } { value(self.v) <= 9 ms }\n\
         urgent Due when { present(self.v) and self.versionNumber > 0 };\n\
         urgent Peer when { present(self.peer.v) };\n",
    );
    let places = timed(&wire, "clock_place");
    assert_eq!(places.len(), 2);
    let graph = crate::wire_id::WireGraph::of_package_value(&wire, &bounds, &storage).unwrap();
    for place in &places {
        // The held timed graph is the emitter's, in structural ids.
        let id = crate::emit::checked_node_id_of(
            &graph
                .key_of_value(&place["node_id"], &bounds, &storage)
                .unwrap(),
        );
        let node = typed
            .0
            .iter()
            .find(|node| node.node_id == id)
            .expect("a node");
        assert_eq!(
            crate::emit::timed_model_node_id(
                &StructuralIds::default(),
                &mut crate::wire_id::StructuralKeys::default(),
                node,
                &bounds,
                &storage
            )
            .expect("a key"),
            node.node_id,
            "S3's place key is the key IR derives"
        );
        assert_eq!(names(&place["body"]), ["model", "path", "resolved_path"]);
    }
    let v = place_of(&wire, "v");

    let [guard] = timed(&wire, "clock_guard")[..] else {
        panic!("one guard");
    };
    let part = &member(&guard["body"], "parts")["members"][0]["members"];
    let read = target(&wire, &part[0]["value"]);
    assert_self(
        &wire,
        &json!({"target": assert_presence(&wire, read, v)["node_id"]}),
    );
    let constraint = target(&wire, &part[1]);
    assert_eq!(member(&constraint["body"], "place")["target"], v["node_id"]);
    assert_eq!(literal(&constraint["body"], "comparison"), "ge");

    let [invariant] = timed(&wire, "time_invariant")[..] else {
        panic!("one invariant");
    };
    assert_eq!(
        member(&invariant["body"], "predicate")["target"],
        read["node_id"],
        "one presence node"
    );

    let urgencies = timed(&wire, "urgency");
    let predicate = |name: &str| {
        let urgency = urgencies
            .iter()
            .find(|urgency| located(&wire, urgency, &unit).starts_with(name))
            .unwrap_or_else(|| panic!("urgency {name}"));
        target(&wire, member(&urgency["body"], "predicate"))
    };
    let due = predicate("urgent Due");
    assert_eq!(
        due["body"]["operation"]["identity"],
        "filament.op.boolean.and"
    );
    assert_eq!(due["body"]["arguments"][0]["target"], read["node_id"]);
    assert_eq!(
        located(&wire, target(&wire, &due["body"]["arguments"][1]), &unit),
        "self.versionNumber > 0"
    );
    let owner = assert_presence(&wire, predicate("urgent Peer"), v);
    assert_eq!(
        owner["body"]["operation"]["identity"],
        "filament.op.record.project"
    );
    assert_eq!(owner["body"]["operation"]["member"]["name"], "peer");

    for node in nodes(&wire) {
        if node["node_tag"] == "timed_model" || node["semantic_form"] == "model" {
            assert!(
                !node.to_string().contains("\"presence\""),
                "no node carries a presence member: {node}"
            );
        }
    }
    assert_declared_order(&typed);
}

/// FR-230-AC-55, FSpec FR-322-AC-295 and FR-415-AC-24: bounded `forall`
/// guards encode each live length as a conjunction with one slot binder per
/// constraint, while `exists` encodes selected slots as disjunctions and has
/// no matching branch for an empty collection.
#[trace("TC-685", "FR-230-AC-55", "FSpec-FR-322-AC-295", "FSpec-FR-415-AC-24")]
#[test]
fn quantified_clock_guards_emit_ordered_slot_binders() {
    let (bounds, storage) = crate::emit::tests::execution();
    use fsl_foundation::node_wire::node_key_from_json;
    use fsl_semantics::check::builtin_integer_type_key;

    for (quantifier, empty_part) in [("forall", true), ("exists", false)] {
        let query = format!("{quantifier}(e in self.ts: e.x < 5 ms)");
        let (unit, wire, graph) = emitted_with_graph(
            &timer_document(),
            &format!("pre Timed using v on Config::ConfigVersion::attemptUpdate {{ {query} }}\n"),
        );
        let [guard] = timed(&wire, "clock_guard")[..] else {
            panic!("one guard");
        };
        let parts = member(&guard["body"], "parts")["members"]
            .as_array()
            .expect("guard parts");
        assert!(!parts.is_empty(), "the collection sizes have branches");
        let mut saw_empty = false;
        let integer = builtin_integer_type_key("pkg", &bounds, &storage).unwrap();

        for part in parts {
            let members = part["members"].as_array().expect("part members");
            let binder_member = members.iter().find(|member| member["name"] == "binders");
            let binders = binder_member
                .and_then(|member| member["value"]["members"].as_array())
                .cloned()
                .unwrap_or_default();
            let constraints: Vec<&Value> = members
                .iter()
                .filter(|member| {
                    member["term"] == "reference"
                        && target(&wire, member)["semantic_form"] == "clock_constraint"
                })
                .map(|reference| target(&wire, reference))
                .collect();

            assert_eq!(constraints.len(), binders.len());
            if !binders.is_empty() {
                let binder_index = members
                    .iter()
                    .position(|member| member["name"] == "binders")
                    .expect("binder member is in the aggregate");
                let first_constraint = members
                    .iter()
                    .position(|member| {
                        member["term"] == "reference"
                            && target(&wire, member)["semantic_form"] == "clock_constraint"
                    })
                    .expect("a binder-bearing part has a constraint");
                assert!(
                    binder_index < first_constraint,
                    "binders precede constraints"
                );
            }
            if constraints.is_empty() {
                saw_empty = true;
                assert_eq!(quantifier, "forall", "exists has no empty branch");
                let predicate_reference = members
                    .iter()
                    .find(|member| member["name"] == "predicate")
                    .expect("the vacuous branch retains its size predicate");
                let predicate = target(&wire, &predicate_reference["value"]);
                assert_eq!(
                    predicate["body"]["operation"]["identity"],
                    "filament.op.integer.eq"
                );
                let [size, zero] = predicate["body"]["arguments"]
                    .as_array()
                    .expect("size-zero equality")
                    .as_slice()
                else {
                    panic!("size-zero equality has two operands: {predicate}");
                };
                let size = target(&wire, size);
                assert_eq!(
                    size["body"]["operation"]["identity"],
                    "filament.op.collection.size"
                );
                let [collection] = size["body"]["arguments"]
                    .as_array()
                    .expect("collection size")
                    .as_slice()
                else {
                    panic!("collection size has one operand: {size}");
                };
                let collection = target(&wire, collection);
                assert_eq!(
                    collection["body"]["operation"]["identity"],
                    "filament.op.record.project"
                );
                assert_eq!(collection["body"]["operation"]["member"]["name"], "ts");
                assert_eq!(zero["term"], "literal");
                assert_eq!(zero["value"], "0");
            }
            for (binder_reference, constraint) in binders.iter().zip(constraints) {
                let binder = target(&wire, binder_reference);
                assert_eq!(binder["semantic_form"], "parameter");
                assert_eq!(
                    node_key_from_json(&binder["semantic_type"], &bounds, &storage).unwrap(),
                    integer
                );
                let slots = &member(&constraint["body"], "slots")["members"];
                assert_eq!(slots, &json!([binder_reference]));
            }
        }
        assert_eq!(
            saw_empty, empty_part,
            "{quantifier} empty-collection branch semantics"
        );
        assert_declared_order(&graph);
        assert!(unit.contains(&query));
    }
}

/// FR-230-AC-56, FR-393-AC-9 and FSpec FR-322-AC-295: a universal quantified
/// invariant emits one family slot binder and an upper-bound constraint
/// using that same binder. The family term bounds only live slots, so the
/// invariant has no constraint to violate when the collection is empty.
#[trace(
    "TC-685",
    "FR-230-AC-56",
    "FR-393-AC-9",
    "FSpec-FR-322-AC-295",
    "FSpec-FR-415-AC-24"
)]
#[test]
fn quantified_time_invariant_emits_binder_and_live_slot_bound() {
    let (unit, wire, graph) = emitted_with_graph(
        &timer_document(),
        "time invariant All when { true } { forall(e in self.ts: e.x <= 9 ms) }\n",
    );
    let [invariant] = timed(&wire, "time_invariant")[..] else {
        panic!("one time invariant");
    };
    assert_eq!(
        names(&invariant["body"]),
        ["predicate", "binders", "bounds"]
    );
    let predicate = target(&wire, member(&invariant["body"], "predicate"));
    assert_true(&wire, predicate);
    let [binder_reference] = member(&invariant["body"], "binders")["members"]
        .as_array()
        .expect("invariant binders")
        .as_slice()
    else {
        panic!("one slot binder");
    };
    let binder = target(&wire, binder_reference);
    assert_eq!(binder["semantic_form"], "parameter");
    assert_eq!(literal(&binder["body"], "name"), "e");
    let [bound_reference] = member(&invariant["body"], "bounds")["members"]
        .as_array()
        .expect("invariant bounds")
        .as_slice()
    else {
        panic!("one upper bound");
    };
    let bound = target(&wire, bound_reference);
    assert_eq!(literal(&bound["body"], "comparison"), "le");
    assert_eq!(literal(&bound["body"], "bound"), "9/1");
    let place = target(&wire, member(&bound["body"], "place"));
    let path = member(&place["body"], "path")["members"]
        .as_array()
        .expect("template clock path");
    assert_eq!(
        path.iter()
            .map(|step| literal(step, "kind"))
            .collect::<Vec<_>>(),
        ["field", "slot", "field"]
    );
    assert_eq!(literal(&path[0], "name"), "ts");
    assert_eq!(literal(&path[2], "name"), "x");
    assert_eq!(
        member(&bound["body"], "slots")["members"],
        json!([binder_reference]),
        "the constraint slot is the invariant binder"
    );
    assert!(unit.contains("forall(e in self.ts: e.x <= 9 ms)"));
    assert_declared_order(&graph);
}

/// FR-230-AC-56/66: existential clock bounds still refuse at the invariant;
/// a quantified presence predicate emits with its slot read.
#[trace("TC-685", "FR-230-AC-56", "FR-230-AC-50")]
#[test]
fn unsupported_quantified_invariant_forms_refuse_without_partial_output() {
    use fsl_foundation::diagnostic::Code;
    use fsl_semantics::check::{CheckCause, TemporalCause};

    let source = "time invariant Some when { true } { exists(e in self.ts: e.x <= 9 ms) }";
    let (unit, result) = checked(&timer_document(), &format!("{source}\n"));
    let refusals = result.expect_err("the existential clock bound is refused");
    let refusal = refusals
        .iter()
        .find(|refusal| {
            matches!(refusal.cause.as_ref(), CheckCause::Temporal(cause)
            if matches!(&**cause, TemporalCause::TimeInvariantShape { .. }))
        })
        .unwrap_or_else(|| panic!("the invariant refusal is reported: {refusals:?}"));
    assert_eq!(refusal.cause.code(), Code::InvalidTimedModel);
    let CheckCause::Temporal(cause) = &*refusal.cause else {
        unreachable!()
    };
    let TemporalCause::TimeInvariantShape { span } = &**cause else {
        unreachable!()
    };
    assert!(unit[span.start..span.end].starts_with("time invariant Some"));

    let source =
        "time invariant HasElement when { forall(e in self.q: present(e)) } { self.x <= 9 ms }\n";
    let document = slot_presence_document();
    let (_, wire, graph) = emitted_with_graph(&document, source);
    let invariants = timed(&wire, "time_invariant");
    let [invariant] = invariants.as_slice() else {
        panic!("one invariant: {invariants:?}");
    };
    let predicate = target(&wire, member(&invariant["body"], "predicate"));
    assert_element_presence(&wire, predicate);
    // Strict reader qualification for this quantified predicate remains separate.
    assert_declared_order(&graph);
}

/// FR-230-AC-53/55/56/66: guards, invariants and urgency predicates retain
/// the quantified element-presence requirement in complete emitted models.
#[trace("TC-685", "FR-230-AC-53", "FR-230-AC-55", "FR-230-AC-56")]
#[test]
fn element_presence_in_timed_predicates_refuses_without_emitting_partial_nodes() {
    let quantifier = "forall(e in self.q: present(e))";
    let guard = format!(
        "pre HasElement using v on Config::ConfigVersion::attemptUpdate {{ \
         self.x >= 1 ms and {quantifier} }}"
    );
    let invariant =
        format!("time invariant HasElement when {{ {quantifier} }} {{ self.x <= 9 ms }}");
    let urgency = format!("urgent HasElement when {{ {quantifier} }};");
    for (source, form) in [
        (guard, "clock_guard"),
        (invariant, "time_invariant"),
        (urgency, "urgency"),
    ] {
        let document = slot_presence_document();
        let source = format!("{source}\n");
        let (_, wire, graph) = emitted_with_graph(&document, &source);
        let clauses = timed(&wire, form);
        let [clause] = clauses.as_slice() else {
            panic!("one {form}: {clauses:?}");
        };
        let predicate = if form == "clock_guard" {
            let parts = member(&clause["body"], "parts")["members"]
                .as_array()
                .expect("guard parts");
            let [part] = parts.as_slice() else {
                panic!("one conjunctive part: {parts:?}");
            };
            member(part, "predicate")
        } else {
            member(&clause["body"], "predicate")
        };
        assert_element_presence(&wire, target(&wire, predicate));
        // Strict reader qualification for these quantified predicates remains separate.
        assert_declared_order(&graph);
    }
}

/// FR-230-AC-57 / TC-685 step 38: a mixed quantified and ordinary bound
/// list refuses at the invariant before it can emit a partially scoped node.
/// The fixture's `ts` range includes zero, where one global binder would
/// otherwise make the ordinary bound vacuous.
#[trace("TC-685", "FR-230-AC-57")]
#[test]
fn a_mixed_quantified_invariant_bound_refuses_before_partial_emission() {
    use fsl_foundation::diagnostic::Code;
    use fsl_semantics::check::{CheckCause, TemporalCause};

    let source = "time invariant Mixed when { true } { forall(e in self.ts: e.x <= 9 ms) and self.x < 12 ms }";
    let (unit, result) = checked(&timer_document(), &format!("{source}\n"));
    let refusals = result.expect_err("mixed bound scopes cannot be represented");
    assert_eq!(refusals.len(), 1, "no partial timed model is produced");
    let refusal = &refusals[0];
    assert_eq!(refusal.cause.code(), Code::InvalidTimedModel);
    let CheckCause::Temporal(cause) = &*refusal.cause else {
        panic!("temporal refusal: {:?}", refusal.cause);
    };
    let TemporalCause::TimeInvariantShape { span } = &**cause else {
        panic!("time-invariant-shape refusal: {cause:?}");
    };
    assert!(unit[span.start..span.end].starts_with(source));
}

/// [`vector_document`] whose `attemptUpdate` frame names `ts`.
fn timer_document() -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(&vector_document()).expect("JSON");
    document["types"][1]["operations"][0]["frame"]["modifies"]
        .as_array_mut()
        .expect("modifies")
        .push(json!("ix://example/config-version/ConfigVersion/ts"));
    crate::emit::tests::wire_bytes(&document).expect("JSON")
}

/// FR-230 "Resets by selection", FSpec FR-322 "Clause nodes"
/// (FR-322-AC-261, FR-322-AC-264): over `ts: Sequence<Timer>[0, 3]`,
/// `forall(e in self.ts: e.x = 0 ms)` is one `clock_reset` of the place
/// `ts[slot].x` whose one slot term and one binder are the `parameter` node
/// `e` of the selector domain `Integer`, under the condition `true`. A
/// selection that reads the element's data refuses `not-yet-implemented`
/// at the reset.
#[trace("TC-685", "FR-230-AC-54", "FSpec-FR-322-AC-261", "FSpec-FR-322-AC-264")]
#[test]
fn a_reset_by_selection_binds_its_slot() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (unit, wire, graph) = emitted_with_graph(
        &timer_document(),
        "post R using v on Config::ConfigVersion::attemptUpdate { \
         forall(e in self.ts: e.x = 0 ms) }\n",
    );
    let [reset] = timed(&wire, "clock_reset")[..] else {
        panic!("one reset");
    };
    let place = target(&wire, member(&reset["body"], "place"));
    let steps: Vec<String> = member(&place["body"], "path")["members"]
        .as_array()
        .expect("a path")
        .iter()
        .map(|step| literal(step, "kind"))
        .collect();
    assert_eq!(steps, ["field", "slot", "field"]);
    let slots = &member(&reset["body"], "slots")["members"];
    let binders = &member(&reset["body"], "binders")["members"];
    assert_eq!(slots, binders, "the binder is the slot term");
    let [binder] = binders.as_array().expect("binders").as_slice() else {
        panic!("one binder");
    };
    let binder = target(&wire, binder);
    assert_eq!(binder["semantic_form"], "parameter");
    assert_eq!(literal(&binder["body"], "name"), "e");
    let integer = fsl_semantics::check::builtin_integer_type_key("pkg", &bounds, &storage).unwrap();
    assert_eq!(
        fsl_foundation::node_wire::node_key_from_json(&binder["semantic_type"], &bounds, &storage)
            .unwrap(),
        integer
    );
    assert_true(&wire, target(&wire, member(&reset["body"], "condition")));
    assert_eq!(
        located(&wire, reset, &unit),
        "forall(e in self.ts: e.x = 0 ms)"
    );
    assert_declared_order(&graph);
}

/// The excluded form a refused model names, and the text of its span in
/// `unit`.
fn excluded(document: &[u8], body: &str) -> (fsl_semantics::check::ExcludedClauseForm, String) {
    let (unit, checked) = checked(document, body);
    let refusals = checked.expect_err("the form is excluded");
    let found = refusals.iter().find_map(|refusal| match &*refusal.cause {
        fsl_semantics::check::CheckCause::Temporal(cause) => match &**cause {
            fsl_semantics::check::TemporalCause::ExcludedClauseForm { form, span, .. } => {
                assert_eq!(
                    (cause.code(), cause.tag()),
                    (Code::UnsupportedConstruct, "expression-form")
                );
                Some((*form, unit[span.start..span.end].to_owned()))
            }
            _ => None,
        },
        _ => None,
    });
    found.unwrap_or_else(|| panic!("{body}: {refusals:?}"))
}

/// FSpec FR-322-AC-267 `CW-06`: an indexed element write `self.ts[0] =
/// Config::Timer { x: 0 ms, n: 1 }` has no package form. S2 builds `self.ts[0]`
/// as a selection (FR-230 "Selection"), and the checker refuses the write
/// `unsupported_construct`, so no package is emitted.
#[trace("TC-685", "FSpec-FR-322-AC-267")]
#[test]
fn an_indexed_element_write_is_refused() {
    let (_, checked) = checked(
        &dropping_document(),
        "post P using v on Config::ConfigVersion::attemptUpdate { \
         self.ts[0] = Config::Timer { x: 0 ms, n: 1 } }\n",
    );
    let refusals = checked.expect_err("the write has no package form");
    assert!(
        refusals.iter().any(|refusal| refusal
            .cause
            .catalog_code()
            .is_some_and(|code| code.to_string().starts_with("unsupported_construct/"))),
        "{refusals:?}"
    );
}

/// [`dropping_document`] with `q: Sequence<Option<Clock>>[0, 2]`, which
/// `attemptUpdate`'s frame names too.
fn slot_presence_document() -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(&dropping_document()).expect("JSON");
    let config = &mut document["types"][1];
    let owner = config["identity"].as_str().expect("an identity").to_owned();
    let fields = config["fields"].as_array_mut().expect("fields");
    let mut q = fields
        .iter()
        .find(|field| field["name"] == "v")
        .expect("v")
        .clone();
    let identity = format!("{owner}/q");
    q["identity"] = json!(identity);
    q["name"] = json!("q");
    q["multiplicity"] = json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    q["origin"]["generated"]["generatorIdentity"] = json!(identity);
    q["origin"]["generated"]["inputIdentities"] = json!([identity]);
    fields.push(q);
    config["operations"][0]["frame"]["modifies"]
        .as_array_mut()
        .expect("modifies")
        .push(json!(identity));
    crate::emit::tests::wire_bytes(&document).expect("JSON")
}

/// [`slot_presence_document`] with `q: Map<Text, Clock>[0, 2]`. Membership
/// supplies the optional presence of each clock-valued map entry.
fn slot_presence_map_document() -> Vec<u8> {
    clock_map_document(&slot_presence_document(), "Text")
}

fn clock_map_document(base: &[u8], key_type: &str) -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(base).expect("JSON");
    let owner = document["types"][1]["identity"]
        .as_str()
        .expect("an identity")
        .to_owned();
    let package = owner
        .rsplit_once('/')
        .map(|(package, _)| package)
        .expect("the owner has a package identity");
    let map_identity = format!("{package}/ClockMap");
    let mut map = json!({
        "identity": map_identity,
        "displayName": map_identity,
        "kind": {"module": "ix://example/config-version", "name": "unused"},
        "roles": [],
        "origin": {"generated": {
            "generatorIdentity": map_identity,
            "generatorVersion": "1.0.0",
            "inputIdentities": [map_identity],
        }},
        "constraints": [],
        "extensions": [],
        "unknownPolicy": "reject",
        "keys": format!("ix://filament/native/{key_type}"),
        "values": CLOCK,
        "bound": {"lower": 0, "upper": 2},
    });
    map["kind"] = json!("map");
    document["types"].as_array_mut().expect("types").push(map);
    let config = &mut document["types"][1];
    let q = config["fields"]
        .as_array_mut()
        .expect("fields")
        .iter_mut()
        .find(|field| field["name"] == "q")
        .expect("q");
    q["typeRef"] = json!(map_identity);
    q["presence"] = json!("required");
    q["multiplicity"] = json!({"lower": 1, "upper": 1, "ordered": false, "unique": true});
    crate::emit::tests::wire_bytes(&document).expect("JSON")
}

#[test]
#[trace("FSpec-FR-772-AC-4")]
fn clock_map_slots_admit_unary_size() {
    let document = slot_presence_map_document();
    for size in ["size(self.q)", "size<Cardinality>(self.q)"] {
        let (_, checked) = checked(
            &document,
            &format!(
                "type Cardinality = Int[0, 2];\n\
             pre Count using v on Config::ConfigVersion::attemptUpdate {{ {size} = 1 }}\n"
            ),
        );
        let emission = emit_checked(&CheckedPackage::link(
            checked.expect("unary map size checks"),
        ))
        .expect("map size emits");
        let wire = wire(&emission);
        let application = nodes(&wire)
            .iter()
            .find(|node| node["body"]["operation"]["identity"] == "filament.op.collection.size")
            .expect("ordinary collection size");
        let [operand] = application["body"]["arguments"]
            .as_array()
            .unwrap()
            .as_slice()
        else {
            panic!("unary size");
        };
        let slots = target(&wire, operand);
        assert_eq!(
            slots["body"]["operation"]["identity"],
            "filament.op.option.slots"
        );
        let result_type = &application["body"]["result_type"];
        assert_eq!(
            application["body"]["operation"]["member"]["kind"],
            "type_argument"
        );
        assert_eq!(
            &application["body"]["operation"]["member"]["declaration"],
            result_type
        );
        if size.starts_with("size<") {
            let narrowing = nodes(&wire)
                .iter()
                .find(|node| {
                    node["body"]["operation"]["identity"] == "filament.op.numeric.narrow"
                        && node["body"]["arguments"][0]["target"] == application["node_id"]
                })
                .expect("the explicit Integer range converts the size result");
            assert_ne!(&narrowing["body"]["result_type"], result_type);
        }
        read_presence_package(&document, emission.package().bytes(), &wire).unwrap();
    }
}

#[test]
#[trace("FSpec-FR-610-AC-10", "FSpec-FR-154-AC-48")]
fn a_source_result_keeps_its_selected_clock_map_key_and_bounds() {
    let (bounds, storage) = execution();
    let document = clock_map_document(&timer_document(), "Bytes");
    let (_, graph) = checked(
        &document,
        "object Report {
             operation timers(): Config::ClockMap;
         }",
    );
    let emission = emit_checked(&CheckedPackage::link(graph.expect("the source result checks")))
        .expect("the selected clock map emits");
    let wire = wire(&emission);
    let admitted = read_presence_package(&document, emission.package().bytes(), &wire).unwrap();
    let rows = crate::emit::identity_rows::identity_rows(&emission, &admitted, &bounds, &storage)
        .expect("the selected model's map rendering joins the strict admission");
    let bytes = rows.to_bytes(&admitted, &bounds, &storage).unwrap();
    let read = crate::ReadIdentityRows::read(&bytes, &admitted, &bounds, &storage).unwrap();
    let report = read
        .source_objects()
        .iter()
        .find(|row| row.source_identity.as_ref() == "Report")
        .unwrap();
    let [operation] = report.operations.as_slice() else {
        panic!("Report owns one operation");
    };
    let Some(Some(result)) = operation.result.as_ref() else {
        panic!("the explicitly declared result survives the identity-file join");
    };
    assert_eq!(result.member_type.as_deref(), Some("Map<Bytes, ix://filament/native/Clock>"));
    assert!(result.type_node.is_none());
    let [layer] = result.collections.as_slice() else {
        panic!("the map is one collection layer");
    };
    assert_eq!(
        (layer.kind.as_ref(), layer.minimum.as_ref(), layer.maximum.as_ref()),
        ("map", "0", "2")
    );
}

#[test]
#[trace("FR-230-AC-79", "FSpec-FR-154-AC-48", "FSpec-FR-772-AC-4")]
fn clock_map_bytes_slots_are_written_and_strictly_read() {
    let (bounds, storage) = crate::emit::tests::execution();
    use fsl_package_read::{CheckedConstraintTarget, ClockPathStep};

    let document = clock_map_document(&timer_document(), "Bytes");
    let (_, checked) = checked(
        &document,
        "pre Count using v on Config::ConfigVersion::attemptUpdate { size(self.q) = 1 }\n\
         pre Index using v on Config::ConfigVersion::attemptUpdate { \
             size(self.ts) >= 1 and self.ts[0].x >= 1 ms }",
    );
    let package = CheckedPackage::link(checked.expect("the Bytes slot resolver checks"));
    let emission = emit_checked(&package).expect("the native Bytes path emits");
    let wire = wire(&emission);
    let admitted = read_presence_package(&document, emission.package().bytes(), &wire)
        .expect("the emitted path strictly admits");
    let models =
        fsl_package_read::TimedModelNodes::from_admitted(&admitted, &bounds, &storage).unwrap();
    let [model] = models.as_slice() else {
        panic!("one timed model");
    };
    let (place_index, place) = model
        .clock_places
        .iter()
        .enumerate()
        .find(|(_, place)| {
            matches!(place.path.first(), Some(ClockPathStep::Field(name)) if name == "q")
        })
        .expect("the declared q map");
    let [ClockPathStep::Field(_), ClockPathStep::Slot {
        collection,
        selector,
        minimum,
        maximum,
    }] = place.path.as_slice()
    else {
        panic!("one symbolic map slot");
    };
    assert_eq!(collection, "map");
    assert_eq!((*minimum, *maximum), (0, Some(2)));
    assert_eq!(
        place.resolved_path[0].member_type,
        "Map<Bytes, ix://filament/native/Clock>"
    );
    assert_eq!(place.resolved_path[1].member_type, CLOCK);
    assert_eq!(
        admitted.node_kind(selector),
        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Bytes))
    );

    let integer = admitted
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            admitted.node_kind(&node.node_id)
                == Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Integer))
        })
        .expect("the emitted map bound and cardinality type");
    let [constraint] = model.constraints.as_slice() else {
        panic!("the clock constraint over the selected sequence position");
    };
    let CheckedConstraintTarget::Place { slots, .. } = &constraint.target else {
        panic!("the constraint targets the sequence clock place");
    };
    let [literal] = slots.as_slice() else {
        panic!("the emitted literal position of the sequence guard");
    };
    assert_eq!(
        admitted.node_kind(literal),
        Some(CheckedNodeKind::Value(ValueForm::Literal))
    );
    let with_selector = |candidate: &CheckedNodeId| {
        let mut altered = models.clone();
        let ClockPathStep::Slot { selector, .. } =
            &mut altered[0].clock_places[place_index].path[1]
        else {
            panic!("the map slot");
        };
        *selector = candidate.clone();
        altered
    };
    let wrong_selector = with_selector(&integer.node_id);
    let wrong_literal = with_selector(literal);

    let mut wrong_path = models;
    wrong_path[0].clock_places[place_index].resolved_path[0].member_identity =
        "ix://example/config-version/ConfigVersion/foreign".to_owned();
    for (case, altered) in [
        ("selector type", wrong_selector),
        ("literal position", wrong_literal),
        ("resolved path", wrong_path),
    ] {
        let mutated = crate::emit::emit_timed_models(&admitted, &altered, EmitLimits::fixture())
            .expect("the typed fixture writer rekeys the malformed path");
        let malformed = super::wire(&mutated);
        let refusal = read_presence_package(&document, mutated.package().bytes(), &malformed)
            .expect_err("the strict reader refuses the changed clock place");
        assert!(
            refusal.contains("malformed-clock-place"),
            "{case}: {refusal}"
        );
    }
}

#[test]
#[trace("FSpec-FR-772-AC-5")]
fn clock_map_slots_refuse_at_the_ineligible_source_operand() {
    let document = slot_presence_map_document();
    for (body, path) in [
        ("count<Cardinality>(e in self.q: true) = 1", &[0, 0][..]),
        (
            "size(self.q) = 1 and count<Cardinality>(e in self.q: true) = 1",
            &[1, 0, 0][..],
        ),
        ("size(filter(e in self.q: true)) = 1", &[0, 0, 0][..]),
        ("sum<Cardinality>(e in self.q: 1) = 1", &[0, 0][..]),
        ("let q = self.q in size(q) = 1", &[0][..]),
        ("self.q", &[][..]),
    ] {
        let (_, checked) = checked(
            &document,
            &format!(
                "type Cardinality = Integer;\n\
                 pre Count using v on Config::ConfigVersion::attemptUpdate {{ {body} }}\n"
            ),
        );
        let refusals = checked.expect_err("the slot domain has no eligible consumer");
        let [refusal] = refusals.as_slice() else {
            panic!("one operand refusal: {body}: {refusals:?}");
        };
        assert_eq!(
            refusal.cause.catalog_code(),
            Some(filament_semantic_value::catalog::CatalogCode::new(
                "ill_typed",
                "operator-ineligible",
            )),
            "{body}: {refusal:?}"
        );
        assert_eq!(refusal.location.path(), path, "{body}");
    }
}

/// FSpec FR-322-AC-267 `SD-02`: `forall(e in self.q: present(e) implies e
/// = 0 ms)` over `q: Sequence<Option<Clock>>[0, 2]` is one `clock_reset`
/// of `q`'s element place whose one binder `e` is its slot term and whose
/// condition is the `presence_read` of that place at `self` and `e`.
#[trace("TC-685", "FR-230-AC-54", "FSpec-FR-322-AC-267", "FSpec-FR-322-AC-155")]
#[test]
fn a_reset_selected_by_presence_conditions_on_its_presence_read() {
    let (unit, wire, graph) = emitted_with_graph(
        &slot_presence_document(),
        "post R using v on Config::ConfigVersion::attemptUpdate { \
         forall(e in self.q: present(e) implies e = 0 ms) }\n",
    );
    let [reset] = timed(&wire, "clock_reset")[..] else {
        panic!("one reset");
    };
    let place = target(&wire, member(&reset["body"], "place"));
    assert_eq!(place, place_of(&wire, "q"));
    let binders = &member(&reset["body"], "binders")["members"];
    assert_eq!(binders, &member(&reset["body"], "slots")["members"]);
    let [binder] = binders.as_array().expect("binders").as_slice() else {
        panic!("one binder");
    };
    let condition = target(&wire, member(&reset["body"], "condition"));
    assert_self(
        &wire,
        &json!({"target": assert_presence(&wire, condition, place)["node_id"]}),
    );
    assert_eq!(condition["body"]["arguments"][2], *binder);
    assert_eq!(
        located(&wire, reset, &unit),
        "forall(e in self.q: present(e) implies e = 0 ms)"
    );
    assert_declared_order(&graph);
}

/// FSpec FR-322-AC-267 `CW-05`: `post present(self.v)` is a postcondition
/// predicate, a `presence_read` of `v`'s place at `self`, and not a write:
/// the package carries no clause node for it.
#[trace("TC-685", "FR-230-AC-50", "FSpec-FR-322-AC-267")]
#[test]
fn a_postcondition_presence_requirement_is_a_presence_read_with_no_clause_node() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (_, wire, graph) = emitted_with_graph(
        &dropping_document(),
        "post P using v on Config::ConfigVersion::attemptUpdate { present(self.v) }\n",
    );
    for form in [
        "clock_reset",
        "clock_guard",
        "clock_constraint",
        "time_invariant",
    ] {
        assert!(timed(&wire, form).is_empty(), "no {form}");
    }
    let v = place_of(&wire, "v");
    let (_, without) = emitted(&dropping_document(), "");
    // Two packages: their reads compare structurally (FR-322).
    let reads = |wire: &Value| -> Vec<(Value, Value)> {
        let graph = crate::wire_id::WireGraph::of_package_value(wire, &bounds, &storage).unwrap();
        nodes(wire)
            .iter()
            .filter(|node| node["semantic_form"] == "presence_read")
            .map(|node| {
                (
                    graph
                        .structural_value_with_identity_bounds(
                            node,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &bounds,
                            &storage,
                        )
                        .unwrap(),
                    node.clone(),
                )
            })
            .collect()
    };
    let before: Vec<Value> = reads(&without).into_iter().map(|(key, _)| key).collect();
    let added: Vec<Value> = reads(&wire)
        .into_iter()
        .filter(|(key, _)| !before.contains(key))
        .map(|(_, read)| read)
        .collect();
    let [read] = &added[..] else {
        panic!("one presence read: {added:?}");
    };
    assert_self(
        &wire,
        &json!({"target": assert_presence(&wire, read, v)["node_id"]}),
    );
    assert_declared_order(&graph);
}

/// FSpec FR-062 "Packaging is all-or-nothing" "Emission": a
/// presence requirement has no clause node, so the operation-contract record
/// naming its claim goes with it, and every omission names a node that is
/// itself omitted: the unwritten claim is an omitted node (once) and the record
/// names it.
#[trace("FR-062-AC-9")]
#[test]
fn an_unwritten_presence_claim_is_an_omitted_node_its_record_names() {
    let (unit, checked) = checked(
        &dropping_document(),
        "post P using v on Config::ConfigVersion::attemptUpdate { present(self.v) }\n",
    );
    let graph = checked.unwrap_or_else(|refusals| panic!("{unit}: the unit checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let omitted: Vec<&crate::emit::OmittedNode> = emission.omitted().iter().collect();
    let claims: Vec<_> = omitted
        .iter()
        .filter(|omission| matches!(omission.cause, crate::emit::OmissionCause::NoClauseNode))
        .collect();
    assert!(
        !claims.is_empty(),
        "the presence claim is an omitted node: {omitted:?}"
    );
    for omission in &omitted {
        if let crate::emit::OmissionCause::NamesOmittedNode(named) = &omission.cause {
            assert!(
                omitted.iter().any(|other| &other.node == named),
                "{omission:?} names a node that is not omitted"
            );
        }
    }
    for claim in &claims {
        assert_eq!(
            omitted
                .iter()
                .filter(|other| other.node == claim.node)
                .count(),
            1,
            "an unwritten claim is omitted once"
        );
    }
}

/// [`presence_document`] whose `attemptUpdate` frame names `v`.
fn dropping_document() -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(&presence_document()).expect("JSON");
    document["types"][1]["operations"][0]["frame"]["modifies"]
        .as_array_mut()
        .expect("modifies")
        .push(json!("ix://example/config-version/ConfigVersion/v"));
    crate::emit::tests::wire_bytes(&document).expect("JSON")
}

/// FSpec FR-322-AC-267 (STD-560, `excluded_forms`): the forms the checked
/// package excludes refuse `unsupported_construct`/`expression-form` at the
/// form, naming the construct, and no package is emitted: a guard disjunct
/// that reads no clock at that disjunct (`GJ-01`), a clock collection
/// written by a literal or a `filter` at the write (`CW-01`, `CW-02`), a
/// drop `self.v = absent` at the write (`CW-03`) and a reset by selection
/// that reads the element's data at the condition (`SD-01`). The controls
/// build: `self.x >= 0 ms or self.versionNumber > 0` is the one part of
/// `x >= 0 ms`, which every clock meets (`GJ-03`), and a constant write of
/// `v` is its reset (`CW-04`).
#[trace("TC-685", "FR-230-AC-50", "FSpec-FR-322-AC-267")]
#[test]
fn excluded_clause_forms_refuse_at_the_form() {
    use fsl_semantics::check::ExcludedClauseForm as Form;
    let attempt = |body: &str| {
        format!("post P using v on Config::ConfigVersion::attemptUpdate {{ {body} }}\n")
    };
    for (document, body, form, text) in [
        (
            document(false),
            "pre Or using v on Config::ConfigVersion::attemptUpdate { \
             self.x >= 1 ms or self.versionNumber > 0 }\n"
                .to_owned(),
            Form::DataOnlyDisjunct,
            "self.versionNumber > 0",
        ),
        (
            timer_document(),
            attempt("self.ts = sequence[Config::Timer { x: 0 ms, n: 1 }]"),
            Form::CollectionWrite,
            "self.ts = sequence[Config::Timer { x: 0 ms, n: 1 }]",
        ),
        (
            timer_document(),
            attempt("self.ts = filter(e in pre(self.ts): e.n > 1)"),
            Form::CollectionWrite,
            "self.ts = filter(e in pre(self.ts): e.n > 1)",
        ),
        (
            dropping_document(),
            attempt("self.v = absent"),
            Form::PresenceDrop,
            "self.v = absent",
        ),
        (
            timer_document(),
            attempt("forall(e in self.ts: e.n > 1 implies e.x = 0 ms)"),
            Form::ElementDataSelection,
            "e.n > 1",
        ),
    ] {
        let (found, located) = excluded(&document, &body);
        assert_eq!((found, located.as_str()), (form, text), "{body}");
        assert!(!found.description().is_empty());
    }
    let (_, wire) = emitted(
        &document(false),
        "pre Zero using v on Config::ConfigVersion::attemptUpdate { \
         self.x >= 0 ms or self.versionNumber > 0 }\n",
    );
    let [guard] = timed(&wire, "clock_guard")[..] else {
        panic!("one guard");
    };
    let parts = member(&guard["body"], "parts")["members"]
        .as_array()
        .expect("parts");
    assert_eq!(parts.len(), 1, "the disjunct x >= 0 ms alone");
    let (_, wire) = emitted(&dropping_document(), &attempt("self.v = 0 ms"));
    assert_eq!(timed(&wire, "clock_reset").len(), 1);
}

/// The body of every `presence_read` application in `wire`.
fn presence_read_bodies(wire: &Value) -> Vec<Value> {
    nodes(wire)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.option.present")
        .map(|node| node["body"].clone())
        .collect()
}

/// FR-230-AC-66: a presence requirement compared with `absent` writes the
/// `presence_read` of its `present` form, and a timed predicate reading the
/// presences of a clock collection's elements writes a `presence_read` at
/// the binder.
#[trace("TC-2390", "FR-230-AC-66")]
#[test]
fn compared_and_element_presences_are_written() {
    let post = |body: &str| {
        emitted(
            &dropping_document(),
            &format!("post P using v on Config::ConfigVersion::attemptUpdate {{ {body} }}\n"),
        )
        .1
    };
    let compared = presence_read_bodies(&post("self.v != absent"));
    assert!(!compared.is_empty(), "a presence_read is written");
    assert_eq!(compared, presence_read_bodies(&post("present(self.v)")));
    let quantifier = "forall(e in self.q: present(e))";
    for member in [
        format!(
            "pre HasElement using v on Config::ConfigVersion::attemptUpdate {{ \
             self.x >= 1 ms and {quantifier} }}"
        ),
        format!("time invariant HasElement when {{ {quantifier} }} {{ self.x <= 9 ms }}"),
        format!("urgent HasElement when {{ {quantifier} }};"),
    ] {
        let (_, wire) = emitted(&slot_presence_document(), &format!("{member}\n"));
        assert!(!presence_read_bodies(&wire).is_empty(), "{member}");
    }
}

/// FR-230-AC-66: a presence requirement compared with `absent` writes the
/// `presence_read` of its `present` form: `self.v != absent` and
/// `not (self.v = absent)` write the body `present(self.v)` writes.
#[trace("TC-2390", "FR-230-AC-66")]
#[test]
fn a_presence_compared_with_absent_writes_its_present_read() {
    let post = |body: &str| {
        emitted(
            &dropping_document(),
            &format!("post P using v on Config::ConfigVersion::attemptUpdate {{ {body} }}\n"),
        )
        .1
    };
    let present = presence_read_bodies(&post("present(self.v)"));
    assert!(!present.is_empty(), "a presence_read is written");
    assert_eq!(presence_read_bodies(&post("self.v != absent")), present);
    assert_eq!(
        presence_read_bodies(&post("not (self.v = absent)")),
        present
    );
}

/// [`timer_document`] whose `Timer` also holds `ys: Sequence<Clock>[0, 2]`.
fn nested_timer_document() -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(&timer_document()).expect("JSON");
    let timer = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|node| node["identity"] == "ix://example/config-version/Timer")
        .expect("Timer");
    let fields = timer["fields"].as_array_mut().expect("fields");
    let mut ys = fields[0].clone();
    let identity = "ix://example/config-version/Timer/ys";
    ys["identity"] = json!(identity);
    ys["name"] = json!("ys");
    ys["multiplicity"] = json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    ys["origin"]["generated"]["generatorIdentity"] = json!(identity);
    ys["origin"]["generated"]["inputIdentities"] = json!([identity]);
    fields.push(ys);
    crate::emit::tests::wire_bytes(&document).expect("JSON")
}

/// FR-230-AC-67: a reset of a clock below two collections writes one
/// `clock_reset` with a slot term per collection level.
#[trace("TC-2391", "FR-230-AC-67")]
#[test]
fn a_reset_below_two_collections_holds_a_slot_per_level() {
    const RESET: &str =
        "post R using v on Config::ConfigVersion::attemptUpdate { self.ts[0].ys[1] = 0 ms }\n";
    let pre = |condition: &str| {
        format!("pre S using v on Config::ConfigVersion::attemptUpdate {{ {condition} }}\n{RESET}")
    };
    // Each slot keeps its own presence obligation (FR-230 "Selection").
    for (body, at) in [(RESET.to_owned(), "0"), (pre("size(self.ts) >= 1"), "1")] {
        let (unit, checked) = checked(&nested_timer_document(), &body);
        let refusals = checked.expect_err("an unproved slot is refused");
        let [refusal] = refusals.as_slice() else {
            panic!("one refusal: {refusals:?}");
        };
        assert!(
            format!("{refusal:?}").contains("nproved"),
            "unproved-presence: {refusal:?}"
        );
        let fsl_semantics::check::CheckCause::Temporal(cause) = &*refusal.cause else {
            panic!("a timed refusal: {refusal:?}");
        };
        let span = cause.span();
        assert_eq!(&unit[span.start..span.end], at, "refused at the slot {at}");
    }
    let document = nested_timer_document();
    let body = pre("size(self.ts) >= 1 and size(self.ts[0].ys) >= 2");
    let (_, checked) = checked(&document, &body);
    let checked = checked.expect("both selector presences are proved");
    let model = checked.timed_model("Config").expect("the timed model");
    let [resets] = model.resets() else {
        panic!("one reset clause")
    };
    let [reset] = resets.resets() else {
        panic!("one clock reset")
    };
    assert_eq!(reset.slots(), [0, 1], "outer then inner literal slot");
    let (_, wire) = emitted(&document, &body);
    let [reset] = timed(&wire, "clock_reset")[..] else {
        panic!("one reset");
    };
    let place = target(&wire, member(&reset["body"], "place"));
    let steps: Vec<String> = member(&place["body"], "path")["members"]
        .as_array()
        .expect("a path")
        .iter()
        .map(|step| literal(step, "kind"))
        .collect();
    assert_eq!(steps, ["field", "slot", "field", "slot"]);
    let slots = member(&reset["body"], "slots")["members"]
        .as_array()
        .expect("slots")
        .len();
    assert_eq!(slots, 2);
}

#[test]
#[trace("TC-3045", "FR-230-AC-69")]
fn selected_clock_guards_keep_each_slot_presence_proof() {
    fn literal_slot<'w>(wire: &'w Value, slot: &Value) -> &'w str {
        let literal = target(wire, slot);
        assert_eq!(literal["node_tag"], "value");
        assert_eq!(literal["semantic_form"], "literal");
        assert_eq!(literal["body"]["value_kind"], "integer");
        literal["body"]["value"].as_str().expect("an integer slot")
    }
    let document = nested_timer_document();
    let pre = |body: &str| {
        format!("pre G using v on Config::ConfigVersion::attemptUpdate {{ {body} }}\n")
    };
    for (body, expected_slots) in [
        ("size(self.ts) >= 1 and self.ts[0].x >= 1 ms", &["0"][..]),
        (
            "size(self.ts) >= 1 and size(self.ts[0].ys) >= 2 and self.ts[0].ys[1] >= 1 ms",
            &["0", "1"][..],
        ),
    ] {
        let (unit, checked) = checked(&document, &pre(body));
        let emission = emit_checked(&CheckedPackage::link(
            checked.expect("slot presence is proved"),
        ))
        .expect("the guard emits");
        let wire = wire(&emission);
        let [guard] = timed(&wire, "clock_guard")[..] else {
            panic!("one guard");
        };
        let [part] = member(&guard["body"], "parts")["members"]
            .as_array()
            .expect("guard parts")
            .as_slice()
        else {
            panic!("one guard part");
        };
        assert!(part["members"]
            .as_array()
            .unwrap()
            .iter()
            .all(|row| row["name"] != "binders"));
        let [constraint] = timed(&wire, "clock_constraint")[..] else {
            panic!("one positional constraint");
        };
        let slots = member(&constraint["body"], "slots")["members"]
            .as_array()
            .expect("literal slots");
        let actual: Vec<_> = slots
            .iter()
            .map(|slot| {
                let value = literal_slot(&wire, slot);
                assert_eq!(located(&wire, target(&wire, slot), &unit), value);
                value
            })
            .collect();
        assert_eq!(actual, expected_slots);
        read_presence_package(&document, emission.package().bytes(), &wire)
            .expect("the positional guard is strictly admitted");
    }

    let (_, invariant) = checked(
        &document,
        "time invariant B when { size(self.ts) >= 1 } { self.ts[0].x <= 9 ms }",
    );
    let emission = emit_checked(&CheckedPackage::link(
        invariant.expect("slot zero is proved"),
    ))
    .expect("the invariant emits");
    let wire = wire(&emission);
    let [invariant] = timed(&wire, "time_invariant")[..] else {
        panic!("one invariant");
    };
    assert!(invariant["body"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .all(|row| row["name"] != "binders"));
    let [bound] = member(&invariant["body"], "bounds")["members"]
        .as_array()
        .expect("the invariant bounds")
        .as_slice()
    else {
        panic!("one upper bound");
    };
    let bound = target(&wire, bound);
    assert_eq!(literal(&bound["body"], "comparison"), "le");
    let [slot] = member(&bound["body"], "slots")["members"]
        .as_array()
        .expect("the invariant slots")
        .as_slice()
    else {
        panic!("one literal slot");
    };
    assert_eq!(literal_slot(&wire, slot), "0");
    read_presence_package(&document, emission.package().bytes(), &wire)
        .expect("the positional invariant is strictly admitted");

    for (body, at) in [
        (pre("self.ts[0].x >= 1 ms"), "0"),
        (pre("size(self.ts) >= 1 and self.ts[0].ys[1] >= 1 ms"), "1"),
        (
            "time invariant B when { true } { self.ts[0].x <= 9 ms }".to_owned(),
            "0",
        ),
    ] {
        let (unit, result) = checked(&document, &body);
        let refusals = result.expect_err("an unproved selector refuses");
        let [refusal] = refusals.as_slice() else {
            panic!("one refusal: {refusals:?}");
        };
        assert_eq!(
            refusal.cause.catalog_code(),
            Some(filament_semantic_value::catalog::CatalogCode::new(
                "undefined_expression",
                "unproved-presence",
            ))
        );
        let fsl_semantics::check::CheckCause::Temporal(cause) = &*refusal.cause else {
            panic!("a timed refusal: {refusal:?}");
        };
        let span = cause.span();
        assert_eq!(&unit[span.start..span.end], at, "{body}");
    }
}

/// FR-230-AC-50, FSpec FR-342-AC-13, FR-322-AC-454: a clock-reading `pre`
/// bound to an execution point emits its guard with `operation` the no-point
/// anchor and `point_anchor` the point-qualified anchor.
#[trace("TC-2393", "FR-230-AC-50")]
#[trace("FSpec-TC-1721", "FSpec-FR-342-AC-13")]
#[trace("FSpec-TC-1722", "FSpec-FR-322-AC-454")]
#[test]
fn a_point_bound_clock_clause_names_its_point_anchor() {
    let document = document(false);
    let (emission, wire) = point_bound_emission(
        &document,
        "pre Late using v on Config::ConfigVersion::attemptUpdate { self.x >= 1 ms }\n",
        &[("Late", ExecutionPointKind::Pre)],
    );
    let [guard] = timed(&wire, "clock_guard")[..] else {
        panic!("one guard");
    };
    let operation = target(&wire, member(&guard["body"], "operation"));
    let anchor = target(&wire, member(&guard["body"], "point_anchor"));
    assert_eq!(operation["semantic_form"], "operation_anchor");
    assert_eq!(anchor["semantic_form"], "operation_anchor");
    assert_ne!(operation["node_id"], anchor["node_id"]);
    assert!(
        anchor["body"].to_string().contains("execution_point"),
        "{anchor}"
    );
    assert!(
        !operation["body"].to_string().contains("execution_point"),
        "{operation}"
    );
    // The point-bound guard reads back through I2 (FSpec FR-342-AC-13).
    read_presence_package(&document, emission.package().bytes(), &wire)
        .unwrap_or_else(|failure| panic!("the point-bound guard reads back: {failure}"));
}

/// Which execution point of `attemptUpdate` a clause is bound to.
#[derive(Clone, Copy)]
enum ExecutionPointKind {
    Pre,
    Post,
}

/// The emission and wire of the unit over `document` with `body`, each
/// clause of `points` bound to its execution point of `attemptUpdate`.
fn point_bound_emission(
    document: &[u8],
    body: &str,
    points: &[(&str, ExecutionPointKind)],
) -> (crate::emit::Emission, Value) {
    let (bounds, storage) = crate::emit::tests::execution();
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    use filament_contract_model::{AnchorName, ExecutionPoint};
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = clocked_unit(body);
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:spine-model"),
        "program.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    let raw = parsed.source().reference().clone();
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &built.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("intake admits the package");
    let operation = || AnchorName::new("attemptUpdate").unwrap().into();
    let execution_points = points
        .iter()
        .map(|(clause, kind)| {
            let point = match kind {
                ExecutionPointKind::Pre => ExecutionPoint::Pre {
                    operation: operation(),
                },
                ExecutionPointKind::Post => ExecutionPoint::Post {
                    operation: operation(),
                },
            };
            (
                (*clause).to_owned(),
                fsl_semantics::value::AcceptedPoint::new(point),
            )
        })
        .collect();
    let graph = PackageDeclarations::assemble_with_execution_points_and_cancel(
        raw,
        "pkg".to_owned(),
        built,
        models,
        Vec::new(),
        Default::default(),
        fsl_semantics::check::AssemblyRun {
            bounds: &crate::emit::tests::execution().0,
            storage: &crate::emit::tests::execution().1,
            execution_points,
        },
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("the point-bound clause checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let wire = wire(&emission);
    (emission, wire)
}

/// FSpec FR-342 "Point-bound timed clauses": a point-free and a point-bound
/// `pre` of one operation are one point-bound guard, which holds both and
/// reads back through I2 (FSpec FR-322-AC-454, FR-342-AC-13).
#[trace("TC-2393", "FR-230-AC-50")]
#[trace("FSpec-TC-1721", "FSpec-FR-342-AC-13")]
#[test]
fn a_point_free_and_a_point_bound_pre_make_one_guard() {
    let document = document(false);
    let (emission, wire) = point_bound_emission(
        &document,
        "pre Early using v on Config::ConfigVersion::attemptUpdate { self.x >= 1 ms }\n\
         pre Late using v on Config::ConfigVersion::attemptUpdate { self.x <= 9 ms }\n",
        &[("Late", ExecutionPointKind::Pre)],
    );
    let [guard] = timed(&wire, "clock_guard")[..] else {
        panic!(
            "one guard for the operation: {:?}",
            timed(&wire, "clock_guard")
        );
    };
    let anchor = target(&wire, member(&guard["body"], "point_anchor"));
    assert!(anchor["body"].to_string().contains("execution_point"));
    assert_eq!(
        timed(&wire, "clock_constraint").len(),
        2,
        "the one guard holds both clauses"
    );
    read_presence_package(&document, emission.package().bytes(), &wire)
        .unwrap_or_else(|failure| panic!("the one guard reads back: {failure}"));
}

/// FSpec FR-342: a point-free and a point-bound `post` reset of one
/// operation are point-bound resets of the one `post` anchor, which read
/// back through I2.
#[trace("TC-2393", "FR-230-AC-50")]
#[trace("FSpec-TC-1721", "FSpec-FR-342-AC-13")]
#[test]
fn a_point_free_and_a_point_bound_reset_share_one_anchor() {
    let document = document(false);
    let (emission, wire) = point_bound_emission(
        &document,
        "post Early using v on Config::ConfigVersion::attemptUpdate { self.x = 0 ms }\n\
         post Late using v on Config::ConfigVersion::attemptUpdate { self.x = 0 ms }\n",
        &[("Late", ExecutionPointKind::Post)],
    );
    let resets = timed(&wire, "clock_reset");
    assert!(!resets.is_empty());
    for reset in &resets {
        let anchor = target(&wire, member(&reset["body"], "point_anchor"));
        assert!(anchor["body"].to_string().contains("execution_point"));
    }
    read_presence_package(&document, emission.package().bytes(), &wire)
        .unwrap_or_else(|failure| panic!("the point-bound resets read back: {failure}"));
}

/// Reads `bytes`, an emitted package over `document`, through I2. A refusal
/// reads as its code and cause in the wire's spelling, then its locus.
fn read_presence_package(
    document: &[u8],
    bytes: &[u8],
    wire: &Value,
) -> Result<Arc<filament_contract_model::CheckedPackageV2>, String> {
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"]
        .as_array()
        .expect("features")
    {
        evidence.support_feature(feature.as_str().expect("a feature"));
    }
    evidence
        .insert_domain_package_document(package_identity(document), document.to_vec())
        .expect("a fresh evidence key");
    match crate::read::read_v2(bytes, library(), V2ReadLimits::fixture(), &evidence) {
        Read::Verified { admitted, .. } => Ok(admitted),
        Read::Refused(crate::read::V2ReadRefusal::Envelope { refusal, locus }) => {
            let code = serde_json::to_value(refusal.code).expect("a code");
            let cause = serde_json::to_value(refusal.cause).expect("a cause");
            Err(format!("{code} {cause} {refusal:?} {locus:?}"))
        }
        other => Err(format!("{other:?}")),
    }
}

/// The members of a clause body or guard part named `name`.
fn members_named<'v>(aggregate: &'v Value, name: &str) -> Vec<&'v Value> {
    aggregate["members"]
        .as_array()
        .expect("an aggregate")
        .iter()
        .filter(|member| member["name"] == name)
        .collect()
}

/// The node a predicate reference names, followed through an
/// `expression`/`reference` wrapper to its application.
fn predicate_operation(wire: &Value, reference: &Value) -> String {
    let node = target(wire, &reference["value"]);
    node["body"]["operation"]["identity"]
        .as_str()
        .map(str::to_owned)
        .unwrap_or_else(|| node["body"].to_string())
}

/// FR-930-AC-1 to AC-4, FSpec FR-760-AC-1 to AC-3: a quantifier that reads
/// only element presences is written in the clause predicate with its own
/// binder, beside an unquantified constraint, and its binder is never a part
/// or invariant binder.
#[trace("TC-2600", "FR-930-AC-1", "FR-930-AC-2", "FR-930-AC-3", "FR-930-AC-4")]
#[trace(
    "FSpec-TC-1830",
    "FSpec-FR-760-AC-1",
    "FSpec-FR-760-AC-2",
    "FSpec-FR-760-AC-3"
)]
#[test]
fn an_element_presence_quantifier_is_scoped_in_its_predicate() {
    let document = slot_presence_document();
    let emit = |body: &str| {
        let (unit, checked) = checked(&document, &format!("{body}\n"));
        let graph = checked.unwrap_or_else(|refusals| panic!("{body}: checks: {refusals:?}"));
        let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
        let wire = wire(&emission);
        (unit, emission, wire)
    };
    let guard = |quantifier: &str| {
        format!(
            "pre HasElement using v on Config::ConfigVersion::attemptUpdate {{ \
             self.x >= 1 ms and {quantifier}(e in self.q: present(e)) }}"
        )
    };
    for (quantifier, operation) in [
        ("forall", "filament.op.collection.forall"),
        ("exists", "filament.op.collection.exists"),
    ] {
        let (_, emission, wire) = emit(&guard(quantifier));
        let [clock_guard] = timed(&wire, "clock_guard")[..] else {
            panic!("one guard");
        };
        let parts = member(&clock_guard["body"], "parts")["members"]
            .as_array()
            .expect("parts");
        assert_eq!(
            parts.len(),
            1,
            "{quantifier}: one part, never one per size or slot"
        );
        let part = &parts[0];
        assert!(
            members_named(part, "binders").is_empty(),
            "{quantifier}: no binders"
        );
        let [predicate] = members_named(part, "predicate")[..] else {
            panic!("one predicate");
        };
        assert_eq!(predicate_operation(&wire, predicate), operation);
        assert!(
            !presence_read_bodies(&wire).is_empty(),
            "a presence_read at the binder"
        );
        read_presence_package(&document, emission.package().bytes(), &wire)
            .unwrap_or_else(|failure| panic!("{quantifier}: I2 admits: {failure}"));
    }

    let quantifier = "forall(e in self.q: present(e))";
    let (_, emission, wire) = emit(&format!(
        "time invariant HasElement when {{ {quantifier} }} {{ self.x <= 9 ms }}"
    ));
    let [invariant] = timed(&wire, "time_invariant")[..] else {
        panic!("one invariant");
    };
    assert!(members_named(&invariant["body"], "binders").is_empty());
    let [predicate] = members_named(&invariant["body"], "predicate")[..] else {
        panic!("one predicate");
    };
    assert_eq!(
        predicate_operation(&wire, predicate),
        "filament.op.collection.forall"
    );
    read_presence_package(&document, emission.package().bytes(), &wire)
        .unwrap_or_else(|failure| panic!("the invariant reads back: {failure}"));

    let (_, emission, wire) = emit(&format!("urgent HasElement when {{ {quantifier} }};"));
    let [urgency] = timed(&wire, "urgency")[..] else {
        panic!("one urgency");
    };
    assert!(members_named(&urgency["body"], "binders").is_empty());
    read_presence_package(&document, emission.package().bytes(), &wire)
        .unwrap_or_else(|failure| panic!("the urgency reads back: {failure}"));

    // FR-930-AC-3: a body that constrains its binder's clock is a quantified
    // part whose binders hold the binder (FR-230-AC-55).
    let (_, _, wire) = emit(
        "pre Shared using v on Config::ConfigVersion::attemptUpdate { \
         forall(e in self.q: present(e) implies e >= 1 ms) }",
    );
    let [shared] = timed(&wire, "clock_guard")[..] else {
        panic!("one guard");
    };
    assert!(
        member(&shared["body"], "parts")["members"]
            .as_array()
            .expect("parts")
            .iter()
            .any(|part| !members_named(part, "binders").is_empty()),
        "a constrained binder is a part binder"
    );

    // FR-930-AC-4, FSpec FR-760-AC-2: lifting the presence binder into the
    // part's binders is refused at the binder target.
    let (_, _, mut wire) = emit(&guard("forall"));
    let parameter = quantifier_parameter(&wire);
    let guard_id = timed(&wire, "clock_guard")[0]["node_id"].clone();
    let node = wire["semantic_graph"]["nodes"]
        .as_array_mut()
        .expect("nodes")
        .iter_mut()
        .find(|node| node["node_id"] == guard_id)
        .expect("the guard");
    let dependencies = node["dependencies"].as_array_mut().expect("dependencies");
    dependencies.push(parameter.clone());
    // A node's dependencies are in id order, whose first segment is its tag.
    dependencies.sort_by_key(|id| id["path"][0].as_str().map(str::to_owned));
    dependencies.dedup();
    let part = &mut node["body"]["members"]
        .as_array_mut()
        .expect("members")
        .iter_mut()
        .find(|member| member["name"] == "parts")
        .expect("parts")["value"]["members"][0];
    part["members"]
        .as_array_mut()
        .expect("part members")
        .insert(
            1,
            json!({"name": "binders", "term": "binding", "value": {"term": "aggregate",
            "members": [{"term": "reference", "target": parameter}]}}),
        );
    let bytes = crate::emit::tests::wire_bytes(&wire).expect("JSON");
    let failure = read_presence_package(&document, &bytes, &wire)
        .expect_err("a binder no constraint reads is refused");
    assert!(failure.contains("timed-node-reference"), "{failure}");
}

/// The id of the binder `parameter` the one `forall` application of `wire`
/// quantifies with: the slot term of the `presence_read` its body names.
fn quantifier_parameter(wire: &Value) -> Value {
    let named = |reference: &Value| {
        nodes(wire)
            .iter()
            .find(|node| node["node_id"] == reference["target"])
            .unwrap_or_else(|| panic!("{reference} names a node"))
    };
    let quantifier = nodes(wire)
        .iter()
        .find(|node| node["body"]["operation"]["identity"] == "filament.op.collection.forall")
        .expect("a forall application");
    let body = named(&quantifier["body"]["arguments"][1]["value"]);
    let parameter = named(&body["body"]["arguments"][2]);
    assert_eq!(parameter["semantic_form"], "parameter");
    parameter["node_id"].clone()
}

/// FR-953-AC-1, FSpec FR-772-AC-1: a presence-only quantifier ranges over
/// its collection's slot domain, the `filament.op.option.slots` node, whose
/// derived path names the clock place by an operand segment and never by an
/// embedded `node_id`; the guard, invariant and urgency share that node.
#[trace("TC-2663", "FR-953-AC-1")]
#[trace("FSpec-TC-1862", "FSpec-FR-772-AC-1")]
#[test]
fn a_presence_quantifier_is_emitted_over_its_slot_domain() {
    let document = slot_presence_document();
    let body = "pre HasElement using v on Config::ConfigVersion::attemptUpdate { \
                self.x >= 1 ms and forall(e in self.q: present(e)) }\n\
                time invariant Held when { forall(e in self.q: present(e)) } { self.x <= 9 ms }\n\
                urgent Soon when { exists(e in self.q: present(e)) };\n";
    let (_, checked) = checked(&document, body);
    let graph = checked.unwrap_or_else(|refusals| panic!("checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let wire = wire(&emission);
    let domains: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.option.slots")
        .collect();
    let [domain] = domains[..] else {
        panic!("one slot-domain node shared by the three clauses: {domains:?}");
    };
    assert_eq!(domain["semantic_form"], "presence_read", "{domain}");
    let sequence_domain = domain;
    // The wire as written: the node's own id holds operand slots, which
    // `wire` resolves to index segments.
    let at = nodes(&wire)
        .iter()
        .position(|node| node == domain)
        .expect("the domain is a node");
    let written = crate::emit::tests::raw_wire(&emission);
    let domain = &written["semantic_graph"]["nodes"][at];
    let path = domain["node_id"]["path"].as_array().expect("a path");
    assert_eq!(
        path.len(),
        7,
        "two arguments, identity, operator, result: {domain}"
    );
    assert_eq!(
        path[..2],
        [json!("expression"), json!("presence_read")],
        "{domain}"
    );
    assert!(path[2].get("operand").is_some() && path[3].get("operand").is_some());
    assert_eq!(
        path[4..6],
        [json!("filament.op.option.slots"), json!("slots")],
        "{domain}"
    );
    assert!(
        path[6].get("operand").is_some(),
        "the result type segment: {domain}"
    );
    assert!(
        domain["node_id"]["path"]
            .as_array()
            .expect("a path")
            .iter()
            .all(|segment| segment.get("package").is_none()),
        "the path holds no node_id object: {domain}"
    );
    let domain_type = &domain["semantic_type"];
    let bound_path = domain_type["path"]
        .as_array()
        .expect("bounded collection type path");
    assert!(
        bound_path.contains(&json!("collection_bounds")),
        "{domain_type}"
    );
    for bound in ["min", "0", "max", "2"] {
        assert!(bound_path.contains(&json!(bound)), "{bound}: {domain_type}");
    }
    let [place, owner] = sequence_domain["body"]["arguments"]
        .as_array()
        .expect("slot-domain arguments")
        .as_slice()
    else {
        panic!("slot-domain place and owner: {domain}");
    };
    assert_eq!(target(&wire, place)["semantic_form"], "clock_place");
    assert_eq!(target(&wire, owner)["semantic_form"], "parameter");
    let quantifier = nodes(&wire)
        .iter()
        .find(|node| node["body"]["operation"]["identity"] == "filament.op.collection.forall")
        .expect("forall");
    assert_eq!(
        quantifier["body"]["arguments"][0]["target"], sequence_domain["node_id"],
        "the slot domain is operand 0"
    );
    let binding = &quantifier["body"]["arguments"][1];
    assert_eq!(binding["term"], "binding");
    let presence = target(&wire, &binding["value"]);
    assert_eq!(presence["semantic_form"], "presence_read");
    let slot = target(&wire, &presence["body"]["arguments"][2]);
    assert_eq!(slot["semantic_form"], "parameter");
    assert_eq!(
        nodes(&wire)
            .iter()
            .find(|node| node["node_id"] == slot["semantic_type"])
            .expect("the Integer selector type")["semantic_form"],
        "integer",
        "Sequence selectors and the binder are Integer"
    );
    read_presence_package(&document, emission.package().bytes(), &wire)
        .unwrap_or_else(|failure| panic!("I2 admits the slot domain: {failure}"));
    let document = slot_presence_map_document();
    let (_, map_checked) = self::checked(
        &document,
        "pre HasElement using v on Config::ConfigVersion::attemptUpdate { \
         self.x >= 1 ms and forall(e in self.q: present(e)) }\n",
    );
    let graph = map_checked.unwrap_or_else(|refusals| panic!("Map checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the Map package emits");
    let map_wire = super::wire(&emission);
    let [domain] = nodes(&map_wire)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.option.slots")
        .collect::<Vec<_>>()[..]
    else {
        panic!("one Map slot-domain node");
    };
    let [place, owner] = domain["body"]["arguments"]
        .as_array()
        .expect("Map slot-domain arguments")
        .as_slice()
    else {
        panic!("Map slot-domain place and owner: {domain}");
    };
    assert_eq!(target(&map_wire, place)["semantic_form"], "clock_place");
    assert_eq!(target(&map_wire, owner)["semantic_form"], "parameter");
    let domain_type = &domain["semantic_type"];
    let bound_path = domain_type["path"]
        .as_array()
        .expect("bounded Map type path");
    assert!(
        bound_path.contains(&json!("collection_bounds")),
        "{domain_type}"
    );
    for bound in ["min", "0", "max", "2"] {
        assert!(bound_path.contains(&json!(bound)), "{bound}: {domain_type}");
    }
    let quantifier = nodes(&map_wire)
        .iter()
        .find(|node| node["body"]["operation"]["identity"] == "filament.op.collection.forall")
        .expect("forall");
    let binding = &quantifier["body"]["arguments"][1];
    assert_eq!(binding["term"], "binding");
    let presence = target(&map_wire, &binding["value"]);
    let binder = target(&map_wire, &presence["body"]["arguments"][2]);
    assert_eq!(
        nodes(&map_wire)
            .iter()
            .find(|node| node["node_id"] == binder["semantic_type"])
            .expect("the Text selector type")["semantic_form"],
        "text",
        "Map keys and the binder are Text"
    );
    read_presence_package(&document, emission.package().bytes(), &map_wire)
        .unwrap_or_else(|failure| panic!("I2 admits the Map slot domain: {failure}"));
}

/// FSpec FR-772-AC-2: each malformed use of the slot-domain node is refused
/// by the I2 read at its stated locus: a wrong argument count, a first
/// argument that is not a `clock_place` node, a binder not typed by the
/// slot domain, the node as a non-quantifier operand
/// (`quantifier_domain_only`), and a path that embeds a `node_id` object.
#[trace("FSpec-TC-1862", "FSpec-FR-772-AC-2", "FSpec-FR-772-AC-5")]
#[test]
fn a_malformed_slot_domain_is_refused_at_its_locus() {
    let (bounds, storage) = crate::emit::tests::execution();
    let document = slot_presence_document();
    let body = "pre HasElement using v on Config::ConfigVersion::attemptUpdate { \
                self.x >= 1 ms and size(self.q) >= 1 and forall(e in self.q: present(e)) }\n";
    let (_, checked) = checked(&document, body);
    let graph = checked.unwrap_or_else(|refusals| panic!("checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let base = wire(&emission);
    let index_of = |wire: &Value, identity: &str| {
        nodes(wire)
            .iter()
            .position(|node| node["body"]["operation"]["identity"] == identity)
            .unwrap_or_else(|| panic!("a {identity} node"))
    };
    let domain = index_of(&base, "filament.op.option.slots");
    let quantifier = index_of(&base, "filament.op.collection.forall");
    let size = index_of(&base, "filament.op.collection.size");
    let domain_id = base["semantic_graph"]["nodes"][domain]["node_id"].clone();
    assert_eq!(
        base["semantic_graph"]["nodes"][quantifier]["body"]["arguments"][0]["target"], domain_id,
        "the quantifier's operand 0 is the slot-domain node"
    );
    assert_eq!(
        base["semantic_graph"]["nodes"][size]["body"]["arguments"][0]["target"], domain_id,
        "size and the quantifier share the same slot-domain node"
    );
    read_presence_package(&document, emission.package().bytes(), &base)
        .expect("the original package with two eligible uses admits");
    let boolean = base["semantic_graph"]["nodes"][quantifier]["body"]["result_type"].clone();
    // The presence read the quantifier's body names; its slot term is the binder.
    let presence_read = nodes(&base)
        .iter()
        .position(|node| {
            node["node_id"]
                == base["semantic_graph"]["nodes"][quantifier]["body"]["arguments"][1]["value"]
                    ["target"]
        })
        .expect("the presence read the quantifier's body names");
    let refused = |mutate: &dyn Fn(&mut Value), cause: &str, locus: &str| {
        let mut wire = base.clone();
        mutate(&mut wire);
        let bytes = crate::emit::tests::wire_bytes(&wire).expect("JSON");
        let failure = read_presence_package(&document, &bytes, &wire)
            .expect_err("the malformed slot domain is refused");
        assert!(failure.contains(cause), "{cause}: {failure}");
        assert!(failure.contains(locus), "{locus}: {failure}");
    };
    let arguments = |wire: &mut Value, node: usize| -> Vec<Value> {
        wire["semantic_graph"]["nodes"][node]["body"]["arguments"]
            .as_array()
            .expect("arguments")
            .clone()
    };
    let graph = crate::wire_id::WireGraph::of_package_value(&base, &bounds, &storage)
        .expect("admitted graph");
    // The arguments and the `dependencies` that name them, in graph order:
    // the one defect of each case is the one the reader refuses.
    let set_arguments = |wire: &mut Value, node: usize, values: Vec<Value>| {
        let mut dependencies: Vec<Value> = values
            .iter()
            .filter_map(|value| value.get("target").cloned())
            .collect();
        dependencies.sort_by_key(|id| {
            graph
                .key_of_value(id, &bounds, &storage)
                .expect("known operand")
        });
        dependencies.dedup();
        wire["semantic_graph"]["nodes"][node]["dependencies"] = Value::Array(dependencies);
        wire["semantic_graph"]["nodes"][node]["body"]["arguments"] = Value::Array(values);
    };

    // An extra slot term for a collection directly under a field.
    refused(
        &|wire| {
            let mut values = arguments(wire, domain);
            values.push(values[1].clone());
            set_arguments(wire, domain, values);
        },
        "operator-ineligible",
        &format!("/semantic_graph/nodes/{domain}/body/arguments"),
    );
    // No owner term.
    refused(
        &|wire| {
            let mut values = arguments(wire, domain);
            values.remove(1);
            set_arguments(wire, domain, values);
        },
        "operator-ineligible",
        &format!("/semantic_graph/nodes/{domain}/body/arguments"),
    );
    // The admitted Boolean term cannot be the clock place's typed owner.
    refused(
        &|wire| {
            let mut values = arguments(wire, domain);
            let wrong_owner = &nodes(&base)[presence_read]["node_id"];
            values[1]["target"] = wrong_owner.clone();
            set_arguments(wire, domain, values);
        },
        "type-mismatch",
        &format!("/semantic_graph/nodes/{domain}/body/arguments/1"),
    );
    // A first argument that is a scalar_type node, not a clock_place node.
    refused(
        &|wire| {
            let mut values = arguments(wire, domain);
            values[0]["target"] = boolean.clone();
            set_arguments(wire, domain, values);
        },
        "operator-ineligible",
        &format!("/semantic_graph/nodes/{domain}/body/arguments/0"),
    );
    // A binder whose name no in-scope parameter carries, so the binder is not
    // typed by the slot domain: the quantifier's binder rule fires, at its
    // own operand 1 (FSpec FR-772-AC-2 "with the binder typed Boolean" is the
    // same join: a binder type the slot domain does not give).
    refused(
        &|wire| {
            wire["semantic_graph"]["nodes"][quantifier]["body"]["arguments"][1]["name"] =
                json!("unbound");
        },
        "type-mismatch",
        &format!("/semantic_graph/nodes/{quantifier}/body/arguments/1"),
    );
    // The slot domain as a quantifier's operand 1: quantifier_domain_only
    // admits it only as operand 0.
    refused(
        &|wire| {
            let values = vec![arguments(wire, quantifier)[0].clone(); 2];
            set_arguments(wire, quantifier, values);
        },
        "operator-ineligible",
        &format!("/semantic_graph/nodes/{quantifier}/body/arguments/1"),
    );
    // The slot domain as operand 0 of `count` (FSpec FR-772-AC-5): its
    // separate size consumer remains eligible. The
    // quantifier node is rebuilt as the `count` application the checker
    // lowers (`collection` operator, a `type_argument` member, a Boolean
    // result, and the `count` identity path), so the reader reaches the
    // domain check.
    refused(
        &|wire| {
            // The clock guard reads the node as its Boolean predicate, so the
            // rebuilt node keeps the quantifier's Boolean type and the `count`
            // member names it; the domain check precedes the result-type check.
            let boolean_type = boolean.clone();
            let old = wire["semantic_graph"]["nodes"][quantifier]["node_id"].clone();
            let mut renamed = old.clone();
            for segment in renamed["path"].as_array_mut().expect("a path") {
                match segment.as_str() {
                    Some("quantify") => *segment = json!("collection"),
                    Some("filament.op.collection.forall") => {
                        *segment = json!("filament.op.collection.count");
                    }
                    _ => {}
                }
            }
            let node = &mut wire["semantic_graph"]["nodes"][quantifier];
            node["body"]["operator"] = json!("collection");
            node["body"]["operation"]["identity"] = json!("filament.op.collection.count");
            node["body"]["operation"]["member"] =
                json!({"declaration": boolean_type.clone(), "kind": "type_argument"});
            node["body"]["result_type"] = boolean_type.clone();
            node["semantic_form"] = json!("collection");
            node["semantic_type"] = boolean_type;
            let text = wire
                .to_string()
                .replace(&old.to_string(), &renamed.to_string());
            *wire = serde_json::from_str(&text).expect("JSON");
            let node = &wire["semantic_graph"]["nodes"][quantifier];
            // The dependencies are now exactly what the node names: its operands,
            // the binding's value, and the Boolean type.
            let mut named = vec![node["body"]["operation"]["member"]["declaration"].clone()];
            for argument in node["body"]["arguments"].as_array().expect("arguments") {
                named.push(if argument["term"] == "binding" {
                    argument["value"]["target"].clone()
                } else {
                    argument["target"].clone()
                });
            }
            let mut named: Vec<(usize, Value)> = named
                .into_iter()
                .filter_map(|id| {
                    nodes(wire)
                        .iter()
                        .position(|candidate| candidate["node_id"] == id)
                        .map(|at| (at, id))
                })
                .collect();
            // The `dependencies` are the structural-id-ascending join: names rank
            // before indices, operand slots and nested keys.
            let rank = |segment: &Value| match segment {
                Value::String(_) => 0,
                Value::Number(_) => 1,
                _ => 2,
            };
            let order = |left: &Value, right: &Value| {
                let (left, right) = (
                    left["path"].as_array().unwrap(),
                    right["path"].as_array().unwrap(),
                );
                left.iter()
                    .zip(right)
                    .map(|(a, b)| {
                        rank(a).cmp(&rank(b)).then_with(|| match (a, b) {
                            (Value::String(a), Value::String(b)) => a.cmp(b),
                            (Value::Number(a), Value::Number(b)) => a.as_u64().cmp(&b.as_u64()),
                            (a, b) => a.to_string().cmp(&b.to_string()),
                        })
                    })
                    .find(|ordering| ordering.is_ne())
                    .unwrap_or(left.len().cmp(&right.len()))
            };
            named.sort_by(|(_, a), (_, b)| order(a, b));
            named.dedup_by_key(|(at, _)| *at);
            wire["semantic_graph"]["nodes"][quantifier]["dependencies"] =
                Value::Array(named.into_iter().map(|(_, id)| id).collect());
        },
        "operator-ineligible",
        &format!("/semantic_graph/nodes/{quantifier}/body/arguments/0"),
    );
    // A path that embeds the clock_place node_id object.
    refused(
        &|wire| {
            let place =
                wire["semantic_graph"]["nodes"][domain]["body"]["arguments"][0]["target"].clone();
            wire["semantic_graph"]["nodes"][domain]["node_id"]["path"][2] = place;
        },
        "malformed_wire",
        &format!("/semantic_graph/nodes/{domain}/node_id/path/2"),
    );
}

#[trace("FSpec-FR-825-AC-3", "FSpec-FR-825-AC-10")]
#[test]
fn a_clock_reference_claim_retains_its_original_contract_after_timed_rekey() {
    let document = clocked_document_with(false);
    let packages =
        crate::emit::tests::model_input([document.as_slice()]).expect("the original model input");
    let unit = clocked_unit(
        "invariant Stored using v on Config::ConfigVersion at current { ref(self.x) = ref(self.x) }",
    );
    let checked = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the actual Clock source assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the actual source checks: {refusals:?}"));
    let clause = checked
        .checked()
        .state_clause("Stored")
        .expect("original source clause");
    let (claim, original) = checked
        .requirements()
        .iter()
        .find(|(claim, _)| claim.node() == clause.identity() && claim.origin() == clause.claim())
        .expect("the original checked claim requirement");
    let references = checked
        .item_operation_contract_references(claim)
        .expect("the source requirement exists")
        .expect("its original model references resolve");
    let original_bound = original.result_bound().node();
    let invariant = original.requirements().invariant_clause();
    let original_occurrence = checked_occurrence(claim.origin()).expect("the original occurrence");
    let package = CheckedPackage::link(checked);
    let read = crate::read_evaluation_package(
        &package,
        library(),
        &packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .unwrap_or_else(|refusal| panic!("the entire original emission strictly admits: {refusal:?}"));
    assert!(read.emission().omitted().is_empty());
    let (bounds, storage) = crate::emit::tests::execution();
    let wire_graph = crate::wire_id::WireGraph::read_package_bytes_with_identity_bounds(
        read.emission().package().bytes(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &bounds,
        &storage,
    )
    .expect("the actual emitted identity graph");
    let named = read
        .admitted()
        .claim_names()
        .expect("actual declaration naming rows")
        .iter()
        .filter(|row| row.name.as_ref() == "Stored" && row.occurrence == original_occurrence)
        .collect::<Vec<_>>();
    let [named] = named.as_slice() else {
        panic!("one actual Stored claim declaration: {named:?}");
    };
    let claim_node = read
        .admitted()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == named.declaration)
        .expect("the named declaration is actually emitted");
    assert_eq!(claim_node.node_tag.as_ref(), "state");
    assert_eq!(claim_node.semantic_form.as_ref(), "state_clause");
    let records = read
        .admitted()
        .requirement_items()
        .iter()
        .filter(|row| row.claim == named.declaration && row.occurrence == original_occurrence)
        .filter_map(|row| match &row.record {
            Some(filament_contract_model::RequirementRecord::OperationContract(record)) => {
                Some((row, record))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let [(row, record)] = records.as_slice() else {
        panic!("one original invariant requirement: {records:?}");
    };
    assert_eq!(row.occurrence, original_occurrence);
    assert_eq!(record.invariant, invariant);
    assert_eq!(
        wire_graph
            .key(&record.result_bound, &bounds, &storage)
            .unwrap(),
        original_bound
    );
    assert_eq!(
        record
            .operation
            .as_ref()
            .map(|node| wire_graph.key(node, &bounds, &storage).unwrap()),
        references.operation
    );
    assert_eq!(
        record
            .model_objects
            .iter()
            .map(|node| wire_graph.key(node, &bounds, &storage).unwrap())
            .collect::<Vec<_>>(),
        references.model_objects
    );
    assert_eq!(
        record
            .populations
            .iter()
            .map(|population| (
                wire_graph
                    .key(&population.member_type, &bounds, &storage)
                    .unwrap(),
                population.ordinal,
                population.maximum,
            ))
            .collect::<Vec<_>>(),
        references
            .populations
            .iter()
            .map(|population| (
                population.member_type.clone(),
                u64::try_from(population.ordinal).unwrap(),
                population.maximum,
            ))
            .collect::<Vec<_>>()
    );
}

#[trace("FSpec-FR-322-AC-267", "FSpec-FR-825-AC-3", "FSpec-FR-825-AC-10")]
#[test]
fn a_mixed_presence_and_data_postcondition_keeps_its_original_clause_node() {
    let document = dropping_document();
    let packages =
        crate::emit::tests::model_input([document.as_slice()]).expect("the original model input");
    let unit = clocked_unit(
        "post Mixed using v on Config::ConfigVersion::attemptUpdate { present(self.v) and self.versionNumber >= 0 }",
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the mixed clause assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the mixed clause checks: {refusals:?}"));
    let original = graph
        .checked()
        .state_clause("Mixed")
        .expect("the original mixed clause");
    assert!(graph.state_clause_has_package_node(original));
    let occurrence = checked_occurrence(original.claim()).expect("original occurrence");
    let package = CheckedPackage::link(graph);
    let read = crate::read_evaluation_package(
        &package,
        library(),
        &packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .unwrap_or_else(|refusal| panic!("the complete mixed package strictly admits: {refusal:?}"));
    assert!(read.emission().omitted().is_empty());
    let names = read.admitted().claim_names().expect("actual naming rows");
    let named = names
        .iter()
        .filter(|row| row.name.as_ref() == "Mixed" && row.occurrence == occurrence)
        .collect::<Vec<_>>();
    let [named] = named.as_slice() else {
        panic!("one original mixed declaration: {named:?}");
    };
    let node = read
        .admitted()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == named.declaration)
        .expect("the declaration is really emitted");
    assert_eq!(node.node_tag.as_ref(), "state");
    assert_eq!(node.semantic_form.as_ref(), "state_clause");
    let rows = read
        .admitted()
        .requirement_items()
        .iter()
        .filter(|row| row.claim == named.declaration && row.occurrence == occurrence)
        .collect::<Vec<_>>();
    let [row] = rows.as_slice() else {
        panic!("one original mixed contract: {rows:?}");
    };
    assert!(matches!(
        row.record,
        Some(filament_contract_model::RequirementRecord::OperationContract(_))
    ));
}
