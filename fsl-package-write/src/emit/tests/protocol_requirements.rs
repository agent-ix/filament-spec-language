// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-383-AC-2, AC-13: a protocol's requirements set names the emitted
//! temporal clause nodes, deduplicated and sorted by canonical node identity.

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_semantics::check::CheckCause;

use super::owner_model::verdict;
use super::protocol_graph::{flow_over, model};
use super::protocol_reference::{clause_argument, node_by_id, node_of};
use super::reachability::{lower_with, Lowered};
use super::*;

pub(super) mod fixture_w;

const PROFILES: &str = "profile p = \"filament.protocol.finite-global/v1\";\n\
                     profile t = \"filament.temporal.infinite-trace/v1\";\n";

/// Compare the pre-emission projection with the admitted byte-reader view,
/// each read-back id resolved through the emitted graph to its structural
/// form, and return the rows in that form, comparable across documents.
fn activation_rows(
    lowered: &Lowered,
) -> Vec<filament_contract_model::CheckedProtocolActivationRow> {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_contract_model::{CheckedProtocolActivation, CheckedProtocolActivationRow};
    let graph = crate::wire_id::WireGraph::of_package_value(&lowered.wire, &bounds, &storage)
        .expect("the emitted graph");
    let structural = |id: &CheckedNodeId| {
        crate::wire_id::structural_id(&graph.key(id, &bounds, &storage).expect("an emitted node"))
    };
    let read_back: Vec<CheckedProtocolActivationRow> = lowered
        .ir
        .as_ref()
        .expect("the admitted checked package")
        .protocol_activation_relation()
        .iter()
        .map(|row| CheckedProtocolActivationRow {
            clause: structural(&row.clause),
            activation: match &row.activation {
                CheckedProtocolActivation::Origin => CheckedProtocolActivation::Origin,
                CheckedProtocolActivation::Each { trigger } => CheckedProtocolActivation::Each {
                    trigger: structural(trigger),
                },
            },
            required_temporal: structural(&row.required_temporal),
        })
        .collect();
    assert_eq!(
        lowered.activation_rows, read_back,
        "in-process/read-back parity: {}",
        lowered.text
    );
    read_back
}

/// The structural id of the node the wire id `id` names in `wire`'s graph.
fn structural(wire: &Value, id: &Value) -> CheckedNodeId {
    let (bounds, storage) = crate::emit::tests::execution();
    let key = crate::wire_id::WireGraph::of_package_value(wire, &bounds, &storage)
        .expect("the emitted graph")
        .key_of_value(id, &bounds, &storage)
        .expect("an id of the emitted graph");
    crate::wire_id::structural_id(&key)
}

#[trace(
    "FR-383-AC-2",
    "FR-383-AC-13",
    "TC-1061",
    "TC-1062",
    "TC-1194",
    "FR-449-AC-2",
    "FR-054-AC-2",
    "FR-054-AC-4",
    "FR-513-AC-11"
)]
#[test]
fn protocol_requirements_reference_deduplicated_temporal_clause_nodes() {
    let temporal = "temporal Due using t over (c: M::Order) clock \"model-steps\" \
                    on origin { always true }";
    let protocol = flow_over(
        "M::Order",
        "on origin",
        "role Buyer on M::Order;\nrequires temporal Due;\nrequires temporal Due;",
    );
    let unit = format!("{temporal}\n{protocol}");
    let lowered = lower_with(model(), PROFILES, &unit);
    assert!(
        lowered.verified,
        "requirements package should emit and read back: {}",
        lowered.text
    );

    let clause = node_of(&lowered.wire, "protocol", "protocol_clause");
    let requirements = clause_argument(clause, "requirements");
    assert_eq!(requirements["members"].as_array().unwrap().len(), 1);
    let target = node_by_id(&lowered.wire, &requirements["members"][0]["target"]);
    assert_eq!(target["node_tag"], "temporal");
    assert_eq!(target["semantic_form"], "temporal_clause");
    assert!(clause["dependencies"]
        .as_array()
        .unwrap()
        .contains(&target["node_id"]));
    let rows = activation_rows(&lowered);
    assert_eq!(rows.len(), 1);
    assert_eq!(
        rows[0].clause,
        structural(&lowered.wire, &clause["node_id"])
    );
    assert_eq!(
        rows[0].required_temporal,
        structural(&lowered.wire, &target["node_id"])
    );
    assert_eq!(
        rows[0].activation,
        filament_contract_model::CheckedProtocolActivation::Origin
    );
    let single = lower_with(
        model(),
        PROFILES,
        &unit.replace(
            "requires temporal Due;\nrequires temporal Due;",
            "requires temporal Due;",
        ),
    );
    assert!(single.verified, "{}", single.text);
    assert_eq!(rows, activation_rows(&single));
}

fn protocol_clause_index(wire: &Value) -> usize {
    wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .position(|node| node["semantic_form"] == "protocol_clause")
        .expect("one protocol clause")
}

/// The reader's verdict on `valid` after `edit` to its clause node, with the
/// clause's structural node key retained, so the refusal is the reader's
/// rule on the edited content.
fn clause_edit_verdict(valid: &Lowered, edit: impl FnOnce(&mut Value)) -> String {
    let mut wire = valid.wire.clone();
    let index = protocol_clause_index(&wire);
    edit(&mut wire["semantic_graph"]["nodes"][index]);
    verdict(valid, &wire)
}

fn requirements_members(clause: &mut Value) -> &mut Vec<Value> {
    clause["body"]["arguments"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|argument| argument["name"] == "requirements")
        .unwrap()["value"]["members"]
        .as_array_mut()
        .unwrap()
}

fn sort_dependencies(graph: &crate::wire_id::WireGraph, clause: &mut Value) {
    let (bounds, storage) = crate::emit::tests::execution();
    clause["dependencies"]
        .as_array_mut()
        .unwrap()
        .sort_by_key(|value| graph.key_of_value(value, &bounds, &storage).unwrap());
}

/// FR-383-AC-2, AC-13: each mutated clause is refused by the reader's own
/// requirements-set rule; the unmutated wire is admitted.
#[trace("FR-383-AC-2", "FR-383-AC-13", "TC-1062")]
#[test]
fn requirement_wire_mutations_refuse() {
    let (bounds, storage) = crate::emit::tests::execution();
    let declarations = "temporal Due using t over (c: M::Order) clock \"model-steps\" \
                        on origin { always true }\n\
                        temporal Later using t over (c: M::Order) clock \"model-steps\" \
                        on origin { always eventually true }";
    let protocol = flow_over(
        "M::Order",
        "on origin",
        "role Buyer on M::Order;\nrequires temporal Due;\nrequires temporal Later;",
    );
    let valid = lower_with(model(), PROFILES, &format!("{declarations}\n{protocol}"));
    assert!(valid.verified, "{}", valid.text);
    let clause_index = protocol_clause_index(&valid.wire);
    let clause = &valid.wire["semantic_graph"]["nodes"][clause_index];
    let requirements = clause_argument(clause, "requirements");
    assert_eq!(requirements["members"].as_array().unwrap().len(), 2);
    let original_target = requirements["members"][0]["target"].clone();

    assert_eq!(clause_edit_verdict(&valid, |_| {}), "admitted");

    let noncanonical = clause_edit_verdict(&valid, |clause| {
        requirements_members(clause).swap(0, 1);
    });
    let missing_dependency = clause_edit_verdict(&valid, |clause| {
        clause["dependencies"]
            .as_array_mut()
            .unwrap()
            .retain(|dependency| dependency != &original_target);
    });
    let non_temporal = valid.wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|node| {
            node["semantic_form"] != "temporal_clause"
                && node["node_id"] != clause["node_id"]
                && !clause["dependencies"]
                    .as_array()
                    .unwrap()
                    .contains(&node["node_id"])
        })
        .expect("a non-temporal node")["node_id"]
        .clone();
    let graph =
        crate::wire_id::WireGraph::of_package_value(&valid.wire, &bounds, &storage).unwrap();
    let retarget = |replacement: Value| {
        let original = original_target.clone();
        let graph = graph.clone();
        move |clause: &mut Value| {
            requirements_members(clause)[0]["target"] = replacement.clone();
            let dependencies = clause["dependencies"].as_array_mut().unwrap();
            dependencies.retain(|dependency| dependency != &original);
            dependencies.push(replacement);
            sort_dependencies(&graph, clause);
        }
    };
    let wrong_form = clause_edit_verdict(&valid, retarget(non_temporal));
    let mut unknown = original_target.clone();
    unknown["path"] = json!(["absent"]);
    let unknown_key = clause_edit_verdict(&valid, retarget(unknown));

    let clause_path = format!("/semantic_graph/nodes/{clause_index}");
    let member_target = format!("{clause_path}/body/arguments/7/value/members/0/target");
    // A set out of canonical order, and a clause that drops the dependency
    // its body names, are the reader's graph rules on the clause node.
    assert_eq!(
        noncanonical,
        format!("InvalidSemanticGraph at {clause_path} (None)")
    );
    assert_eq!(
        missing_dependency,
        format!("InvalidSemanticGraph at {clause_path}/dependencies (None)")
    );
    // The requirements member must be a temporal clause node of the graph:
    // a node of another form is a malformed declaration at the member, and
    // a key no node carries is a missing name at the member.
    assert_eq!(
        wrong_form,
        format!("InvalidModelBinding at {member_target} (Some(MalformedDeclaration))")
    );
    assert_eq!(
        unknown_key,
        format!("MissingDeclaration at {member_target} (Some(MissingName))")
    );
}

#[trace(
    "FR-383-AC-13",
    "TC-1062",
    "TC-1194",
    "FR-449-AC-3",
    "FR-054-AC-2",
    "FR-054-AC-4",
    "FR-513-AC-11"
)]
#[test]
fn requirement_order_does_not_change_the_emitted_set() {
    let (bounds, storage) = crate::emit::tests::execution();
    let declarations = "temporal Due using t over (c: M::Order) clock \"model-steps\" \
                        on origin { always true }\n\
                        temporal Later using t over (c: M::Order) clock \"model-steps\" \
                        on origin { always eventually true }";
    let protocol = |requirements: &str| {
        flow_over(
            "M::Order",
            "on origin",
            &format!("role Buyer on M::Order;\n{requirements}"),
        )
    };
    let compile = |requirements: &str| {
        lower_with(
            model(),
            PROFILES,
            &format!("{declarations}\n{}", protocol(requirements)),
        )
    };
    let first = compile("requires temporal Due;\nrequires temporal Later;");
    let second = compile("requires temporal Later;\nrequires temporal Due;");
    assert!(first.verified, "{}", first.text);
    assert!(second.verified, "{}", second.text);
    let clause = node_of(&first.wire, "protocol", "protocol_clause");
    let requirements = clause_argument(clause, "requirements")["members"]
        .as_array()
        .unwrap();
    let graph =
        crate::wire_id::WireGraph::of_package_value(&first.wire, &bounds, &storage).unwrap();
    let keys: Vec<_> = requirements
        .iter()
        .map(|reference| {
            graph
                .key_of_value(&reference["target"], &bounds, &storage)
                .unwrap()
        })
        .collect();
    assert_eq!(requirements.len(), 2);
    // The expected order comes from the wire's own temporal nodes, sorted
    // here, not from the order lowering or the source wrote them in.
    let mut temporal_keys: Vec<NodeKey> = first.wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| node["semantic_form"] == "temporal_clause")
        .map(|node| {
            graph
                .key_of_value(&node["node_id"], &bounds, &storage)
                .unwrap()
        })
        .collect();
    temporal_keys.sort_unstable();
    assert_eq!(temporal_keys.len(), 2);
    assert_eq!(keys, temporal_keys);
    let second_clause = node_of(&second.wire, "protocol", "protocol_clause");
    assert_eq!(
        clause_argument(second_clause, "requirements"),
        clause_argument(clause, "requirements"),
        "the reversed source order emits the same set"
    );
    for requirement in requirements {
        let target = node_by_id(&first.wire, &requirement["target"]);
        assert!(clause["dependencies"]
            .as_array()
            .unwrap()
            .contains(&target["node_id"]));
    }
    let rows = activation_rows(&first);
    assert_eq!(rows, activation_rows(&second));
    assert_eq!(rows.len(), 2);
    assert_eq!(
        keys.iter().map(checked_node_id_of).collect::<Vec<_>>(),
        rows.iter()
            .map(|row| row.required_temporal.clone())
            .collect::<Vec<_>>()
    );
    assert!(rows
        .windows(2)
        .all(|pair| pair[0].required_temporal < pair[1].required_temporal));
    // A row names the clause by its structural id; the wire writes the owner
    // operand in the clause path as a graph index.
    let clause_id = checked_node_id_of(
        &graph
            .key_of_value(&clause["node_id"], &bounds, &storage)
            .unwrap(),
    );
    for row in rows {
        assert_eq!(row.clause, clause_id);
        assert_eq!(
            row.activation,
            filament_contract_model::CheckedProtocolActivation::Origin
        );
    }
}

/// FR-093: a function that reads a protocol clause is keyed after the
/// temporal clause required by that protocol, and the clause node carries
/// that required temporal node as a dependency.
#[trace("FR-093-AC-4", "FR-218-AC-16", "FR-383-AC-13", "TC-1062")]
#[test]
fn a_function_can_reference_a_protocol_with_a_temporal_requirement() {
    let unit = format!(
        "function refers using v(): Boolean pure {{ protocol Flow }}\n\
         temporal Due using t over (c: M::Order) clock \"model-steps\" \
         on origin {{ always true }}\n\
         {}",
        flow_over(
            "M::Order",
            "on origin",
            "role Buyer on M::Order;\nrequires temporal Due;",
        )
    );
    let lowered = lower_with(model(), PROFILES, &unit);
    assert!(lowered.verified, "{}", lowered.text);

    let clause = node_of(&lowered.wire, "protocol", "protocol_clause");
    let due = node_of(&lowered.wire, "temporal", "temporal_clause");
    assert!(clause["dependencies"]
        .as_array()
        .unwrap()
        .contains(&due["node_id"]));

    let reference = node_of(&lowered.wire, "protocol", "protocol_reference");
    assert_eq!(reference["dependencies"], json!([clause["node_id"]]));
}

/// FR-218-AC-17, FR-383-AC-13: an unrequired temporal clause contributes no
/// activation relation dependency, while adding it to the requirement set
/// changes the protocol clause identity.
#[trace(
    "FR-218-AC-17",
    "FR-383-AC-13",
    "TC-1062",
    "TC-1194",
    "FR-449-AC-2",
    "FR-054-AC-2",
    "FR-513-AC-11"
)]
#[test]
fn a_protocol_requirement_changes_the_clause_key_and_empty_set_has_no_row() {
    let temporal = "temporal Due using t over (c: M::Order) clock \"model-steps\" \
                    on origin { always true }";
    let protocol = |members: &str| {
        flow_over(
            "M::Order",
            "on origin",
            &format!("role Buyer on M::Order;\n{members}"),
        )
    };
    let compile = |members: &str| {
        lower_with(
            model(),
            PROFILES,
            &format!("{temporal}\n{}", protocol(members)),
        )
    };
    let empty = compile("");
    let required = compile("requires temporal Due;");
    assert!(empty.verified, "{}", empty.text);
    assert!(required.verified, "{}", required.text);

    let empty_clause = node_of(&empty.wire, "protocol", "protocol_clause");
    let required_clause = node_of(&required.wire, "protocol", "protocol_clause");
    assert_eq!(
        clause_argument(empty_clause, "requirements")["members"],
        json!([])
    );
    assert!(activation_rows(&empty).is_empty());
    assert_eq!(activation_rows(&required).len(), 1);
    assert!(!empty_clause["dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .any(|key| { node_by_id(&empty.wire, key)["semantic_form"] == "temporal_clause" }));
    assert_ne!(empty_clause["body"], required_clause["body"]);
}

/// FR-464-AC-13: the activation relation binds a required temporal clause to
/// the clause's exact `each` trigger node.
#[trace(
    "FSpec-FR-464-AC-13",
    "FSpec-TC-946",
    "TC-1194",
    "FR-449-AC-1",
    "FR-054-AC-4",
    "FR-513-AC-11"
)]
#[test]
fn a_required_clause_relation_carries_the_each_trigger() {
    let unit = format!(
        "temporal Due using t over (c: M::Order) clock \"model-steps\" \
         on origin {{ always true }}\n\
         {}",
        flow_over(
            "M::Order",
            "on each (opened: M::Order)",
            "role Buyer on M::Order;\nrequires temporal Due;",
        )
    );
    let lowered = lower_with(model(), PROFILES, &unit);
    assert!(lowered.verified, "{}", lowered.text);
    let clause = node_of(&lowered.wire, "protocol", "protocol_clause");
    let activation = clause_argument(clause, "activation");
    let trigger = activation["members"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["name"] == "trigger")
        .map(|member| &member["value"]["target"])
        .unwrap();
    let rows = activation_rows(&lowered);
    assert_eq!(rows.len(), 1);
    let filament_contract_model::CheckedProtocolActivation::Each {
        trigger: row_trigger,
    } = &rows[0].activation
    else {
        panic!("an each activation row: {:?}", rows[0]);
    };
    assert_eq!(*row_trigger, structural(&lowered.wire, trigger));
    assert_eq!(
        rows[0].clause,
        structural(&lowered.wire, &clause["node_id"])
    );
    let temporal = node_of(&lowered.wire, "temporal", "temporal_clause");
    assert_eq!(
        rows[0].required_temporal,
        structural(&lowered.wire, &temporal["node_id"])
    );
}

/// A different clock and a shared clock both leave unrequired clauses out
/// of the relation; source trivia and another compilation preserve its keys.
#[trace(
    "TC-1194",
    "FR-449-AC-3",
    "FR-449-AC-4",
    "FR-054-AC-2",
    "FR-054-AC-4",
    "FR-513-AC-11"
)]
#[test]
fn activation_rows_ignore_unrequired_temporals_and_source_trivia() {
    let temporal = "temporal Due using t over (c: M::Order) clock \"model-steps\" \
                    on origin { always true }";
    let protocol = flow_over(
        "M::Order",
        "on each (opened: M::Order)",
        "role Buyer on M::Order;\nrequires temporal Due;",
    );
    let unit = format!("{temporal}\n{protocol}");
    let original = lower_with(model(), PROFILES, &unit);
    assert!(original.verified, "{}", original.text);
    let expected = activation_rows(&original);
    assert_eq!(expected.len(), 1);
    for variant in [
        unit.clone(),
        unit.replace(
            "requires temporal Due;",
            "requires temporal Due;\nrequires temporal Due;",
        ),
        format!(
            "// the same protocol, with source trivia\n{}",
            unit.replace(';', ";\n\n")
        ),
        format!(
            "temporal RefundBounded using t over (c: M::Order) clock \"model-steps\" \
                 on origin {{ eventually false }}\n{unit}"
        ),
        format!(
            "temporal PaidBounded using t over (c: M::Order) clock \"model-steps\" \
                 on origin {{ eventually false }}\n{unit}"
        ),
    ] {
        let lowered = lower_with(model(), PROFILES, &variant);
        assert!(lowered.verified, "{}", lowered.text);
        assert_eq!(activation_rows(&lowered), expected, "{}", lowered.text);
    }
}

/// A missing required temporal is rejected during checking, before a
/// checked package can be linked or emitted.
#[trace("TC-1194", "FR-449-AC-6", "FR-054-AC-2", "FR-513-AC-11")]
#[test]
fn a_missing_required_temporal_refuses_at_its_authored_name() {
    let unit = flow_over(
        "M::Order",
        "on each (opened: M::Order)",
        "role Buyer on M::Order;\nrequires temporal Missing;",
    );
    let refusals = refusals_of(PROFILES, &unit);
    let [refusal] = refusals.as_slice() else {
        panic!("one missing requirement refusal: {refusals:?}");
    };
    assert_eq!(
        refusal.cause.code(),
        fsl_foundation::Code::MissingDeclaration
    );
    assert_eq!(refusal.cause.cause(), Some("missing-name"));
    let CheckCause::ProtocolAnchor(cause) = &*refusal.cause else {
        panic!("a located protocol requirement refusal: {refusal:?}");
    };
    let fsl_semantics::check::ProtocolAnchorCause::MissingRequirement { name, span } =
        cause.as_ref()
    else {
        panic!("a missing required temporal: {cause:?}");
    };
    assert_eq!(name, "Missing");
    // The checking fixture prefixes this exact header to the authored unit.
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n{PROFILES}\
         model M = \"acme/orders\";\n{unit}\n"
    );
    assert_eq!(&text[span.start..span.end], "Missing");
}

/// FR-513-AC-11 / TC-1308 row 21: a protocol whose `each` clause requires two
/// temporals derives one activation row per requirement, in temporal-key
/// order, that the I2 reader returns unchanged; the package has no member a
/// caller could supply rows through; and each defective trigger, requirement
/// or activation kind, and each incompatible envelope version, is refused at
/// read-back before a view exists.
#[trace(
    "TC-1194",
    "TC-1308",
    "FR-449-AC-5",
    "FR-054-AC-2",
    "FR-054-AC-3",
    "FR-513-AC-11"
)]
#[test]
fn activation_relation_is_derived_and_each_invalid_node_or_envelope_refuses_at_read_back() {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_contract_model::CheckedProtocolActivation;

    let unit = format!(
        "temporal Due using t over (c: M::Order) clock \"model-steps\" \
         on origin {{ always true }}\n\
         temporal Later using t over (c: M::Order) clock \"model-steps\" \
         on origin {{ always eventually true }}\n{}",
        flow_over(
            "M::Order",
            "on each (opened: M::Order)",
            "role Buyer on M::Order;\nrequires temporal Due;\nrequires temporal Later;",
        )
    );
    let valid = lower_with(model(), PROFILES, &unit);
    assert!(valid.verified, "{}", valid.text);
    assert_eq!(clause_edit_verdict(&valid, |_| {}), "admitted");

    let index = protocol_clause_index(&valid.wire);
    let clause = valid.wire["semantic_graph"]["nodes"][index].clone();
    let trigger_pointer = "/body/arguments/1/value/members/1/value/target";
    let kind_pointer = "/body/arguments/1/value/members/0/value/value";
    let first_pointer = "/body/arguments/7/value/members/0/target";
    let second_pointer = "/body/arguments/7/value/members/1/target";
    let trigger = clause.pointer(trigger_pointer).expect("trigger").clone();
    let first = clause
        .pointer(first_pointer)
        .expect("first requirement")
        .clone();
    let second = clause
        .pointer(second_pointer)
        .expect("second requirement")
        .clone();

    let rows = activation_rows(&valid);
    assert_eq!(rows.len(), 2, "one row per requirement");
    let clause_id = structural(&valid.wire, &clause["node_id"]);
    let trigger_id = structural(&valid.wire, &trigger);
    for row in &rows {
        assert_eq!(row.clause, clause_id);
        assert_eq!(
            row.activation,
            CheckedProtocolActivation::Each {
                trigger: trigger_id.clone()
            }
        );
    }
    assert_eq!(rows[0].required_temporal, structural(&valid.wire, &first));
    assert_eq!(rows[1].required_temporal, structural(&valid.wire, &second));
    assert_ne!(rows[0].required_temporal, rows[1].required_temporal);

    // No member of the package carries activation rows to supply, reorder or
    // replace: the relation is derived from the clause node alone.
    for scope in [&valid.wire, &valid.wire["lock"]] {
        assert!(
            scope
                .as_object()
                .expect("an object")
                .keys()
                .all(|key| !key.contains("activation")),
            "{:?}",
            scope
                .as_object()
                .map(|object| object.keys().collect::<Vec<_>>())
        );
    }

    let graph =
        crate::wire_id::WireGraph::of_package_value(&valid.wire, &bounds, &storage).unwrap();
    let foreign = valid.wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|node| node["semantic_form"] == "object_type")
        .expect("a node of the domain package")["node_id"]
        .clone();
    let retarget = |pointer: &'static str, original: &Value, replacement: &Value| {
        let graph = graph.clone();
        let original = original.clone();
        let replacement = replacement.clone();
        move |clause: &mut Value| {
            *clause.pointer_mut(pointer).unwrap() = replacement.clone();
            let dependencies = clause["dependencies"].as_array_mut().unwrap();
            dependencies.retain(|dependency| dependency != &original);
            if !dependencies.contains(&replacement) {
                dependencies.push(replacement.clone());
            }
            sort_dependencies(&graph, clause);
        }
    };
    let clause_path = format!("/semantic_graph/nodes/{index}");
    let malformed = |pointer: &str| {
        format!("InvalidModelBinding at {clause_path}{pointer} (Some(MalformedDeclaration))")
    };

    // A trigger that is another temporal clause, or a node of another package.
    assert_eq!(
        clause_edit_verdict(&valid, retarget(trigger_pointer, &trigger, &first)),
        malformed(trigger_pointer)
    );
    assert_eq!(
        clause_edit_verdict(&valid, retarget(trigger_pointer, &trigger, &foreign)),
        malformed(trigger_pointer)
    );
    // A requirement that is a node of another package.
    assert_eq!(
        clause_edit_verdict(&valid, retarget(first_pointer, &first, &foreign)),
        malformed(first_pointer)
    );
    // A duplicate requirement row.
    assert_eq!(
        clause_edit_verdict(&valid, retarget(second_pointer, &second, &first)),
        format!("InvalidSemanticGraph at {clause_path} (None)")
    );
    // A non-event or unknown activation kind, and an `each` without its trigger.
    let wrong_kind = |kind: &'static str| {
        clause_edit_verdict(&valid, |clause| {
            *clause.pointer_mut(kind_pointer).unwrap() = json!(kind);
        })
    };
    assert_eq!(
        wrong_kind("origin"),
        format!("MalformedWire at {clause_path} (None)")
    );
    assert_eq!(
        wrong_kind("bogus"),
        format!("MalformedWire at {clause_path} (None)")
    );
    assert_eq!(
        clause_edit_verdict(&valid, |clause| {
            clause
                .pointer_mut("/body/arguments/1/value/members")
                .unwrap()
                .as_array_mut()
                .unwrap()
                .pop();
        }),
        format!("MalformedWire at {clause_path} (None)")
    );

    // The incompatible compiled-protocol envelopes are not upgraded.
    for version in [
        "filament.compiled-protocol/1",
        "filament.compiled-protocol/2",
        "filament.compiled-protocol/3",
    ] {
        let mut wire = valid.wire.clone();
        wire["contract_version"] = json!(version);
        assert_eq!(
            verdict(&valid, &wire),
            "UnknownContractVersion at /contract_version (None)",
            "{version}"
        );
    }
}

/// Graph membership is checked before the activation relation is available.
/// Missing dependency edges and missing target nodes are different defects.
#[trace(
    "TC-1194",
    "FR-449-AC-5",
    "FR-383-AC-2",
    "FR-383-AC-13",
    "FR-054-AC-2",
    "FR-513-AC-11"
)]
#[test]
fn activation_targets_must_exist_and_be_clause_dependencies() {
    let unit = format!(
        "temporal Due using t over (c: M::Order) clock \"model-steps\" \
         on origin {{ always true }}\n{}",
        flow_over(
            "M::Order",
            "on each (opened: M::Order)",
            "role Buyer on M::Order;\nrequires temporal Due;",
        )
    );
    let valid = lower_with(model(), PROFILES, &unit);
    assert_activation_target_refusals(&valid, &model());
}

fn assert_activation_target_refusals(valid: &Lowered, document: &[u8]) {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_contract_model::{
        CheckedPackageDispatchResult, CheckedPackageReadLimits, CheckedPackageRefusalCause,
        CheckedPackageRefusalCode,
    };
    assert!(valid.verified, "{}", valid.text);
    assert_eq!(activation_rows(valid).len(), 1);
    let index = protocol_clause_index(&valid.wire);
    let base = format!("/semantic_graph/nodes/{index}");
    let graph =
        crate::wire_id::WireGraph::of_package_value(&valid.wire, &bounds, &storage).unwrap();
    for (target_path, missing_path) in [
        ("/body/arguments/7/value/members/0/target", "requirements"),
        ("/body/arguments/1/value/members/1/value/target", "trigger"),
    ] {
        let clause = &valid.wire["semantic_graph"]["nodes"][index];
        let target = clause
            .pointer(target_path)
            .unwrap_or_else(|| panic!("{missing_path} target: {clause}"));
        assert!(target.is_object(), "a structural node key: {target}");
        for absent_node in [false, true] {
            let mut wire = valid.wire.clone();
            let clause = &mut wire["semantic_graph"]["nodes"][index];
            clause["dependencies"]
                .as_array_mut()
                .unwrap()
                .retain(|dependency| dependency != target);
            if absent_node {
                let mut absent = target.clone();
                absent["path"] = json!(["absent"]);
                *clause.pointer_mut(target_path).unwrap() = absent.clone();
                clause["dependencies"].as_array_mut().unwrap().push(absent);
                sort_dependencies(&graph, clause);
            }
            let mut evidence = CheckedPackageEvidence::new();
            for feature in valid.wire["lock"]["required_features"].as_array().unwrap() {
                evidence.support_feature(feature.as_str().unwrap());
            }
            evidence
                .insert_domain_package_document(package_identity(document), document)
                .unwrap();
            let CheckedPackageDispatchResult::Refused(refusal) =
                filament_contract_model::read_checked_package(
                    &jcs(&wire),
                    CheckedPackageReadLimits::bounded(),
                    &evidence,
                )
            else {
                panic!(
                    "{missing_path}, absent node {absent_node}: refusal required before any map"
                );
            };
            let (code, cause, path) = if absent_node {
                (
                    CheckedPackageRefusalCode::MissingDeclaration,
                    Some(CheckedPackageRefusalCause::MissingName),
                    format!("{base}{target_path}"),
                )
            } else {
                (
                    CheckedPackageRefusalCode::InvalidSemanticGraph,
                    None,
                    format!("{base}/dependencies"),
                )
            };
            assert_eq!(
                refusal.code, code,
                "{missing_path}, absent node {absent_node}"
            );
            assert_eq!(refusal.cause, cause);
            assert_eq!(refusal.loci[0].path.as_ref().unwrap().as_str(), path);
        }
    }
}

/// FR-508: the protocol profile selection allows its required temporal
/// relation to be emitted and read back.
#[trace("FR-383-AC-17", "TC-1063")]
#[test]
fn a_requirement_with_a_protocol_profile_emits_a_protocol_node() {
    let unit = format!(
        "temporal Due using t over (c: M::Order) clock \"model-steps\" \
         on origin {{ always true }}\n{}",
        flow_over(
            "M::Order",
            "on origin",
            "role Buyer on M::Order;\nrequires temporal Due;",
        )
    );
    let lowered = lower_with(
        model(),
        "profile p = \"filament.protocol.finite-global/v1\";\nprofile t = \"filament.temporal.infinite-trace/v1\";\n",
        &unit,
    );
    assert!(lowered.verified, "{}", lowered.text);
    let nodes = lowered.wire["semantic_graph"]["nodes"].as_array().unwrap();
    assert!(nodes.iter().any(|node| node["node_tag"] == "protocol"));
    assert!(nodes
        .iter()
        .any(|node| node["semantic_form"] == "protocol_clause"));
    assert_eq!(
        nodes
            .iter()
            .filter(|node| node["semantic_form"] == "temporal_clause")
            .count(),
        1
    );
}

/// The refusals of `clauses` checked over [`model`] with `profiles`.
fn refusals_of(profiles: &str, clauses: &str) -> Vec<fsl_semantics::check::SemanticCheckRefusal> {
    let document = model();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n{profiles}\
         model M = \"acme/orders\";\n\
         {clauses}\n"
    );
    match assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        ) {
        Ok(_) => Vec::new(),
        Err(refusals) => refusals,
    }
}

/// FR-383-AC-17: a protocol that requires a temporal clause whose own
/// check refused adds no refusal of its own: the clause's refusal is the
/// only report of it, and the protocol is neither an internal fault nor a
/// `missing-name` at the requirement.
#[trace("FR-383-AC-17", "TC-1063")]
#[test]
fn a_protocol_requiring_a_refused_temporal_adds_no_second_refusal() {
    let unit = format!(
        "temporal Due using t over (c: M::Order) clock \"model-steps\" \
         on origin {{ always holds(ref(c.trail.next) = ref(c.trail.next)) }}\n{}",
        flow_over(
            "M::Order",
            "on origin",
            "role Buyer on M::Order;\nrequires temporal Due;"
        )
    );
    let refusals = refusals_of(PROFILES, &unit);
    let name = |refusal: &fsl_semantics::check::SemanticCheckRefusal| match &refusal.location.origin
    {
        filament_semantic_value::location::ExpressionOwner::TypeDeclaration { name } => {
            name.clone()
        }
        other => format!("{other:?}"),
    };
    assert!(
        refusals
            .iter()
            .any(|refusal| name(refusal) == "temporal 0 holds 1"
                && matches!(
                    refusal.cause.as_ref(),
                    CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch)
                )),
        "the temporal clause's own refusal is reported: {refusals:?}"
    );
    assert!(
        refusals
            .iter()
            .all(|refusal| name(refusal) != "protocol Flow"),
        "the requiring protocol adds no refusal: {refusals:?}"
    );
    assert!(
        refusals.iter().all(|refusal| !matches!(
            refusal.cause.as_ref(),
            CheckCause::InternalFault(_) | CheckCause::MissingName(_)
        )),
        "{refusals:?}"
    );
    assert_eq!(refusals.len(), 1, "{refusals:?}");
}
