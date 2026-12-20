// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 "Identities and types" (TC-2068) end to end over the package: a clause that captures a
//! message identity and compares a read of it to the capture emits, reads
//! back, and its equality is admitted with the identity schedule for bare
//! identities and structural equality for their options.

use super::protocol_requirements::fixture_w::{document, PROFILES_W, W};
use super::*;
use filament_checked::node::CheckedLiteral;
use filament_contract_model::NativeJoinBudget;
use filament_semantic_value::checking::CheckMode;
use ix_trace_rs::trace;

const CLAUSE: &str = r#"
temporal Same using T over (view: M::OrderView) clock "model-steps" on origin {
  capture sent: Option<filament::protocol::Message> = filament::protocol::message(OrderFlow::Requested);
  always[0,3] holds(filament::protocol::message(OrderFlow::Requested) = sent)
}
"#;

fn emitted(clause: &str) -> (Emission, Vec<u8>) {
    let document = document();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n{PROFILES_W}\
         model M = \"acme/orders\";\n{W}\n{clause}\n"
    );
    let (graph, owner) = check_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
    .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let selections: Vec<_> = graph
        .checked().temporal_clauses()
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
                    sequence_authority: "test-order-events".into(),
                },
            )
        })
        .chain(graph.checked().protocols().iter().zip(graph.protocol_facts()).flat_map(|(protocol, facts)| {
            protocol
                .obligations()
                .compensations()
                .iter()
                .enumerate()
                .filter(|(_, template)| {
                    template.temporal_profile()
                        == Some(filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension)
                })
                .map(|(index, _)| {
                    crate::emit::temporal_clock_selection(
                        graph.source().clone(),
                        facts.compensation_span(index).expect("a template span"),
                        filament_contract_model::ClockConfiguration::EventPosition {
                            sequence_authority: "test-order-events".into(),
                        },
                    )
                })
        }))
        .collect();
    let package = crate::link_prepared(graph, owner).expect("the original source owner links");
    let emission =
        super::temporal_clause::emit_selected(&package, &selections, crate::EmitLimits::fixture())
            .expect("the package emits");
    assert_eq!(emission.omitted(), []);
    (emission, document)
}

/// The operation identity of every producer equality row of `W` with
/// `clause`, sorted; every row is admitted when `admit`.
fn identities_of(clause: &str, admit: bool) -> Vec<String> {
    let (emission, document) = emitted(clause);
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(&document[..]), &document[..])
        .expect("a fresh evidence key");
    let Read::Verified { admitted, .. } = read_with(&emission, &evidence) else {
        panic!("the reader admits the package")
    };
    let rows = emission.equality_producer_identity_rows();
    for row in rows.iter().filter(|_| admit) {
        crate::emit::equality_reader::admitted_equality(
            &emission,
            &admitted,
            row.checked_node(),
            row.occurrence(),
            &mut NativeJoinBudget::new(10_000_000, 10_000_000),
        )
        .expect("the equality is admitted");
    }
    let mut identities: Vec<String> = rows
        .iter()
        .map(|row| {
            let node = admitted
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| &node.node_id == row.checked_node())
                .expect("the row's application is in the graph");
            let CheckedTerm::Application { operation, .. } = &node.body else {
                panic!("an equality row names an application");
            };
            operation
                .identity()
                .expect("an equality has an identity")
                .to_owned()
        })
        .collect();
    identities.sort();
    identities
}

fn rows_of(clause: &str, admit: bool) -> usize {
    identities_of(clause, admit).len()
}

#[ix_trace_rs::trace("FSpec-FR-828-AC-1", "FSpec-FR-828-AC-9", "FSpec-FR-322-AC-482")]
#[test]
fn delivery_components_emit_and_read_back_with_typed_members() {
    let clause = r#"
temporal Components using T over (view: M::OrderView) clock "model-steps" on origin {
  always[0,3] holds(let d = filament::protocol::delivery(OrderFlow::Received) in
    let m = filament::protocol::message(OrderFlow::Received) in
    if present(d) and present(m) then
    value(d).index + 1 >= 1 and value(d).message = value(m)
    else true)
}
"#;
    assert!(rows_of(clause, true) > rows_of("", false));
    assert_eq!(projection_members(clause), ["index", "message"]);
    assert!(added_identities(clause, true)
        .iter()
        .any(|identity| identity == "filament.op.step_identity.eq"));
}

fn projection_members(clause: &str) -> Vec<String> {
    let (emission, _) = emitted(clause);
    let document: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("the emitted document parses");
    let mut members: Vec<_> = document["semantic_graph"]["nodes"]
        .as_array()
        .expect("the package has nodes")
        .iter()
        .filter_map(|node| {
            let operation = &node["body"]["operation"];
            (operation["identity"] == "filament.op.step_identity.project").then(|| {
                operation["member"]["name"]
                    .as_str()
                    .expect("a named component")
                    .to_owned()
            })
        })
        .collect();
    members.sort_unstable();
    members.dedup();
    members
}

#[ix_trace_rs::trace("FSpec-FR-322-AC-482")]
#[test]
fn delivery_components_are_admitted_with_option_message_equality() {
    let clause = r#"
temporal Components using T over (view: M::OrderView) clock "model-steps" on origin {
  always[0,3] holds(let d = filament::protocol::delivery(OrderFlow::Received) in
    let m = filament::protocol::message(OrderFlow::Received) in
    if present(d) then value(d).index + 1 >= 1 and m = Some(value(d).message)
    else true)
}
"#;
    assert!(rows_of(clause, true) > rows_of("", false));
    assert_eq!(projection_members(clause), ["index", "message"]);
}

/// The operations the clause adds over the same unit without it.
fn added_identities(clause: &str, admit: bool) -> Vec<String> {
    let mut remaining = identities_of("", false);
    let mut added = Vec::new();
    for identity in identities_of(clause, admit) {
        match remaining.iter().position(|held| *held == identity) {
            Some(at) => {
                remaining.remove(at);
            }
            None => added.push(identity),
        }
    }
    added
}

/// An `Option<Message>` read against `none`, `!= none` and itself.
fn option_clause(comparison: &str) -> String {
    format!(
        "temporal Same using T over (view: M::OrderView) clock \"model-steps\" on origin {{\n\
         capture sent: Option<filament::protocol::Message> = filament::protocol::message(OrderFlow::Requested);\n\
         always[0,3] holds({comparison})\n}}\n"
    )
}

/// Two bare identities: the values of two present captures.
const BARE: &str = r#"
temporal Same using T over (view: M::OrderView) clock "model-steps" on origin {
  capture sent: Option<filament::protocol::Message> = filament::protocol::message(OrderFlow::Requested);
  capture again: Option<filament::protocol::Message> = filament::protocol::message(OrderFlow::Requested);
  always[0,3] holds(present(sent) and present(again) and value(sent) = value(again))
}
"#;

/// Fixture W already holds equalities of its own, so the identity equality is
/// shown to be a producer row by the rows it adds over the same unit without
/// the clause; each row, that one included, is admitted.
#[ix_trace_rs::trace("FSpec-TC-2068", "FSpec-FR-322-AC-481")]
#[test]
fn an_identity_equality_emits_reads_back_and_is_admitted() {
    let without = rows_of("", false);
    let with = rows_of(CLAUSE, true);
    assert!(
        with > without,
        "the identity equality adds a producer row: {with} rows against {without}"
    );
}

/// FSpec FR-322 "Equality": an `Option` of an identity compares by
/// `structural.eq` (a `step_identity` leaf has no law or mode, so no leaf
/// entry); a bare identity by `step_identity.eq`.
#[ix_trace_rs::trace("FSpec-TC-2068", "FSpec-FR-322-AC-481")]
#[test]
fn an_option_identity_equality_is_structural_and_a_bare_one_is_step_identity() {
    let added = |comparison: &str| added_identities(&option_clause(comparison), true);
    let read = "filament::protocol::message(OrderFlow::Requested)";
    assert_eq!(
        added(&format!("{read} = none")),
        ["filament.op.structural.eq"]
    );
    assert_eq!(
        added(&format!("{read} != none")),
        ["filament.op.structural.ne"]
    );
    assert_eq!(
        added(&format!("{read} = sent")),
        ["filament.op.structural.eq"]
    );
    let delivery = CLAUSE
        .replace("protocol::Message>", "protocol::Delivery>")
        .replace(
            "message(OrderFlow::Requested)",
            "delivery(OrderFlow::Received)",
        );
    assert_eq!(
        added_identities(&delivery, true),
        ["filament.op.structural.eq"]
    );
    assert_eq!(
        added_identities(BARE, true),
        ["filament.op.step_identity.eq"],
        "a bare identity equality uses its own operation"
    );
    assert_eq!(
        added_identities(&BARE.replace(" = value(again)", " != value(again)"), true),
        ["filament.op.step_identity.ne"],
        "a bare identity inequality preserves its operator"
    );
}

/// FSpec FR-322 "Equality": the decision row of a bare identity equality is
/// admitted by the reader.
#[ix_trace_rs::trace("FSpec-TC-2068", "FSpec-FR-322-AC-481")]
#[test]
fn a_bare_identity_equality_is_admitted() {
    assert!(!added_identities(BARE, true).is_empty());
}

/// The independent reader rejects scalar and structural operations applied
/// to the emitted bare identity operands.
#[ix_trace_rs::trace("FSpec-TC-2068", "FSpec-FR-322-AC-481")]
#[test]
fn a_bare_identity_equality_refuses_another_operation_family() {
    use crate::read::V2ReadRefusal;
    use filament_contract_model::{CheckedPackageRefusalCause, CheckedPackageRefusalCode};

    let (emission, document) = emitted(BARE);
    let original = wire(&emission);
    let position = original["semantic_graph"]["nodes"]
        .as_array()
        .expect("emitted nodes")
        .iter()
        .position(|node| node["body"]["operation"]["identity"] == "filament.op.step_identity.eq")
        .expect("bare identity equality");
    for operation in [
        "filament.op.structural.eq",
        "filament.op.bytes.eq",
        "filament.op.integer.lt",
    ] {
        let mut edited = original.clone();
        edited["semantic_graph"]["nodes"][position]["body"]["operation"]["identity"] =
            json!(operation);
        let outcome = super::protocol_controls::read_protocol_over(&edited, &document);
        let Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) = outcome else {
            panic!("{operation} over identities must refuse");
        };
        assert_eq!(
            refusal.code,
            CheckedPackageRefusalCode::IllTyped,
            "{operation}: {refusal:?}"
        );
        assert_eq!(
            refusal.cause,
            Some(CheckedPackageRefusalCause::OperatorIneligible),
            "{operation}: {refusal:?}"
        );
    }
}

/// A producer cannot disguise bytes or another identity kind as operand 1
/// of a message identity equality.
#[ix_trace_rs::trace("FSpec-TC-2068", "FSpec-FR-322-AC-481")]
#[test]
fn a_bare_identity_equality_refuses_bytes_and_another_identity_kind() {
    let (bounds, storage) = crate::emit::tests::execution();
    use crate::read::V2ReadRefusal;
    use filament_contract_model::{CheckedPackageRefusalCause, CheckedPackageRefusalCode};
    let clause = r#"temporal Same using T over (view: M::OrderView) clock "model-steps" on origin {
      capture sent: Option<filament::protocol::Message> = filament::protocol::message(OrderFlow::Requested);
      capture again: Option<filament::protocol::Message> = filament::protocol::message(OrderFlow::Requested);
      capture raw: Option<Bytes> = none;
      capture delivered: Option<filament::protocol::Delivery> = filament::protocol::delivery(OrderFlow::Received);
      always[0,3] holds(
        (if present(sent) and present(again) then value(sent) = value(again) else true) and
        (if present(raw) then value(raw) = value(raw) else true) and
        (if present(delivered) then value(delivered) = value(delivered) else true))
    }"#;
    let (emission, document) = emitted(clause);
    let original = wire(&emission);
    let nodes = original["semantic_graph"]["nodes"]
        .as_array()
        .expect("emitted nodes");
    let type_of = |kind: &str| {
        nodes
            .iter()
            .find(|node| {
                node["body"]["kind"] == kind && node["semantic_form"] == "step_identity_type"
            })
            .expect("identity type")["node_id"]
            .clone()
    };
    let message = type_of("message");
    let delivery = type_of("delivery");
    let bytes = nodes
        .iter()
        .find(|node| node["node_tag"] == "scalar_type" && node["semantic_form"] == "bytes")
        .expect("bytes type")["node_id"]
        .clone();
    let value_of = |ty: &Value| {
        nodes
            .iter()
            .find(|node| {
                &node["semantic_type"] == ty
                    && node["body"]["operation"]["identity"] == "filament.op.option.value"
            })
            .expect("present option value")["node_id"]
            .clone()
    };
    let position = nodes
        .iter()
        .position(|node| {
            node["body"]["operation"]["identity"] == "filament.op.step_identity.eq"
                && nodes.iter().any(|operand| {
                    operand["node_id"] == node["body"]["arguments"][0]["target"]
                        && operand["semantic_type"] == message
                })
        })
        .expect("message equality");
    let graph = WireGraph::of_package_value(&original, &bounds, &storage).expect("fixture graph");
    for wrong_type in [bytes, delivery] {
        let replacement = value_of(&wrong_type);
        let mut edited = original.clone();
        let node = &mut edited["semantic_graph"]["nodes"][position];
        node["body"]["arguments"][1]["target"] = replacement;
        let mut dependencies = vec![
            node["body"]["arguments"][0]["target"].clone(),
            node["body"]["arguments"][1]["target"].clone(),
        ];
        dependencies.sort_by_key(|id| {
            graph
                .key_of_value(id, &bounds, &storage)
                .expect("known operand")
        });
        dependencies.dedup();
        node["dependencies"] = json!(dependencies);
        let Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) =
            super::protocol_controls::read_protocol_over(&edited, &document)
        else {
            panic!("mixed identity operands must refuse");
        };
        assert_eq!(
            refusal.code,
            CheckedPackageRefusalCode::IllTyped,
            "{refusal:?}"
        );
        assert_eq!(
            refusal.cause,
            Some(CheckedPackageRefusalCause::OperatorIneligible),
            "{refusal:?}"
        );
    }
}

/// A read cannot acquire a position from a protocol declaration: only its
/// control nodes can carry a step identity.
#[ix_trace_rs::trace("FSpec-TC-2068", "FSpec-FR-322-AC-481")]
#[test]
fn a_step_identity_read_refuses_a_target_without_a_control_position() {
    use filament_contract_model::{CheckedPackageRefusalCause, CheckedPackageRefusalCode};

    let (emission, document) = emitted(CLAUSE);
    let mut edited = wire(&emission);
    let nodes = edited["semantic_graph"]["nodes"]
        .as_array()
        .expect("emitted nodes");
    let position = nodes
        .iter()
        .position(|node| node["semantic_form"] == "step_read")
        .expect("identity read");
    let target = nodes
        .iter()
        .find(|node| node["semantic_form"] == "protocol_clause")
        .expect("protocol declaration")["node_id"]
        .clone();
    edited["semantic_graph"]["nodes"][position]["body"]["target"] = target.clone();
    edited["semantic_graph"]["nodes"][position]["dependencies"] = json!([target]);
    super::protocol_controls::assert_refused_at(
        super::protocol_controls::read_protocol_over(&edited, &document),
        CheckedPackageRefusalCode::IllTyped,
        Some(CheckedPackageRefusalCause::OperatorIneligible),
        &format!("/semantic_graph/nodes/{position}/body/target"),
    );
}

fn with_projected_atom(clause: &str, inspect: impl FnOnce(&crate::ReaderProtocolProjection, &str)) {
    let (bounds, storage) = crate::emit::tests::execution();
    let (emission, document) = emitted(clause);
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(&document), document.as_slice())
        .unwrap();
    let Read::Verified { admitted, .. } = read_with(&emission, &evidence) else {
        panic!("identity fixture admitted");
    };
    let mut budget = NativeJoinBudget::new(10_000_000, 10_000_000);
    let identities = crate::emit::identity_rows::identity_rows(&emission, &admitted, &mut budget)
        .expect("identity rows");
    let witness = crate::emit::equality_reader::equality_witness(&emission, &admitted, &mut budget)
        .expect("equality witness");
    let bytes = witness
        .to_bytes(&admitted, &bounds, &storage)
        .expect("equality bytes");
    let equality = crate::ReadEqualityRows::read(&bytes, &admitted, &bounds, &storage)
        .expect("read equality rows");
    let bare = crate::BarePackage::new(&admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .expect("bytes view");
    bare.world(&bounds, &storage)
        .expect("the bytes world reads the declarations");
    let clause = admitted
        .temporal_clause_names()
        .expect("temporal names")
        .iter()
        .find(|row| &*row.name == "Same")
        .expect("identity clause");
    let subject =
        crate::checked_views::temporal_subject(&admitted, &clause.declaration, &bounds, &storage)
            .expect("an uncancelled view walk")
            .expect("temporal subject");
    let position = subject
        .formula_graph()
        .iter()
        .position(|entry| entry.kind() == Some(crate::checked_views::FormulaOperation::Holds))
        .expect("holds atom");
    let key = fsl_package_read::internal::read::wire_graph(&admitted, &bounds, &storage)
        .unwrap()
        .key(&clause.declaration, &bounds, &storage)
        .unwrap();
    let term = bare
        .project_holds(&key, position, &bounds, &storage)
        .expect("identity atom projects");
    let projection = term.projection();
    inspect(projection, admitted.name());
}

fn projected_nodes(projection: &crate::ReaderProtocolProjection) -> Vec<usize> {
    let mut pending = vec![projection.root()];
    let mut nodes = Vec::new();
    while let Some(node) = pending.pop() {
        nodes.push(node);
        pending.extend_from_slice(projection.children(node).expect("projected children"));
    }
    nodes
}

/// The bytes route projects both an opaque identity read and the `none`
/// literal it is compared with, retaining the same option payload type.
#[ix_trace_rs::trace("FSpec-TC-2068", "FSpec-FR-828-AC-1", "FSpec-FR-828-AC-3")]
#[test]
fn a_step_identity_option_equality_projects_on_the_package_route() {
    let (bounds, storage) = crate::emit::tests::execution();
    let clause = option_clause("filament::protocol::message(OrderFlow::Requested) = none");
    with_projected_atom(&clause, |projection, package| {
        let nodes = projected_nodes(projection);
        let read = nodes
            .iter()
            .copied()
            .find(|node| {
                matches!(
                    projection.kind(*node),
                    Some(filament_checked::node::NodeKind::StepRead { .. })
                )
            })
            .expect("projected identity read");
        let expected = fsl_semantics::source::step_identity_value_type(
            filament_checked::node::StepIdentityField::Message,
            package,
            &bounds,
            &storage,
        )
        .expect("canonical identity type");
        let expected =
            ValueType::option(expected, &bounds, &storage).expect("an option of the identity type");
        assert_eq!(projection.value_type(read), Some(&expected));
        let none = nodes.iter().copied().find(|node| matches!(projection.kind(*node),
        Some(filament_checked::node::NodeKind::Literal(CheckedLiteral(filament_exact::Value::Option(value))))
        if value.payload().is_none())).expect("projected none literal");
        assert_eq!(projection.value_type(none), Some(&expected));
    });
}

#[ix_trace_rs::trace("FR-940-AC-70")]
#[test]
fn a_step_identity_literal_fix_also_projects_a_plain_option_none() {
    let (bounds, storage) = crate::emit::tests::execution();
    let clause = r#"temporal Same using T over (view: M::OrderView) clock "model-steps" on origin {
        capture flag: Option<Boolean> = none;
        always[0,3] holds(flag = none)
    }"#;
    with_projected_atom(clause, |projection, _| {
        let none = projected_nodes(projection).into_iter().find(|node| matches!(projection.kind(*node),
            Some(filament_checked::node::NodeKind::Literal(CheckedLiteral(filament_exact::Value::Option(value))))
            if value.payload().is_none())).expect("plain option none literal");
        assert_eq!(
            projection.value_type(none),
            Some(
                &ValueType::option(ValueType::Boolean, &bounds, &storage).expect("an option type")
            )
        );
    });
}

/// Ordinary model references keep their selected identity under the same
/// option wrappers used by the existing optional-reference route.
#[ix_trace_rs::trace("FR-940-AC-70", "FR-390-AC-17")]
#[test]
fn a_step_identity_literal_fix_preserves_an_ordinary_reference_option() {
    let clause = r#"temporal Same using T over (view: M::OrderView) clock "model-steps" on origin {
        capture selected: Option<M::OrderView> = none;
        always[0,3] holds(selected = none)
    }"#;
    with_projected_atom(clause, |projection, _| {
        let none = projected_nodes(projection).into_iter().find(|node| matches!(projection.kind(*node),
            Some(filament_checked::node::NodeKind::Literal(CheckedLiteral(filament_exact::Value::Option(value))))
            if value.payload().is_none())).expect("reference option none literal");
        let Some(ValueType::Option(payload)) = projection.value_type(none) else {
            panic!("the absent reference retains its option type");
        };
        let ValueType::Reference(identity) = payload.payload() else {
            panic!("the option retains the selected reference identity");
        };
        assert_eq!(identity.original().package(), "acme/orders");
        assert_eq!(identity.original().node(), "ix://acme/orders/OrderView");
    });
}

#[test]
#[trace("FSpec-FR-828-AC-1")]
fn the_checked_identity_types_spell_the_package_kinds() {
    let (bounds, storage) = crate::emit::tests::execution();
    for kind in filament_contract_model::StepIdentityKind::ALL
        .iter()
        .copied()
    {
        let field = crate::term_scan::step_identity_field(kind);
        let Ok(ValueType::Composite(ref key)) =
            fsl_semantics::source::step_identity_value_type(field, "p", &bounds, &storage)
        else {
            panic!("an identity type is a composite");
        };
        assert_eq!(
            matches!(
                key.view().path().last(),
                Some(filament_exact::PathSegmentView::Text(text)) if text == kind.as_wire()
            ),
            true
        );
        assert_eq!(fsl_semantics::source::step_identity_kind(key), Some(field));
    }
}
