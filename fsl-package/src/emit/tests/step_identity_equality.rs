// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-828 "Identities and types" (TC-2068) end to end over the package: a clause that captures a
//! message identity and compares a read of it to the capture emits, reads
//! back, and its equality is admitted with the bytes schedule for the
//! identity operands.

use super::protocol_requirements::fixture_w::{document, PROFILES_W, W};
use super::*;
use filament_contract_model::NativeJoinBudget;
use filament_semantic_value::checking::CheckMode;

const CLAUSE: &str = r#"
temporal Same using T over (view: M::OrderView) clock "model-steps" on origin {
  capture sent: Option<filament::protocol::Message> = filament::protocol::message(OrderFlow::Requested);
  always[0,3] holds(filament::protocol::message(OrderFlow::Requested) = sent)
}
"#;

/// The producer identity row count and projection members of `W` with `clause`;
/// every equality row is admitted when `admit`.
fn rows_of(clause: &str, admit: bool) -> (usize, Vec<String>) {
    let document = document();
    let packages = fsl_semantics::model::intake::package_input([document.as_slice()]).unwrap();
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
        .temporal_clauses()
        .iter()
        .filter(|temporal| {
            temporal.clause().profile()
                == fsl_semantics::check::TemporalProfile::EventPositionFalseExtension
        })
        .map(|temporal| {
            crate::emit::TemporalClockSelection::new(
                graph.source().clone(),
                temporal.clause().span(),
                filament_contract_model::ClockConfiguration::EventPosition {
                    sequence_authority: "test-order-events".into(),
                },
            )
        })
        .chain(graph.protocols().iter().flat_map(|protocol| {
            protocol
                .obligations
                .compensations
                .iter()
                .filter(|template| {
                    template.temporal_profile
                        == Some(fsl_semantics::check::TemporalProfile::EventPositionFalseExtension)
                })
                .map(|template| {
                    crate::emit::TemporalClockSelection::new(
                        graph.source().clone(),
                        template.span,
                        filament_contract_model::ClockConfiguration::EventPosition {
                            sequence_authority: "test-order-events".into(),
                        },
                    )
                })
        }))
        .collect();
    let package =
        CheckedPackage::link_prepared(graph, owner).expect("the original source owner links");
    let emission =
        super::temporal_clause::emit_selected(&package, &selections, crate::EmitLimits::fixture())
            .expect("the package emits");
    assert_eq!(emission.omitted, []);
    let members = {
        let document: serde_json::Value =
            serde_json::from_slice(emission.package().bytes()).unwrap();
        let nodes = document["semantic_graph"]["nodes"]
            .as_array()
            .expect("the package has nodes");
        let mut members: Vec<_> = nodes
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
    };
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(&document[..]), &document[..])
        .expect("a fresh evidence key");
    let read = read_with(&emission, &evidence);
    let Read::Verified { admitted, .. } = read else {
        panic!("the reader admits the package: {read:?}")
    };
    let rows = emission.equality_producer_identity_rows();
    for row in rows.iter().filter(|_| admit) {
        emission
            .admitted_equality(
                &admitted,
                row.checked_node(),
                row.occurrence(),
                &mut NativeJoinBudget::new(10_000_000, 10_000_000),
            )
            .expect("the equality is admitted");
    }
    (rows.len(), members)
}

/// Fixture W already holds equalities of its own, so the identity equality is
/// shown to be a producer row by the rows it adds over the same unit without
/// the clause; each row, that one included, is admitted.
#[trace("FSpec-TC-2068")]
#[test]
fn an_identity_equality_emits_reads_back_and_is_admitted() {
    let without = rows_of("", false).0;
    let with = rows_of(CLAUSE, true).0;
    assert!(
        with > without,
        "the identity equality adds a producer row: {with} rows against {without}"
    );
}

#[trace("FSpec-FR-828-AC-1", "FSpec-FR-828-AC-9", "FSpec-FR-322-AC-482")]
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
    let (with, members) = rows_of(clause, true);
    assert!(with > rows_of("", false).0);
    assert_eq!(members, ["index", "message"]);
}

/// Keep the projection admission independent of bare identity equality.
#[trace("FSpec-FR-322-AC-482")]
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
    let (with, members) = rows_of(clause, true);
    assert!(with > rows_of("", false).0);
    assert_eq!(members, ["index", "message"]);
}
