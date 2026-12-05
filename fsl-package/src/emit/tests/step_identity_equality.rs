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

/// The operation identity of every producer equality row of `W` with
/// `clause`, sorted; every row is admitted when `admit`.
fn identities_of(clause: &str, admit: bool) -> Vec<String> {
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
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(&document[..]), &document[..])
        .expect("a fresh evidence key");
    let Read::Verified { admitted, .. } = read_with(&emission, &evidence) else {
        panic!("the reader admits the package")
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
            operation.identity().expect("an equality has an identity").to_owned()
        })
        .collect();
    identities.sort();
    identities
}

fn rows_of(clause: &str, admit: bool) -> usize {
    identities_of(clause, admit).len()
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
#[ix_trace_rs::trace("FSpec-TC-2068")]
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
#[ix_trace_rs::trace("FSpec-TC-2068")]
#[test]
fn an_option_identity_equality_is_structural_and_a_bare_one_is_step_identity() {
    let added = |comparison: &str| added_identities(&option_clause(comparison), true);
    let read = "filament::protocol::message(OrderFlow::Requested)";
    assert_eq!(added(&format!("{read} = none")), ["filament.op.structural.eq"]);
    assert_eq!(added(&format!("{read} != none")), ["filament.op.structural.ne"]);
    assert_eq!(added(&format!("{read} = sent")), ["filament.op.structural.eq"]);
    let bare = added_identities(BARE, false);
    assert!(
        bare.iter().any(|identity| identity == "filament.op.step_identity.eq"),
        "a bare identity equality is step_identity.eq: {bare:?}"
    );
}

/// FSpec FR-322 "Equality": the decision row of a bare identity equality is
/// admitted by the reader (red until the contract-model pin moves, IR-1654).
#[ix_trace_rs::trace("FSpec-TC-2068")]
#[test]
fn a_bare_identity_equality_is_admitted() {
    assert!(!added_identities(BARE, true).is_empty());
}
