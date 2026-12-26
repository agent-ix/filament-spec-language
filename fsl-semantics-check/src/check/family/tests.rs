// SPDX-License-Identifier: AGPL-3.0-or-later
use super::fixtures::{empty_scope, root_location};
use super::*;
use fsl_forms::{BuiltinType, TypeForm};

const SPAN: fsl_foundation::Span = fsl_foundation::Span { start: 0, end: 0 };

/// FR-306-AC-5: a rebind undoes the records it added under a claim node,
/// the latest of each role, and no other occurrence of that node.
#[ix_trace_rs::trace("TC-804", "FR-306-AC-5")]
#[test]
fn retracting_the_latest_occurrence_of_a_role_keeps_the_others() {
    let node = crate::check::test_exact::node_key_of(
        "pkg",
        vec![filament_exact::PathSegment::Text("claim".to_owned())],
        0,
    )
    .expect("a structural key");
    let exact = crate::check::test_exact::exact();
    let mut map = DeclarationOccurrences::default();
    map.record(node.clone(), OccurrenceRole::Anchor, "anchor", exact)
        .expect("an occurrence records");
    map.record(node.clone(), OccurrenceRole::Declaration, "earlier", exact)
        .expect("an occurrence records");
    map.record(node.clone(), OccurrenceRole::Declaration, "added", exact)
        .expect("an occurrence records");
    map.record(node.clone(), OccurrenceRole::Claim, "added", exact)
        .expect("an occurrence records");

    map.retract_last(&node, OccurrenceRole::Declaration);
    map.retract_last(&node, OccurrenceRole::Claim);

    let left: Vec<_> = map
        .iter(exact)
        .expect("identities rank")
        .map(|(_, _, span)| *span)
        .collect();
    assert_eq!(left, ["anchor", "earlier"]);
}

/// A `Convert` target that does not resolve is refused while measuring,
/// with the checker's own missing-name refusal, not measured as spelling.
#[test]
fn an_unresolved_target_is_refused_while_measuring() {
    let scope = empty_scope();
    let location = root_location();
    let declaration = FunctionDeclaration::new(
        "g",
        Vec::new(),
        TypeForm::builtin(BuiltinType::Integer, SPAN),
        None,
        Expression::convert(TypeForm::name("Nowhere", SPAN), Expression::integer(1_i64)),
    );
    let signature = Signature {
        name: "g".to_owned(),
        parameters: Vec::new(),
        result: ValueType::Integer,
        callable_by_name: true,
    };
    let refusal = measure_declaration(
        &declaration,
        &signature,
        &TargetTypes::new(&scope, &location, crate::check::test_exact::exact()),
    )
    .unwrap_err();
    assert!(matches!(refusal.cause.as_ref(), CheckCause::MissingName(name) if name == "Nowhere"));
}
