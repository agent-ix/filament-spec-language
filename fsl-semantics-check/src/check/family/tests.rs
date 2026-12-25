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

    let left: Vec<_> = map.iter(exact)
        .expect("identities rank")
        .map(|(_, _, span)| *span).collect();
    assert_eq!(left, ["anchor", "earlier"]);
}

/// NFR-011-AC-3: the keys of an `else if` chain share every operand but the
/// nested one, so comparing two of them walks the chain. Debug text of their
/// occurrences ranks the keys instead: twice the levels take about twice the
/// steps, and the text keeps `NodeKey` order.
#[ix_trace_rs::trace("NFR-011-AC-3")]
#[test]
fn debug_text_of_an_else_if_chain_orders_its_nodes_in_linear_steps() {
    use crate::check::test_exact::node_key_of;
    use filament_exact::PathSegment;

    let chain = |levels: usize| {
        let leaf = |name: &str| {
            node_key_of("p", vec![PathSegment::Text(name.to_owned())], 0).expect("a structural key")
        };
        let (condition, then) = (leaf("condition"), leaf("then"));
        let mut keys = vec![leaf("otherwise")];
        while keys.len() < levels {
            let otherwise = keys[keys.len() - 1].clone();
            keys.push(
                node_key_of(
                    "p",
                    vec![
                        PathSegment::Text("if".to_owned()),
                        PathSegment::Node(condition.clone()),
                        PathSegment::Node(then.clone()),
                        PathSegment::Node(otherwise),
                    ],
                    0,
                )
                .expect("a structural key"),
            );
        }
        keys
    };
    let occurrences = |keys: &[filament_exact::NodeKey]| {
        let exact = crate::check::test_exact::exact();
        let mut map = DeclarationOccurrences::default();
        for (level, key) in keys.iter().enumerate() {
            let span = format!("level-{level};");
            map.record(key.clone(), OccurrenceRole::Expression, span, exact)
                .expect("an occurrence records");
        }
        map
    };
    let steps = |levels: usize| {
        let map = occurrences(&chain(levels));
        crate::check::lookup::steps::taken_by(|| {
            use std::fmt::Write;
            struct Discard;
            impl Write for Discard {
                fn write_str(&mut self, _: &str) -> std::fmt::Result {
                    Ok(())
                }
            }
            write!(Discard, "{map:?}").expect("the text is discarded");
        })
    };
    let (small, large) = (steps(1_000), steps(2_000));
    assert!(small > 0);
    assert!(large < 3 * small, "{small} then {large}");

    // Each entry names its level, so the levels in the text are the order.
    let mut keys = chain(16);
    let text = format!("{:?}", occurrences(&keys));
    let written: Vec<usize> = text
        .split("level-")
        .skip(1)
        .map(|entry| {
            let (level, _) = entry.split_once(';').expect("a level ends");
            level.parse().expect("a level is a number")
        })
        .collect();
    let levels = keys.clone();
    keys.sort();
    let expected: Vec<usize> = keys
        .iter()
        .map(|key| {
            levels
                .iter()
                .position(|level| level == key)
                .expect("one level")
        })
        .collect();
    assert_eq!(written, expected, "{text}");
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
