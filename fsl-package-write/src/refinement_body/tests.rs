// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-322: the V2 spelling of a refinement row's leaf term.

use filament_exact::PathSegment;
use ix_trace_rs::trace;

use super::*;

fn node(index: u8) -> NodeKey {
    crate::emit::tests::node_key("test", vec![PathSegment::Text(format!("Node{index}"))], 0)
}

/// Dependency-reference terms retain the dependency identity in the V2 leaf.
#[trace("FSpec-TC-233", "FSpec-FR-322-AC-36")]
#[test]
fn dependency_reference_term_preserves_declared_identity() {
    let (bounds, storage) = crate::emit::tests::execution();
    let key = node(7);
    let term = leaf_checked_term(
        &LeafTerm::DependencyReference {
            node: NodeRef::Admitted(key.clone()),
        },
        &bounds,
        &storage,
    )
    .expect("an admitted dependency node has a checked wire term");

    let CheckedTerm::DependencyReference { package, node } = term else {
        panic!("dependency references must retain their wire variant");
    };
    assert_eq!(package.as_ref(), key.package());
    assert_eq!(node, declared_id(&key).expect("declared key"));
}

/// A `dependency_reference` names a declared node, so a key with a node
/// segment does not encode.
#[trace("FSpec-TC-233", "FSpec-FR-322-AC-36")]
#[test]
fn dependency_reference_term_refuses_a_key_with_a_node_segment() {
    let (bounds, storage) = crate::emit::tests::execution();
    let key = crate::emit::tests::node_key("test", vec![PathSegment::Node(node(7))], 0);
    let refused = leaf_checked_term(
        &LeafTerm::DependencyReference {
            node: NodeRef::Admitted(key),
        },
        &bounds,
        &storage,
    );
    assert!(
        matches!(refused, Err(EmitRefusal::RefinementIdentityEncoding)),
        "{refused:?}"
    );
}

/// A `JsonObject` literal is written as a JSON string of its canonical text,
/// which no text makes the checked value refuse. A count outside the exact
/// JSON number range is a literal value that does refuse.
#[trace("FSpec-TC-233", "FSpec-FR-322-AC-36")]
#[test]
fn only_a_number_literal_value_is_refused_by_the_checked_json() {
    let (bounds, storage) = crate::emit::tests::execution();
    let literal = |value| LeafTerm::Literal {
        ty: NodeRef::Admitted(node(1)),
        value,
    };
    for text in ["{}", "not json", "{\"a\":1e400}", "\u{fffe}\u{0}"] {
        let term = leaf_checked_term(
            &literal(LiteralValue::JsonObject(text.to_owned())),
            &bounds,
            &storage,
        );
        assert!(term.is_ok(), "{text:?}: {term:?}");
    }
    assert!(leaf_checked_term(&literal(LiteralValue::Count(1 << 53)), &bounds, &storage).is_ok());
    for count in [(1 << 53) + 1, u64::MAX] {
        let refused = leaf_checked_term(&literal(LiteralValue::Count(count)), &bounds, &storage);
        assert!(
            matches!(refused, Err(EmitRefusal::LiteralEncoding)),
            "{refused:?}"
        );
    }
}
