// SPDX-License-Identifier: AGPL-3.0-or-later
//! `BodyTerm::for_each_ref` and `map_refs` reach every reference, pending
//! ones included, and refuse a pending image for an operation member's node.

use super::*;
use filament_exact::PathSegment;
use ix_trace_rs::trace;

fn key(name: &str) -> NodeKey {
    crate::check::test_exact::node_key_of("pkg", vec![PathSegment::Text(name.to_owned())], 0)
        .expect("a key")
}

fn pending() -> NodeRef {
    NodeRef::Pending(PlaceholderId::new(7))
}

/// A dependency reference holding a pending handle is visited and mapped.
#[test]
fn a_pending_dependency_reference_is_visited_and_mapped() {
    let body = BodyTerm::Leaf(LeafTerm::DependencyReference { node: pending() });
    let mut seen = Vec::new();
    body.for_each_ref(&mut |reference| seen.push(reference.clone()));
    assert_eq!(seen, vec![pending()]);
    let mapped = body
        .map_refs(&mut |_| NodeRef::Admitted(key("resolved")))
        .expect("a leaf maps");
    assert_eq!(
        mapped,
        BodyTerm::Leaf(LeafTerm::DependencyReference {
            node: NodeRef::Admitted(key("resolved"))
        })
    );
}

/// An operation member's declaration is always an admitted key: a pending
/// image for it is refused, not ignored.
#[test]
fn a_pending_image_for_an_operation_member_is_refused() {
    let mut operation = Operation::plain("filament.op.test");
    operation.member = Some(Member::Element {
        declaration: key("declaration"),
    });
    let body = BodyTerm::Application(ApplicationTerm {
        operator: Operator::Call,
        operation,
        result_type: NodeRef::Admitted(key("result")),
        arguments: Vec::new(),
        temporal_profile: None,
    });
    let mut seen = Vec::new();
    body.for_each_ref(&mut |reference| seen.push(reference.clone()));
    assert_eq!(seen.len(), 2, "the member declaration and the result type");
    assert!(matches!(
        body.map_refs(&mut |_| pending()),
        Err(NodeKeyRefusal::UnresolvedPlaceholder)
    ));
    assert!(body.map_refs(&mut |reference| reference.clone()).is_ok());
}

#[trace("FR-383-AC-70")]
#[test]
fn remapping_a_governing_application_retains_its_profile_and_distinguishes_content() {
    use filament_checked::model::temporal::TemporalProfile;
    let body = BodyTerm::temporal_application(
        Operation::plain("filament.op.protocol.control"),
        key("result"),
        Vec::new(),
        TemporalProfile::Timed,
    );
    let mapped = body
        .map_refs(&mut |_| NodeRef::Admitted(key("mapped-result")))
        .expect("the admitted reference maps");
    let application = mapped.application_term().expect("application");
    assert_eq!(application.temporal_profile, Some(TemporalProfile::Timed));
    assert_eq!(
        application.result_type,
        NodeRef::Admitted(key("mapped-result"))
    );
    let mut other = mapped.clone();
    let BodyTerm::Application(other) = &mut other else {
        unreachable!("the cloned application");
    };
    other.temporal_profile = Some(TemporalProfile::EventPositionFalseExtension);
    assert_ne!(
        application, other,
        "node interning compares the governing profile"
    );
    assert!(format!("{mapped:?}").contains("temporal_profile"));
}
