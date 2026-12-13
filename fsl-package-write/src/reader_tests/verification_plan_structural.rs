// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native producer conversion preserves shared structural children and wire shape.

use std::sync::Arc;

use ix_trace_rs::trace;

use crate::verification_plan::{VerificationPlanNodeIdentity, VerificationPlanPathSegment};
use crate::verification_plan_write::from_structural;
use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment};

fn leaf() -> CheckedNodeId {
    CheckedNodeId {
        package: Arc::from("leaf"),
        path: vec![CheckedNodePathSegment::Name(Arc::from("leaf-name"))],
        ordinal: u64::MAX,
    }
}

#[trace("FR-753-AC-3", "FR-753-AC-5", "FR-356-AC-14")]
#[test]
fn direct_structural_projection_matches_the_prior_shallow_wire_conversion() {
    let child = Arc::new(leaf());
    let identity = CheckedNodeId {
        package: Arc::from("root"),
        path: vec![
            CheckedNodePathSegment::Name(Arc::from("position")),
            CheckedNodePathSegment::Node(child.clone()),
            CheckedNodePathSegment::Node(child.clone()),
        ],
        ordinal: 17,
    };
    let owners = Arc::strong_count(&child);
    let expected: VerificationPlanNodeIdentity = serde_json::from_value(
        serde_json::to_value(&identity).expect("shallow producer wire writes"),
    )
    .expect("prior plan wire reads");
    let actual = from_structural(&identity).expect("structural identities project");
    assert_eq!(actual, expected);
    assert!(actual.matches_structural(&identity));
    let mut different = actual.clone();
    different.package.push('x');
    assert!(!different.matches_structural(&identity));
    different = actual.clone();
    different.ordinal += 1;
    assert!(!different.matches_structural(&identity));
    different = actual.clone();
    different.path.reverse();
    assert!(!different.matches_structural(&identity));
    different = actual.clone();
    different.path.pop();
    assert!(!different.matches_structural(&identity));
    let nonstructural = CheckedNodeId {
        package: Arc::from("root"),
        path: vec![CheckedNodePathSegment::Index(0)],
        ordinal: 17,
    };
    assert!(matches!(
        from_structural(&nonstructural),
        Err(fsl_package_base::EmitRefusal::ProtocolResultInvariant)
    ));
    assert_eq!(Arc::strong_count(&child), owners);
    drop(identity);
    assert_eq!(child.package.as_ref(), "leaf");
    assert_eq!(child.ordinal, u64::MAX);
}

#[trace("FR-753-AC-3", "FR-753-AC-5", "FR-356-AC-14")]
#[test]
fn direct_structural_projection_traverses_and_releases_deep_actual_carriers() {
    std::thread::Builder::new().stack_size(512 * 1024).spawn(|| {
        let mut identity = leaf();
        for _ in 0..100_000 {
            identity = CheckedNodeId { package: Arc::from("root"), path: vec![
                CheckedNodePathSegment::Name(Arc::from("position")),
                CheckedNodePathSegment::Node(Arc::new(identity)),
            ], ordinal: 0 };
        }
        let projected = from_structural(&identity).expect("structural identities project");
        assert!(projected.matches_structural(&identity));
        let mut node = &projected;
        let mut depth = 0;
        while let [VerificationPlanPathSegment::Name(name), VerificationPlanPathSegment::Node(child)] = node.path.as_slice() {
            assert_eq!(name, "position");
            node = child;
            depth += 1;
        }
        assert_eq!(depth, 100_000);
        assert_eq!(node.package, "leaf");
        assert_eq!(node.ordinal, u64::MAX);
        let mut different = projected.clone();
        let mut node = &mut different;
        while let [VerificationPlanPathSegment::Name(_), VerificationPlanPathSegment::Node(child)] = node.path.as_mut_slice() {
            node = child;
        }
        node.ordinal = 0;
        assert!(!different.matches_structural(&identity));
    }).expect("small-stack worker starts").join().expect("native projection and both actual owners release normally");
}
