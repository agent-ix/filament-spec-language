// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native plan identity reading at input-sized depth.

use fsl_package::write_verification_plan;
use fsl_package::{
    emit_verification_plans, read_verification_plan, VerificationPlan,
    VerificationPlanNodeIdentity, VerificationPlanPathSegment, VerificationPlanRefusal,
};
use ix_trace_rs::trace;

use super::{checked, SOURCE_WITH_PLAN};

fn deep_document(plan: &mut VerificationPlan, depth: usize) -> String {
    let marker = VerificationPlanNodeIdentity {
        package: "unique-native-stack-marker".into(),
        path: Vec::new(),
        ordinal: 0,
    };
    plan.nodes[0].claim.node = marker.clone();
    let marker = serde_json::to_string(&marker).expect("shallow identity writes");
    let document = serde_json::to_string(plan).expect("shallow plan writes");
    let mut identity = String::new();
    for _ in 0..depth {
        identity.push_str("{\"package\":\"p\",\"path\":[\"position\",");
    }
    identity.push_str("{\"package\":\"leaf\",\"path\":[],\"ordinal\":18446744073709551615}");
    for _ in 0..depth {
        identity.push_str("],\"ordinal\":0}");
    }
    document.replacen(&marker, &identity, 1)
}

#[trace("FR-753-AC-3", "FR-753-AC-5")]
#[test]
fn native_reader_admits_a_deep_identity_and_preserves_its_leaf() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let package = checked(SOURCE_WITH_PLAN);
            let mut plans = emit_verification_plans(
                &package,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("checked plan emits");
            let document = deep_document(&mut plans[0], 100_000);
            let decoded = read_verification_plan(&package, document.as_bytes())
                .expect("native reader admits an input-sized identity");
            let mut node = &decoded.nodes[0].claim.node;
            let mut depth = 0;
            while let [VerificationPlanPathSegment::Name(name), VerificationPlanPathSegment::Node(child)] =
                node.path.as_slice()
            {
                assert_eq!(name, "position");
                node = child;
                depth += 1;
            }
            assert_eq!(depth, 100_000);
            assert_eq!(node.package, "leaf");
            assert_eq!(node.ordinal, u64::MAX);
        })
        .expect("small-stack worker starts")
        .join()
        .expect("native read and normal owner cleanup complete");
}

#[trace("FR-753-AC-3", "FR-753-AC-5")]
#[test]
fn native_reader_retains_closed_shape_scalars_and_refusal_precedence() {
    let package = checked(SOURCE_WITH_PLAN);
    let plans = emit_verification_plans(
        &package,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("checked plan emits");
    let value = serde_json::to_value(&plans[0]).expect("shallow plan converts");
    let bytes = serde_json::to_vec(&value).expect("shallow JSON writes");
    assert_eq!(
        read_verification_plan(&package, &bytes).expect("native read"),
        plans[0]
    );
    for ordinal in [
        serde_json::Value::Null,
        true.into(),
        1.5.into(),
        (-1).into(),
        "0".into(),
    ] {
        let mut malformed = value.clone();
        malformed["nodes"][0]["claim"]["node"]["ordinal"] = ordinal;
        let bytes = serde_json::to_vec(&malformed).expect("malformed shape writes");
        assert!(serde_json::from_slice::<VerificationPlan>(&bytes).is_err());
        assert!(matches!(
            read_verification_plan(&package, &bytes),
            Err(VerificationPlanRefusal::InvalidDocument { .. })
        ));
    }
    for field in ["package", "path", "ordinal"] {
        let mut malformed = value.clone();
        malformed["package"] = "wrong-package".into();
        malformed["nodes"][0]["claim"]["node"]
            .as_object_mut()
            .expect("identity object")
            .remove(field);
        assert!(matches!(
            read_verification_plan(
                &package,
                &serde_json::to_vec(&malformed).expect("JSON writes")
            ),
            Err(VerificationPlanRefusal::InvalidDocument { .. })
        ));
    }
    let mut wrong = value;
    wrong["package"] = "wrong-package".into();
    wrong["edges"][0]["to"] = "missing-step".into();
    assert!(matches!(
        read_verification_plan(&package, &serde_json::to_vec(&wrong).expect("JSON writes")),
        Err(VerificationPlanRefusal::PackageIdentityMismatch { .. })
    ));
}

#[trace("FR-753-AC-3", "FR-356-AC-14")]
#[test]
fn native_writer_keeps_the_existing_ordered_plan_bytes() {
    let package = checked(SOURCE_WITH_PLAN);
    let mut plans = emit_verification_plans(
        &package,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("checked plan emits");
    plans[0].nodes[0]
        .claim
        .node
        .path
        .push(VerificationPlanPathSegment::Name("escaped\"\\\n🦀".into()));
    let expected = serde_json::to_vec(&plans[0]).expect("shallow generic writer works");
    let actual = write_verification_plan(&plans[0]).expect("native writer works");
    assert_eq!(actual, expected);
    assert_eq!(
        read_verification_plan(&package, &actual).expect("native reader accepts native output"),
        plans[0]
    );
}

#[trace("FR-753-AC-3", "FR-356-AC-14")]
#[test]
fn native_writer_keeps_deep_identity_bytes_and_the_generic_boundary_explicit() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let package = checked(SOURCE_WITH_PLAN);
            let mut plans = emit_verification_plans(
                &package,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("checked plan emits");
            let document = deep_document(&mut plans[0], 100_000);
            let decoded = read_verification_plan(&package, document.as_bytes())
                .expect("native reader accepts deep identity");
            let bytes =
                write_verification_plan(&decoded).expect("native identity projection finishes");
            assert_eq!(bytes, document.as_bytes());
            assert!(
                serde_json::from_slice::<VerificationPlan>(&bytes).is_err(),
                "the unchanged generic Serde entry is still a named residual"
            );
        })
        .expect("small-stack worker starts")
        .join()
        .expect("native byte projection and normal owner cleanup finish");
}
