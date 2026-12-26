// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole frame assertions spanning clause and outcome owners.
use crate::clause_request_fixture::config_version_request;
use crate::config_version_fixture::{config_version_type, config_version_population_identity};
use crate::frame_fixture::{changed_version, frame_input, link_report, object, run};
use fsl_replay_clause::spine::clause::{ClauseDisposition};
use fsl_replay_spine::spine::{CallOutcome, ClauseRunStage};
use fsl_semantics::model::observation::FrameChange;
use ix_trace_rs::trace;
/// TC-514 step 1 (FR-115-AC-1): changed-version, whose post changes only
/// `child.versionNumber`, reports `evaluate`, `success`, `truth: true`,
/// exit 0.
#[trace("TC-514", "FR-115-AC-1", "FSpec-V1-EXPR-022")]
#[test]
fn a_frame_respecting_invocation_succeeds() {
    let input = changed_version();
    let report = run(input);
    assert!(
        matches!(
            report.disposition,
            ClauseDisposition::Evaluate(CallOutcome::Completed(
                fsl_replay_spine::spine::CallValue::Boolean(true)
            ))
        ),
        "{:?}",
        report.disposition
    );
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Success
    );
    assert_eq!(report.disposition.truth(), Some(true));
    assert_eq!(report.disposition.category().exit_code(), 0);
    let item = crate::OutcomeItem::from_clause_run(
        crate::RequestIndex::new(0),
        "Config::ConfigVersion::attemptUpdate",
        &report,
    )
    .expect("frame-conforming run is an outcome item");
    let item = serde_json::to_value(item).expect("outcome item serializes");
    assert!(item.get("witness").is_none());
}

/// TC-514 step 2 (FR-115-AC-2): forbidden-parent-change (post sets
/// `child.parent` absent) is a violation with a witness naming `child`,
/// `parent` and the frame's `modifies`, cause
/// `frame_violation`/`unauthorized-change` -- never a refusal.
#[trace("TC-514", "FR-115-AC-2", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-1")]
#[test]
fn a_change_outside_the_frame_is_a_violation_with_its_witness() {
    let input = frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 2, None)],
        |_| {},
    );
    let (invocation, pre, post) = (
        input.invocation.clone(),
        input.pre.clone(),
        input.post.clone(),
    );
    let report = run(input);
    let ClauseDisposition::FrameViolation(witness) = &report.disposition else {
        panic!("expected FrameViolation, got {:?}", report.disposition);
    };
    assert_eq!(
        witness.code,
        fsl_foundation::diagnostic::Code::FrameViolation
    );
    assert_eq!(witness.code.as_str(), "frame_violation");
    assert_eq!(witness.cause, "unauthorized-change");
    assert_eq!(
        (&witness.invocation, &witness.pre, &witness.post),
        (&invocation, &pre, &post)
    );
    assert_eq!(
        witness.population.as_str(),
        config_version_population_identity()
    );
    let FrameChange::FieldWrite {
        object,
        field,
        modifies,
    } = &witness.change
    else {
        panic!("expected a field write, got {:?}", witness.change);
    };
    assert_eq!((object.as_str(), field.as_str()), ("child", "parent"));
    let modifies: Vec<&str> = modifies.iter().map(|key| key.node.as_str()).collect();
    assert_eq!(
        modifies,
        [format!("{}/versionNumber", config_version_type())]
    );
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    assert_eq!(report.disposition.truth(), Some(false));
    assert_eq!(report.disposition.category().exit_code(), 10);

    let item = crate::OutcomeItem::from_clause_run(
        crate::RequestIndex::new(0),
        "Config::ConfigVersion::attemptUpdate",
        &report,
    )
    .expect("frame violation is an outcome item");
    let item = serde_json::to_value(item).expect("outcome item serializes");
    assert_eq!(item["cause"]["code"], "frame_violation");
    assert_eq!(item["cause"]["kind"], "unauthorized-change");
    assert_eq!(item["witness"]["change"]["kind"], "field_write");
    assert_eq!(item["witness"]["change"]["object"], "child");
    assert_eq!(item["witness"]["change"]["field"], "parent");
    assert_eq!(item["witness"]["before"], "root");
    assert_eq!(item["witness"]["after"], "absent");
}
/// carrying its witness (TC-1037 row 2).
#[test]
fn a_link_finding_routes_to_a_violation_with_exit_ten() {
    use fsl_semantics::model::observation::LinkDifference;

    let report = link_report(LinkDifference::Removed);
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    assert_eq!(report.disposition.truth(), Some(false));
    assert_eq!(report.disposition.category().exit_code(), 10);
    let item = crate::OutcomeItem::from_clause_run(
        crate::RequestIndex::new(0),
        "Orders::Order::charge",
        &report,
    )
    .expect("frame violation is an outcome item");
    let item = serde_json::to_value(item).expect("outcome item serializes");
    assert_eq!(item["witness"]["change"]["kind"], "link");
    assert_eq!(
        item["witness"]["change"]["relationship"]["node"],
        "Pump-housing-Tank"
    );
    assert_eq!(item["witness"]["change"]["source"]["key"], "p1");
    assert_eq!(item["witness"]["change"]["target"]["key"], "t1");
}
/// TC-514 step 2 (FR-115-AC-2): a post that adds `c2` to `config_history`
/// is a violation whose witness names the creation of `c2` against the
/// frame's empty `creates`.
#[trace("TC-514", "FR-115-AC-2", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-1")]
#[test]
fn a_creation_outside_the_frame_is_a_violation_naming_it() {
    let report = run(frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[
            object("root", 1, None),
            object("child", 2, Some("root")),
            object("c2", 3, Some("root")),
        ],
        |_| {},
    ));
    let ClauseDisposition::FrameViolation(witness) = &report.disposition else {
        panic!("expected FrameViolation, got {:?}", report.disposition);
    };
    let FrameChange::Created {
        object,
        type_name,
        creates,
    } = &witness.change
    else {
        panic!("expected a creation, got {:?}", witness.change);
    };
    assert_eq!(object, "c2");
    assert_eq!(type_name.node, config_version_type());
    assert!(creates.is_empty(), "{creates:?}");
    assert_eq!(report.disposition.category().exit_code(), 10);
    let item = crate::OutcomeItem::from_clause_run(
        crate::RequestIndex::new(0),
        "Config::ConfigVersion::attemptUpdate",
        &report,
    )
    .expect("frame violation is an outcome item");
    let item = serde_json::to_value(item).expect("outcome item serializes");
    assert_eq!(item["witness"]["change"]["kind"], "created");
    assert_eq!(item["witness"]["change"]["object"], "c2");
}
