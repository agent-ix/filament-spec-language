// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-514 (FR-115): `run_clause`'s `Frame` selection over FR-108's
//! ConfigVersion unit, package and invocation fixtures. `attemptUpdate`'s
//! frame modifies exactly `versionNumber` and creates and deletes nothing.

use super::*;
use fsl_replay_spine::spine::{CallOutcome, CallRefusal, OperationName};
use filament_exact::Identifier;
use fsl_semantics::model::observation::{
    AdmissionFailure, AdmissionRecord, FrameChange, FrameWitness,
};

/// `text` as an identifier.
pub(super) fn identifier(text: &str) -> Identifier {
    Identifier::new(text).expect("an identifier")
}

/// `Config::ConfigVersion::<name>`.
fn operation(name: &str) -> OperationName {
    OperationName {
        model: identifier("Config"),
        object: identifier("ConfigVersion"),
        operation: identifier(name),
    }
}

/// One `config_history` object: `key` at `version`, naming `parent` when
/// `Some`.
pub(super) fn object(key: &str, version: i64, parent: Option<&str>) -> serde_json::Value {
    let parent = match parent {
        Some(parent) => json!({"present": {"reference": {
            "population": config_version_population_identity(), "key": parent,
        }}}),
        None => json!({"absent": {}}),
    };
    json!({
        "key": key, "type": config_version_type(),
        "fields": {"versionNumber": {"integer": version.to_string()}, "parent": parent},
    })
}

/// A pre or post snapshot holding `objects` in `config_history`.
pub(super) fn snapshot(
    label: &DocumentRef,
    observation: &str,
    objects: &[serde_json::Value],
) -> Vec<u8> {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": document_identity_json(label),
        "observation": observation,
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "populations": [{
            "population": config_version_population_identity(), "complete": true,
            "objects": objects,
        }],
    })
    .to_string()
    .into_bytes()
}

/// One invocation of `attemptUpdate` with self `child`, and its request.
pub(super) struct FrameInput {
    invocation: DocumentRef,
    pre: DocumentRef,
    post: DocumentRef,
    request: ClauseRunRequest,
}

/// Builds `pre_objects`/`post_objects`' snapshots and an invocation of
/// `attemptUpdate` over them, `edit` applied to the invocation document
/// before its digest is taken, into a `Frame` request selecting
/// `operation_name` over `request_builder`'s unit.
pub(super) fn frame_input(
    request_builder: fn(ClauseRunSelection) -> ClauseRunRequest,
    operation_name: &str,
    pre_objects: &[serde_json::Value],
    post_objects: &[serde_json::Value],
    edit: impl FnOnce(&mut serde_json::Value),
) -> FrameInput {
    let (pre, pre_bytes) =
        document_ref_and_bytes("frame-pre", |label| snapshot(label, "pre", pre_objects));
    let (post, post_bytes) =
        document_ref_and_bytes("frame-post", |label| snapshot(label, "post", post_objects));
    let (invocation, invocation_bytes) = document_ref_and_bytes("frame-invocation", |label| {
        let bytes = config_version_invocation_bytes(label, &pre, &post, "child");
        let mut document: serde_json::Value =
            serde_json::from_slice(&bytes).expect("the fixture is JSON");
        edit(&mut document);
        document.to_string().into_bytes()
    });
    let mut request = request_builder(ClauseRunSelection::Frame {
        operation: operation(operation_name),
        invocation: invocation.clone(),
    });
    request.snapshots.insert(pre.clone(), pre_bytes);
    request.snapshots.insert(post.clone(), post_bytes);
    request
        .invocations
        .insert(invocation.clone(), invocation_bytes);
    FrameInput {
        invocation,
        pre,
        post,
        request,
    }
}

/// changed-version: `child.versionNumber` moves from 2 to 3, nothing else
/// changes.
fn changed_version() -> FrameInput {
    frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 3, Some("root"))],
        |_| {},
    )
}

pub(super) fn run(input: FrameInput) -> super::super::ClauseRunReport {
    run_clause(input.request).expect("a well-formed request always reports")
}

/// The admission record of a stage-`admit` refusal or incomplete.
fn admit_record(report: &super::super::ClauseRunReport) -> &AdmissionRecord {
    match &report.disposition {
        ClauseDisposition::Admit(
            AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
        ) => record,
        other => panic!("expected an admit disposition, got {other:?}"),
    }
}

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
            ClauseDisposition::Evaluate(CallOutcome::Completed(super::super::CallValue::Boolean(
                true
            )))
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

/// FR-267-AC-11 and FR-115-AC-7: every frame change and its checked grant
/// survive the `/2` wire, and each assigned closed member is enforced.
#[trace("TC-514", "FR-267-AC-11", "FR-115-AC-7", "FR-109-AC-10", "FR-270-AC-5")]
#[test]
fn native_result_two_round_trips_complete_frame_witness() {
    use filament_checked::key::DeclarationKey;

    let mut report = run(frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 2, None)],
        |_| {},
    ));
    let ClauseDisposition::FrameViolation(base) = &report.disposition else {
        panic!("expected frame violation")
    };
    let base = base.as_ref().clone();
    let type_name = DeclarationKey {
        package: CONFIG_VERSION_PACKAGE_IDENTITY.to_owned(),
        node: config_version_type(),
    };
    let changes = [
        base.change.clone(),
        FrameChange::Created {
            object: "new-child".to_owned(),
            type_name: type_name.clone(),
            creates: vec![type_name.clone()],
        },
        FrameChange::Deleted {
            object: "child".to_owned(),
            type_name: type_name.clone(),
            deletes: vec![type_name.clone()],
        },
        FrameChange::Retyped {
            object: "child".to_owned(),
            pre_type: type_name.clone(),
            post_type: type_name,
        },
    ];
    for change in changes {
        let mut expected = base.clone();
        expected.change = change;
        report.disposition = ClauseDisposition::FrameViolation(Box::new(expected.clone()));
        let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
        let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(value["disposition"]["category"], "violation");
        assert_eq!(value["disposition"]["truth"], false);
        assert_eq!(value["basis"], "closed-scope");
        assert!(value.get("witness").is_none());
        assert!(value["disposition"].get("outcome").is_none());
        let wire = &value["disposition"]["refusal"]["frame_witness"];
        assert_eq!(wire["code"], "frame_violation");
        assert_eq!(wire["cause"], "unauthorized-change");
        assert_eq!(wire["population"], expected.population.as_str());
        assert_eq!(wire["invocation"]["identity"], expected.invocation.identity);
        assert_eq!(wire["pre"]["identity"], expected.pre.identity);
        assert_eq!(wire["post"]["identity"], expected.post.identity);
        let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
            fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
        else {
            panic!("clause result")
        };
        assert_eq!(read.frame_witness(), Some(&expected));
        assert!(!read.has_witness());
    }
}

/// FR-267-AC-11: a frame violation has a closed-scope basis and its frame
/// witness only inside the refusal; a separating witness cannot be grafted on.
#[trace("TC-514", "FR-267-AC-11")]
#[test]
fn native_result_two_frame_refuses_top_level_separating_witness() {
    let report = run(frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 2, None)],
        |_| {},
    ));
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let mut value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    value["basis"] = json!("decisive-counterexample");
    value["witness"] = super::witness::decisive_witness_wire();
    let error = fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&value).unwrap())
        .err()
        .expect("frame violation must refuse a top-level separating witness");
    assert!(error.to_string().contains("basis"), "{error}");
}

/// FR-267-AC-11: the reader refuses missing, malformed or misplaced frame
/// members, and names the edited member in its diagnostic.
#[trace("TC-514", "FR-267-AC-11")]
#[test]
fn native_result_two_refuses_broken_frame_witness_members() {
    let report = run(frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 2, None)],
        |_| {},
    ));
    let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
    let valid: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let path = ["disposition", "refusal", "frame_witness"];
    for member in [
        "code",
        "cause",
        "invocation",
        "pre",
        "post",
        "population",
        "change",
    ] {
        let mut edited = valid.clone();
        let witness = &mut edited[path[0]][path[1]][path[2]];
        witness.as_object_mut().unwrap().remove(member);
        let error = fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&edited).unwrap())
            .err()
            .expect("missing frame member must refuse");
        assert!(
            error.to_string().contains("frame_witness"),
            "{member}: {error}"
        );
    }
    for member in ["object", "field", "modifies"] {
        let mut edited = valid.clone();
        edited["disposition"]["refusal"]["frame_witness"]["change"]
            .as_object_mut()
            .unwrap()
            .remove(member);
        let error = fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&edited).unwrap())
            .err()
            .expect("missing change member must refuse");
        assert!(error.to_string().contains("change"), "{member}: {error}");
    }
    type MemberEdit = (&'static str, fn(&mut serde_json::Value));
    let edits: &[MemberEdit] = &[
        ("null", |v: &mut serde_json::Value| {
            v["disposition"]["refusal"]["frame_witness"]["pre"] = serde_json::Value::Null;
        }),
        ("extra", |v: &mut serde_json::Value| {
            v["disposition"]["refusal"]["frame_witness"]["extra"] = json!(true);
        }),
        ("wrong-code", |v: &mut serde_json::Value| {
            v["disposition"]["refusal"]["frame_witness"]["code"] = json!("other");
        }),
        ("wrong-cause", |v: &mut serde_json::Value| {
            v["disposition"]["refusal"]["frame_witness"]["cause"] = json!("other");
        }),
        ("bad-digest", |v: &mut serde_json::Value| {
            v["disposition"]["refusal"]["frame_witness"]["pre"]["digest"] = json!("bad");
        }),
        ("missing-key-node", |v: &mut serde_json::Value| {
            v["disposition"]["refusal"]["frame_witness"]["change"]["modifies"][0]
                .as_object_mut()
                .unwrap()
                .remove("node");
        }),
        ("extra-key-member", |v: &mut serde_json::Value| {
            v["disposition"]["refusal"]["frame_witness"]["change"]["modifies"][0]["extra"] =
                json!(true);
        }),
    ];
    for (name, edit) in edits {
        let mut edited = valid.clone();
        edit(&mut edited);
        let error = fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&edited).unwrap())
            .err()
            .expect("malformed frame witness must refuse");
        assert!(
            error.to_string().contains("frame_witness"),
            "{name}: {error}"
        );
    }
    let mut missing = valid.clone();
    missing["disposition"]["refusal"]
        .as_object_mut()
        .unwrap()
        .remove("frame_witness");
    assert!(
        fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&missing).unwrap())
            .err()
            .expect("missing frame witness must refuse")
            .to_string()
            .contains("frame_witness")
    );

    let other_bytes = fsl_replay_spine::spine::write_clause_run_result(&run(changed_version())).unwrap();
    let mut other: serde_json::Value = serde_json::from_slice(&other_bytes).unwrap();
    other["disposition"]["refusal"] = valid["disposition"]["refusal"].clone();
    assert!(
        fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&other).unwrap())
            .err()
            .expect("frame witness on success must refuse")
            .to_string()
            .contains("disposition.outcome")
    );
}

/// TC-1037 row 2's finding as a check-time witness: the evaluated `Link`
/// of `Pump-housing-Tank` at `p1`-`t1`, `removed`, in population `Q`.
fn link_witness(difference: fsl_semantics::model::observation::LinkDifference) -> FrameWitness {
    use filament_checked::key::DeclarationKey;
    use fsl_semantics::model::observation::SelectedObject;

    let [invocation, pre, post] = ["invocation", "pre", "post"].map(|name| DocumentRef {
        authority: "test".to_owned(),
        identity: name.to_owned(),
    });
    let end = |key: &str| SelectedObject {
        population: fsl_semantics::model::key::PopulationKey::decode("Q".to_owned()),
        key: key.to_owned(),
    };
    FrameWitness {
        code: fsl_foundation::diagnostic::Code::FrameViolation,
        cause: "unauthorized-change",
        invocation,
        pre,
        post,
        population: fsl_semantics::model::key::PopulationKey::decode("Q".to_owned()),
        change: FrameChange::Link {
            relationship: DeclarationKey {
                package: "orders".to_owned(),
                node: "Pump-housing-Tank".to_owned(),
            },
            difference,
            source: end("p1"),
            target: end("t1"),
            modifies: vec![DeclarationKey {
                package: "orders".to_owned(),
                node: "Pump/backup".to_owned(),
            }],
        },
    }
}

fn link_report(
    difference: fsl_semantics::model::observation::LinkDifference,
) -> super::super::ClauseRunReport {
    let mut report = run(changed_version());
    report.disposition = ClauseDisposition::FrameViolation(Box::new(link_witness(difference)));
    report
}

/// Routing pin (no criterion claimed): a link finding is a violation at `evaluate`, exit 10,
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

/// FR-267-AC-12 (TC-1037 row 13): a link finding writes the `link` change
/// with its closed members and reads back to the equal witness, for
/// `removed` and `added`.
#[trace("TC-1037", "FR-267-AC-12")]
#[test]
fn native_result_two_round_trips_a_link_change() {
    use fsl_semantics::model::observation::LinkDifference;

    for (difference, spelling) in [
        (LinkDifference::Removed, "removed"),
        (LinkDifference::Added, "added"),
    ] {
        let report = link_report(difference);
        let ClauseDisposition::FrameViolation(expected) = &report.disposition else {
            panic!("frame violation")
        };
        let bytes = fsl_replay_spine::spine::write_clause_run_result(&report).unwrap();
        let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(value["disposition"]["category"], "violation");
        assert_eq!(value["disposition"]["truth"], false);
        assert_eq!(value["basis"], "closed-scope");
        assert!(value.get("witness").is_none());
        assert!(value["disposition"].get("outcome").is_none());
        let wire = &value["disposition"]["refusal"]["frame_witness"];
        assert_eq!(wire["population"], "Q");
        assert_eq!(
            wire["change"],
            json!({
                "kind": "link",
                "relationship": {"package": "orders", "node": "Pump-housing-Tank"},
                "difference": spelling,
                "source": {"population": "Q", "key": "p1"},
                "target": {"population": "Q", "key": "t1"},
                "modifies": [{"package": "orders", "node": "Pump/backup"}],
            })
        );
        let fsl_replay_spine::spine::NativeRunResult::Clause(read) =
            fsl_replay_spine::spine::read_native_run_result(&bytes).unwrap()
        else {
            panic!("clause result")
        };
        assert_eq!(read.frame_witness(), Some(expected.as_ref()));
    }
}

/// FR-267-AC-12 (TC-1037 row 14): each independent edit of the `link`
/// document refuses with a diagnostic located at the frame witness.
#[trace("TC-1037", "FR-267-AC-12")]
#[test]
fn native_result_two_refuses_broken_link_changes() {
    use fsl_semantics::model::observation::LinkDifference;

    let bytes =
        fsl_replay_spine::spine::write_clause_run_result(&link_report(LinkDifference::Removed)).unwrap();
    let valid: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    type Edit = (String, Box<dyn Fn(&mut serde_json::Value)>);
    let mut edits: Vec<Edit> = Vec::new();
    for member in ["relationship", "difference", "source", "target", "modifies"] {
        edits.push((
            format!("remove {member}"),
            Box::new(move |v| {
                v["disposition"]["refusal"]["frame_witness"]["change"]
                    .as_object_mut()
                    .unwrap()
                    .remove(member);
            }),
        ));
    }
    edits.push((
        "source without population".to_owned(),
        Box::new(|v| {
            v["disposition"]["refusal"]["frame_witness"]["change"]["source"]
                .as_object_mut()
                .unwrap()
                .remove("population");
        }),
    ));
    edits.push((
        "target without key".to_owned(),
        Box::new(|v| {
            v["disposition"]["refusal"]["frame_witness"]["change"]["target"]
                .as_object_mut()
                .unwrap()
                .remove("key");
        }),
    ));
    edits.push((
        "unknown member".to_owned(),
        Box::new(|v| {
            v["disposition"]["refusal"]["frame_witness"]["change"]["extra"] = json!(true);
        }),
    ));
    edits.push((
        "difference moved".to_owned(),
        Box::new(|v| {
            v["disposition"]["refusal"]["frame_witness"]["change"]["difference"] = json!("moved");
        }),
    ));
    edits.push((
        "difference null".to_owned(),
        Box::new(|v| {
            v["disposition"]["refusal"]["frame_witness"]["change"]["difference"] =
                serde_json::Value::Null;
        }),
    ));
    edits.push((
        "bare-key source".to_owned(),
        Box::new(|v| {
            v["disposition"]["refusal"]["frame_witness"]["change"]["source"] = json!("p1");
        }),
    ));
    edits.push((
        "population is not the source's".to_owned(),
        Box::new(|v| {
            v["disposition"]["refusal"]["frame_witness"]["population"] = json!("Other");
        }),
    ));
    for (name, edit) in &edits {
        let mut edited = valid.clone();
        edit(&mut edited);
        let error = fsl_replay_spine::spine::read_native_run_result(&serde_json::to_vec(&edited).unwrap())
            .err()
            .expect("a broken link change must refuse");
        assert!(
            error.to_string().contains("frame_witness"),
            "{name}: {error}"
        );
    }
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

/// TC-514 step 2 (FR-115 Behavior, "the created or deleted object and its
/// type"): a post that drops `c2` from `config_history` is a violation
/// whose witness names the deletion of `c2` against the frame's empty
/// `deletes`.
#[trace("TC-514", "FR-115-AC-2", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-1")]
#[test]
fn a_deletion_outside_the_frame_is_a_violation_naming_it() {
    let report = run(frame_input(
        config_version_request,
        "attemptUpdate",
        &[
            object("root", 1, None),
            object("child", 2, Some("root")),
            object("c2", 3, Some("root")),
        ],
        &[object("root", 1, None), object("child", 2, Some("root"))],
        |_| {},
    ));
    let ClauseDisposition::FrameViolation(witness) = &report.disposition else {
        panic!("expected FrameViolation, got {:?}", report.disposition);
    };
    let FrameChange::Deleted {
        object,
        type_name,
        deletes,
    } = &witness.change
    else {
        panic!("expected a deletion, got {:?}", witness.change);
    };
    assert_eq!(object, "c2");
    assert_eq!(type_name.node, config_version_type());
    assert!(deletes.is_empty(), "{deletes:?}");
    assert_eq!(report.disposition.category().exit_code(), 10);
}

/// TC-514 step 2 (FR-115 Behavior, checks 1 and 3 to 10 with `self`
/// required in the pre snapshot only): a post that deletes `child`, the
/// invocation's `self`, admits and is a violation naming the deletion of
/// `child` against the frame's empty `deletes`, never a `wrong-role-mapping`
/// refusal over `self`'s absence from post.
#[trace("TC-514", "FR-115-AC-2", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-1")]
#[test]
fn a_deletion_of_self_outside_the_frame_is_a_violation_naming_it() {
    let report = run(frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None)],
        |_| {},
    ));
    let ClauseDisposition::FrameViolation(witness) = &report.disposition else {
        panic!("expected FrameViolation, got {:?}", report.disposition);
    };
    let FrameChange::Deleted {
        object, deletes, ..
    } = &witness.change
    else {
        panic!("expected a deletion, got {:?}", witness.change);
    };
    assert_eq!(object, "child");
    assert!(deletes.is_empty(), "{deletes:?}");
}

/// TC-514 step 2 (FR-115-AC-2): changed-version declaring `created:
/// [child]` disagrees with the computed empty delta: `evaluate`, `refusal`,
/// `population_delta_mismatch`/`delta-disagreement`, exit 20.
#[trace("TC-514", "FR-115-AC-2", "FSpec-V1-EXPR-022", "FSpec-FR-013-AC-2")]
#[test]
fn a_disagreeing_declared_delta_refuses_at_evaluate() {
    let report = run(frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 3, Some("root"))],
        |document| {
            document["created"] = json!([{
                "population": config_version_population_identity(), "key": "child",
            }]);
        },
    ));
    let ClauseDisposition::Evaluate(CallOutcome::Refused(refusal)) = &report.disposition else {
        panic!(
            "expected Evaluate(Refused(_)), got {:?}",
            report.disposition
        );
    };
    let code = match refusal {
        CallRefusal::Record { code, .. } | CallRefusal::Family { code, .. } => code,
    };
    assert_eq!(
        (code.code(), code.cause()),
        ("population_delta_mismatch", "delta-disagreement")
    );
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Refusal
    );
    assert_eq!(report.disposition.category().exit_code(), 20);
}

/// TC-514 step 3 (FR-115-AC-3): labels, model and
/// operation each refuse at `admit`, and none reaches `evaluate`.
#[trace("TC-514", "FR-115-AC-3")]
#[test]
fn stale_or_mismatched_documents_refuse_at_admit() {
    // Another `model` identity in the invocation document.
    let other_model = frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 3, Some("root"))],
        |document| {
            document["model"]["identity"] = json!("test/other-model");
        },
    );
    // An invocation of `probe`, not `attemptUpdate`.
    let probe = frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 3, Some("root"))],
        |document| document["operation"] = json!("probe"),
    );

    for (input, code, cause) in [
        (
            other_model,
            "invalid_model_binding",
            "wrong-model-selection",
        ),
        (probe, "wrong_snapshot", "wrong-invocation"),
    ] {
        let report = run(input);
        assert_eq!(report.disposition.stage(), ClauseRunStage::Admit, "{cause}");
        let record = admit_record(&report);
        assert_eq!(
            (record.catalog.code(), record.catalog.cause()),
            (code, cause)
        );
    }
}

/// TC-514 step 4 (FR-115-AC-4): `Config::ConfigVersion::missing`, and
/// `probe`, a package operation no clause or attempt names, each refuse
/// `select`, `missing_declaration`/`missing-name`.
#[trace("TC-514", "FR-115-AC-4")]
#[test]
fn an_unknown_or_unnamed_operation_refuses_at_select() {
    fn probe_request(selection: ClauseRunSelection) -> ClauseRunRequest {
        let (unit, packages) =
            config_version_unit_and_packages_for(config_version_step3_domain_document());
        config_version_request_for(unit, packages, "frame-probe.native", selection)
    }
    let missing = changed_version();
    let mut missing_request = missing.request;
    missing_request.selection = ClauseRunSelection::Frame {
        operation: operation("missing"),
        invocation: missing.invocation,
    };
    let unnamed = frame_input(
        probe_request,
        "probe",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 2, Some("root"))],
        |_| {},
    );
    for (request, name) in [
        (missing_request, "Config::ConfigVersion::missing"),
        (unnamed.request, "Config::ConfigVersion::probe"),
    ] {
        let report = run_clause(request).expect("reports");
        let ClauseDisposition::MissingName { name: reported } = &report.disposition else {
            panic!("expected MissingName, got {:?}", report.disposition);
        };
        assert_eq!(reported, name);
        assert_eq!(report.disposition.stage(), ClauseRunStage::Select);
        assert_eq!(
            report.disposition.category().exit_code(),
            fsl_foundation::diagnostic::Code::MissingDeclaration
                .category()
                .exit_code()
        );
    }
}

/// TC-514 step 4 (FR-115-AC-4): changed-version with its pre snapshot
/// removed from the provision reports `admit`, `incomplete`,
/// `unavailable_observation`, never a violation.
#[trace(
    "TC-514",
    "FR-115-AC-4",
    "FSpec-V1-EXPR-022",
    "FSpec-FR-013-AC-4",
    "FSpec-FR-012-AC-2"
)]
#[test]
fn an_absent_pre_snapshot_is_incomplete_not_a_violation() {
    let mut input = changed_version();
    input.request.snapshots.remove(&input.pre);
    let report = run(input);
    assert!(
        matches!(
            report.disposition,
            ClauseDisposition::Admit(AdmissionFailure::Incomplete(_))
        ),
        "{:?}",
        report.disposition
    );
    assert_eq!(
        admit_record(&report).catalog.code(),
        "unavailable_observation"
    );
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
}

/// TC-514 step 5 (FR-115-AC-5): running one `Frame` request twice gives
/// equal reports, including usage.
#[trace("TC-514", "FR-115-AC-5")]
#[test]
fn a_frame_run_is_deterministic() {
    let first = run(changed_version());
    let second = run(changed_version());
    assert_eq!(format!("{first:?}"), format!("{second:?}"));
    assert_eq!(
        first.usage.admission_consumed,
        second.usage.admission_consumed
    );
    assert!(first.usage.admission_consumed.document_bytes > 0);
}

/// TC-514 step 4 (FR-115-AC-4): `Frame` on `Nope::ConfigVersion::attemptUpdate`,
/// whose alias no `model` declaration binds, and on
/// `Config::Missing::attemptUpdate`, whose type the selected package does
/// not declare, each refuse `select`, `missing_declaration`/`missing-name`.
#[trace("TC-514", "FR-115-AC-4")]
#[test]
fn an_unresolved_model_alias_or_object_type_refuses_at_select() {
    for (model, object, name) in [
        (
            "Nope",
            "ConfigVersion",
            "Nope::ConfigVersion::attemptUpdate",
        ),
        ("Config", "Missing", "Config::Missing::attemptUpdate"),
    ] {
        let mut input = changed_version();
        input.request.selection = ClauseRunSelection::Frame {
            operation: OperationName {
                model: identifier(model),
                object: identifier(object),
                operation: identifier("attemptUpdate"),
            },
            invocation: input.invocation,
        };
        let report = run_clause(input.request).expect("reports");
        let ClauseDisposition::MissingName { name: reported } = &report.disposition else {
            panic!("expected MissingName, got {:?}", report.disposition);
        };
        assert_eq!(reported, name);
        assert_eq!(report.disposition.stage(), ClauseRunStage::Select);
        assert_eq!(
            report.disposition.category().exit_code(),
            fsl_foundation::diagnostic::Code::MissingDeclaration
                .category()
                .exit_code()
        );
    }
}

/// TC-514 step 6 (FR-115-AC-6, ADR-017 PF-3): over a package where `Sub`
/// specializes `ConfigVersion` and declares no operation, the resolver
/// takes `Config::Sub::attemptUpdate` to `Sub`'s declaration key in the
/// `Config` package, and that selection picks `ConfigVersion`'s frame, the
/// operation's declaring type, with `Sub` as the context.
#[trace("TC-514", "FR-115-AC-6")]
#[test]
fn an_inherited_operation_selects_its_declaring_frame_through_the_resolver() {
    let (unit, packages) =
        config_version_unit_and_packages_for(config_version_domain_document_with_sub());
    let compiled = compile_config_version_unit(&unit, &packages);
    let graph = compiled.package.checker_record();
    let resolve = |object: &str| {
        graph
            .resolve_operation(
                &identifier("Config"),
                &identifier(object),
                &identifier("attemptUpdate"),
            )
            .unwrap_or_else(|| panic!("Config::{object} resolves"))
    };
    let via_sub = resolve("Sub");
    let via_config_version = resolve("ConfigVersion");

    assert_eq!(
        via_sub.object(),
        &filament_checked::key::DeclarationKey {
            package: CONFIG_VERSION_PACKAGE_IDENTITY.to_owned(),
            node: format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/Sub"),
        }
    );
    assert_eq!(via_sub.operation().as_str(), "attemptUpdate");

    let (sub, sub_frame) = graph
        .operation_frame(&via_sub)
        .expect("Sub inherits attemptUpdate's frame");
    let (config_version, declaring_frame) = graph
        .operation_frame(&via_config_version)
        .expect("ConfigVersion declares attemptUpdate");
    assert_ne!(sub, config_version, "the context is Sub itself");
    assert_eq!(sub_frame, declaring_frame);
    assert_eq!(*sub_frame.operation().declaring(), config_version);
}

/// TC-514 step 6 (FR-115-AC-6): a unit selecting two domain packages that
/// both declare `ConfigVersion`, as `Config` and `Copy`. Each alias
/// resolves `ConfigVersion` to its own package's declaration key and
/// selects that package's `attemptUpdate` frame.
#[trace("TC-514", "FR-115-AC-6")]
#[test]
fn each_model_alias_resolves_its_own_packages_object_type() {
    const COPY_PACKAGE_IDENTITY: &str = "test/config-copy";
    let original = config_version_domain_document();
    let copy = String::from_utf8(original.clone())
        .expect("the document is UTF-8")
        .replace(CONFIG_VERSION_PACKAGE_IDENTITY, COPY_PACKAGE_IDENTITY)
        .into_bytes();
    let (unit, mut packages) = config_version_unit_and_packages_for(original);
    let copy_packages = fsl_model_intake::package_input([copy.as_slice()]).unwrap();
    assert_eq!(copy_packages.iter().count(), 1, "one supplied document");
    let (header, declarations) = unit
        .split_once("invariant ParentOrder")
        .expect("the unit declares ParentOrder after its selections");
    let unit = format!(
        "{header}model Copy = {COPY_PACKAGE_IDENTITY:?};\n\
         invariant ParentOrder{declarations}\
         post CopyUnchanged using v on Copy::ConfigVersion::attemptUpdate {{ \
         self.versionNumber = pre(self.versionNumber) }}\n"
    );
    packages
        .append(copy_packages)
        .expect("package identities do not overlap");
    let compiled = compile_config_version_unit(&unit, &packages);
    let graph = compiled.package.checker_record();

    let mut frames = Vec::new();
    for (alias, package) in [
        ("Config", CONFIG_VERSION_PACKAGE_IDENTITY),
        ("Copy", COPY_PACKAGE_IDENTITY),
    ] {
        let selection = graph
            .resolve_operation(
                &identifier(alias),
                &identifier("ConfigVersion"),
                &identifier("attemptUpdate"),
            )
            .unwrap_or_else(|| panic!("{alias}::ConfigVersion resolves"));
        assert_eq!(
            selection.object(),
            &filament_checked::key::DeclarationKey {
                package: package.to_owned(),
                node: format!("ix://{package}/ConfigVersion"),
            },
            "{alias} resolves in its own package"
        );
        let (_, frame) = graph
            .operation_frame(&selection)
            .unwrap_or_else(|| panic!("{alias}'s attemptUpdate has a frame"));
        frames.push(frame.frame());
    }
    assert_ne!(frames[0], frames[1], "each package's own frame");
}
