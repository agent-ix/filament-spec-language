// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-012-AC-6, FR-012-AC-7 and FR-013-AC-3 over `run_clause`: an
//! operation parameter keeps the invocation-supplied value in a
//! precondition and in a postcondition, a `pre` that holds a parameter
//! beside an eligible state read keeps that value, and a frame the
//! invocation document carries is not the selected frame.
//!
//! The fixture adds `bump(expectedVersion: VersionNumber)` to the
//! ConfigVersion package: it modifies `versionNumber`, creates and deletes
//! nothing. One invocation supplies `expectedVersion = 1` on `child`, whose
//! `versionNumber` is 1 in the pre snapshot and 2 in the post snapshot.

use super::frame::{identifier, object, snapshot};
use super::*;
use fsl_replay_spine::spine::OperationName;
use fsl_semantics::model::observation::{AdmissionFailure, FrameChange};

const BUMP_CLAUSES: &str = "\
    pre PreMatches using v on Config::ConfigVersion::bump { \
    self.versionNumber = expectedVersion }\n\
    post PostMatches using v on Config::ConfigVersion::bump { \
    self.versionNumber = expectedVersion }\n\
    post ParamUnderPre using v on Config::ConfigVersion::bump { \
    pre(self.versionNumber = expectedVersion) }\n";

const OPTIONAL_BUMP_CLAUSES: &str = "\
    pre OptionalPresent using v on Config::ConfigVersion::bump { \
    present(expectedVersion) }\n";

fn bump_operation(presence: &str) -> serde_json::Value {
    let config_version = config_version_type();
    let operation_identity = format!("{config_version}/bump");
    let parameter_identity = format!("{operation_identity}/expectedVersion");
    json!({
        "identity": operation_identity,
        "name": "bump",
        "params": [{
            "identity": parameter_identity,
            "name": "expectedVersion",
            "typeRef": version_number_type(),
            "presence": presence,
            "nullable": false,
            "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": {
                "generated": {
                    "generatorIdentity": parameter_identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [parameter_identity],
                }
            },
        }],
        "pre": [],
        "post": [],
        "origin": {
            "source": {
                "sourceIdentity": format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/spec"),
                "path": "spec.fspec",
                "startLine": 1,
                "startColumn": 1,
            },
        },
        "frame": {
            "modifies": [format!("{config_version}/versionNumber")],
            "creates": [],
            "deletes": [],
        },
    })
}

fn bump_unit_and_packages() -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let document = config_version_domain_document_with_operations(vec![bump_operation("required")]);
    let (unit, packages) = config_version_unit_and_packages_for(document);
    (format!("{unit}{BUMP_CLAUSES}"), packages)
}

fn optional_bump_unit_and_packages() -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let document = config_version_domain_document_with_operations(vec![bump_operation("optional")]);
    let (unit, packages) = config_version_unit_and_packages_for(document);
    (format!("{unit}{OPTIONAL_BUMP_CLAUSES}"), packages)
}

fn bump_request(selection: ClauseRunSelection) -> ClauseRunRequest {
    let (unit, packages) = bump_unit_and_packages();
    config_version_request_for(unit, packages, "invocation-parameters.native", selection)
}

fn optional_bump_request(selection: ClauseRunSelection) -> ClauseRunRequest {
    let (unit, packages) = optional_bump_unit_and_packages();
    config_version_request_for(
        unit,
        packages,
        "optional-invocation-parameters.native",
        selection,
    )
}

/// The documents of one `bump` invocation: `child` at 1 before and 2 after,
/// `expectedVersion = 1`, `edit` applied to the invocation document before
/// its digest is taken.
struct BumpInvocation {
    invocation: DocumentRef,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    invocations: fsl_semantics::model::observation::DocumentProvision,
}

fn bump_invocation(
    post_child_version: i64,
    edit: impl FnOnce(&mut serde_json::Value),
) -> BumpInvocation {
    let model_snapshot = |label: &DocumentRef, observation: &str, child_version: i64| {
        let document: serde_json::Value = serde_json::from_slice(&snapshot(
            label,
            observation,
            &[
                object("root", 1, None),
                object("child", child_version, Some("root")),
            ],
        ))
        .expect("the fixture is JSON");
        document.to_string().into_bytes()
    };
    let (pre, pre_bytes) =
        document_ref_and_bytes("bump-pre", |label| model_snapshot(label, "pre", 1));
    let (post, post_bytes) = document_ref_and_bytes("bump-post", |label| {
        model_snapshot(label, "post", post_child_version)
    });
    let (invocation, invocation_bytes) = document_ref_and_bytes("bump-invocation", |label| {
        let mut document: serde_json::Value = serde_json::from_slice(
            &config_version_invocation_bytes(label, &pre, &post, "child"),
        )
        .expect("the fixture is JSON");
        document["operation"] = json!("bump");
        document["parameters"] = json!({"expectedVersion": {"integer": "1"}});
        document["result"] = serde_json::Value::Null;
        edit(&mut document);
        document.to_string().into_bytes()
    });
    BumpInvocation {
        invocation: invocation.clone(),
        snapshots: BTreeMap::from([(pre.clone(), pre_bytes), (post.clone(), post_bytes)]),
        invocations: BTreeMap::from([(invocation.clone(), invocation_bytes)]),
    }
}

fn run_bump(
    input: BumpInvocation,
    selection: impl FnOnce(DocumentRef) -> ClauseRunSelection,
) -> super::super::ClauseRunReport {
    let mut request = bump_request(selection(input.invocation));
    request.snapshots.extend(input.snapshots);
    request.invocations.extend(input.invocations);
    run_clause(request).expect("a well-formed request always reports")
}

fn run_optional_bump(
    input: BumpInvocation,
    selection: impl FnOnce(DocumentRef) -> ClauseRunSelection,
) -> super::super::ClauseRunReport {
    let mut request = optional_bump_request(selection(input.invocation));
    request.snapshots.extend(input.snapshots);
    request.invocations.extend(input.invocations);
    run_clause(request).expect("a well-formed optional invocation always reports")
}

fn run_optional_presence(input: BumpInvocation) -> super::super::ClauseRunReport {
    run_optional_bump(input, |invocation| {
        ClauseRunSelection::Clause(config_version_invocation_selection(
            "OptionalPresent",
            invocation,
        ))
    })
}

fn run_clause_over(input: BumpInvocation, clause: &str) -> super::super::ClauseRunReport {
    run_bump(input, |invocation| {
        ClauseRunSelection::Clause(config_version_invocation_selection(clause, invocation))
    })
}

/// FSpec FR-012-AC-6: the parameter keeps `expectedVersion = 1` in the
/// precondition, which reads `self.versionNumber` = 1 from the pre
/// snapshot (true), and in the postcondition, which reads 2 from the post
/// snapshot (false). Had either clause read the other observation's value
/// of the parameter, or a field of that name, the verdicts would swap.
#[trace("FSpec-V1-EXPR-019", "FSpec-V1-EXPR-020", "FSpec-FR-012-AC-6")]
#[test]
fn an_operation_parameter_keeps_the_invocation_value_in_a_precondition_and_a_postcondition() {
    let precondition = run_clause_over(bump_invocation(2, |_| {}), "PreMatches");
    assert!(boolean_disposition(&precondition.disposition));
    let postcondition = run_clause_over(bump_invocation(2, |_| {}), "PostMatches");
    assert!(!boolean_disposition(&postcondition.disposition));
    // Control: a post snapshot that still holds 1 makes the postcondition
    // true, so the verdict follows the observation, not a constant.
    let unchanged = run_clause_over(bump_invocation(1, |_| {}), "PostMatches");
    assert!(boolean_disposition(&unchanged.disposition));
}

/// FSpec FR-012-AC-7: `pre` applied to an expression that holds the
/// parameter beside an eligible state read keeps the parameter's
/// invocation-supplied value: `pre(self.versionNumber = expectedVersion)`
/// compares the pre value 1 with the supplied 1 (true) even though the post
/// snapshot holds 2, and with a supplied 2 it is false.
#[trace("FSpec-V1-EXPR-020", "FSpec-FR-012-AC-7")]
#[test]
fn pre_over_an_expression_holding_a_parameter_keeps_the_parameter_value() {
    let kept = run_clause_over(bump_invocation(2, |_| {}), "ParamUnderPre");
    assert!(boolean_disposition(&kept.disposition));
    let other_value = run_clause_over(
        bump_invocation(2, |document| {
            document["parameters"] = json!({"expectedVersion": {"integer": "2"}});
        }),
        "ParamUnderPre",
    );
    assert!(!boolean_disposition(&other_value.disposition));
}

/// FR-106 check 10 through `run_clause`: an optional operation argument
/// accepts present, explicit absent, and omission (which binds the same
/// absent value); a bare value has the wrong kind. Required parameters remain
/// mandatory. Each refusal's `path` points at the parameter.
#[test]
fn optional_operation_parameters_admit_present_absent_and_omitted_values() {
    let present = run_optional_presence(bump_invocation(2, |document| {
        document["parameters"] = json!({
            "expectedVersion": {"present": {"integer": "1"}}
        });
    }));
    assert!(boolean_disposition(&present.disposition));

    let explicit_absent = run_optional_presence(bump_invocation(2, |document| {
        document["parameters"] = json!({"expectedVersion": {"absent": {}}});
    }));
    let omitted = run_optional_presence(bump_invocation(2, |document| {
        document["parameters"] = json!({});
    }));
    assert!(!boolean_disposition(&explicit_absent.disposition));
    assert!(!boolean_disposition(&omitted.disposition));

    let bare = run_optional_presence(bump_invocation(2, |document| {
        document["parameters"] = json!({"expectedVersion": {"integer": "1"}});
    }));
    let ClauseDisposition::Admit(AdmissionFailure::Refused(record)) = &bare.disposition else {
        panic!(
            "expected a wrong-kind admission refusal, got {:?}",
            bare.disposition
        );
    };
    assert_eq!(record.catalog.cause(), "wrong-value-kind");
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("expectedVersion")
    );
    assert_eq!(
        record.fields.get("path").map(String::as_str),
        Some("/parameters/expectedVersion")
    );

    let required = run_bump(
        bump_invocation(2, |document| {
            document["parameters"] = json!({});
        }),
        |invocation| {
            ClauseRunSelection::Clause(config_version_invocation_selection(
                "PreMatches",
                invocation,
            ))
        },
    );
    let ClauseDisposition::Admit(AdmissionFailure::Refused(record)) = &required.disposition else {
        panic!(
            "expected a missing-member refusal, got {:?}",
            required.disposition
        );
    };
    assert_eq!(record.catalog.cause(), "missing-member");
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(
        record.fields.get("field").map(String::as_str),
        Some("expectedVersion")
    );
    assert_eq!(
        record.fields.get("member").map(String::as_str),
        Some("expectedVersion")
    );
    assert_eq!(
        record.fields.get("path").map(String::as_str),
        Some("/parameters/expectedVersion")
    );
}

/// FR-663 (TC-1746): the document locus built from an invocation parameter's
/// admission refusal points at the parameter, or at the member inside its
/// value that the refusal names, and names it. An invocation names no
/// snapshot object.
#[trace("TC-1746")]
#[test]
fn a_parameter_refusal_locus_names_the_parameter_and_its_pointer() {
    for (parameters, cause, pointer, member) in [
        (
            json!({}),
            "missing-member",
            "/parameters/expectedVersion",
            "expectedVersion",
        ),
        (
            json!({"expectedVersion": {"boolean": true}}),
            "wrong-value-kind",
            "/parameters/expectedVersion",
            "expectedVersion",
        ),
        (
            json!({"expectedVersion": {"integer": "1001"}}),
            "invalid-value",
            "/parameters/expectedVersion",
            "expectedVersion",
        ),
        (
            json!({"expectedVersion": {"integer": "1"}, "extra": {"integer": "1"}}),
            "unknown-member",
            "/parameters/extra",
            "extra",
        ),
    ] {
        let input = bump_invocation(2, |document| document["parameters"] = parameters);
        let invocation = input.invocation.clone();
        let report = run_clause_over(input, "PreMatches");
        let ClauseDisposition::Admit(AdmissionFailure::Refused(record)) = &report.disposition
        else {
            panic!("expected a {cause} refusal, got {:?}", report.disposition);
        };
        assert_eq!(record.catalog.cause(), cause);
        let locus =
            fsl_replay_base::outcome::locus::snapshot_admission_locus(record, &invocation, None)
                .expect("a document locus");
        assert_eq!(
            serde_json::to_value(locus).expect("the locus serializes"),
            json!({
                "kind": "document",
                "document": {"authority": "test", "identity": "bump-invocation"},
                "path": null,
                "pointer": pointer,
                "object": null,
                "member": member
            }),
            "{cause}"
        );
    }
}

/// FR-663 (TC-1746), FR-056-AC-43: for a supplied parameter of no checked
/// type the refusal's `member` names the operation, whose parameter has the
/// untyped reference, and the document locus names the parameter.
#[trace("TC-1746", "TC-897")]
#[test]
fn an_untyped_parameter_refusal_locus_names_the_parameter_not_the_operation() {
    let mut operation = bump_operation("required");
    operation["params"][0]["typeRef"] = json!("ix://filament/native/Text");
    let (unit, packages) =
        config_version_unit_and_packages_for(config_version_domain_document_with_operations(vec![
            operation,
        ]));
    let input = bump_invocation(2, |_| {});
    let invocation = input.invocation.clone();
    let mut request = config_version_request_for(
        format!(
            "{unit}    pre VersionOne using v on Config::ConfigVersion::bump {{ \
             self.versionNumber = 1 }}\n"
        ),
        packages,
        "untyped-invocation-parameters.native",
        ClauseRunSelection::Clause(config_version_invocation_selection(
            "VersionOne",
            invocation.clone(),
        )),
    );
    request.snapshots.extend(input.snapshots);
    request.invocations.extend(input.invocations);
    let report = run_clause(request).expect("a well-formed request always reports");
    let ClauseDisposition::Admit(AdmissionFailure::Refused(record)) = &report.disposition else {
        panic!(
            "expected an ill_typed refusal, got {:?}",
            report.disposition
        );
    };
    assert_eq!(record.catalog.code(), "ill_typed");
    assert_eq!(
        record.fields.get("member").map(String::as_str),
        Some("bump")
    );
    let locus =
        fsl_replay_base::outcome::locus::snapshot_admission_locus(record, &invocation, None)
            .expect("a document locus");
    assert_eq!(
        serde_json::to_value(locus).expect("the locus serializes"),
        json!({
            "kind": "document",
            "document": {"authority": "test", "identity": "bump-invocation"},
            "path": null,
            "pointer": "/parameters/expectedVersion",
            "object": null,
            "member": "expectedVersion"
        })
    );
}

fn bump_frame_selection(invocation: DocumentRef) -> ClauseRunSelection {
    ClauseRunSelection::Frame {
        operation: OperationName {
            model: identifier("Config"),
            object: identifier("ConfigVersion"),
            operation: identifier("bump"),
        },
        invocation,
    }
}

/// FSpec FR-013-AC-3: the frame comes only from the compiled package. An
/// invocation document that carries a `frame` granting `parent` -- a
/// replacement for the package's frame, which nothing selected -- is
/// refused, and the same change without that member is a violation of the
/// package's frame.
#[trace("FSpec-V1-EXPR-022", "FSpec-FR-013-AC-3")]
#[test]
fn an_invocation_carrying_a_replacement_frame_is_refused_not_obeyed() {
    // The post snapshot changes `child.parent`, which `bump` does not grant.
    let widen = |document: &mut serde_json::Value| {
        document["frame"] = json!({"modifies": [format!("{}/parent", config_version_type())]});
    };
    let changed_parent = |edit: fn(&mut serde_json::Value)| {
        let mut input = bump_invocation(1, edit);
        // Re-point `post` at a snapshot whose `child.parent` is absent.
        let (post, post_bytes) = document_ref_and_bytes("bump-post-parent", |label| {
            let document: serde_json::Value = serde_json::from_slice(&snapshot(
                label,
                "post",
                &[object("root", 1, None), object("child", 1, None)],
            ))
            .expect("the fixture is JSON");
            document.to_string().into_bytes()
        });
        input.snapshots.insert(post.clone(), post_bytes);
        let (invocation, invocation_bytes) = document_ref_and_bytes("bump-invocation", |label| {
            let pre_ref = DocumentRef {
                ..config_version_document_ref("bump-pre")
            };
            let mut document: serde_json::Value = serde_json::from_slice(
                &config_version_invocation_bytes(label, &pre_ref, &post, "child"),
            )
            .expect("the fixture is JSON");
            document["operation"] = json!("bump");
            document["parameters"] = json!({"expectedVersion": {"integer": "1"}});
            document["result"] = serde_json::Value::Null;
            edit(&mut document);
            document.to_string().into_bytes()
        });
        input.invocation = invocation.clone();
        input.invocations = BTreeMap::from([(invocation.clone(), invocation_bytes)]);
        input
    };

    let package_frame = run_bump(changed_parent(|_| {}), bump_frame_selection);
    let ClauseDisposition::FrameViolation(witness) = &package_frame.disposition else {
        panic!(
            "expected FrameViolation, got {:?}",
            package_frame.disposition
        );
    };
    let FrameChange::FieldWrite { field, .. } = &witness.change else {
        panic!("expected a field write, got {:?}", witness.change);
    };
    assert_eq!(field, "parent");

    let replacement = run_bump(changed_parent(widen), bump_frame_selection);
    let ClauseDisposition::Admit(AdmissionFailure::Refused(record)) = &replacement.disposition
    else {
        panic!(
            "expected a refused admission, got {:?}",
            replacement.disposition
        );
    };
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "unknown-member");
}
