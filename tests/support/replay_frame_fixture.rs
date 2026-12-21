// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Original private Frame request inputs shared by clause and facade tests.
use crate::clause_request_fixture::{
    config_version_invocation_bytes, config_version_request, document_identity_json,
};
use crate::config_version_fixture::{
    config_version_population_identity, config_version_type, CONFIG_VERSION_PACKAGE_IDENTITY,
};
use crate::temporal_fixture::document_ref_and_bytes;
use filament_exact::Identifier;
use fsl_replay_clause::spine::clause::{run_clause, ClauseDisposition, ClauseRunReport};
use fsl_replay_spine::spine::{ClauseRunRequest, ClauseRunSelection, OperationName};
use fsl_semantics::model::observation::{DocumentRef, FrameChange, FrameWitness};
use serde_json::json;
/// `text` as an identifier.
pub(crate) fn identifier(text: &str) -> Identifier {
    fsl_replay_base::test_support::fixture_identifier(text)
}

/// `Config::ConfigVersion::<name>`.
pub(crate) fn operation(name: &str) -> OperationName {
    OperationName {
        model: identifier("Config"),
        object: identifier("ConfigVersion"),
        operation: identifier(name),
    }
}

/// One `config_history` object: `key` at `version`, naming `parent` when
/// `Some`.
pub(crate) fn object(key: &str, version: i64, parent: Option<&str>) -> serde_json::Value {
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
pub(crate) fn snapshot(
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
pub(crate) struct FrameInput {
    pub(crate) invocation: DocumentRef,
    pub(crate) pre: DocumentRef,
    pub(crate) post: DocumentRef,
    pub(crate) request: ClauseRunRequest,
}

/// Builds `pre_objects`/`post_objects`' snapshots and an invocation of
/// `attemptUpdate` over them, `edit` applied to the invocation document
/// before its digest is taken, into a `Frame` request selecting
/// `operation_name` over `request_builder`'s unit.
pub(crate) fn frame_input(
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
    let request = request_builder(ClauseRunSelection::Frame {
        operation: operation(operation_name),
        invocation: invocation.clone(),
    });
    let mut input = FrameInput {
        invocation,
        pre,
        post,
        request,
    };
    input.request.snapshots.insert(input.pre.clone(), pre_bytes);
    input
        .request
        .snapshots
        .insert(input.post.clone(), post_bytes);
    input
        .request
        .invocations
        .insert(input.invocation.clone(), invocation_bytes);
    input
}

/// changed-version: `child.versionNumber` moves from 2 to 3, nothing else
/// changes.
pub(crate) fn changed_version() -> FrameInput {
    frame_input(
        config_version_request,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 3, Some("root"))],
        |_| {},
    )
}

pub(crate) fn run(input: FrameInput) -> ClauseRunReport {
    run_clause(input.request).expect("a well-formed request always reports")
}

pub(crate) fn link_witness(
    difference: fsl_semantics::model::observation::LinkDifference,
) -> FrameWitness {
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

pub(crate) fn link_report(
    difference: fsl_semantics::model::observation::LinkDifference,
) -> ClauseRunReport {
    let mut report = run(changed_version());
    report.disposition = ClauseDisposition::FrameViolation(Box::new(link_witness(difference)));
    report
}
