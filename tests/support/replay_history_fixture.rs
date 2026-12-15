// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Original private history-member source and observation inputs.
use crate::clause_request_fixture::{
    config_version_current_selection, config_version_invocation_bytes,
    config_version_invocation_selection, config_version_request_for, document_identity_json,
};
use crate::config_version_fixture::{
    config_version_domain_document, config_version_population_identity, config_version_type,
    version_number_type, CONFIG_VERSION_PACKAGE_IDENTITY,
};
use crate::temporal_fixture::document_ref_and_bytes;
use fsl_replay_clause::spine::clause::{run_clause, ClauseRunReport};
use fsl_replay_spine::spine::{ClauseRunRequest, ClauseRunSelection};
use fsl_semantics::model::observation::{
    ClauseSelection, ClauseSelectionInput, DocumentRef, SelectedObject,
};
use serde_json::json;
use std::collections::BTreeMap;
/// The claims over `history`: a direct read, a set conversion of it, and a
/// precondition of `attemptUpdate` reading it.
pub(crate) const CLAUSES: &str = "\
    type V = Int[0, 1000];\n\
    invariant MemberAll using v on Config::ConfigVersion at current { \
    forall(n in self.history: n < 500) }\n\
    invariant ConvertedAll using v on Config::ConfigVersion at current { \
    forall(n in convert<Set<V>[0, 3]>(self.history): n < 500) }\n\
    invariant MaybeAll using v on Config::ConfigVersion at current { \
    present(self.maybeHistory) implies \
    forall(n in value(self.maybeHistory): n < 500) }\n\
    pre MemberPre using v on Config::ConfigVersion::attemptUpdate { \
    forall(n in self.history: n < 500) }\n\
    post MemberPost using v on Config::ConfigVersion::attemptUpdate { \
    forall(n in self.history: n < 500) }\n";

/// `Config` with `ConfigVersion.history`, a required ordered member of up to
/// three `VersionNumber`s, and `maybeHistory`, an optional one.
pub(crate) fn history_domain_document() -> Vec<u8> {
    let config_version = config_version_type();
    let mut envelope: serde_json::Value =
        serde_json::from_slice(&config_version_domain_document()).expect("the document is JSON");
    let types = envelope["types"].as_array_mut().expect("types is an array");
    let object_type = types
        .iter_mut()
        .find(|record| record["identity"] == json!(config_version))
        .expect("ConfigVersion is declared");
    let fields = object_type["fields"]
        .as_array_mut()
        .expect("fields is an array");
    for (name, presence) in [("history", "required"), ("maybeHistory", "optional")] {
        let identity = format!("{config_version}/{name}");
        fields.push(json!({
            "identity": identity,
            "name": name,
            "typeRef": version_number_type(),
            "presence": presence,
            "nullable": false,
            "defaultKind": "none",
            "multiplicity": {"lower": 0, "upper": 3, "ordered": true, "unique": false},
            "origin": {
                "generated": {
                    "generatorIdentity": identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [identity],
                }
            },
        }));
    }
    envelope.to_string().into_bytes()
}

pub(crate) fn packages() -> fsl_semantics::model::intake::ModelPackageInput {
    let document = history_domain_document();
    fsl_model_intake::package_input([document.as_slice()]).unwrap()
}

pub(crate) fn unit_text() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model Config = {CONFIG_VERSION_PACKAGE_IDENTITY:?};\n{CLAUSES}"
    )
}
/// `self` (`mid`, version 1, parent absent) holding `history`, and holding
/// it in `maybeHistory` too.
pub(crate) fn snapshot(label: &DocumentRef, observation: &str, history: &[i64]) -> Vec<u8> {
    let items: Vec<_> = history
        .iter()
        .map(|version| json!({"integer": version.to_string()}))
        .collect();
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": document_identity_json(label),
        "observation": observation,
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "populations": [{
            "population": config_version_population_identity(),
            "complete": true,
            "objects": [{
                "key": "mid", "type": config_version_type(),
                "fields": {
                    "versionNumber": {"integer": "1"},
                    "parent": {"absent": {}},
                    "history": {"sequence": items.clone()},
                    "maybeHistory": {"present": {"sequence": items}},
                },
            }],
        }],
    })
    .to_string()
    .into_bytes()
}

pub(crate) fn mid() -> SelectedObject {
    SelectedObject {
        population: fsl_semantics::model::key::PopulationKey::decode(
            config_version_population_identity(),
        ),
        key: "mid".to_owned(),
    }
}

pub(crate) fn request(selection: ClauseSelection) -> ClauseRunRequest {
    config_version_request_for(
        unit_text(),
        packages(),
        "witness-member.native",
        ClauseRunSelection::Clause(selection),
    )
}

/// `clause`, an invariant, over a current snapshot holding `history`.
pub(crate) fn run_current(clause: &str, history: &[i64]) -> ClauseRunReport {
    let (label, bytes) = document_ref_and_bytes("member-current", |label| {
        snapshot(label, "current", history)
    });
    let mut request = request(config_version_current_selection(
        clause,
        label.clone(),
        "mid",
    ));
    request.snapshots.insert(label.clone(), bytes);
    run_clause(request).expect("a well-formed request always reports")
}
/// `MemberPre` over a pre-call observation whose pre snapshot holds
/// `history`.
pub(crate) fn run_pre_call(history: &[i64]) -> ClauseRunReport {
    let (label, bytes) =
        document_ref_and_bytes("member-pre", |label| snapshot(label, "pre", history));
    let mut request = request(ClauseSelection {
        name: "MemberPre".to_owned(),
        input: ClauseSelectionInput::PreCall {
            snapshot: label.clone(),
            self_object: Some(mid()),
            parameters: BTreeMap::new(),
        },
    });
    request.snapshots.insert(label.clone(), bytes);
    run_clause(request).expect("a well-formed request always reports")
}

/// `MemberPre` over an `attemptUpdate` invocation whose pre and post
/// snapshots, two documents, each hold `history` (`attemptUpdate`'s frame
/// leaves `history` unchanged).
pub(crate) fn run_invocation(history: &[i64]) -> ClauseRunReport {
    let (pre_label, pre_bytes) =
        document_ref_and_bytes("member-pre", |label| snapshot(label, "pre", history));
    let (post_label, post_bytes) =
        document_ref_and_bytes("member-post", |label| snapshot(label, "post", history));
    let (invocation_label, invocation_bytes) = document_ref_and_bytes("member-call", |label| {
        config_version_invocation_bytes(label, &pre_label, &post_label, "mid")
    });
    let mut request = request(config_version_invocation_selection(
        "MemberPre",
        invocation_label.clone(),
    ));
    request.snapshots.insert(pre_label.clone(), pre_bytes);
    request.snapshots.insert(post_label.clone(), post_bytes);
    request
        .invocations
        .insert(invocation_label.clone(), invocation_bytes);
    run_clause(request).expect("a well-formed request always reports")
}

/// `MemberPost` over an invocation with separately supplied pre and post
/// history fields.
pub(crate) fn run_post_invocation(pre_history: &[i64], post_history: &[i64]) -> ClauseRunReport {
    let (pre_label, pre_bytes) =
        document_ref_and_bytes("member-pre", |label| snapshot(label, "pre", pre_history));
    let (post_label, post_bytes) =
        document_ref_and_bytes("member-post", |label| snapshot(label, "post", post_history));
    let (invocation_label, invocation_bytes) = document_ref_and_bytes("member-call", |label| {
        config_version_invocation_bytes(label, &pre_label, &post_label, "mid")
    });
    let mut request = request(config_version_invocation_selection(
        "MemberPost",
        invocation_label.clone(),
    ));
    request.snapshots.insert(pre_label.clone(), pre_bytes);
    request.snapshots.insert(post_label.clone(), post_bytes);
    request
        .invocations
        .insert(invocation_label.clone(), invocation_bytes);
    run_clause(request).expect("a well-formed request always reports")
}
