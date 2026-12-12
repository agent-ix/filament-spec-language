// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Original private clause request and snapshot inputs shared by owner tests.
use crate::config_version_fixture::{
    config_version_population_identity, config_version_type, config_version_unit_and_packages,
    CONFIG_VERSION_PACKAGE_IDENTITY,
};
use fsl_replay_spine::spine::{
    default_accounting, ClauseRunRequest, ClauseRunSelection, ClauseRunSource, DependencyInput,
    SpineLimits,
};
use fsl_semantics::model::observation::{
    ClauseSelection, ClauseSelectionInput, DocumentRef, ObservationLimits, SelectedAnchor,
    SelectedObject,
};
use serde_json::json;
use std::collections::BTreeMap;
pub(crate) fn source() -> fsl_foundation::SourceIdentity {
    fsl_foundation::SourceIdentity::new("agent-ix", "clause-run-fixture")
}
pub(crate) fn document_identity_json(label: &DocumentRef) -> serde_json::Value {
    json!({
        "authority": label.authority,
        "identity": label.identity,
    })
}
/// The shared `ClauseRunRequest` shape for a config-version unit: `unit` and
/// `packages` (either the base unit or a unit extending it) supply the
/// program, `path` names it for diagnostics, and every other member is the
/// same across every config-version test.
pub(crate) fn config_version_request_for(
    unit: String,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    path: &str,
    selection: ClauseRunSelection,
) -> ClauseRunRequest {
    ClauseRunRequest {
        clocks: Default::default(),
        source: ClauseRunSource::Program {
            identity: source(),
            path: path.to_owned(),
            bytes: unit.into_bytes(),
        },
        packages,
        dependencies: DependencyInput::default(),
        snapshots: BTreeMap::new(),
        invocations: BTreeMap::new(),
        selection,
        package_name: "fixture".to_owned(),
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: default_accounting(1_000_000),
    }
}

pub(crate) fn config_version_request(selection: ClauseRunSelection) -> ClauseRunRequest {
    let (unit, packages) = config_version_unit_and_packages();
    config_version_request_for(
        unit,
        packages,
        "clause-run-config-version.native",
        selection,
    )
}
pub(crate) fn config_version_document_ref(identity: &str) -> DocumentRef {
    DocumentRef {
        authority: "test".to_owned(),
        identity: identity.to_owned(),
    }
}

/// The `root`/`child` population objects shared by every config-version
/// snapshot: `root` at `root_version` (no parent), and, when `child_version`
/// is `Some`, `child` at that version naming `root`. `child_version` is
/// `None` for the absent-parent case (a single `root` object).
pub(crate) fn config_version_objects(
    root_version: i64,
    child_version: Option<i64>,
) -> Vec<serde_json::Value> {
    let population = config_version_population_identity();
    let config_version = config_version_type();
    let mut objects = vec![json!({
        "key": "root", "type": config_version,
        "fields": {"versionNumber": {"integer": root_version.to_string()}, "parent": {"absent": {}}},
    })];
    if let Some(child_version) = child_version {
        objects.push(json!({
            "key": "child", "type": config_version,
            "fields": {
                "versionNumber": {"integer": child_version.to_string()},
                "parent": {"present": {"reference": {"population": population, "key": "root"}}},
            },
        }));
    }
    objects
}

/// A current snapshot: `root` at `root_version` (no parent), `child` at
/// `child_version` naming `root` (or, when `root_version` is `None`, a
/// single `root` object with no parent -- the absent-parent case).
pub(crate) fn config_version_snapshot(
    label: &DocumentRef,
    root_version: i64,
    child_version: Option<i64>,
) -> Vec<u8> {
    let population = config_version_population_identity();
    let objects = config_version_objects(root_version, child_version);
    let value = json!({
        "format": "filament.state.snapshot/v1",
        "identity": document_identity_json(label),
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "populations": [{"population": population, "complete": true, "objects": objects}],
    });
    value.to_string().into_bytes()
}

/// A `ClauseSelection` naming `clause_name` at `label`'s current snapshot,
/// self object `self_key`.
pub(crate) fn config_version_current_selection(
    clause_name: &str,
    label: DocumentRef,
    self_key: &str,
) -> ClauseSelection {
    ClauseSelection {
        name: clause_name.to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: label,
            anchor: SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(SelectedObject {
                population: fsl_semantics::model::key::PopulationKey::decode(
                    config_version_population_identity(),
                ),
                key: self_key.to_owned(),
            }),
        },
    }
}
/// An invocation document naming `attemptUpdate` on `ConfigVersion`, self
/// `self_key`, `pre_ref`/`post_ref` as its pre/post snapshots, no
/// parameters, boolean `result`, and an empty `created`/`deleted` -- FR-105's
/// own frame modifies only `versionNumber`, never creates or deletes.
pub(crate) fn config_version_invocation_bytes(
    label: &DocumentRef,
    pre_ref: &DocumentRef,
    post_ref: &DocumentRef,
    self_key: &str,
) -> Vec<u8> {
    let population = config_version_population_identity();
    let value = json!({
        "format": "filament.state.invocation/v1",
        "identity": document_identity_json(label),
        "model": {
            "identity": CONFIG_VERSION_PACKAGE_IDENTITY,
        },
        "context": config_version_type(),
        "operation": "attemptUpdate",
        "self": {"population": population, "key": self_key},
        "pre": {
            "identity": document_identity_json(pre_ref),
        },
        "post": {
            "identity": document_identity_json(post_ref),
        },
        "parameters": {},
        "result": {"boolean": true},
        "created": [],
        "deleted": [],
    });
    value.to_string().into_bytes()
}
/// Builds `name`'s `DocumentRef`, calls `build` with it to produce the
/// document's bytes (a document's own identity fields, but never its digest,
/// are named inside its bytes), then relabels with the real digest computed
/// over those bytes.
pub(crate) fn document_ref_and_bytes(
    name: &str,
    build: impl FnOnce(&DocumentRef) -> Vec<u8>,
) -> (DocumentRef, Vec<u8>) {
    let label = config_version_document_ref(name);
    let bytes = build(&label);
    (label, bytes)
}
/// FR-766-AC-5 (TC-2195): the `AtMostOne` unit, whose `count<One>` over a
/// two-element sequence can reach 2, with `One` spelled `one`.
pub(crate) fn at_most_one(one: &str) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let (base, packages) = config_version_unit_and_packages();
    let unit = format!(
        "{base}type One = {one};\n\
         function pair using v(a: Int[0, 1000]): Sequence<Int[0, 1000]>[0, 2] pure {{ sequence[a, a] }}\n\
         invariant AtMostOne using v on Config::ConfigVersion at current \
         {{ count<One>(m in pair(self.versionNumber): m >= 0) <= 1 }}\n"
    );
    (unit, packages)
}
/// A `ClauseSelection` naming `clause_name` (a precondition/postcondition)
/// over the invocation at `label`.
pub(crate) fn config_version_invocation_selection(
    clause_name: &str,
    label: DocumentRef,
) -> ClauseSelection {
    ClauseSelection {
        name: clause_name.to_owned(),
        input: ClauseSelectionInput::Invocation { invocation: label },
    }
}
