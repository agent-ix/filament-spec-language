// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Original private Nodes package and source-request inputs shared by owner tests.
use crate::clause_request_fixture::{document_identity_json, source};
use fsl_replay_spine::spine::{
    ClauseRunRequest, ClauseRunSelection, ClauseRunSource, DependencyInput, SpineLimits,
};
use fsl_semantics::model::observation::{
    ClauseSelection, ClauseSelectionInput, DocumentRef, ObservationLimits, SelectedAnchor,
    SelectedObject,
};
use serde_json::json;
use std::collections::BTreeMap;
pub(crate) const PACKAGE_IDENTITY: &str = "test/nodes";

pub(crate) fn node_type() -> String {
    format!("ix://{PACKAGE_IDENTITY}/Node")
}

pub(crate) fn population_identity() -> String {
    format!("ix://{PACKAGE_IDENTITY}/all_nodes")
}

/// The `test/nodes` domain package (Semantic IR 2.0.0): one `Node` type
/// with an optional self-reference `next`, one closed population.
pub(crate) fn domain_document() -> Vec<u8> {
    let node = node_type();
    let field_identity = format!("{node}/next");
    let population = population_identity();
    let envelope = json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {
            "identity": format!("ix://{PACKAGE_IDENTITY}/spec"),
            "version": "1.0.0",
            "dialect": "spec-bundle",
        },
        "package": {
            "identity": PACKAGE_IDENTITY,
            "version": "1.0.0",
            "mappingVersions": [],
            "profileVersions": [],
        },
        "occurrences": [],
        "extensions": [],
        "constructs": [
            {
                "kind": {"module": PACKAGE_IDENTITY, "name": "object_type"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": "filament.meaning.model.object-type/v1",
                },
            },
            {
                "kind": {"module": PACKAGE_IDENTITY, "name": "population"},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": "filament.meaning.model.population/v1",
                },
            },
        ],
        "types": [
            {
                "identity": node,
                "displayName": node,
                "kind": {"module": PACKAGE_IDENTITY, "name": "object_type"},
                "roles": [],
                "origin": {
                    "generated": {
                        "generatorIdentity": node,
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [node],
                    }
                },
                "constraints": [],
                "extensions": [],
                "unknownPolicy": "reject",
                "supertypes": [],
                "fields": [
                    {
                        "identity": field_identity,
                        "name": "next",
                        "typeRef": node,
                        "presence": "optional",
                        "nullable": false,
                        "defaultKind": "none",
                        // `lower: 1` (not 0), matching the already-passing
                        // `fsl-semantics` `ConfigVersion` fixture's own
                        // optional self-reference field exactly: FR-104's
                        // `reaches` admits an edge field only when its
                        // *declared* type is a bare `Reference<T>` (never
                        // `Option<Reference<T>>`) -- `next`'s wire
                        // `presence: "optional"` alone (not `multiplicity`)
                        // is what lets an object omit it, and FR-106's own
                        // admission (`document.rs`'s `admit_object_field`)
                        // reads that same `presence`, not `multiplicity`.
                        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                        "origin": {
                            "generated": {
                                "generatorIdentity": field_identity,
                                "generatorVersion": "1.0.0",
                                "inputIdentities": [field_identity],
                            }
                        },
                    },
                ],
                "operations": [],
            },
        ],
        "populations": [
            {
                "identity": population,
                "displayName": population,
                "kind": {"module": PACKAGE_IDENTITY, "name": "population"},
                "members": [node],
                "extent": "closed",
                "origin": {
                    "generated": {
                        "generatorIdentity": population,
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [population],
                    }
                },
            },
        ],
    });
    envelope.to_string().into_bytes()
}

/// The unit text selecting [`domain_document`] as model alias `M`, plus
/// `NoCycle` and the `Function`-selection fixtures.
pub(crate) fn unit_and_packages() -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let document = domain_document();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let packages =
        fsl_model_intake::package_input([document.as_slice()], fixture.bounds(), fixture.storage())
            .unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {PACKAGE_IDENTITY:?};\n\
         invariant NoCycle using v on M::Node at current {{ not reaches(self, self, next) }}\n\
         function isPositive using v(n: Integer): Boolean pure {{ n > 0 }}\n\
         function seven using v(): Integer pure {{ 7 }}\n\
         function hasNext using v(n: M::Node): Boolean pure {{ present(deref(n).next) }}\n"
    );
    (unit, packages)
}
/// FR-868: the closed `model` header, `{"identity": I}`.
pub(crate) fn model_header_json() -> serde_json::Value {
    json!({ "identity": PACKAGE_IDENTITY })
}

/// A snapshot document naming `label`, admitting the given `next` chain in
/// population `all_nodes` (each entry a `(key, next_key)` pair; `None`
/// means `next` is absent), observed `current`.
pub(crate) fn snapshot_bytes(label: &DocumentRef, chain: &[(&str, Option<&str>)]) -> Vec<u8> {
    let population = population_identity();
    let node = node_type();
    let objects: Vec<_> = chain
        .iter()
        .map(|(key, next)| {
            let next_field = match next {
                Some(next_key) => {
                    json!({"present": {"reference": {"population": population, "key": next_key}}})
                }
                None => json!({"absent": {}}),
            };
            json!({
                "key": key,
                "type": node,
                "fields": {"next": next_field},
            })
        })
        .collect();
    let value = json!({
        "format": "filament.state.snapshot/v1",
        "identity": document_identity_json(label),
        "observation": "current",
        "anchor": {"kind": "initialization", "name": "init"},
        "model": model_header_json(),
        "populations": [
            {"population": population, "complete": true, "objects": objects},
        ],
    });
    value.to_string().into_bytes()
}

/// A [`ClauseSelection`] naming `NoCycle` at `label`'s snapshot, self object
/// `self_key` in `all_nodes`.
pub(crate) fn no_cycle_selection(label: DocumentRef, self_key: &str) -> ClauseSelection {
    ClauseSelection {
        name: "NoCycle".to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: label,
            anchor: SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Initialization,
                name: "init".to_owned(),
            },
            self_object: Some(SelectedObject {
                population: fsl_semantics::model::key::PopulationKey::decode(population_identity()),
                key: self_key.to_owned(),
            }),
        },
    }
}
pub(crate) fn request(selection: ClauseRunSelection) -> ClauseRunRequest {
    let (unit, packages) = unit_and_packages();
    ClauseRunRequest {
        clocks: Default::default(),
        source: ClauseRunSource::Program {
            identity: source(),
            path: "clause-run.native".to_owned(),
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
        accounting: fsl_replay_base::limits::default_value_limits(),
        cancel: filament_exact::Cancel::new(),
    }
}

/// A healthy-parent (acyclic) or violating-parent (cyclic) `NoCycle`
/// request, for FR-109-AC-1 and FR-109-AC-5.
pub(crate) fn no_cycle_request(chain: &[(&str, Option<&str>)]) -> (ClauseRunRequest, DocumentRef) {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "snap".to_owned(),
    };
    let bytes = snapshot_bytes(&label, chain);
    let selection = no_cycle_selection(label.clone(), "a");

    let mut request = request(ClauseRunSelection::Clause(selection));
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    (request, label)
}
