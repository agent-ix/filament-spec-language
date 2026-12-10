// SPDX-License-Identifier: AGPL-3.0-or-later
//! Mutated state snapshot documents admitted by the clause-run spine (QSL-2113).

use std::collections::BTreeMap;

use crate::world::WorldError;
use fsl_replay::spine::{
    run_clause, ClauseRunRefusal, ClauseRunRequest, ClauseRunSelection, ClauseRunSource,
    DependencyInput, SpineLimits,
};
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{
    AnchorKind, ClauseSelection, ClauseSelectionInput, DocumentProvision, DocumentRef,
    ObservationLimits, SelectedAnchor, SelectedObject,
};
use ix_trace_rs::implements;
use serde_json::{json, Value};

/// Why a snapshot mutation or its clause run could not be produced.
#[derive(Debug)]
pub enum SnapshotRunError {
    /// The fixed model world did not build.
    World(WorldError),
    /// The seed snapshot document was not valid JSON.
    SeedJson(serde_json::Error),
    /// The world carries no seed snapshot.
    MissingSeedSnapshot,
    /// The seed snapshot has no first object.
    MissingSeedObject,
    /// The clause run was refused.
    Clause(ClauseRunRefusal),
}

impl std::fmt::Display for SnapshotRunError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::World(error) => error.fmt(formatter),
            Self::SeedJson(error) => error.fmt(formatter),
            Self::MissingSeedSnapshot => formatter.write_str("missing seed snapshot"),
            Self::MissingSeedObject => formatter.write_str("missing seed object"),
            Self::Clause(error) => error.fmt(formatter),
        }
    }
}

impl std::error::Error for SnapshotRunError {}

/// Generate one JSON snapshot mutation from a fixed checked model.
#[implements("FR-106-AC-3")]
pub fn mutated_snapshot(
    data: &[u8],
) -> Result<
    (
        String,
        fsl_semantics::model::intake::ModelPackageInput,
        DocumentProvision,
    ),
    SnapshotRunError,
> {
    let model = crate::mc::ring(
        1,
        10,
        false,
        "invariant Nonnegative using v on M::Cell at current { self.v >= 0 }",
    );
    let world = crate::world::World::build_with_context(&model, &fsl_cst::ParserContext::new())
        .map_err(SnapshotRunError::World)?;
    let label = DocumentRef {
        authority: "bench".to_owned(),
        identity: "snapshot-fuzz".to_owned(),
    };
    let mut snapshot: Value = serde_json::from_slice(
        world
            .snapshots
            .values()
            .next()
            .ok_or(SnapshotRunError::MissingSeedSnapshot)?,
    )
    .map_err(SnapshotRunError::SeedJson)?;
    snapshot["identity"] =
        json!({"authority": label.authority.clone(), "identity": label.identity.clone()});
    let object = snapshot["populations"][0]["objects"][0]
        .as_object_mut()
        .ok_or(SnapshotRunError::MissingSeedObject)?;
    match data.first().copied().unwrap_or(0) % 10 {
        0 => {}
        1 => {
            object.remove("fields");
        }
        2 => {
            object.insert("extra".to_owned(), json!(true));
        }
        3 => {
            object["fields"]["v"] = json!({"text": "wrong kind"});
        }
        4 => {
            object["fields"]["v"] = json!({"integer": "11"});
        }
        5 => {
            object["fields"]["v"] = json!({"text": "text"});
        }
        6 => {
            object["fields"]["v"] = json!({"rational": {"numerator": "1", "denominator": "2"}});
        }
        7 => {
            object["fields"]["v"] = json!({"decimal": {"coefficient": "3", "scale": 0}});
        }
        8 => {
            object["fields"]["v"] = json!({"sequence": [{"integer": "1"}]});
        }
        _ => {}
    }
    let mut serialized = snapshot.to_string();
    if data.first().copied().unwrap_or(0) % 10 == 9 {
        serialized = serialized.replacen(
            "\"observation\":\"current\"",
            "\"observation\":\"current\",\"observation\":\"current\"",
            1,
        );
    }
    let bytes = serialized.into_bytes();
    let mut provision = BTreeMap::new();
    // Keep malformed JSON addressable by its known identity so the admission
    // path can return the typed parse refusal for duplicate keys.
    provision.insert(label, bytes);
    Ok((model.unit(), world.packages, provision))
}

/// Run a mutated snapshot through invariant admission and evaluation.
pub fn run(data: &[u8]) -> Result<fsl_replay::spine::ClauseRunReport, SnapshotRunError> {
    let (source, packages, snapshots) = mutated_snapshot(data)?;
    let selection = ClauseRunSelection::Clause(ClauseSelection {
        name: "Nonnegative".to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: DocumentRef {
                authority: "bench".to_owned(),
                identity: "snapshot-fuzz".to_owned(),
            },
            anchor: SelectedAnchor {
                kind: AnchorKind::Initialization,
                name: "start".to_owned(),
            },
            self_object: Some(SelectedObject {
                population: PopulationKey::decode("ix://bench/ring/cells".to_owned()),
                key: "c0".to_owned(),
            }),
        },
    });
    let request = ClauseRunRequest {
        source: ClauseRunSource::Program {
            identity: fsl_foundation::SourceIdentity::new("agent-ix", "fsl-bench-snapshot"),
            path: "snapshot-fuzz.native".to_owned(),
            bytes: source.into_bytes(),
        },
        package_name: "fuzz/snapshot".to_owned(),
        packages,
        dependencies: DependencyInput::default(),
        snapshots,
        invocations: DocumentProvision::new(),
        selection,
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: crate::world::AMPLE,
        clocks: Default::default(),
    };
    run_clause(request).map_err(SnapshotRunError::Clause)
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    #[test]
    fn seed_faults_display_the_text_the_string_errors_carried() {
        assert_eq!(
            super::SnapshotRunError::MissingSeedSnapshot.to_string(),
            "missing seed snapshot"
        );
        assert_eq!(
            super::SnapshotRunError::MissingSeedObject.to_string(),
            "missing seed object"
        );
    }

    #[trace("TC-465", "FR-106-AC-3")]
    #[test]
    fn an_out_of_range_integer_is_refused_typed() {
        let admitted = super::run(&[0]).expect("the valid snapshot produces a report");
        assert_eq!(admitted.disposition.exit_code(), 0);

        let refused = super::run(&[4]).expect("the refusal is a report");
        let fsl_replay::spine::ClauseDisposition::SnapshotAdmission {
            failure: fsl_semantics::model::observation::AdmissionFailure::Refused(record),
            ..
        } = &refused.disposition
        else {
            panic!(
                "expected typed snapshot admission refusal: {:?}",
                refused.disposition
            );
        };
        assert_eq!(record.catalog.code(), "invalid_runtime_input");
        assert_eq!(record.catalog.cause(), "invalid-value");
        assert_eq!(record.fields.get("field").map(String::as_str), Some("v"));
        assert_eq!(record.fields.get("object").map(String::as_str), Some("c0"));
    }

    #[trace("TC-465", "FR-106-AC-3")]
    #[test]
    fn a_duplicate_json_key_is_refused_typed() {
        let report = super::run(&[9, 10]).expect("duplicate keys produce an admission report");
        let fsl_replay::spine::ClauseDisposition::SnapshotAdmission {
            failure: fsl_semantics::model::observation::AdmissionFailure::Refused(record),
            ..
        } = &report.disposition
        else {
            panic!(
                "expected typed snapshot admission refusal: {:?}",
                report.disposition
            );
        };
        assert_eq!(record.catalog.code(), "invalid_runtime_input");
        assert_eq!(record.catalog.cause(), "invalid-value");
    }
}
