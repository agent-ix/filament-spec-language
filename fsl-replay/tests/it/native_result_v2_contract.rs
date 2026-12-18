// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-267-AC-8: the public clause-run producer writes only the declared `/3`
//! shape, and its strict reader refuses injected, unsupported and malformed
//! documents.

use std::collections::BTreeMap;

use fsl_replay::spine::{
    read_native_run_result, run_clause, write_clause_run_result, ClauseRunRequest, ClauseRunSource,
    NativeRunReadError, NativeRunResult,
};
use fsl_replay::{
    AnchorKind, DependencyInput, ObservationLimits, ScalarLimits, SelectedAnchor, SelectedObject,
    SourceIdentity, SpineLimits,
};
use fsl_replay_spine::spine::ClauseRunSelection;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{
    document_reference, ClauseSelection, ClauseSelectionInput, DocumentRef,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const PACKAGE: &str = "example/config-version";
const MODEL: &str = include_str!("../../../examples/config-version/model.semantic-ir.json");

fn accounting(work_units: u64) -> ScalarLimits {
    ScalarLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
        work_units,
        result_units: u64::MAX,
        projection_bytes: u64::MAX,
    }
}

fn source() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {PACKAGE:?};\n\
         invariant ParentOrder using v on Config::ConfigVersion at current {{ \
         present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }}\n"
    )
}

fn snapshot() -> Vec<u8> {
    let document = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "t", "identity": "ix://t/current"},
        "observation": "current",
        "model": {"identity": PACKAGE},
        "anchor": {"kind": "handler", "name": "validate"},
        "populations": [{
            "population": format!("ix://{PACKAGE}/config_history"),
            "complete": true,
            "objects": [
                {"key": "root", "type": format!("ix://{PACKAGE}/ConfigVersion"), "fields": {
                    "versionNumber": {"integer": "1"}, "parent": {"absent": {}}
                }},
                {"key": "child", "type": format!("ix://{PACKAGE}/ConfigVersion"), "fields": {
                    "versionNumber": {"integer": "0"}, "parent": {"present": {"reference": {
                        "population": format!("ix://{PACKAGE}/config_history"), "key": "root"
                    }}}
                }}
            ]
        }]
    });
    serde_json::to_vec(&document).expect("the fixture serializes")
}

fn report_bytes() -> Vec<u8> {
    let snapshot = snapshot();
    let snapshot_ref = document_reference(&snapshot).expect("snapshot identity");
    let selection = ClauseSelection {
        name: "ParentOrder".to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: DocumentRef {
                authority: "t".to_owned(),
                identity: "ix://t/current".to_owned(),
            },
            anchor: SelectedAnchor {
                kind: AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(SelectedObject {
                population: PopulationKey::decode(format!("ix://{PACKAGE}/config_history")),
                key: "child".to_owned(),
            }),
        },
    };
    let request = ClauseRunRequest {
        source: ClauseRunSource::Program {
            identity: SourceIdentity::new("a", "u"),
            path: "unit.native".to_owned(),
            bytes: source().into_bytes(),
        },
        package_name: "fixture".to_owned(),
        packages: fsl_model_intake::package_input([MODEL.as_bytes()])
            .expect("the checked-in model is valid"),
        dependencies: DependencyInput::default(),
        snapshots: BTreeMap::from([(snapshot_ref, snapshot)]),
        invocations: BTreeMap::new(),
        selection: ClauseRunSelection::Clause(selection),
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: accounting(1_000_000),
        clocks: Default::default(),
    };
    let report = run_clause(request).expect("the public clause-run route returns a report");
    write_clause_run_result(&report).expect("the report writes as native-run-result/3")
}

/// Provenance: QSL-3178.
#[trace("FR-267-AC-8")]
#[test]
fn the_public_v3_producer_and_reader_enforce_the_declared_document_shape() {
    let bytes = report_bytes();
    let document: Value = serde_json::from_slice(&bytes).expect("the producer writes JSON");
    assert_eq!(document["format"], "native-run-result/3");
    let object = document
        .as_object()
        .expect("the producer writes the declared object shape");
    for member in ["generated_source", "source_map", "coverage_producer"] {
        assert!(
            !object.contains_key(member),
            "the public producer does not add `{member}`"
        );
    }
    assert!(matches!(
        read_native_run_result(&bytes),
        Ok(NativeRunResult::Clause(_))
    ));

    for member in ["generated_source", "source_map", "coverage_producer"] {
        let mut injected = document.clone();
        injected[member] = json!({"injected": true});
        assert!(matches!(
            read_native_run_result(
                &serde_json::to_vec(&injected).expect("the injected fixture serializes")
            ),
            Err(NativeRunReadError::MalformedMember { member: actual, .. }) if actual == member
        ));
    }

    for format in [
        "native-run-result/1",
        "native-run-result/2",
        "other-result/2",
    ] {
        let mut unsupported = document.clone();
        unsupported["format"] = json!(format);
        assert!(matches!(
            read_native_run_result(
                &serde_json::to_vec(&unsupported).expect("the format fixture serializes")
            ),
            Err(NativeRunReadError::UnsupportedFormat(actual)) if actual == format
        ));
    }

    let mut malformed = document;
    malformed
        .as_object_mut()
        .expect("the producer writes an object")
        .remove("basis");
    assert!(
        read_native_run_result(
            &serde_json::to_vec(&malformed).expect("the malformed fixture serializes")
        )
        .is_err(),
        "the strict reader refuses a `/2` result with its required basis omitted"
    );
}
