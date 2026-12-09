// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked-package v2 readers and producer the root binaries share. The
//! `emit_checked_v2` module re-exports them; a binary without that module
//! loads this file under its name, so callers write one path.

use std::path::Path;

use filament_contract_model::{
    CheckedPackageEvidence, CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult,
};
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::DependencyInput;
use serde_json::Value;

/// IR's strict read of `bytes`, supplied `documents` as domain evidence.
pub(crate) fn read_back(bytes: &[u8], documents: &[&[u8]]) -> CheckedPackageV2 {
    let wire: Value = serde_json::from_slice(bytes).expect("the output is JSON");
    assert_eq!(wire["contract_version"], "filament.checked-package/v2");
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    for (identity, document) in fsl_model_intake::package_input(documents.iter().copied())
        .unwrap()
        .iter()
    {
        evidence
            .insert_domain_package_document(
                identity.as_str(),
                document.to_json_bytes().into_boxed_slice(),
            )
            .expect("a fresh evidence key");
    }
    match CheckedPackageV2::read(bytes, CheckedPackageReadLimits::bounded(), &evidence) {
        CheckedPackageV2ReadResult::Admitted(package) => *package,
        other => panic!("strict IR admission failed: {other:?}"),
    }
}

/// The producer's own bytes for `source` over `documents`, by the spine's
/// four operations rather than by the runnable output.
///
/// The bytes carry the source's labels and display path, so the oracle is
/// given the labels the runnable output derives from `path`.
pub(crate) fn producer_bytes(path: &Path, source: &str, documents: &[&[u8]]) -> Vec<u8> {
    crate::support::front_end::emitted(
        SourceIdentity::new("local", format!("source:{}", path.display())),
        &path.display().to_string(),
        source.as_bytes(),
        &fsl_model_intake::package_input(documents.iter().copied()).unwrap(),
        &DependencyInput::default(),
    )
    .expect("the producer emits")
    .package()
    .bytes()
    .to_vec()
}
