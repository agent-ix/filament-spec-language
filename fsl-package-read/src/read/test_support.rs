// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec fixture admission helpers for facade-owned reader tests.

#![allow(unreachable_pub)]

use filament_contract_model::{
    CheckedArtifactRef, CheckedExtensionDefinition, CheckedPackageEvidence,
    CheckedPackageEvidenceInsertionError,
};
#[cfg(feature = "test-support")]
use filament_contract_model::CheckedPackageRefusalCode;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_semantics::library::LibraryName;
use serde_json::Value;

#[cfg(feature = "test-support")]
pub type FixtureGraph = (
    Vec<filament_contract_model::CheckedSemanticNodeV2>,
    Vec<filament_contract_model::CheckedSourceMapEntry>,
);

/// Why a shared fixture could not be constructed or admitted.
#[derive(Debug)]
pub enum FixtureSupportError {
    /// The published fixture file could not be read.
    Io(std::io::Error),
    /// A published fixture file was not valid JSON.
    Json(serde_json::Error),
    /// A required publication row was malformed.
    MalformedPublication,
    /// A fixture patch did not name an existing JSON location or valid operation.
    #[cfg(feature = "test-support")]
    InvalidPatch,
    /// A fixture package was refused during admission.
    #[cfg(feature = "test-support")]
    Admission {
        /// Reader refusal code.
        code: CheckedPackageRefusalCode,
        /// Reader refusal locus, when present.
        locus: Option<String>,
    },
    /// A non-envelope read failure occurred.
    Read(fsl_foundation::diagnostic::StageFailure<fsl_package_base::V2ReadRefusal>),
    /// Caller evidence conflicted while being assembled.
    Evidence(CheckedPackageEvidenceInsertionError),
    /// The fixture package name was invalid.
    LibraryName(fsl_semantics::library::InvalidLibraryName),
    /// The fixture source identity was invalid.
    SourceIdentity(fsl_foundation::source::provenance::InvalidProvenance),
}

impl std::fmt::Display for FixtureSupportError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io(error) => write!(formatter, "fixture file: {error}"),
            Self::Json(error) => write!(formatter, "fixture JSON: {error}"),
            Self::MalformedPublication => formatter.write_str("malformed fixture publication"),
            #[cfg(feature = "test-support")]
            Self::InvalidPatch => formatter.write_str("invalid fixture patch"),
            #[cfg(feature = "test-support")]
            Self::Admission { code, locus } => {
                write!(formatter, "fixture refused: {code:?} at {locus:?}")
            }
            Self::Read(failure) => write!(formatter, "fixture read: {failure:?}"),
            Self::Evidence(error) => write!(formatter, "fixture evidence: {error:?}"),
            Self::LibraryName(error) => write!(formatter, "fixture library name: {error:?}"),
            Self::SourceIdentity(error) => write!(formatter, "fixture source: {error:?}"),
        }
    }
}

/// Write the published proposal files into a temporary fixture directory.
pub fn fspec_directory() -> Result<tempfile::TempDir, FixtureSupportError> {
    let directory = tempfile::tempdir().map_err(FixtureSupportError::Io)?;
    for (path, bytes) in filament_specification::published_files("proposals/") {
        let target = directory.path().join(path);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent).map_err(FixtureSupportError::Io)?;
        } else {
            return Err(FixtureSupportError::MalformedPublication);
        }
        std::fs::write(target, bytes).map_err(FixtureSupportError::Io)?;
    }
    Ok(directory)
}

pub fn admitted_fixture(
    fixture: &str,
    envelope: &Value,
) -> Result<std::sync::Arc<filament_contract_model::CheckedPackageV2>, FixtureSupportError> {
    let evidence = fixture_evidence(fixture, envelope)?;
    let name = envelope
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("pkg");
    Ok(read_wire(envelope, name, &evidence)?.admitted)
}

/// The grouped witness read from its authored bytes without operand repair.
pub fn admitted_guard_family_witness(
) -> Result<std::sync::Arc<filament_contract_model::CheckedPackageV2>, FixtureSupportError> {
    let fixture = "fixtures/positive-guard-families.json";
    admitted_fixture_bytes(
        fixture,
        include_bytes!("../../../tests/fixtures/guard-families-witness.canonical.json"),
    )
}

/// Admit authored fixture bytes, with its published selected evidence only.
pub fn admitted_fixture_bytes(
    fixture: &str,
    bytes: &[u8],
) -> Result<std::sync::Arc<filament_contract_model::CheckedPackageV2>, FixtureSupportError> {
    let envelope: Value = serde_json::from_slice(bytes).map_err(FixtureSupportError::Json)?;
    let evidence = fixture_evidence(fixture, &envelope)?;
    let name = LibraryName::new(
        envelope["name"]
            .as_str()
            .ok_or(FixtureSupportError::MalformedPublication)?,
    )
    .map_err(FixtureSupportError::LibraryName)?;
    let source = RawSourceRef::new("fixture", "guard-families")
        .map_err(FixtureSupportError::SourceIdentity)?;
    let limits = super::V2ReadLimits::fixture();
    let (bounds, storage) = limits.execution_resources(&filament_exact::Cancel::new());
    Ok(super::read_checked_package_v2_at(
        bytes,
        name,
        source,
        limits,
        &evidence,
        &bounds,
        &storage,
    )
    .map_err(FixtureSupportError::Read)?
    .into_value()
    .admitted)
}

#[cfg(feature = "test-support")]
/// Admit the optionally patched fixture and return its graph nodes and source map.
pub fn admitted_fixture_graph(
    fixture: &str,
    patch: Option<&Value>,
) -> Result<FixtureGraph, FixtureSupportError> {
    read_fixture_graph(fixture, patch)
}

#[cfg(feature = "test-support")]
/// Read the optionally patched fixture with its selected evidence and project its graph.
pub fn read_fixture_graph(
    fixture: &str,
    patch: Option<&Value>,
) -> Result<FixtureGraph, FixtureSupportError> {
    let directory = fspec_directory()?;
    let path = directory
        .path()
        .join("proposals/checked-package-v2")
        .join(fixture);
    let bytes = std::fs::read(&path).map_err(FixtureSupportError::Io)?;
    let mut envelope: Value = serde_json::from_slice(&bytes).map_err(FixtureSupportError::Json)?;
    if let Some(patch) = patch {
        apply_json_patch(&mut envelope, patch)?;
    }
    let name = envelope
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("pkg");
    let evidence = fixture_evidence(fixture, &envelope)?;
    match read_wire(&envelope, name, &evidence) {
        Ok(read) => Ok((
            read.admitted.resolved_graph().nodes.clone(),
            read.admitted.source_map().to_vec(),
        )),
        Err(FixtureSupportError::Read(fsl_foundation::diagnostic::StageFailure::Refused(
            fsl_package_base::V2ReadRefusal::Envelope { refusal, .. },
        ))) => Err(FixtureSupportError::Admission {
            code: refusal.code,
            locus: refusal
                .loci
                .first()
                .and_then(|locus| locus.path.as_ref().map(|path| path.as_str().to_owned())),
        }),
        Err(other) => Err(other),
    }
}

fn read_wire(
    envelope: &Value,
    name: &str,
    evidence: &CheckedPackageEvidence,
) -> Result<crate::V2Read, FixtureSupportError> {
    let mut wire = envelope.clone();
    fsl_package_base::wire_id::write_operand_rows(&mut wire);
    let bytes = serde_json::to_vec(&wire).map_err(FixtureSupportError::Json)?;
    let limits = fsl_package_base::V2ReadLimits::fixture();
    let (bounds, storage) = limits.execution_resources(&filament_exact::Cancel::new());
    crate::internal::read::read_checked_package_v2_at(
        &bytes,
        LibraryName::new(name).map_err(FixtureSupportError::LibraryName)?,
        RawSourceRef::new("fsl-package-test", "fixture")
            .map_err(FixtureSupportError::SourceIdentity)?,
        limits,
        evidence,
        &bounds,
        &storage,
    )
    .map(fsl_foundation::diagnostic::Staged::into_value)
    .map_err(FixtureSupportError::Read)
}

fn fixture_evidence(
    fixture: &str,
    envelope: &Value,
) -> Result<CheckedPackageEvidence, FixtureSupportError> {
    let mut evidence = CheckedPackageEvidence::new();
    supply_extension_definitions(&mut evidence, envelope)?;
    if let Some(features) = envelope
        .get("lock")
        .and_then(|lock| lock.get("required_features"))
        .and_then(Value::as_array)
    {
        for feature in features.iter().filter_map(Value::as_str) {
            evidence.support_feature(feature);
        }
    }
    supply_dependency_packages(&mut evidence, envelope)?;
    supply_selected_document(&mut evidence, fixture, envelope)?;
    Ok(evidence)
}

fn supply_extension_definitions(
    evidence: &mut CheckedPackageEvidence,
    envelope: &Value,
) -> Result<(), FixtureSupportError> {
    #[derive(serde::Deserialize)]
    struct Published {
        reference: CheckedArtifactRef,
        definition: CheckedExtensionDefinition,
    }
    #[derive(serde::Deserialize)]
    struct File {
        definitions: Vec<Published>,
    }
    let Some(bytes) = published("proposals/checked-package-v2/extension-definitions.json") else {
        return Ok(());
    };
    let file: File = serde_json::from_slice(&bytes).map_err(FixtureSupportError::Json)?;
    let selections = envelope
        .get("lock")
        .and_then(|lock| lock.get("definition_selections"))
        .and_then(Value::as_array);
    for row in file.definitions {
        let selected = selections.is_some_and(|selections| {
            selections.iter().any(|selection| {
                selection.get("authority").and_then(Value::as_str) == Some(&row.reference.authority)
                    && selection.get("identity").and_then(Value::as_str)
                        == Some(&row.reference.identity)
            })
        });
        if selected {
            evidence
                .insert_extension_definition(row.reference, row.definition)
                .map_err(FixtureSupportError::Evidence)?;
        }
    }
    Ok(())
}

fn supply_dependency_packages(
    evidence: &mut CheckedPackageEvidence,
    envelope: &Value,
) -> Result<(), FixtureSupportError> {
    let Some(selections) = envelope
        .get("lock")
        .and_then(|lock| lock.get("dependency_selections"))
        .and_then(Value::as_array)
    else {
        return Ok(());
    };
    for selection in selections {
        let Some(name) = selection.get("identity").and_then(Value::as_str) else {
            continue;
        };
        let fixture = published_fixtures()?
            .into_iter()
            .find(|(_, candidate)| candidate.get("name").and_then(Value::as_str) == Some(name));
        let Some((path, fixture)) = fixture else {
            continue;
        };
        let child = fixture_evidence(&path, &fixture)?;
        let admitted = read_wire(&fixture, name, &child)?;
        evidence
            .insert_dependency_package(name, admitted.admitted)
            .map_err(FixtureSupportError::Evidence)?;
    }
    Ok(())
}

fn supply_selected_document(
    evidence: &mut CheckedPackageEvidence,
    fixture: &str,
    envelope: &Value,
) -> Result<(), FixtureSupportError> {
    let Some((identity, document)) = selected_document(fixture)? else {
        return Ok(());
    };
    let selected = envelope
        .get("semantic_graph")
        .and_then(|graph| graph.get("nodes"))
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .any(|node| {
            node.get("semantic_form") == Some(&Value::String("model_root".into()))
                && node
                    .get("owner")
                    .and_then(|owner| owner.get("identity"))
                    .and_then(Value::as_str)
                    == Some(identity.as_str())
        });
    if selected {
        evidence
            .insert_domain_package_document(identity, document)
            .map_err(FixtureSupportError::Evidence)?;
    }
    Ok(())
}

fn selected_document(fixture: &str) -> Result<Option<(String, Vec<u8>)>, FixtureSupportError> {
    let Some(bytes) = published("proposals/checked-package-v2/selected-documents.json") else {
        return Ok(None);
    };
    let selected: Value = serde_json::from_slice(&bytes).map_err(FixtureSupportError::Json)?;
    let Some(path) = selected
        .get("selected_documents")
        .and_then(|documents| documents.get(fixture))
        .and_then(Value::as_str)
    else {
        return Ok(None);
    };
    let Some(bytes) = published(&format!("proposals/checked-package-v2/{path}")) else {
        return Ok(None);
    };
    let document: Value = serde_json::from_slice(&bytes).map_err(FixtureSupportError::Json)?;
    let Some(identity) = document
        .get("package")
        .and_then(|package| package.get("identity"))
        .and_then(Value::as_str)
    else {
        return Err(FixtureSupportError::MalformedPublication);
    };
    Ok(Some((identity.to_owned(), bytes)))
}

fn published_fixtures() -> Result<Vec<(String, Value)>, FixtureSupportError> {
    filament_specification::published_files("proposals/checked-package-v2/fixtures/")
        .filter(|(path, _)| path.ends_with(".json"))
        .map(|(path, bytes)| {
            let relative = path
                .strip_prefix("proposals/checked-package-v2/")
                .ok_or(FixtureSupportError::MalformedPublication)?
                .to_owned();
            Ok((
                relative,
                serde_json::from_slice(bytes).map_err(FixtureSupportError::Json)?,
            ))
        })
        .collect()
}

fn published(path: &str) -> Option<Vec<u8>> {
    filament_specification::published_files("proposals/")
        .find_map(|(published_path, bytes)| (published_path == path).then(|| bytes.to_vec()))
}

#[cfg(feature = "test-support")]
/// Apply the explicit operations of an authored fixture patch.
pub fn apply_json_patch(document: &mut Value, patch: &Value) -> Result<(), FixtureSupportError> {
    let operations = patch.as_array().ok_or(FixtureSupportError::InvalidPatch)?;
    for operation in operations {
        let path = operation
            .get("path")
            .and_then(Value::as_str)
            .ok_or(FixtureSupportError::InvalidPatch)?;
        let (parent, member) = path
            .rsplit_once('/')
            .ok_or(FixtureSupportError::InvalidPatch)?;
        let member = member.replace("~1", "/").replace("~0", "~");
        let container = document
            .pointer_mut(parent)
            .ok_or(FixtureSupportError::InvalidPatch)?;
        let operation_name = operation
            .get("op")
            .and_then(Value::as_str)
            .ok_or(FixtureSupportError::InvalidPatch)?;
        let value = operation.get("value").cloned().unwrap_or(Value::Null);
        match (operation_name, container) {
            ("add" | "replace", Value::Object(object)) => {
                object.insert(member, value);
            }
            ("add", Value::Array(array)) if member == "-" => array.push(value),
            ("add", Value::Array(array)) => {
                let index = member
                    .parse::<usize>()
                    .map_err(|_| FixtureSupportError::InvalidPatch)?;
                if index > array.len() {
                    return Err(FixtureSupportError::InvalidPatch);
                }
                array.insert(index, value);
            }
            ("replace", Value::Array(array)) => {
                let index = member
                    .parse::<usize>()
                    .map_err(|_| FixtureSupportError::InvalidPatch)?;
                let target = array
                    .get_mut(index)
                    .ok_or(FixtureSupportError::InvalidPatch)?;
                *target = value;
            }
            ("remove", Value::Object(object)) => {
                object.remove(&member);
            }
            ("remove", Value::Array(array)) => {
                let index = member
                    .parse::<usize>()
                    .map_err(|_| FixtureSupportError::InvalidPatch)?;
                if index >= array.len() {
                    return Err(FixtureSupportError::InvalidPatch);
                }
                array.remove(index);
            }
            _ => return Err(FixtureSupportError::InvalidPatch),
        }
    }
    Ok(())
}
