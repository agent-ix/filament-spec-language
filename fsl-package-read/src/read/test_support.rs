// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec fixture admission helpers for facade-owned reader tests.

#![allow(unreachable_pub)]

use filament_contract_model::{
    CheckedArtifactRef, CheckedExtensionDefinition, CheckedPackageEvidence,
    CheckedPackageRefusalCode,
};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_semantics::library::LibraryName;
use serde_json::Value;

pub type FixtureGraph = (
    Vec<filament_contract_model::CheckedSemanticNodeV2>,
    Vec<filament_contract_model::CheckedSourceMapEntry>,
);

pub fn fspec_directory() -> tempfile::TempDir {
    let directory = tempfile::tempdir().expect("a temporary FSpec view is available");
    for (path, bytes) in filament_specification::published_files("proposals/") {
        let target = directory.path().join(path);
        std::fs::create_dir_all(target.parent().expect("published file has a parent"))
            .expect("temporary FSpec directories are writable");
        std::fs::write(target, bytes).expect("temporary FSpec files are writable");
    }
    directory
}

pub fn admitted_fixture(
    fixture: &str,
    envelope: &Value,
) -> std::sync::Arc<filament_contract_model::CheckedPackageV2> {
    let evidence = fixture_evidence(fixture, envelope);
    let name = envelope["name"].as_str().unwrap_or("pkg");
    read_wire(envelope, name, &evidence)
        .unwrap_or_else(|failure| panic!("{fixture} is admitted: {failure:?}"))
        .admitted
}

pub fn admitted_fixture_graph(fixture: &str, patch: Option<&Value>) -> FixtureGraph {
    read_fixture_graph(fixture, patch)
        .unwrap_or_else(|refusal| panic!("{fixture} is admitted: {refusal:?}"))
}

pub fn read_fixture_graph(
    fixture: &str,
    patch: Option<&Value>,
) -> Result<FixtureGraph, (CheckedPackageRefusalCode, Option<String>)> {
    let directory = fspec_directory();
    let path = directory
        .path()
        .join("proposals/checked-package-v2")
        .join(fixture);
    let mut envelope: Value = serde_json::from_slice(
        &std::fs::read(&path).unwrap_or_else(|error| panic!("reading {}: {error}", path.display())),
    )
    .unwrap_or_else(|error| panic!("parsing {}: {error}", path.display()));
    if let Some(patch) = patch {
        apply_json_patch(&mut envelope, patch);
    }
    let name = envelope["name"].as_str().unwrap_or("pkg");
    let evidence = fixture_evidence(fixture, &envelope);
    match read_wire(&envelope, name, &evidence) {
        Ok(read) => Ok((
            read.admitted.resolved_graph().nodes.clone(),
            read.admitted.source_map().to_vec(),
        )),
        Err(fsl_foundation::diagnostic::StageFailure::Refused(
            fsl_package_base::V2ReadRefusal::Envelope { refusal, .. },
        )) => Err((
            refusal.code,
            refusal
                .loci
                .first()
                .and_then(|locus| locus.path.as_ref().map(|path| path.as_str().to_owned())),
        )),
        Err(other) => panic!("{fixture}: unexpected read outcome {other:?}"),
    }
}

fn read_wire(
    envelope: &Value,
    name: &str,
    evidence: &CheckedPackageEvidence,
) -> Result<
    crate::V2Read,
    fsl_foundation::diagnostic::StageFailure<fsl_package_base::V2ReadRefusal>,
> {
    let mut wire = envelope.clone();
    fsl_package_base::wire_id::write_operand_rows(&mut wire);
    let bytes = serde_json::to_vec(&wire).expect("fixture wire is JSON");
    crate::internal::read::read_checked_package_v2_at(
        &bytes,
        LibraryName::new(name).expect("fixture name is non-empty"),
        RawSourceRef::new("fsl-package-test", "fixture").expect("static identity is valid"),
        fsl_package_base::V2ReadLimits::fixture(),
        evidence,
    )
    .map(fsl_foundation::diagnostic::Staged::into_value)
}

fn fixture_evidence(fixture: &str, envelope: &Value) -> CheckedPackageEvidence {
    let mut evidence = CheckedPackageEvidence::new();
    supply_extension_definitions(&mut evidence, envelope);
    if let Some(features) = envelope["lock"]["required_features"].as_array() {
        for feature in features.iter().filter_map(Value::as_str) {
            evidence.support_feature(feature);
        }
    }
    supply_dependency_packages(&mut evidence, envelope);
    supply_selected_document(&mut evidence, fixture, envelope);
    evidence
}

fn supply_extension_definitions(evidence: &mut CheckedPackageEvidence, envelope: &Value) {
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
        return;
    };
    let file: File = serde_json::from_slice(&bytes).expect("published extension definitions parse");
    let selections = envelope["lock"]["definition_selections"].as_array();
    for row in file.definitions {
        let selected = selections.is_some_and(|selections| {
            selections.iter().any(|selection| {
                selection["authority"].as_str() == Some(&row.reference.authority)
                    && selection["identity"].as_str() == Some(&row.reference.identity)
            })
        });
        if selected {
            evidence
                .insert_extension_definition(row.reference, row.definition)
                .expect("unique published extension definition");
        }
    }
}

fn supply_dependency_packages(evidence: &mut CheckedPackageEvidence, envelope: &Value) {
    let Some(selections) = envelope["lock"]["dependency_selections"].as_array() else {
        return;
    };
    for selection in selections {
        let Some(name) = selection["identity"].as_str() else {
            continue;
        };
        let fixture = published_fixtures()
            .into_iter()
            .find(|(_, candidate)| candidate["name"].as_str() == Some(name));
        let Some((path, fixture)) = fixture else {
            continue;
        };
        let child = fixture_evidence(&path, &fixture);
        let admitted = read_wire(&fixture, name, &child)
            .unwrap_or_else(|failure| panic!("dependency {name} is admitted: {failure:?}"));
        evidence
            .insert_dependency_package(name, admitted.admitted)
            .expect("unique fixture dependency");
    }
}

fn supply_selected_document(
    evidence: &mut CheckedPackageEvidence,
    fixture: &str,
    envelope: &Value,
) {
    let Some((identity, document)) = selected_document(fixture) else {
        return;
    };
    let selected = envelope["semantic_graph"]["nodes"]
        .as_array()
        .into_iter()
        .flatten()
        .any(|node| {
            node["semantic_form"] == "model_root"
                && node["owner"]["identity"].as_str() == Some(identity.as_str())
        });
    if selected {
        evidence
            .insert_domain_package_document(identity, document)
            .expect("unique selected domain package");
    }
}

fn selected_document(fixture: &str) -> Option<(String, Vec<u8>)> {
    let bytes = published("proposals/checked-package-v2/selected-documents.json")?;
    let selected: Value = serde_json::from_slice(&bytes).expect("published document map parses");
    let path = selected["selected_documents"].get(fixture)?.as_str()?;
    let bytes = published(&format!("proposals/checked-package-v2/{path}"))?;
    let document: Value = serde_json::from_slice(&bytes).expect("published document parses");
    Some((document["package"]["identity"].as_str()?.to_owned(), bytes))
}

fn published_fixtures() -> Vec<(String, Value)> {
    filament_specification::published_files("proposals/checked-package-v2/fixtures/")
        .filter(|(path, _)| path.ends_with(".json"))
        .map(|(path, bytes)| {
            let relative = path
                .strip_prefix("proposals/checked-package-v2/")
                .expect("published fixture path has its prefix")
                .to_owned();
            (
                relative,
                serde_json::from_slice(&bytes).expect("published fixture parses"),
            )
        })
        .collect()
}

fn published(path: &str) -> Option<Vec<u8>> {
    filament_specification::published_files("proposals/")
        .find_map(|(published_path, bytes)| (published_path == path).then(|| bytes.to_vec()))
}

fn apply_json_patch(document: &mut Value, patch: &Value) {
    for operation in patch.as_array().expect("a fixture patch") {
        let path = operation["path"].as_str().expect("patch path");
        let (parent, member) = path.rsplit_once('/').expect("non-root patch path");
        let member = member.replace("~1", "/").replace("~0", "~");
        let container = document.pointer_mut(parent).expect("patch parent exists");
        match (
            operation["op"].as_str().expect("patch operation"),
            container,
        ) {
            ("add" | "replace", Value::Object(object)) => {
                object.insert(member, operation["value"].clone());
            }
            ("add", Value::Array(array)) if member == "-" => array.push(operation["value"].clone()),
            ("add", Value::Array(array)) => {
                array.insert(
                    member.parse().expect("array index"),
                    operation["value"].clone(),
                );
            }
            ("replace", Value::Array(array)) => {
                array[member.parse::<usize>().expect("array index")] = operation["value"].clone();
            }
            ("remove", Value::Object(object)) => {
                object.remove(&member);
            }
            ("remove", Value::Array(array)) => {
                array.remove(member.parse().expect("array index"));
            }
            (operation, _) => panic!("unsupported fixture patch {operation} at {path}"),
        }
    }
}
