// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-665-AC-5: inspect refusals name the caller's raw handoff operand and
//! the member file and pointer that caused the refusal.

use std::path::{Path, PathBuf};

use filament_contract_model::CheckedPackageRefusalCode;
use fsl_command::checked_handoff::{self, CheckedHandoffRequest, Corpus};
use fsl_command::command;
use fsl_command::package_inputs::Request;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::package_run::catalog_bound_mutations::catalog_refusal_cases;

fn source() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/fixtures/spine-compile.native")
}

pub(crate) fn write_handoff(directory: &Path) {
    write_handoff_of(directory, &std::fs::read(source()).expect("source fixture"));
}

fn write_handoff_of(directory: &Path, unit: &[u8]) {
    let source_file =
        tempfile::NamedTempFile::new_in(env!("CARGO_MANIFEST_DIR")).expect("temporary source file");
    std::fs::write(source_file.path(), unit).expect("write the unit");
    let source_path = PathBuf::from(
        source_file
            .path()
            .file_name()
            .expect("temporary source has a file name"),
    );
    checked_handoff::write(
        &CheckedHandoffRequest {
            emit: Request {
                source: source_path,
                package_name: "spine".to_owned(),
                models: Vec::new(),
                libraries: Vec::new(),
                execution_points: None,
                temporal_selections: Vec::new(),
                out: None,
            },
            corpus: Corpus::None,
            bounds: filament_exact::Bounds::new(
                fsl_replay_base::limits::default_value_limits(),
                filament_exact::Cancel::new(),
            ),
            storage: filament_exact::StorageBudget::new(
                filament_exact::StorageClass::Builder,
                1_000_000,
            ),
        },
        directory,
    )
    .expect("valid checked handoff is written");
}

fn refusal(directory: &Path, operand: &str) -> Value {
    let document = command::inspect_handoff_with_operand(directory, operand);
    let value: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).expect("outcome bytes"),
    )
    .expect("outcome JSON");
    assert_eq!(value["operation"], "inspect", "{value}");
    assert_eq!(value["category"], "refusal", "{value}");
    assert_eq!(value["diagnostics"].as_array().unwrap().len(), 1, "{value}");
    value
}

fn assert_input_locus(value: &Value, operand: &str, member: Option<&str>, pointer: Option<&str>) {
    assert_eq!(
        value["diagnostics"][0]["locus"],
        json!({
            "kind": "input",
            "member": member,
            "operand": operand,
            "pointer": pointer,
        }),
        "{value}"
    );
}

/// The exact caller operand survives inspection, and each listed refusal
/// names its input member and reader pointer as specified by FR-665-AC-5.
#[trace("TC-1748", "FR-665-AC-5")]
#[test]
fn handoff_refusal_loci_name_operand_member_and_pointer() {
    let root = tempfile::tempdir().expect("temporary root");
    let handoff = root.path().join("handoff");
    write_handoff(&handoff);

    let selection = handoff.join("selection.json");
    let selection_bytes = std::fs::read(&selection).expect("selection bytes");
    std::fs::remove_file(&selection).expect("remove selection");
    let missing = refusal(&handoff, "./handoff/");
    assert_eq!(missing["diagnostics"][0]["code"], "handoff-read");
    assert_input_locus(&missing, "./handoff/", Some("selection.json"), None);
    std::fs::write(&selection, &selection_bytes).expect("restore selection");

    let absent = root.path().join("absent");
    let missing_directory = refusal(&absent, "absent");
    assert_eq!(missing_directory["diagnostics"][0]["code"], "handoff-read");
    assert_input_locus(&missing_directory, "absent", None, None);

    let mut changed_selection: Value = serde_json::from_slice(&selection_bytes).unwrap();
    let counts = changed_selection["package"]["node_counts"]
        .as_object_mut()
        .expect("selection node counts");
    let (_, count) = counts.iter_mut().next().expect("at least one node count");
    *count = json!(count.as_u64().unwrap() + 1);
    std::fs::write(&selection, serde_json::to_vec(&changed_selection).unwrap())
        .expect("write changed selection");
    let mismatch = refusal(&handoff, "handoff");
    assert_eq!(
        mismatch["diagnostics"][0]["code"],
        "handoff-read-back-differs"
    );
    assert_input_locus(&mismatch, "handoff", Some("selection.json"), None);

    std::fs::write(&selection, &selection_bytes).expect("restore selection");
    let package = handoff.join("checked-package.json");
    let mut changed_package: Value =
        serde_json::from_slice(&std::fs::read(&package).expect("package bytes")).unwrap();
    changed_package["contract_version"] = json!("filament.checked-package/v1");
    std::fs::write(&package, serde_json::to_vec(&changed_package).unwrap())
        .expect("write wrong package version");
    let reader = refusal(&handoff, "handoff");
    assert_eq!(reader["diagnostics"][0]["code"], "handoff-reader");
    assert_input_locus(
        &reader,
        "handoff",
        Some("checked-package.json"),
        Some("/contract_version"),
    );
}

/// A changed byte, an empty file and a non-UTF-8 file are defects of the byte
/// stream: the strict reader refuses each `malformed_wire` with no pointer.
#[trace("TC-1748", "FR-665-AC-2")]
#[test]
fn damaged_package_bytes_get_the_strict_readers_refusal() {
    let root = tempfile::tempdir().expect("temporary root");
    let handoff = root.path().join("handoff");
    write_handoff(&handoff);
    let package = handoff.join("checked-package.json");
    let mut changed = std::fs::read(&package).expect("package bytes");
    changed[0] = b'!';

    for (label, bytes) in [
        ("one changed byte", changed.as_slice()),
        ("empty", b"".as_slice()),
        ("non-UTF-8", b"\xff".as_slice()),
    ] {
        std::fs::write(&package, bytes).expect("damage the package");
        let error = checked_handoff::verify(&handoff).expect_err(label);
        let checked_handoff::Error::ReaderRefused(refused) = error else {
            panic!("{label}: the strict reader decides: {error:?}");
        };
        assert_eq!(
            refused.code,
            CheckedPackageRefusalCode::MalformedWire,
            "{label}"
        );
        assert!(
            refused.loci.iter().all(|locus| locus.path.is_none()),
            "{label}: {refused:?}"
        );
        let outcome = refusal(&handoff, "handoff");
        assert_eq!(
            outcome["diagnostics"][0]["code"], "handoff-reader",
            "{label}"
        );
        assert_input_locus(&outcome, "handoff", Some("checked-package.json"), None);
    }
}

/// A package the reader admits and the sidecar accepts is verified, though it
/// is not the bytes the listed sources compile to.
#[trace("TC-1748", "FR-665-AC-2")]
#[test]
fn an_admitted_package_that_agrees_with_the_sidecar_is_verified() {
    let root = tempfile::tempdir().expect("temporary root");
    let handoff = root.path().join("handoff");
    write_handoff(&handoff);
    let package = handoff.join("checked-package.json");
    let mut changed: Value =
        serde_json::from_slice(&std::fs::read(&package).expect("package bytes")).unwrap();
    let end = changed
        .pointer_mut("/source_map/0/regions/0/end")
        .expect("a source region");
    *end = json!(end.as_u64().unwrap() + 1);
    std::fs::write(&package, serde_json::to_vec(&changed).unwrap()).expect("move the region");

    checked_handoff::verify(&handoff).expect("the reader and the sidecar agree");
    let document = command::inspect_handoff_with_operand(&handoff, "handoff");
    let outcome: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).expect("outcome bytes"),
    )
    .unwrap();
    assert_eq!(outcome["category"], "success", "{outcome}");
}

/// The handoff read is bound to a definition catalog with no extension
/// definition, so a changed law row gets FR-110-AC-16's refusal.
#[trace("TC-1748", "FR-665-AC-6", "FR-110-AC-16")]
#[test]
fn a_changed_law_selection_gets_the_catalog_bound_refusal() {
    let root = tempfile::tempdir().expect("temporary root");
    let handoff = root.path().join("handoff");
    write_handoff_of(
        &handoff,
        b"language \"ix:native\" edition \"1-draft\";\n\
          profile v = \"filament.value.complete/v1\";\n\
          profile d = \"filament.value.integer-division.floor/v1\";\n\
          function half using v(): Integer pure { -7 div 2 }\n",
    );
    checked_handoff::verify(&handoff).expect("the unchanged floor package verifies");
    let package = handoff.join("checked-package.json");
    let original: Value =
        serde_json::from_slice(&std::fs::read(&package).expect("package bytes")).unwrap();
    let index = original["lock"]["definition_selections"]
        .as_array()
        .expect("definition selections")
        .iter()
        .position(|row| row["identity"] == "filament.value.integer-division.floor/v1")
        .expect("floor law row");

    for case in catalog_refusal_cases(&original, index) {
        std::fs::write(&package, serde_json::to_vec(&case.package).unwrap()).unwrap();
        let error = checked_handoff::verify(&handoff).expect_err("a changed law row is refused");
        let checked_handoff::Error::ReaderRefused(refused) = error else {
            panic!("the strict reader decides: {error:?}");
        };
        assert_eq!(json!(refused.code), case.code, "{refused:?}");
        assert_eq!(json!(refused.cause), case.cause, "{refused:?}");
        let pointer = refused.loci[0].path.as_ref().expect("pointer").to_string();
        assert!(
            pointer.ends_with(&case.path),
            "expected {} in {pointer}",
            case.path
        );
        let outcome = refusal(&handoff, "handoff");
        assert_eq!(outcome["diagnostics"][0]["code"], "handoff-reader");
        assert_input_locus(
            &outcome,
            "handoff",
            Some("checked-package.json"),
            Some(&pointer),
        );
    }
}

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
const UNIT: &str =
    "// checked unit\nimport \"test/a\" as a; function answer using v(): Integer pure { 7 + a::answer() }\n";
const LIBRARY: &str = "// checked library\nfunction answer using v(): Integer pure { 21 }\n";

/// FR-665-AC-1's request over `unit.native` and one library, the unit under
/// source identity `unit_identity`, written to `directory/handoff`.
fn compile_handoff(directory: &Path, unit_identity: &str) -> PathBuf {
    std::fs::create_dir_all(directory).expect("request directory");
    std::fs::write(directory.join("unit.native"), format!("{HEADER}{UNIT}")).unwrap();
    std::fs::write(directory.join("lib.native"), format!("{HEADER}{LIBRARY}")).unwrap();
    let label = |file: &str, identity: &str| {
        json!({"file": file, "authority": "agent-ix", "identity": identity,
            "document": "InspectHandoff", "formal_revision": 1})
    };
    let request = json!({
        "models": [],
        "program": {"source": label("unit.native", unit_identity)},
        "libraries": [{"identity": "test/a", "source": label("lib.native", "test:lib:a")}],
        "handoff": {"directory": "handoff", "package_name": "inspect-handoff",
            "native_join": {"storage": 1_000_000}}
    });
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    command::compile(&command::CompileRequest::new(&path)).expect("AC-1's request exits 0");
    directory.join("handoff")
}

/// FR-517-AC-37: `compile` writes a handoff whose package passes 1 MiB, and
/// `inspect` and the library reader read it back.
#[trace("FR-517-AC-37")]
#[test]
fn a_handoff_above_one_mebibyte_is_written_and_read_back() {
    let directory = tempfile::tempdir().expect("request directory");
    let mut unit = HEADER.to_owned();
    for at in 0..160 {
        unit.push_str(&format!(
            "function f{at} using v(n: Int[0, 9]): Boolean pure {{ n <= 9 and n >= {} }}\n",
            at % 10
        ));
    }
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let request = json!({
        "models": [],
        "program": {"source": {"file": "unit.native", "authority": "agent-ix",
            "identity": "test:unit", "document": "InspectHandoff", "formal_revision": 1}},
        "handoff": {"directory": "handoff", "package_name": "inspect-handoff",
            "native_join": {"storage": 1_u64 << 30}}
    });
    let path = directory.path().join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    command::compile(&command::CompileRequest::new(&path)).expect("the handoff is written");
    let handoff = directory.path().join("handoff");
    let bytes = std::fs::metadata(handoff.join("checked-package.json"))
        .expect("the package is written")
        .len();
    assert!(
        (1 << 20..1 << 24).contains(&bytes),
        "the package has {bytes} bytes"
    );
    let selection: Value =
        serde_json::from_slice(&std::fs::read(handoff.join("selection.json")).unwrap()).unwrap();
    assert_eq!(
        selection["package"]["read_limits"]["bytes"],
        fsl_foundation::setting::DEFAULT_I2_INPUT_BYTES,
        "{selection}"
    );
    checked_handoff::compile(&handoff).expect("the directory recompiles to its package");
    assert_verified(&handoff);
}

/// `inspect --handoff` over `directory`: its exit code and outcome document.
fn inspect_outcome(directory: &Path) -> (u8, Value) {
    let document = command::inspect_handoff_with_operand(directory, "handoff");
    let value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).expect("outcome bytes"),
    )
    .expect("outcome JSON");
    (document.category().exit_code(), value)
}

fn assert_refused(directory: &Path, code: &str, member: &str) {
    let (exit, outcome) = inspect_outcome(directory);
    assert_eq!(exit, 20, "{outcome}");
    assert_eq!(outcome["operation"], "inspect", "{outcome}");
    assert_eq!(outcome["category"], "refusal", "{outcome}");
    assert_eq!(
        outcome["diagnostics"].as_array().unwrap().len(),
        1,
        "{outcome}"
    );
    assert_eq!(outcome["diagnostics"][0]["code"], code, "{outcome}");
    assert_input_locus(&outcome, "handoff", Some(member), None);
}

fn assert_verified(directory: &Path) {
    let (exit, outcome) = inspect_outcome(directory);
    assert_eq!(exit, 0, "{outcome}");
    assert_eq!(outcome["operation"], "inspect", "{outcome}");
    assert_eq!(outcome["category"], "success", "{outcome}");
}

fn edit(file: &Path, from: &str, to: &str) {
    let text = std::fs::read_to_string(file).expect("copied source");
    assert_eq!(
        text.matches(from).count(),
        1,
        "{from} occurs once in {file:?}"
    );
    std::fs::write(file, text.replace(from, to)).expect("edit the copied source");
}

fn sidecar_file(handoff: &Path, member: &str) -> PathBuf {
    let selection: Value =
        serde_json::from_slice(&std::fs::read(handoff.join("selection.json")).unwrap()).unwrap();
    let relative = match member {
        "unit" => selection["package"]["unit"]
            .as_str()
            .expect("unit file")
            .to_owned(),
        _ => selection["package"]["evidence"]["libraries"][0]["file"]
            .as_str()
            .expect("library file")
            .to_owned(),
    };
    handoff.join(relative)
}

/// The sidecar records the SHA-256 of each copied file, fixed here from the
/// files' known bytes rather than recomputed by the production helper.
#[trace("TC-1748", "FR-665-AC-7")]
#[test]
fn the_sidecar_records_the_sha256_of_each_copied_source() {
    let root = tempfile::tempdir().expect("temporary root");
    let handoff = compile_handoff(root.path(), "test:unit:a");
    let selection: Value =
        serde_json::from_slice(&std::fs::read(handoff.join("selection.json")).unwrap()).unwrap();
    assert_eq!(
        selection["package"]["unit_sha256"],
        "76909be7bd1040aaad7639e6a90f93219a2e712804a4872d0dfa79070fd86db9"
    );
    assert_eq!(
        selection["package"]["evidence"]["libraries"][0]["sha256"],
        "83e6ced71d8f9d04cbb48c9c79b815c6d5067d96845a00a8ca1a246dc24650d2"
    );
}

/// With `checked-package.json` deleted and the unit edited, the digest
/// refusal is the one given: the sources are read and checked first.
#[trace("TC-1748", "FR-665-AC-7")]
#[test]
fn a_digest_refusal_precedes_the_package_read() {
    let root = tempfile::tempdir().expect("temporary root");
    let handoff = compile_handoff(root.path(), "test:unit:a");
    let unit = sidecar_file(&handoff, "unit");
    let member = unit
        .strip_prefix(&handoff)
        .unwrap()
        .to_string_lossy()
        .replace('\\', "/");
    edit(&unit, "{ 7 +", "{ 8 +");
    std::fs::remove_file(handoff.join("checked-package.json")).unwrap();
    assert_refused(&handoff, "handoff-source-digest-differs", &member);
}

/// An edit of a copied source is refused `handoff-source-digest-differs` at
/// that file: the unit's `7` to `8`, a one-letter edit inside the unit's
/// comment that keeps every offset, and an edit of the library. The unchanged
/// directory is the control.
#[trace("TC-1748", "FR-665-AC-7")]
#[test]
fn inspect_refuses_handoff_with_edited_source() {
    for (file, from, to) in [
        ("unit", "{ 7 +", "{ 8 +"),
        ("unit", "// checked unit", "// khecked unit"),
        ("library", "{ 21 }", "{ 22 }"),
    ] {
        let root = tempfile::tempdir().expect("temporary root");
        let handoff = compile_handoff(root.path(), "test:unit:a");
        assert_verified(&handoff);
        let path = sidecar_file(&handoff, file);
        let member = path
            .strip_prefix(&handoff)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        edit(&path, from, to);
        assert_refused(&handoff, "handoff-source-digest-differs", &member);
    }
}

/// A `checked-package.json` written for the same unit under another source
/// identity is refused `handoff-source-identity-differs`; a package whose region moved is
/// still verified.
#[trace("TC-1748", "FR-665-AC-7")]
#[test]
fn inspect_refuses_package_from_other_source_identity() {
    let root = tempfile::tempdir().expect("temporary root");
    let handoff = compile_handoff(&root.path().join("first"), "test:unit:a");
    let other = compile_handoff(&root.path().join("second"), "test:unit:b");
    assert_verified(&handoff);
    let package = handoff.join("checked-package.json");
    let original = std::fs::read(&package).unwrap();
    let foreign = std::fs::read(other.join("checked-package.json")).unwrap();
    assert_ne!(foreign, original, "only the unit's source identity differs");
    std::fs::write(&package, foreign).unwrap();
    assert_refused(
        &handoff,
        "handoff-source-identity-differs",
        "checked-package.json",
    );

    let mut moved: Value = serde_json::from_slice(&original).unwrap();
    let end = moved.pointer_mut("/source_map/0/regions/0/end").unwrap();
    *end = json!(end.as_u64().unwrap() + 1);
    std::fs::write(&package, serde_json::to_vec(&moved).unwrap()).unwrap();
    assert_verified(&handoff);
}
