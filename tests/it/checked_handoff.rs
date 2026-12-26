// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-517 and FR-518 (TC-1312, TC-1313): the checked-package handoff writer
//! and its adverse mutation corpus, over the ported IT-001 recipe.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use filament_contract_model::{
    read_checked_package, CheckedNodeKind, CheckedPackageDispatchResult, CheckedPackageEvidence,
    CheckedPackageReadLimits, CheckedPackageRefusal, CheckedPackageRefusalCause,
    CheckedPackageRefusalCode, CheckedPackageRefusalData, CheckedPackageRefusalLocation,
    CheckedPackageV2, ClockConfiguration, ClockExactNumber, ProtocolForm, TemporalForm,
};
use filament_exact::{Bounds, Stop, StorageBudget};
use fsl_command::checked_handoff::{
    compile, evidence, verify, write, write_with, CheckedHandoffRequest, CheckedHandoffSelection,
    Corpus, Environment, Error, ErrorCode, Inventory, InventoryReadError, InventoryRow,
    RealEnvironment, SelectionAxis, SelectionRefusal,
};
use fsl_command::package_inputs::{self, ClockSelection, Request};
use ix_trace_rs::trace;
use serde_json::Value;

const DIR: &str = "examples/checked-handoff";

/// The three packages of recipe R, one per clock kind: the unit file and the
/// clock configuration of each of its temporal clauses.
fn recipe(kind: &str) -> (&'static str, Vec<(&'static str, ClockConfiguration)>) {
    match kind {
        "event_position" => (
            "unit-event-position.native",
            vec![
                (
                    "Full",
                    ClockConfiguration::EventPosition {
                        sequence_authority: "events-authority".into(),
                    },
                ),
                (
                    "Partial",
                    ClockConfiguration::EventPosition {
                        sequence_authority: "events-authority".into(),
                    },
                ),
                (
                    "Due",
                    ClockConfiguration::EventPosition {
                        sequence_authority: "events-authority".into(),
                    },
                ),
                (
                    "DueLate",
                    ClockConfiguration::EventPosition {
                        sequence_authority: "events-authority".into(),
                    },
                ),
            ],
        ),
        "fixed_sample" => (
            "unit-fixed-sample.native",
            vec![(
                "DueSample",
                ClockConfiguration::FixedSample {
                    epoch: ClockExactNumber::Integer {
                        decimal: "0".into(),
                    },
                    period: ClockExactNumber::Integer {
                        decimal: "1".into(),
                    },
                    unit: "step".into(),
                },
            )],
        ),
        _ => (
            "unit-timestamped-event.native",
            vec![(
                "DueTimestamp",
                ClockConfiguration::TimestampedEvent {
                    timestamp_unit: "rfc3339".into(),
                },
            )],
        ),
    }
}

pub(super) fn request(kind: &str, corpus: Corpus) -> CheckedHandoffRequest {
    let (unit, clocks) = recipe(kind);
    CheckedHandoffRequest {
        emit: Request {
            source: PathBuf::from(format!("{DIR}/{unit}")),
            package_name: "r".into(),
            models: vec![PathBuf::from(format!("{DIR}/model.semantic-ir.json"))],
            libraries: vec![(
                "agent-ix/checked-handoff-library".into(),
                PathBuf::from(format!("{DIR}/library.native")),
            )],
            execution_points: None,
            temporal_selections: clocks
                .into_iter()
                .map(|(clause, clock)| ClockSelection {
                    clause: clause.into(),
                    clock,
                })
                .collect(),
            out: None,
        },
        corpus,
        bounds: filament_exact::Bounds::new(
            fsl_replay_base::limits::default_value_limits(),
            filament_exact::Cancel::new(),
        ),
        storage: filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            fsl_package::V2ReadLimits::fixture().storage,
        ),
    }
}

/// R's model with `Amount` and `Total` as the bounded integer scalars they
/// were before FR-517-AC-13, so that no type of the model names the unit `U`.
pub(super) fn integer_model() -> Value {
    let mut model: Value =
        serde_json::from_slice(&std::fs::read(format!("{DIR}/model.semantic-ir.json")).unwrap())
            .unwrap();
    for name in ["Amount", "Total"] {
        let declared = model["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|declared| {
                declared["identity"]
                    .as_str()
                    .unwrap()
                    .ends_with(&format!("/{name}"))
            })
            .unwrap();
        let object = declared.as_object_mut().unwrap();
        object.remove("target");
        object.insert("scalar".into(), "integer".into());
        object.insert(
            "kind".into(),
            serde_json::json!({"module": "agent-ix/checked-handoff", "name": "value_type"}),
        );
        for constraint in object["constraints"].as_array_mut().unwrap() {
            constraint["appliesTo"] = "ix://filament/native/Integer".into();
        }
    }
    model
}

pub(super) const KINDS: [&str; 3] = ["event_position", "fixed_sample", "timestamped_event"];

pub(super) use super::bare_equality::tree;

/// The refusal a reader double gives a package that is not the base.
fn other_refusal(bounds: &Bounds, storage: &StorageBudget) -> Result<CheckedPackageRefusal, Stop> {
    CheckedPackageRefusal::from_data(
        CheckedPackageRefusalData {
            code: CheckedPackageRefusalCode::InvalidPackage,
            loci: vec![CheckedPackageRefusalLocation {
                path: None,
                source_region: None,
            }],
            cause: None,
            locus: None,
            contract_version: None,
            document_pointer: None,
            extension_detail: None,
            protocol_detail: None,
            type_argument_detail: None,
            selected_function_name: None,
            clause_occurrence: None,
        },
        bounds,
        storage,
    )
}

/// The real stages with one injected difference.
#[derive(Default)]
struct Double {
    /// Give every read after the first the refusal `other_refusal`.
    wrong_case_refusal: bool,
    /// Give every read the refusal `other_refusal`.
    refuse_reads: bool,
    /// Read these bytes instead of the first package read: an admitted
    /// package that is not the one the unit compiled to.
    substitute_first_read: Option<Vec<u8>>,
    /// Fail the write of the file with this index.
    fail_write_at: Option<usize>,
    reads: Cell<usize>,
}

impl Environment for Double {
    fn read(
        &self,
        bytes: &[u8],
        limits: fsl_package::V2ReadLimits,
        evidence: &CheckedPackageEvidence,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<CheckedPackageDispatchResult, Stop> {
        let first = self.reads.get() == 0;
        self.reads.set(self.reads.get() + 1);
        if self.refuse_reads || (self.wrong_case_refusal && !first) {
            return other_refusal(bounds, storage).map(CheckedPackageDispatchResult::Refused);
        }
        if let (true, Some(substitute)) = (first, &self.substitute_first_read) {
            return RealEnvironment.read(substitute, limits, evidence, bounds, storage);
        }
        RealEnvironment.read(bytes, limits, evidence, bounds, storage)
    }

    fn check(
        &self,
        selection: &CheckedHandoffSelection,
        package: &CheckedPackageV2,
    ) -> Result<(), SelectionRefusal> {
        selection.check(package)
    }

    fn write_file(&self, index: usize, path: &Path, contents: &[u8]) -> std::io::Result<()> {
        if self.fail_write_at == Some(index) {
            return Err(std::io::Error::other("injected"));
        }
        std::fs::write(path, contents)
    }
}

/// The handoff of `kind` written with `double` into a fresh directory.
fn written(kind: &str, corpus: Corpus, double: &Double) -> (tempfile::TempDir, PathBuf) {
    let holder = tempfile::tempdir().expect("temporary directory");
    let out = holder.path().join("handoff");
    write_with(
        &fsl_cst::ParserContext::new(),
        &request(kind, corpus),
        &out,
        double,
    )
    .expect("the handoff is written");
    (holder, out)
}

pub(super) fn admitted(bytes: &[u8], evidence: &CheckedPackageEvidence) -> Box<CheckedPackageV2> {
    match read_checked_package(bytes, CheckedPackageReadLimits::bounded(), evidence) {
        CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("the reader refused the package: {other:?}"),
    }
}

const SOURCE_LABEL: &str = "sources/source/examples/checked-handoff/unit-event-position.native";

/// Whether `segment` is a file name Windows accepts, and every `%` in it starts
/// an escape of two upper-case hexadecimal digits.
fn windows_portable(segment: &str) -> bool {
    let stem = segment
        .split('.')
        .next()
        .unwrap_or_default()
        .trim_end_matches(' ')
        .to_ascii_uppercase();
    let device = ["CON", "PRN", "AUX", "NUL"].contains(&stem.as_str())
        || ["COM", "LPT"].iter().any(|prefix| {
            stem.strip_prefix(prefix).is_some_and(|n| {
                matches!(
                    n.chars().collect::<Vec<_>>()[..],
                    ['1'..='9' | '\u{B9}' | '\u{B2}' | '\u{B3}']
                )
            })
        });
    let escapes = segment == "%"
        || segment.match_indices('%').all(|(at, _)| {
            segment
                .get(at + 1..at + 3)
                .is_some_and(|hex| hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'A'..=b'F')))
        });
    !segment.is_empty()
        && !segment
            .chars()
            .any(|c| "<>:\"\\|?*".contains(c) || c.is_control())
        && !segment.ends_with(['.', ' '])
        && !device
        && escapes
}

/// Every component of every path of `files` is a portable Windows file name.
fn assert_portable(files: &std::collections::BTreeMap<String, Vec<u8>>) {
    for path in files.keys() {
        for component in Path::new(path).components() {
            let name = component.as_os_str().to_str().unwrap();
            assert!(windows_portable(name), "{path}: {name} is not portable");
        }
    }
}

/// FR-517-AC-34: no path under the handoff directory holds a character, a
/// name or an ending Windows refuses; the written unit name is the exact
/// escape of its request path; `compile` and `inspect --handoff` read the
/// directory back; and the old colon name and a noncanonical spelling are
/// refused.
#[trace("FR-517-AC-34")]
#[test]
fn handoff_file_names_are_portable() {
    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    assert_portable(&tree(&out));

    let holder = tempfile::tempdir().unwrap();
    let directory = holder.path().join("100%").join("caf\u{e9} dir");
    std::fs::create_dir_all(&directory).unwrap();
    let unit = directory.join("unit-event-position.native");
    std::fs::copy(format!("{DIR}/unit-event-position.native"), &unit).unwrap();
    let mut request = request("event_position", Corpus::None);
    request.emit.source = unit.clone();
    let out = holder.path().join("handoff");
    write(&request, &out).expect("the handoff is written");
    let files = tree(&out);
    assert_portable(&files);
    let sidecar: Value = serde_json::from_slice(&files["selection.json"]).unwrap();
    let unit_file = sidecar["package"]["unit"].as_str().unwrap();
    // The request path is one segment per `/`: a host whose paths use another
    // separator writes that separator as `%5C`.
    let separator = if std::path::MAIN_SEPARATOR == '/' {
        "/"
    } else {
        "%5C"
    };
    let suffix =
        format!("{separator}100%25{separator}caf\u{e9} dir{separator}unit-event-position.native");
    assert!(unit_file.ends_with(&suffix), "{unit_file}");
    assert!(unit_file.starts_with("sources/source/"), "{unit_file}");
    let on_disk = unit_file.replace('/', std::path::MAIN_SEPARATOR_STR);
    assert_eq!(files[&on_disk], std::fs::read(&unit).unwrap());
    compile(&out).expect("the directory reads back");
    verify(&out).expect("the directory verifies");
    let document = fsl_command::command::inspect_handoff_with_operand(&out, "handoff");
    let outcome: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
    )
    .unwrap();
    assert_eq!(outcome["category"], "success", "{outcome}");

    let refused = |scratch: &str, unit: &str, moved: Option<(&str, &str)>| {
        let copy = holder.path().join(scratch);
        copy_tree(&out, &copy);
        if let Some((from, to)) = moved {
            let to = copy.join(to);
            std::fs::create_dir_all(to.parent().unwrap()).unwrap();
            std::fs::rename(copy.join(from), to).unwrap();
        }
        edit_sidecar(&copy, |sidecar| {
            sidecar["package"]["unit"] = unit.into();
        });
        (
            compile(&copy).unwrap_err().code(),
            verify(&copy).unwrap_err().code(),
        )
    };
    assert_eq!(
        refused("old-name", "sources/source:unit.native", None),
        (ErrorCode::Label, ErrorCode::Label)
    );
    let noncanonical = unit_file.replace("unit-event", "unit%2Devent");
    assert_ne!(noncanonical, unit_file);
    assert_eq!(
        refused(
            "noncanonical",
            &noncanonical,
            Some((&unit_file, &noncanonical))
        ),
        (ErrorCode::Label, ErrorCode::Label)
    );
    let lowercase = unit_file.replace("%25", "%2a");
    assert_eq!(
        refused("lowercase", &lowercase, Some((&unit_file, &lowercase))),
        (ErrorCode::Label, ErrorCode::Label)
    );
}

/// A request whose libraries are the given paths, the first under the
/// identity the unit imports.
fn request_with_libraries(paths: &[PathBuf]) -> CheckedHandoffRequest {
    let mut request = request("event_position", Corpus::None);
    request.emit.libraries = paths
        .iter()
        .enumerate()
        .map(|(index, path)| {
            let identity = if index == 0 {
                "agent-ix/checked-handoff-library".to_owned()
            } else {
                format!("agent-ix/other-library-{index}")
            };
            (identity, path.clone())
        })
        .collect();
    request
}

/// Copy the library fixture to every path of `paths`, creating each parent
/// directory. A host that cannot hold all of them, because two names differ
/// only in letter case there, gets `None`.
fn library_copies(root: &Path, paths: &[&str]) -> Option<Vec<PathBuf>> {
    let mut copies = Vec::new();
    for relative in paths {
        let path = root.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).ok()?;
        std::fs::copy(format!("{DIR}/library.native"), &path).ok()?;
        copies.push(path);
    }
    let held = copies.iter().all(|path| path.is_file());
    held.then_some(copies)
}

/// FR-517-AC-35: two files of one handoff whose names differ only in letter
/// case, or a file whose name is a directory prefix of another file's name
/// once case is folded, are refused before anything is written; files that
/// share a directory are written.
#[trace("FR-517-AC-35")]
#[test]
fn names_that_clash_on_windows_write_nothing() {
    let clashing: [&[&str]; 3] = [
        &["libs/Lib.native", "libs/lib.native"],
        &["libs/Lib.native", "libs/lib.native/helper.native"],
        &["libs/lib.native/helper.native", "libs/Lib.native"],
    ];
    for (case, names) in clashing.iter().enumerate() {
        let holder = tempfile::tempdir().unwrap();
        let Some(paths) = library_copies(holder.path(), names) else {
            continue; // a case-insensitive host cannot hold both inputs
        };
        let out = holder.path().join("handoff");
        let error = write(&request_with_libraries(&paths), &out).unwrap_err();
        assert_eq!(error.code(), ErrorCode::Label, "{names:?}: {error:?}");
        assert!(!out.exists(), "case {case}");
    }

    let holder = tempfile::tempdir().unwrap();
    let paths = library_copies(holder.path(), &["libs/a.native", "libs/b.native"]).unwrap();
    let out = holder.path().join("handoff");
    write(&request_with_libraries(&paths), &out).expect("files that share a directory are written");
    compile(&out).expect("the directory reads back");
}

/// FR-517-AC-1: every path of the Outputs table, `inventory.json` included, and
/// no `mutations/` for a `None` corpus. The package bytes are those
/// `package_inputs::emit` returns.
#[trace("FR-517-AC-1", "FR-042-AC-15", "FR-048-AC-10", "TC-1312", "TC-135")]
#[test]
fn the_directory_holds_the_outputs_table() {
    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    let files = tree(&out);
    let paths: Vec<&str> = files.keys().map(String::as_str).collect();
    assert_eq!(
        paths,
        [
            "checked-package.json",
            "dependencies.json",
            "dependencies/0/checked-package.json",
            "dependencies/0/equality.json",
            "dependencies/0/identities.json",
            "equality.json",
            "identities.json",
            "inventory.json",
            "models/0.json",
            "selection.json",
            "sources/library/examples/checked-handoff/library.native",
            SOURCE_LABEL,
        ]
    );
    let request = request("event_position", Corpus::None);
    assert_eq!(
        files["checked-package.json"],
        package_inputs::emit(&request.emit).unwrap()
    );
    assert_eq!(
        files[SOURCE_LABEL],
        std::fs::read(&request.emit.source).unwrap()
    );
    assert_eq!(
        files["models/0.json"],
        std::fs::read(&request.emit.models[0]).unwrap()
    );
}

/// The wire node id strings of the package's nodes.
fn package_node_ids(package: &[u8]) -> Vec<Value> {
    let wire = crate::support::resolved_package(package);
    wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|node| node["node_id"].clone())
        .collect()
}

/// FR-517-AC-11: R's directory holds `inventory.json` in the format
/// `filament.checked-handoff.inventory/1` with the formal identity the file name
/// selects, non-empty rows, `observed_count` equal to their number, every
/// requirement row naming a node of `checked-package.json`, the requirement
/// records before the pending obligations; two writes give equal files.
#[trace("FR-517-AC-11", "TC-1312")]
#[test]
fn each_directory_holds_the_inventory_of_its_unit() {
    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    let files = tree(&out);
    let bytes = &files["inventory.json"];
    assert_eq!(bytes.last(), Some(&b'\n'));
    let file: Value = serde_json::from_slice(bytes).unwrap();
    assert_eq!(file["format"], "filament.checked-handoff.inventory/1");
    assert_eq!(file["owner"], "fsl");
    assert_eq!(
        file["scope"],
        "fsl_checked_requirements_and_pending_obligations"
    );
    assert_eq!(
        file["source"],
        serde_json::json!({"document": "unit-event-position.native", "revision": 1})
    );
    assert_eq!(file["completeness"], "complete");
    let rows = file["rows"].as_array().unwrap();
    assert!(!rows.is_empty());
    assert_eq!(file["observed_count"], rows.len());
    let nodes = package_node_ids(&files["checked-package.json"]);
    let mut seen_obligation = false;
    let mut records = 0;
    for row in rows {
        match row["kind"].as_str().unwrap() {
            "requirement_record" => {
                assert!(!seen_obligation, "records come before obligations");
                records += 1;
                assert!(nodes.contains(&row["node"]), "{row}");
                assert!(!row["role"].as_str().unwrap().is_empty());
            }
            "pending_obligation" => {
                seen_obligation = true;
                assert_eq!(row["unit"], 0);
                assert!(row["start"].as_u64().unwrap() < row["end"].as_u64().unwrap());
            }
            other => panic!("row kind {other}"),
        }
    }
    assert!(records > 0);
    let (_again, second) = written("event_position", Corpus::None, &Double::default());
    assert_eq!(tree(&second)["inventory.json"], *bytes);
}

/// The unit of the inventory vector of FR-517: `fsl_inventory` over it returns
/// two requirement records and two pending obligations.
const VECTOR_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function f using v(x: Int[0, 9], p: Boolean): Integer pure { if p then x + 1 else x + 1 }\n";

/// The directory written for the vector unit, and the wire node id strings of
/// its two requirement records.
fn vector_directory() -> (tempfile::TempDir, BTreeMap<String, Vec<u8>>) {
    vector_directory_named("unit.native")
}

/// [`vector_directory`] with the unit in a file called `name`.
fn vector_directory_named(name: &str) -> (tempfile::TempDir, BTreeMap<String, Vec<u8>>) {
    unit_directory(name, VECTOR_UNIT)
}

/// The handoff directory written for the unit `text` in a file called `name`.
fn unit_directory(name: &str, text: &str) -> (tempfile::TempDir, BTreeMap<String, Vec<u8>>) {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join(name);
    std::fs::write(&source, text).unwrap();
    let request = CheckedHandoffRequest {
        emit: Request {
            source,
            package_name: "vector".into(),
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
            fsl_package::V2ReadLimits::fixture().storage,
        ),
    };
    let out = dir.path().join("handoff");
    write(&request, &out).expect("the vector handoff is written");
    let files = tree(&out);
    (dir, files)
}

/// The bytes of the vector, `n0` and `n1` the node id texts.
fn vector_bytes(n0: &str, n1: &str) -> String {
    format!(
        r#"{{
  "format": "filament.checked-handoff.inventory/1",
  "owner": "fsl",
  "scope": "fsl_checked_requirements_and_pending_obligations",
  "source": {{
    "document": "unit.native",
    "revision": 1
  }},
  "completeness": "complete",
  "observed_count": 4,
  "rows": [
    {{
      "kind": "requirement_record",
      "node": {n0},
      "role": "expression",
      "ordinal": 0
    }},
    {{
      "kind": "requirement_record",
      "node": {n1},
      "role": "expression",
      "ordinal": 1
    }},
    {{
      "kind": "pending_obligation",
      "declaration": 0,
      "unit": 0,
      "start": 153,
      "end": 158,
      "capability_kind": "value-validity"
    }},
    {{
      "kind": "pending_obligation",
      "declaration": 0,
      "unit": 0,
      "start": 164,
      "end": 169,
      "capability_kind": "value-validity"
    }}
  ]
}}
"#
    )
}

/// FR-517-AC-11: the bytes of the vector unit are exactly the encoding the
/// section states, with `unit.native` as the formal identity.
#[trace("FR-517-AC-11", "TC-1312")]
#[test]
fn the_vector_unit_writes_the_stated_bytes() {
    let (_dir, files) = vector_directory();
    let file: Value = serde_json::from_slice(&files["inventory.json"]).unwrap();
    let text = String::from_utf8(files["inventory.json"].clone()).unwrap();
    // The node member's own bytes, as the file spells them at row depth.
    let spelled = |from: usize| {
        let start = text[from..].find("\"node\": ").unwrap() + from + "\"node\": ".len();
        let end = start + text[start..].find(",\n      \"role\"").unwrap();
        (text[start..end].to_owned(), end)
    };
    let (n0, after) = spelled(0);
    let (n1, _) = spelled(after);
    assert_eq!(text, vector_bytes(&n0, &n1));
    let nodes = package_node_ids(&files["checked-package.json"]);
    assert!(nodes.contains(&file["rows"][0]["node"]));
    assert!(nodes.contains(&file["rows"][1]["node"]));
    // Both records are occurrences of the one guarded node (ordinals 0 and 1).
    assert_eq!(file["rows"][0]["node"], file["rows"][1]["node"]);
    assert_eq!(file["rows"][0]["ordinal"], 0);
    assert_eq!(file["rows"][1]["ordinal"], 1);
}

/// FR-517-AC-11: each requirement row names the node of its own occurrence. In
/// a unit whose two guarded branches are different expressions the records sit
/// on different nodes, and the package's source map gives each node's region:
/// the region of row k is the span of the k-th pending obligation, so rows
/// carrying each other's node ids fail.
#[trace("FR-517-AC-11", "TC-1312")]
#[test]
fn each_requirement_row_names_the_node_of_its_occurrence() {
    let text = VECTOR_UNIT.replace("else x + 1", "else x + 2");
    assert_ne!(text, VECTOR_UNIT);
    let (_dir, files) = unit_directory("unit.native", &text);
    let file: Value = serde_json::from_slice(&files["inventory.json"]).unwrap();
    let package: Value = serde_json::from_slice(&files["checked-package.json"]).unwrap();
    let rows = file["rows"].as_array().unwrap();
    let records: Vec<&Value> = rows
        .iter()
        .filter(|row| row["kind"] == "requirement_record")
        .collect();
    let obligations: Vec<&Value> = rows
        .iter()
        .filter(|row| row["kind"] == "pending_obligation")
        .collect();
    assert_eq!((records.len(), obligations.len()), (2, 2));
    assert_ne!(records[0]["node"], records[1]["node"]);
    for (record, obligation) in records.iter().zip(&obligations) {
        let entry = package["source_map"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| {
                entry["node_id"] == record["node"]
                    && entry["role"] == record["role"]
                    && entry["ordinal"] == record["ordinal"]
            })
            .unwrap_or_else(|| panic!("no source-map entry for {record}"));
        let spans: Vec<(u64, u64)> = entry["regions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|region| {
                (
                    region["start"].as_u64().unwrap(),
                    region["end"].as_u64().unwrap(),
                )
            })
            .collect();
        assert!(
            spans.contains(&(
                obligation["start"].as_u64().unwrap(),
                obligation["end"].as_u64().unwrap()
            )),
            "{record} has regions {spans:?}, not the span of {obligation}"
        );
    }
}

/// FR-517-AC-11: the formal identity is the file name with each character
/// outside the document alphabet replaced by `_`, prefixed with `u` when it
/// does not start with an ASCII letter; the revision is 1.
#[trace("FR-517-AC-11", "TC-1312")]
#[test]
fn the_formal_identity_sanitizes_the_file_name() {
    for (name, document) in [
        ("9 odd:unit.native", "u9_odd_unit.native"),
        ("_a b.native", "u_a_b.native"),
        ("Plain-1.v2.native", "Plain-1.v2.native"),
    ] {
        let (_dir, files) = vector_directory_named(name);
        let inventory = Inventory::read(&files["inventory.json"]).unwrap();
        assert_eq!(inventory.source().document, document, "{name}");
        assert_eq!(inventory.source().revision, 1);
    }
}

/// FR-517-AC-17: `Inventory::read` over the bytes `write` produced returns
/// the file's rows, and two reads of equal bytes are equal.
#[trace("FR-517-AC-17", "TC-1312")]
#[test]
fn the_reader_returns_the_rows_the_writer_wrote() {
    let (_dir, files) = vector_directory();
    let bytes = &files["inventory.json"];
    let file: Value = serde_json::from_slice(bytes).unwrap();
    let inventory = Inventory::read(bytes).unwrap();
    assert_eq!(inventory, Inventory::read(bytes).unwrap());
    assert_eq!(inventory.source().document, "unit.native");
    assert_eq!(inventory.source().revision, 1);
    let node = |at: usize| serde_json::from_value(file["rows"][at]["node"].clone()).unwrap();
    let pending = |start, end| InventoryRow::PendingObligation {
        declaration: 0,
        unit: 0,
        start,
        end,
        capability_kind: "value-validity".into(),
    };
    assert_eq!(
        inventory.rows(),
        [
            InventoryRow::RequirementRecord {
                node: node(0),
                role: "expression".into(),
                ordinal: 0,
            },
            InventoryRow::RequirementRecord {
                node: node(1),
                role: "expression".into(),
                ordinal: 1,
            },
            pending(153, 158),
            pending(164, 169),
        ]
    );
}

/// FR-517-AC-17: each refusal vector of the section gets its stated error and
/// no value.
#[trace("FR-517-AC-17", "TC-1312")]
#[test]
fn the_reader_refuses_each_vector() {
    let (_dir, files) = vector_directory();
    let text = String::from_utf8(files["inventory.json"].clone()).unwrap();
    let refused = |text: &str| Inventory::read(text.as_bytes()).unwrap_err();
    let swap = |from: &str, to: &str| {
        assert!(text.contains(from), "{from}");
        text.replacen(from, to, 1)
    };
    assert!(matches!(
        refused(&swap("\"observed_count\": 4", "\"observed_count\": 3")),
        InventoryReadError::Malformed(_)
    ));
    match refused(&swap("inventory/1", "inventory/2")) {
        InventoryReadError::Format(format) => {
            assert_eq!(format, "filament.checked-handoff.inventory/2")
        }
        other => panic!("{other:?}"),
    }
    assert!(matches!(
        refused(&swap("\"requirement_record\"", "\"criterion\"")),
        InventoryReadError::Malformed(_)
    ));
    assert!(matches!(
        refused(&swap("\"complete\"", "\"incomplete\"")),
        InventoryReadError::Malformed(_)
    ));
    assert!(matches!(
        refused(&swap("\"start\": 153", "\"start\": 10.0")),
        InventoryReadError::Malformed(_)
    ));
    assert!(matches!(
        refused(&swap(
            "\"owner\": \"fsl\",",
            "\"owner\": \"fsl\", \"owner\": \"fsl\","
        )),
        InventoryReadError::Malformed(_)
    ));
    assert!(matches!(refused(""), InventoryReadError::Malformed(_)));
    // The format decides before the shape: a /2 file of another shape is `Format`.
    match refused(r#"{"format": "filament.checked-handoff.inventory/2", "rows": 7}"#) {
        InventoryReadError::Format(format) => {
            assert_eq!(format, "filament.checked-handoff.inventory/2")
        }
        other => panic!("{other:?}"),
    }
    assert!(matches!(
        refused(r#"{"rows": []}"#),
        InventoryReadError::Malformed(_)
    ));
    // A repeated or foreign row member, and a row missing a member of its kind.
    assert!(matches!(
        refused(&swap(
            "\"role\": \"expression\",",
            "\"role\": \"expression\", \"role\": \"expression\","
        )),
        InventoryReadError::Malformed(_)
    ));
    assert!(matches!(
        refused(&swap(
            "\"role\": \"expression\",",
            "\"role\": \"expression\", \"extra\": 1,"
        )),
        InventoryReadError::Malformed(_)
    ));
    assert!(matches!(
        refused(&swap(
            "\"capability_kind\": \"value-validity\"",
            "\"start\": 1"
        )),
        InventoryReadError::Malformed(_)
    ));
}

/// FR-517-AC-2: the package read with evidence from the written files is
/// admitted, `CheckedHandoffSelection::check` passes, and the sidecar rows name the
/// clauses and clock rows of the package.
#[trace("FR-517-AC-2", "FR-048-AC-10", "TC-1312", "TC-135")]
#[test]
fn the_written_package_is_admitted_and_matches_its_sidecar() {
    for kind in KINDS {
        let (_holder, out) = written(kind, Corpus::None, &Double::default());
        let files = tree(&out);
        let mut held = evidence(&request(kind, Corpus::None)).expect("evidence");
        // An equal document is accepted; a different one would conflict.
        held.insert_domain_package_document(
            "agent-ix/checked-handoff",
            files["models/0.json"].as_slice(),
        )
        .expect("models/0.json is the document the evidence holds");
        let package = admitted(&files["checked-package.json"], &held);
        let selection =
            CheckedHandoffSelection::read(&files["selection.json"]).expect("sidecar parses");
        // FR-048-AC-10: the lock keeps every selection the request makes, as
        // exactly this role list (the protocol profile only where the unit
        // has a protocol clause), the selected library, and the domain
        // package whose document the evidence holds.
        let temporal = match kind {
            "event_position" => "filament.temporal.event-position.false-extension/v1",
            "fixed_sample" => "filament.temporal.fixed-sample.false-extension/v1",
            _ => "filament.temporal.timestamped-event.finite-window/v1",
        };
        let mut expected_roles = Vec::new();
        if kind == "event_position" {
            expected_roles.push(("protocol_profile", "filament.protocol.finite-global/v1"));
        }
        expected_roles.push(("temporal_profile", temporal));
        let lock = serde_json::to_value(package.lock()).unwrap();
        let roles: Vec<(&str, &str)> = lock["profile_selections"]
            .as_array()
            .unwrap()
            .iter()
            .map(|selected| {
                (
                    selected["role"].as_str().unwrap(),
                    selected["definition"]["identity"].as_str().unwrap(),
                )
            })
            .collect();
        assert_eq!(roles, expected_roles, "{kind}: the lock's role selections");
        assert_eq!(
            lock["dependency_selections"],
            serde_json::json!([{"identity": "agent-ix/checked-handoff-library"}]),
            "{kind}"
        );
        assert_eq!(selection.check(&package), Ok(()));
        let sidecar: Value = serde_json::from_slice(&files["selection.json"]).unwrap();
        let rows = sidecar["clauses"].as_array().unwrap();
        let bindings = package.temporal_bindings().unwrap();
        // A binding row for each clause and each compensation template.
        let compensations = sidecar["compensations"].as_array().unwrap();
        assert_eq!(rows.len() + compensations.len(), bindings.len());
        let names: Vec<&str> = rows
            .iter()
            .map(|row| row["name"].as_str().unwrap())
            .collect();
        let authored: &[&str] = match kind {
            "event_position" => &["Due", "DueLate"],
            "fixed_sample" => &["DueSample"],
            _ => &["DueTimestamp"],
        };
        let mut sorted = names.clone();
        sorted.sort_unstable();
        let mut want = authored.to_vec();
        want.sort_unstable();
        assert_eq!(sorted, want, "the sidecar names the authored clauses");
        let protocols: Vec<&CheckedNodeKind> = package
            .node_kinds()
            .iter()
            .filter(|k| **k == CheckedNodeKind::Protocol(ProtocolForm::ProtocolClause))
            .collect();
        for row in rows {
            assert_eq!(row["activation"]["form"], "origin");
            assert_eq!(row["profile"]["authority"], "agent-ix");
            let lock = serde_json::to_value(&package.lock().profile_selections).unwrap();
            let selected = lock
                .as_array()
                .unwrap()
                .iter()
                .find(|s| s["role"] == "temporal_profile")
                .unwrap();
            let identity = selected["definition"]["identity"].as_str().unwrap();
            assert_eq!(
                format!(
                    "{}/{}",
                    row["profile"]["identity"].as_str().unwrap(),
                    row["profile"]["revision"].as_str().unwrap()
                ),
                identity
            );
            assert_eq!(
                selected["definition"]["authority"],
                row["profile"]["authority"]
            );
            let requirements = row["requirements"].as_array().unwrap();
            // Only the clause `Due` of the event-position unit is required.
            assert_eq!(requirements.len(), usize::from(row["name"] == "Due"));
            assert_eq!(protocols.len(), usize::from(kind == "event_position"));
        }
        for row in rows {
            let binding = bindings
                .iter()
                .find(|binding| serde_json::to_value(&binding.declaration).unwrap() == row["node"])
                .expect("each sidecar clause has its binding row");
            assert_eq!(
                serde_json::to_value(&binding.clock).unwrap(),
                row["binding"]["clock"]
            );
            assert_eq!(
                binding.clock_name.as_ref(),
                row["binding"]["clock_name"].as_str().unwrap()
            );
        }
    }
}

/// FR-517-AC-3: one `protocol_clause`, two compensations with different keys
/// pairing with one effect, and a binding row per clause in ascending order
/// with the kinds of the three clock kinds across the three packages.
#[trace("FR-517-AC-3", "FR-042-AC-10", "TC-1312")]
#[test]
fn the_recipe_emits_the_protocol_the_compensations_and_the_three_clock_kinds() {
    let mut kinds = Vec::new();
    for kind in KINDS {
        let (_holder, out) = written(kind, Corpus::None, &Double::default());
        let files = tree(&out);
        let held = evidence(&request(kind, Corpus::None)).unwrap();
        let package = admitted(&files["checked-package.json"], &held);
        let count = |wanted: CheckedNodeKind| {
            package
                .node_kinds()
                .iter()
                .filter(|k| **k == wanted)
                .count()
        };
        let clauses = count(CheckedNodeKind::Temporal(TemporalForm::TemporalClause));
        assert_eq!(clauses, if kind == "event_position" { 2 } else { 1 });
        let compensations = if kind == "event_position" { 2 } else { 0 };
        assert_eq!(
            package.temporal_bindings().unwrap().len(),
            clauses + compensations
        );
        let ids: Vec<_> = package
            .temporal_bindings()
            .unwrap()
            .iter()
            .map(|b| b.declaration.clone())
            .collect();
        assert!(
            ids.windows(2).all(|pair| pair[0] < pair[1]),
            "ascending NodeRef order"
        );
        for binding in package.temporal_bindings().unwrap() {
            kinds.push(
                serde_json::to_value(&binding.clock).unwrap()["kind"]
                    .as_str()
                    .unwrap()
                    .to_owned(),
            );
        }
        if kind == "event_position" {
            assert_eq!(
                count(CheckedNodeKind::Protocol(ProtocolForm::ProtocolClause)),
                1
            );
            assert_eq!(
                count(CheckedNodeKind::Protocol(ProtocolForm::Compensation)),
                2
            );
            let compensations: Vec<_> = package
                .node_kinds()
                .iter()
                .zip(&package.resolved_graph().nodes)
                .filter(|(k, _)| **k == CheckedNodeKind::Protocol(ProtocolForm::Compensation))
                .map(|(_, node)| node)
                .collect();
            let keys: Vec<String> = compensations
                .iter()
                .map(|node| serde_json::to_string(&node.node_id).unwrap())
                .collect();
            assert_ne!(keys[0], keys[1]);
            assert!(
                keys.iter().any(|key| key.contains("\"Full\""))
                    && keys.iter().any(|key| key.contains("\"Partial\"")),
                "{keys:?}"
            );
            let shared: Vec<_> = compensations[0]
                .dependencies
                .iter()
                .filter(|dependency| compensations[1].dependencies.contains(dependency))
                .collect();
            assert!(!shared.is_empty(), "both pair with the one effect node");
            let effects: Vec<String> =
                shared
                    .iter()
                    .filter(|id| {
                        package.resolved_graph().nodes.iter().any(|node| {
                            &node.node_id == **id && node.node_tag.as_ref() == "protocol"
                        })
                    })
                    .map(|id| serde_json::to_string(id).unwrap())
                    .filter(|id| id.contains("\"run\""))
                    .collect();
            assert_eq!(effects.len(), 1, "one shared run node: {effects:?}");
            let effect = &effects[0];
            assert!(
                effect.contains("\"Applied\""),
                "the shared node is the Main::Applied effect: {effect}"
            );
        }
    }
    assert_eq!(
        kinds,
        [
            "event_position",
            "event_position",
            "event_position",
            "event_position",
            "fixed_sample",
            "timestamped_event"
        ]
    );
}

/// FR-519-AC-14 (TC-1314 row 14): over R's event-position package, the
/// attempts maximum read through `protocol_view` is 3 for `Full` and 3 for
/// `Partial`, the count R authors; a non-compensation id of the package
/// refuses `NotACompensation` (FR-519-AC-16).
#[trace("FR-519-AC-14", "FR-519-AC-16", "TC-1314")]
#[test]
fn the_recipe_compensations_read_attempts_maximum_three_through_the_view() {
    use fsl_package::protocol_view::{attempts_maximum, ViewRefusal};

    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    let files = tree(&out);
    let held = evidence(&request("event_position", Corpus::None)).unwrap();
    let package = admitted(&files["checked-package.json"], &held);
    let mut read = Vec::new();
    for (kind, node) in package
        .node_kinds()
        .iter()
        .zip(&package.resolved_graph().nodes)
    {
        if *kind == CheckedNodeKind::Protocol(ProtocolForm::Compensation) {
            let key = serde_json::to_string(&node.node_id).unwrap();
            let name = ["Full", "Partial"]
                .into_iter()
                .find(|name| key.contains(&format!("\"{name}\"")))
                .unwrap_or_else(|| panic!("a Full or Partial template: {key}"));
            read.push((name, attempts_maximum(&package, &node.node_id)));
        } else {
            assert_eq!(
                attempts_maximum(&package, &node.node_id),
                Err(ViewRefusal::NotACompensation {
                    node: node.node_id.clone()
                })
            );
        }
    }
    read.sort_by_key(|(name, _)| *name);
    assert_eq!(read, [("Full", Ok(3)), ("Partial", Ok(3))]);
}

/// FR-517-AC-4: the signed-64 extrema are values of the package, with the
/// declared bounds not widened.
#[trace("FR-517-AC-4", "FR-042-AC-10", "TC-1312")]
#[test]
fn the_signed_64_extrema_are_package_values_within_their_declared_bounds() {
    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    let text = String::from_utf8(tree(&out)["checked-package.json"].clone()).unwrap();
    for extremum in ["-9223372036854775808", "9223372036854775807"] {
        assert!(
            text.contains(&format!(
                "\"value\":\"{extremum}\",\"value_kind\":\"integer\""
            )),
            "{extremum} is an integer literal value of the package"
        );
    }
    let model: Value =
        serde_json::from_slice(&std::fs::read(format!("{DIR}/model.semantic-ir.json")).unwrap())
            .unwrap();
    let wide = model["types"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["displayName"].as_str().unwrap().ends_with("/Wide"))
        .unwrap();
    let bounds: Vec<&str> = wide["constraints"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["operands"]["value"].as_str().unwrap())
        .collect();
    assert_eq!(bounds, ["-9223372036854775808", "9223372036854775807"]);
}

/// FR-517-AC-12: `Exact` carries the extreme rationals
/// `9223372036854775807/9223372036854775806` and
/// `-9223372036854775808/9223372036854775807` in each of R's three packages.
/// Both unitless model types are reached, and the independent reader exposes
/// each literal with its original bounded Rational type.
#[trace("TC-1312", "FR-517-AC-12")]
#[test]
fn the_extreme_rationals_are_package_values() {
    use filament_contract_model::{
        BoundedDomainForm, CheckedLiteralValue, CheckedTerm, LiteralKind, ScalarTypeForm,
    };

    let ratio_bounds = [-1, 1, 1, 2];
    let exact_bounds = [i64::MIN, i64::MAX, 1, i64::MAX];
    for kind in KINDS {
        let (_holder, out) = written(kind, Corpus::None, &Double::default());
        let files = tree(&out);
        let model: Value = serde_json::from_slice(&files["models/0.json"]).unwrap();
        for (name, expected) in [("Ratio", ratio_bounds), ("Exact", exact_bounds)] {
            let identity = format!("ix://agent-ix/checked-handoff/{name}");
            let declaration = model["types"]
                .as_array()
                .unwrap()
                .iter()
                .find(|ty| ty["identity"] == identity)
                .expect("the handoff's model declares the Rational type");
            assert_eq!(declaration["scalar"], "rational", "{kind}: {name}");
            assert!(declaration.get("unit").is_none(), "{kind}: {name}");
            let constraints: BTreeMap<_, _> = declaration["constraints"]
                .as_array()
                .unwrap()
                .iter()
                .map(|constraint| {
                    (
                        constraint["keyword"].as_str().unwrap(),
                        constraint["operands"]["value"].as_i64().unwrap_or_else(|| {
                            constraint["operands"]["value"]
                                .as_str()
                                .expect("wide bounds use canonical decimal strings")
                                .parse::<i64>()
                                .expect("declared bound is an exact signed-64 integer")
                        }),
                    )
                })
                .collect();
            assert_eq!(
                constraints,
                BTreeMap::from([
                    ("minNumerator", expected[0]),
                    ("maxNumerator", expected[1]),
                    ("minDenominator", expected[2]),
                    ("maxDenominator", expected[3]),
                ]),
                "{kind}: {name}'s declared bounds are unchanged"
            );
        }

        let held = evidence(&request(kind, Corpus::None)).unwrap();
        let package = admitted(&files["checked-package.json"], &held);
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let bounds = fixture.bounds();
        let storage = fixture.storage();
        let mut rational_literals = BTreeMap::new();
        for node in &package.resolved_graph().nodes {
            let Some(literal) = node
                .body
                .literal_read(bounds, storage)
                .expect("literal read")
            else {
                continue;
            };
            if literal.kind != LiteralKind::Rational {
                continue;
            }
            let CheckedLiteralValue::Rational {
                numerator,
                denominator,
            } = literal.value
            else {
                panic!("a Rational literal has an exact Rational value")
            };
            assert_eq!(literal.type_id, &node.semantic_type);
            assert_eq!(
                package.node_kind(literal.type_id),
                Some(CheckedNodeKind::BoundedDomain(
                    BoundedDomainForm::RationalRange
                ))
            );
            let domain = package
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| &node.node_id == literal.type_id)
                .expect("the literal's bounded Rational type is in its package");
            assert_eq!(
                package.node_kind(&domain.semantic_type),
                Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Rational))
            );
            let CheckedTerm::Aggregate { members, .. } = &domain.body else {
                panic!("{kind}: the bounded Rational has an aggregate of bounds")
            };
            let names = [
                "numerator_min",
                "numerator_max",
                "denominator_min",
                "denominator_max",
            ];
            assert_eq!(members.len(), names.len());
            let literal_bounds: Vec<_> = members
                .iter()
                .zip(names)
                .map(|(member, expected_name)| {
                    let CheckedTerm::Binding { name, value, .. } = member else {
                        panic!("{kind}: each Rational bound is named")
                    };
                    assert_eq!(name.as_ref(), expected_name);
                    let bound = value
                        .literal_read(bounds, storage)
                        .expect("bound literal read")
                        .expect("the bound is a typed literal");
                    assert_eq!(
                        package.node_kind(bound.type_id),
                        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Integer))
                    );
                    let CheckedLiteralValue::Integer(value) = bound.value else {
                        panic!("{kind}: each Rational bound is an exact integer")
                    };
                    value
                        .to_decimal_text(bounds, storage)
                        .expect("the bound has decimal text")
                        .as_str()
                        .to_owned()
                })
                .collect();
            let numerator = numerator
                .to_decimal_text(bounds, storage)
                .expect("numerator text");
            let denominator = denominator
                .to_decimal_text(bounds, storage)
                .expect("denominator text");
            rational_literals.insert(
                format!("{}/{}", numerator.as_str(), denominator.as_str()),
                literal_bounds,
            );
        }
        for (value, expected) in [
            ("-1/2", ratio_bounds),
            ("1/2", ratio_bounds),
            ("9223372036854775807/9223372036854775806", exact_bounds),
            ("-9223372036854775808/9223372036854775807", exact_bounds),
        ] {
            assert_eq!(
                rational_literals.get(value),
                Some(&expected.map(|bound| bound.to_string()).to_vec()),
                "{kind}: {value} is emitted with the model's bounded type"
            );
        }
    }
}

/// FR-517-AC-5: two writes of equal requests give byte-identical trees.
#[trace("FR-517-AC-5", "FR-042-AC-15", "TC-1312")]
#[test]
fn equal_requests_write_identical_trees() {
    for kind in KINDS {
        let (_a, first) = written(kind, Corpus::None, &Double::default());
        let (_b, second) = written(kind, Corpus::None, &Double::default());
        assert_eq!(tree(&first), tree(&second));
    }
}

/// The command line of `request`'s emission, with its clock selections in
/// `clocks` (a file this writes) passed as `--clock-selections`.
fn command_line(request: &Request, clocks: &Path) -> Vec<std::ffi::OsString> {
    let mut line: Vec<std::ffi::OsString> =
        vec!["--package-name".into(), request.package_name.clone().into()];
    for model in &request.models {
        line.extend(["--model".into(), model.clone().into_os_string()]);
    }
    for (identity, file) in &request.libraries {
        line.extend([
            "--library".into(),
            format!("{identity}={}", file.display()).into(),
        ]);
    }
    line.extend(["--clock-selections".into(), clocks.as_os_str().to_owned()]);
    line.push(request.source.clone().into_os_string());
    line
}

/// FR-517-AC-15: `--clock-selections` carries each package's clock
/// configurations, so the command line emits the bytes `emit` returns for the
/// equal `Request`; a malformed file is a refusal naming it and writes no
/// bytes.
#[trace("FR-517-AC-15", "TC-1312")]
#[test]
fn the_clock_selections_flag_emits_the_requests_bytes_and_bad_files_refuse() {
    let directory = tempfile::tempdir().unwrap();
    for kind in KINDS {
        let expected = request(kind, Corpus::None).emit;
        // Written by hand, in selection order: a `serde_json::Map` would sort.
        let entries: Vec<String> = expected
            .temporal_selections
            .iter()
            .map(|selection| {
                format!(
                    "{}:{}",
                    serde_json::to_string(&selection.clause).unwrap(),
                    serde_json::to_string(&selection.clock).unwrap()
                )
            })
            .collect();
        let clocks = directory.path().join(format!("{kind}.json"));
        std::fs::write(&clocks, format!("{{{}}}", entries.join(","))).unwrap();
        let line = command_line(&expected, &clocks);
        assert_eq!(Request::parse(&line).unwrap(), expected, "{kind}");
        let mut stdout = Vec::new();
        package_inputs::run(&line, &mut stdout).expect(kind);
        assert_eq!(stdout, package_inputs::emit(&expected).unwrap(), "{kind}");
    }

    // File order is kept: keys written out of sorted order are parsed in it.
    let ordered = request("event_position", Corpus::None).emit;
    let clock = r#"{"kind": "event_position", "sequence_authority": "events-authority"}"#;
    let clocks = directory.path().join("out-of-order.json");
    std::fs::write(
        &clocks,
        format!(r#"{{"Partial": {clock}, "Due": {clock}, "Full": {clock}, "DueLate": {clock}}}"#),
    )
    .unwrap();
    let parsed = Request::parse(&command_line(&ordered, &clocks)).unwrap();
    let names: Vec<&str> = parsed
        .temporal_selections
        .iter()
        .map(|selection| selection.clause.as_str())
        .collect();
    assert_eq!(names, ["Partial", "Due", "Full", "DueLate"]);

    let base = request("timestamped_event", Corpus::None).emit;
    for (name, text) in [
        (
            "missing",
            r#"{"DueTimestamp": {"kind": "timestamped_event"}}"#,
        ),
        ("empty", "{}"),
        (
            "repeated",
            r#"{"DueTimestamp": {"kind": "timestamped_event", "timestamp_unit": "rfc3339"}, "DueTimestamp": {"kind": "timestamped_event", "timestamp_unit": "rfc3339"}}"#,
        ),
        ("kind", r#"{"DueTimestamp": {"kind": "sundial"}}"#),
        (
            "member",
            r#"{"DueTimestamp": {"kind": "timestamped_event", "timestamp_unit": "rfc3339", "extra": 1}}"#,
        ),
    ] {
        let clocks = directory.path().join(format!("bad-{name}.json"));
        std::fs::write(&clocks, text).unwrap();
        let mut stdout = Vec::new();
        let refusal =
            package_inputs::run(&command_line(&base, &clocks), &mut stdout).expect_err(name);
        assert!(
            matches!(&refusal, package_inputs::Error::Clocks { path, .. } if path.ends_with(&format!("bad-{name}.json"))),
            "{name}: {refusal:?}"
        );
        assert_eq!(refusal.exit_code(), 20, "{name}");
        assert!(stdout.is_empty(), "{name}");
    }

    // A well-formed file naming no clause or template is refused before any
    // bytes are emitted.
    let clocks = directory.path().join("unknown-clause.json");
    std::fs::write(
        &clocks,
        r#"{"NoSuchClause": {"kind": "timestamped_event", "timestamp_unit": "rfc3339"}}"#,
    )
    .unwrap();
    let mut stdout = Vec::new();
    let refusal = package_inputs::run(&command_line(&base, &clocks), &mut stdout).unwrap_err();
    assert!(
        matches!(&refusal, package_inputs::Error::UnknownClause { clause } if clause == "NoSuchClause"),
        "{refusal:?}"
    );
    assert!(stdout.is_empty());
}

/// The names beside `holder`'s handoff directory.
fn entries(holder: &Path) -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(holder)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    names
}

/// FR-517-AC-6: an existing directory is refused and unchanged; a failure
/// after the temporary tree is built leaves nothing at or beside the path.
#[trace("FR-517-AC-6", "FR-042-AC-15", "TC-1312")]
#[test]
fn an_existing_directory_is_untouched_and_a_failure_leaves_nothing() {
    let (holder, out) = written("event_position", Corpus::None, &Double::default());
    let before = tree(&out);
    let error = write(&request("event_position", Corpus::None), &out).unwrap_err();
    assert_eq!(error.code(), ErrorCode::Exists);
    assert_eq!(tree(&out), before);
    assert_eq!(entries(holder.path()), ["handoff"]);

    let fresh = tempfile::tempdir().unwrap();
    let target = fresh.path().join("handoff");
    let double = Double {
        fail_write_at: Some(2),
        ..Double::default()
    };
    let error = write_with(
        &fsl_cst::ParserContext::new(),
        &request("event_position", Corpus::None),
        &target,
        &double,
    )
    .unwrap_err();
    assert_eq!(error.code(), ErrorCode::Io);
    assert_eq!(entries(fresh.path()), Vec::<String>::new());
}

/// FR-517-AC-7: a refused source, a refused package and an injected
/// read-back difference each write nothing.
#[trace("FR-517-AC-7", "FR-042-AC-15", "TC-1312")]
#[test]
fn a_refusal_or_difference_writes_nothing() {
    let fresh = tempfile::tempdir().unwrap();
    let target = fresh.path().join("handoff");
    let mut bad = request("event_position", Corpus::None);
    let unit = fresh.path().join("bad.native");
    std::fs::write(&unit, "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel M = \"agent-ix/checked-handoff\";\nfunction f using v(x: Boolean): Boolean pure { 1 }\n").unwrap();
    bad.emit.source = unit;
    bad.emit.temporal_selections.clear();
    let error = write(&bad, &target).unwrap_err();
    assert_eq!(error.code(), ErrorCode::Compile);
    assert_eq!(entries(fresh.path()), ["bad.native"]);

    let refuses = Double {
        refuse_reads: true,
        ..Double::default()
    };
    let error = write_with(
        &fsl_cst::ParserContext::new(),
        &request("event_position", Corpus::None),
        &target,
        &refuses,
    )
    .unwrap_err();
    assert_eq!(error.code(), ErrorCode::Reader);
    // The read-back comparison fails for real: the reader admits a package
    // whose sequence authority is not the one the unit compiled to.
    let (_holder, corpus) = written("event_position", Corpus::Standard, &Double::default());
    let other = tree(&corpus)["mutations/clock-sequence-authority.json"].clone();
    let differs = Double {
        substitute_first_read: Some(other),
        ..Double::default()
    };
    let error = write_with(
        &fsl_cst::ParserContext::new(),
        &request("event_position", Corpus::None),
        &target,
        &differs,
    )
    .unwrap_err();
    assert!(
        matches!(&error, Error::ReadBackDiffers { detail } if detail.contains("clock.sequence_authority")),
        "{error:?}"
    );
    assert_eq!(entries(fresh.path()), ["bad.native"]);
}

/// FR-665: the default fsl-command build owns the checked-package handoff.
#[trace("FR-517-AC-8", "FR-042-AC-15", "TC-1312")]
#[test]
fn command_owns_the_default_handoff_surface() {
    let manifest = std::fs::read_to_string("Cargo.toml").unwrap();
    assert!(manifest.contains("checked-handoff = []"));
    for file in [
        "src/checked_handoff.rs",
        "src/checked_handoff/corpus.rs",
        "src/checked_handoff/selection.rs",
        "src/checked_handoff/tree.rs",
        "src/package_inputs.rs",
    ] {
        assert!(
            !std::path::Path::new(file).exists(),
            "{file} remains in root"
        );
    }
    let lib = std::fs::read_to_string("src/lib.rs").unwrap();
    assert!(!lib.contains("checked_handoff"));
    assert!(!lib.contains("package_inputs"));
    let command_manifest = std::fs::read_to_string("fsl-command/Cargo.toml").unwrap();
    assert!(command_manifest.contains("fsl-package ="));
    let command_lib = std::fs::read_to_string("fsl-command/src/lib.rs").unwrap();
    assert!(command_lib.contains("pub mod checked_handoff;"));
    assert!(command_lib.contains("pub mod package_inputs;"));
    for file in [
        "fsl-command/src/checked_handoff.rs",
        "fsl-command/src/checked_handoff/corpus.rs",
        "fsl-command/src/checked_handoff/selection.rs",
        "fsl-command/src/checked_handoff/tree.rs",
        "fsl-command/src/package_inputs.rs",
    ] {
        assert!(std::path::Path::new(file).is_file(), "{file} is missing");
    }
}

/// FR-517-AC-9: a package with one clock value changed is admitted by the
/// reader and refused by `CheckedHandoffSelection::check` naming its axis; the module has
/// no reader of its own.
#[trace("FR-517-AC-9", "TC-1312")]
#[test]
fn a_changed_clock_value_is_admitted_by_the_reader_and_refused_by_the_sidecar() {
    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    let files = tree(&out);
    let mut package: Value = serde_json::from_slice(&files["checked-package.json"]).unwrap();
    package["temporal_bindings"][0]["clock"]["sequence_authority"] = "another-authority".into();
    let held = evidence(&request("event_position", Corpus::None)).unwrap();
    let changed = admitted(&serde_json::to_vec(&package).unwrap(), &held);
    let selection = CheckedHandoffSelection::read(&files["selection.json"]).unwrap();
    let refusal = selection.check(&changed).unwrap_err();
    assert_eq!(refusal.axis, SelectionAxis::ClockSequenceAuthority);
    // Every non-test source file of the handoff module, so a new file is
    // guarded the day it is added. The parses are those of bytes that are not
    // an admitted package: the corpus mutates its own bytes, selection and the
    // inventory join wire node ids and read their own sidecar files.
    let mut files = vec![std::path::PathBuf::from(
        "fsl-command/src/checked_handoff.rs",
    )];
    let mut directories = vec![std::path::PathBuf::from("fsl-command/src/checked_handoff")];
    while let Some(directory) = directories.pop() {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                directories.push(path);
            } else if path.extension().is_some_and(|extension| extension == "rs")
                && !path.to_string_lossy().ends_with("_tests.rs")
            {
                files.push(path);
            }
        }
    }
    assert!(files.len() >= 7, "{files:?}");
    for file in files {
        let text = std::fs::read_to_string(&file).unwrap();
        assert!(!text.contains("CheckedPackageV2::read"), "{file:?}");
        assert!(!text.contains("read_checked_package_v2"), "{file:?}");
        let parses = text.matches("serde_json::from_slice").count()
            + text.matches("WireGraph::read_package_bytes(").count();
        let name = file.file_name().unwrap().to_string_lossy();
        let allowed = match name.as_ref() {
            "corpus.rs" => 1,
            "selection.rs" => 2,
            "inventory.rs" => 3,
            _ => 0,
        };
        assert_eq!(parses, allowed, "{file:?}");
    }
}

/// FR-517-AC-10: the legacy writer, its constants, its feature, its two
/// examples and `examples/protocol-handoff` are absent, and no Cargo manifest
/// of the workspace names the `handoff-writer` feature.
#[trace("FR-517-AC-10", "TC-1312")]
#[test]
fn the_legacy_writer_is_absent() {
    for path in [
        "src/protocol_artifact",
        "examples/native_protocol_handoff.rs",
        "examples/native_protocol_v2_handoff.rs",
        "examples/protocol-handoff",
        "tests/it/handoff_writer.rs",
    ] {
        assert!(!Path::new(path).exists(), "{path}");
    }
    let manifest = std::fs::read_to_string("Cargo.toml").unwrap();
    assert!(!manifest.contains("handoff-writer"));
}

/// One row of FR-518's table as amended by the writer self-check: identity,
/// package kind, stage, and the declared refusal (a reader code, cause and
/// pointer, where `*` stands for a node index, or a selection axis).
struct Row {
    identity: &'static str,
    kind: &'static str,
    stage: &'static str,
    code: &'static str,
    cause: Option<&'static str>,
    pointer: &'static str,
}

const fn reader(
    identity: &'static str,
    kind: &'static str,
    code: &'static str,
    cause: Option<&'static str>,
    pointer: &'static str,
) -> Row {
    Row {
        identity,
        kind,
        stage: "reader",
        code,
        cause,
        pointer,
    }
}

const fn selection(identity: &'static str, kind: &'static str, axis: &'static str) -> Row {
    Row {
        identity,
        kind,
        stage: "selection",
        code: axis,
        cause: None,
        pointer: "",
    }
}

const TIMED: Option<&str> = Some("timed-node-reference");
const EP: &str = "event_position";
const FS: &str = "fixed_sample";
const TS: &str = "timestamped_event";
const PROFILE_DEFINITION: &str = "/semantic_graph/nodes/*/body/temporal_profile";

/// FR-518's table, written by hand in table order (30 cases).
fn table() -> Vec<Row> {
    vec![
        reader(
            "header-wire-version-substitution",
            EP,
            "unknown_contract_version",
            None,
            "/contract_version",
        ),
        reader(
            "binding-missing",
            EP,
            "invalid_package",
            TIMED,
            "/semantic_graph/nodes/*/body",
        ),
        reader(
            "binding-surplus",
            EP,
            "invalid_package",
            TIMED,
            "/temporal_bindings/4/declaration",
        ),
        reader(
            "binding-duplicate",
            EP,
            "invalid_package",
            Some("conflicting-definition"),
            "/temporal_bindings/4",
        ),
        reader(
            "binding-reordered",
            EP,
            "invalid_package",
            TIMED,
            "/temporal_bindings/1/declaration",
        ),
        reader(
            "declaration-index",
            EP,
            "invalid_package",
            TIMED,
            "/temporal_bindings/0/declaration",
        ),
        reader(
            "definition-index",
            EP,
            "missing_declaration",
            Some("missing-selection"),
            "/semantic_graph/nodes/*",
        ),
        reader(
            "declaration-name",
            EP,
            "invalid_semantic_graph",
            None,
            "/semantic_graph/nodes/*/declaration",
        ),
        selection("declaration-requirement", EP, "clause.requirement"),
        selection("declaration-clause", EP, "clause.node"),
        selection("declaration-execution", EP, "clause.activation"),
        selection("definition-identity", EP, "definition.identity"),
        reader(
            "definition-revision",
            EP,
            "unknown_profile",
            Some("unsupported-selection"),
            PROFILE_DEFINITION,
        ),
        reader(
            "definition-artifact-digest-closed-shape",
            EP,
            "unknown_member",
            None,
            "/lock/definition_selections/0/digest",
        ),
        reader(
            "definition-artifact-digest-domain-closed-shape",
            EP,
            "unknown_member",
            None,
            "/lock/definition_selections/0/digest_domain",
        ),
        reader(
            "clock-alternative",
            EP,
            "invalid_package",
            TIMED,
            "/temporal_bindings/0/clock/kind",
        ),
        selection("clock-sequence-authority", EP, "clock.sequence_authority"),
        selection("clock-epoch", FS, "clock.epoch"),
        selection("clock-period", FS, "clock.period"),
        selection("clock-unit", FS, "clock.unit"),
        selection("clock-timestamp-unit", TS, "clock.timestamp_unit"),
        reader(
            "clock-missing-sequence-authority",
            EP,
            "malformed_wire",
            None,
            "/temporal_bindings/0/clock",
        ),
        reader(
            "clock-renamed-sequence-authority",
            EP,
            "unknown_member",
            None,
            "/temporal_bindings/0/clock/sequenceAuthority",
        ),
        reader(
            "clock-missing-period",
            FS,
            "malformed_wire",
            None,
            "/temporal_bindings/0/clock",
        ),
        reader(
            "clock-renamed-period",
            FS,
            "unknown_member",
            None,
            "/temporal_bindings/0/clock/sample_period",
        ),
        reader(
            "clock-missing-timestamp-unit",
            TS,
            "malformed_wire",
            None,
            "/temporal_bindings/0/clock",
        ),
        reader(
            "clock-renamed-timestamp-unit",
            TS,
            "unknown_member",
            None,
            "/temporal_bindings/0/clock/timestampUnit",
        ),
        selection(
            "definition-artifact-wire-identity",
            EP,
            "definition.authority",
        ),
        reader(
            "clock-name",
            EP,
            "invalid_package",
            TIMED,
            "/temporal_bindings/0/clock_name",
        ),
        reader(
            "clock-name-empty",
            EP,
            "malformed_wire",
            None,
            "/temporal_bindings/0/clock_name",
        ),
    ]
}

fn pointer_matches(declared: &str, actual: &str) -> bool {
    match declared.split_once('*') {
        Some((head, tail)) => {
            actual.starts_with(head)
                && actual.ends_with(tail)
                && actual[head.len()..actual.len() - tail.len()]
                    .parse::<u64>()
                    .is_ok()
        }
        None => declared == actual,
    }
}

fn manifest_of(out: &Path) -> Value {
    serde_json::from_slice(&tree(out)["mutations/manifest.json"]).expect("manifest is JSON")
}

/// FR-518-AC-1 over the readers of today: the manifest has the format, the
/// table order, unique identities, stages and non-empty files, and the three
/// packages together hold the 30 cases including 14b and 15b.
#[trace("FR-518-AC-1", "TC-1313")]
#[test]
fn the_manifest_lists_every_case_in_table_order() {
    let table = table();
    assert_eq!(table.len(), 30);
    let mut listed = Vec::new();
    for kind in KINDS {
        let (_holder, out) = written(kind, Corpus::Standard, &Double::default());
        let manifest = manifest_of(&out);
        assert_eq!(manifest["format"], "filament.checked-handoff.mutations/1");
        assert_eq!(manifest["base_package"], "checked-package.json");
        assert_eq!(manifest["selection"], "selection.json");
        let files = tree(&out);
        let order: Vec<&str> = table
            .iter()
            .filter(|row| row.kind == kind)
            .map(|row| row.identity)
            .collect();
        let cases: Vec<&Value> = manifest["cases"].as_array().unwrap().iter().collect();
        let identities: Vec<&str> = cases
            .iter()
            .map(|case| case["identity"].as_str().unwrap())
            .collect();
        assert_eq!(identities, order);
        for case in cases {
            assert!(!files[case["input"]["file"].as_str().unwrap()].is_empty());
            let row = table
                .iter()
                .find(|row| row.identity == case["identity"])
                .unwrap();
            assert_eq!(case["stage"], row.stage);
        }
        listed.extend(identities.into_iter().map(str::to_owned));
    }
    let mut unique = listed.clone();
    unique.sort();
    unique.dedup();
    assert_eq!(unique.len(), 30);
    for identity in [
        "definition-artifact-digest-closed-shape",
        "definition-artifact-digest-domain-closed-shape",
    ] {
        assert!(listed.iter().any(|listed| listed == identity));
    }
}

/// FR-518-AC-2 and AC-3: each `reader` case is refused by the reader with
/// its row's code, cause and pointer; each `selection` case is admitted by
/// the reader and refused with its axis; the unmutated package passes both.
#[trace("FR-518-AC-2", "FR-518-AC-3", "TC-1313")]
#[test]
fn every_case_gets_the_refusal_of_its_row() {
    let table = table();
    let mut reader_cases = 0;
    let mut selection_cases = 0;
    for kind in KINDS {
        let (_holder, out) = written(kind, Corpus::Standard, &Double::default());
        let files = tree(&out);
        let held = evidence(&request(kind, Corpus::Standard)).unwrap();
        let wire: Value = serde_json::from_slice(&files["checked-package.json"]).unwrap();
        let selection = CheckedHandoffSelection::read(&files["selection.json"]).unwrap();
        assert_eq!(
            selection.check(&admitted(&files["checked-package.json"], &held)),
            Ok(())
        );
        for case in manifest_of(&out)["cases"].as_array().unwrap() {
            let identity = case["identity"].as_str().unwrap();
            let row = table.iter().find(|row| row.identity == identity).unwrap();
            let bytes = &files[case["input"]["file"].as_str().unwrap()];
            let result = read_checked_package(bytes, CheckedPackageReadLimits::bounded(), &held);
            match (row.stage, result) {
                ("reader", CheckedPackageDispatchResult::Refused(refusal)) => {
                    reader_cases += 1;
                    let code = serde_json::to_value(refusal.code).unwrap();
                    assert_eq!(code, row.code, "{identity}");
                    let cause = refusal
                        .cause
                        .map(|cause| serde_json::to_value(cause).unwrap());
                    assert_eq!(cause, row.cause.map(Value::from), "{identity}");
                    let pointer = refusal.loci[0].path.as_ref().unwrap().to_string();
                    assert!(
                        pointer_matches(row.pointer, &pointer),
                        "{identity}: {pointer}"
                    );
                    if identity == "definition-index" {
                        let first = wire["semantic_graph"]["nodes"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .position(|node| {
                                node["node_tag"] == "protocol"
                                    && matches!(
                                        node.pointer("/body/operation/member/operator")
                                            .and_then(Value::as_str),
                                        Some("await" | "compensate")
                                    )
                            })
                            .expect("the recipe has an await or compensate node");
                        assert_eq!(pointer, format!("/semantic_graph/nodes/{first}"));
                    }
                }
                ("selection", CheckedPackageDispatchResult::AdmittedV2(package)) => {
                    selection_cases += 1;
                    let refusal = selection.check(&package).unwrap_err();
                    assert_eq!(refusal.axis.name(), row.code, "{identity}");
                }
                (stage, other) => panic!("{identity}: stage {stage} got {other:?}"),
            }
        }
    }
    // 30 cases: 20 stage `reader` and 10 stage `selection`.
    assert_eq!((reader_cases, selection_cases), (20, 10));
}

/// TC-1308 row 23: Contract IR admits the emitted protocol package directly,
/// then refuses substitutions to its source, selected model, result node
/// identity, and canonical wire bytes.
#[trace("TC-1308", "TC-135", "FR-513-AC-13", "FR-048-AC-9")]
#[test]
fn protocol_package_is_independently_admitted_and_identity_mutations_refuse() {
    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    let files = tree(&out);
    let bytes = &files["checked-package.json"];
    let held = evidence(&request("event_position", Corpus::None)).unwrap();
    admitted(bytes, &held);

    let refusal = |package: Value| {
        let bytes = serde_json::to_vec(&package).expect("mutated package is JSON");
        match read_checked_package(&bytes, CheckedPackageReadLimits::bounded(), &held) {
            CheckedPackageDispatchResult::Refused(refusal) => refusal,
            other => panic!("mutated package was admitted: {other:?}"),
        }
    };

    let round_trip = serde_json::to_vec(&serde_json::from_slice::<Value>(bytes).unwrap())
        .expect("unmutated package round-trips as canonical JSON");
    admitted(&round_trip, &held);

    let mut source = serde_json::from_slice::<Value>(bytes).unwrap();
    assert!(source["source_map"][0]["regions"][0]["source"]["identity"].is_string());
    assert_ne!(
        source["source_map"][0]["regions"][0]["source"]["identity"],
        "source:foreign"
    );
    source["source_map"][0]["regions"][0]["source"]["identity"] =
        serde_json::json!("source:foreign");
    let source_refusal = refusal(source);
    assert_eq!(
        source_refusal.code,
        CheckedPackageRefusalCode::InvalidPackage,
        "the declared-node/source-map mismatch is FR-322-AC-52: {source_refusal:?}"
    );
    assert_eq!(
        source_refusal.cause,
        Some(CheckedPackageRefusalCause::InvalidValue),
        "{source_refusal:?}"
    );
    assert_eq!(
        source_refusal.loci[0]
            .path
            .as_ref()
            .map(|path| path.as_str()),
        Some("/source_map/0"),
        "{source_refusal:?}"
    );

    // Changing the selected source identity leaves a temporal binding's
    // source-unit selection absent from the lock. Contract IR validates that
    // binding before checking source-map regions and refuses it as an
    // invalid package value.
    let mut lock = serde_json::from_slice::<Value>(bytes).unwrap();
    lock["lock"]["sources"][0]["identity"] = serde_json::json!("source:foreign");
    let lock_refusal = refusal(lock);
    assert_eq!(
        lock_refusal.code,
        CheckedPackageRefusalCode::InvalidPackage,
        "the temporal binding no longer names a selected lock source: {lock_refusal:?}"
    );
    assert_eq!(
        lock_refusal.cause,
        Some(CheckedPackageRefusalCause::InvalidValue),
        "{lock_refusal:?}"
    );
    assert_eq!(
        lock_refusal.loci[0].path.as_ref().map(|path| path.as_str()),
        Some("/temporal_bindings/2/source_unit"),
        "{lock_refusal:?}"
    );

    let mut model = serde_json::from_slice::<Value>(bytes).unwrap();
    let nodes = model["semantic_graph"]["nodes"].as_array_mut().unwrap();
    let root_index = nodes
        .iter()
        .position(|node| node["semantic_form"] == "model_root")
        .expect("the protocol package carries its selected model root");
    let root = nodes
        .get_mut(root_index)
        .expect("the selected model root index is in range");
    root["owner"]["identity"] = serde_json::json!("foreign/model");
    let model_refusal = refusal(model);
    assert_eq!(model_refusal.code, CheckedPackageRefusalCode::MissingImport);
    assert_eq!(
        model_refusal.cause,
        Some(CheckedPackageRefusalCause::MissingSelection),
        "{model_refusal:?}"
    );
    assert_eq!(
        model_refusal.loci[0]
            .path
            .as_ref()
            .map(|path| path.as_str()),
        Some(format!("/semantic_graph/nodes/{root_index}/owner/identity").as_str())
    );

    let mut result = serde_json::from_slice::<Value>(bytes).unwrap();
    let node = result["semantic_graph"]["nodes"]
        .as_array_mut()
        .unwrap()
        .first_mut()
        .expect("the protocol package has a result node");
    let ordinal = node["node_id"]["ordinal"]
        .as_u64()
        .expect("the result identity ordinal is an unsigned integer");
    node["node_id"]["ordinal"] = serde_json::json!(if ordinal == 0 { 1 } else { 0 });
    let result_refusal = refusal(result);
    assert_eq!(
        result_refusal.code,
        CheckedPackageRefusalCode::InvalidPackage,
        "{result_refusal:?}"
    );
    assert_eq!(
        result_refusal.cause,
        Some(CheckedPackageRefusalCause::InvalidDerivedShape),
        "{result_refusal:?}"
    );
    assert_eq!(
        result_refusal.loci[0]
            .path
            .as_ref()
            .map(|path| path.as_str()),
        Some("/semantic_graph/nodes/0/node_id")
    );

    let noncanonical = serde_json::to_vec_pretty(&serde_json::from_slice::<Value>(bytes).unwrap())
        .expect("the same package can be reserialized with whitespace");
    let noncanonical_refusal =
        match read_checked_package(&noncanonical, CheckedPackageReadLimits::bounded(), &held) {
            CheckedPackageDispatchResult::Refused(refusal) => refusal,
            other => panic!("noncanonical package bytes were admitted: {other:?}"),
        };
    assert_eq!(
        noncanonical_refusal.code,
        CheckedPackageRefusalCode::NoncanonicalWire
    );
    assert_eq!(noncanonical_refusal.cause, None, "{noncanonical_refusal:?}");
    assert!(noncanonical_refusal.loci[0].path.is_none());
}

/// FR-518-AC-4: the case of row 12 (the clauses, the lock and the binding rows
/// move to another registered profile) and the case of row 29 are admitted by
/// the reader and refused with `definition.identity` and `definition.authority`.
/// Row 13 is a reader refusal: Contract IR registers one revision per profile.
#[trace("FR-518-AC-4", "TC-1313")]
#[test]
fn the_definition_cases_are_refused_on_identity_and_authority() {
    let (_holder, out) = written("event_position", Corpus::Standard, &Double::default());
    let files = tree(&out);
    let held = evidence(&request("event_position", Corpus::Standard)).unwrap();
    let selection = CheckedHandoffSelection::read(&files["selection.json"]).unwrap();
    for (case, axis) in [
        ("definition-identity", SelectionAxis::DefinitionIdentity),
        (
            "definition-artifact-wire-identity",
            SelectionAxis::DefinitionAuthority,
        ),
    ] {
        let package = admitted(&files[&format!("mutations/{case}.json")], &held);
        assert_eq!(selection.check(&package).unwrap_err().axis, axis, "{case}");
    }
    let revision = read_checked_package(
        &files["mutations/definition-revision.json"],
        CheckedPackageReadLimits::bounded(),
        &held,
    );
    let CheckedPackageDispatchResult::Refused(refusal) = revision else {
        panic!("admitted")
    };
    assert_eq!(
        serde_json::to_value(refusal.code).unwrap(),
        "unknown_profile"
    );
}

/// FR-518-AC-5: a stage that gives another refusal makes `write` return
/// `CaseMismatch` and write nothing.
#[trace("FR-518-AC-5", "TC-1313")]
#[test]
fn a_wrong_refusal_is_a_mismatch() {
    let fresh = tempfile::tempdir().unwrap();
    let target = fresh.path().join("handoff");
    let wrong = Double {
        wrong_case_refusal: true,
        ..Double::default()
    };
    let error = write_with(
        &fsl_cst::ParserContext::new(),
        &request("event_position", Corpus::Standard),
        &target,
        &wrong,
    )
    .unwrap_err();
    let Error::CaseMismatch { identity } = error else {
        panic!("{error:?}")
    };
    assert_eq!(identity, "header-wire-version-substitution");
    assert_eq!(entries(fresh.path()), Vec::<String>::new());
}

/// FR-518-AC-6: two writes give byte-identical manifests and case files.
#[trace("FR-518-AC-6", "TC-1313")]
#[test]
fn the_corpus_is_deterministic() {
    for kind in KINDS {
        let (_a, first) = written(kind, Corpus::Standard, &Double::default());
        let (_b, second) = written(kind, Corpus::Standard, &Double::default());
        assert_eq!(tree(&first), tree(&second));
    }
}

/// FR-518-AC-7: no `expected` names a digest, a seal or a `v2.*` string, and a
/// `None` corpus has no `mutations/`.
#[trace("FR-518-AC-7", "TC-1313")]
#[test]
fn expected_values_name_no_digest_seal_or_legacy_string() {
    for kind in KINDS {
        let (_holder, out) = written(kind, Corpus::Standard, &Double::default());
        for case in manifest_of(&out)["cases"].as_array().unwrap() {
            // The pointer of the closed-shape cases names the member they add.
            let expected = format!(
                "{} {} {}",
                case["expected"]["code"], case["expected"]["cause"], case["expected"]["axis"]
            );
            for forbidden in ["digest", "seal", "v2."] {
                assert!(!expected.contains(forbidden), "{expected}");
            }
        }
        let (_holder, none) = written(kind, Corpus::None, &Double::default());
        assert!(!none.join("mutations").exists());
    }
}

/// FR-518-AC-8: each case file is named by exactly one case and each case
/// names an existing file; the module exports no case list constant.
#[trace("FR-518-AC-8", "TC-1313")]
#[test]
fn files_and_cases_correspond_one_to_one() {
    for kind in KINDS {
        let (_holder, out) = written(kind, Corpus::Standard, &Double::default());
        let files = tree(&out);
        let manifest = manifest_of(&out);
        let named: Vec<&str> = manifest["cases"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| c["input"]["file"].as_str().unwrap())
            .collect();
        let mut present: Vec<&str> = files
            .keys()
            .map(String::as_str)
            .filter(|p| p.starts_with("mutations/") && *p != "mutations/manifest.json")
            .collect();
        present.sort_unstable();
        let mut sorted = named.clone();
        sorted.sort_unstable();
        assert_eq!(present, sorted);
        sorted.dedup();
        assert_eq!(sorted.len(), named.len());
    }
    let module = std::fs::read_to_string("fsl-command/src/checked_handoff.rs").unwrap();
    let constants: Vec<&str> = module
        .lines()
        .filter(|line| line.starts_with("pub const"))
        .collect();
    // The three format strings and the read limits; no case or identity constant.
    assert_eq!(constants.len(), 4, "{constants:?}");
    assert!(constants
        .iter()
        .all(|line| !line.contains("CASE") && !line.contains("IDENT")));
}

/// The package and sidecar of the event-position handoff, with the sidecar as
/// JSON, for tests that edit the sidecar.
fn sidecar_fixture() -> (Value, Box<CheckedPackageV2>) {
    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    let files = tree(&out);
    let held = evidence(&request("event_position", Corpus::None)).unwrap();
    (
        serde_json::from_slice(&files["selection.json"]).unwrap(),
        admitted(&files["checked-package.json"], &held),
    )
}

fn axis_of(sidecar: &Value, package: &CheckedPackageV2) -> Option<SelectionAxis> {
    let selection = CheckedHandoffSelection::read(&serde_json::to_vec(sidecar).unwrap())
        .expect("an edited sidecar still parses");
    selection.check(package).err().map(|refusal| refusal.axis)
}

/// The event-position unit with `Partial` declared before `Full`, so the
/// declaration order of the two templates is the reverse of their name (and
/// node-key) order.
fn swapped_source() -> String {
    let source = std::fs::read_to_string(format!("{DIR}/unit-event-position.native"))
        .expect("the event-position unit");
    let full = source.find("    compensate Full").expect("Full template");
    let requires = source
        .find("    requires temporal Due;")
        .expect("requires clause");
    let partial = source
        .find("    compensate Partial")
        .expect("Partial template");
    let run = source.find("    run sequence Main").expect("run node");
    format!(
        "{}{}{}{}{}",
        &source[..full],
        &source[partial..run],
        &source[requires..partial],
        &source[full..requires],
        &source[run..]
    )
}

/// QSL-1705, FSpec FR-322-AC-305: each sidecar compensation row names its
/// own template's node, however the template declaration order and the
/// package's node order relate. Over a unit declaring `Partial` before
/// `Full`, the row of each template names the package node that carries its
/// own name and no other template's.
#[trace("FR-517-AC-2", "TC-1312")]
#[test]
fn each_sidecar_compensation_row_names_its_own_templates_node() {
    let holder = tempfile::tempdir().expect("temporary directory");
    let source = holder.path().join("unit-swapped.native");
    std::fs::write(&source, swapped_source()).expect("write the unit");
    let mut handoff = request("event_position", Corpus::None);
    handoff.emit.source = source;
    let out = holder.path().join("handoff");
    write_with(
        &fsl_cst::ParserContext::new(),
        &handoff,
        &out,
        &Double::default(),
    )
    .expect("the handoff is written");
    let sidecar: Value =
        serde_json::from_slice(&std::fs::read(out.join("selection.json")).unwrap()).unwrap();
    let package = admitted(
        &std::fs::read(out.join("checked-package.json")).unwrap(),
        &evidence(&handoff).unwrap(),
    );
    let rows = sidecar["compensations"].as_array().unwrap();
    let names: Vec<&str> = rows
        .iter()
        .map(|row| row["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["Partial", "Full"], "declared template order");
    for row in rows {
        let name = row["name"].as_str().unwrap();
        let node = package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| serde_json::to_value(&node.node_id).unwrap() == row["node"])
            .expect("the row's node is in the package graph");
        let id = serde_json::to_string(&node.node_id).unwrap();
        let other = if name == "Full" { "Partial" } else { "Full" };
        assert!(
            id.contains(&format!("\"{name}\"")) && !id.contains(&format!("\"{other}\"")),
            "{name}: the row names {id}"
        );
    }
}

/// CheckedHandoffSelection::check compares every sidecar value with the package; each edit
/// of one sidecar value, against the unchanged admitted package, is refused
/// on that value's own axis. Deleting any comparison turns one row red.
#[trace("FR-517-AC-2", "FR-517-AC-9", "FR-518-AC-12", "TC-1312", "TC-1313")]
#[test]
fn each_sidecar_value_is_compared_on_its_own_axis() {
    let (sidecar, package) = sidecar_fixture();
    assert_eq!(
        axis_of(&sidecar, &package),
        None,
        "the unedited sidecar passes"
    );
    let edit = |change: &dyn Fn(&mut Value)| {
        let mut edited = sidecar.clone();
        change(&mut edited);
        axis_of(&edited, &package)
    };
    use SelectionAxis as A;
    assert_eq!(
        edit(&|v| v["clauses"][0]["profile"]["identity"] = "other.profile".into()),
        Some(A::DefinitionIdentity)
    );
    assert_eq!(
        edit(&|v| v["clauses"][0]["profile"]["revision"] = "v9".into()),
        Some(A::DefinitionRevision)
    );
    assert_eq!(
        edit(&|v| v["clauses"][0]["profile"]["authority"] = "other".into()),
        Some(A::DefinitionAuthority)
    );
    assert_eq!(
        edit(&|v| v["clauses"][0]["node"]["ordinal"] = 7.into()),
        Some(A::ClauseNode)
    );
    assert_eq!(
        edit(
            &|v| v["clauses"][1]["requirements"] = serde_json::json!([{"protocol": "Flow", "node": v["clauses"][0]["requirements"][0]["node"].clone()}])
        ),
        Some(A::ClauseRequirement)
    );
    assert_eq!(
        edit(&|v| v["clauses"][0]["requirements"] = serde_json::json!([])),
        Some(A::ClauseRequirement)
    );
    assert_eq!(
        edit(&|v| v["clauses"][0]["activation"]["form"] = "each".into()),
        Some(A::ClauseActivation)
    );
    assert_eq!(
        edit(&|v| v["clauses"][0]["activation"]["guarded"] = true.into()),
        Some(A::ClauseActivation)
    );
    assert_eq!(
        edit(&|v| v["clauses"][0]["binding"]["clock_name"] = "other".into()),
        Some(A::ClockName)
    );
    assert_eq!(
        edit(&|v| v["clauses"][0]["binding"]["clock"] =
            serde_json::json!({"kind": "timestamped_event", "timestamp_unit": "u"})),
        Some(A::ClockKind)
    );
    assert_eq!(
        edit(&|v| v["clauses"][0]["binding"]["clock"]["sequence_authority"] = "other".into()),
        Some(A::ClockSequenceAuthority)
    );
    assert_eq!(
        edit(&|v| v["clauses"][0]["binding"] = Value::Null),
        Some(A::ClauseBinding)
    );
    assert_eq!(
        edit(&|v| v["package"]["node_counts"]["protocol/compensation"] = 9.into()),
        Some(A::PackageNodes)
    );
    assert_eq!(
        edit(&|v| {
            v["clauses"].as_array_mut().unwrap().pop();
        }),
        Some(A::ClauseBinding)
    );
    // A `compensations` value of the sidecar is compared on its own axis too.
    assert_eq!(
        edit(&|v| v["compensations"][0]["binding"]["clock_name"] = "other".into()),
        Some(A::ClockName)
    );
    assert_eq!(
        edit(&|v| v["compensations"][1]["binding"]["clock"]["sequence_authority"] = "other".into()),
        Some(A::ClockSequenceAuthority)
    );
    assert_eq!(
        edit(&|v| v["compensations"][0]["node"]["ordinal"] = 7.into()),
        Some(A::ClauseBinding)
    );
    assert_eq!(
        edit(&|v| v["compensations"][0]["binding"] = Value::Null),
        Some(A::ClauseBinding)
    );
    assert_eq!(
        edit(&|v| v["clauses"][1]["node"]["ordinal"] = 7.into()),
        Some(A::ClauseNode)
    );
}

/// The fixed-sample and timestamped-event sidecars compare their own clock
/// members on their own axes.
#[trace("FR-517-AC-9", "TC-1312")]
#[test]
fn the_other_clock_kinds_are_compared_member_by_member() {
    for (kind, member, axis) in [
        ("fixed_sample", "epoch", SelectionAxis::ClockEpoch),
        ("fixed_sample", "period", SelectionAxis::ClockPeriod),
        ("fixed_sample", "unit", SelectionAxis::ClockUnit),
        (
            "timestamped_event",
            "timestamp_unit",
            SelectionAxis::ClockTimestampUnit,
        ),
    ] {
        let (_holder, out) = written(kind, Corpus::None, &Double::default());
        let files = tree(&out);
        let held = evidence(&request(kind, Corpus::None)).unwrap();
        let package = admitted(&files["checked-package.json"], &held);
        let mut sidecar: Value = serde_json::from_slice(&files["selection.json"]).unwrap();
        sidecar["clauses"][0]["binding"]["clock"][member] =
            serde_json::json!({"kind": "integer", "decimal": "99"});
        if member == "unit" || member == "timestamp_unit" {
            sidecar["clauses"][0]["binding"]["clock"][member] = "other-unit".into();
        }
        assert_eq!(axis_of(&sidecar, &package), Some(axis), "{kind} {member}");
    }
}

/// The package's temporal name rows constrain the sidecar's clause name.
#[trace("FR-518-AC-11", "TC-1313")]
#[test]
fn the_clause_name_is_checked_against_the_package_name_row() {
    let (mut sidecar, package) = sidecar_fixture();
    assert_eq!(axis_of(&sidecar, &package), None);
    sidecar["clauses"][0]["name"] = "Renamed".into();
    assert_eq!(axis_of(&sidecar, &package), Some(SelectionAxis::ClauseName));
}

/// CheckedHandoffSelection::read refuses bytes that are not a sidecar of this format.
#[test]
fn a_sidecar_that_does_not_parse_is_refused() {
    use fsl_command::checked_handoff::SelectionReadError as E;
    assert!(matches!(
        CheckedHandoffSelection::read(b"not json"),
        Err(E::Malformed(_))
    ));
    assert!(matches!(
        CheckedHandoffSelection::read(b"{}"),
        Err(E::Malformed(_))
    ));
    let (mut sidecar, _package) = sidecar_fixture();
    sidecar["format"] = "filament.checked-handoff.selection/2".into();
    let error = CheckedHandoffSelection::read(&serde_json::to_vec(&sidecar).unwrap()).unwrap_err();
    assert!(
        matches!(&error, E::Format(format) if format == "filament.checked-handoff.selection/2")
    );
    sidecar["format"] = "filament.checked-handoff.selection/1".into();
    sidecar["extra"] = 1.into();
    assert!(matches!(
        CheckedHandoffSelection::read(&serde_json::to_vec(&sidecar).unwrap()),
        Err(E::Malformed(_))
    ));
}

/// The error variants a request can reach: a clock selection naming no
/// clause or naming one twice, a label that leaves the directory, and an
/// existing empty directory.
#[test]
fn bad_requests_get_their_own_error() {
    let fresh = tempfile::tempdir().unwrap();
    let target = fresh.path().join("handoff");
    let mut unknown = request("event_position", Corpus::None);
    unknown.emit.temporal_selections[0].clause = "Missing".into();
    let error = write(&unknown, &target).unwrap_err();
    assert!(
        matches!(&error, Error::Compile(package_inputs::Error::UnknownClause { clause }) if clause == "Missing"),
        "{error:?}"
    );
    let mut twice = request("event_position", Corpus::None);
    twice.emit.temporal_selections[1].clause = "Due".into();
    let error = write(&twice, &target).unwrap_err();
    assert!(
        matches!(&error, Error::Compile(package_inputs::Error::DuplicateClause { clause }) if clause == "Due"),
        "{error:?}"
    );

    let mut label = request("event_position", Corpus::None);
    let moved = fresh.path().join("unit.native");
    std::fs::copy(&label.emit.source, &moved).unwrap();
    label.emit.source = fresh.path().join("sub/../unit.native");
    std::fs::create_dir(fresh.path().join("sub")).unwrap();
    let error = write(&label, &target).unwrap_err();
    assert_eq!(error.code(), ErrorCode::Label, "{error:?}");
    assert!(!target.exists());

    std::fs::create_dir(&target).unwrap();
    let error = write(&request("event_position", Corpus::None), &target).unwrap_err();
    assert_eq!(error.code(), ErrorCode::Exists);
    assert_eq!(
        std::fs::read_dir(&target).unwrap().count(),
        0,
        "the empty directory is left as it was"
    );
}

/// Whether a stale temporary tree from a crashed write, or an empty
/// directory already at the path, blocks a write: the stale tree does not
/// (the writer picks another sibling name), the existing directory does.
#[test]
fn crash_residue_does_not_block_a_write_and_leaves_no_claim() {
    let fresh = tempfile::tempdir().unwrap();
    let target = fresh.path().join("handoff");
    let stale = format!(".handoff.writing-{}-0", std::process::id());
    std::fs::create_dir(fresh.path().join(&stale)).unwrap();
    std::fs::write(fresh.path().join(&stale).join("half"), b"x").unwrap();
    write(&request("event_position", Corpus::None), &target)
        .expect("a stale sibling does not block");
    assert!(target.join("checked-package.json").exists());
    assert_eq!(entries(fresh.path()), [stale.as_str(), "handoff"]);
    // A failed write leaves no empty claim at the path.
    let other = fresh.path().join("second");
    let double = Double {
        fail_write_at: Some(1),
        ..Double::default()
    };
    write_with(
        &fsl_cst::ParserContext::new(),
        &request("event_position", Corpus::None),
        &other,
        &double,
    )
    .unwrap_err();
    assert!(!other.exists());
    write(&request("event_position", Corpus::None), &other).expect("a later write is not refused");
}

/// FR-518-AC-11: a temporal name row that differs from the sidecar reads
/// back, then fails selection on `clause.name`; the original name agrees.
#[trace("FR-518-AC-11", "TC-1313")]
#[test]
fn a_differing_declared_clause_name_is_refused_on_clause_name() {
    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    let files = tree(&out);
    let mut package: Value = serde_json::from_slice(&files["checked-package.json"]).unwrap();
    let held = evidence(&request("event_position", Corpus::None)).unwrap();
    let selection = CheckedHandoffSelection::read(&files["selection.json"]).unwrap();
    let original = admitted(&serde_json::to_vec(&package).unwrap(), &held);
    selection
        .check(&original)
        .expect("the original names agree");
    let names = package["temporal_clause_names"]
        .as_array_mut()
        .expect("temporal clause name rows");
    let name = names.first_mut().expect("a temporal clause name");
    assert_ne!(name["name"], "Omega", "the mutation changes the name");
    name["name"] = serde_json::json!("Omega");
    let package = admitted(&serde_json::to_vec(&package).unwrap(), &held);
    assert_eq!(
        selection.check(&package).unwrap_err().axis,
        SelectionAxis::ClauseName
    );
}

/// The identity of every `filament.op.collection.sum.*` operation in `value`.
fn sum_identities(value: &Value, found: &mut Vec<String>) {
    match value {
        Value::Object(members) => {
            for (name, member) in members {
                match member.as_str() {
                    Some(identity)
                        if name == "identity"
                            && identity.starts_with("filament.op.collection.sum.") =>
                    {
                        found.push(identity.to_owned());
                    }
                    _ => sum_identities(member, found),
                }
            }
        }
        Value::Array(items) => items.iter().for_each(|item| sum_identities(item, found)),
        _ => {}
    }
}

/// FR-517-AC-13: the `Amount` and `Total` scalars of R carry the unit `U`:
/// each is an alias of `ix://filament/unit/U` whose `min` and `max` name the
/// alias (FSpec FR-154 "Unit bounds"). The written event-position package
/// holds the node of `U`, types both captures by it and lowers each of R's
/// receipt sums to the quantity family.
#[trace("FR-517-AC-13", "TC-1312")]
#[test]
fn amount_and_total_carry_the_unit_u() {
    let model: Value =
        serde_json::from_slice(&std::fs::read(format!("{DIR}/model.semantic-ir.json")).unwrap())
            .unwrap();
    for (scalar, lower, upper) in [("Amount", "1", "20"), ("Total", "0", "100")] {
        let declared = declared_type(&model, scalar);
        assert_eq!(declared["kind"], "alias", "{scalar}");
        assert_eq!(declared["target"], "ix://filament/unit/U", "{scalar}");
        let bounds: Vec<_> = declared["constraints"]
            .as_array()
            .unwrap()
            .iter()
            .map(|constraint| {
                assert_eq!(constraint["appliesTo"], declared["identity"], "{scalar}");
                (
                    constraint["keyword"].as_str().unwrap(),
                    constraint["operands"]["value"].as_str().unwrap(),
                )
            })
            .collect();
        assert_eq!(bounds, [("min", lower), ("max", upper)], "{scalar}");
    }

    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    let wire: Value = serde_json::from_slice(&tree(&out)["checked-package.json"]).unwrap();
    let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
    let unit = nodes
        .iter()
        .find(|node| node["declaration"]["qualified_name"] == serde_json::json!(["U"]))
        .expect("the package holds the node of U");
    assert_eq!(unit["semantic_form"], "unit");
    for capture in ["targetFull", "targetPartial"] {
        let binder = nodes
            .iter()
            .find(|node| {
                node["semantic_form"] == "parameter"
                    && node["body"]["members"][0]["value"]["value"] == capture
            })
            .unwrap_or_else(|| panic!("the {capture} capture binder"));
        assert_eq!(binder["semantic_type"], unit["node_id"], "{capture}");
    }
    let mut sums = Vec::new();
    sum_identities(&wire["semantic_graph"], &mut sums);
    assert_eq!(
        sums, ["filament.op.collection.sum.quantity"; 3],
        "Healthy, Full and Partial, whose two equal sums are one node"
    );
}

/// The type of R's model whose identity ends in `/name`.
fn declared_type<'m>(model: &'m Value, name: &str) -> &'m Value {
    model["types"]
        .as_array()
        .unwrap()
        .iter()
        .find(|declared| {
            declared["identity"]
                .as_str()
                .unwrap()
                .ends_with(&format!("/{name}"))
        })
        .unwrap()
}

/// R's model with `Amount` and `Total` as aliases of the unit `U`, their
/// bounds kept and naming the alias, written into `dir`.
fn unit_model(dir: &Path) -> PathBuf {
    let mut model: Value =
        serde_json::from_slice(&std::fs::read(format!("{DIR}/model.semantic-ir.json")).unwrap())
            .unwrap();
    for name in ["Amount", "Total"] {
        let identity = declared_type(&model, name)["identity"].clone();
        let declared = model["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|declared| declared["identity"] == identity)
            .unwrap();
        let object = declared.as_object_mut().unwrap();
        object.remove("scalar");
        object.insert("kind".into(), "alias".into());
        object.insert("target".into(), "ix://filament/unit/U".into());
        for constraint in object["constraints"].as_array_mut().unwrap() {
            constraint["appliesTo"] = identity.clone();
        }
    }
    let path = dir.join("model.semantic-ir.json");
    std::fs::write(&path, serde_json::to_vec_pretty(&model).unwrap()).unwrap();
    path
}

/// A handoff request for one unit over [`unit_model`] that declares the
/// unit `U` and then `body`; no library, no temporal clause.
fn unit_request(dir: &Path, body: &str) -> CheckedHandoffRequest {
    let source = dir.join("unit.native");
    std::fs::write(
        &source,
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             model M = \"agent-ix/checked-handoff\";\n\
             dimension Money;\nunit U : Money = rational(1, 1);\n{body}\n"
        ),
    )
    .unwrap();
    CheckedHandoffRequest {
        emit: Request {
            source,
            package_name: "r".into(),
            models: vec![unit_model(dir)],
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
            fsl_package::V2ReadLimits::fixture().storage,
        ),
    }
}

/// [`unit_request`] written into a new directory beside its inputs.
fn write_unit(body: &str) -> Result<(), Error> {
    let dir = tempfile::tempdir().unwrap();
    write(&unit_request(dir.path(), body), &dir.path().join("handoff"))
}

/// The checked-package wire `body` writes over [`unit_request`], read back by
/// the writer's own IR admission.
fn unit_wire(body: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("handoff");
    write(&unit_request(dir.path(), body), &out).expect("the source is written and admitted");
    serde_json::from_slice(&tree(&out)["checked-package.json"]).unwrap()
}

/// The `filament.op.collection.sum.*` application nodes of `wire`: each one's
/// identity, rounding mode and the semantic type its `type_argument` names.
fn sum_applications(wire: &Value) -> Vec<(String, Value, Value)> {
    wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|node| {
            let operation = &node["body"]["operation"];
            let identity = operation["identity"].as_str()?;
            identity
                .starts_with("filament.op.collection.sum.")
                .then(|| {
                    (
                        identity.to_owned(),
                        operation["mode"].clone(),
                        operation["member"]["declaration"].clone(),
                    )
                })
        })
        .collect()
}

/// FR-517-AC-16 (QSL-1558): a unit-typed operation parameter compared with a
/// unit literal is written and admitted, and so is `sum<Cash>` over
/// `type Cash = Quantity<U>;` (FR-517-AC-20 delivered, so the quantity-sum
/// refusal this criterion once pinned is gone).
#[trace("FR-517-AC-16", "FR-517-AC-20", "TC-1312")]
#[test]
fn the_unit_on_amount_and_total_is_written_with_its_comparison_and_its_sum() {
    write_unit("pre BeforeApply using v on M::Workflow::apply { amount >= 1 U }")
        .expect("a unit-typed parameter against a unit literal is written");

    let wire = unit_wire(
        "type Cash = Quantity<U>;\n\
         invariant Bounded using v on M::Workflow at current {\n    \
         sum<Cash>(receipt in self.receipts: receipt) <= self.total\n}",
    );
    let sums = sum_applications(&wire);
    assert_eq!(sums.len(), 1, "{sums:?}");
    let (identity, mode, type_argument) = &sums[0];
    assert_eq!(identity, "filament.op.collection.sum.quantity");
    assert_eq!(
        mode,
        &serde_json::json!({"kind": "rounding", "value": "exact"})
    );
    let unit = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|node| node["declaration"]["qualified_name"] == serde_json::json!(["U"]))
        .expect("the sum's unit");
    assert_eq!(type_argument["path"], unit["declaration"]["qualified_name"]);
}

/// FR-517-AC-20: a decimal and a rational sum lower to their family's
/// identity, the decimal carrying the rounding mode of `N`, and the real IR
/// reader admits both.
#[trace("FR-517-AC-20", "TC-1312")]
#[test]
fn decimal_and_rational_sums_lower_to_their_family_identity() {
    // Four summands of at most 10.00 (or 10) total at most 40.00 (or 80 over
    // denominator 2), so each result domain is wider than its summand's.
    let wire = unit_wire(
        "type E = Decimal[0, 1000; 2, 2; toward-zero];\n\
         type D = Decimal[0, 4000; 2, 2; toward-zero];\n\
         type P = Rational[0, 10; 1, 2];\n\
         type Q = Rational[-80, 80; 1, 2];\n\
         function decimals using v(s: Sequence<E>[0, 4]): D pure { sum<D>(x in s: x) }\n\
         function rationals using v(s: Sequence<P>[0, 4]): Q pure { sum<Q>(x in s: x) }",
    );
    let mut sums: Vec<_> = sum_applications(&wire)
        .into_iter()
        .map(|(identity, mode, _)| (identity, mode))
        .collect();
    sums.sort_by(|left, right| left.0.cmp(&right.0));
    assert_eq!(
        sums,
        [
            (
                "filament.op.collection.sum.decimal".to_owned(),
                serde_json::json!({"kind": "rounding", "value": "toward-zero"}),
            ),
            (
                "filament.op.collection.sum.rational".to_owned(),
                Value::Null
            ),
        ]
    );
}

/// FR-517-AC-20, FR-046, FR-100: a decimal or rational sum whose bounded
/// source can total more than the result domain is refused, never written.
#[trace("FR-517-AC-20", "TC-1312")]
#[test]
fn a_bounded_decimal_or_rational_sum_leaving_its_domain_is_refused() {
    write_unit(
        "type D = Decimal[0, 1000; 2, 2; toward-zero];\n\
         function decimals using v(s: Sequence<D>[0, 4]): D pure { sum<D>(x in s: x) }",
    )
    .expect_err("four decimals of 10.00 can total 40.00, outside D");
    write_unit(
        "type Q = Rational[0, 10; 1, 2];\n\
         function rationals using v(s: Sequence<Q>[0, 4]): Q pure { sum<Q>(x in s: x) }",
    )
    .expect_err("four rationals of 10 can total 40, outside Q");
}

/// Model aliases keep their admitted unit type when used as source names.
/// The capture is emitted with U's exact node, and a sum over the alias
/// resolves to the quantity family.
#[trace("TC-1312", "FR-517-AC-19", "FR-517-AC-20")]
#[test]
fn model_alias_names_resolve_for_captures_and_quantity_sums() {
    let dir = tempfile::tempdir().unwrap();
    let request = unit_request(
        dir.path(),
        "protocol Flow using p over (view: M::Workflow) on origin {\n\
         capture targetFull: M::Total = view.total;\n\
         role Service on M::Workflow;\n\
         run sequence Main { }\n\
         finish End as (outcome: Boolean) { true };\n\
         }",
    );
    let source = std::fs::read_to_string(&request.emit.source).unwrap();
    std::fs::write(
        &request.emit.source,
        source.replace(
            "profile v = \"filament.model.complete/v1\";",
            "profile v = \"filament.model.complete/v1\";\n\
             profile p = \"filament.protocol.finite-global/v1\";",
        ),
    )
    .unwrap();
    let out = dir.path().join("handoff");
    write(&request, &out).expect("the model-alias capture checks and the real IR reader admits it");
    let files = tree(&out);
    let written_model: Value = serde_json::from_slice(&files["models/0.json"]).unwrap();
    for (name, lower, upper) in [("Amount", "1", "20"), ("Total", "0", "100")] {
        let alias = declared_type(&written_model, name);
        assert_eq!(alias["target"], "ix://filament/unit/U");
        let bounds: Vec<_> = alias["constraints"]
            .as_array()
            .unwrap()
            .iter()
            .map(|constraint| {
                assert_eq!(constraint["appliesTo"], alias["identity"]);
                (
                    constraint["keyword"].as_str().unwrap(),
                    constraint["operands"]["value"].as_str().unwrap(),
                )
            })
            .collect();
        assert_eq!(bounds, [("min", lower), ("max", upper)]);
    }
    let wire: Value = serde_json::from_slice(&files["checked-package.json"]).unwrap();
    let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
    let unit = nodes
        .iter()
        .find(|node| node["declaration"]["qualified_name"] == serde_json::json!(["U"]))
        .expect("the selected alias's nominal unit");
    let capture = nodes
        .iter()
        .find(|node| {
            node["semantic_form"] == "parameter"
                && node["body"]["members"][0]["value"]["value"] == "targetFull"
        })
        .expect("the authentic targetFull capture binder");
    assert_eq!(capture["semantic_type"], unit["node_id"]);

    let wire = unit_wire(
        "invariant Bounded using v on M::Workflow at current {\n    \
         sum<M::Total>(receipt in self.receipts: receipt) <= self.total\n}",
    );
    let sums = sum_applications(&wire);
    assert_eq!(
        sums.len(),
        1,
        "the alias name resolves and the sum checks: {sums:?}"
    );
    assert_eq!(sums[0].0, "filament.op.collection.sum.quantity");
}

/// Model type references root U without an expression reading a quantity.
/// Its target and dimension retain their declared identities and dependencies.
#[trace("TC-1312", "FR-517-AC-18")]
#[test]
fn a_unit_named_only_by_model_types_is_written_with_its_nominal_closure() {
    for derived in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let request = unit_request(
            dir.path(),
            "unit Unused : Money = rational(7, 1) * U;\n\
             invariant Ready using v on M::Workflow at current { self.ready }",
        );
        if derived {
            let source = std::fs::read_to_string(&request.emit.source).unwrap();
            std::fs::write(
                &request.emit.source,
                source.replace(
                    "unit U : Money = rational(1, 1);",
                    "unit Base : Money = rational(1, 1);\n\
                     unit U : Money = rational(2, 1) * Base;",
                ),
            )
            .unwrap();
        }
        let out = dir.path().join("handoff");
        write(&request, &out).expect("the writer's IR read-back admits the model's typeRef");
        let wire: Value = serde_json::from_slice(&tree(&out)["checked-package.json"]).unwrap();
        let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
        let declared = |name: &str| {
            nodes
                .iter()
                .find(|node| node["declaration"]["qualified_name"] == serde_json::json!([name]))
        };
        let unit = declared("U").expect("the model-named unit is emitted");
        let dimension = declared("Money").expect("the unit's dimension is emitted");
        assert_eq!(unit["semantic_form"], "unit");
        assert_eq!(dimension["semantic_form"], "dimension");
        assert_eq!(unit["semantic_type"], dimension["node_id"]);
        assert_eq!(unit["owner"]["kind"], "source");
        let mut dependencies = vec![dimension["node_id"].clone()];
        if derived {
            let base = declared("Base").expect("the target-unit closure is emitted");
            dependencies.push(base["node_id"].clone());
            assert_eq!(base["semantic_type"], dimension["node_id"]);
        }
        let actual = unit["dependencies"].as_array().unwrap();
        assert_eq!(actual.len(), dependencies.len());
        for dependency in dependencies {
            assert!(
                actual.contains(&dependency),
                "missing dependency {dependency}"
            );
        }
    }
}

/// FR-517-AC-14: the `recover` condition of `Full` compares the receipt sum
/// with the captured target; that of `Partial` requires a positive sum below
/// it. The written package is admitted by the reader, and its `sum` nodes
/// bind the source's `receipt` name inside the `recover` slots.
#[trace("FR-517-AC-14", "TC-1312")]
#[test]
fn the_recover_conditions_compare_the_receipt_sum_with_the_target() {
    let (_holder, out) = written("event_position", Corpus::None, &Double::default());
    let files = tree(&out);
    let held = evidence(&request("event_position", Corpus::None)).unwrap();
    admitted(&files["checked-package.json"], &held);
    let wire = crate::support::resolved_package(&files["checked-package.json"]);
    let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();

    // The expression `value` denotes, with each reference followed to its node.
    fn render(nodes: &[Value], value: &Value) -> String {
        match value["term"].as_str().unwrap() {
            "reference" => {
                let node = nodes
                    .iter()
                    .find(|node| node["node_id"] == value["target"])
                    .expect("a reference names a node of the package");
                if node["semantic_form"] == "parameter" {
                    node["body"]["members"][0]["value"]["value"]
                        .as_str()
                        .unwrap()
                        .to_owned()
                } else {
                    render(nodes, &node["body"])
                }
            }
            "application" => {
                let identity = value["operation"]["identity"].as_str().unwrap();
                let arguments: Vec<String> = value["arguments"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|argument| render(nodes, argument))
                    .collect();
                let operation = identity.strip_prefix("filament.op.").unwrap_or(identity);
                format!("{operation}({})", arguments.join(", "))
            }
            "binding" => format!(
                "{}={}",
                value["name"].as_str().unwrap(),
                render(nodes, &value["value"])
            ),
            "literal" => value["value"].as_str().unwrap().to_owned(),
            other => panic!("unexpected term {other}"),
        }
    }
    let predicate = |name: &str| {
        let template = nodes
            .iter()
            .find(|node| {
                node["semantic_form"] == "compensation"
                    && node["declaration"]["qualified_name"][2] == name
            })
            .unwrap_or_else(|| panic!("the template {name}"));
        let recovery = template["body"]["arguments"]
            .as_array()
            .unwrap()
            .iter()
            .find(|argument| argument["name"] == "recovery")
            .unwrap();
        render(nodes, &recovery["value"]["members"][1]["value"])
    };
    let sum = |binder: &str| {
        format!("collection.sum.quantity(record.project({binder}), receipt=receipt)")
    };
    assert_eq!(
        predicate("Full"),
        format!(
            "boolean.and(quantity.eq({}, targetFull), boolean.not(activatedFull))",
            sum("recoveredFull")
        )
    );
    assert_eq!(
        predicate("Partial"),
        format!(
            "boolean.and(boolean.and(quantity.gt({}, 0), quantity.lt({}, targetPartial)), \
             boolean.not(activatedPartial))",
            sum("recoveredPartial"),
            sum("recoveredPartial")
        )
    );
}

/// FR-517-AC-24: a directory `write` wrote compiles back to a package that
/// passes its sidecar; the sidecar names the package name, the unit's file and
/// the execution points the request gave; a changed directory returns no
/// package.
#[trace("FR-517-AC-24", "TC-1312")]
#[test]
fn a_written_directory_compiles_back_and_a_changed_one_refuses() {
    for kind in KINDS {
        let (_holder, out) = written(kind, Corpus::None, &Double::default());
        let handoff = compile(&out).expect("the directory compiles back");
        let selection = CheckedHandoffSelection::read(&tree(&out)["selection.json"]).unwrap();
        selection
            .check(handoff.admitted())
            .expect("the admitted package passes its sidecar");
        let (_, clocks) = recipe(kind);
        let mut clauses: Vec<&str> = handoff
            .checked()
            .checked()
            .temporal_clauses()
            .iter()
            .map(|node| node.clause().name())
            .collect();
        clauses.sort_unstable();
        let mut selected: Vec<&str> = clocks
            .iter()
            .map(|(clause, _)| *clause)
            .filter(|clause| !matches!(*clause, "Full" | "Partial"))
            .collect();
        selected.sort_unstable();
        assert_eq!(clauses, selected, "{kind}");
        assert!(handoff.packages().get("agent-ix/checked-handoff").is_some());
    }

    // The execution points reach the sidecar and the compile: without them
    // the unit compiles to other bytes.
    let holder = tempfile::tempdir().unwrap();
    let points = holder.path().join("points.json");
    std::fs::write(&points, r#"{"Q1": {"kind": "post", "operation": "set"}}"#).unwrap();
    let switch = CheckedHandoffRequest {
        emit: Request {
            source: PathBuf::from("examples/switch-transition/switch.native"),
            package_name: "switch".into(),
            models: vec![PathBuf::from(
                "examples/switch-transition/switch.semantic-ir.json",
            )],
            libraries: Vec::new(),
            execution_points: Some(points),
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
            fsl_package::V2ReadLimits::fixture().storage,
        ),
    };
    let out = holder.path().join("handoff");
    write(&switch, &out).expect("the switch handoff is written");
    let sidecar: Value = serde_json::from_slice(&tree(&out)["selection.json"]).unwrap();
    assert_eq!(sidecar["package"]["package_name"], "switch");
    assert_eq!(
        sidecar["package"]["unit"],
        "sources/source/examples/switch-transition/switch.native"
    );
    assert_eq!(
        sidecar["package"]["execution_points"],
        serde_json::json!({"Q1": {"kind": "post", "operation": "set"}})
    );
    compile(&out).expect("the switch directory compiles back");
    let pointless = holder.path().join("pointless");
    copy_tree(&out, &pointless);
    edit_sidecar(&pointless, |sidecar| {
        sidecar["package"]["execution_points"] = serde_json::json!({});
    });
    assert_eq!(
        compile(&pointless).unwrap_err().code(),
        ErrorCode::ReadBackDiffers
    );

    // Another admitted package in place of `checked-package.json`.
    let (_corpus_holder, corpus) = written("event_position", Corpus::Standard, &Double::default());
    let (_changed_holder, changed) = written("event_position", Corpus::None, &Double::default());
    std::fs::write(
        changed.join("checked-package.json"),
        &tree(&corpus)["mutations/clock-sequence-authority.json"],
    )
    .unwrap();
    let error = compile(&changed).unwrap_err();
    assert_eq!(error.code(), ErrorCode::ReadBackDiffers, "{error}");

    // A unit path that leaves the directory.
    let (_escape_holder, escape) = written("event_position", Corpus::None, &Double::default());
    edit_sidecar(&escape, |sidecar| {
        sidecar["package"]["unit"] = "sources/../x".into();
    });
    assert!(matches!(
        compile(&escape).unwrap_err(),
        Error::Label { label } if label == "sources/../x"
    ));

    // A model file that is a symbolic link to a file outside the directory,
    // with the same bytes.
    let (_link_holder, linked) = written("event_position", Corpus::None, &Double::default());
    let outside = linked.parent().unwrap().join("outside.json");
    std::fs::rename(linked.join("models/0.json"), &outside).unwrap();
    std::os::unix::fs::symlink(&outside, linked.join("models/0.json")).unwrap();
    assert!(matches!(
        compile(&linked).unwrap_err(),
        Error::Label { label } if label == "models/0.json"
    ));

    // No sidecar.
    let (_bare_holder, bare) = written("event_position", Corpus::None, &Double::default());
    std::fs::remove_file(bare.join("selection.json")).unwrap();
    assert_eq!(compile(&bare).unwrap_err().code(), ErrorCode::Read);
}

/// Rewrite `directory`'s `selection.json` through `change`.
fn edit_sidecar(directory: &Path, change: impl Fn(&mut Value)) {
    let path = directory.join("selection.json");
    let mut sidecar: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    change(&mut sidecar);
    std::fs::write(&path, serde_json::to_vec_pretty(&sidecar).unwrap()).unwrap();
}

/// Copy every file below `from` to the same relative path below `to`.
fn copy_tree(from: &Path, to: &Path) {
    for (path, contents) in tree(from) {
        let target = to.join(path);
        std::fs::create_dir_all(target.parent().unwrap()).unwrap();
        std::fs::write(target, contents).unwrap();
    }
}

const CONFIG_MODEL: &str = "examples/config-version/model.semantic-ir.json";

/// A handoff request for one unit over the models `models` that declares
/// `body` after its profiles; no library, with the clock selections
/// `selections`.
fn hyper_request(
    dir: &Path,
    models: Vec<PathBuf>,
    body: &str,
    selections: Vec<ClockSelection>,
) -> CheckedHandoffRequest {
    let source = dir.join("unit.native");
    std::fs::write(
        &source,
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             profile i = \"filament.temporal.infinite-trace/v1\";\n\
             profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
             profile p = \"filament.temporal.infinite-trace/v1\";\n\
             {body}\n"
        ),
    )
    .unwrap();
    CheckedHandoffRequest {
        emit: Request {
            source,
            package_name: "r".into(),
            models,
            libraries: Vec::new(),
            execution_points: None,
            temporal_selections: selections,
            out: None,
        },
        corpus: Corpus::None,
        bounds: filament_exact::Bounds::new(
            fsl_replay_base::limits::default_value_limits(),
            filament_exact::Cancel::new(),
        ),
        storage: filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            fsl_package::V2ReadLimits::fixture().storage,
        ),
    }
}

/// `body` over the config-version model written, compiled back, checked
/// against its sidecar, and the sidecar.
fn hyper_handoff(
    body: &str,
    selections: Vec<ClockSelection>,
) -> (
    tempfile::TempDir,
    Value,
    fsl_command::checked_handoff::CompiledHandoff,
) {
    let holder = tempfile::tempdir().unwrap();
    let out = holder.path().join("handoff");
    let body = format!("model V = \"example/config-version\";\n{body}");
    let request = hyper_request(
        holder.path(),
        vec![PathBuf::from(CONFIG_MODEL)],
        &body,
        selections,
    );
    write(&request, &out).expect("the handoff of a unit with a hyper clause is written");
    let sidecar = serde_json::from_slice(&tree(&out)["selection.json"]).unwrap();
    let handoff = compile(&out).expect("the directory compiles back");
    CheckedHandoffSelection::read(&tree(&out)["selection.json"])
        .unwrap()
        .check(handoff.admitted())
        .expect("the admitted package passes its sidecar");
    (holder, sidecar, handoff)
}

const BOUNDED: &str =
    "temporal Bounded using i over (view: V::ConfigVersion) clock \"model-steps\" \
     on origin { always holds(view.versionNumber = view.versionNumber) }\n";

const EQUAL: &str = "hyper Equal using i over behaviours (c: V::ConfigVersion) \
     forall trace a of V forall trace b of V \
     { always holds(c.versionNumber @ a = c.versionNumber @ b) }\n";

/// A hybrid model `Braking` and the claim `SlowEnough` over it.
const HYBRID: &str = "dimension Time;\nunit s : Time = rational(1, 1);\n\
     hybrid Braking using p {\n\
       mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }\n\
         flow { v' = -a; a' = 0; t' = 1; }\n\
         transition to Stopped when { v = 0 } reset { v = 0 };\n\
       mode Stopped invariant { v = 0 }\n\
         flow { v' = 0; a' = 0; t' = 1; }\n\
     }\n\
     temporal SlowEnough using p over (h: Braking) clock \"model-time\" \
     on origin { always [0, 10] holds(h.v < 30) }\n";

/// FR-517-AC-25 (TC-3128): the sidecar counts a hyper clause's body wrapper
/// with the temporal clauses and its `hyperproperty` node, so the handoff
/// compiles back and passes `CheckedHandoffSelection::check`, and a sidecar whose
/// `temporal/temporal_clause` count is 1 is refused on `package.nodes`. A
/// hybrid claim joins the count.
#[trace("TC-3128", "FR-517-AC-25")]
#[test]
fn a_handoff_of_a_unit_with_a_hyper_clause_passes_its_selection_check() {
    let (_holder, sidecar, handoff) = hyper_handoff(&format!("{BOUNDED}{EQUAL}"), Vec::new());
    let counts = &sidecar["package"]["node_counts"];
    assert_eq!(counts["temporal/temporal_clause"], 2);
    assert_eq!(counts["claim/hyperproperty"], 1);

    let mut edited = sidecar.clone();
    edited["package"]["node_counts"]["temporal/temporal_clause"] = 1.into();
    let refusal = CheckedHandoffSelection::read(&serde_json::to_vec(&edited).unwrap())
        .unwrap()
        .check(handoff.admitted())
        .expect_err("the count of one is refused");
    assert_eq!(refusal.axis, SelectionAxis::PackageNodes);

    let (_holder, sidecar, _handoff) =
        hyper_handoff(&format!("{HYBRID}{BOUNDED}{EQUAL}"), Vec::new());
    let counts = &sidecar["package"]["node_counts"];
    assert_eq!(counts["temporal/temporal_clause"], 3);
    assert_eq!(counts["claim/hyperproperty"], 1);
}

/// FR-517-AC-26 (TC-3128): a hyper clause under the event-position profile
/// writes one binding row per quantifier on its `hyperproperty` node, the
/// sidecar expects them, and the handoff passes `CheckedHandoffSelection::check`, which
/// refuses a differing clock and a trace whose row is missing.
#[trace("TC-3128", "FR-517-AC-26")]
#[test]
fn a_clocked_hyper_clause_handoff_carries_one_binding_row_per_quantifier() {
    let body = "hyper Ordered using t over behaviours (c: V::ConfigVersion) \
                forall trace a of V forall trace b of V \
                { always [0, 3] holds(c.versionNumber @ a = c.versionNumber @ b) }";
    let clock = ClockConfiguration::EventPosition {
        sequence_authority: "events-authority".into(),
    };
    let (_holder, sidecar, handoff) = hyper_handoff(
        body,
        vec![ClockSelection {
            clause: "Ordered".into(),
            clock: clock.clone(),
        }],
    );
    assert_eq!(sidecar["package"]["node_counts"]["claim/hyperproperty"], 1);
    let hyper = &sidecar["hypers"][0];
    assert_eq!(hyper["occurrence"], 0);
    let traces: Vec<&Value> = hyper["traces"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| &row["trace"])
        .collect();
    assert_eq!(traces, ["a", "b"]);

    let rows = handoff
        .admitted()
        .temporal_bindings()
        .expect("binding rows");
    assert_eq!(rows.len(), 2, "{rows:?}");
    assert_eq!(
        serde_json::to_value(&rows[0].declaration).unwrap(),
        hyper["node"]
    );
    let traces: Vec<Option<&str>> = rows.iter().map(|row| row.trace.as_deref()).collect();
    assert_eq!(traces, [Some("a"), Some("b")]);
    for row in rows {
        assert_eq!(row.declaration, rows[0].declaration);
        assert_eq!(row.clock, clock);
        assert_eq!(row.clock_name.as_ref(), "model-steps");
    }

    let check = |edit: &dyn Fn(&mut Value)| {
        let mut edited = sidecar.clone();
        edit(&mut edited);
        CheckedHandoffSelection::read(&serde_json::to_vec(&edited).unwrap())
            .unwrap()
            .check(handoff.admitted())
            .expect_err("the departing sidecar is refused")
            .axis
    };
    assert_eq!(
        check(&|edited| {
            edited["hypers"][0]["traces"][1]["binding"]["clock"]["sequence_authority"] =
                "other".into();
        }),
        SelectionAxis::ClockSequenceAuthority
    );
    assert_eq!(
        check(&|edited| edited["hypers"][0]["traces"][1]["binding"] = Value::Null),
        SelectionAxis::ClauseBinding
    );
    assert_eq!(
        check(&|edited| edited["hypers"][0]["traces"][1]["trace"] = "z".into()),
        SelectionAxis::ClauseBinding
    );
}

/// FR-517-AC-26 with FR-640 (QSL-2277): a clocked hyper clause whose
/// quantifiers name two models writes a handoff that compiles back: the
/// handoff names no clock, and each trace's row is derived again from its model.
#[trace("TC-3128", "FR-517-AC-26")]
#[test]
fn a_clocked_hyper_clause_over_two_models_round_trips_its_handoff() {
    let holder = tempfile::tempdir().unwrap();
    let document = std::fs::read_to_string(CONFIG_MODEL).unwrap();
    let models: Vec<PathBuf> = ["device-saving", "device-normal"]
        .iter()
        .map(|name| {
            let path = holder.path().join(format!("{name}.json"));
            std::fs::write(
                &path,
                document.replace("example/config-version", &format!("example/{name}")),
            )
            .unwrap();
            path
        })
        .collect();
    let body = "model S = \"example/device-saving\";\nmodel N = \"example/device-normal\";\n\
         hyper Saves using t over behaviours (d: S::ConfigVersion, e: N::ConfigVersion) \
         forall trace s of S forall trace n of N \
         { always [0, 3] holds(d.versionNumber @ s <= e.versionNumber @ n) }";
    let request = hyper_request(holder.path(), models, body, Vec::new());
    let out = holder.path().join("handoff");
    write(&request, &out).expect("the two-model handoff is written");
    let handoff = compile(&out).expect("the directory compiles back");
    let rows = handoff
        .admitted()
        .temporal_bindings()
        .expect("binding rows");
    let traces: Vec<Option<&str>> = rows.iter().map(|row| row.trace.as_deref()).collect();
    assert_eq!(traces, [Some("s"), Some("n")], "{rows:?}");
    for (row, package) in rows
        .iter()
        .zip(["example/device-saving", "example/device-normal"])
    {
        assert_eq!(
            row.clock,
            ClockConfiguration::EventPosition {
                sequence_authority: format!(
                    "{{\"node\":\"ix://{package}/ConfigVersion\",\"package\":\"{package}\"}}"
                )
                .into(),
            },
            "{row:?}"
        );
    }
}

/// FR-517-AC-26 with FR-640 (QSL-2277): a clocked hyper clause whose
/// quantifiers name two models is refused `PerTraceClockConfigurations`
/// instead of taking one request clock for both traces.
#[trace("TC-3128", "FR-517-AC-26")]
#[test]
fn a_clocked_hyper_clause_over_two_models_is_refused_on_the_request_path() {
    let holder = tempfile::tempdir().unwrap();
    let document = std::fs::read_to_string(CONFIG_MODEL).unwrap();
    let models: Vec<PathBuf> = ["device-saving", "device-normal"]
        .iter()
        .map(|name| {
            let path = holder.path().join(format!("{name}.json"));
            std::fs::write(
                &path,
                document.replace("example/config-version", &format!("example/{name}")),
            )
            .unwrap();
            path
        })
        .collect();
    let body = "model S = \"example/device-saving\";\nmodel N = \"example/device-normal\";\n\
         hyper Saves using t over behaviours (d: S::ConfigVersion, e: N::ConfigVersion) \
         forall trace s of S forall trace n of N \
         { always [0, 3] holds(d.versionNumber @ s <= e.versionNumber @ n) }";
    let request = hyper_request(
        holder.path(),
        models,
        body,
        vec![ClockSelection {
            clause: "Saves".into(),
            clock: ClockConfiguration::EventPosition {
                sequence_authority: "events-authority".into(),
            },
        }],
    );
    let Err(Error::Compile(package_inputs::Error::Producer(refusal))) =
        write(&request, &holder.path().join("handoff"))
    else {
        panic!("the request is refused by the producer");
    };
    let fsl_replay::ReplayRefusal::Recompile { refusal, .. } = *refusal else {
        panic!("a recompile refusal");
    };
    assert!(
        matches!(
            *refusal,
            fsl_replay::CompileRefusal::Emit(
                fsl_package::EmitRefusal::PerTraceClockConfigurations { ref declaration },
                _
            ) if declaration == "Saves"
        ),
        "{refusal:?}"
    );
}
