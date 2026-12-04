// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1052: source assurance-profile selection is persisted in FR-322's lock.

use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile assurance = \"filament.assurance.certified/v1\";\n\
    function Ready using v(): Boolean pure { true }\n";

#[test]
#[trace("TC-3240", "FR-1052-AC-17")]
fn compile_persists_the_exact_assurance_profile_selection_in_the_lock() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("unit.native"), SOURCE).unwrap();
    let request = directory.path().join("compile.json");
    std::fs::write(
        &request,
        serde_json::to_vec(&json!({
            "format": "native-compile/1",
            "request": {
                "models": [],
                "program": {"source": {
                    "file": "unit.native",
                    "authority": "agent-ix",
                    "identity": "test:assurance-profile",
                    "document": "Assurance profile fixture",
                    "formal_revision": 1
                }}
            }
        }))
        .unwrap(),
    )
    .unwrap();

    let bytes = command::compile(&request).expect("the source compiles");
    let package: Value = serde_json::from_slice(&bytes).unwrap();
    let rows = package["lock"]["profile_selections"]
        .as_array()
        .expect("the checked-package lock contains profile selections");
    assert!(
        rows.contains(&json!({
            "role": "assurance_profile",
            "definition": {
                "authority": "agent-ix",
                "identity": "filament.assurance.certified/v1"
            }
        })),
        "{rows:?}"
    );
}
