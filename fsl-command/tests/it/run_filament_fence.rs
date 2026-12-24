// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl run` of a clause a Quire record authors in a `filament` fence.

use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

const MODULE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../tests/fixtures/quire-fences/modules/fixture-domain"
);

const ACCOUNT: &str = "---\nid: account\ntitle: Account\nobject: entity\ntype: entity\nname: Account\n---\n# Account\n\n## Properties\n\n| Field | Type | Multiplicity | Constraints |\n|-------|------|--------------|-------------|\n| account_id | Integer | 1 | identity |\n\n## Invariants\n\n### display\n\n```filament\nself.account_id > 0\n```\n";

fn write_bundle(root: &Path) {
    std::fs::create_dir_all(root.join("spec/functional")).unwrap();
    std::fs::write(
        root.join("spec/spec.md"),
        "---\norg: fixture\nname: domain\ntitle: Account test bundle\n---\n# Account test bundle\n",
    )
    .unwrap();
    std::fs::write(root.join("spec/functional/account.md"), ACCOUNT).unwrap();
}

fn snapshot(population: &str, account_id: i64) -> String {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "t", "identity": "t:accounts"},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "fixture/domain"},
        "populations": [{
            "population": population,
            "complete": true,
            "objects": [{
                "key": "a",
                "type": "ix://fixture/domain/account",
                "fields": {"account_id": {"integer": account_id.to_string()}}
            }]
        }]
    })
    .to_string()
}

fn request(root: &Path, population: &str, inventory: Value) -> std::path::PathBuf {
    let request = json!({
        "format": "native-run/1",
        "request": {
            "models": [],
            "program": {
                "source": {
                    "file": "spec/functional/account.md",
                    "authority": "t", "identity": "t:account",
                    "document": "Account", "formal_revision": 1
                },
                "extraction": {"body": {
                    "authority": "t", "identity": "t:account#display", "document": "display"
                }},
                "clauses": [{"clause": "display", "package": "fixture/domain"}],
                "inventory": inventory
            },
            "clause": {
                "selection": {"clause": {
                    "name": "display",
                    "observation": "current",
                    "self": {"population": population, "key": "a"},
                    "anchor": {"kind": "handler", "name": "validate"}
                }},
                "observations": {"current": "snapshot.json"}
            }
        }
    });
    let path = root.join("run.json");
    std::fs::write(&path, request.to_string()).unwrap();
    path
}

fn inventory() -> Value {
    json!({
        "root": ".",
        "alias": "Accounts",
        "module_roots": [MODULE],
        "artifacts": ["spec/spec.md", "spec/functional/account.md"]
    })
}

fn run(path: &Path) -> Result<(u8, Value), String> {
    command::run(&mut command::RunRequest::new(
        path,
        &mut crate::negotiation::Fr290,
    ))
    .map(|result| {
        (
            result.exit_code,
            serde_json::to_value(result.value).unwrap(),
        )
    })
    .map_err(|error| error.to_string())
}

/// QSL-4967: a clause a record authors in a `filament` fence runs over a
/// snapshot, with the outcomes a `.fsl` rule gives.
#[test]
#[trace("FR-355-AC-13")]
fn a_filament_fence_clause_runs_over_a_snapshot() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    let population = "ix://fixture/domain/accounts";
    for (account_id, exit) in [(5, 0), (-1, 10)] {
        std::fs::write(
            directory.path().join("snapshot.json"),
            snapshot(population, account_id),
        )
        .unwrap();
        let path = request(directory.path(), population, inventory());
        let (code, document) = run(&path).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(code, exit, "{document}");
    }
}

/// QSL-4967: a bundle whose lowering is blocked refuses naming the blocking
/// diagnostic, not only its count.
#[test]
#[trace("FR-355-AC-13")]
fn a_blocked_lowering_names_its_diagnostic() {
    let directory = tempfile::tempdir().unwrap();
    write_bundle(directory.path());
    std::fs::write(
        directory.path().join("spec/functional/account.md"),
        ACCOUNT
            .replace("title: Account\n", "title: Two Words\n")
            .replace("name: Account\n", ""),
    )
    .unwrap();
    std::fs::write(
        directory.path().join("snapshot.json"),
        snapshot("ix://fixture/domain/accounts", 1),
    )
    .unwrap();
    let path = request(
        directory.path(),
        "ix://fixture/domain/accounts",
        inventory(),
    );
    let error = run(&path).expect_err("a blocked lowering refuses");
    assert!(error.contains("program.inventory"), "{error}");
}
