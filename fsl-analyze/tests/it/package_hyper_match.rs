// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: a universal hyper clause's `match` block and `align skip` list
//! settle over the admitted package with no source, to the document the
//! source route gives.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, package_selection, request_over, Workspace, HANDOFF,
};
use crate::hyper_world::{non_interference, request_files_over_starts, Vault, STARTS};

/// Settle `claim` of `declaration` over `vault` from the source and from the
/// admitted package alone, and assert the one document and verdict.
fn parity(name: &str, vault: Vault, declaration: &str, claim: &str, expected: &str, exit: i32) {
    let (unit, model, snapshots) = request_files_over_starts(vault, false, &STARTS, declaration);
    let ws = Workspace::new(name);
    let source_path = request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items": [{"claim": claim}]}),
    );
    let source = analyze(&source_path);
    assert_eq!(source.exit, exit, "{}", source.document());
    assert_eq!(label(&source.item(0)), expected, "{}", source.document());
    let request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("request bytes"))
            .expect("request JSON");
    let (members, _) = package_selection(&ws, &request["request"]);
    ws.write("program.fsl", b"not a native unit");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove retained sources");
    let package = analyze(
        &ws.write(
            "package-analyze.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(
        label(&package.item(0)),
        expected,
        "the package settles the clause: {}",
        package.document()
    );
    for member in ["record", "certificate", "counterexample", "replay"] {
        assert_eq!(
            package.item(0)[member],
            source.item(0)[member],
            "{member}: {}",
            package.document()
        );
    }
}

/// FR-940-AC-16, AC-17: a `match` row that compares the operations of the two
/// traces is carried by the package, so the package route settles a refuted
/// claim to the source route's counterexample and replay with no source.
#[trace("FR-940-AC-16", "FR-940-AC-17")]
#[test]
fn a_match_row_refutes_over_the_package_as_over_the_source() {
    parity(
        "package-hyper-match-refuted",
        Vault::Secure,
        &non_interference("match { a.step.op = b.step.op }"),
        "NonInterference",
        "refuted",
        10,
    );
}

/// FR-940-AC-16, AC-17: a `match` row over a holding claim proves over the
/// package to the source route's certified record.
#[trace("FR-940-AC-16", "FR-940-AC-17")]
#[test]
fn a_match_row_proves_over_the_package_as_over_the_source() {
    parity(
        "package-hyper-match-proved",
        Vault::Secure,
        "hyper Matched using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V match { a.step.op = b.step.op } \
         { always holds(v.l @ a = v.l @ a) }",
        "Matched",
        "proved",
        0,
    );
}

/// FR-940-AC-16, AC-17: an `align skip` list is carried by the package, so a
/// projection-aligned claim settles over the package as over the source.
#[trace("FR-940-AC-16", "FR-940-AC-17")]
#[test]
fn an_align_skip_list_settles_over_the_package_as_over_the_source() {
    parity(
        "package-hyper-align-skip-refuted",
        Vault::Busy,
        "hyper Aligned using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V align skip { V::Vault::mix } \
         { always holds(v.l @ a = v.l @ b) }",
        "Aligned",
        "refuted",
        10,
    );
}
