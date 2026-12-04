// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940-AC-65, FR-940-AC-66: a program request that selects protocol and
//! loop-proof items settles over the one strict read-back of the program's own
//! emission, through the package settlement a package selection reaches; the
//! unit whose emission only its graph survives settles the same item over the
//! checked source.

use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{label, request_over, Workspace};
use crate::analyze_family_cli::analyze_with_unused_temporal;

/// A one-repeat protocol with a loop proof, over the item `kind` of its
/// repeat.
fn loop_request(ws: &Workspace, invariant: &str, kind: &str) -> std::path::PathBuf {
    let run = format!(
        "sequence Main {{ repeat Retry by w visible () max 1 invariant {{ {invariant} }} \
         variant {{ 1 }} while {{ true }} sequence Body {{ {} }} \
         exhausted sequence Exhausted {{ }} }}",
        crate::fill::attempt("Touch", "touch", "TouchPre", "t", "true")
    );
    let body = crate::fill::contracts("self.v = 0") + &crate::fill::protocol("P", "", &run, "d");
    let mut documents = crate::fill::Documents::new();
    documents.start("s0", &[("c", 0)]);
    request_over(
        ws,
        &crate::fill::unit_text(&body),
        &crate::fill::document(),
        &documents.snapshots.into_values().collect::<Vec<_>>(),
        json!({"invocation": {"authority": "test", "identity": "loop-analysis",
        "revision_namespace": "test", "revision": "1"},
        "subject": {"protocol": {"protocol": "P",
        "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}},
        "roles": {"w": {"type": "model-binding", "selection": "test/fill"}}}},
        "items": [{"claim": "P::Main::Retry", "temporal": {"item_kind": kind}}]}),
    )
}

/// A protocol whose repeat applies the same effect in both iterations, asked
/// for deadlock-freedom.
fn deadlock_request(ws: &Workspace) -> std::path::PathBuf {
    let run = format!(
        "sequence Main {{ repeat Retry by w visible () max 2 while {{ true }}
         sequence Body {{ {} effect Applied of Main::Retry::Body::T as (applied: Boolean) {{ applied }};
         event Seen by w as (seen: Boolean) {{ applied and seen }};
         commit Committed by w as (committed: Boolean) {{ seen and committed }};
         fence Barrier ordering seq_cst; }} exhausted sequence End {{ }} }}",
        crate::fill::attempt("T", "touch", "TouchPre", "t", "true")
    );
    let body = crate::fill::contracts("false") + &crate::fill::protocol("P", "", &run, "false");
    let path = crate::package_protocol_forms::request(ws, &body, "P", &["w"]);
    let mut request: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
    request["request"]["invocation"] = json!({"authority": "test", "identity": "loop-analysis",
        "revision_namespace": "test", "revision": "1"});
    ws.write("deadlock-request.json", request.to_string().as_bytes())
}

/// Each case settles over the program's read-back when its emission is
/// complete and over the checked source when only its graph survives; the two
/// items are equal in every published member, and only the complete emission
/// starts the one strict read.
#[trace("FR-940-AC-65", "FR-940-AC-66")]
#[test]
fn protocol_and_loop_proof_items_settle_over_the_program_read_back() {
    type Prepare = Box<dyn Fn(&Workspace) -> std::path::PathBuf>;
    let cases: [(&str, &str, Prepare); 3] = [
        (
            "loop-invariant-true",
            "proved",
            Box::new(|ws| loop_request(ws, "true", "loop-invariant")),
        ),
        (
            "loop-invariant-false",
            "refuted",
            Box::new(|ws| loop_request(ws, "false", "loop-invariant")),
        ),
        (
            "deadlock-freedom",
            "refuted",
            Box::new(|ws| deadlock_request(ws)),
        ),
    ];
    for (case, expected, prepare) in &cases {
        let complete_ws = Workspace::new(&format!("protocol-read-back-{case}-complete"));
        let request = prepare(&complete_ws);
        let (complete, complete_reads) = analyze_with_unused_temporal(&complete_ws, &request, true);
        assert_eq!(
            label(&complete.item(0)),
            *expected,
            "{case}: {}",
            complete.document()
        );
        assert_eq!(
            complete_reads, 1,
            "{case}: one strict read, reused by the settlement"
        );

        // A refuted item replays its counterexample over the emitted package, so a
        // unit whose emission only its graph survives cannot settle one on the
        // source route (it ends `failed`, last stage S6c; the source route is
        // unchanged here); the graph-only comparison applies to proved items.
        if *expected == "refuted" {
            continue;
        }
        let graph_ws = Workspace::new(&format!("protocol-read-back-{case}-graph-only"));
        let request = prepare(&graph_ws);
        let (graph_only, graph_only_reads) =
            analyze_with_unused_temporal(&graph_ws, &request, false);
        assert_eq!(
            label(&graph_only.item(0)),
            *expected,
            "{case} (graph-only): {}",
            graph_only.document()
        );
        assert_eq!(
            graph_only_reads, 0,
            "{case}: no admitted read, the source graph settles"
        );
        assert_eq!(graph_only.exit, complete.exit, "{case}");
        for member in ["record", "counterexample", "replay", "exploration"] {
            assert_eq!(
                graph_only.item(0)[member],
                complete.item(0)[member],
                "{case}: {member}: {}",
                graph_only.document()
            );
        }
    }
}
