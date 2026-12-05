// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940-AC-65, FR-940-AC-66: a program request that selects a repeat's loop
//! proof settles over the one strict read-back of the program's own emission,
//! through the package settlement a package selection reaches. A unit whose
//! emission only its graph survives, and a protocol the package program does
//! not build, settle the same item over the checked source.

use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{label, request_over, Workspace};
use crate::analyze_family_cli::analyze_with_unused_temporal;

/// A protocol `P` whose `Main` sequence is `run`, with the item `kind` over
/// `claim`.
fn request(ws: &Workspace, run: &str, claim: &str, kind: &str) -> std::path::PathBuf {
    let function = "type B = Boolean;\nfunction f using v(x: Boolean, y: Boolean): Boolean pure { x and not y }\n";
    let body =
        crate::fill::contracts("self.v = 0") + function + &crate::fill::protocol("P", "", run, "d");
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
        "items": [{"claim": claim, "temporal": {"item_kind": kind}}]}),
    )
}

fn touch(node: &str) -> String {
    touch_binding(node, "t")
}

fn touch_binding(node: &str, binder: &str) -> String {
    crate::fill::attempt(node, "touch", "TouchPre", binder, "true")
}

/// A bounded repeat with the loop proof `invariant` / variant `1`.
fn bounded_repeat(invariant: &str) -> String {
    format!(
        "sequence Main {{ repeat Retry by w visible () max 1 invariant {{ {invariant} }} \
         variant {{ 1 }} while {{ true }} sequence Body {{ {} }} \
         exhausted sequence Exhausted {{ }} }}",
        touch("Touch")
    )
}

/// An unbounded repeat with a loop proof, which a termination item names.
fn unbounded_repeat() -> String {
    format!(
        "sequence Main {{ repeat Retry by w visible () invariant {{ true }} \
         variant {{ 1 }} while {{ true }} sequence Body {{ {} }} }}",
        touch("Touch")
    )
}

/// A repeat without a loop proof: no `loop-invariant` item exists for it.
fn repeat_without_proof() -> String {
    format!(
        "sequence Main {{ repeat Retry by w visible () max 1 while {{ true }} \
         sequence Body {{ {} }} exhausted sequence Exhausted {{ }} }}",
        touch("Touch")
    )
}

/// A predicate join before a repeat with a loop proof: the package program
/// refuses the join, so the item stays with the source settlement.
fn predicate_join_then_repeat() -> String {
    format!(
        "sequence Main {{ parallel Both {{ branch a {} branch b {} }} \
         join predicate(f) [a, b] outstanding cancel; \
         repeat Retry by w visible () max 1 invariant {{ true }} variant {{ 1 }} \
         while {{ true }} sequence Body {{ {} }} exhausted sequence Exhausted {{ }} }}",
        touch_binding("TA", "ta"),
        touch_binding("TB", "tb"),
        touch("Touch")
    )
}

/// Each case, with a clock supplied (complete emission) and without (only the
/// graph survives, which the source settlement runs): the two items are equal.
/// Both routes start one strict read on a complete emission, so the count
/// does not tell them apart: the predicate-join case keeps the source result,
/// which the package program would refuse.
#[trace("FR-940-AC-65", "FR-940-AC-66")]
#[test]
fn loop_proof_items_settle_over_the_program_read_back() {
    // (case, run, claim, kind, result); an empty result is only compared with the source route
    let cases: [(&str, String, &str, &str, &str); 7] = [
        (
            "invariant-true",
            bounded_repeat("true"),
            "P::Main::Retry",
            "loop-invariant",
            "proved",
        ),
        (
            "invariant-false",
            bounded_repeat("false"),
            "P::Main::Retry",
            "loop-invariant",
            "refuted",
        ),
        // `fold` is source-admitted, but the package reader has no
        // `filament.op.collection.fold` projection. The invariant is true,
        // so preserving the source settlement proves fallback for a refused
        // RepeatProof expression.
        (
            "unreadable-fold-invariant",
            bounded_repeat(
                "let xs: Sequence<B>[0, 2] = sequence[true] in \
                 fold<B>(acc, x in xs: acc and x, identity: true)",
            ),
            "P::Main::Retry",
            "loop-invariant",
            "proved",
        ),
        (
            "termination",
            unbounded_repeat(),
            "P::Main::Retry",
            "loop-termination",
            "",
        ),
        // The source settlement names a bounded repeat inapplicable to
        // termination; the gate leaves it there.
        (
            "termination-of-a-bounded-repeat",
            bounded_repeat("true"),
            "P::Main::Retry",
            "loop-termination",
            "",
        ),
        (
            "repeat-without-a-proof",
            repeat_without_proof(),
            "P::Main::Retry",
            "loop-invariant",
            "",
        ),
        (
            "predicate-join",
            predicate_join_then_repeat(),
            "P::Main::Retry",
            "loop-invariant",
            "proved",
        ),
    ];
    for (case, run, claim, kind, expected) in &cases {
        let complete_ws = Workspace::new(&format!("loop-read-back-{case}-complete"));
        let path = request(&complete_ws, run, claim, kind);
        let (complete, complete_reads) = analyze_with_unused_temporal(&complete_ws, &path, true);
        assert_eq!(
            complete_reads,
            1,
            "{case}: one strict read on a complete emission: {}",
            complete.document()
        );
        if !expected.is_empty() {
            assert_eq!(
                label(&complete.item(0)),
                *expected,
                "{case}: {}",
                complete.document()
            );
        }

        let graph_ws = Workspace::new(&format!("loop-read-back-{case}-graph-only"));
        let path = request(&graph_ws, run, claim, kind);
        let (graph_only, graph_only_reads) = analyze_with_unused_temporal(&graph_ws, &path, false);
        assert_eq!(
            graph_only_reads, 0,
            "{case}: no admitted read, the source graph settles"
        );
        if complete.item(0)["record"]["result"] == "refuted" {
            // A refuted item replays its counterexample over the emitted
            // package, so a unit whose emission only its graph survives ends
            // `failed` at S6c on the source route. This is an existing source
            // capability gap the shared front end does not change.
            assert_eq!(
                label(&graph_only.item(0)),
                "failed",
                "{case} (graph-only): {}",
                graph_only.document()
            );
            continue;
        }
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
