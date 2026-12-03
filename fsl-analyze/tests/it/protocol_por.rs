// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4088: source and package protocol routes apply FR-156 to checked
//! protocol footprints.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, package_selection, request_over, Run, Workspace};
use crate::fill::{contracts, document, unit_text, Documents, PACKAGE};

fn binding() -> Value {
    json!({"type": "model-binding", "selection": PACKAGE})
}

fn body(claim: &str) -> String {
    format!(
        "{}\
         pre LeftPre using v on M::Cell::inc {{ self.w = 0 }}\n\
         pre RightPre using v on M::Cell::inc {{ self.w = 1 }}\n\
         protocol Independent using pp over (k: M::Cell) on origin {{\
           role left on M::Cell; role right on M::Cell;\
           scheduling adversarial;\
           run sequence Main {{ parallel Both memory sc {{\
             branch l sequence L {{ attempt A by left on M::Cell::inc contracts [LeftPre, IncPost] as (a: Boolean) {{ true }}; event DoneA by left as (doneA: Boolean) {{ true }}; }}\
             branch r sequence R {{ attempt B by right on M::Cell::inc contracts [RightPre, IncPost] as (b: Boolean) {{ true }}; event DoneB by right as (doneB: Boolean) {{ true }}; }}\
           }} join all [l, r]; }}\
           finish Done as (done: Boolean) {{ true }};\
         }}\
         temporal StableA using t0 over (a: M::Cell) clock \"model-steps\" on origin {{ {claim} }}\n",
        contracts("true")
    )
}

fn both_routes(claim: &str, reductions: Value) -> (Run, Run) {
    let ws = Workspace::new("protocol-por");
    let mut documents = Documents::new();
    documents.start_cells("initial", &[("a", 0, 0), ("b", 0, 1)]);
    let snapshots = documents.snapshots.into_values().collect::<Vec<_>>();
    let source_path = request_over(
        &ws,
        &unit_text(&body(claim)),
        &document(),
        &snapshots,
        json!({
            "subject": {"protocol": {
                "protocol": "Independent",
                "over": {"reference": {"population": format!("ix://{PACKAGE}/cells"), "key": "a"}},
                "roles": {"left": binding(), "right": binding()},
            }},
            "items": [{"claim": "StableA", "reductions": reductions}],
        }),
    );
    let source = analyze(&source_path);

    let request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("request file")).expect("JSON");
    let (members, _) = package_selection(&ws, &request["request"]);
    let package_path = ws.write(
        "analyze-package.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    std::fs::remove_file(ws.path("program.fsl")).expect("package route has no source unit");
    let package = analyze(&package_path);
    (source, package)
}

fn states(run: &Run) -> u64 {
    run.item(0)["exploration"]["states"]
        .as_str()
        .expect("state count is serialized as decimal text")
        .parse()
        .expect("state count is an integer")
}

#[trace("TC-3303", "FR-162-AC-6", "FR-162-AC-7")]
#[test]
fn independent_protocol_attempts_are_reduced_on_source_and_package_routes() {
    let (reduced_source, reduced_package) =
        both_routes("always holds(a.v <= 1)", json!({"partial_order": true}));
    let (full_source, full_package) = both_routes("always holds(a.v <= 1)", json!({}));

    for run in [&reduced_source, &reduced_package] {
        assert_eq!(
            run.item(0)["record"]["result"],
            "proved",
            "{}",
            run.document()
        );
        assert_eq!(
            run.item(0)["record"]["basis"]["type"],
            "reduced",
            "{}",
            run.document()
        );
    }
    for run in [&full_source, &full_package] {
        assert_eq!(
            run.item(0)["record"]["result"],
            "proved",
            "{}",
            run.document()
        );
    }
    assert_eq!(states(&reduced_source), states(&reduced_package));
    assert!(
        states(&reduced_source) < states(&full_source),
        "reduced={} full={}",
        reduced_source.document(),
        full_source.document()
    );
    assert!(
        states(&reduced_package) < states(&full_package),
        "reduced={} full={}",
        reduced_package.document(),
        full_package.document()
    );
}
