// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4088: source and package protocol routes apply FR-156 to checked
//! protocol footprints.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, package_selection, request_over, Run, Workspace};
use crate::fill::{document, unit_text, Documents, PACKAGE};

fn binding() -> Value {
    json!({"type": "model-binding", "selection": PACKAGE})
}

fn body(claim: &str) -> String {
    format!(
        "pre LeftPre using v on M::ACell::inc {{ self.w = 0 }}\n\
         post IncPostA using v on M::ACell::inc {{ self.v - pre(self.v) = 1 }}\n\
         pre RightPre using v on M::BCell::inc {{ self.w = 1 }}\n\
         post IncPostB using v on M::BCell::inc {{ self.v - pre(self.v) = 1 }}\n\
         protocol Independent using pp over (k: M::ACell) on origin {{\
           role left on M::ACell; role right on M::BCell;\
           scheduling adversarial;\
           run sequence Main {{ parallel Both memory sc {{\
             branch l sequence L {{ attempt A by left on M::ACell::inc contracts [LeftPre, IncPostA] as (a: Boolean) {{ true }}; event DoneA by left as (doneA: Boolean) {{ true }}; }}\
             branch r sequence R {{ attempt B by right on M::BCell::inc contracts [RightPre, IncPostB] as (b: Boolean) {{ true }}; event DoneB by right as (doneB: Boolean) {{ true }}; }}\
           }} join all [l, r]; }}\
           finish Done as (done: Boolean) {{ true }};\
         }}\
         temporal StableA using t0 over (a: M::ACell) clock \"model-steps\" on origin {{ {claim} }}\n"
    )
}

fn replace_text(value: &mut Value, from: &str, to: &str) {
    match value {
        Value::String(text) => *text = text.replace(from, to),
        Value::Array(values) => values
            .iter_mut()
            .for_each(|value| replace_text(value, from, to)),
        Value::Object(values) => values
            .values_mut()
            .for_each(|value| replace_text(value, from, to)),
        _ => {}
    }
}

fn protocol_documents() -> (Documents, Vec<u8>) {
    let mut package: Value = serde_json::from_slice(&document()).expect("fixture package");
    let cell = package["types"]
        .as_array()
        .expect("types")
        .iter()
        .find(|ty| ty["identity"] == format!("ix://{PACKAGE}/Cell"))
        .expect("Cell type")
        .clone();
    let cells = package["populations"]
        .as_array()
        .expect("populations")
        .iter()
        .find(|population| population["identity"] == format!("ix://{PACKAGE}/cells"))
        .expect("cells population")
        .clone();
    for (ty, population) in [("ACell", "a_cells"), ("BCell", "b_cells")] {
        let mut ty_node = cell.clone();
        replace_text(
            &mut ty_node,
            &format!("ix://{PACKAGE}/Cell"),
            &format!("ix://{PACKAGE}/{ty}"),
        );
        package["types"]
            .as_array_mut()
            .expect("types")
            .push(ty_node);
        let mut population_node = cells.clone();
        replace_text(
            &mut population_node,
            &format!("ix://{PACKAGE}/cells"),
            &format!("ix://{PACKAGE}/{population}"),
        );
        replace_text(
            &mut population_node,
            &format!("ix://{PACKAGE}/Cell"),
            &format!("ix://{PACKAGE}/{ty}"),
        );
        package["populations"]
            .as_array_mut()
            .expect("populations")
            .push(population_node);
    }
    let package_bytes = package.to_string().into_bytes();
    let packages = fsl_semantics::model::intake::package_input([package_bytes.as_slice()])
        .expect("checked domain package input");
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "protocol-por"},
        "observation": "current", "model": {"identity": PACKAGE},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [
            {"population": format!("ix://{PACKAGE}/a_cells"), "complete": true,
             "objects": [{"key": "a", "type": format!("ix://{PACKAGE}/ACell"),
               "fields": {"v": {"integer": "0"}, "w": {"integer": "0"}}}]},
            {"population": format!("ix://{PACKAGE}/b_cells"), "complete": true,
             "objects": [{"key": "b", "type": format!("ix://{PACKAGE}/BCell"),
               "fields": {"v": {"integer": "0"}, "w": {"integer": "1"}}}]},
            {"population": format!("ix://{PACKAGE}/idles"), "complete": true, "objects": []}
        ]
    })
    .to_string()
    .into_bytes();
    let reference = fsl_semantics::model::observation::document_reference(&snapshot)
        .expect("snapshot identifies itself");
    (
        Documents {
            packages,
            snapshots: std::collections::BTreeMap::from([(reference, snapshot)]),
        },
        package_bytes,
    )
}

fn both_routes(claim: &str, reductions: Value) -> (Run, Run) {
    let ws = Workspace::new("protocol-por");
    let (documents, package_document) = protocol_documents();
    let snapshots = documents.snapshots.into_values().collect::<Vec<_>>();
    let source_path = request_over(
        &ws,
        &unit_text(&body(claim)),
        &package_document,
        &snapshots,
        json!({
            "subject": {"protocol": {
                "protocol": "Independent",
                "over": {"reference": {"population": format!("ix://{PACKAGE}/a_cells"), "key": "a"}},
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
