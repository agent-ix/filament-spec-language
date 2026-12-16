// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-105-AC-19 / TC-3014 through the public command compiler and strict read.

use fsl_command::command::{self, CompileRequest};
use fsl_package::{AnalysisView, BarePackage};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile p = \"filament.protocol.finite-global/v1\";\n\
    model M = \"test/orders\";\n\
    pre P1 using v on M::Switch::set { flag or self.on }\n\
    post Q1 using v on M::Switch::set { self.on }\n\
    post Qa using v on M::Switch::set { self.armed = pre(self.armed) }\n\
    post Qc using v on M::Switch::set { self.count = pre(self.count) }\n\
    post Qs using v on M::Switch::set { self.seq = pre(self.seq) }\n\
    post Q2 using v on M::Switch::set { self.on = pre(self.on) or flag }\n\
    pre P2 using v on M::Switch::set { not flag or self.lit }\n";

/// Start from the checked-in Switch package and add the sibling AC-14 fields
/// needed by the authored P1/P2/Qa/Qc/Qs clauses.
fn semantic_ir_model() -> Value {
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../../../examples/switch-transition/switch.semantic-ir.json"
    ))
    .expect("the existing Switch semantic-IR fixture parses");
    let switch = model["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://test/orders/Switch")
        .expect("the fixture declares Switch");
    let fields = switch["fields"].as_array_mut().expect("Switch fields");
    let on = fields
        .iter()
        .find(|field| field["name"] == "on")
        .expect("the fixture declares on")
        .clone();
    let type_ref = |name: &str, type_ref: &str, presence: &str, multiplicity: Value| {
        let identity = format!("ix://test/orders/Switch/{name}");
        json!({
            "defaultKind": "none",
            "identity": identity,
            "multiplicity": multiplicity,
            "name": name,
            "nullable": false,
            "origin": {"generated": {
                "generatorIdentity": identity,
                "generatorVersion": "1.0.0",
                "inputIdentities": [identity]
            }},
            "presence": presence,
            "typeRef": type_ref
        })
    };
    fields.push({
        let mut field = on;
        field["identity"] = json!("ix://test/orders/Switch/lit");
        field["name"] = json!("lit");
        field["origin"]["generated"]["generatorIdentity"] = json!("ix://test/orders/Switch/lit");
        field["origin"]["generated"]["inputIdentities"] = json!(["ix://test/orders/Switch/lit"]);
        field
    });
    fields.push(type_ref(
        "armed",
        "ix://filament/native/Boolean",
        "optional",
        json!({"lower": 0, "upper": 1, "ordered": false, "unique": true}),
    ));
    fields.push(type_ref(
        "count",
        "ix://filament/native/Integer",
        "required",
        json!({"lower": 1, "upper": 1, "ordered": false, "unique": true}),
    ));
    fields.push(type_ref(
        "seq",
        "ix://filament/native/Boolean",
        "required",
        json!({"lower": 0, "upper": 8, "ordered": true, "unique": false}),
    ));
    let set = switch["operations"]
        .as_array_mut()
        .expect("Switch operations")
        .iter_mut()
        .find(|operation| operation["name"] == "set")
        .expect("the fixture declares set");
    let modifies = set["frame"]["modifies"]
        .as_array_mut()
        .expect("set frame modifies");
    for field in ["lit", "armed", "count", "seq"] {
        modifies.push(json!(format!("ix://test/orders/Switch/{field}")));
    }
    model
}

fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix", "identity": "test:qsl-4859:derived-conjunction",
        "document": "DerivedConjunction", "formal_revision": 1})
}

fn write_inputs(directory: &Path) -> PathBuf {
    std::fs::write(directory.join("unit.native"), UNIT).expect("write FR-105-AC-14 source");
    std::fs::write(
        directory.join("switch.semantic-ir.json"),
        serde_json::to_vec(&semantic_ir_model()).expect("serialize Switch model"),
    )
    .expect("write Switch domain model");
    let request = json!({"format": "native-compile/1", "request": {
        "models": [{"format": "semantic-ir/2.0.0", "source": {
            "file": "switch.semantic-ir.json", "authority": "agent-ix",
            "identity": "test/orders", "document": "Orders", "formal_revision": 1}}],
        "program": {"source": source("unit.native")}
    }});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&request).expect("serialize public compile request"),
    )
    .expect("write public compile request");
    path
}

fn occurrence(role: &str, ordinal: &Value) -> Value {
    json!({"role": role, "ordinal": ordinal})
}

fn has_group(rows: &[Value], clause: &Value, occurrence: &Value) -> bool {
    rows.iter()
        .any(|row| row["clause"] == *clause && row["occurrence"] == *occurrence)
}

/// The FR-105-AC-14 source is compiled through the public command library,
/// then admitted by the strict package reader. Derived contributor occurrences
/// have no population groups; authored clause groups and own-name lookup stay.
#[trace("TC-3014", "FR-105-AC-19", "FR-940-AC-9")]
#[test]
fn public_compile_strictly_reads_derived_state_conjunctions() {
    let directory = tempfile::tempdir().expect("public compile inputs");
    let request_path = write_inputs(directory.path());
    let outcome = command::compile(&CompileRequest::new(&request_path))
        .expect("the FR-105-AC-14 source compiles through the public command");

    let model_bytes = std::fs::read(directory.path().join("switch.semantic-ir.json"))
        .expect("read the exact model document used by compilation");
    let model_documents = fsl_model_intake::package_input([model_bytes.as_slice()])
        .expect("the public compiler's model input is admissible");
    let admitted = fsl_package::admit_checked_package(
        outcome.package_bytes(),
        &model_documents,
        fsl_package::V2ReadLimits::fixture(),
    )
    .expect("the public compile output passes the strict checked-package reader");

    let wire: Value = serde_json::from_slice(outcome.package_bytes()).expect("package JSON");
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("package semantic nodes");
    let clauses: Vec<_> = nodes
        .iter()
        .filter(|node| node["node_tag"] == "state" && node["semantic_form"] == "state_clause")
        .collect();
    let names = wire["claim_names"].as_array().expect("claim name rows");
    let derived = |kind: &str, first: &str, second: &str| {
        let declarations: Vec<_> = names
            .iter()
            .filter(|row| row["name"] == first)
            .map(|row| &row["declaration"])
            .collect();
        declarations
            .into_iter()
            .find_map(|declaration| {
                let carries_second = names
                    .iter()
                    .any(|row| row["name"] == second && row["declaration"] == *declaration);
                carries_second.then(|| {
                    let node = nodes
                        .iter()
                        .find(|node| node["node_id"] == *declaration)
                        .unwrap_or_else(|| {
                            panic!("claim rows for {first}/{second} name absent node {declaration}")
                        });
                    assert_eq!(node["node_tag"], "state", "{kind} node: {node}");
                    assert_eq!(node["semantic_form"], "state_clause", "{kind} node: {node}");
                    assert_eq!(
                        node["body"]["operation"]["member"]["clause"], kind,
                        "claim rows for {first}/{second} identify {node}"
                    );
                    assert_eq!(
                        node["occurrences"].as_array().map(Vec::len),
                        Some(2),
                        "derived {kind} node carries its two exact claim occurrences: {node}"
                    );
                    node
                })
            })
            .unwrap_or_else(|| panic!("derived {kind} node carries {first} and {second}"))
    };
    let derived_pre = derived("precondition", "P1", "P2");
    let derived_post = derived("postcondition", "Q1", "Q2");

    let term_data = &wire["checked_term_data"];
    let bounds = term_data["clause_population_bounds"]
        .as_array()
        .expect("clause population bound groups");
    let domains = term_data["clause_population_domains"]
        .as_array()
        .expect("clause population domain groups");
    for derived_node in [derived_pre, derived_post] {
        for contributor in derived_node["occurrences"].as_array().unwrap() {
            assert_eq!(contributor["role"], "claim");
            let contributor_key = occurrence(
                contributor["role"].as_str().expect("claim occurrence role"),
                &contributor["ordinal"],
            );
            assert!(
                !has_group(bounds, &derived_node["node_id"], &contributor_key),
                "derived contributor has no bound group: {contributor}"
            );
            assert!(
                !has_group(domains, &derived_node["node_id"], &contributor_key),
                "derived contributor has no domain group: {contributor}"
            );
        }
    }

    let authored = ["P1", "P2", "Q1", "Q2"];
    let mut authored_nodes = Vec::new();
    for name in authored {
        let rows: Vec<_> = names.iter().filter(|row| row["name"] == name).collect();
        let derived_node = if name.starts_with('P') {
            derived_pre
        } else {
            derived_post
        };
        let own_rows: Vec<_> = rows
            .iter()
            .copied()
            .filter(|row| row["declaration"] != derived_node["node_id"])
            .collect();
        let derived_rows: Vec<_> = rows
            .iter()
            .copied()
            .filter(|row| row["declaration"] == derived_node["node_id"])
            .collect();
        let [row] = own_rows.as_slice() else {
            panic!("one authored claim name row for {name}: {rows:?}");
        };
        let [derived_row] = derived_rows.as_slice() else {
            panic!("one derived contributor name row for {name}: {rows:?}");
        };
        assert_eq!(
            derived_row["qualified_name"], row["qualified_name"],
            "derived {name} row preserves the authored qualified name"
        );
        assert_eq!(
            derived_row["declaration_region"], row["declaration_region"],
            "derived {name} row preserves the authored source region"
        );
        assert!(
            has_group(bounds, &row["declaration"], &row["occurrence"]),
            "authored {name} keeps its own bound group"
        );
        assert!(
            has_group(domains, &row["declaration"], &row["occurrence"]),
            "authored {name} keeps its own domain group"
        );
        authored_nodes.push((name, row["declaration"].clone()));
    }

    let bare = BarePackage::new(&admitted);
    for (name, declaration) in authored_nodes {
        let selected = bare
            .claim_name(name)
            .unwrap_or_else(|| panic!("package claim lookup finds {name}"));
        let selected_id = serde_json::to_value(&selected.declaration)
            .expect("serialize the reader's selected claim node id");
        assert_eq!(selected_id, declaration, "{name} selects its own node");
        assert_ne!(selected_id, derived_pre["node_id"]);
        assert_ne!(selected_id, derived_post["node_id"]);
    }
}
