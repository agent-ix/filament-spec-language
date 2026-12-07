// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite-hyper proof disposition and the certification-required gate.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, counter_snapshot, label, package_selection, request_over, Run, Workspace,
};

const POPULATION: &str = "population";
const OBS_RUN_NAME: &str = r#"{"node":"Obs","package":"analyze-unit"}"#;
const DET: &str = "hyper Det using ep over t in Obs bounded 3 \
    forall trace a forall trace b { (a.inp = b.inp) implies (a.res = b.res) }";

fn unit(body: &str) -> String {
    let header = crate::counter::unit_text("");
    let header = header.replace(
        "model M = \"test/counter\";\n",
        "profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
         model M = \"test/counter\";\n",
    );
    format!("{header}{}{body}\n", crate::counter::CONTRACT)
}

fn population() -> Value {
    json!({
        "format": "filament.trace-population/1",
        "record_type": "Obs",
        "closure": "closed",
        "traces": [trace("a"), trace("b")],
    })
}

fn trace(identity: &str) -> Value {
    json!({
        "identity": identity,
        "states": [canonical_state(0, 0)],
    })
}

fn canonical_state(inp: u64, res: u64) -> Value {
    json!({
        "type": "record",
        "name": OBS_RUN_NAME,
        "fields": [
            {"name": "inp", "value": {"type": "integer", "value": inp.to_string()}},
            {"name": "res", "value": {"type": "integer", "value": res.to_string()}},
        ]
    })
}

fn analyze_route(package_route: bool, require_certified: bool) -> Run {
    let source = unit(&format!(
        "record Obs {{ inp: Int[0, 3]; res: Int[0, 3]; }}\n{DET}"
    ));
    let item = json!([{
        "claim": "Det",
        "kind": "temporal-satisfaction",
        "traces": {"authority": "test", "identity": POPULATION}
    }]);
    let ws = Workspace::new("finite-hyper-proof-certification");
    let path = request_over(
        &ws,
        &source,
        &crate::counter::document(false),
        &[counter_snapshot(&[("a", 0)])],
        json!({"items": item}),
    );
    let mut source_document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("source request"))
            .expect("source request JSON");
    {
        let request = &mut source_document["request"];
        request["documents"] = json!([
            {"file": "snapshot-0.json"},
            {"file": "population.json", "identity": {"authority": "test", "identity": POPULATION}}
        ]);
        request["clocks"] = json!({
            "t": {"kind": "event_position", "sequence_authority": "obs"}
        });
        request["require_certified"] = json!(require_certified);
    }
    let path = ws.write("analyze.json", source_document.to_string().as_bytes());
    ws.write("population.json", population().to_string().as_bytes());
    if package_route {
        let (package_request, _) = package_selection(&ws, &source_document["request"]);
        let package_document = json!({
            "format": "native-analyze/1",
            "request": package_request,
        });
        let package_path = ws.write(
            "analyze-package.json",
            package_document.to_string().as_bytes(),
        );
        analyze(&package_path)
    } else {
        analyze(&path)
    }
}

fn assert_exhaustive_uncertified(proved: &Run, required: &Run) {
    let proved_item = proved.item(0);
    assert_eq!(label(&proved_item), "proved", "{}", proved.document());
    assert_eq!(proved_item["record"]["basis"]["type"], "exhaustive");
    assert_eq!(proved_item["record"]["certification"], "uncertified");

    let withheld = required.item(0);
    assert_eq!(label(&withheld), "inconclusive", "{}", required.document());
    assert_eq!(withheld["record"]["cause"]["kind"], "proof-not-certified");
    assert_eq!(withheld["record"]["cause"]["certification"], "uncertified");
    assert_eq!(
        withheld["record"]["cause"]["basis"],
        proved_item["record"]["basis"]
    );
    assert!(withheld["record"].get("certification").is_none());
}

/// FSpec FR-191-AC-7: direct finite-hyper evaluation is exhaustive and uncertified;
/// FR-331 withholds that proof when certification is required.
#[trace("FSpec-FR-191-AC-7", "FSpec-FR-331-AC-87")]
#[test]
fn finite_hyper_exhaustive_proof_is_uncertified_on_source_route() {
    let proved = analyze_route(false, false);
    let required = analyze_route(false, true);
    assert_exhaustive_uncertified(&proved, &required);
}

/// FSpec FR-191-AC-7: the checked-package route preserves the same proof disposition
/// and FR-331 certification gate.
#[trace("FSpec-FR-191-AC-7", "FSpec-FR-331-AC-87")]
#[test]
fn finite_hyper_exhaustive_proof_is_uncertified_on_package_route() {
    let proved = analyze_route(true, false);
    let required = analyze_route(true, true);
    assert_exhaustive_uncertified(&proved, &required);
}
