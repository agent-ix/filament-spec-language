// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4032 family 6: a program request's timed state-graph claims settle over
//! the strict read-back of the program's own emission, so the program intake
//! and the package intake of the same timed model reach one front end.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, label, package_selection, request_over, Workspace};
use crate::analyze_family_support::{rpc_snapshot, rpc_unit};

/// The program's own timed unit in milliseconds, which the package intake
/// reads directly (scale-equivalent to `timed_world::DENSE`).
fn direct_milliseconds(unit: String) -> String {
    unit.replacen(
        crate::timed_world::DENSE,
        "dimension Time;\nunit ms : Time = rational(1, 1);\ntime M dense unit ms;\n",
        1,
    )
}

/// FR-940-AC-65: every timed state-graph item of a program
/// request settles exactly as the same items selected from the package
/// handoff, record and certificate alike, whether a claim proves or refutes.
#[trace("FR-940-AC-65")]
#[test]
fn program_timed_state_graph_items_match_the_package_selection() {
    let ws = Workspace::new("timed-admitted-program-state-graph");
    let items = json!([{"claim": "ReplyPossible"}, {"claim": "LatePossible"}]);
    let source_path = request_over(
        &ws,
        &direct_milliseconds(rpc_unit(
            4,
            "possible ReplyPossible using v over (c: M::Call) { c.phase = 2 }\n\
             possible LatePossible using v over (c: M::Call) { c.phase = 3 }\n",
        )),
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": items}),
    );
    let program = analyze(&source_path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("program request"))
            .expect("program request JSON");
    let (members, _) = package_selection(&ws, &request["request"]);
    let package_path = ws.write(
        "package-analyze.json",
        json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": members})
            .to_string()
            .as_bytes(),
    );
    let package = analyze(&package_path);
    assert_eq!(package.exit, program.exit, "{}", package.document());
    for index in 0..2 {
        let from_program = program.item(index);
        let from_package = package.item(index);
        assert_ne!(label(&from_program), "unsupported", "{from_program}");
        assert_eq!(label(&from_package), label(&from_program), "{index}");
        assert_eq!(from_package["record"], from_program["record"], "{index}");
        assert_eq!(
            from_package["certificate"], from_program["certificate"],
            "{index}"
        );
    }
}

/// A request that also names an item the admitted forms do not carry (a
/// derived time-lock-freedom item) keeps the source settlement for the whole
/// request: both items settle as the source route settles them.
#[test]
fn a_program_request_beyond_the_admitted_timed_forms_keeps_its_source_result() {
    let ws = Workspace::new("timed-admitted-program-fallback");
    let path = request_over(
        &ws,
        &direct_milliseconds(rpc_unit(
            4,
            "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n",
        )),
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [
            {"claim": "Reaches"},
            {"claim": "M", "temporal": {"item_kind": "time-lock-freedom"}}
        ]}),
    );
    let run = analyze(&path);
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
    assert_eq!(run.item(0)["record"]["backend"], "en-6");
    // Item 0 names a timed state-graph claim and passes the gate by itself;
    // item 1 does not. The package route settles a time-lock item over a
    // timed subject `inapplicable-kind`, so `proved` tells the settlements
    // apart: the whole request ran on the source settlement.
    assert_eq!(label(&run.item(1)), "proved", "{}", run.document());
    assert_eq!(run.item(1)["record"]["certification"], "certified");
}

/// FR-632-AC-3: a `max_clocks` limit on a timed state-graph item is read by
/// the source route under the clock budget; the package route unroutes it, so
/// the item keeps the source settlement and never settles `unsupported`.
#[trace("FR-632-AC-3")]
#[test]
fn a_max_clocks_state_graph_item_keeps_its_source_result() {
    let ws = Workspace::new("timed-admitted-max-clocks");
    let path = request_over(
        &ws,
        &direct_milliseconds(rpc_unit(
            4,
            "possible Reaches using v over (c: M::Call) { c.phase = 1 }\n",
        )),
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "Reaches", "temporal": {"limits": {"max_clocks": 1000}}}]}),
    );
    let run = analyze(&path);
    let item = run.item(0);
    assert_ne!(item["record"]["result"], "unsupported", "{item}");
    assert_eq!(label(&item), "proved", "{item}");
}

/// A temporal clause keeps the source settlement, which negotiates its
/// `method` option by the published values: a digital-clocks MITL clause
/// proves on the digital route instead of settling `unsupported`.
#[test]
fn a_timed_temporal_clause_keeps_its_source_result() {
    let ws = Workspace::new("timed-admitted-clause");
    let clause = "temporal Within using tt over (c: M::Call) clock \"model-time\" on origin \
                  { always (holds(c.phase = 1) implies eventually[0 ms, 3 ms] holds(not (c.phase = 1))) }\n";
    let path = request_over(
        &ws,
        &direct_milliseconds(rpc_unit(4, clause)),
        &crate::zone_search::rpc_document(),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "Within", "options": {"method": "digital-clocks"}}]}),
    );
    let run = analyze(&path);
    let item = run.item(0);
    assert_ne!(item["record"]["result"], "unsupported", "{item}");
    assert_eq!(label(&item), "proved", "{item}");
}
