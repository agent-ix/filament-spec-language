// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-3215: protocol forms execute from their admitted handoff alone.

use std::path::Path;

use fsl_foundation::source::SourceLabel;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, package_selection_named, request_over, Run, Workspace, HANDOFF,
};

pub(crate) fn package_without_sources(ws: &Workspace, path: &Path) -> Run {
    let input =
        fsl_command::command::prepare_analyze(path, fsl_command::command::RunLimits::default())
            .expect("the source fixture admits")
            .into_input();
    let package_name = input
        .source
        .source()
        .identity()
        .label(SourceLabel::Identity);
    let document: Value =
        serde_json::from_slice(&std::fs::read(path).expect("source request")).expect("JSON");
    let (members, _) = package_selection_named(ws, &document["request"], package_name);
    drop(input);
    ws.write(
        "program.fsl",
        b"these bytes are deliberately not native FSL",
    );
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove retained sources before package execution");
    analyze(
        &ws.write(
            "package-only.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    )
}

fn request(ws: &Workspace, body: &str, protocol: &str, roles: &[&str]) -> std::path::PathBuf {
    let mut documents = crate::fill::Documents::new();
    documents.start("s0", &[("c", 0)]);
    let roles = roles
        .iter()
        .map(|role| {
            (
                (*role).to_owned(),
                json!({"type": "model-binding", "selection": "test/fill"}),
            )
        })
        .collect::<serde_json::Map<_, _>>();
    request_over(
        ws,
        &crate::fill::unit_text(body),
        &crate::fill::document(),
        &documents.snapshots.into_values().collect::<Vec<_>>(),
        json!({"subject": {"protocol": {"protocol": protocol,
            "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}},
            "roles": roles}},
            "items": [{"claim": protocol, "temporal": {"item_kind": "deadlock-freedom"}}]}),
    )
}

fn assert_parity(ws: &Workspace, path: &Path, expected: &str) -> Value {
    let source = analyze(path);
    assert_eq!(label(&source.item(0)), expected, "{}", source.document());
    let package = package_without_sources(ws, path);
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(package.item(0), source.item(0), "{}", package.document());
    if expected == "refuted" {
        assert_eq!(package.item(0)["replay"]["reproduced"], true);
    }
    package.item(0)
}

#[test]
#[trace("TC-3215", "FR-1048-AC-2")]
fn effects_events_commits_and_fences_execute_across_loop_iterations() {
    let ws = Workspace::new("protocol-forms-effect-loop");
    let run = format!(
        "sequence Main {{ repeat Retry by w visible () max 2 while {{ true }}
         sequence Body {{ {} effect Applied of Main::Retry::Body::T as (applied: Boolean) {{ true }};
         event Seen by w as (seen: Boolean) {{ applied }};
         commit Committed by w as (committed: Boolean) {{ seen }};
         fence Barrier ordering seq_cst; }} exhausted sequence End {{ }} }}",
        crate::fill::attempt("T", "touch", "TouchPre", "t", "true")
    );
    let body = crate::fill::contracts("false") + &crate::fill::protocol("P", "", &run, "false");
    let path = request(&ws, &body, "P", &["w"]);
    let item = assert_parity(&ws, &path, "refuted");
    let prefix = item["counterexample"]["prefix"].as_array().expect("prefix");
    assert_eq!(
        prefix
            .iter()
            .filter(|step| step["transition"]["node"] == "Main/Retry/Body/Applied")
            .count(),
        2,
        "the same static effect executes in both loop iterations"
    );
}

#[test]
#[trace("TC-3215", "FR-1048-AC-3")]
fn compensation_with_two_attempts_executes_from_the_handoff() {
    let ws = Workspace::new("protocol-forms-compensation");
    let body = crate::protocol_compensation::pay("true").replace("attempts 1 of", "attempts 2 of");
    let path = request(&ws, &body, "Pay", &["w"]);
    assert_parity(&ws, &path, "proved");
}

#[test]
#[trace("TC-3215", "FR-1048-AC-5")]
fn scope_and_until_lifetimes_execute_from_the_handoff() {
    for lifetime in ["workflow", "scope", "until(r.v = 1)"] {
        let ws = Workspace::new(&format!("protocol-forms-lifetime-{lifetime}"));
        let run = "sequence Main { attempt Work by r on M::Cell::touch contracts [TouchPre]
                   as (worked: Boolean) { true }; }";
        let body = crate::protocol_roles::unit(
            crate::protocol_roles::ORIGIN,
            &crate::protocol_roles::role(2, lifetime),
            "",
            run,
        );
        let path = request(&ws, &body, "R", &["w", "r"]);
        assert_parity(&ws, &path, "proved");
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-6")]
fn symbolic_capacity_binding_survives_overwritten_source_and_deleted_handoff_sources() {
    for (capacity, expected) in [(1, "refuted"), (2, "proved")] {
        let ws = Workspace::new(&format!("protocol-forms-capacity-{capacity}"));
        let members = "channel Order from w to w carries Boolean ordering unordered
                       delivery exactly-once-premise capacity symbolic(Bound) overflow block;";
        let run = "sequence Main {
            send First via Order as (first: Boolean) { first };
            send Second via Order as (second: Boolean) { second };
            receive GotFirst via Order of First as (gotfirst: Boolean) { gotfirst };
            receive GotSecond via Order of Second as (gotsecond: Boolean) { gotsecond };
        }";
        let body = crate::fill::protocol("P", members, run, "true");
        let path = request(&ws, &body, "P", &["w"]);
        let mut document: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
        document["request"]["subject"]["protocol"]["capacities"] =
            json!({"Bound": capacity.to_string()});
        ws.write("analyze.json", document.to_string().as_bytes());
        let item = assert_parity(&ws, &path, expected);
        if capacity == 1 {
            assert_eq!(
                item["counterexample"]["blocked"][0]["cause"]["type"],
                "full-queue"
            );
            assert_eq!(
                item["counterexample"]["blocked"][0]["cause"]["channel"],
                "P::Order"
            );
        }
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-7")]
fn quorum_two_cancels_or_continues_the_outstanding_third_branch() {
    for (outstanding, expected) in [("cancel", "proved"), ("continue", "refuted")] {
        let ws = Workspace::new(&format!("protocol-forms-quorum-{outstanding}"));
        let run = format!(
            "parallel Both {{ branch a {} branch b {} branch blocked {} }}
             join quorum(2) [a, b, blocked] outstanding {outstanding};",
            crate::fill::attempt("A", "touch", "TouchPre", "a", "true"),
            crate::fill::attempt("B", "touch", "TouchPre", "b", "true"),
            crate::fill::attempt("Blocked", "setTwo", "TwoPre, TwoPost", "blocked", "true")
        );
        let body = crate::fill::contracts("false") + &crate::fill::protocol("P", "", &run, "true");
        let path = request(&ws, &body, "P", &["w"]);
        assert_parity(&ws, &path, expected);
    }
}
