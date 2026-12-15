// SPDX-License-Identifier: AGPL-3.0-or-later
//! Supplied trace admission and canonical selection on one item allowance.

use super::*;
use crate::analyze_cli_support::Fr290;
use crate::protocol_composition::order_requiring;
use filament_exact::{Cancel, CancelCause};
use fsl_engine_protocol::protocol_analysis::finite_replay::cancellation_probe::{
    observe,
    Event::{self, Evaluating, Expanding, Pending, Read, Shortened, Shortening},
};

fn both_inputs(name: &str, protocol: &str, check: impl Fn(&Workspace, &Value, u64)) {
    let ws = Workspace::new(name);
    let source = litmus_request(
        &ws,
        protocol,
        json!({"items": [{"claim":"Flow", "kind":"finite-replay",
            "trace":{"authority":"test","identity":"recorded"}}]}),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(source).unwrap()).unwrap();
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let bytes = serde_json::to_vec(&trace_document("recorded", &steps)).unwrap();
    let size = u64::try_from(bytes.len()).unwrap();
    ws.write("trace.json", &bytes);
    request["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({"file":"trace.json"}));
    let (package, _) = package_selection(&ws, &request["request"]);
    check(&ws, &request["request"], size);
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    check(&ws, &package, size);
}

fn run(ws: &Workspace, members: &Value, caller: &Cancel) -> Run {
    let input = json!({"format":"native-analyze/1","request":members});
    let path = ws.write("case.json", input.to_string().as_bytes());
    Run::from_analyze_result(fsl_command::command::analyze_with_providers(
        &path,
        &Fr290,
        Vec::new(),
        &fsl_analyze::provider::ProviderOptions::default(),
        caller,
    ))
}

/// Observe without tripping cancellation. No funded run can spend u64::MAX.
fn measured(ws: &Workspace, members: &Value) -> (Run, Vec<Event>) {
    let caller = Cancel::new();
    observe(
        Evaluating(u64::MAX),
        &caller,
        CancelCause::Requested,
        || run(ws, members, &caller),
    )
}

fn stopped(run: &Run) -> Value {
    assert_eq!(run.exit, 22, "{}", run.document());
    let item = run.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    assert!(item["counterexample"].is_null(), "{item}");
    assert!(item["replay"].is_null(), "{item}");
    item["record"]["cause"].clone()
}

fn denied(ws: &Workspace, members: &Value, counter: &str, bound: u64, expected: &[Event]) {
    let mut limited = members.clone();
    limited["limits"]["accounting"][counter] = json!(bound);
    let (run, events) = measured(ws, &limited);
    assert_eq!(events, expected, "{}", run.document());
    let cause = stopped(&run);
    assert_eq!(cause["kind"], "limit-reached", "{cause}");
    assert_eq!(cause["setting"], format!("accounting.{counter}"), "{cause}");
    assert_eq!(cause["limit"], counter, "{cause}");
    assert_eq!(cause["value"], bound, "{cause}");
}

#[trace("FR-941-AC-15")]
#[test]
fn finite_replay_admits_the_document_before_strict_parsing() {
    both_inputs("replay-read", &order_protocol(true), |ws, members, size| {
        for counter in ["work_units", "result_units"] {
            denied(ws, members, counter, size - 1, &[Read]);
        }
        let control = run(ws, members, &Cancel::new());
        assert_eq!(control.exit, 0, "{}", control.document());
        assert_eq!(label(&control.item(0)), "proved");
        assert_eq!(control.item(0)["record"]["steps"], 3);
    });
}

#[trace("FR-941-AC-15")]
#[test]
fn finite_replay_missing_trace_and_unavailable_initial_remain_input_defects() {
    both_inputs("replay-input", &order_protocol(true), |ws, members, _| {
        let mut missing = members.clone();
        missing["items"][0]["trace"]["identity"] = json!("missing");
        let (result, events) = measured(ws, &missing);
        let document = result.document();
        assert_eq!(result.exit, 20, "{document}");
        assert_eq!(
            document["diagnostics"][0]["code"], "invalid-request",
            "{document}"
        );
        assert_eq!(document["items"], json!([]), "{document}");
        assert!(events.is_empty(), "{events:?}");

        let mut no_initial = members.clone();
        let mut universe: Value =
            serde_json::from_slice(&std::fs::read(ws.path("snapshot-0.json")).unwrap()).unwrap();
        universe["identity"]["identity"] = json!("u0");
        ws.write("universe.json", universe.to_string().as_bytes());
        no_initial["documents"]
            .as_array_mut()
            .unwrap()
            .push(json!({"file":"universe.json"}));
        no_initial["subject"] =
            json!({"initial_states":[],"universes":[{"authority":"test","identity":"u0"}]});
        let result = run(ws, &no_initial, &Cancel::new());
        assert_eq!(result.exit, 20, "{}", result.document());
        let item = result.item(0);
        assert_eq!(label(&item), "declined", "{item}");
        assert_eq!(
            item["disposition"]["refusal"],
            json!({
                "code":"invalid_runtime_input","cause":"invalid-value","fields":{"path":"/initial_state"}
            }),
            "{item}"
        );
    });
}

fn assert_short_witness(run: &Run) {
    assert_eq!(run.exit, 10, "{}", run.document());
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(
        item["disposition"]["temporal"]["kind"], "violated",
        "{item}"
    );
    assert_eq!(item["counterexample"]["trace_position"], 0, "{item}");
    assert_eq!(item["counterexample"]["prefix"], json!([]), "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

#[trace("FR-941-AC-16")]
#[test]
fn finite_replay_charges_each_evaluation_and_shortening_to_the_same_prefix() {
    let protocol = order_requiring(&[
        ("P", "always holds(k.r1 = k.r1)"),
        ("R", "always holds(k.r1 != k.r1)"),
    ]);
    both_inputs("replay-cumulative", &protocol, |ws, members, size| {
        let (control, events) = measured(ws, members);
        assert_short_witness(&control);
        let [.., Evaluating(first), Pending, Evaluating(second), Shortening(short), Shortened(done)] =
            events.as_slice()
        else {
            panic!("expected two ordinary reads and the shortened read, got {events:?}");
        };
        assert!(
            size < *first && first < second && second < short && short + 1 < *done,
            "{events:?}"
        );
        let through =
            |target| &events[..=events.iter().position(|event| *event == target).unwrap()];
        let expanding = events
            .iter()
            .find_map(|event| match event {
                Expanding(work) => Some(*work),
                _ => None,
            })
            .expect("initial expansion");
        assert!(size < expanding && expanding < *first, "{events:?}");
        denied(
            ws,
            members,
            "work_units",
            expanding,
            through(Expanding(expanding)),
        );
        denied(
            ws,
            members,
            "work_units",
            *first,
            through(Evaluating(*first)),
        );
        denied(
            ws,
            members,
            "work_units",
            *second,
            through(Evaluating(*second)),
        );
        denied(
            ws,
            members,
            "work_units",
            *short,
            through(Shortening(*short)),
        );
        // The binding now fits. Deny the final work charge inside the
        // shortened evaluation and require the same terminal stop.
        denied(
            ws,
            members,
            "work_units",
            done - 1,
            through(Shortening(*short)),
        );
        let caller = Cancel::new();
        let (cancelled, visited) =
            observe(Shortening(*short), &caller, CancelCause::Deadline, || {
                run(ws, members, &caller)
            });
        assert_eq!(visited, through(Shortening(*short)));
        assert_eq!(caller.cause(), Some(CancelCause::Deadline));
        assert_eq!(
            stopped(&cancelled),
            json!({"kind":"cancelled","source":"deadline"})
        );
    });
}

#[trace("FR-941-AC-16")]
#[test]
fn finite_replay_preserves_the_expansion_candidate_limit() {
    use crate::analyze_cli_support::analyze_under;
    use fsl_foundation::Setting;

    both_inputs(
        "replay-candidates",
        &order_protocol(true),
        |ws, members, _| {
            // Placed can send either Boolean value of Ack.ok.
            let request = json!({"format":"native-analyze/1","request":members});
            let path = ws.write("candidate.json", request.to_string().as_bytes());
            let (limited, events) = observe(
                Evaluating(u64::MAX),
                &Cancel::new(),
                CancelCause::Requested,
                || analyze_under(&path, &[(Setting::ExpansionMaxCandidates, 1)]),
            );
            assert!(matches!(events.last(), Some(Expanding(_))), "{events:?}");
            assert_eq!(
                stopped(&limited),
                json!({
                    "kind":"limit-reached", "limit":"max_candidates",
                    "setting":"expansion.max_candidates", "value":1
                })
            );
        },
    );
}
