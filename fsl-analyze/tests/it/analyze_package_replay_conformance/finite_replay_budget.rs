// SPDX-License-Identifier: AGPL-3.0-or-later
//! Supplied trace admission and canonical selection on one item allowance.

use super::*;
use crate::analyze_cli_support::Fr290;
use crate::protocol_composition::order_requiring;
use filament_exact::{Cancel, CancelCause};
use fsl_engine_protocol::protocol_analysis::finite_replay::cancellation_probe::{
    observe,
    Event::{
        self, CandidateCancelled, Evaluating, Pending, Read, Shortened, Shortening, Splitting,
    },
};
use fsl_replay_base::test_support::prelude::*;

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
        &mut Fr290,
        Vec::new(),
        &fsl_analyze::provider::ProviderOptions::default(),
        caller,
    ))
}

/// Observe the complete path without reaching the cancellation-only event.
fn measured(ws: &Workspace, members: &Value) -> (Run, Vec<Event>) {
    let caller = Cancel::new();
    observe(CandidateCancelled, &caller, CancelCause::Requested, || {
        run(ws, members, &caller)
    })
}

fn stopped(run: &Run) -> Value {
    assert_eq!(run.exit, 22, "{}", run.document());
    let item = run.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    assert!(item["counterexample"].is_null(), "{item}");
    assert!(item["replay"].is_null(), "{item}");
    item["record"]["cause"].clone()
}

fn cancelled_at(ws: &Workspace, members: &Value, expected: &[Event]) {
    let caller = Cancel::new();
    let target = *expected.last().expect("a cancellation target event");
    let (run, events) = observe(target, &caller, CancelCause::Deadline, || {
        run(ws, members, &caller)
    });
    assert_eq!(events, expected, "{}", run.document());
    let cause = stopped(&run);
    assert_eq!(cause, json!({"kind":"cancelled", "source":"deadline"}));
}

#[trace("FR-941-AC-15")]
#[test]
fn finite_replay_bounds_document_admission_before_strict_parsing() {
    use filament_exact::{PhysicalStop, Stop, StorageClass};
    use fsl_engine_protocol::protocol_analysis::finite_replay::{SuppliedTrace, TraceReadError};

    both_inputs("replay-read", &order_protocol(true), |ws, members, _| {
        let bytes = std::fs::read(ws.path("trace.json")).unwrap();
        let fixture = FixtureContext::new();
        let context = fsl_replay_spine::route::route_ctx(
            fixture.bounds(),
            filament_eval::StorageLimits {
                builder_bytes: 0,
                ..crate::route::storage()
            },
        );
        assert!(matches!(
            SuppliedTrace::read(&bytes, &context),
            Err(TraceReadError::Stopped(Stop::Physical(
                PhysicalStop::WorkspaceLimit {
                    class: StorageClass::Builder,
                    bound: 0,
                    ..
                }
            )))
        ));
        cancelled_at(ws, members, &[Read]);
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

fn pending_then_false() -> String {
    order_requiring(&[
        ("P", "always holds(k.r1 = k.r1)"),
        ("R", "always holds(k.r1 != k.r1)"),
    ])
}

#[trace("FR-941-AC-16")]
#[test]
fn finite_replay_reconstructs_a_shortened_prefix_before_refuting() {
    both_inputs(
        "replay-positions",
        &pending_then_false(),
        |ws, members, _| {
            let (funded, events) = measured(ws, members);
            assert_short_witness(&funded);
            let split = events.iter().position(|event| *event == Splitting).unwrap();
            let shortening = events
                .iter()
                .position(|event| *event == Shortening)
                .unwrap();
            let shortened = events.iter().position(|event| *event == Shortened).unwrap();
            assert!(split < shortening && shortening < shortened, "{events:?}");
            for index in [split, shortening] {
                let prefix = &events[..=index];
                cancelled_at(ws, members, prefix);
            }
        },
    );
}

#[trace("FR-941-AC-16")]
#[test]
fn finite_replay_cancellation_preserves_the_prefix_at_shortening() {
    let protocol = pending_then_false();
    both_inputs("replay-cumulative", &protocol, |ws, members, _| {
        let (control, events) = measured(ws, members);
        assert_short_witness(&control);
        let [.., Evaluating, Pending, Evaluating, Splitting, Shortening, Shortened] =
            events.as_slice()
        else {
            panic!("expected two ordinary reads and the shortened read, got {events:?}");
        };
        let through_shortening = &events[..=events
            .iter()
            .position(|event| *event == Shortening)
            .expect("shortened evaluation")];
        cancelled_at(ws, members, through_shortening);
    });
}

#[trace("FR-941-AC-16")]
#[test]
fn finite_replay_validates_selected_and_missing_initial_roots() {
    let protocol = order_protocol(true)
        .replace("role Buyer", "capture saved: Int[0, 3] = k.r1;\nrole Buyer")
        .replace(
            "run sequence Main {",
            "run sequence Main {
             choice Pick by Buyer visible (saved = 3) {
                case a when { saved = 3 } sequence A { }
                case b when { not (saved = 3) } sequence B { }
             }",
        );
    both_inputs("replay-roots", &protocol, |ws, members, _| {
        let mut request = members.clone();
        let mut second: Value =
            serde_json::from_slice(&std::fs::read(ws.path("snapshot-0.json")).unwrap()).unwrap();
        second["identity"]["identity"] = json!("s1");
        let cores = second["populations"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["population"] == "ix://test/litmus/cores")
            .unwrap();
        cores["objects"][0]["fields"]["r1"]["integer"] = json!("2");
        ws.write("second.json", second.to_string().as_bytes());
        request["documents"]
            .as_array_mut()
            .unwrap()
            .push(json!({"file":"second.json"}));
        request["subject"] = json!({
            "initial_states":[{"authority":"test","identity":"s0"},{"authority":"test","identity":"s1"}],
            "universes":[{"authority":"test","identity":"s0"}]
        });
        for index in [1, 2] {
            let mut trace = trace_document("recorded", &[]);
            trace["initial_state"] = json!(index);
            ws.write("trace.json", trace.to_string().as_bytes());
            let funded = run(ws, &request, &Cancel::new());
            if index == 1 {
                assert_eq!(funded.exit, 0, "{}", funded.document());
                assert_eq!(label(&funded.item(0)), "proved");
            } else {
                assert_eq!(funded.exit, 20, "{}", funded.document());
                assert_eq!(
                    funded.item(0)["disposition"]["refusal"],
                    json!({
                        "code":"invalid_runtime_input","cause":"invalid-value","fields":{"path":"/initial_state"}
                    })
                );
            }
        }
    });
}

#[trace("FR-941-AC-16")]
#[test]
fn finite_replay_candidate_cap_applies_with_multiple_invariants() {
    use crate::analyze_cli_support::analyze_under;
    use fsl_foundation::Setting;

    let protocol = format!(
        "invariant Nonnegative using v on M::Core at current {{ self.r1 >= 0 }}\n\
         invariant Bounded using v on M::Core at current {{ self.r2 <= 3 }}\n{}",
        order_protocol(true)
    );
    both_inputs("replay-invariants", &protocol, |ws, members, _| {
        let capped = |request: &Value| {
            let input = json!({"format":"native-analyze/1","request":request});
            let path = ws.write("invariants.json", input.to_string().as_bytes());
            analyze_under(&path, &[(Setting::ExpansionMaxCandidates, 1)])
        };
        let competing = capped(members);
        assert_eq!(
            stopped(&competing),
            json!({
                "kind":"limit-reached", "limit":"max_candidates",
                "setting":"expansion.max_candidates", "value":1
            })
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
            let limited = analyze_under(&path, &[(Setting::ExpansionMaxCandidates, 1)]);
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
