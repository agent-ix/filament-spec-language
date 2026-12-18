// SPDX-License-Identifier: AGPL-3.0-or-later
//! Supplied trace admission and canonical selection on one item allowance.

use super::*;
use crate::analyze_cli_support::Fr290;
use crate::protocol_composition::order_requiring;
use filament_exact::{Cancel, CancelCause};
use fsl_engine_protocol::protocol_analysis::finite_replay::cancellation_probe::{
    observe,
    Event::{self, Evaluating, Expanding, Pending, Read, Shortened, Shortening, Splitting},
};
use fsl_eval::simulation::model::finite_replay_probe::{
    observe as observe_model,
    ReplayWorkEvent::{Denied, Guard, Initial, Invariant, SettledResultUnits},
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
    let input = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2","request":members});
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

fn work_exhausted(run: &Run, bound: u64) {
    assert_eq!(
        stopped(run),
        json!({
            "kind": "limit-reached", "limit": "work_units",
            "setting": "accounting.work_units", "value": bound
        })
    );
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

fn pending_then_false() -> String {
    order_requiring(&[
        ("P", "always holds(k.r1 = k.r1)"),
        ("R", "always holds(k.r1 != k.r1)"),
    ])
}

#[trace("FR-941-AC-16")]
#[test]
fn finite_replay_funds_each_position_buffer_before_reconstruction() {
    both_inputs(
        "replay-positions",
        &pending_then_false(),
        |ws, members, _| {
            let ((funded, events), model) = observe_model(|| measured(ws, members));
            assert_short_witness(&funded);
            let bindings: Vec<_> = model
                .iter()
                .enumerate()
                .filter_map(|(index, event)| match event {
                    SettledResultUnits(units) => Some((index, *units)),
                    _ => None,
                })
                .collect();
            let [(_, first), (_, second), (_, short)] = bindings.as_slice() else {
                panic!("expected two full prefixes and one shortened prefix, got {model:?}");
            };
            assert!(first < second && second < short, "{model:?}");
            let evaluations: Vec<_> = events
                .iter()
                .enumerate()
                .filter_map(|(index, event)| {
                    matches!(event, Evaluating(_) | Shortening(_)).then_some(index)
                })
                .collect();
            assert_eq!(evaluations.len(), bindings.len(), "{events:?}");
            for ((index, bound), entry) in bindings.into_iter().zip(evaluations) {
                // Binding has succeeded. The funded run starts a fresh reconstruction
                // here, while the storage denial must precede even its first root.
                assert!(
                    matches!(model.get(index + 1), Some(Initial(_))),
                    "{model:?}"
                );
                let ((), observed) = observe_model(|| {
                    denied(ws, members, "result_units", bound, &events[..=entry]);
                });
                assert_eq!(observed, model[..=index]);
            }
        },
    );
}

#[trace("FR-941-AC-16")]
#[test]
fn finite_replay_charges_each_evaluation_and_shortening_to_the_same_prefix() {
    let protocol = pending_then_false();
    both_inputs("replay-cumulative", &protocol, |ws, members, size| {
        let (control, events) = measured(ws, members);
        assert_short_witness(&control);
        let [.., Evaluating(first), Pending, Evaluating(second), Splitting(stored), Shortening(short), Shortened(done)] =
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
        // Both clauses consumed the same three steps. Deny the suffix storage
        // before the empty prefix can be evaluated or replaced by a fallback.
        denied(
            ws,
            members,
            "result_units",
            *stored,
            through(Splitting(*stored)),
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
fn finite_replay_denied_initial_guard_precedes_selected_and_missing_roots() {
    // The two roots capture 3 and 2. Each guard compares the captured
    // integer on the item meter after the capture itself has succeeded.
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
            let (funded, events) = observe_model(|| run(ws, &request, &Cancel::new()));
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
            let [Initial(start), Guard(bound), Guard(next), Initial(_), ..] = events.as_slice()
            else {
                panic!("expected two guarded initial states, got {events:?}");
            };
            assert!(bound < next, "{events:?}");
            let mut limited = request.clone();
            limited["limits"]["accounting"]["work_units"] = json!(bound);
            let ((result, producer), observed) = observe_model(|| measured(ws, &limited));
            assert_eq!(observed, [Initial(*start), Guard(*bound), Denied(*bound)]);
            assert!(
                !producer.iter().any(|e| matches!(e, Expanding(_))),
                "{producer:?}"
            );
            work_exhausted(&result, *bound);
        }
    });
}

#[trace("FR-941-AC-16")]
#[test]
fn finite_replay_denied_invariant_precedes_later_invariants_and_candidate_cap() {
    use crate::analyze_cli_support::analyze_under;
    use fsl_foundation::Setting;

    let protocol = format!(
        "invariant Nonnegative using v on M::Core at current {{ self.r1 >= 0 }}\n\
         invariant Bounded using v on M::Core at current {{ self.r2 <= 3 }}\n{}",
        order_protocol(true)
    );
    both_inputs("replay-invariants", &protocol, |ws, members, _| {
        let capped = |request: &Value| {
            let input = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2","request":request});
            let path = ws.write("invariants.json", input.to_string().as_bytes());
            analyze_under(&path, &[(Setting::ExpansionMaxCandidates, 1)])
        };
        let (competing, events) = observe_model(|| capped(members));
        assert_eq!(
            stopped(&competing),
            json!({
                "kind":"limit-reached", "limit":"max_candidates",
                "setting":"expansion.max_candidates", "value":1
            })
        );
        let [Initial(start), Invariant(bound), Invariant(next), ..] = events.as_slice() else {
            panic!("expected both invariants before send candidates, got {events:?}");
        };
        assert!(bound < next, "{events:?}");
        let mut limited = members.clone();
        limited["limits"]["accounting"]["work_units"] = json!(bound);
        let (result, observed) = observe_model(|| capped(&limited));
        assert_eq!(
            observed,
            [Initial(*start), Invariant(*bound), Denied(*bound)]
        );
        work_exhausted(&result, *bound);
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
            let request = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2","request":members});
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
