// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255 "Lifecycle caller-limit coverage": the engine settings `analyze`
//! accepts reach the items that read them.

use std::cell::Cell;
use std::path::Path;

use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic, ItemForm};
use fsl_foundation::{Setting, SettingLimits};
use fsl_replay_base::test_support::prelude::*;
use fsl_route::routing::RouteDisposition;
use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{
    analyze_under, bounded, counter_request, label, litmus_request, order_protocol,
    package_selection, Fr290, Workspace,
};

/// [`Fr290`] that observes the borrowed form during negotiation.
struct Recording<F> {
    inspect: F,
    count: Cell<usize>,
}

fn ignore_item_form(_: &ItemForm) {}

impl<F> Negotiate for Recording<F>
where
    F: for<'item> Fn(&'item ItemForm),
{
    fn negotiate(
        &mut self,
        item: &ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<(RouteDisposition, Option<DispositionDiagnostic>), filament_exact::Stop> {
        self.count.set(self.count.get() + 1);
        (self.inspect)(item.form.as_ref().expect("a negotiated form"));
        Fr290.negotiate(item, candidates, _bounds, _storage, _cancel)
    }
}

/// Inspect the single form negotiated under the caller's settings.
fn inspect_negotiated_form(
    request: &Path,
    settings: &[(Setting, u64)],
    inspect: impl for<'item> Fn(&'item ItemForm),
) {
    let mut caller = fsl_command::command::CommandLimits::analyze();
    for (setting, bound) in settings {
        assert!(caller.set_bound(*setting, *bound), "{setting}");
    }
    let mut recording = Recording {
        inspect,
        count: Cell::new(0),
    };
    fsl_command::command::analyze_with_limits(
        request,
        fsl_command::command::RunLimits::default(),
        &caller,
        &mut recording,
        &filament_exact::Cancel::new(),
    )
    .expect("the request is accepted");
    assert_eq!(recording.count.get(), 1);
}

/// The ten `model_check.*` bounds carried by the negotiated temporal form.
/// The spill ceiling travels separately with the search options.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn caller_model_check_bounds_reach_the_temporal_item() {
    let ws = Workspace::new("caller-model-check-bounds");
    let request = counter_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    inspect_negotiated_form(
        &request,
        &[
            (Setting::ModelCheckMaxStates, 101),
            (Setting::ModelCheckMaxTransitions, 102),
            (Setting::ModelCheckMaxAutomatonStates, 103),
            (Setting::ModelCheckWitnessSamples, 104),
            (Setting::ModelCheckMaxWalkSteps, 105),
            (Setting::ModelCheckMaxWitnessSet, 106),
            (Setting::ModelCheckMaxRelationTuples, 107),
            (Setting::ModelCheckMaxLiveInstances, 108),
            (Setting::ModelCheckMaxStoreBuffer, 109),
            (Setting::ModelCheckMaxMessages, 110),
        ],
        |form| {
            let ItemForm::Temporal(form) = form else {
                panic!("one temporal item");
            };
            assert_eq!(form.limits.limits.max_states, 101);
            assert_eq!(form.limits.limits.max_transitions, 102);
            assert_eq!(form.limits.max_automaton_states, 103);
            assert_eq!(form.limits.witness_samples, 104);
            assert_eq!(form.witness_samples, Some(104));
            assert_eq!(form.limits.max_walk_steps, 105);
            assert_eq!(form.limits.max_witness_set, 106);
            assert_eq!(form.limits.max_relation_tuples, 107);
            assert_eq!(form.max_live_instances, Some(108));
            assert_eq!(form.max_store_buffer, Some(109));
            assert_eq!(form.max_messages, Some(110));
        },
    );
}

/// FR-255-AC-49 (TC-721): a caller's `model_check.max_states` stops the item,
/// which names that limit.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn a_caller_model_check_state_bound_stops_the_item() {
    let ws = Workspace::new("caller-model-check-stop");
    let request = counter_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    let run = analyze_under(&request, &[(Setting::ModelCheckMaxStates, 1)]);
    let item = run.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    let record = item["record"].to_string();
    assert!(
        record.contains(r#""limit":"max_states""#)
            && record.contains(r#""value":1"#)
            && record.contains(r#""setting":"model_check.max_states""#),
        "{record}"
    );
    assert_eq!(run.exit, 22, "{}", run.document());
}

#[trace("TC-3245", "FR-255-AC-49", "FR-255-AC-12", "FR-621-AC-37")]
#[trace("FR-255-AC-71")]
#[test]
fn caller_spill_ceiling_reaches_en1_and_names_the_denied_bound() {
    let ws = Workspace::new("caller-spill-ceiling");
    let request = counter_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    let setting = Setting::ModelCheckSpillMemoryCeilingBytes;
    let control = analyze_under(&request, &[]);
    assert_eq!(control.exit, 0, "{}", control.document());
    let item = control.item(0);
    assert_eq!(label(&item), "proved");
    assert!(item["accounting"]
        .get("spill_memory_ceiling_bytes")
        .is_none());

    for bound in [1024, (1_u64 << 53) - 1] {
        let run = analyze_under(&request, &[(setting, bound)]);
        assert_eq!(run.exit, 0, "{}", run.document());
        let item = run.item(0);
        assert_eq!(label(&item), "proved");
        assert_eq!(item["accounting"]["spill_memory_ceiling_bytes"], bound);
    }

    // Neither ceiling can hold even one resident state. Distinct values
    // distinguish the caller's bound from a fixed minimum or default.
    for bound in [1, 37] {
        let run = analyze_under(&request, &[(setting, bound)]);
        assert_eq!(run.exit, 22, "{}", run.document());
        let item = run.item(0);
        assert_eq!(label(&item), "incomplete");
        assert_eq!(item["accounting"]["spill_memory_ceiling_bytes"], bound);
        assert_eq!(
            item["record"]["cause"],
            json!({"kind":"limit-reached","limit":"spill_memory_bytes",
                "value":bound,"setting":"model_check.spill_memory_ceiling_bytes"}),
            "{item}"
        );
        fsl_replay::read_outcome_document(&run.stdout).expect("strict spill-stop read");
    }
}

#[trace("TC-3245", "FR-255-AC-71")]
#[test]
fn caller_spill_ceiling_bounds_every_search_in_source_and_package_requests() {
    let ws = Workspace::new("caller-spill-mixed");
    let deadlock = json!({"claim":"test/counter","temporal":{"item_kind":"deadlock-freedom"}});
    let source = counter_request(
        &ws,
        &bounded(),
        json!([{"claim":"Bounded"}, deadlock, deadlock]),
    );
    let document: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&source).unwrap()).unwrap();
    let (members, _) = package_selection(&ws, &document["request"]);
    let package = ws.write(
        "mixed-package.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    for path in [source, package] {
        let control = analyze_under(&path, &[]);
        assert_eq!(label(&control.item(0)), "proved");
        assert_eq!(label(&control.item(1)), "refuted");
        assert_eq!(label(&control.item(2)), "refuted");
        assert_spill_stops(&path, 3);
    }
}

fn assert_spill_stops(path: &Path, count: usize) {
    let setting = Setting::ModelCheckSpillMemoryCeilingBytes;
    let run = analyze_under(path, &[(setting, 1)]);
    assert_eq!(run.exit, 22, "{}", run.document());
    for index in 0..count {
        let item = run.item(index);
        assert_eq!(label(&item), "incomplete", "{item}");
        assert_eq!(
            item["accounting"]["spill_memory_ceiling_bytes"], 1,
            "{item}"
        );
        assert_eq!(
            item["record"]["cause"],
            json!({
                "kind":"limit-reached","limit":"spill_memory_bytes",
                "setting":setting.name(),"value":1
            }),
            "{item}"
        );
    }
    fsl_replay::read_outcome_document(&run.stdout).expect("canonical mixed spill stops");
}

#[trace("TC-3245", "FR-255-AC-71")]
#[test]
fn caller_spill_ceiling_refuses_no_search_before_negotiation() {
    let ws = Workspace::new("caller-spill-no-search");
    let source = counter_request(
        &ws,
        "function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }\n",
        json!([{"claim":"Small","kind":"value-validity"}]),
    );
    let document: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&source).unwrap()).unwrap();
    let (members, _) = package_selection(&ws, &document["request"]);
    let package = ws.write(
        "no-search-package.json",
        json!({"format":"native-analyze/1","request":members})
            .to_string()
            .as_bytes(),
    );
    for path in [source, package] {
        assert_eq!(label(&analyze_under(&path, &[]).item(0)), "proved");
        assert_unsupported_spill(&path);
    }
}

fn assert_unsupported_spill(path: &Path) {
    let mut recording = Recording {
        inspect: ignore_item_form,
        count: Cell::new(0),
    };
    let mut caller = fsl_command::command::CommandLimits::analyze();
    let setting = Setting::ModelCheckSpillMemoryCeilingBytes;
    assert!(caller.set_bound(setting, 1));
    let Err(error) = fsl_command::command::analyze_with_limits(
        path,
        fsl_command::command::RunLimits::default(),
        &caller,
        &mut recording,
        &filament_exact::Cancel::new(),
    ) else {
        panic!("unsupported spill request was admitted")
    };
    let document = error.value().unwrap();
    assert_eq!(error.category().exit_code(), 20, "{document}");
    assert_eq!(recording.count.get(), 0, "{document}");
    assert_eq!(document["stage"], "request", "{document}");
    assert_eq!(document["code"], "invalid-request", "{document}");
    assert!(document.get("items").is_none(), "{document}");
    let message = document["message"].as_str().unwrap();
    assert!(message.contains(setting.name()), "{document}");
}

#[trace("TC-721", "FR-255-AC-71")]
#[test]
fn caller_spill_ceiling_bounds_both_review_and_temporal_searches() {
    let ws = Workspace::new("caller-spill-review");
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/protocol-recommendation");
    let mut document: serde_json::Value =
        serde_json::from_slice(&std::fs::read(example.join("analyze.json")).unwrap()).unwrap();
    let request = &mut document["request"];
    let workflow = std::fs::read_to_string(example.join("workflow.native"))
        .unwrap()
        .replace(
            "model M =",
            "profile t0 = \"filament.temporal.infinite-trace/v1\";\nmodel M =",
        );
    ws.write(
        "workflow.native",
        format!("{workflow}\n{}", bounded()).as_bytes(),
    );
    for reference in request["documents"].as_array().unwrap() {
        let file = reference["file"].as_str().unwrap();
        ws.write(file, &std::fs::read(example.join(file)).unwrap());
    }
    let model = &mut request["models"][0]["source"]["file"];
    ws.write(
        "counter.json",
        &std::fs::read(example.join(model.as_str().unwrap())).unwrap(),
    );
    *model = json!("counter.json");
    let mut review = request["items"][0].take();
    let protocol = request["subject"]
        .as_object_mut()
        .unwrap()
        .remove("protocol")
        .unwrap();
    review["temporal"]["subject"] = json!({"protocol":protocol});
    request["items"] = json!([{"claim":"Bounded"},review]);
    let path = ws.write("mixed-review.json", document.to_string().as_bytes());
    let control = analyze_under(&path, &[]);
    assert_eq!(label(&control.item(0)), "proved", "{}", control.document());
    assert_eq!(
        control.item(1)["counterexample"]["kind"],
        "deadlock",
        "{}",
        control.document()
    );
    assert_eq!(control.item(1)["replay"]["reproduced"], true);
    assert_spill_stops(&path, 2);
}

#[trace("TC-3245", "FR-255-AC-71")]
#[test]
fn caller_spill_ceiling_leaves_value_validity_alone_beside_an_applicable_search() {
    let ws = Workspace::new("caller-spill-value");
    let small = "function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }\n";
    let request = counter_request(
        &ws,
        &format!("{small}{}", bounded()),
        json!([{"claim":"Small", "kind":"value-validity"}, {"claim":"Bounded"}]),
    );
    let control = analyze_under(&request, &[]);
    let run = analyze_under(&request, &[(Setting::ModelCheckSpillMemoryCeilingBytes, 1)]);
    assert_eq!(run.exit, 22, "{}", run.document());
    assert_eq!(label(&control.item(0)), "proved");
    assert_eq!(run.item(0), control.item(0));
    assert_eq!(label(&control.item(1)), "proved");
    assert_eq!(label(&run.item(1)), "incomplete");
    assert_eq!(
        run.item(1)["record"]["cause"]["limit"],
        "spill_memory_bytes"
    );
    assert_eq!(run.item(1)["record"]["cause"]["value"], 1);
}

#[trace("FR-255-AC-49")]
#[test]
fn caller_spill_ceiling_refuses_values_outside_positive_count() {
    let ws = Workspace::new("caller-spill-domain");
    let request = counter_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    let setting = Setting::ModelCheckSpillMemoryCeilingBytes;
    for bound in [0, 1_u64 << 53, u64::MAX] {
        let run = analyze_under(&request, &[(setting, bound)]);
        let document = run.document();
        assert_eq!(run.exit, 20, "{document}");
        let diagnostic = &document["diagnostics"][0];
        assert_eq!(diagnostic["code"], "invalid-request", "{document}");
        assert!(
            diagnostic["message"]
                .as_str()
                .unwrap()
                .contains(setting.name()),
            "{document}"
        );
    }
}

/// FR-255-AC-49 (TC-721): a bound the item and the caller both state refuses
/// the request, naming the item and the setting.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn a_model_check_bound_stated_twice_is_refused() {
    for (temporal, setting) in [
        (
            json!({"limits": {"max_states": 100}}),
            Setting::ModelCheckMaxStates,
        ),
        (
            json!({"limits": {"max_transitions": 100}}),
            Setting::ModelCheckMaxTransitions,
        ),
        (
            json!({"limits": {"max_walk_steps": 100}}),
            Setting::ModelCheckMaxWalkSteps,
        ),
        (
            json!({"limits": {"max_store_buffer": 2}}),
            Setting::ModelCheckMaxStoreBuffer,
        ),
    ] {
        let ws = Workspace::new("caller-model-check-twice");
        let request = counter_request(
            &ws,
            &bounded(),
            json!([{"claim": "Bounded", "temporal": temporal}]),
        );
        let run = analyze_under(&request, &[(setting, 5)]);
        assert_eq!(run.exit, 20, "{}", run.document());
        let document = run.document().to_string();
        assert!(document.contains("items[0]"), "{document}");
        assert!(document.contains(&setting.to_string()), "{document}");
    }
}

/// FR-255-AC-49 (TC-721): a hybrid item silent on `hybrid.limits` carries the
/// caller's bounds, and one stating a bound the caller set is refused.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn caller_hybrid_bounds_reach_the_hybrid_item() {
    let unit = crate::hybrid_requests::braking(&crate::hybrid_requests::claim(
        "Bounded",
        "always holds(h.v < 30)",
    ));
    let settings = [
        (Setting::HybridMaxSolverSteps, 9),
        (Setting::HybridMaxSolverTime, 7),
    ];
    let ws = Workspace::new("caller-hybrid-bounds");
    let request = crate::hybrid_requests::request(
        &ws,
        &unit,
        json!([{"claim": "Bounded", "backend": "hybrid-fixture"}]),
        json!({}),
    );
    inspect_negotiated_form(&request, &settings, |form| {
        let ItemForm::Hybrid(form) = form else {
            panic!("one hybrid item");
        };
        let seven = fixture_rational(7, 1);
        assert_eq!(
            form.limits,
            fsl_replay::SolverBudget::from_request(Some(&seven), Some(9)).expect("a budget")
        );
    });

    let ws = Workspace::new("caller-hybrid-twice");
    let request = crate::hybrid_requests::request(
        &ws,
        &unit,
        json!([{"claim": "Bounded", "backend": "hybrid-fixture",
            "hybrid": {"limits": {"max_solver_steps": 3}}}]),
        json!({}),
    );
    let run = analyze_under(&request, &settings);
    assert_eq!(run.exit, 20, "{}", run.document());
    let document = run.document().to_string();
    assert!(document.contains("items[0]"), "{document}");
    assert!(document.contains("hybrid.max_solver_steps"), "{document}");
}

/// FR-255-AC-49 (TC-721): each of the six `smt_encoding.*` bounds the caller
/// sets is the item's SMT encoding bound.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn caller_smt_encoding_bounds_reach_the_temporal_item() {
    let ws = Workspace::new("caller-smt-encoding-bounds");
    let request = counter_request(&ws, &bounded(), json!([{"claim": "Bounded"}]));
    inspect_negotiated_form(
        &request,
        &[
            (Setting::SmtEncodingMaxConstants, 201),
            (Setting::SmtEncodingMaxApplications, 202),
            (Setting::SmtEncodingMaxMonitorAtoms, 203),
            (Setting::SmtEncodingMaxMonitorStates, 204),
            (Setting::SmtEncodingMaxCandidates, 205),
            (Setting::SmtEncodingMaxScriptBytes, 206),
        ],
        |form| {
            let ItemForm::Temporal(form) = form else {
                panic!("one temporal item");
            };
            assert_eq!(
                form.smt_encoding,
                Some(fsl_replay::SmtEncodingLimits {
                    max_constants: 201,
                    max_applications: 202,
                    max_monitor_atoms: 203,
                    max_monitor_states: 204,
                    max_candidates: 205,
                    max_script_bytes: 206,
                })
            );
        },
    );
}

/// FR-255-AC-49 (TC-721): an `smt_encoding` bound the item and the caller
/// both state refuses the request, naming the item and the setting.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn an_smt_encoding_bound_stated_twice_is_refused() {
    let ws = Workspace::new("caller-smt-encoding-twice");
    let request = counter_request(
        &ws,
        &bounded(),
        json!([{"claim": "Bounded", "temporal": {"smt_encoding": {"max_constants": 7}}}]),
    );
    let run = analyze_under(&request, &[(Setting::SmtEncodingMaxConstants, 8)]);
    assert_eq!(run.exit, 20, "{}", run.document());
    let document = run.document().to_string();
    assert!(document.contains("items[0]"), "{document}");
    assert!(
        document.contains("smt_encoding.max_constants"),
        "{document}"
    );
}

/// FR-255-AC-49 (TC-721): over a package selection, as over source, a bound
/// the item and the caller both state refuses the request.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn a_package_item_stating_a_caller_bound_is_refused() {
    let ws = Workspace::new("caller-model-check-package-twice");
    let items = json!([{"claim": "Bounded", "temporal": {"limits": {"max_states": 100}}}]);
    let source = counter_request(&ws, &bounded(), items);
    let source: serde_json::Value =
        serde_json::from_slice(&std::fs::read(source).expect("the request"))
            .expect("the request is JSON");
    let (members, _) = package_selection(&ws, &source["request"]);
    let request = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let run = analyze_under(&request, &[(Setting::ModelCheckMaxStates, 5)]);
    assert_eq!(run.exit, 20, "{}", run.document());
    let document = run.document().to_string();
    assert!(document.contains("items[0]"), "{document}");
    assert!(document.contains("model_check.max_states"), "{document}");
}

/// FR-255-AC-49, FR-255-AC-26 (TC-721): a `hybrid.*` bound of 0 or above the
/// largest count a budget holds is refused naming the setting, never changed;
/// the largest count is accepted.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn a_hybrid_bound_no_budget_holds_is_refused() {
    const LARGEST: u64 = (1 << 53) - 1;
    let unit = crate::hybrid_requests::braking(&crate::hybrid_requests::claim(
        "Bounded",
        "always holds(h.v < 30)",
    ));
    let ws = Workspace::new("caller-hybrid-domain");
    let request = crate::hybrid_requests::request(
        &ws,
        &unit,
        json!([{"claim": "Bounded", "backend": "hybrid-fixture"}]),
        json!({}),
    );
    for setting in [Setting::HybridMaxSolverSteps, Setting::HybridMaxSolverTime] {
        for bound in [0, LARGEST + 1] {
            let run = analyze_under(&request, &[(setting, bound)]);
            assert_eq!(run.exit, 20, "{bound}: {}", run.document());
            let document = run.document().to_string();
            assert!(document.contains(&setting.to_string()), "{document}");
        }
        inspect_negotiated_form(&request, &[(setting, LARGEST)], |form| {
            assert!(matches!(form, ItemForm::Hybrid(_)));
        });
    }
}

/// FR-255-AC-49 (TC-721): a conformance counterexample states the caller's
/// `model_check.max_live_instances`, the budget its run used.
#[trace("TC-721", "FR-255-AC-49")]
#[test]
fn a_conformance_counterexample_states_the_caller_live_instance_bound() {
    let ws = Workspace::new("caller-conformance-live-instances");
    let unit = order_protocol(false).replace("on origin", "on each (t: M::Cell) when (true)");
    let request = litmus_request(
        &ws,
        &unit,
        json!({"items": [{"claim": "Flow", "kind": "global-conformance"}]}),
    );
    let item = analyze_under(&request, &[(Setting::ModelCheckMaxLiveInstances, 5)]).item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    let counterexample = item["counterexample"].to_string();
    assert!(
        counterexample.contains(r#""max_live_instances":5"#),
        "{item}"
    );
}
