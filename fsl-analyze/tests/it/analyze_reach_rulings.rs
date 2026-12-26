// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl analyze` stubs for the analysis-reach rulings: the digital-clock
//! route (FR-632, FR-243), state-graph evidence and budget stops (FR-628),
//! instance order, replay targets and the record's `backend` (FR-621),
//! simulation traces and coverage (FR-634), process providers (FR-635) and
//! the linked registry (FR-489). TC-2290 to TC-2294, TC-2296, TC-1272.

use fsl_semantics::check::capability_wire;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, below_three, bounded, counter_request, counter_snapshot, label,
    package_selection_named_with_mode, request_over, staying_counter_request, Workspace,
};
use crate::counter::{document, unit_text, CONTRACT};

/// The first value under `key` anywhere in `value`, depth first.
fn find<'a>(value: &'a Value, key: &str) -> Option<&'a Value> {
    match value {
        Value::Object(members) => members
            .get(key)
            .or_else(|| members.values().find_map(|member| find(member, key))),
        Value::Array(items) => items.iter().find_map(|item| find(item, key)),
        _ => None,
    }
}

/// A JSON string or number read as its decimal text.
fn decimal(value: &Value) -> String {
    value
        .as_str()
        .map_or_else(|| value.to_string(), str::to_owned)
}

/// FR-632-AC-4, FR-243-AC-4: the digital-clock route proves the closed
/// `Rpc` on EN-1 and refuses a strict guard or a half-open interval.
#[trace("TC-2290", "FR-632-AC-4")]
#[trace("TC-2290", "FR-243-AC-4")]
#[test]
fn digital_clocks_refuse_strict_constraints_and_intervals() {
    let claim = "temporal NoLateReply using tt over (c: M::Call) clock \"model-time\" on origin \
                 { always holds(not c.late) }\n\
                 temporal Soon using tt over (c: M::Call) clock \"model-time\" on origin \
                 { eventually[0 ms, 2 ms) holds(not c.late) }\n";
    let digital = json!({"options": {"method": "digital-clocks"}});
    let items = |name: &str| {
        let mut item = digital.clone();
        item["claim"] = json!(name);
        json!({"items": [item]})
    };
    let ws = Workspace::new("rulings-digital");
    let run = analyze(&crate::analyze_family_cli::rpc_request(
        &ws,
        4,
        claim,
        items("NoLateReply"),
    ));
    let proved = run.item(0);
    assert_eq!(label(&proved), "proved", "{proved}");
    assert_eq!(proved["record"]["basis"]["type"], "exhaustive", "{proved}");
    assert_eq!(proved["record"]["backend"], "en-1", "{proved}");
    // FR-243-AC-4: with `options.method` absent the item negotiates to EN-6.
    let ws = Workspace::new("rulings-digital-absent");
    let run = analyze(&crate::analyze_family_cli::rpc_request(
        &ws,
        4,
        claim,
        json!({"items": [{"claim": "NoLateReply"}]}),
    ));
    let zoned = run.item(0);
    assert_eq!(label(&zoned), "proved", "{zoned}");
    assert_eq!(zoned["record"]["backend"], "en-6", "{zoned}");
    assert_eq!(
        zoned["record"]["basis"]["type"], "zone-certified",
        "{zoned}"
    );

    let ws = Workspace::new("rulings-digital-interval");
    let run = analyze(&crate::analyze_family_cli::rpc_request(
        &ws,
        4,
        claim,
        items("Soon"),
    ));
    let declined = run.item(0);
    assert_eq!(label(&declined), "declined", "{declined}");
    assert!(
        declined["record"].to_string().contains("invalid-input"),
        "{declined}"
    );
    // EN-1's digital-clock route declines before any search.
    assert_eq!(declined["record"]["settled_by"], "result", "{declined}");
    assert_eq!(declined["record"]["backend"], "en-1", "{declined}");

    let strict = crate::analyze_family_support::rpc_unit(4, claim).replace(
        "self.inflight and self.x >= 1 ms",
        "self.inflight and self.x > 1 ms",
    );
    let ws = Workspace::new("rulings-digital-strict");
    let run = analyze(&request_over(
        &ws,
        &strict,
        &crate::zone_search::rpc_document(),
        &[crate::analyze_family_support::rpc_snapshot()],
        items("NoLateReply"),
    ));
    let declined = run.item(0);
    assert_eq!(label(&declined), "declined", "{declined}");
    assert!(
        declined["record"].to_string().contains("invalid-input"),
        "{declined}"
    );
    // EN-1's digital-clock route declines before any search.
    assert_eq!(declined["record"]["settled_by"], "result", "{declined}");
    assert_eq!(declined["record"]["backend"], "en-1", "{declined}");
}

/// The Counter request over `body` whose unit header selects the Euclidean
/// integer-division law (FR-670), so `div` checks.
fn dividing_counter_request(ws: &Workspace, body: &str, items: Value) -> std::path::PathBuf {
    let unit = unit_text(&format!("{CONTRACT}{body}")).replacen(
        "model M = ",
        "profile d = \"filament.value.integer-division.euclidean/v1\";\nmodel M = ",
        1,
    );
    request_over(
        ws,
        &unit,
        &document(false),
        &[counter_snapshot(&[("a", 0)])],
        json!({"items": items}),
    )
}

/// Compile the request's program under Kernel mode and select the resulting
/// checked-package handoff from an analyze request, preserving its model and
/// snapshot members.
fn kernel_package_request(ws: &Workspace, body: &str, items: Value) -> std::path::PathBuf {
    let request_path = dividing_counter_request(ws, body, items);
    let envelope: Value =
        serde_json::from_slice(&std::fs::read(&request_path).expect("the analyze request exists"))
            .expect("the analyze request is JSON");
    let request = envelope["request"].clone();
    let (selected, _) = package_selection_named_with_mode(
        ws,
        &request,
        "analyze-unit",
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let document = json!({"format": "native-analyze/1", "request": selected});
    ws.write("analyze-package.json", document.to_string().as_bytes())
}

/// FR-628-AC-4's instance half and FR-628-AC-5: the proof's evidence names
/// its instance by counter `a`'s key in typed canonical form; under
/// `max_states` 2 a witnessed `possible` claim settles `inconclusive`
/// `well-definedness-unchecked` and `always possible` settles `incomplete`
/// naming the limit.
#[trace("TC-2291", "FR-628-AC-4")]
#[trace("TC-2291", "FR-628-AC-5")]
#[test]
fn state_graph_instance_keys_and_budget_stops() {
    let body = "possible ReachThree using v over (c: M::Counter) { c.value = 3 }\n\
                always possible BackToZero using v over (c: M::Counter) { c.value = 0 }\n";
    let ws = Workspace::new("rulings-instance-key");
    let run = analyze(&counter_request(
        &ws,
        body,
        json!([{"claim": "ReachThree"}]),
    ));
    let proved = run.item(0);
    assert_eq!(label(&proved), "proved", "{proved}");
    let instance = find(&proved, "instance").expect("the evidence names its instance");
    assert_eq!(instance["type"], "instance", "{instance}");
    assert_eq!(instance["parameter"], "c", "{instance}");
    assert!(
        instance["key"].get("type").is_some(),
        "the key is in typed canonical form: {instance}"
    );
    assert_eq!(
        instance["key"]["identity"], "61",
        "the key names counter a: {instance}"
    );

    let ws = Workspace::new("rulings-instance-budget");
    let limited = json!({"limits": {"max_states": 2}});
    let run = analyze(&counter_request(
        &ws,
        body,
        json!([{"claim": "ReachThree", "temporal": limited.clone()},
            {"claim": "BackToZero", "temporal": limited}]),
    ));
    let witnessed = run.item(0);
    assert_eq!(label(&witnessed), "inconclusive", "{witnessed}");
    assert!(
        witnessed["record"]
            .to_string()
            .contains("well-definedness-unchecked"),
        "{witnessed}"
    );
    let stopped = run.item(1);
    assert_eq!(label(&stopped), "incomplete", "{stopped}");
    assert_eq!(
        stopped["record"]["cause"]["limit"], "max_states",
        "{stopped}"
    );
}

/// The first expansion admits `0 -> 1`. In the second expansion the post
/// admits the whole four-value frame, which cannot fit three charges.
#[trace("TC-1581", "FR-621-AC-47")]
#[test]
fn qsl5004_native_incomplete_items_report_their_exploration() {
    use crate::analyze_cli_support::{native_with_search_checkpoint, Fr290};
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::model::take_expansion_counts;

    let ws = Workspace::new("candidate-stop-exploration");
    let body =
        "post VisitOne using v on M::Counter::inc { pre(self.value) = 0 implies self.value = 1 }\n\
        always possible Back using v over (c: M::Counter) { c.value = 0 }\n\
        always possible End using v over (c: M::Counter) { c.value = 3 }\n";
    let limit = json!({"limits": {"max_candidates": 3}});
    let request = request_over(
        &ws,
        &unit_text(body),
        &document(false),
        &[counter_snapshot(&[("a", 0)])],
        json!({"items": [{"claim": "Back", "temporal": limit}, {"claim": "End", "temporal": limit}]}),
    );
    let counts = |item: &Value, index: u64, name: &str| {
        assert_eq!(item["request_index"], index, "{item}");
        assert_eq!(item["claim_name"], name, "{item}");
        assert_eq!(label(item), "incomplete", "{item}");
        assert_eq!(item["exploration"]["states"], "2", "{item}");
        assert_eq!(item["exploration"]["transitions"], "1", "{item}");
    };
    let candidate_stop = |item: &Value| {
        let cause = &item["record"]["cause"];
        assert_eq!(cause["kind"], "limit-reached", "{item}");
        assert_eq!(cause["limit"], "max_candidates", "{item}");
        assert_eq!(cause["setting"], "expansion.max_candidates", "{item}");
        assert_eq!(cause["value"], 3, "{item}");
    };

    let _ = take_expansion_counts();
    let limited = analyze(&request);
    let shared = take_expansion_counts();
    assert!(
        shared.engine_read > 0,
        "the claims share the first expansion: {shared:?}"
    );
    for (index, name) in ["Back", "End"].into_iter().enumerate() {
        let item = limited.item(index);
        counts(&item, index as u64, name);
        candidate_stop(&item);
    }

    let checkpoints = std::cell::Cell::new(0);
    let cancelled = native_with_search_checkpoint(
        &ws,
        &request,
        None,
        None,
        &Cancel::new(),
        &mut Fr290,
        &|index| {
            if index.get() != 1 {
                return None;
            }
            let seen = checkpoints.get();
            checkpoints.set(seen + 1);
            (seen == 1).then_some(CancelCause::Deadline)
        },
    );
    assert_eq!(
        checkpoints.get(),
        2,
        "sampled before and after the real engine run"
    );
    let first = &cancelled["items"][0];
    counts(first, 0, "Back");
    candidate_stop(first);
    let item = &cancelled["items"][1];
    counts(item, 1, "End");
    assert_eq!(item["record"]["cause"]["kind"], "cancelled", "{item}");
    assert_eq!(item["record"]["cause"]["source"], "deadline", "{item}");

    let interrupted = cancel_during_second_expansion(&request);
    let first = interrupted.item(0);
    counts(&first, 0, "Back");
    assert_eq!(first["record"]["cause"]["kind"], "cancelled", "{first}");
    assert_eq!(first["record"]["cause"]["source"], "deadline", "{first}");
    let skipped = interrupted.item(1);
    assert_eq!(skipped["request_index"], 1, "{skipped}");
    assert_eq!(skipped["claim_name"], "End", "{skipped}");
    assert_eq!(label(&skipped), "incomplete", "{skipped}");
    assert_eq!(skipped["record"]["cause"]["kind"], "cancelled", "{skipped}");
    assert_eq!(
        skipped["record"]["cause"]["source"], "deadline",
        "{skipped}"
    );
    assert!(skipped.get("exploration").is_none(), "{skipped}");
}

/// The first model expansion admits `0 -> 1`. Neither safety formula has
/// a bad prefix there, so each product admits the same one edge before
/// the second model expansion stops.
#[trace("TC-1581", "FR-621-AC-47")]
#[test]
fn qsl5055_native_temporal_items_retain_partial_product_counts() {
    use fsl_eval::simulation::model::take_expansion_counts;

    let ws = Workspace::new("temporal-candidate-stop-exploration");
    let body = format!(
        "post VisitOne using v on M::Counter::inc {{ pre(self.value) = 0 implies self.value = 1 }}\n{}{}",
        bounded(),
        below_three(),
    );
    let limit = json!({"limits": {"max_candidates": 3}});
    let request = request_over(
        &ws,
        &unit_text(&body),
        &document(false),
        &[counter_snapshot(&[("a", 0)])],
        json!({"items": [{"claim": "Bounded", "temporal": limit}, {"claim": "BelowThree", "temporal": limit}]}),
    );
    let counts = |item: &Value| {
        assert_eq!(item["record"]["backend"], "en-1", "{item}");
        assert_eq!(label(item), "incomplete", "{item}");
        assert_eq!(item["exploration"]["states"], "2", "{item}");
        assert_eq!(item["exploration"]["transitions"], "1", "{item}");
    };

    let _ = take_expansion_counts();
    let limited = analyze(&request);
    let shared = take_expansion_counts();
    assert!(
        shared.engine_read > 0,
        "the temporal items share the first expansion: {shared:?}"
    );
    for (index, name) in ["Bounded", "BelowThree"].into_iter().enumerate() {
        let item = limited.item(index);
        assert_eq!(item["request_index"], index as u64, "{item}");
        assert_eq!(item["claim_name"], name, "{item}");
        counts(&item);
        let cause = &item["record"]["cause"];
        assert_eq!(cause["kind"], "limit-reached", "{item}");
        assert_eq!(cause["limit"], "max_candidates", "{item}");
        assert_eq!(cause["setting"], "expansion.max_candidates", "{item}");
        assert_eq!(cause["value"], 3, "{item}");
    }

    let interrupted = cancel_during_second_expansion(&request);
    let first = interrupted.item(0);
    counts(&first);
    let skipped = interrupted.item(1);
    assert!(skipped.get("exploration").is_none(), "{skipped}");
    for (index, (item, name)) in [(&first, "Bounded"), (&skipped, "BelowThree")]
        .into_iter()
        .enumerate()
    {
        assert_eq!(item["request_index"], index as u64, "{item}");
        assert_eq!(item["claim_name"], name, "{item}");
        assert_eq!(label(item), "incomplete", "{item}");
        assert_eq!(item["record"]["cause"]["kind"], "cancelled", "{item}");
        assert_eq!(item["record"]["cause"]["source"], "deadline", "{item}");
    }
}

/// Trip the real verdict token on the first poll after the engine begins
/// to generate the second state's expansion. The first expansion has
/// already placed its successor and edge in the graph.
fn cancel_during_second_expansion(path: &std::path::Path) -> crate::analyze_cli_support::Run {
    use crate::analyze_cli_support::{Fr290, Run};
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::model::take_expansion_counts;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Arc, OnceLock};

    let owner = Arc::new(OnceLock::<Cancel>::new());
    let observer = Arc::downgrade(&owner);
    let generated = AtomicU64::new(0);
    let _ = take_expansion_counts();
    let cancel = Cancel::observing(move || {
        let count = take_expansion_counts().engine_generated;
        if count != 0 && generated.fetch_add(count, Ordering::Relaxed) + count >= 2 {
            let owner = observer.upgrade().expect("the command owns its token");
            owner
                .get()
                .expect("installed command token")
                .cancel(CancelCause::Deadline);
        }
    });
    owner
        .set(cancel.clone())
        .expect("set the observed command token once");
    let result = fsl_command::command::analyze_with_providers(
        path,
        &mut Fr290,
        Vec::new(),
        &fsl_analyze::provider::ProviderOptions::default(),
        &cancel,
    );
    assert_eq!(cancel.tripped(), Some(CancelCause::Deadline));
    Run::from_analyze_result(result)
}

/// FR-628-AC-4, AC-5: the evidence's instance key is the typed canonical
/// universe key, the undefined arm carries its locus, and a budget stop
/// settles by the claim's form.
#[trace("TC-2291", "FR-628-AC-4")]
#[trace("TC-2291", "FR-628-AC-5")]
#[test]
fn state_graph_evidence_keys_loci_and_budget_stops() {
    let body = "function r using v(x: Integer): Integer pure { 1 div x }\n\
                possible ReachThree using v over (c: M::Counter) { c.value = 3 }\n\
                possible Ratio using v over (c: M::Counter) { r(3 - c.value) = 1 }\n\
                always possible BackToZero using v over (c: M::Counter) { c.value = 0 }\n";
    let ws = Workspace::new("rulings-evidence");
    let run = analyze(&kernel_package_request(
        &ws,
        body,
        json!([{"claim": "ReachThree"}, {"claim": "Ratio"}]),
    ));
    let proved = run.item(0);
    assert_eq!(label(&proved), "proved", "{proved}");
    let instance = find(&proved, "instance").expect("the evidence names its instance");
    assert_eq!(instance["type"], "instance", "{instance}");
    assert_eq!(instance["parameter"], "c", "{instance}");
    assert!(
        instance["key"].get("type").is_some(),
        "the key is in typed canonical form: {instance}"
    );
    let undefined = run.item(1);
    assert_eq!(label(&undefined), "refuted", "{undefined}");
    let place = find(&undefined, "where").expect("the undefined arm's where");
    for member in ["position", "state_key", "locus"] {
        assert!(place.get(member).is_some(), "{member}: {place}");
    }
    assert_eq!(place["predicate"], "P", "{place}");

    let ws = Workspace::new("rulings-budget");
    let limited = json!({"limits": {"max_states": 2}});
    let run = analyze(&kernel_package_request(
        &ws,
        body,
        json!([{"claim": "ReachThree", "temporal": limited.clone()},
            {"claim": "BackToZero", "temporal": limited}]),
    ));
    let witnessed = run.item(0);
    assert_eq!(label(&witnessed), "inconclusive", "{witnessed}");
    assert!(
        witnessed["record"]
            .to_string()
            .contains("well-definedness-unchecked"),
        "{witnessed}"
    );
    let stopped = run.item(1);
    assert_eq!(label(&stopped), "incomplete", "{stopped}");
    assert_eq!(
        stopped["record"]["cause"]["limit"], "max_states",
        "{stopped}"
    );
}

/// The Counter document with every operation framed to its receiver
/// (`modifies_receiver`): a step leaves every other counter's value as it was.
pub(super) fn receiver_framed_document() -> Vec<u8> {
    fn frame(value: &mut Value) -> usize {
        match value {
            Value::Object(members) => {
                let mut framed = 0;
                if let Some(Value::Object(frame)) = members.get_mut("frame") {
                    if let Some(modifies) = frame.remove("modifies") {
                        frame.insert("modifies_receiver".to_owned(), modifies);
                        frame.insert("modifies".to_owned(), json!([]));
                        framed += 1;
                    }
                }
                framed + members.values_mut().map(frame).sum::<usize>()
            }
            Value::Array(items) => items.iter_mut().map(frame).sum(),
            _ => 0,
        }
    }
    let mut document: Value = serde_json::from_slice(&document(false)).expect("document JSON");
    assert!(frame(&mut document) > 0, "the document frames an operation");
    document.to_string().into_bytes()
}

/// [`counters_request`] over a document with the given operation frames.
fn counters_request_over(
    ws: &Workspace,
    document: &[u8],
    objects: &[(&str, i64)],
    body: &str,
    items: Value,
) -> std::path::PathBuf {
    request_over(
        ws,
        &unit_text(&format!("{CONTRACT}{body}")),
        document,
        &[counter_snapshot(objects)],
        json!({"items": items}),
    )
}

const AT_LEAST_ONE: &str =
    "temporal AtLeastOne using t0 over (c: M::Counter) clock \"model-steps\" \
                            on origin { always holds(c.value >= 1) }\n";

/// FR-621-AC-9 (FR-125): over the receiver-framed Counter, `a` at 1 is proved,
/// so `b` is the first refuted instance in key order; and a refuted
/// state-graph item names its claim as the replay target.
#[trace("TC-2292", "FR-621-AC-9")]
#[test]
fn several_instances_report_the_first_refuted_and_state_graph_replay_names_the_claim() {
    let ws = Workspace::new("rulings-instances");
    let path = counters_request_over(
        &ws,
        &receiver_framed_document(),
        &[("a", 1), ("b", 0), ("d", 0)],
        AT_LEAST_ONE,
        json!([{"claim": "AtLeastOne"}]),
    );
    let first = analyze(&path);
    let refuted = first.item(0);
    assert_eq!(label(&refuted), "refuted", "{refuted}");
    assert!(
        refuted["counterexample"]["over_binding"]
            .to_string()
            // FSpec FR-181: the UTF-8 byte of the object identity "b".
            .contains("\"62\""),
        "{refuted}"
    );
    assert_eq!(first.item(0), analyze(&path).item(0));

    let ws = Workspace::new("rulings-replay-target");
    let run = analyze(&counter_request(
        &ws,
        "always possible BackToZero using v over (c: M::Counter) { c.value = 0 }\n",
        json!([{"claim": "BackToZero"}]),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert!(
        item["replay"]["target"]["state_clause"]
            .as_str()
            .is_some_and(|name| name.ends_with("BackToZero")),
        "{item}"
    );
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

/// FR-125 (FSpec FR-361-AC-10): over the unframed Counter, whose operations may
/// modify any counter's value, `a` at 1 is refuted too, after one step: an `inc`
/// of `b` can leave `a` at 0. `a` is first in key order, so it is reported,
/// with its own one-step counterexample, over `b`'s shorter one (`b` is refuted
/// at position 0).
#[trace("TC-520", "FR-125-AC-16")]
#[trace("FSpec-TC-290", "FSpec-FR-361-AC-10")]
#[test]
fn an_instance_refuted_only_after_a_step_is_reported_first_in_key_order() {
    let ws = Workspace::new("rulings-instances-unframed");
    let path = counters_request_over(
        &ws,
        &document(false),
        &[("a", 1), ("b", 0), ("d", 0)],
        AT_LEAST_ONE,
        json!([{"claim": "AtLeastOne"}]),
    );
    let refuted = analyze(&path).item(0);
    assert_eq!(label(&refuted), "refuted", "{refuted}");
    let found = &refuted["counterexample"];
    // FSpec FR-181: `identity` is hex of the object identity's UTF-8 bytes.
    assert_eq!(found["over_binding"]["identity"], "61", "{refuted}");
    assert_eq!(
        found["prefix"].as_array().map(Vec::len),
        Some(1),
        "{refuted}"
    );
    assert_eq!(
        found["prefix"][0]["transition"]["receiver"]["identity"], "62",
        "{refuted}"
    );
}

/// FR-634-AC-4, AC-5: enumeration reports one trace per discovery-tree
/// leaf and counts choice points; sampling reports one trace per sample.
#[trace("TC-2293", "FR-634-AC-4")]
#[trace("TC-2293", "FR-634-AC-5")]
#[test]
fn simulation_reports_discovery_tree_traces_and_choice_points() {
    let ws = Workspace::new("rulings-simulation");
    let run = analyze(&staying_counter_request(
        &ws,
        "",
        json!([{"kind": "simulation", "simulation": {"mode": "enumerate"}},
            {"kind": "simulation", "simulation": {"mode": "sample", "seed": 5, "samples": 3}}]),
    ));
    let enumerated = run.item(0);
    assert_eq!(enumerated["category"], "success", "{enumerated}");
    assert_eq!(enumerated["coverage"]["states"], "4", "{enumerated}");
    assert_eq!(enumerated["coverage"]["transitions"], "4", "{enumerated}");
    assert_eq!(enumerated["coverage"]["choices"], "1", "{enumerated}");
    assert_eq!(
        enumerated["traces"].as_array().map(Vec::len),
        Some(1),
        "{enumerated}"
    );
    let sampled = run.item(1);
    assert_eq!(
        sampled["traces"].as_array().map(Vec::len),
        Some(3),
        "{sampled}"
    );
    assert_eq!(decimal(&sampled["seed"]), "5", "{sampled}");
    // Coverage counts exactly what the three sampled traces visited.
    let traces = sampled["traces"].as_array().expect("traces");
    let mut states = std::collections::BTreeSet::new();
    let mut steps = std::collections::BTreeSet::new();
    for trace in traces {
        let visited = trace["states"].as_array().expect("trace states");
        for state in visited {
            states.insert(state.to_string());
        }
        for pair in visited.windows(2) {
            steps.insert(format!("{}->{}", pair[0], pair[1]));
        }
    }
    assert_eq!(
        sampled["coverage"]["states"],
        states.len().to_string(),
        "{sampled}"
    );
    assert_eq!(
        sampled["coverage"]["transitions"],
        steps.len().to_string(),
        "{sampled}"
    );
}

/// FR-635-AC-4: a process provider whose manifest advertises
/// `value-validity` only in the `bounded` mode is refused at registration
/// naming its `BackendId`, so the run it would join lists only what did
/// register; a production layering snapshot (FR-489) built in the same
/// process as an `analyze_with_providers` run holds exactly the linked
/// descriptors and not the process provider.
#[trace("TC-2294", "FR-635-AC-4")]
#[test]
fn a_misadvertising_plugin_is_refused_and_never_joins_the_layering_snapshot() {
    use filament_checked::model::capability::Capability;
    const BOUNDED_ONLY: &str = "fsl.test-plugin-bounded";
    let descriptor = fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(BOUNDED_ONLY)),
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        vec![(
            Some(capability_wire(Capability::ValueValidity)),
            Some(fsl_route::Mode::Bounded.to_wire()),
        )],
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the descriptor converts");
    let Err(refused) = fsl_analyze::analyze::Engine::external(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
        Box::new(crate::analyze_family_cli::AnsweringProvider(
            fsl_analyze::provider::ProviderVerdict::Proved,
        )),
    ) else {
        panic!("a bounded-only value-validity provider is refused");
    };
    assert_eq!(refused.backend.as_str(), BOUNDED_ONLY);

    let ws = Workspace::new("rulings-plugin");
    let run = crate::analyze_cli_support::analyze_with_providers(
        &counter_request(&ws, &bounded(), json!([{"claim": "Bounded"}])),
        vec![crate::analyze_family_cli::process_provider(
            crate::analyze_family_cli::PROCESS_PROVIDER,
            fsl_analyze::provider::ProviderVerdict::Proved,
        )],
    );
    let registry: Vec<String> = run.document()["registry"]
        .as_array()
        .expect("registry")
        .iter()
        .map(|entry| decimal(&entry["backend"]))
        .collect();
    assert!(
        registry.iter().any(|backend| backend == "en-1"),
        "{registry:?}"
    );
    assert!(
        registry
            .iter()
            .any(|backend| backend == crate::analyze_family_cli::PROCESS_PROVIDER),
        "{registry:?}"
    );
    assert!(
        registry.iter().all(|backend| backend != BOUNDED_ONLY),
        "{registry:?}"
    );
    // The layering snapshot built after that run: the linked set alone.
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the layer-A engines register");
    assert!(engines.registrations().all(|descriptor| {
        descriptor.origin() == fsl_route::ProviderOrigin::Linked
            && descriptor.id().as_str() != crate::analyze_family_cli::PROCESS_PROVIDER
    }));
}

/// FR-621-AC-10: `backend` is present exactly when a result entry settles
/// the record.
#[trace("TC-2296", "FR-621-AC-10")]
#[test]
fn a_record_names_its_backend_exactly_when_a_result_settles_it() {
    let ws = Workspace::new("rulings-backend");
    let body = format!("{}{}", bounded(), below_three());
    let run = analyze(&counter_request(
        &ws,
        &body,
        json!([{"claim": "Bounded"}, {"claim": "BelowThree"}, {"claim": "Missing"}]),
    ));
    for index in [0, 1] {
        let record = &run.item(index)["record"];
        assert_eq!(record["settled_by"], "result", "{record}");
        assert_eq!(record["backend"], "en-1", "{record}");
    }
    let record = &run.item(2)["record"];
    assert_eq!(record["settled_by"], "disposition", "{record}");
    assert!(record.get("backend").is_none(), "{record}");
}

/// FR-967-AC-1: an option EN-1's manifest does not publish settles that
/// item `invalid-request` `invalid_capability`/`unknown-option`, naming the
/// least unpublished name, and leaves the other item as it is alone.
#[trace("TC-2724", "FR-967-AC-1")]
#[test]
fn an_unpublished_option_settles_unknown_option() {
    let ws = Workspace::new("rulings-unknown-option");
    let run = analyze(&counter_request(
        &ws,
        &bounded(),
        json!([
            {"claim": "Bounded", "backend": "en-1", "options": {"zeta": "1", "alpha": "2"}},
            {"claim": "Bounded", "backend": "en-1"},
        ]),
    ));
    let refused = run.item(0);
    let text = refused.to_string();
    for needle in ["invalid_capability", "unknown-option"] {
        assert!(text.contains(needle), "{needle}: {refused}");
    }
    // An `invalid-request` disposition record carries no `result` and is
    // settled by the disposition (FR-621, FSpec FR-331); its item exits 20.
    assert!(refused["record"].get("result").is_none(), "{refused}");
    assert_eq!(refused["record"]["settled_by"], "disposition", "{refused}");
    assert_eq!(refused["category"], "refusal", "{refused}");
    assert_eq!(run.exit, 20, "{refused}");
    assert!(!text.contains("invalid_runtime_input"), "{refused}");
    assert_eq!(find(&refused, "option"), Some(&json!("alpha")), "{refused}");
    assert_eq!(
        find(&refused, "backend").map(decimal).as_deref(),
        Some("en-1"),
        "{refused}"
    );
    let ws_alone = Workspace::new("rulings-unknown-option-alone");
    let alone = analyze(&counter_request(
        &ws_alone,
        &bounded(),
        json!([{"claim": "Bounded", "backend": "en-1"}]),
    ));
    assert_eq!(run.item(1)["record"], alone.item(0)["record"]);
}

/// FR-967-AC-2, its first half: an unregistered named backend settles
/// `unknown-backend` and its options are not checked. The published-option
/// half needs the workspace test plugin publishing `depth`, which the coder
/// adds.
#[trace("TC-2724", "FR-967-AC-2")]
#[test]
fn an_unknown_backend_wins_and_a_published_option_reaches_the_provider() {
    let ws = Workspace::new("rulings-unknown-backend-option");
    let run = analyze(&counter_request(
        &ws,
        &bounded(),
        json!([{"claim": "Bounded", "backend": "fsl.absent", "options": {"k": "v"}}]),
    ));
    let text = run.item(0).to_string();
    assert!(text.contains("unknown-backend"), "{text}");
    assert!(!text.contains("unknown-option"), "{text}");
}

/// An undefined guard and an undefined `terminal when` predicate of the
/// subject refute a state-graph item over a checked package, which replays
/// their evidence from the same package bytes.
#[trace("TC-612", "FR-170-AC-7")]
#[test]
fn a_package_state_graph_item_refutes_on_an_undefined_subject_expression() {
    for (name, expression) in [
        (
            "guard",
            "pre Guard using v on M::Counter::inc { r(2 - self.value) >= 0 }\n",
        ),
        (
            "terminal",
            "terminal Done using v on M when { r(3 - self.value) = 1 };\n",
        ),
    ] {
        let body = format!(
            "function r using v(x: Integer): Integer pure {{ 1 div x }}\n{expression}\
             possible ReachThree using v over (c: M::Counter) {{ c.value = 3 }}\n"
        );
        let ws = Workspace::new(&format!("rulings-undefined-{name}"));
        let run = analyze(&kernel_package_request(
            &ws,
            &body,
            json!([{"claim": "ReachThree"}]),
        ));
        let item = run.item(0);
        assert_eq!(label(&item), "refuted", "{name}: {item}");
        let place = find(&item, "where").expect("the undefined arm's where");
        assert!(place.get("predicate").is_none(), "{name}: {place}");
        assert_eq!(
            place.get("transition").is_some(),
            name == "guard",
            "{name}: {place}"
        );
    }
}
