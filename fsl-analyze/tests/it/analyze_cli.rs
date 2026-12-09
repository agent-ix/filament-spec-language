// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-624 to FR-636 (TC-1584 to TC-1596): one `fsl analyze` per engine family
//! settles to the documented FR-621 item, and every refusal and every unrouted
//! request exits with a named outcome document. Driven through the in-process
//! command adapter (`fsl_command::command::run`), the library half of the
//! driver's `analyze` verb; the driver's own rendering of unrouted verbs and
//! text mode is tested in the driver repository.

use crate::fill::CellStarts as _;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, below_three, bounded, clause, counter_request, decoded_state, label, litmus_request,
    order_protocol, Workspace,
};

const DONE: &str = "terminal Done using v on M when { self.value = 3 };\n";

/// FR-624-AC-1: a malformed document is a named refusal.
#[trace("TC-1584", "FR-624-AC-1")]
#[test]
#[trace("FR-621-AC-38")]
fn a_malformed_request_is_a_named_refusal() {
    let ws = Workspace::new("cli-malformed");
    let path = ws.write(
        "analyze.json",
        b"{\"format\": \"native-analyze/1\", \"request\": 7}",
    );
    let run = analyze(&path);
    assert_eq!(run.exit, 20);
    let document = run.document();
    assert_eq!(document["operation"], "analyze");
    assert_eq!(document["category"], "refusal");
    assert_eq!(document["items"], json!([]));
    assert_eq!(document["diagnostics"][0]["code"], "invalid-request");
    let decoded = fsl_replay::read_outcome_document(&serde_json::to_vec(&document).unwrap())
        .expect("itemless native request refusal remains admissible");
    assert!(decoded.items().is_empty());
}

/// FR-624-AC-2: a checker refusal of the program refuses the request at the
/// checker stage, which FR-286 spells `S3`; FR-624-AC-2 still says `check`, a
/// wording conflict tracked as QSL-2288.
#[trace("TC-1584", "FR-624-AC-2")]
#[test]
fn a_refused_program_refuses_at_its_stage() {
    let ws = Workspace::new("cli-check-refusal");
    let path = counter_request(
        &ws,
        "function Bad using v(): Boolean pure { 1 }\n",
        json!([]),
    );
    let run = analyze(&path);
    assert_eq!(run.exit, 20);
    // FR-286 spells the checker stage `S3` in `last_stage` (FR-286-AC-6).
    assert_eq!(run.document()["last_stage"], "S3");
    assert_eq!(run.document()["diagnostics"][0]["code"], "ill_typed");
    assert_eq!(run.document()["items"], json!([]));
}

/// FR-624-AC-1, FSpec FR-522-AC-2: `analyze` is routed through the command
/// adapter. A well-formed request is never answered with the
/// `operation-not-routed` refusal or an empty document; it writes an
/// `analyze` document with one item per requested item.
#[trace("TC-1584", "FR-624-AC-1")]
#[trace("TC-1082", "FSpec-FR-522-AC-2")]
#[test]
fn analyze_is_routed_and_never_refused_as_not_routed() {
    let ws = Workspace::new("cli-routed");
    let run = analyze(&counter_request(
        &ws,
        &bounded(),
        json!([{"claim": "Bounded"}]),
    ));
    assert!(!run.stdout.is_empty(), "the outcome is never empty");
    let document = run.document();
    assert_ne!(document["diagnostics"][0]["cause"], "operation-not-routed");
    assert_ne!(
        document["diagnostics"][0]["code"], "invalid-request",
        "{document}"
    );
    assert_eq!(document["operation"], "analyze");
    assert_eq!(
        document["items"].as_array().map(Vec::len),
        Some(1),
        "{document}"
    );
}

/// FR-625-AC-1, AC-2: one accepting and one refuted explicit-state item.
#[trace("TC-1585", "FR-625-AC-1")]
#[trace("TC-1585", "FR-625-AC-2")]
#[test]
#[ignore = "QSL-4360: migrate explicit-state outcome fixture to the current recording wire contract"]
#[trace("FR-621-AC-37", "FR-621-AC-38")]
#[trace("FSpec-FR-181-AC-21")]
fn explicit_state_items_prove_and_refute() {
    let ws = Workspace::new("cli-mc");
    let body = format!("{}{}", bounded(), below_three());
    let run = analyze(&counter_request(
        &ws,
        &body,
        json!([{"claim": "Bounded"}, {"claim": "BelowThree"}]),
    ));
    assert_eq!(label(&run.item(0)), "proved");
    assert_eq!(run.item(0)["record"]["basis"]["type"], "exhaustive");
    assert_eq!(label(&run.item(1)), "refuted");
    assert_eq!(run.item(1)["replay"]["reproduced"], true);
    let counterexample = &run.item(1)["counterexample"];
    let effective_type = json!({"owner_effective_type":null,"original":{
        "package":"test/counter","node":"ix://test/counter/Counter"}});
    assert_eq!(
        counterexample["over_binding"]["object_type"],
        effective_type
    );
    let prefix = counterexample["prefix"]
        .as_array()
        .expect("the refuting trace");
    assert_eq!(prefix.len(), 3);
    for step in prefix {
        assert_eq!(
            step["transition"]["receiver"]["object_type"],
            effective_type
        );
    }
    assert_eq!(run.exit, 10);
    for index in 0..2 {
        let item = run.item(index);
        assert!(item["record"].get("accounting").is_none(), "{item}");
        assert!(item["record"].get("record").is_none(), "{item}");
        let accounting = &item["accounting"];
        assert_eq!(accounting["request_index"], index);
        assert_eq!(accounting["settled_by"], "result");
        assert_eq!(accounting["method"], "exploration");
        assert_eq!(accounting["limits"]["max_states"], 10_000_000);
        assert_eq!(accounting["limits"]["max_transitions"], 100_000_000);
        assert_eq!(accounting["limits"]["max_automaton_states"], 1_048_576);
        assert_eq!(accounting["limits"]["max_candidates"], 1_000_000);
        assert_eq!(accounting["tool"]["name"], "fsl-analyze");
        assert_eq!(accounting["tool"]["version"], env!("CARGO_PKG_VERSION"));
        for absent in [
            "seed",
            "witness_samples",
            "reached",
            "load_buffering_diagnostics",
            "work_units",
        ] {
            assert!(accounting.get(absent).is_none(), "{absent}: {item}");
        }
    }
    let document = run.document();
    let read =
        fsl_replay::read_outcome_document(&serde_json::to_vec(&document).expect("wire bytes"))
            .expect("schema and typed accounting read");
    assert_eq!(
        read.accounting(1)
            .expect("second accounting")
            .request_index(),
        1
    );
    let core = serde_json::to_string(&document["items"][0]["accounting"]).unwrap();
    let duplicate = core.replacen(
        "\"request_index\":0",
        "\"request_index\":0,\"request_index\":0",
        1,
    );
    assert_ne!(core, duplicate);
    let wire = serde_json::to_string(&document)
        .unwrap()
        .replacen(&core, &duplicate, 1);
    assert!(
        matches!(
            fsl_replay::read_outcome_document(wire.as_bytes()),
            Err(fsl_replay::OutcomeReadError::Canonical(_))
        ),
        "reject duplicate core member before Value dispatch"
    );
    for bad in [
        json!({"request_index":1,"settled_by":"result"}),
        json!({"request_index":0,"settled_by":"disposition","method":"exploration"}),
        json!({"request_index":0,"settled_by":"result","unknown":1}),
        json!({"request_index":0,"settled_by":"result","limits":{}}),
        json!({"request_index":0,"settled_by":"result","max_depth":null}),
        json!({"request_index":0,"settled_by":"result","seed":"18446744073709551616"}),
        json!({"request_index":0,"settled_by":"result","seed":7}),
        json!({"request_index":0,"settled_by":"result","load_buffering_diagnostics":null}),
    ] {
        let mut invalid = document.clone();
        invalid["items"][0]["accounting"] = bad;
        assert!(
            fsl_replay::read_outcome_document(
                &serde_json::to_vec(&invalid).expect("malformed wire")
            )
            .is_err(),
            "{invalid}"
        );
    }
    for removed in ["accounting", "record"] {
        let mut invalid = document.clone();
        invalid["items"][0]
            .as_object_mut()
            .expect("item")
            .remove(removed);
        assert!(
            fsl_replay::read_outcome_document(
                &serde_json::to_vec(&invalid).expect("malformed wire")
            )
            .is_err(),
            "{removed}: {invalid}"
        );
    }
}

/// FR-625-AC-4: an invariant state clause is an explicit-state item.
#[trace("TC-1585", "FR-625-AC-4")]
#[test]
fn invariant_items_prove_and_refute() {
    let ws = Workspace::new("cli-invariant");
    let body = "invariant AtMostThree using v on M::Counter at current { self.value <= 3 }\n\
                invariant AtMostTwo using v on M::Counter at current { self.value <= 2 }\n";
    let run = analyze(&counter_request(
        &ws,
        body,
        json!([{"claim": "AtMostThree"}, {"claim": "AtMostTwo"},
            {"claim": "AtMostThree", "kind": "temporal-satisfaction"}]),
    ));
    // An invariant keeps its `state-model` family's one kind; over the
    // request's model subject the tie-break routes it to EN-1, never to the
    // contract checker (FR-489).
    assert_eq!(run.item(0)["request"]["kind"], "operation-contract");
    assert_eq!(run.item(0)["record"]["backend"], "en-1");
    assert_eq!(label(&run.item(0)), "proved");
    assert_eq!(run.item(0)["record"]["basis"]["type"], "exhaustive");
    assert_eq!(label(&run.item(1)), "refuted");
    assert_eq!(run.item(1)["record"]["backend"], "en-1");
    let refused = run.item(2);
    assert_eq!(
        refused["record"]["diagnostic"]["cause"],
        "inapplicable-kind"
    );
    assert_eq!(
        refused["record"]["diagnostic"]["detail"]["family"], "state-model",
        "{refused}"
    );
}

/// FR-626-AC-1, AC-2: deadlock freedom respects intended terminal states.
#[trace("TC-1586", "FR-626-AC-1")]
#[trace("TC-1586", "FR-626-AC-2")]
#[test]
fn deadlock_freedom_respects_terminal_states() {
    let item = json!([{"claim": "M", "temporal": {"item_kind": "deadlock-freedom"}}]);
    let ws = Workspace::new("cli-deadlock");
    let run = analyze(&counter_request(&ws, "", item.clone()));
    assert_eq!(label(&run.item(0)), "refuted");
    let ws = Workspace::new("cli-deadlock-terminal");
    let run = analyze(&counter_request(&ws, DONE, item));
    assert_eq!(label(&run.item(0)), "proved");
}

/// FR-626-AC-3: time-lock freedom over an untimed subject is inapplicable.
#[trace("TC-1586", "FR-626-AC-3")]
#[test]
fn time_lock_freedom_over_an_untimed_subject_is_inapplicable() {
    let ws = Workspace::new("cli-time-lock");
    let run = analyze(&counter_request(
        &ws,
        "",
        json!([{"claim": "M", "temporal": {"item_kind": "time-lock-freedom"}}]),
    ));
    assert_eq!(
        run.item(0)["record"]["diagnostic"]["cause"],
        "inapplicable-kind"
    );
}

/// FR-627-AC-1: weak fairness proves a liveness item that fails without it.
#[trace("TC-1587", "FR-627-AC-1")]
#[test]
fn weak_fairness_decides_liveness() {
    let fair = clause(
        "Fair",
        "fair weak M::Counter::inc;",
        "eventually holds(c.value = 3)",
    );
    let unfair = clause("Unfair", "", "eventually holds(c.value = 3)");
    let ws = Workspace::new("cli-liveness");
    // Over the inc-only Counter the one behaviour reaches 3 and stutters only
    // at its terminal state (FR-125-AC-2), so `Unfair` holds there; the
    // staying Counter adds the `setTo(0)` self-loop at 0 that only fairness
    // on `inc` excludes.
    let run = analyze(&crate::analyze_cli_support::staying_counter_request(
        &ws,
        &format!("{fair}{unfair}"),
        json!([{"claim": "Fair"}, {"claim": "Unfair"}]),
    ));
    assert_eq!(label(&run.item(0)), "proved");
    assert_eq!(run.item(0)["record"]["certification"], "certified");
    let refuted = run.item(1);
    assert_eq!(label(&refuted), "refuted");
    let cycle = refuted["counterexample"]["loop"]
        .as_array()
        .expect("a lasso loop");
    assert!(!cycle.is_empty(), "{refuted}");
    // Every loop step is the `setTo(0)` self-loop taken at `value = 0`: its
    // FSpec FR-181 transition identity names `setTo`, and its post state
    // holds `value` 0 (`Stay` admits only `n = 0` there), so the cycle
    // never takes `inc`.
    for step in cycle {
        let transition = step["transition"].to_string();
        assert!(transition.contains("setTo"), "a setTo step: {step}");
        assert!(
            decoded_state(&step["post_state"])
                .to_string()
                .contains(r#""name":"value","value":{"type":"integer","value":"0"}"#),
            "at value = 0: {step}"
        );
    }
    let ws = Workspace::new("cli-liveness-inc-only");
    let run = analyze(&counter_request(&ws, &unfair, json!([{"claim": "Unfair"}])));
    assert_eq!(label(&run.item(0)), "proved");
}

/// FR-627-AC-4: a `finite-replay` item naming a temporal clause is
/// inapplicable to its `temporal-trace` family (FR-507).
#[trace("TC-1587", "FR-627-AC-4")]
#[test]
fn a_finite_replay_item_over_a_temporal_clause_is_inapplicable() {
    let strong = clause(
        "Strong",
        "fair strong M::Counter::inc;",
        "eventually holds(c.value = 3)",
    );
    let ws = Workspace::new("cli-fair-trace");
    let trace = json!({"format": "filament.protocol-trace/v1", "identity":
        {"authority": "test", "identity": "recorded"}, "steps": []});
    ws.write("recorded.json", trace.to_string().as_bytes());
    let mut request = crate::analyze_cli_support::request_members(Some(json!([
        {"claim": "Strong", "kind": "finite-replay",
         "trace": {"authority": "test", "identity": "recorded"}}
    ])));
    request["invocation"] = json!({"authority": "test", "identity": "inapplicable-finite-replay", "revision_namespace": "test", "revision": "1"});
    request["documents"]
        .as_array_mut()
        .expect("documents")
        .push(json!({"file": "recorded.json"}));
    let run = analyze(&crate::analyze_cli_support::counter_request_with(
        &ws, &strong, request,
    ));
    // `finite-replay` applies to protocol claims only (FR-507): a temporal
    // clause is evaluated over a supplied trace by the clause run, where
    // FR-132 settles the missing premise.
    assert_eq!(run.exit, 20);
    let item = run.item(0);
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "inapplicable-kind",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["family"], "temporal-trace",
        "{item}"
    );
}

/// FR-628-AC-1: a possible claim proves with a witness and refutes.
#[trace("TC-1588", "FR-628-AC-1")]
#[test]
fn possible_claims_prove_and_refute() {
    // A target outside `Int[0, 3]` refuses at check (FR-104), so the
    // unreachable target is `value = 0` from a counter started at 1.
    let body = "possible ReachThree using v over (c: M::Counter) { c.value = 3 }\n\
                possible ReachZero using v over (c: M::Counter) { c.value = 0 }\n";
    let ws = Workspace::new("cli-state-graph");
    let run = analyze(&counter_request(
        &ws,
        body,
        json!([{"claim": "ReachThree"}]),
    ));
    assert_eq!(label(&run.item(0)), "proved");
    let ws = Workspace::new("cli-state-graph-from-one");
    let run = analyze(&crate::analyze_cli_support::request_over(
        &ws,
        &crate::counter::unit_text(&format!("{}{body}", crate::counter::CONTRACT)),
        &crate::counter::document(false),
        &[crate::analyze_cli_support::counter_snapshot(&[("a", 1)])],
        json!({"items": [{"claim": "ReachZero"}]}),
    ));
    assert_eq!(label(&run.item(0)), "refuted");
}

/// FR-629-AC-4: a liveness item over a release/acquire parallel always has
/// a terminal record, with a catalog code when it is not decided.
#[trace("TC-1589", "FR-629-AC-4")]
#[test]
fn liveness_over_a_ra_parallel_is_settled_by_name() {
    let body = crate::litmus::sb_unit(&crate::litmus::sb_run("memory ra", "release", "acquire"))
        + "temporal Live using t0 over (k: M::Core) clock \"model-steps\" on origin \
           { eventually holds(k.r1 = 0) }\n";
    let ws = Workspace::new("cli-ra-liveness");
    let run = analyze(&litmus_request(
        &ws,
        &body,
        json!({"items": [{"claim": "Live"}]}),
    ));
    let item = run.item(0);
    let result = label(&item);
    if !matches!(result, "proved" | "refuted") {
        assert!(item["record"]["diagnostic"]["code"].is_string(), "{item}");
    }
}

/// FR-629-AC-1 through FR-1033: the store-buffering claim holds under SC and
/// fails under TSO, the protocol subject named by `subject.protocol` and the
/// model by the request's `memory`.
#[trace("TC-1589", "FR-629-AC-1")]
#[test]
fn store_buffering_separates_sc_and_tso() {
    let binding = json!({"type": "model-binding", "selection": "test/litmus"});
    let subject = json!({"protocol": {"protocol": "SB",
        "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
        "roles": {"w": binding, "c": binding}}});
    for (model, expected) in [("sc", "proved"), ("tso", "refuted")] {
        let body = crate::litmus::sb_unit(&crate::litmus::sb_run("", "release", "acquire"));
        let ws = Workspace::new(&format!("cli-sb-{model}"));
        let run = analyze(&litmus_request(
            &ws,
            &body,
            json!({"subject": subject, "memory": [{"parallel": "SB::Both", "model": model}],
                "items": [{"claim": "NoBothZero"}]}),
        ));
        assert_eq!(label(&run.item(0)), expected, "{model}: {}", run.document());
    }
}

/// FR-634-AC-1: enumerating the Counter subject reports coverage and traces.
#[trace("TC-1594", "FR-634-AC-1")]
#[test]
#[trace("FR-621-AC-38")]
fn simulation_enumerates_the_counter_subject() {
    let ws = Workspace::new("cli-simulation");
    let run = analyze(&counter_request(
        &ws,
        "",
        json!([{"kind": "simulation", "simulation": {"mode": "enumerate"}}]),
    ));
    let item = run.item(0);
    assert_eq!(item["category"], "success");
    assert_eq!(item["coverage"]["states"], "4");
    assert_eq!(item["coverage"]["transitions"], "3");
    assert_eq!(item["coverage"]["choices"], "0");
    assert_eq!(item["traces"].as_array().map(Vec::len), Some(1));
    assert_eq!(item["frontier"], json!([]));
    assert!(item.get("record").is_none());
    assert!(item.get("accounting").is_none());
    let document = run.document();
    let decoded = fsl_replay::read_outcome_document(&serde_json::to_vec(&document).unwrap())
        .expect("genuine simulation keeps its separate native item contract");
    assert!(decoded.accounting(0).is_none());
    for member in ["record", "accounting", "axes"] {
        let mut invalid = document.clone();
        invalid["items"][0][member] = json!({"request_index":0,"settled_by":"result"});
        assert!(
            fsl_replay::read_outcome_document(&serde_json::to_vec(&invalid).unwrap()).is_err(),
            "simulation forbids {member}"
        );
    }
}

/// FR-634-AC-8, FR-634-AC-9: a candidate bound of 1 stops the initial
/// state's expansion, so a sample and an enumeration each report the one
/// state they hold, `incomplete` naming the setting, with the findings of
/// that state kept.
#[trace("FR-634-AC-8", "FR-634-AC-9")]
#[test]
fn a_simulation_stopped_by_the_candidate_bound_is_incomplete() {
    const POSITIVE: &str =
        "invariant Positive using v on M::Counter at current { self.value >= 1 }\n";
    for mode in ["sample", "enumerate"] {
        let ws = Workspace::new(&format!("cli-simulation-candidates-{mode}"));
        let request = counter_request(
            &ws,
            POSITIVE,
            json!([{"kind": "simulation", "simulation": {"mode": mode}}]),
        );
        let run = crate::analyze_cli_support::analyze_under(
            &request,
            &[(fsl_foundation::Setting::ExpansionMaxCandidates, 1)],
        );
        let item = run.item(0);
        assert_eq!(run.exit, 22, "{item}");
        assert_eq!(item["category"], "incomplete", "{item}");
        assert_eq!(
            item["cause"],
            json!({"kind": "limit-reached", "limit": "max_candidates",
                "setting": "expansion.max_candidates", "value": 1}),
            "{item}"
        );
        assert_eq!(item["coverage"]["states"], "1", "{item}");
        assert_eq!(item["coverage"]["transitions"], "0", "{item}");
        assert_eq!(item["findings"].as_array().map(Vec::len), Some(1), "{item}");
        let frontier = item["frontier"].as_array().map(Vec::len);
        assert_eq!(frontier, Some(usize::from(mode == "enumerate")), "{item}");
    }
}

/// FR-634-AC-10: an expansion that runs out of an evaluation-meter counter
/// is `incomplete` naming that counter and its `accounting.*` setting, never
/// the candidate bound.
#[trace("FR-634-AC-10")]
#[test]
fn a_simulation_stopped_by_an_accounting_counter_names_it() {
    for mode in ["sample", "enumerate"] {
        let ws = Workspace::new(&format!("cli-simulation-meter-stop-{mode}"));
        let mut request = crate::analyze_cli_support::request_members(Some(
            json!([{"kind": "simulation", "simulation": {"mode": mode}}]),
        ));
        request["limits"] = json!({"accounting": {"integer_bits": 1}});
        let request = crate::analyze_cli_support::counter_request_with(&ws, "", request);
        let run = analyze(&request);
        let item = run.item(0);
        assert_eq!(item["category"], "incomplete", "{item}");
        assert_eq!(item["cause"]["limit"], "integer_bits", "{item}");
        assert_eq!(
            item["cause"]["setting"], "accounting.integer_bits",
            "{item}"
        );
        assert_eq!(item["cause"]["value"], 1, "{item}");
    }
}

/// FR-255-AC-25: `temporal.limits.max_states` on an item that reads no timed
/// model bounds its own engine, so the caller's `zone_check.*` setting is not
/// the same bound given twice.
#[trace("FR-255-AC-25")]
#[test]
fn an_untimed_item_limit_does_not_state_a_zone_setting() {
    let ws = Workspace::new("cli-untimed-zone-conflict");
    let request = counter_request(
        &ws,
        &bounded(),
        json!([{"claim": "Bounded", "temporal": {"limits": {"max_states": 100}}}]),
    );
    let run = crate::analyze_cli_support::analyze_under(
        &request,
        &[(fsl_foundation::Setting::ZoneCheckMaxSymbolicStates, 5)],
    );
    assert_eq!(run.exit, 0, "{}", run.document());
}

/// "Inputs" and "Refusals": every simulation bound is a positive
/// count, so `max_steps` 0 refuses the whole request `invalid-request`;
/// `seed` on an `enumerate` item refuses it naming the member; and a
/// `simulation` member on a claim item refuses it.
#[trace("TC-1594")]
#[test]
fn simulation_refuses_a_zero_bound_a_misplaced_seed_and_a_claim() {
    for (name, item, member) in [
        (
            "zero-steps",
            json!({"kind": "simulation", "simulation": {"mode": "sample", "seed": 1,
                "samples": 1, "max_steps": 0}}),
            "max_steps",
        ),
        (
            "enumerate-seed",
            json!({"kind": "simulation", "simulation": {"mode": "enumerate", "seed": 1}}),
            "/items/0/simulation/seed",
        ),
        (
            "claim",
            json!({"kind": "simulation", "claim": "Bounded",
                "simulation": {"mode": "enumerate"}}),
            "/items/0/claim",
        ),
    ] {
        let ws = Workspace::new(&format!("cli-simulation-refused-{name}"));
        let run = analyze(&counter_request(&ws, &bounded(), json!([item])));
        assert_eq!(run.exit, 20, "{name}: {}", run.document());
        assert_eq!(run.document()["category"], "refusal", "{name}");
        assert!(
            run.document().to_string().contains(member),
            "{name} names {member}: {}",
            run.document()
        );
    }
}

/// "Outputs": an enumeration stopped by `max_steps` is `incomplete`
/// `LimitReached{max_steps}`, its frontier holds the horizon state, and its
/// one trace runs from `value = 0` along the discovery edges to it.
#[trace("TC-1594")]
#[test]
fn a_step_bound_leaves_the_horizon_state_in_the_frontier() {
    let ws = Workspace::new("cli-simulation-horizon");
    let run = analyze(&counter_request(
        &ws,
        "",
        json!([{"kind": "simulation", "simulation": {"mode": "enumerate", "max_steps": 2}}]),
    ));
    let item = run.item(0);
    assert_eq!(item["category"], "incomplete", "{item}");
    assert_eq!(item["cause"]["kind"], "limit-reached", "{item}");
    assert_eq!(item["cause"]["limit"], "max_steps", "{item}");
    assert_eq!(item["cause"]["setting"], "simulation.max_steps", "{item}");
    assert_eq!(item["frontier"].as_array().map(Vec::len), Some(1), "{item}");
    let traces = item["traces"].as_array().expect("traces");
    assert_eq!(traces.len(), 1, "{item}");
    assert_eq!(
        traces[0]["states"].as_array().map(Vec::len),
        Some(3),
        "{item}"
    );
    assert_eq!(
        traces[0]["steps"].as_array().map(Vec::len),
        Some(2),
        "{item}"
    );
    assert_eq!(item["coverage"]["states"], "3", "{item}");
    assert_eq!(run.exit, 22, "an incomplete item ranks in the exit code");
}

/// The Counter request with `items` under the request's FR-109 accounting
/// limit `result_units`.
fn metered_counter_request(ws: &Workspace, items: Value, result_units: u64) -> std::path::PathBuf {
    let mut request = crate::analyze_cli_support::request_members(Some(items));
    request["limits"] = json!({"accounting": {"result_units": result_units}});
    crate::analyze_cli_support::counter_request_with(ws, "", request)
}

/// FR-109: an enumeration's store and its written traces are
/// charged to the request's accounting limits, so a walk whose states and
/// traces outgrow a small `result_units` stops `incomplete` with
/// `limit-reached` naming the counter, writing only the traces admitted
/// before it, and the same walk under the default limits completes.
#[trace("TC-1594")]
#[test]
fn an_enumeration_over_the_result_budget_stops_incomplete() {
    let item = json!([{"kind": "simulation", "simulation": {"mode": "enumerate"}}]);
    let ws = Workspace::new("cli-simulation-metered");
    let run = analyze(&metered_counter_request(&ws, item.clone(), 1_000));
    let stopped = run.item(0);
    assert_eq!(stopped["category"], "incomplete", "{stopped}");
    assert_eq!(stopped["cause"]["kind"], "limit-reached", "{stopped}");
    assert_eq!(stopped["cause"]["limit"], "result_units", "{stopped}");
    assert_eq!(stopped["cause"]["value"], 1_000, "{stopped}");
    let states: u64 = stopped["coverage"]["states"]
        .as_str()
        .and_then(|count| count.parse().ok())
        .expect("a decimal count");
    assert!(
        states < 4,
        "the store stopped before the walk ended: {stopped}"
    );
    assert!(
        !stopped["frontier"].as_array().expect("frontier").is_empty(),
        "{stopped}"
    );
    let ws = Workspace::new("cli-simulation-unmetered");
    let run = analyze(&counter_request(&ws, "", item));
    assert_eq!(run.item(0)["category"], "success", "{}", run.item(0));
}

/// FR-109: sampled traces are charged per reached state and per
/// retained trace, so many requested samples under a small `result_units`
/// stop `incomplete` naming the counter after the traces it admitted,
/// never holding every requested trace.
#[trace("TC-1594")]
#[test]
fn sampling_over_the_result_budget_stops_incomplete() {
    let ws = Workspace::new("cli-simulation-sample-metered");
    let run = analyze(&metered_counter_request(
        &ws,
        json!([{"kind": "simulation",
            "simulation": {"mode": "sample", "seed": 5, "samples": 1_000_000}}]),
        5_000,
    ));
    let stopped = run.item(0);
    assert_eq!(stopped["category"], "incomplete", "{stopped}");
    assert_eq!(stopped["cause"]["kind"], "limit-reached", "{stopped}");
    assert_eq!(stopped["cause"]["limit"], "result_units", "{stopped}");
    let traces = stopped["traces"].as_array().expect("traces").len();
    assert!(traces < 10, "{traces} traces of a million requested");
}

/// FR-635-AC-3: an unregistered backend is an invalid request.
#[trace("TC-1595", "FR-635-AC-3")]
#[test]
fn an_unregistered_backend_is_refused() {
    let ws = Workspace::new("cli-backend");
    let run = analyze(&counter_request(
        &ws,
        &bounded(),
        json!([{"claim": "Bounded", "backend": "no-such-backend"}]),
    ));
    assert_eq!(run.exit, 20);
    assert_eq!(
        run.item(0)["record"]["diagnostic"]["cause"],
        "unknown-backend"
    );
    let registry: Vec<Value> = run.document()["registry"]
        .as_array()
        .expect("registry")
        .iter()
        .map(|entry| entry["backend"].clone())
        .collect();
    assert!(registry.contains(&json!("en-1")) && registry.contains(&json!("en-7")));
}

/// FR-636-AC-1: the order protocol's deadlock item proves; a protocol that
/// starts at a receive with no matching send refutes with its blocked thread.
#[trace("TC-1596", "FR-636-AC-1")]
#[test]
fn protocol_deadlock_proves_and_refutes() {
    let binding = json!({"type": "model-binding", "selection": "test/litmus"});
    let subject = json!({"protocol": {"protocol": "Flow",
        "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
        "roles": {"Buyer": binding, "Seller": binding}}});
    let blocked = order_protocol(true).replace(
        "receive Got via Order of Placed as (got: Ack) { true }",
        "receive Got via Order of Placed as (got: Ack) { false }",
    );
    for (name, body, expected) in [
        ("complete", order_protocol(true), "proved"),
        ("blocked", blocked, "refuted"),
    ] {
        let ws = Workspace::new(&format!("cli-protocol-{name}"));
        let run = analyze(&litmus_request(
            &ws,
            &body,
            json!({"items": [{"claim": "Flow", "kind": "global-conformance",
                "temporal": {"item_kind": "deadlock-freedom", "subject": subject}}]}),
        ));
        assert!(run.item(0).is_object(), "{}", run.document());
        let item = run.item(0);
        assert_eq!(label(&item), expected, "{}", run.document());
        if name == "blocked" {
            assert!(
                item["counterexample"]["blocked"]
                    .as_array()
                    .is_some_and(|blocked| !blocked.is_empty()),
                "the counterexample names blocked threads: {item}"
            );
            assert_eq!(item["replay"]["reproduced"], true);
            assert_eq!(run.exit, 10);
        }
    }
}

/// FR-636: a plain request/reply protocol reaches the global protocol
/// checker. The safe exchange has real transitions; refusing its first
/// receive creates a genuine deadlock whose blocked-thread evidence replays.
#[trace("TC-1596", "FR-636-AC-1")]
#[test]
fn a_plain_request_reply_protocol_proves_and_replays_a_deadlock_control() {
    let binding = json!({"type": "model-binding", "selection": "test/litmus"});
    let subject = json!({"protocol": {"protocol": "Handshake",
        "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
        "roles": {"Caller": binding, "Worker": binding}}});
    let unit = |block_request| {
        let receive_guard = if block_request { "false" } else { "true" };
        format!(
            "record Message {{ ok: Boolean; }}\n\
             protocol Handshake using pp over (k: M::Core) on origin {{\n\
             role Caller on M::Cell;\nrole Worker on M::Cell;\n\
             channel Requests from Caller to Worker carries Message ordering unordered delivery exactly-once-premise capacity 1 overflow block;\n\
             channel Replies from Worker to Caller carries Message ordering unordered delivery exactly-once-premise capacity 1 overflow block;\n\
             run sequence Exchange {{\n\
               send RequestSent via Requests as (request: Message) {{ true }};\n\
               receive RequestReceived via Requests of RequestSent as (received: Message) {{ {receive_guard} }};\n\
               send ReplySent via Replies as (reply: Message) {{ true }};\n\
               receive ReplyReceived via Replies of ReplySent as (answer: Message) {{ true }};\n\
             }}\n\
             finish Complete as (closed: Boolean) {{ true }};\n\
             }}\n"
        )
    };
    for (name, block_request, max_states, expected) in [
        ("safe", false, None, "proved"),
        ("bounded", false, Some(1), "incomplete"),
        ("blocked", true, None, "refuted"),
    ] {
        let ws = Workspace::new(&format!("cli-request-reply-{name}"));
        let mut temporal = json!({"item_kind": "deadlock-freedom", "subject": subject});
        if let Some(max_states) = max_states {
            temporal["limits"] = json!({"max_states": max_states});
        }
        let run = analyze(&litmus_request(
            &ws,
            &unit(block_request),
            json!({"items": [{"claim": "Handshake", "kind": "temporal-satisfaction",
                "temporal": temporal}]}),
        ));
        let item = run.item(0);
        assert_eq!(label(&item), expected, "{}", run.document());
        if !matches!(name, "bounded") {
            let transitions = item["exploration"]["transitions"]
                .as_str()
                .and_then(|value| value.parse::<u64>().ok());
            assert!(transitions.is_some_and(|count| count > 0), "{item}");
        }
        if block_request {
            assert!(
                item["counterexample"]["blocked"]
                    .as_array()
                    .is_some_and(|blocked| !blocked.is_empty()),
                "{item}"
            );
            assert_eq!(item["replay"]["reproduced"], true, "{item}");
            assert_eq!(run.exit, 10);
        } else if name == "bounded" {
            assert_eq!(run.exit, 22, "{}", run.document());
        } else {
            assert_eq!(run.exit, 0, "{}", run.document());
        }
    }
}

/// FR-624-AC-4 and FR-636: a request naming no protocol refuses with that
/// protocol name as its locus.
#[trace("TC-1584", "FR-624-AC-4")]
#[trace("TC-1596", "FR-636-AC-1")]
#[test]
fn an_unknown_protocol_name_is_refused_at_its_name() {
    let ws = Workspace::new("cli-unknown-protocol");
    let run = analyze(&litmus_request(
        &ws,
        &order_protocol(true),
        json!({"items": [{"claim": "MissingFlow", "kind": "global-conformance"}]}),
    ));
    assert_eq!(run.exit, 20);
    let item = run.item(0);
    assert_eq!(item["category"], "refusal", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "unknown-claim",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["name"], "MissingFlow",
        "{item}"
    );
}

/// FR-636-AC-1/FR-212: scheduler fairness changes whether a protocol liveness
/// clause can be refuted by starving an enabled role attempt.
#[trace("TC-1596", "FR-636-AC-1")]
#[test]
fn protocol_liveness_follows_the_fairness_setting() {
    let run = format!(
        "parallel Both {{ branch s sequence Sender {{ {} }} \
         branch r sequence Receiver {{ repeat Loop by w visible () while {{ true }} \
         attempt Tick by w on M::Cell::touch contracts [TouchPre] as (tick: Boolean) {{ true }}; }} }} \
         join all [s, r];",
        crate::fill::attempt("Done", "set", "SetPost", "done", "true"),
    );
    let claim = "temporal Eventually using t0 over (k: M::Cell) clock \"model-steps\" \
                 on origin { eventually holds(k.v = 1) }\n";
    let subject = json!({"protocol": {"protocol": "Flow",
    "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}},
    "roles": {
        "w": {"type": "model-binding", "selection": "test/fill"}
    }}});
    let run_with = |name: &str, scheduling: &str| {
        let ws = Workspace::new(&format!("cli-protocol-liveness-{name}"));
        let body = format!(
            "{}{}{}",
            crate::fill::contracts("self.v = 0"),
            crate::fill::protocol("Flow", &format!("terminal any; {scheduling}"), &run, "d",),
            claim
        );
        let unit = crate::fill::unit_text_with(crate::fill::PROTOCOL_PROFILE, &body);
        let mut documents = crate::fill::documents();
        documents.start("s0", &[("c", 0)]);
        let snapshots: Vec<Vec<u8>> = documents.snapshots.values().cloned().collect();
        let path = crate::analyze_cli_support::request_over(
            &ws,
            &unit,
            &crate::fill::document(),
            &snapshots,
            json!({"subject": subject, "items": [{"claim": "Eventually", "temporal": {
                "limits": {"max_states": 10000, "max_transitions": 100000,
                    "max_automaton_states": 256, "max_walk_steps": 64}
            }}]}),
        );
        analyze(&path)
    };
    let fair = run_with("fair", "");
    assert!(fair.item(0).is_object(), "{}", fair.document());
    assert_eq!(label(&fair.item(0)), "proved", "{}", fair.document());
    let unfair = run_with("adversarial", "scheduling adversarial;");
    assert_eq!(label(&unfair.item(0)), "refuted", "{}", unfair.document());
    assert!(unfair.item(0)["counterexample"]["loop"].is_array());
}

/// FR-626-AC-1: the refuted deadlock item's counterexample is a finite prefix
/// whose last state is the stuck state `value = 3`, and its replay reproduced.
#[trace("TC-1586", "FR-626-AC-1")]
#[test]
fn a_deadlock_counterexample_ends_at_the_stuck_state_and_replays() {
    let ws = Workspace::new("cli-deadlock-ce");
    let run = analyze(&counter_request(
        &ws,
        "",
        json!([{"claim": "M", "temporal": {"item_kind": "deadlock-freedom"}}]),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "refuted");
    assert_eq!(item["counterexample"]["kind"], "deadlock");
    assert_eq!(item["replay"]["reproduced"], true);
    let prefix = item["counterexample"]["prefix"]
        .as_array()
        .expect("a finite prefix");
    assert_eq!(prefix.len(), 3, "inc runs three times from value 0");
    let last = decoded_state(&prefix.last().expect("a last step")["post_state"]).to_string();
    assert!(last.contains(r#""name":"value","value":{"type":"integer","value":"3"}"#));
    assert_eq!(run.exit, 10);
}

/// FR-626-AC-1: a derived item named by its model alias is the one derived
/// item of the subject, and a claim naming no model alias is `unknown-claim`.
#[trace("TC-1586", "FR-626-AC-1")]
#[test]
fn a_derived_item_over_a_name_that_is_no_model_alias_is_an_unknown_claim() {
    let ws = Workspace::new("cli-deadlock-unknown");
    let run = analyze(&counter_request(
        &ws,
        "",
        json!([{"claim": "Nothing", "temporal": {"item_kind": "deadlock-freedom"}}]),
    ));
    assert_eq!(
        run.item(0)["record"]["diagnostic"]["cause"],
        "unknown-claim"
    );
}

/// FR-626-AC-1: an authored temporal declaration is not a model anchor for
/// a derived deadlock item, even when it is the subject's only clause.
#[trace("TC-1586", "FR-626-AC-1")]
#[test]
fn a_derived_item_over_a_temporal_clause_is_an_unknown_claim() {
    let ws = Workspace::new("cli-deadlock-clause-anchor");
    let run = analyze(&counter_request(
        &ws,
        &bounded(),
        json!([{"claim": "Bounded", "kind": "temporal-satisfaction",
            "temporal": {"item_kind": "deadlock-freedom"}}]),
    ));
    assert_eq!(
        run.item(0)["record"]["diagnostic"]["cause"],
        "unknown-claim"
    );
    assert!(run.item(0)["replay"].is_null(), "{}", run.item(0));
    assert_eq!(run.exit, 20);
}

/// FR-620-AC-17, FSpec FR-071-AC-34: a protocol subject's function-target
/// replay needs the caller-selected invocation and source observation, and the
/// request is refused at the missing member before any item runs; the model
/// subject of the deadlock test above needs neither.
#[trace("FR-620-AC-17", "FSpec-FR-071-AC-34")]
#[test]
fn a_protocol_function_target_item_without_its_identities_is_refused_before_any_item_runs() {
    for member in ["invocation", "source_observation"] {
        let ws = Workspace::new(&format!("cli-function-target-without-{member}"));
        let path = litmus_request(
            &ws,
            &order_protocol(true),
            json!({"items": [{"claim": "Flow", "kind": "finite-replay",
                "trace": {"authority": "test", "identity": "trace"}}]}),
        );
        ws.write("trace.json", b"{}");
        let mut document: Value = serde_json::from_slice(&std::fs::read(&path).expect("request"))
            .expect("the request is JSON");
        document["request"]["documents"]
            .as_array_mut()
            .expect("documents")
            .push(json!({"file": "trace.json", "identity": {"authority": "test", "identity": "trace"}}));
        assert!(
            document["request"][member].is_object(),
            "the fixture selects {member}"
        );
        document["request"]
            .as_object_mut()
            .expect("request members")
            .remove(member);
        std::fs::write(&path, document.to_string()).expect("the request is rewritten");
        let run = analyze(&path);
        let outcome = run.document();
        assert_eq!(run.exit, 20, "{member}: {outcome}");
        assert_eq!(outcome["items"], json!([]), "{member}: {outcome}");
        assert_eq!(
            outcome["diagnostics"][0]["code"], "invalid-request",
            "{member}: {outcome}"
        );
        let message = outcome["diagnostics"][0]["message"]
            .as_str()
            .unwrap_or_default();
        assert!(message.contains(member), "{member}: {outcome}");
    }
}

/// Explicit derived items keep their model identity when an authored
/// temporal clause exists, including when no terminal state is intended.
#[trace("TC-1586", "FR-626-AC-1")]
#[test]
fn a_deadlock_item_with_an_authored_temporal_clause_refutes_and_replays() {
    for (name, terminal) in [
        ("none", ""),
        ("empty", "terminal Empty using v on M when { false };\n"),
    ] {
        let ws = Workspace::new(&format!("cli-deadlock-authored-{name}"));
        let run = analyze(&counter_request(
            &ws,
            &format!("{}{terminal}", bounded()),
            json!([{"claim": "M", "kind": "temporal-satisfaction",
                "temporal": {"item_kind": "deadlock-freedom"}}]),
        ));
        assert_eq!(run.document()["items"].as_array().expect("items").len(), 1);
        assert_eq!(label(&run.item(0)), "refuted", "{}", run.document());
        assert_eq!(run.item(0)["replay"]["reproduced"], true);
        assert_eq!(run.exit, 10);
    }
}

/// FR-896-AC-1, AC-2 (TC-2532): a `global-conformance` item with no
/// recording is decided over every behaviour of the protocol and its bound
/// role implementations: the order protocol conforms, and without its
/// receive it is refuted with the deadlock.
#[trace("TC-2532", "FR-896-AC-1", "FR-896-AC-2")]
#[test]
fn global_conformance_is_decided_over_every_behaviour() {
    for (receive, expected) in [(true, "proved"), (false, "refuted")] {
        let ws = Workspace::new(&format!("cli-conformance-{receive}"));
        let run = analyze(&litmus_request(
            &ws,
            &order_protocol(receive),
            json!({"items": [{"claim": "Flow", "kind": "global-conformance"}]}),
        ));
        assert_eq!(label(&run.item(0)), expected, "receive {receive}");
    }
}

/// FR-1032-AC-1: bind the recording under its request-level identity and
/// echo that identity in the settled item without claiming independent replay.
#[trace("TC-2922", "FR-1032-AC-1", "FR-1032-AC-2", "FR-990-AC-3")]
#[test]
fn a_recording_result_echoes_its_provisioned_identity_without_replay_subject() {
    let ws = Workspace::new("cli-replay-mode");
    let instance = crate::recording_fixture::workflow_instance();
    let recording = json!({
        "format": "filament.protocol-recording/1",
        "protocol": "Flow",
        "observations": [
            {"kind": "send", "node": "Flow::Main::Placed", "role": "Buyer",
             "instance": instance, "keys": {"message": "m-1", "delivery": "d-1"},
             "record": {"ok": true}},
            {"kind": "receive", "node": "Flow::Main::Got", "role": "Seller",
             "instance": instance, "keys": {"message": "m-1", "delivery": "d-1"},
             "record": {"ok": true}},
            {"kind": "case", "node": "Flow::Main::Decide::yes", "role": "Seller",
             "instance": instance, "keys": {}},
            {"kind": "finish", "node": "Flow::Done", "role": "Seller",
             "instance": instance, "keys": {}}
        ],
        "local_order": {"Seller": [1, 2, 3], "Buyer": [0]},
        "correlations": [{"send": 0, "receive": 1}],
        "closure": {"state": "closed", "premises": [
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Decide::no"},
            {"kind":"branch", "node":"Flow::Main::Decide::yes"}
        ]}
    });
    let unit = order_protocol(true);
    let recording = crate::recording_fixture::complete_litmus_origin_document(
        recording,
        &unit,
        "Flow",
        "cores",
        "core",
        instance.clone(),
        &[],
    )
    .expect("the conforming recording has a covering prefix");
    ws.write("recording.json", recording.to_string().as_bytes());
    let selected = |identity: &str| {
        crate::recording_fixture::complete_item(
            json!({"claim": "Flow", "kind": "global-conformance",
                "recording": {"authority": "test", "identity": identity}}),
            crate::recording_fixture::litmus_root(&unit, "Flow", "Core", "cores", "core"),
            instance.clone(),
            Some(crate::recording_fixture::litmus_subject(
                &unit, "Flow", "cores", "core",
            )),
        )
    };
    let item = selected("recording");
    let documents_with = |recording: Value| {
        let mut documents: Vec<Value> = (0..crate::litmus::Documents::new().snapshots.len())
            .map(|n| json!({"file": format!("snapshot-{n}.json")}))
            .collect();
        documents.push(recording);
        documents
    };
    let documents = documents_with(json!({"file": "recording.json", "identity": {
        "authority": "test", "identity": "recording"
    }}));
    let run = analyze(&litmus_request(
        &ws,
        &unit,
        json!({"items": [item], "documents": documents}),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    let verdicts = item["obligations"]
        .as_array()
        .expect("one verdict per obligation");
    assert!(
        verdicts
            .iter()
            .all(|verdict| verdict["verdict"] == "satisfied"),
        "{item}"
    );
    assert!(
        verdicts
            .iter()
            .all(|verdict| verdict["basis"] == "observed"),
        "{item}"
    );
    assert!(
        verdicts
            .iter()
            .all(|verdict| verdict["obligation"]["kind"] != "causal-edge"),
        "{item}"
    );
    assert_eq!(item["closure"]["state"], "closed");
    assert_eq!(item["closure"]["producer"], "recording");
    assert_eq!(item["global"]["complete"], true);
    assert!(
        item.get("replay").is_none(),
        "recording bytes are not an independent replay: {item}"
    );
    assert_eq!(
        item["recording"],
        json!({"authority":"test", "identity":"recording"})
    );

    let other_binding_recording = recording.clone();
    let mut declared = recording;
    declared["identity"] = json!({"authority":"test", "identity":"recording"});
    let declared_ws = Workspace::new("cli-replay-mode-declared");
    declared_ws.write("recording.json", declared.to_string().as_bytes());
    let declared_run = analyze(&litmus_request(
        &declared_ws,
        &order_protocol(true),
        json!({"items": [selected("recording")],
         "documents": documents_with(json!({"file": "recording.json"}))}),
    ));
    let declared_item = declared_run.item(0);
    assert_eq!(label(&declared_item), "proved", "{declared_item}");
    assert_eq!(declared_item["obligations"], item["obligations"]);
    assert_eq!(declared_item["closure"], item["closure"]);
    assert_eq!(declared_item["global"], item["global"]);

    let other_ws = Workspace::new("cli-replay-mode-other-identity");
    other_ws.write(
        "recording.json",
        other_binding_recording.to_string().as_bytes(),
    );
    let other_run = analyze(&litmus_request(
        &other_ws,
        &order_protocol(true),
        json!({"items": [selected("other")],
        "documents": documents_with(json!({"file": "recording.json", "identity": {
            "authority": "test", "identity": "other"
        }}))}),
    ));
    let other_item = other_run.item(0);
    assert_eq!(label(&other_item), "proved", "{other_item}");
    assert_eq!(
        other_item["recording"],
        json!({"authority":"test", "identity":"other"})
    );
    assert_eq!(other_item["obligations"], item["obligations"]);
    assert_eq!(
        other_item["closure"]["premises"],
        item["closure"]["premises"]
    );
    assert_eq!(other_item["global"], item["global"]);

    for (member, value) in [("role", "Courier"), ("node", "Flow::Missing")] {
        let declined_ws = Workspace::new(&format!("cli-recording-correspondence-{member}"));
        let mut declined_recording = other_binding_recording.clone();
        declined_recording["observations"][0][member] = json!(value);
        declined_ws.write("recording.json", declined_recording.to_string().as_bytes());
        let declined = analyze(&litmus_request(
            &declined_ws,
            &order_protocol(true),
            json!({"items": [selected("admitted")],
                "documents": documents_with(json!({"file":"recording.json", "identity":{"authority":"test", "identity":"admitted"}}))}),
        ));
        let declined_item = declined.item(0);
        assert_eq!(label(&declined_item), "declined", "{declined_item}");
        assert_eq!(declined_item["record"]["settled_by"], "result");
        assert_eq!(
            declined_item["request"]["recording"],
            json!({"authority":"test", "identity":"admitted"})
        );
        for absent in ["obligations", "closure", "global", "replay"] {
            assert!(
                declined_item.get(absent).is_none(),
                "{absent}: {declined_item}"
            );
        }
        assert_eq!(
            declined_item["record"]["diagnostic"]["code"],
            "invalid_runtime_input"
        );
        assert_eq!(
            declined_item["record"]["diagnostic"]["cause"],
            "missing-name"
        );
    }
}

/// FR-1032-AC-3: document identity errors point at the identity member (or
/// the document when it is absent) and refuse before resolving any items.
#[trace("TC-2922", "FR-1032-AC-3")]
#[test]
fn recording_document_identity_refusals_name_the_exact_request_pointer() {
    let assert_refusal = |request: &std::path::Path, pointer: &str, fragments: &[&str]| {
        let run = analyze(request);
        assert_eq!(run.exit, 20, "{}", run.document());
        let document = run.document();
        assert_eq!(document["category"], "refusal");
        assert_eq!(document["items"], json!([]));
        assert_eq!(document["diagnostics"][0]["code"], "invalid-request");
        let message = document["diagnostics"][0]["message"]
            .as_str()
            .expect("diagnostic message");
        assert!(message.contains(pointer), "{message}");
        for fragment in fragments {
            assert!(
                message.contains(fragment),
                "missing {fragment:?} in {message}"
            );
        }
    };

    let malformed_ws = Workspace::new("cli-recording-identity-malformed");
    malformed_ws.write(
        "recording.json",
        br#"{"format":"filament.protocol-recording/1"}"#,
    );
    let malformed = litmus_request(
        &malformed_ws,
        &order_protocol(true),
        json!({"documents":[{"file":"recording.json", "identity":{"authority":"test"}}]}),
    );
    assert_refusal(&malformed, "/documents/0/identity", &["malformed"]);

    let mismatch_ws = Workspace::new("cli-recording-identity-mismatch");
    mismatch_ws.write(
        "recording.json",
        br#"{"format":"filament.protocol-recording/1","identity":{"authority":"test","identity":"declared"}}"#,
    );
    let mismatch = litmus_request(
        &mismatch_ws,
        &order_protocol(true),
        json!({"documents":[{"file":"recording.json", "identity":{"authority":"test","identity":"stated"}}]}),
    );
    assert_refusal(
        &mismatch,
        "/documents/0/identity",
        &["stated identity", "stated", "declared"],
    );

    let null_ws = Workspace::new("cli-recording-identity-null");
    null_ws.write(
        "recording.json",
        br#"{"format":"filament.protocol-recording/1","identity":{"authority":"test","identity":"declared"}}"#,
    );
    let null_identity = litmus_request(
        &null_ws,
        &order_protocol(true),
        json!({"documents":[{"file":"recording.json", "identity":null}]}),
    );
    assert_refusal(&null_identity, "/documents/0/identity", &["malformed"]);

    let unidentified_ws = Workspace::new("cli-recording-identity-missing");
    unidentified_ws.write(
        "recording.json",
        br#"{"format":"filament.protocol-recording/1"}"#,
    );
    let unidentified = litmus_request(
        &unidentified_ws,
        &order_protocol(true),
        json!({"documents":[{"file":"recording.json"}]}),
    );
    assert_refusal(&unidentified, "/documents/0", &["declares no identity"]);

    let snapshot_ws = Workspace::new("cli-recording-identity-snapshot");
    snapshot_ws.write(
        "snapshot.json",
        br#"{"format":"filament.state.snapshot/v1","identity":{"authority":"test","identity":"start"}}"#,
    );
    snapshot_ws.write(
        "recording.json",
        br#"{"format":"filament.protocol-recording/1"}"#,
    );
    let snapshot = litmus_request(
        &snapshot_ws,
        &order_protocol(true),
        json!({"documents":[
            {"file":"snapshot.json"},
            {"file":"recording.json", "identity":{"authority":"test","identity":"start"}}
        ]}),
    );
    assert_refusal(
        &snapshot,
        "/documents/1",
        &["repeats a provisioned document identity"],
    );
}

/// FR-1032-AC-4: recording references must name provisioned recordings and
/// may only appear on global-conformance items.
#[trace("TC-2922", "FR-1032-AC-4")]
#[test]
fn recording_item_references_require_a_provisioned_recording_document() {
    let assert_refusal = |request: &std::path::Path| {
        let run = analyze(request);
        assert_eq!(run.exit, 20, "{}", run.document());
        let document = run.document();
        assert_eq!(document["category"], "refusal");
        assert_eq!(document["diagnostics"][0]["code"], "invalid-request");
        assert!(document["diagnostics"][0]["message"]
            .as_str()
            .expect("diagnostic message")
            .contains("/items/0/recording"));
    };

    let missing_ws = Workspace::new("cli-recording-reference-missing");
    let missing = litmus_request(
        &missing_ws,
        &order_protocol(true),
        json!({"items":[{"claim":"Flow", "kind":"global-conformance", "recording":{"authority":"test","identity":"missing"}}]}),
    );
    assert_refusal(&missing);

    let snapshot_ws = Workspace::new("cli-recording-reference-snapshot");
    snapshot_ws.write(
        "snapshot.json",
        br#"{"format":"filament.state.snapshot/v1","identity":{"authority":"test","identity":"start"}}"#,
    );
    let snapshot = litmus_request(
        &snapshot_ws,
        &order_protocol(true),
        json!({
            "documents":[{"file":"snapshot.json"}],
            "items":[{"claim":"Flow", "kind":"global-conformance", "recording":{"authority":"test","identity":"start"}}]
        }),
    );
    assert_refusal(&snapshot);

    let wrong_kind_ws = Workspace::new("cli-recording-reference-wrong-kind");
    let wrong_kind = litmus_request(
        &wrong_kind_ws,
        &order_protocol(true),
        json!({"items":[{"claim":"Flow", "kind":"temporal-satisfaction", "recording":{"authority":"test","identity":"missing"}}]}),
    );
    assert_refusal(&wrong_kind);
}

/// FSpec FR-181-AC-32: a simulation item with no bounds runs under the
/// published defaults and reports each with its setting; a zero bound and a
/// sample-only member in enumerate mode refuse before any state is explored.
#[trace("FSpec-TC-2008", "FSpec-FR-181-AC-32")]
#[test]
fn simulation_bounds_take_their_published_defaults() {
    let ws = Workspace::new("cli-simulation-defaults");
    let run = analyze(&counter_request(
        &ws,
        "",
        json!([{"kind": "simulation", "simulation": {"mode": "sample"}}]),
    ));
    let settings = run.item(0)["simulation"].clone();
    assert_eq!(settings["max_states"], 10_000_000, "{settings}");
    assert_eq!(settings["max_steps"], 16_777_216, "{settings}");
    assert_eq!(settings["max_state_key_bytes"], 16_777_216, "{settings}");
    assert_eq!(settings["samples"], 1, "{settings}");
    assert_eq!(settings["seed"], "0", "{settings}");
    for (n, simulation) in [
        json!({"mode": "sample", "max_steps": 0}),
        json!({"mode": "enumerate", "samples": 2}),
        json!({"mode": "enumerate", "bogus": 1}),
    ]
    .into_iter()
    .enumerate()
    {
        let ws = Workspace::new(&format!("cli-simulation-refusal-{n}"));
        let run = analyze(&counter_request(
            &ws,
            "",
            json!([{"kind": "simulation", "simulation": simulation}]),
        ));
        assert_eq!(run.exit, 20, "{}", run.document());
    }
}

/// FR-255-AC-24 (TC-721), FR-762: `s1.diagnostics` is accepted by `analyze`
/// and moves the cut of a syntax-error report, which stays a refusal whichever
/// bound it takes; the other operations refuse it only when they do not
/// parse, and 0 or a malformed value is a usage refusal.
#[trace("TC-721", "FR-255-AC-24")]
#[test]
fn caller_s1_diagnostics_moves_the_syntax_error_cut() {
    use fsl_foundation::Setting;

    let ws = Workspace::new("caller-s1-diagnostics");
    let broken: String = (0..150)
        .map(|n| format!("record R{n} {{ z: ; }}\n"))
        .collect();
    let path =
        crate::analyze_cli_support::counter_request(&ws, &broken, json!([{"claim": "Bounded"}]));
    let default = crate::analyze_cli_support::analyze(&path);
    let text = String::from_utf8_lossy(&default.stdout).into_owned();
    assert!(text.contains("cut after 100 syntax errors"), "{text}");
    let narrowed =
        crate::analyze_cli_support::analyze_under(&path, &[(Setting::S1Diagnostics, 10)]);
    let text = String::from_utf8_lossy(&narrowed.stdout).into_owned();
    assert!(text.contains("cut after 10 syntax errors"), "{text}");
    assert!(text.contains("s1.diagnostics"), "{text}");
    assert_eq!(narrowed.exit, default.exit, "reaching it keeps the refusal");
    let widened =
        crate::analyze_cli_support::analyze_under(&path, &[(Setting::S1Diagnostics, 1000)]);
    let text = String::from_utf8_lossy(&widened.stdout).into_owned();
    assert!(!text.contains("diagnostic list was cut"), "{text}");
    assert_eq!(widened.exit, default.exit);
    for operand in [
        "s1.diagnostics=-1",
        "s1.diagnostics=many",
        "s1.diagnostics=",
    ] {
        let refusal = fsl_foundation::setting::parse_operands([operand]).unwrap_err();
        assert_eq!(
            refusal.cause,
            fsl_foundation::UsageCause::NotAnInteger,
            "{operand}"
        );
    }
}

/// A search horizon is retained independently from a resource-limit stop.
#[trace("FR-621-AC-37", "FR-621-AC-38")]
#[test]
fn a_native_depth_stop_retains_its_actual_horizon_without_a_reached_resource_limit() {
    let ws = Workspace::new("native-depth-accounting");
    let run = analyze(&counter_request(
        &ws,
        &bounded(),
        json!([{"claim":"Bounded","temporal":{"max_depth":1}}]),
    ));
    let item = run.item(0);
    assert_eq!(item["record"]["result"], "inconclusive", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "bound-reached");
    assert_eq!(item["record"]["cause"]["depth"], 1);
    let accounting = &item["accounting"];
    assert_eq!(accounting["request_index"], 0);
    assert_eq!(accounting["settled_by"], "result");
    assert_eq!(accounting["method"], "exploration");
    assert_eq!(accounting["max_depth"], 1);
    assert_eq!(accounting["limits"]["max_candidates"], 1_000_000);
    for (limit, value) in fsl_replay::ModelCheckLimits::default().used() {
        assert_eq!(accounting["limits"][limit.as_str()], value);
    }
    for absent in [
        "reached",
        "seed",
        "witness_samples",
        "load_buffering_diagnostics",
    ] {
        assert!(accounting.get(absent).is_none(), "{item}");
    }
    assert_eq!(run.exit, 22);
    fsl_replay::read_outcome_document(&run.stdout).expect("strict native horizon read");
}

/// The typed native caller selects the existing fingerprint search configuration.
#[trace("FR-621-AC-37", "FR-621-AC-38", "FR-126-AC-33")]
#[test]
#[ignore = "QSL-4360: migrate native fingerprint outcome fixture to the current recording wire contract"]
fn actual_fingerprint_inputs_survive_native_refuted_and_clean_items() {
    use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
    let ws = Workspace::new("native-fingerprint-accounting");
    let path = counter_request(
        &ws,
        &format!("{}{}", bounded(), below_three()),
        json!([{"claim":"Bounded"},{"claim":"BelowThree"}]),
    );
    let document = crate::analyze_cli_support::native_with_search_controls(
        &ws,
        &path,
        Some(FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"ab".repeat(32)).expect("the real selected key"),
        }),
        None,
    );
    let clean = &document["items"][0];
    let refuted = &document["items"][1];
    assert_eq!(clean["record"]["result"], "inconclusive", "{clean}");
    assert_eq!(
        clean["record"]["cause"]["kind"],
        "fingerprint-collision-bound"
    );
    let measured = clean["record"]["cause"]["fingerprint_key_inputs"]
        .as_u64()
        .expect("the original native measurement");
    assert_eq!(
        clean["accounting"]["fingerprint"]["key_inputs"],
        measured.to_string()
    );
    assert_eq!(refuted["record"]["result"], "refuted", "{refuted}");
    assert_eq!(refuted["replay"]["reproduced"], true);
    for item in [clean, refuted] {
        let measured = &item["accounting"]["fingerprint"];
        assert_eq!(measured["bits"], 64);
        assert_eq!(measured["seed"], "ab".repeat(32));
        assert!(
            measured["key_inputs"]
                .as_str()
                .unwrap()
                .parse::<u64>()
                .unwrap()
                > 0
        );
        assert!(item["accounting"]
            .get("spill_memory_ceiling_bytes")
            .is_none());
    }
    fsl_replay::read_outcome_document(&serde_json::to_vec(&document).unwrap())
        .expect("strict native accounting read");
}
