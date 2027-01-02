// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-628 (TC-1588) through `fsl analyze`: `possible`, `always possible` and
//! `unique path` claims over the Counter fixture, whose `value` counts from 0
//! to 3 and then stops.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, counter_request, label, resetting_counter_request, staying_counter_request, Workspace,
};

const CLAIMS: &str = "possible ReachThree using v over (c: M::Counter) { c.value = 3 }\n\
    possible NeverAbove using v over (c: M::Counter) { c.value > 3 }\n\
    always possible BackToZero using v over (c: M::Counter) { c.value = 0 }\n\
    always possible StillReachThree using v over (c: M::Counter) { c.value = 3 }\n\
    unique path OnePath using v over (c: M::Counter) from (c.value = 0) to (c.value = 3);\n";

fn run(name: &str, items: Value) -> crate::analyze_cli_support::Run {
    analyze(&counter_request(&Workspace::new(name), CLAIMS, items))
}

fn steps(path: &Value) -> usize {
    path["steps"].as_array().map_or(usize::MAX, Vec::len)
}

/// FR-628-AC-1: `possible (value = 3)` proves with a three-step witness path
/// that replays, and `possible (value > 3)` refutes with a replayed trap.
#[trace("TC-1588", "FR-628-AC-1", "FR-621-AC-37")]
#[test]
fn a_possible_claim_proves_with_a_replayed_witness_path_and_refutes() {
    let ws = Workspace::new("sg-possible");
    let path = counter_request(
        &ws,
        CLAIMS,
        json!([{"claim": "ReachThree"}, {"claim": "NeverAbove"}]),
    );
    let ordinary = analyze(&path);
    assert_eq!(label(&ordinary.item(0)), "proved");
    assert_eq!(ordinary.item(0)["record"]["certification"], "uncertified");
    assert_eq!(ordinary.item(0)["checking"], "not-checked");
    let finding = ordinary.item(1);
    assert_eq!(label(&finding), "refuted");
    assert_eq!(finding["axes"]["settlement"], "engine-finding");
    assert_eq!(finding["checking"], "not-checked");
    assert!(finding.get("replay").is_none());
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["evidence"] = json!("checked");
    let path = ws.write("checked.json", &serde_json::to_vec(&request).unwrap());
    let run = analyze(&path);
    let proved = run.item(0);
    assert_eq!(label(&proved), "proved");
    assert_eq!(proved["record"]["certification"], "certified");
    assert_eq!(proved["checking"], "checked");
    assert_eq!(proved["record"]["evidence"]["arm"], "witness");
    assert_eq!(steps(&proved["record"]["evidence"]["paths"][0]["path"]), 3);
    assert_eq!(
        proved["accounting"],
        json!({
            "limits": {
                "max_automaton_states": 1_048_576,
                "max_candidates": 1_000_000,
                "max_states": 10_000_000,
                "max_transitions": 100_000_000,
                "max_walk_steps": 4096,
                "retained_bytes": 4_294_967_296_u64,
            },
            "method": "exploration",
            "request_index": 0,
            "seed": "0",
            "settled_by": "result",
            "tool": {"name": "fsl-analyze", "version": env!("CARGO_PKG_VERSION")},
            "witness_samples": 64,
        })
    );
    let refuted = run.item(1);
    assert_eq!(label(&refuted), "refuted");
    assert_eq!(refuted["counterexample"]["arm"], "trap");
    assert_eq!(refuted["counterexample"], finding["counterexample"]);
    assert_eq!(refuted["checking"], "checked");
    assert_eq!(refuted["replay"]["reproduced"], true);
    assert_eq!(run.exit, 10);
}

/// FSpec FR-391-AC-2: a closed cyclic component with no target refutes
/// `possible`, including under the request's explicit two-second deadline.
#[trace("TC-1588", "FR-628-AC-1", "FSpec-FR-391-AC-2", "FR-621-AC-37")]
#[test]
fn a_possible_claim_refutes_a_closed_cyclic_trap_under_its_deadline() {
    let run = analyze(&resetting_counter_request(
        &Workspace::new("sg-possible-cyclic-trap"),
        "possible NeverAbove using v over (c: M::Counter) { c.value > 3 }\n",
        json!([{"claim": "NeverAbove"}]),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["counterexample"]["arm"], "trap", "{item}");
    assert_eq!(item["axes"]["settlement"], "engine-finding", "{item}");
    assert_eq!(item["exploration"]["states"], "4", "{item}");
    assert_eq!(item["exploration"]["transitions"], "7", "{item}");
    assert_eq!(item["accounting"]["witness_samples"], 64, "{item}");
    assert!(item.get("replay").is_none(), "{item}");
    assert_eq!(run.exit, 10);
}

/// FR-628-AC-2: `always possible (value = 0)` refutes with a path to
/// `value = 1`, from which no step returns to 0.
#[trace("TC-1588", "FR-628-AC-2")]
#[test]
fn an_always_possible_claim_refutes_with_a_path_to_a_trap() {
    let run = run(
        "sg-always",
        json!([{"claim": "BackToZero"}, {"claim": "StillReachThree"}]),
    );
    let refuted = run.item(0);
    assert_eq!(label(&refuted), "refuted");
    assert_eq!(refuted["counterexample"]["arm"], "trap");
    assert_eq!(steps(&refuted["counterexample"]["stem"]), 1);
    assert!(refuted.get("replay").is_none());
    assert_eq!(label(&run.item(1)), "proved");
    assert_eq!(
        run.item(1)["record"]["basis"]["type"],
        "exhaustive",
        "{}",
        run.item(1)
    );
}

/// FR-628-AC-3: seeded witness sampling is reproducible, and the item echoes
/// the sampling members it ran under.
#[trace("TC-1588", "FR-628-AC-3", "FR-621-AC-37")]
#[test]
fn sampled_witnesses_repeat_under_one_seed() {
    let items = json!([{"claim": "ReachThree", "temporal": {"witness_samples": 3, "seed": 7}}]);
    let ws = Workspace::new("sg-sampled");
    let path = counter_request(&ws, CLAIMS, items);
    let (first, second) = (analyze(&path), analyze(&path));
    let evidence = &first.item(0)["record"]["evidence"];
    assert_eq!(evidence, &second.item(0)["record"]["evidence"]);
    let source = &evidence["paths"][0]["source"];
    assert_eq!(source["type"], "sampled", "{evidence}");
    assert_eq!(source["seed"], "7", "{evidence}");
    assert!(
        source["trace_index"]
            .as_str()
            .and_then(|index| index.parse::<u64>().ok())
            .is_some_and(|index| index < 3),
        "{evidence}"
    );
    assert_eq!(first.item(0)["accounting"]["seed"], "7");
    assert_eq!(first.item(0)["accounting"]["witness_samples"], 3);
    assert_eq!(first.item(0)["request"]["temporal"]["witness_samples"], 3);
}

#[trace("FR-621-AC-37", "FR-621-AC-38", "FR-286-AC-32", "FR-628-AC-3")]
#[test]
fn disabled_sampling_uses_exploration_instead_of_sampling() {
    let run = run(
        "sg-sampling-disabled-accounting",
        json!([{
            "claim":"ReachThree", "temporal":{"witness_samples":0,
                "seed":"18446744073709551615","limits":{"max_walk_steps":17}}
        }]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(
        item["record"]["evidence"]["paths"][0]["source"]["type"],
        "explored"
    );
}

/// FSpec FR-393: the evidence of each state-graph item run under the default
/// witness samples is a `GraphEvidence` of the published schema, a sampled
/// witness carried as its path's `source`.
#[trace("TC-1588", "FR-628-AC-3", "FSpec-FR-393-AC-2")]
#[test]
fn graph_evidence_under_the_default_witness_samples_validates() {
    let run = run(
        "sg-default-samples-schema",
        json!([{"claim": "ReachThree"}, {"claim": "NeverAbove"},
            {"claim": "BackToZero"}]),
    );
    let compiled = crate::provider_schema_support::provider_definition("GraphEvidence");
    let proved = run.item(0);
    assert_eq!(label(&proved), "proved", "{proved}");
    let evidence = &proved["record"]["evidence"];
    assert_eq!(
        evidence["paths"][0]["source"]["type"], "sampled",
        "{evidence}"
    );
    crate::provider_schema_support::assert_valid(&compiled, evidence, "the witness evidence");
    for index in [1, 2] {
        let refuted = run.item(index);
        assert_eq!(label(&refuted), "refuted", "{refuted}");
        crate::provider_schema_support::assert_valid(
            &compiled,
            &refuted["counterexample"],
            "the counterexample",
        );
    }
}

/// FR-628 "Refusals": `witness_samples` on a claim that is not `possible`
/// refuses the item `invalid-request`, naming the member.
#[trace("TC-1588", "FR-628-AC-3")]
#[test]
fn witness_samples_on_another_form_is_refused_naming_the_member() {
    let run = run(
        "sg-samples-refused",
        json!([{"claim": "BackToZero", "temporal": {"witness_samples": 3}},
            {"claim": "ReachThree", "temporal": {"seed": "not-a-count"}},
            {"claim": "ReachThree"}]),
    );
    for index in [0, 1] {
        let item = run.item(index);
        assert_eq!(
            item["record"]["diagnostic"]["code"],
            "invalid_runtime_input"
        );
        assert!(item["record"]["diagnostic"]["detail"]["member"]
            .as_str()
            .is_some_and(|member| member.starts_with("temporal.")));
    }
    assert_eq!(label(&run.item(2)), "proved");
}

/// FSpec FR-390: a `unique path` claim holds when its one path is the only
/// one, and a budget that stops the exploration settles `incomplete`.
#[trace("TC-1588", "FR-628-AC-1")]
#[test]
#[trace("FR-621-AC-37")]
fn a_unique_path_claim_is_decided_and_a_budget_stops_it() {
    let run = run(
        "sg-unique",
        json!([{"claim": "OnePath"},
            {"claim": "StillReachThree", "temporal": {"limits": {"max_states": 2}}},
            {"claim": "ReachThree", "temporal": {"limits": {"max_states": 2}}}]),
    );
    assert_eq!(label(&run.item(0)), "proved", "{}", run.item(0));
    let stopped = run.item(1);
    assert_eq!(label(&stopped), "incomplete", "{stopped}");
    assert_eq!(stopped["record"]["cause"]["kind"], "limit-reached");
    assert_eq!(stopped["record"]["cause"]["limit"], "max_states");
    assert_eq!(stopped["record"]["cause"]["value"], 2);
    assert_eq!(
        stopped["record"]["cause"]["setting"],
        "model_check.max_states"
    );
    assert_eq!(stopped["accounting"]["request_index"], 1);
    assert_eq!(stopped["accounting"]["settled_by"], "result");
    assert_eq!(stopped["accounting"]["limits"]["max_states"], 2);
    // A sampled witness found before the budget stops the run does not decide
    // the claim: its well-definedness is unchecked (FR-166, FR-169).
    assert_eq!(label(&run.item(2)), "inconclusive", "{}", run.item(2));
}

/// FR-628 Outputs: a refuted `unique path` claim carries two distinct paths,
/// each of which replays. The staying Counter's self-loop at `value = 0`
/// gives the walk from 0 to 3 a second route.
#[trace("TC-1588", "FR-628-AC-1")]
#[test]
fn a_refuted_unique_path_claim_carries_two_distinct_replaying_paths() {
    let body = "unique path Twice using v over (c: M::Counter) \
                from (c.value = 0) to (c.value = 3);\n";
    let request = staying_counter_request(
        &Workspace::new("sg-unique-refuted"),
        body,
        json!([{"claim": "Twice"}]),
    );
    let run = analyze(&request);
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    let counterexample = &item["counterexample"];
    assert_eq!(counterexample["arm"], "path-pair", "{counterexample}");
    assert_ne!(
        counterexample["first"], counterexample["second"],
        "{counterexample}"
    );
    assert!(item.get("replay").is_none(), "{item}");
}

/// FSpec FR-393: every step of a graph counterexample, in a trap's stem and
/// in both paths of a path pair, writes `post_state` as `{key}` and nothing
/// else.
#[trace("TC-1588", "FSpec-FR-393-AC-1")]
#[test]
fn graph_counterexample_steps_name_their_states_by_key_alone() {
    let trap = run("sg-trap-keys", json!([{"claim": "BackToZero"}])).item(0);
    let unique = analyze(&staying_counter_request(
        &Workspace::new("sg-unique-keys"),
        "unique path Twice using v over (c: M::Counter) \
         from (c.value = 0) to (c.value = 3);\n",
        json!([{"claim": "Twice"}]),
    ))
    .item(0);
    assert_eq!(trap["counterexample"]["arm"], "trap", "{trap}");
    assert_eq!(unique["counterexample"]["arm"], "path-pair", "{unique}");
    let paths = [
        &trap["counterexample"]["stem"],
        &unique["counterexample"]["stem"],
        &unique["counterexample"]["first"],
        &unique["counterexample"]["second"],
    ];
    let mut checked = 0;
    for path in paths {
        // A path pair writes its paths as step lists or as `{steps}`.
        let steps = path.as_array().or_else(|| path["steps"].as_array());
        for step in steps.into_iter().flatten() {
            let post = step["post_state"].as_object().expect("a state locus");
            assert_eq!(post.keys().collect::<Vec<_>>(), ["key"], "{step}");
            checked += 1;
        }
    }
    assert!(checked >= 3, "{trap}\n{unique}");
}

/// FSpec FR-390: negotiation routes a state-graph item only to a backend whose
/// manifest lists the claim's form, so a backend that lists none is
/// `unsupported`.
#[trace("TC-1588", "FR-628-AC-1")]
#[test]
#[trace("FR-621-AC-37")]
fn a_backend_that_decides_no_state_graph_form_is_unsupported() {
    let run = run(
        "sg-unsupported",
        json!([{"claim": "ReachThree", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "unsupported", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["cause"],
        "unsupported-requested-capability"
    );
    assert_eq!(run.exit, 21);
    assert!(run.document()["registry"]
        .as_array()
        .expect("registered engines")
        .iter()
        .any(|engine| engine["backend"] == "en-1"));
    assert_eq!(
        item["accounting"],
        json!({"request_index":0,"settled_by":"disposition"})
    );
    assert!(item["record"].get("accounting").is_none(), "{item}");
    assert!(item["record"].get("record").is_none(), "{item}");
}

/// Claims whose predicates read the `counters` population by name, in each
/// predicate position and as both a quantifier domain and an operand.
const POPULATION_CLAIMS: &str =
    "possible ReachThree using v { exists(x in M::counters : x.value = 3) }\n\
    always possible StillReachThree using v \
    from (forall(x in allInstances<M::Counter>(M::counters) : x.value <= 3)) \
    { forall(x in M::counters : x.value = 3) }\n\
    unique path OnePath using v from (forall(x in M::counters : x.value = 0)) \
    to (forall(x in M::counters : x.value = 3));\n";

/// FR-391-AC-12: a state-graph predicate names a population, and the claim
/// settles over it.
#[trace("TC-1076", "FR-391-AC-12")]
#[test]
fn a_state_graph_predicate_names_a_population() {
    let items = json!([{"claim": "ReachThree"}, {"claim": "StillReachThree"},
        {"claim": "OnePath"}]);
    let source = analyze(&counter_request(
        &Workspace::new("sg-population"),
        POPULATION_CLAIMS,
        items,
    ));
    for index in 0..3 {
        assert_eq!(
            label(&source.item(index)),
            "proved",
            "{}",
            source.document()
        );
    }
}

/// FR-391-AC-12: a name that is no population, and a population read as a
/// value, keep the population position's refusals.
#[trace("TC-1076", "FR-391-AC-12")]
#[test]
fn a_state_graph_predicate_refuses_a_population_it_cannot_read() {
    for (predicate, code) in [
        ("exists(x in M::nothing : true)", "missing_declaration"),
        ("M::counters = M::counters", "ill_typed"),
    ] {
        let run = analyze(&counter_request(
            &Workspace::new("sg-population-refused"),
            &format!("possible P using v {{ {predicate} }}\n"),
            json!([{"claim": "P"}]),
        ));
        assert_eq!(
            run.document()["diagnostics"][0]["code"],
            code,
            "{}",
            run.document()
        );
    }
}

fn commit_controls(participants: usize, temporal: Value) -> crate::analyze_cli_support::Run {
    commit_under(participants, temporal, &[])
}

fn commit_under(
    participants: usize,
    temporal: Value,
    bounds: &[(fsl_foundation::Setting, u64)],
) -> crate::analyze_cli_support::Run {
    let ws = Workspace::new("symbolic-possible-controls");
    let model = fsl_bench::field_fixture::commit_possible(participants);
    let request = crate::analyze_cli_support::request_over(
        &ws,
        &model.unit(),
        &model.document(),
        &[model.snapshot()],
        json!({"items": [
            {"claim": "CommitReachable", "temporal": temporal},
            {"claim": "CommitReachable", "backend": "en-1",
                "options": {"method": "symbolic-possible"}, "temporal": temporal}
        ]}),
    );
    crate::analyze_cli_support::analyze_under(&request, bounds)
}

fn assert_selection(item: &Value, selection: &str) {
    assert_eq!(
        item["accounting"]["tool"]["options"]["symbolic_possible_selection"], selection,
        "{item}"
    );
}

#[trace("FR-628-AC-6", "TC-1588")]
#[test]
#[cfg(unix)]
fn symbolic_possible_preserves_requested_walks() {
    use fsl_foundation::Setting;

    for (temporal, expected) in [
        (json!({"max_depth": 9, "witness_samples": 3}), 3),
        (json!({"max_depth": 9, "witness_samples": 64}), 64),
        (json!({"max_depth": 9, "seed": 7}), 64),
        (json!({"max_depth": 9, "limits": {"max_walk_steps": 1}}), 64),
        (
            json!({"max_depth": 9, "limits": {"max_walk_steps": 4096}}),
            64,
        ),
    ] {
        let run = commit_controls(3, temporal);
        assert_packed_control(&run, expected, "requested-sampling");
    }
    for setting in [
        Setting::ModelCheckWitnessSamples,
        Setting::ModelCheckMaxWalkSteps,
    ] {
        let run = commit_under(3, json!({"max_depth": 9}), &[(setting, 64)]);
        assert_packed_control(&run, 64, "requested-sampling");
    }
}

fn assert_packed_control(run: &crate::analyze_cli_support::Run, samples: u64, reason: &str) {
    let automatic = run.item(0);
    assert_eq!(label(&automatic), "proved", "{automatic}");
    assert_eq!(
        automatic["accounting"]["method"], "exploration",
        "{automatic}"
    );
    assert_eq!(
        automatic["accounting"]["witness_samples"], samples,
        "{automatic}"
    );
    assert_selection(&automatic, reason);
    let required = run.item(1);
    assert_symbolic_unavailable(&required);
    assert_eq!(
        required["record"]["diagnostic"]["detail"]["reason"], reason,
        "{required}"
    );
}

#[trace("FR-628-AC-6", "TC-1588")]
#[test]
#[cfg(unix)]
fn symbolic_possible_preserves_packed_sampling_on_solver_failure() {
    // The adapter reads process-wide configuration. Isolate each case from
    // concurrent tests that use the configured solver.
    let Ok(reason) = std::env::var("FSL_TEST_POSSIBLE_DECLINE") else {
        for (solver, reason) in [
            (None, "solver-unconfigured"),
            (Some("/usr/bin/false"), "solver-declined"),
        ] {
            let mut child = std::process::Command::new(std::env::current_exe().unwrap());
            child
                .args([
                    "--exact",
                    "analyze_state_graph_cli::symbolic_possible_preserves_packed_sampling_on_solver_failure",
                ])
                .env("FSL_TEST_POSSIBLE_DECLINE", reason)
                .env_remove("FSL_CVC5");
            if let Some(path) = solver {
                child.env("FSL_CVC5", path);
            }
            let output = child.output().expect("run the isolated solver control");
            assert!(
                output.status.success()
                    && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
                "{output:?}"
            );
        }
        return;
    };
    for (temporal, expected) in [
        (json!({"max_depth": 9}), 64),
        (json!({"max_depth": 9, "witness_samples": 0}), 0),
    ] {
        let run = commit_controls(3, temporal);
        assert_packed_control(&run, expected, &reason);
    }
}

fn assert_symbolic_selection(item: &Value, selection: &str) {
    assert_eq!(label(item), "inconclusive", "{item}");
    assert_eq!(item["accounting"]["witness_samples"], 0, "{item}");
    assert_eq!(
        item["accounting"]["tool"]["options"]["method"], "symbolic-possible",
        "{item}"
    );
    assert_selection(item, selection);
}

/// Use the ordinary checked-source request and result writer with the
/// configured real cvc5 executable.
#[trace("FR-628-AC-6", "TC-1588")]
#[test]
#[ignore = "requires the installed primary cvc5 in FSL_CVC5"]
fn symbolic_possible_reports_a_completed_open_horizon() {
    for temporal in [
        json!({"max_depth": 8}),
        json!({"max_depth": 8, "witness_samples": 0}),
        json!({"max_depth": 8, "witness_samples": 0, "seed": 7, "limits": {"max_walk_steps": 1}}),
    ] {
        let run = commit_controls(7, temporal);
        for (index, selection) in [(0, "automatic"), (1, "required")] {
            let item = run.item(index);
            assert_symbolic_selection(&item, selection);
            assert_eq!(item["record"]["cause"]["kind"], "bound-reached", "{item}");
            assert_eq!(item["record"]["cause"]["depth"], 8, "{item}");
            assert!(item["record"]["evidence"].is_null(), "{item}");
        }
    }
}

#[trace("FR-628-AC-6", "TC-1588")]
#[test]
#[ignore = "requires the installed primary cvc5 in FSL_CVC5"]
fn symbolic_possible_honors_request_wide_zero_and_other_engine_bounds() {
    use fsl_foundation::Setting;

    let horizon = json!({"max_depth": 9});
    let disabled = (Setting::ModelCheckWitnessSamples, 0);
    let run = commit_under(7, horizon.clone(), &[disabled]);
    let per_item = commit_controls(7, json!({"max_depth": 9, "witness_samples": 0}));
    for (index, selection) in [(0, "automatic"), (1, "required")] {
        let item = run.item(index);
        assert_symbolic_selection(&item, selection);
        assert_eq!(
            item["record"]["evidence"],
            per_item.item(index)["record"]["evidence"]
        );
    }
    let limited = commit_under(3, horizon, &[disabled, (Setting::ModelCheckMaxStates, 1)]);
    let automatic = limited.item(0);
    assert_selection(&automatic, "ineligible-request");
    assert_eq!(label(&automatic), "incomplete", "{automatic}");
    assert_eq!(
        automatic["record"]["cause"]["limit"], "max_states",
        "{automatic}"
    );
    assert_symbolic_unavailable(&limited.item(1));
}

#[trace("FR-628-AC-6", "TC-1588")]
#[test]
#[ignore = "requires the installed primary cvc5 in FSL_CVC5"]
fn symbolic_possible_retains_the_packed_first_hit_with_default_walks() {
    for n in [3, 5] {
        let depth = n + 2;
        let run = commit_controls(n, json!({"max_depth": depth}));
        let automatic = run.item(0);
        let required = run.item(1);
        assert_selection(&automatic, "below-min-depth");
        assert_eq!(automatic["accounting"]["witness_samples"], 64);
        assert_symbolic_selection(&required, "required");
        for item in [&automatic, &required] {
            assert_eq!(label(item), "inconclusive", "{item}");
            assert_eq!(
                item["record"]["cause"]["kind"], "well-definedness-unchecked",
                "{item}"
            );
            let paths = item["record"]["evidence"]["paths"]
                .as_array()
                .expect("first hit");
            assert_eq!(paths.len(), 1);
            assert_eq!(steps(&paths[0]["path"]), depth);
        }
        let source = &automatic["record"]["evidence"]["paths"][0]["source"];
        assert!(
            matches!(source["type"].as_str(), Some("sampled" | "explored")),
            "{source}"
        );
        assert_eq!(automatic["record"]["cause"]["sources"][0], *source);
        let no_walks = commit_controls(n, json!({"max_depth": depth, "witness_samples": 0}));
        assert_eq!(
            no_walks.item(0)["record"]["evidence"]["paths"][0]["path"],
            required["record"]["evidence"]["paths"][0]["path"]
        );
    }
}

#[trace("FR-628-AC-6", "TC-1588")]
#[test]
#[ignore = "requires the installed primary cvc5 in FSL_CVC5"]
fn symbolic_possible_selects_the_same_first_hit_with_omitted_and_zero_walks() {
    let mut first = None;
    for temporal in [
        json!({"max_depth": 9}),
        json!({"max_depth": 9, "witness_samples": 0}),
    ] {
        let run = commit_controls(7, temporal);
        for (index, selection) in [(0, "automatic"), (1, "required")] {
            let item = run.item(index);
            assert_symbolic_selection(&item, selection);
            let record = &item["record"];
            assert_eq!(
                record["cause"]["kind"], "well-definedness-unchecked",
                "{item}"
            );
            assert!(record["certification"].is_null(), "{item}");
            assert_eq!(record["evidence"]["arm"], "witness", "{item}");
            let paths = record["evidence"]["paths"]
                .as_array()
                .expect("witness paths");
            assert_eq!(paths.len(), 1, "{item}");
            let path = &paths[0]["path"];
            assert_eq!(path["initial"], "0", "{item}");
            assert_eq!(steps(path), 9, "{item}");
            assert_eq!(first.get_or_insert_with(|| path.clone()), path, "{item}");
        }
    }
}

/// The packed search and required symbolic search retain the same shortest
/// ordered concrete path even when the ordinary result remains bounded open.
#[trace("FR-628-AC-6", "TC-1588")]
#[test]
#[ignore = "requires the installed primary cvc5 in FSL_CVC5"]
fn symbolic_possible_replays_the_same_first_witness_as_packed_search() {
    let ws = Workspace::new("symbolic-possible-hit");
    let model = fsl_bench::field_fixture::commit_possible(3);
    let snapshots = ["participant0", "participant1"].map(|ready| {
        let mut snapshot: Value =
            serde_json::from_slice(&model.snapshot()).expect("the model supplies a snapshot");
        snapshot["identity"]["identity"] = json!(ready);
        snapshot["populations"][0]["objects"][0]["fields"][ready] = json!({"integer": "1"});
        serde_json::to_vec(&snapshot).expect("write the initial state")
    });
    let request = crate::analyze_cli_support::request_over(
        &ws,
        &model.unit(),
        &model.document(),
        &snapshots,
        json!({"items": [
            {"claim": "CommitReachable", "temporal": {"max_depth": 4, "witness_samples": 0}},
            {"claim": "CommitReachable", "backend": "en-1", "options": {"method": "symbolic-possible"},
                "temporal": {"max_depth": 4, "witness_samples": 0}}
        ]}),
    );
    let run = analyze(&request);
    let packed = run.item(0);
    let symbolic = run.item(1);
    assert_eq!(packed["accounting"]["method"], "exploration", "{packed}");
    assert_selection(&packed, "below-min-depth");
    assert_symbolic_selection(&symbolic, "required");
    for item in [&packed, &symbolic] {
        assert_eq!(label(item), "inconclusive", "{item}");
        assert_eq!(
            item["record"]["cause"]["kind"], "well-definedness-unchecked",
            "{item}"
        );
        assert_eq!(item["record"]["evidence"]["arm"], "witness", "{item}");
        assert!(item["record"]["certification"].is_null(), "{item}");
    }
    let explicit = packed["record"]["evidence"]["paths"]
        .as_array()
        .expect("explicit paths");
    let symbolic = symbolic["record"]["evidence"]["paths"]
        .as_array()
        .expect("symbolic paths");
    assert_eq!(explicit.len(), 2);
    assert_eq!(symbolic.len(), explicit.len());
    for (index, (symbolic, explicit)) in symbolic.iter().zip(explicit).enumerate() {
        let path = &symbolic["path"];
        assert_eq!(path["initial"], index.to_string());
        assert_eq!(steps(path), 4);
        assert_eq!(path, &explicit["path"]);
    }
}

/// The required method must refuse a different state-graph form.
#[trace("FR-628-AC-6", "TC-1588")]
#[test]
fn symbolic_possible_refuses_a_required_non_possible_claim() {
    let run = run(
        "symbolic-possible-wrong-form",
        json!([{"claim": "BackToZero", "backend": "en-1", "options": {
            "method": "symbolic-possible"
        }, "temporal": {"max_depth": 8}}]),
    );
    assert_eq!(run.exit, 21, "{}", run.document());
    assert_symbolic_unavailable(&run.item(0));
}

fn assert_symbolic_unavailable(item: &Value) {
    assert_eq!(label(item), "unsupported", "{item}");
    let diagnostic = &item["record"]["diagnostic"];
    assert_eq!(diagnostic["code"], "unsupported_construct", "{item}");
    assert_eq!(diagnostic["cause"], "not-yet-implemented", "{item}");
    assert_eq!(
        diagnostic["detail"]["method"], "symbolic-possible",
        "{item}"
    );
}

/// A closed graph still has its ordinary replayed Possible refutation.
#[trace("FR-628-AC-6", "TC-1588")]
#[test]
#[ignore = "requires the installed primary cvc5 in FSL_CVC5"]
fn symbolic_possible_falls_back_on_the_same_closed_claim() {
    let ws = Workspace::new("symbolic-possible-closed");
    let mut model = fsl_bench::field_fixture::commit_possible(3);
    model.body = model.body.replace(
        "{ system.coordinator = 2 }",
        "{ system.coordinator = 0 and system.coordinator = 2 }",
    );
    let request = crate::analyze_cli_support::request_over(
        &ws,
        &model.unit(),
        &model.document(),
        &[model.snapshot()],
        json!({"items": [
            {"claim": "CommitReachable", "temporal": {"max_depth": 9, "witness_samples": 0}},
            {"claim": "CommitReachable", "backend": "en-1", "options": {"method": "symbolic-possible"},
                "temporal": {"max_depth": 9, "witness_samples": 0}}
        ]}),
    );
    let run = analyze(&request);
    let packed = run.item(0);
    assert_eq!(label(&packed), "refuted", "{packed}");
    assert_eq!(packed["accounting"]["method"], "exploration", "{packed}");
    assert_selection(&packed, "solver-declined");
    assert_eq!(packed["counterexample"]["arm"], "trap", "{packed}");
    assert!(packed.get("replay").is_none(), "{packed}");
    let required = run.item(1);
    assert_symbolic_unavailable(&required);
    assert_eq!(
        required["record"]["diagnostic"]["detail"]["reason"], "solver-declined",
        "{required}"
    );
}
