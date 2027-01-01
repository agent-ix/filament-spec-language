// SPDX-License-Identifier: AGPL-3.0-or-later
//! UE-6 over V-6 for the routes that read an expansion's findings (ADR-018,
//! FR-187-AC-7, FR-187-AC-8): the behaviour table. Each route reads an
//! undefined conjunction, a refused one and a postcondition conjunction in
//! the same way: an undefined one refutes with that route's
//! `UndefinedEvaluation`, a refused one never refutes and never proves.
//!
//! The table is spread over the test binaries that hold each route's
//! fixtures:
//!
//! | Route | Rows |
//! | --- | --- |
//! | exact DTMC / MDP | `ue6_exact.rs` (FR-196-AC-21) |
//! | statistical bounded / long-run | `ue6_statistical.rs` (FR-189-AC-21, AC-5) |
//! | refinement concrete / abstract | `ue6_ref.rs` (FR-142-AC-9, FR-144-AC-6) |
//! | closed hyper, hyper single | `hyper_ue6.rs` (FR-173-AC-7) |
//! | state graph (explore.rs), safety (check.rs), liveness (liveness.rs) | this file |
//!
//! Omission is caught here, by route: a route that drops an arm fails its
//! row. The source scan (`ue6_routes_scan`) finds a re-derived pair, not an
//! omitted arm.

use filament_semantic_value::checking::CheckMode;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::{
    CounterexampleKind, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome, OpenCause,
    StateGraphOutcome, UndefinedLocus,
};
use ix_trace_rs::trace;
use serde_json::json;

use crate::counter::document;
use crate::graph_world::counter_kernel_world;
use crate::liveness_support::fixture_in_mode;
use crate::model_world::{self, Atom, Clause, Letters, World, INFINITE};
use crate::state_graph::{no_samples, run};

const DIVISION_BY_ZERO: UndefinedCause =
    UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero);

/// Functions of the counter models: `q` has no value at 0, `narrow` is
/// refused at 3.
const FUNCTIONS: &str = "function q using v(x: Integer): Integer pure { 6 mod x }\n\
     function narrow using v(n: Integer): Int[0, 2] pure { n }\n";

/// The counter contract (`inc` below 3) with `guard` as a second `pre`
/// clause `Guard2` (sorting after `CanInc`, so it is read where `CanInc`
/// holds, values 0 to 2) over the model alias `alias`.
fn contract(alias: &str, guard: &str) -> String {
    format!(
        "pre CanInc using v on {alias}::Counter::inc {{ self.value < 3 }}\n\
         post Inc using v on {alias}::Counter::inc {{ self.value - pre(self.value) = 1 }}\n\
         pre Guard2 using v on {alias}::Counter::inc {{ {guard} }}\n"
    )
}

/// `q(2 - value)` has no value at value 2.
const UNDEFINED_GUARD: &str = "q(2 - self.value) >= 0";
/// `narrow(value + 1)` is refused at value 2 (3 is outside `Int[0, 2]`).
const REFUSED_GUARD: &str = "narrow(self.value + 1) >= 0";

// ---- state graph (explore.rs) ----

fn graph_run(
    extra: &str,
) -> (
    crate::graph_world::World,
    fsl_analyze::model_check::StateGraphRun,
) {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let body = format!("{extra}possible AtThree using v over (c: C::Counter) {{ c.value = 3 }}\n");
    let world = counter_kernel_world("", &body);
    let result = run(
        world.request(&["c"], vec![world.item("AtThree")], no_samples()),
        &mut graph_output_owner,
    );
    (world, result)
}

/// FR-187-AC-7: an undefined `pre` conjunction at the reachable value 2
/// refutes the state-graph item: `Undefined`, locus the clause, transition
/// `inc`, cause division by zero, the stem the two steps 0 to 2.
#[trace("FR-187-AC-7")]
#[test]
fn ue6_state_graph_undefined_guard_refutes() {
    let (_world, result) =
        graph_run("pre Guard2 using v on C::Counter::inc { remainder(2 - self.value) >= 0 }\n");
    let StateGraphOutcome::Undefined { stem, undefined } = &result.items[0][0].outcome else {
        panic!("UE-6: {:?}", result.items[0][0].outcome);
    };
    assert_eq!(stem.steps.len(), 2);
    assert!(undefined.locus.is_some());
    assert_eq!(
        undefined.transition.as_ref(),
        Some(&stem.steps[1].transition)
    );
    assert_eq!(undefined.cause, DIVISION_BY_ZERO);
}

/// FR-187-AC-7: an undefined `post` conjunction (no guard, `guard_of` none)
/// at the candidate value 3 of the state value 2 refutes the item without
/// deadlock freedom: `Undefined`, no transition.
#[trace("FR-187-AC-7")]
#[test]
fn ue6_state_graph_undefined_postcondition_refutes() {
    let (_world, result) =
        graph_run("post Post2 using v on C::Counter::inc { remainder(3 - self.value) >= 0 }\n");
    let StateGraphOutcome::Undefined { stem, undefined } = &result.items[0][0].outcome else {
        panic!("UE-6: {:?}", result.items[0][0].outcome);
    };
    assert_eq!(stem.steps.len(), 2);
    assert!(undefined.locus.is_some());
    assert_eq!(undefined.transition, None);
    assert_eq!(undefined.cause, DIVISION_BY_ZERO);
}

/// FR-187-AC-7: the state graph reports the first undefined conjunction of
/// the expansion in the order the expansion records them (ADR-018 UE-4,
/// UE-6), whether it is a postcondition or a precondition. Two objects, `a`
/// at 1 and `b` at 2, in one state: `a`'s only transition has the candidate
/// 2, at which the postcondition `Ratio` (`2 div (2 - value)`) has no value;
/// `b`'s only transition has no value at its precondition `Guard` (value 2).
/// `a` comes before `b`, so the refutation is `a`'s postcondition: no
/// transition, where the earlier rule (the first undefined precondition)
/// named `b`'s `inc`. The stem is empty: the state is the initial one.
#[trace("FR-187-AC-7")]
#[test]
fn ue6_state_graph_first_undefined_is_a_postcondition_before_a_guard() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = crate::graph_world::config_kernel_world_over(
        "pre Guard using v on Config::ConfigVersion::attemptUpdate { \
         quotient(2 - self.versionNumber) >= 0 }\n\
         post Ratio using v on Config::ConfigVersion::attemptUpdate { \
         quotient(2 - self.versionNumber) >= 0 }\n",
        crate::graph_world::REACHES_THREE,
        &["a", "b"],
        &[vec![1, 2]],
    );
    let mut result = run(
        world.request(&["a", "b"], vec![world.item("ReachesThree")], no_samples()),
        &mut graph_output_owner,
    );
    let StateGraphOutcome::Undefined { stem, undefined } = &result.items[0][0].outcome else {
        panic!("UE-6: {:?}", result.items[0][0].outcome);
    };
    assert!(stem.steps.is_empty());
    assert!(undefined.locus.is_some());
    assert_eq!(undefined.transition, None);
    assert_eq!(undefined.cause, DIVISION_BY_ZERO);
}

/// FR-187-AC-8: a refused `pre` conjunction at value 2 opens that node
/// `UndecidedSuccessor`; the item is not refuted.
#[trace("FR-187-AC-8")]
#[test]
fn ue6_state_graph_refused_guard_stays_open() {
    let (_world, result) =
        graph_run("pre Guard2 using v on C::Counter::inc { narrow(self.value + 1) >= 0 }\n");
    let outcome = &result.items[0][0].outcome;
    assert!(
        !matches!(outcome, StateGraphOutcome::Undefined { .. }),
        "V-6: {outcome:?}"
    );
    assert!(result
        .graph
        .open
        .values()
        .any(|cause| *cause == OpenCause::UndecidedSuccessor));
}

// ---- safety (check.rs) ----

fn safety(guard: &str) -> (World, ModelCheckOutcome) {
    safety_with(&contract("M", guard))
}

fn safety_with(contract: &str) -> (World, ModelCheckOutcome) {
    let world = World::with_kernel_functions(
        model_world::counter(),
        contract,
        FUNCTIONS,
        INFINITE,
        &[Clause {
            activation: "on origin",
            formula: "always holds(true)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let atoms: Vec<Atom> = vec![Box::new(|_, _| Some(true))];
    let letters = Letters::new(world.clause(0), atoms);
    let selections = crate::fill::tcb_01_event_position_selection(&world.package);
    let root = crate::route::TestRoot::new();
    let outcome = check_model(
        ModelCheckRequest {
            native_execution_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &selections,
            subject: world.subject(&["c"]),
            item: ModelCheckItem::Clause {
                clause: world.clause(0),
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut root.exec(),
    )
    .expect("checked");
    (world, outcome)
}

/// FR-187-AC-7: safety over the same model refutes at position 2 with the
/// contract clause as locus.
#[trace("FR-187-AC-7")]
#[test]
fn ue6_safety_undefined_guard_refutes() {
    let (world, outcome) = safety(UNDEFINED_GUARD);
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("UE-6: {outcome:?}");
    };
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("an undefined evaluation: {counterexample:?}");
    };
    assert_eq!(evaluation.site.position, 2);
    assert_eq!(
        evaluation.site.locus,
        UndefinedLocus::Contract("Guard2".to_owned())
    );
    assert_eq!(evaluation.cause, DIVISION_BY_ZERO);
    let values: Vec<i64> = world
        .positions(&["c"], counterexample)
        .iter()
        .map(|state| world.extra.domain.integer(state, "c", "value"))
        .collect();
    assert_eq!(values, [0, 1, 2]);
}

/// FR-187-AC-8: a refused conjunction at value 2 neither refutes nor proves.
#[trace("FR-187-AC-8")]
#[test]
fn ue6_safety_refused_guard_is_neither_refuted_nor_proved() {
    let (_world, outcome) = safety(REFUSED_GUARD);
    assert!(
        !matches!(
            outcome,
            ModelCheckOutcome::Violated { .. } | ModelCheckOutcome::Holds { .. }
        ),
        "V-6: {outcome:?}"
    );
}

// ---- liveness (liveness.rs) ----

fn liveness(guard: &str) -> (crate::liveness_support::Fixture, ModelCheckOutcome) {
    liveness_with(&contract("M", guard))
}

fn liveness_with(contract: &str) -> (crate::liveness_support::Fixture, ModelCheckOutcome) {
    let body = format!("{FUNCTIONS}{contract}");
    let fixture = fixture_in_mode(
        document(false),
        &body,
        "",
        "always eventually holds(c.value = 0)",
        &[("c", 0)],
        CheckMode::Kernel,
    );
    let outcome = fixture.decide(|value| Some(value == 0)).expect("checked");
    (fixture, outcome)
}

/// FR-187-AC-7: liveness refutes with the contract clause at position 2.
#[trace("FR-187-AC-7")]
#[test]
fn ue6_liveness_undefined_guard_refutes() {
    let (fixture, outcome) = liveness(UNDEFINED_GUARD);
    let counterexample = crate::liveness_support::violated(&outcome);
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("an undefined evaluation: {counterexample:?}");
    };
    assert_eq!(evaluation.site.position, 2);
    assert_eq!(
        evaluation.site.locus,
        UndefinedLocus::Contract("Guard2".to_owned())
    );
    assert_eq!(evaluation.cause, DIVISION_BY_ZERO);
    assert_eq!(fixture.values(counterexample, "c"), [0, 1, 2]);
}

/// FR-187-AC-8: a refused conjunction at value 2 neither refutes nor proves.
#[trace("FR-187-AC-8")]
#[test]
fn ue6_liveness_refused_guard_is_neither_refuted_nor_proved() {
    let (_fixture, outcome) = liveness(REFUSED_GUARD);
    assert!(
        !matches!(
            outcome,
            ModelCheckOutcome::Violated { .. } | ModelCheckOutcome::Holds { .. }
        ),
        "V-6: {outcome:?}"
    );
}

// ---- undefined beats refused (both in one expansion) ----

/// Two `post` clauses for one candidate: `undefined` has no value at the
/// candidate value 3 of state value 2, `refused` is refused there. A
/// postcondition's findings come in clause-name order, so the two names
/// choose which comes first.
fn both(alias: &str, undefined: &str, refused: &str) -> String {
    let divide = if alias == "C" { "remainder" } else { "q" };
    format!(
        "post {undefined} using v on {alias}::Counter::inc {{ {divide}(3 - self.value) >= 0 }}\n\
         post {refused} using v on {alias}::Counter::inc {{ narrow(self.value) >= 0 }}\n"
    )
}

/// The clause names `(undefined, refused)` for each finding order.
const ORDERS: [(&str, &str); 2] = [("PostA", "PostB"), ("PostB", "PostA")];

/// FR-187-AC-7: state graph, an undefined and a refused postcondition
/// conjunction at the same candidate, in either order, refute with the
/// undefined one.
#[trace("FR-187-AC-7")]
#[test]
fn ue6_state_graph_undefined_beats_refused_in_either_order() {
    for (undefined, refused) in ORDERS {
        let (world, result) = graph_run(&both("C", undefined, refused));
        let StateGraphOutcome::Undefined {
            stem,
            undefined: site,
        } = &result.items[0][0].outcome
        else {
            panic!(
                "UE-6 ({undefined} first?): {:?}",
                result.items[0][0].outcome
            );
        };
        assert_eq!(stem.steps.len(), 2);
        assert_eq!(site.transition, None);
        let root = crate::route::TestRoot::new();
        let exec = root.exec();
        assert_eq!(
            site.locus,
            Some(
                crate::state_graph::system(&world, &["c"])
                    .state_clause_locus(undefined, &exec)
                    .expect("the clause locus reads within the fixture bounds")
                    .expect("the undefined clause has a locus"),
            )
        );
    }
}

/// FR-187-AC-7: safety, as the state graph.
#[trace("FR-187-AC-7")]
#[test]
fn ue6_safety_undefined_beats_refused_in_either_order() {
    for (undefined, refused) in ORDERS {
        let (_world, outcome) = safety_with(&format!(
            "{}{}",
            contract("M", "true"),
            both("M", undefined, refused)
        ));
        let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
            panic!("UE-6: {outcome:?}");
        };
        let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
            panic!("an undefined evaluation: {counterexample:?}");
        };
        assert_eq!(evaluation.site.position, 2);
        assert_eq!(
            evaluation.site.locus,
            UndefinedLocus::Contract(undefined.to_owned())
        );
    }
}

/// FR-187-AC-7: liveness, as the state graph.
#[trace("FR-187-AC-7")]
#[test]
fn ue6_liveness_undefined_beats_refused_in_either_order() {
    for (undefined, refused) in ORDERS {
        let (_fixture, outcome) = liveness_with(&format!(
            "{}{}",
            contract("M", "true"),
            both("M", undefined, refused)
        ));
        let counterexample = crate::liveness_support::violated(&outcome);
        let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
            panic!("an undefined evaluation: {counterexample:?}");
        };
        assert_eq!(evaluation.site.position, 2);
        assert_eq!(
            evaluation.site.locus,
            UndefinedLocus::Contract(undefined.to_owned())
        );
    }
}

// ---- the carrier at ModelSystem (FR-187-AC-7, FR-187-AC-8) ----

/// What `actions` and `weighted_steps` return at the counter's value-2
/// state of a model with `contract` and a workload that weights `inc`: the
/// `UndecidedSuccessor` of each, which must be the same.
fn undecided_at_two(contract: &str) -> fsl_eval::simulation::model::UndecidedSuccessor {
    use fsl_eval::simulation::model::Unsteppable;
    let world = counter_kernel_world(
        "",
        &format!("{contract}workload Steady on C {{ weight Counter::inc = 1; }}\n"),
    );
    let system = crate::state_graph::system(&world, &["c"]);
    let (states, _) = crate::state_graph::reachable(&world, &["c"]);
    let state = states
        .values()
        .find(|state| world.value(state, "c", "value") == 2)
        .expect("the counter reaches 2");
    let by_actions = system
        .actions(state, &mut crate::route::TestRoot::new().exec())
        .expect("expands")
        .expect_err("a stopped state");
    let workload = system
        .input()
        .probabilistic
        .workload("Steady")
        .expect("declared");
    let Ok(Err(Unsteppable::UndecidedSuccessor(by_steps))) =
        system.weighted_steps(state, workload, &mut crate::route::TestRoot::new().exec())
    else {
        panic!("weighted_steps gives an UndecidedSuccessor");
    };
    assert_eq!(by_actions, by_steps);
    by_actions
}

/// FR-187-AC-7: at a state where one contract conjunction has no value and
/// another is refused, in either clause-name order, `actions` and
/// `weighted_steps` return an `UndecidedSuccessor` whose `undefined` names
/// the undefined clause, no guarded transition (a postcondition) and the
/// division by zero.
#[trace("TC-622", "FR-187-AC-7")]
#[test]
fn ue6_model_system_names_the_undefined_conjunction_in_either_order() {
    for (undefined, refused) in ORDERS {
        let carried = undecided_at_two(&both("C", undefined, refused));
        let site = carried.undefined.expect("the undefined conjunction");
        assert_eq!(site.clause, undefined);
        assert_eq!(site.guard_of, None);
        assert_eq!(site.cause, DIVISION_BY_ZERO);
    }
}

/// FR-187-AC-8: at a state where the only stopped conjunction is refused,
/// `actions` and `weighted_steps` return an `UndecidedSuccessor` whose
/// `undefined` is `None`.
#[trace("TC-622", "FR-187-AC-8")]
#[test]
fn ue6_model_system_refused_only_carries_no_undefined_contract() {
    let carried =
        undecided_at_two("post Post2 using v on C::Counter::inc { narrow(self.value) >= 0 }\n");
    assert_eq!(carried.undefined, None);
}

// ---- source scan ----

/// Scan the evaluator, analyzer, explicit producer and every replay source root.
fn sources() -> Vec<(String, String)> {
    fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).expect("a source directory") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                out.push(path);
            }
        }
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut files = Vec::new();
    for krate in [
        "fsl-eval",
        "fsl-analyze",
        "fsl-engine-explicit",
        "fsl-replay",
        "fsl-replay-base",
        "fsl-replay-spine",
        "fsl-replay-certificate-check",
    ] {
        walk(&root.join(krate).join("src"), &mut files);
    }
    files.sort();
    files
        .into_iter()
        .map(|path| {
            let relative = path
                .strip_prefix(&root)
                .expect("under the workspace")
                .to_string_lossy()
                .replace('\\', "/");
            let text = std::fs::read_to_string(&path).expect("a UTF-8 source file");
            (relative, text)
        })
        .collect()
}

/// The functions of `text` that read an expansion's findings for both halves
/// of the rule: each is `(name, body)`, a body running from its `fn` line to
/// the next one. A function that names one of the undefined readers and
/// `is_refused_contract` has re-derived the pair.
fn pair_functions(text: &str) -> Vec<String> {
    const UNDEFINED: [&str; 3] = [
        // Named without the call parenthesis, so the path form
        // `.find_map(ModelFinding::undefined_contract)` is caught too.
        "undefined_contract",
        "undefined_protocol_expression",
        "undefined_finding",
    ];
    let mut found = Vec::new();
    let mut name = String::new();
    let mut body = String::new();
    let flush = |name: &str, body: &str, found: &mut Vec<String>| {
        if !name.is_empty()
            && body.contains("is_refused_contract")
            && UNDEFINED.iter().any(|reader| body.contains(reader))
        {
            found.push(name.to_owned());
        }
    };
    for line in text.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("//") {
            continue;
        }
        let signature = trimmed
            .split_once("fn ")
            .filter(|(before, _)| {
                before.split_whitespace().all(|word| {
                    matches!(word, "pub" | "const" | "async" | "unsafe") || word.starts_with("pub(")
                })
            })
            .map(|(_, rest)| {
                rest.chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect::<String>()
            });
        if let Some(next) = signature.filter(|next| !next.is_empty()) {
            flush(&name, &body, &mut found);
            name = next;
            body.clear();
        }
        body.push_str(line);
        body.push('\n');
    }
    flush(&name, &body, &mut found);
    found
}

/// Functions that name an undefined reader and `is_refused_contract` without
/// being a second copy of the precedence: a union ("undefined or refused",
/// no precedence), listed with the reason. Entries are `(file, function)`.
const UNIONS: &[(&str, &str)] = &[
    // Each of the six asks "is any conjunction undefined or refused", to
    // decide whether successors are known; none picks between the two.
    (
        "fsl-engine-explicit/src/model_check/liveness.rs",
        "successors",
    ),
    (
        "fsl-engine-explicit/src/model_check/hyper/single.rs",
        "witness",
    ),
    ("fsl-eval/src/hyper/product.rs", "leaves_successors_unknown"),
    ("fsl-eval/src/hyper/joint.rs", "stepping"),
    // Replay's own readers stay independent of the producers (FR-1051).
    (
        "fsl-replay-certificate-check/src/certificate/state_graph.rs",
        "explore",
    ),
    (
        "fsl-replay-certificate-check/src/model_check/hyper_replay.rs",
        "drops_a_member",
    ),
];

/// The functions among `files` (`(path, text)` pairs) that re-derive the
/// precedence and are listed nowhere, and the entries of `allowed` that no
/// function matched: a stale entry would let a copy back in unseen. A
/// function matches an entry by its exact workspace-relative file and its
/// name; a second pair inside an already listed function is not seen.
fn scan(files: &[(String, String)], allowed: &[&[(&str, &str)]]) -> (Vec<String>, Vec<String>) {
    let mut copies = Vec::new();
    let mut matched = std::collections::BTreeSet::new();
    for (file, text) in files {
        if file.ends_with("simulation/model/guard.rs") {
            continue;
        }
        for function in pair_functions(text) {
            let entry = allowed.iter().flat_map(|list| list.iter()).find(
                |(allowed_file, allowed_function)| {
                    file == allowed_file && function == *allowed_function
                },
            );
            match entry {
                Some(entry) => {
                    matched.insert(*entry);
                }
                None => copies.push(format!("{file}::{function}")),
            }
        }
    }
    let stale = allowed
        .iter()
        .flat_map(|list| list.iter())
        .filter(|entry| !matched.contains(*entry))
        .map(|(file, function)| format!("{file}::{function}"))
        .collect();
    (copies, stale)
}

/// FR-187-AC-7, FR-187-AC-8: no function outside `guard.rs` re-derives the
/// undefined-before-refused rule. A new copy of the pair, or a new route
/// that re-derives it, fails here; so does a list entry that matches no
/// function. The scan finds a re-derived pair; it cannot find a site that
/// omits an arm (refused handled, undefined forgotten): the behaviour table
/// above covers omission, one row per route.
#[trace("FR-187-AC-7", "FR-187-AC-8")]
#[test]
fn ue6_routes_scan_no_site_re_derives_the_precedence() {
    let (copies, stale) = scan(&sources(), &[UNIONS]);
    assert!(
        copies.is_empty(),
        "these functions re-derive undefined-before-refused; read the findings through \
         `guard_stop` (or list a union with its reason): {copies:#?}"
    );
    assert!(
        stale.is_empty(),
        "these list entries match no function (renamed, or adopted: remove them): {stale:#?}"
    );
}

/// FR-187-AC-7, FR-187-AC-8: the scan itself turns red on a hand-written
/// pair in an unlisted function, and on a list entry that matches nothing;
/// a listed function and a function that only names one reader do not.
#[trace("FR-187-AC-7", "FR-187-AC-8")]
#[test]
fn ue6_routes_scan_reports_a_hand_written_pair_and_a_stale_entry() {
    let pair = "fn hand_written(findings: &[F]) {\n\
                let u = findings.iter().find_map(F::undefined_contract);\n\
                let r = findings.iter().any(F::is_refused_contract);\n}\n";
    let reader_only = "fn reads(f: &F) { f.undefined_contract(); }\n";
    let files = vec![
        ("fsl-eval/src/a.rs".to_owned(), pair.to_owned()),
        ("fsl-eval/src/b.rs".to_owned(), reader_only.to_owned()),
    ];
    let (copies, stale) = scan(&files, &[]);
    assert_eq!(copies, vec!["fsl-eval/src/a.rs::hand_written".to_owned()]);
    assert!(stale.is_empty());
    let listed: &[(&str, &str)] = &[
        ("fsl-eval/src/a.rs", "hand_written"),
        ("fsl-eval/src/a.rs", "renamed"),
        ("other/fsl-eval/src/a.rs", "hand_written"),
    ];
    let (copies, stale) = scan(&files, &[listed]);
    assert!(copies.is_empty());
    assert_eq!(
        stale,
        vec![
            "fsl-eval/src/a.rs::renamed".to_owned(),
            "other/fsl-eval/src/a.rs::hand_written".to_owned()
        ]
    );
}
