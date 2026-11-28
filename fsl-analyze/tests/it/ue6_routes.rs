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

use filament_exact::Cancel;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::{
    CounterexampleKind, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome, OpenCause,
    StateGraphOutcome, UndefinedLocus,
};
use ix_trace_rs::trace;
use serde_json::json;

use crate::counter::{document, UNLIMITED};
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
    let body = format!("{extra}possible AtThree using v over (c: C::Counter) {{ c.value = 3 }}\n");
    let world = counter_kernel_world("", &body);
    let result = run(world.request(&["c"], vec![world.item("AtThree")], no_samples()));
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
    assert_eq!(undefined.transition, Some(stem.steps[1].transition.clone()));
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
    let world = World::with_kernel_functions(
        model_world::counter(),
        &contract("M", guard),
        FUNCTIONS,
        INFINITE,
        &[Clause {
            activation: "on origin",
            formula: "always holds(true)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let atoms: Vec<Atom> = vec![Box::new(|_, _| Some(true))];
    let letters = Letters::new(&world.clauses[0], atoms);
    let selections = crate::fill::tcb_01_event_position_selection(&world.package);
    let outcome = check_model(
        ModelCheckRequest {
            workers: 1,
            temporal_clock_selections: &selections,
            subject: world.subject(&["c"], UNLIMITED),
            item: ModelCheckItem::Clause {
                clause: &world.clauses[0],
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &Cancel::new(),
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
        .map(|state| world.domain.integer(state, "c", "value"))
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
    let body = format!("{FUNCTIONS}{}", contract("M", guard));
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
