// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-177 (TC-602), FR-184 (TC-609): EN-1 checks a forall-exists safety
//! hyperproperty by witness sets, on ADR-023 section 8.2's `Opaque` over the
//! vault of section 8 (`crate::hyper_world`).
//!
//! Every expected verdict below is derived by hand from the vault's two
//! transition relations (leaky `l = i xor h`, secure `l = i`; `h` never
//! changes) and from the witness-set product's definition (ADR-023 HC-2).
//! The tests that read the product itself explore it through
//! `fsl-eval`'s `WitnessProduct` and the engine's own retained graph.
//!
//! The replay of a `WitnessExhausted` counterexample, which recomputes the
//! witness sets (FR-183, TC-608), and of an `Undefined` one with an existential
//! path (FR-183-AC-6) are tested here beside the runs that produce them.
//!
//! Not claimed here: FR-184-AC-3 (`max_relation_tuples` on FR-179's `Det`),
//! which needs the HP-1 engine.

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, CancelCause, Undefined};
use fsl_analyze::model_check::{HyperRefusal, ModelCheckRefusal};
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{
    HyperLetters, MatchReading, ParameterBinding, Property, StepLabel, StepMatch,
};
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::temporal::{AtomReading, UndefinedCause};
use fsl_replay::{
    HyperCounterexampleKind, HyperLocus, HyperOutcome, HyperStep, IncompleteCause,
    InconclusiveCause, ModelCheckLimit, ModelCheckLimits, ModelTraceObservation, ModelTraceRefusal,
    ModelTraceSettlement, ModelTraceValue, ReplayRefusal, TerminalValue, UndecidedCause,
    DEFAULT_MAX_RELATION_TUPLES, DEFAULT_MAX_WITNESS_SET,
};
use ix_trace_rs::trace;

pub(crate) use crate::hyper_support::KERNEL_MOD_FUNCTION;
use crate::hyper_support::{input, inputs, positions, refuted};
use crate::hyper_world::{assert_hyper_division_refused, high, low, opaque, Vault, World, STARTS};

/// The clause of FR-177's third criterion: two existential variables and no universal one.
const TWO_EXISTENTIAL: &str = "hyper Hidden using inf over behaviours (v: V::Vault) \
     exists trace b of V exists trace c of V \
     match { b.step.Vault::step.i = c.step.Vault::step.i } \
     { holds(v.h @ b != v.h @ c) and always holds(v.l @ b = v.l @ c) }";

fn leaky() -> World {
    World::new(Vault::Leaky, false, &STARTS, &opaque(""))
}

fn secure() -> World {
    World::new(Vault::Secure, false, &STARTS, &opaque(""))
}

/// The default limits with `max_witness_set` set to `members`.
fn witness_budget(members: u64) -> ModelCheckLimits {
    ModelCheckLimits {
        max_witness_set: members,
        ..ModelCheckLimits::default()
    }
}

fn run(world: &World, limits: ModelCheckLimits) -> HyperOutcome {
    world
        .run(limits, &Cancel::new())
        .expect("the run is not refused")
}

/// The `(h, l)` of each existential member of the witness set of `state`.
pub(crate) fn members(state: &fsl_eval::hyper::HyperState) -> Vec<(i64, i64)> {
    let Property::Witnesses(set) = &state.property else {
        panic!("an HP-3 state holds a witness set");
    };
    set.members()
        .iter()
        .map(|member| (high(&member.states()[0]), low(&member.states()[0])))
        .collect()
}

/// FR-177-AC-1: `Opaque` over the leaky vault. From `a = (0, 0)`, `X_0` is
/// `{((1, 0), g)}` and `X_1` is empty; the product has 6 reachable states,
/// the 2 initial ones with a singleton `X` and the 4 universal states with
/// `X` empty; the safety automaton has the two states `init` and `g`. The
/// item returns `Violated` with `WitnessExhausted{position: 1}` whose one
/// trace is `a`'s lasso `(0, 0) -step(0)-> (0, 0)` with loop entry 0.
#[trace("TC-602", "FR-177-AC-1")]
#[test]
fn the_leaky_vault_exhausts_the_witness_set_at_position_one() {
    let world = leaky();
    let explored = world.explore_witness();
    let states = explored.graph.states();
    assert_eq!(states.len(), 6);
    assert_eq!(explored.automaton_states, 2);
    let initial: Vec<_> = explored
        .graph
        .initial()
        .iter()
        .map(|id| {
            let state = &explored.states[id.index()];
            (
                (high(&state.components[0]), low(&state.components[0])),
                members(state),
            )
        })
        .collect();
    // `X_0` of `a = (0, 0)` holds the partner with the other secret, and of
    // `a = (1, 0)` the symmetric one.
    assert_eq!(initial, [((0, 0), vec![(1, 0)]), ((1, 0), vec![(0, 0)])]);
    let empty = explored
        .states
        .iter()
        .filter(|state| members(state).is_empty())
        .count();
    assert_eq!(
        empty, 4,
        "after one step every member has left the automaton"
    );
    assert!(explored
        .graph
        .states()
        .iter()
        .zip(&explored.states)
        .all(|(node, state)| node.depth == 0 || members(state).is_empty()));

    let outcome = run(&world, ModelCheckLimits::default());
    let HyperOutcome::Violated { stats, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    assert_eq!(stats.product_states, 6);
    let counterexample = refuted(outcome);
    assert_eq!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 1
        }
    );
    assert_eq!(counterexample.trace_position, 1);
    assert_eq!(counterexample.traces.len(), 1, "the universal trace alone");
    let trace = &counterexample.traces[0];
    assert_eq!((trace.variable.as_str(), trace.alias.as_str()), ("a", "V"));
    assert_eq!(trace.initial, 0, "from (0, 0)");
    assert_eq!(inputs(&counterexample, 0), [0]);
    assert_eq!(positions(&world, &counterexample, 0), [(0, 0), (0, 0)]);
}

/// `Opaque` with the always-equal conjunct written as a disjunction whose
/// first disjunct is a plain state test.
fn opaque_or() -> String {
    "hyper Opaque using inf over behaviours (v: V::Vault) \
     forall trace a of V exists trace b of V \
     match { a.step.Vault::step.i = b.step.Vault::step.i } \
     { holds(v.h @ a != v.h @ b) and (holds(v.l @ a = 1) or \
     always holds(v.l @ a = v.l @ b)) }"
        .to_owned()
}

/// QSL-923: both vaults start with `l = 0`, so at position 0 the state-test
/// disjunct `l @ a = 1` is false and the body is `Opaque`'s: the secure
/// vault keeps its singleton witness set and holds, and the leaky vault
/// exhausts the set at position 1. A translation that loses the `always`
/// disjunct has an empty witness set at once and refutes the secure vault.
#[trace("TC-602")]
#[test]
fn a_witness_body_with_a_state_test_disjunct_keeps_the_other_disjunct() {
    let secure = World::new(Vault::Secure, false, &STARTS, &opaque_or());
    let outcome = run(&secure, ModelCheckLimits::default());
    assert!(matches!(outcome, HyperOutcome::Holds { .. }), "{outcome:?}");

    let leaky = World::new(Vault::Leaky, false, &STARTS, &opaque_or());
    let counterexample = refuted(run(&leaky, ModelCheckLimits::default()));
    assert_eq!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 1
        }
    );
}

/// QSL-923: the body `always l @ b = 0 or (l @ b = 1 or l @ a = 1)` has a
/// disjunction of two state tests as an operand of the `or` with a temporal
/// formula. The secure vault has the partner behaviour `step(0)` forever, so
/// the body holds for every `a`; the translation refused it with a fault
/// because the negation of `l @ b = 1 or l @ a = 1` was never built.
#[trace("TC-602")]
#[test]
fn a_witness_body_with_a_nested_state_disjunction_is_decided() {
    let clause = "hyper Possible using inf over behaviours (v: V::Vault) \
         forall trace a of V exists trace b of V \
         { (always holds(v.l @ b = 0)) or (holds(v.l @ b = 1) or holds(v.l @ a = 1)) }";
    let world = World::new(Vault::Secure, false, &STARTS, clause);
    let outcome = run(&world, ModelCheckLimits::default());
    assert!(matches!(outcome, HyperOutcome::Holds { .. }), "{outcome:?}");
}

/// FR-177-AC-2: `Opaque` over the secure vault. Every reachable universal
/// state `(h, l)` has `X = {((1 - h, l), g)}`, the product has 4 states, and
/// the item returns `Holds`.
#[trace("TC-602", "FR-177-AC-2")]
#[test]
fn the_secure_vault_keeps_a_singleton_witness_set_over_four_states() {
    let world = secure();
    let explored = world.explore_witness();
    let states = explored.graph.states();
    assert_eq!(states.len(), 4);
    let mut seen = Vec::new();
    for state in &explored.states {
        let universal = (high(&state.components[0]), low(&state.components[0]));
        assert_eq!(
            members(state),
            [(1 - universal.0, universal.1)],
            "X of {universal:?}"
        );
        seen.push(universal);
    }
    seen.sort_unstable();
    assert_eq!(seen, [(0, 0), (0, 1), (1, 0), (1, 1)]);

    let outcome = run(&world, ModelCheckLimits::default());
    let HyperOutcome::Holds { stats, .. } = outcome else {
        panic!("expected the secure vault to hold, got {outcome:?}");
    };
    assert_eq!(stats.product_states, 4);
}

/// FR-177-AC-3: the `exists trace b of V exists trace c of V` clause (no
/// universal variable) holds over the secure vault and is violated over the
/// leaky one; with no universal variable the one universal tuple is the
/// empty tuple and every joint step is an existential one.
#[trace("TC-602", "FR-177-AC-3")]
#[test]
fn a_clause_with_no_universal_variable_holds_exactly_when_the_witness_set_never_empties() {
    let secure = World::new(Vault::Secure, false, &STARTS, TWO_EXISTENTIAL);
    let explored = secure.explore_witness();
    // `X_0` holds the two ordered pairs of distinct secrets with `l = 0`;
    // the one joint step, an existential one, takes both inputs, so `X_1`
    // holds those pairs at `l = 0` and at `l = 1` and carries them over.
    let sizes: Vec<_> = explored
        .graph
        .states()
        .iter()
        .enumerate()
        .map(|(index, _)| match &explored.states[index].property {
            Property::Witnesses(set) => set.members().len(),
            other => panic!("an HP-3 state holds a witness set, not {other:?}"),
        })
        .collect();
    assert_eq!(sizes, [2, 4]);
    let HyperOutcome::Holds {
        stats,
        certificates,
    } = run(&secure, ModelCheckLimits::default())
    else {
        panic!("the secure witness product holds");
    };
    assert!(
        !certificates.is_empty(),
        "a proof carries its closed product"
    );
    assert_eq!(
        stats,
        fsl_replay::RunStats {
            generated_model_initial_states: 0,
            constructed_protocol_initial_states: 0,
            product_states: 2,
            product_edges: 2,
            stutter_edges: 0,
            automaton_states: 2,
            depth: 1,
            bound_limited: 0,
            message_bound_limited: 0,
            instance_limited: 0,
        }
    );

    let leaky = World::new(Vault::Leaky, false, &STARTS, TWO_EXISTENTIAL);
    let counterexample = refuted(run(&leaky, ModelCheckLimits::default()));
    assert_eq!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 1
        }
    );
    assert!(counterexample.traces.is_empty(), "no universal variable");
}

/// FR-177-AC-4: `Opaque` over the leaky vault with `max_witness_set` 0
/// returns `Stopped(ResourceExhausted, MaxWitnessSet)` naming the limit and
/// its value, and the count the set would have reached; with the default it
/// returns AC-1's outcome.
#[trace("TC-602", "FR-177-AC-4")]
#[test]
fn a_witness_set_over_its_budget_stops_the_run() {
    let world = leaky();
    let none = witness_budget(0);
    let HyperOutcome::Stopped { stop, stats } = run(&world, none) else {
        panic!("a zero witness set budget stops the run");
    };
    assert_eq!(
        stop.setting,
        Some(fsl_replay::ModelCheckLimit::MaxWitnessSet.setting())
    );
    assert_eq!(stop.bound, Some(0));
    assert!(
        matches!(
            stop.needed.map(|needed| needed.amount),
            Some(filament_exact::Needed::Exact(1) | filament_exact::Needed::AtLeast(1))
        ),
        "{stop:?}"
    );
    assert_eq!(stats, fsl_replay::RunStats::default());
    let default = refuted(run(&world, ModelCheckLimits::default()));
    assert_eq!(
        default.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 1
        }
    );
}

/// the declared hyper existential-match divisor is unproved and is
/// refused at S3 at the divisor expression.
#[test]
fn an_unproved_existential_match_divisor_is_refused_at_s3() {
    let divided = " and (if present(b.step.Vault::step.i) then 1 mod value(b.step.Vault::step.i) \
                   else 0) = 0";
    assert_hyper_division_refused(&opaque(divided), "value(b.step.Vault::step.i)");
}

/// A `match` whose existential conjuncts are stopped, reading
/// everything else as the vault world does.
pub(crate) struct ExhaustedExistential<'w>(pub(crate) crate::hyper_world::Seams<'w>);

impl StepMatch for ExhaustedExistential<'_> {
    fn universal(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        self.0.universal(instance, steps, ctx)
    }

    fn existential(
        &self,
        _instance: &[ParameterBinding],
        _steps: &[StepLabel<'_>],
        _ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let root = crate::route::TestRoot::with_cancel(&cancel);
        let stop = root
            .exec()
            .begin_dispatch()
            .expect_err("a cancelled route stops the first dispatch");
        let stop =
            fsl_foundation::stop_record::StopRecord::from_kernel(stop, "storage.session_bytes")
                .expect("a cancellation is a stop");
        Err(fsl_eval::hyper::MatchIncomplete { conjunct: 0, stop })
    }
}

/// FR-177-AC-6: a `match` conjunct whose evaluation is stopped at the
/// first joint step propagates its cancellation and never becomes a verdict.
/// The members it leaves out would empty the set at the same joint position,
/// and the refused `match` ranks before that. The seam is a stub whose
/// `existential` returns a stop: no S3
/// lowering of a hyper `match` conjunct exists to call a function yet, so this
/// is the engine half of the criterion.
#[trace("TC-602", "FR-177-AC-6")]
#[test]
fn a_cancelled_existential_match_propagates_its_stop() {
    let world = secure();
    let seams = world.seams();
    let outcome = world
        .run_through(
            &seams,
            &ExhaustedExistential(world.seams()),
            ModelCheckLimits::default(),
            &Cancel::new(),
        )
        .expect("the run is not refused");
    assert!(
        matches!(
            outcome,
            HyperOutcome::Stopped { ref stop, .. }
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ),
        "the matcher cancellation propagates: {outcome:?}"
    );
}

/// an unproved universal-match divisor is refused at its divisor
/// expression during S3.
#[test]
fn an_undefined_universal_match_with_a_witness_ends_the_item_with_the_partners_path() {
    let divided = " and (if present(a.step.Vault::step.i) then 1 mod value(a.step.Vault::step.i) \
                   else 0) = 0";
    assert_hyper_division_refused(&opaque(divided), "value(a.step.Vault::step.i)");
}

/// A `match` whose universal conjunct has no value on any joint step.
struct UndefinedUniversal<'w>(crate::hyper_world::Seams<'w>);

impl StepMatch for UndefinedUniversal<'_> {
    fn universal(
        &self,
        _instance: &[ParameterBinding],
        _steps: &[StepLabel<'_>],
        _ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        Ok(MatchReading::Undefined {
            conjunct: 0,
            cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
        })
    }

    fn existential(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        self.0.existential(instance, steps, ctx)
    }
}

/// The same evaluation where the witness set is already empty: FR-177 and
/// FSpec FR-400 give the counterexample no existential path, so the engine
/// refuses to state one rather than invent it. From the one initial state the
/// two variables share the secret, `X_0` is empty and every universal step is
/// undefined, so no cycle and no earlier finding exists.
#[trace("TC-602")]
#[test]
fn an_undefined_universal_match_with_no_witness_is_refused_not_guessed() {
    let world = World::new(
        Vault::Secure,
        false,
        &STARTS[..1],
        &opaque(" and a.step.op != stutter"),
    );
    let refusal = world
        .run_through(
            &world.seams(),
            &UndefinedUniversal(world.seams()),
            ModelCheckLimits::default(),
            &Cancel::new(),
        )
        .expect_err("no existential path to state");
    assert!(
        matches!(
            refusal,
            ModelCheckRefusal::Hyper(HyperRefusal::NoPartnerPath)
        ),
        "{refusal:?}"
    );
}

/// μ_U undefined on `step(1)` from the second breadth-first layer on (the
/// fifth `μ_U` evaluation): the empty witness set at joint position 1 comes
/// strictly first, with `step(0)` at (0, 0) as its fair loop.
struct LateUndefined<'w> {
    seams: crate::hyper_world::Seams<'w>,
    calls: std::cell::Cell<usize>,
    /// How many `Undefined` readings the seam has returned.
    undefined: std::cell::Cell<usize>,
}

impl StepMatch for LateUndefined<'_> {
    fn universal(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        let calls = self.calls.get() + 1;
        self.calls.set(calls);
        let one = matches!(steps[0], StepLabel::Operation(step)
            if step.arguments().first().is_some_and(|argument| argument.contains("\"value\":\"1\"")));
        if calls >= 5 && one {
            self.undefined.set(self.undefined.get() + 1);
            return Ok(MatchReading::Undefined {
                conjunct: 0,
                cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
            });
        }
        self.seams.universal(instance, steps, ctx)
    }

    fn existential(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        self.seams.existential(instance, steps, ctx)
    }
}

/// FR-177 "Undefined and undetermined evaluation": the first finding in
/// canonical order wins. A universal `μ_U` with no value at joint position 2
/// (whose counterexample FR-177 could not state, or would state later) does
/// not replace the empty witness set at position 1.
#[trace("TC-602")]
#[test]
fn a_later_undefined_evaluation_does_not_replace_an_earlier_empty_witness_set() {
    let world = World::new(
        Vault::Leaky,
        false,
        &STARTS,
        &opaque(" and a.step.op != stutter"),
    );
    let matcher = LateUndefined {
        seams: world.seams(),
        calls: std::cell::Cell::new(0),
        undefined: std::cell::Cell::new(0),
    };
    let outcome = world
        .run_through(
            &world.seams(),
            &matcher,
            ModelCheckLimits::default(),
            &Cancel::new(),
        )
        .expect("the run is not refused");
    let counterexample = refuted(outcome);
    assert_eq!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 1
        }
    );
}

/// Reads the vault world's atoms, except that every atom has no value where
/// component `b` is in a state with `l = 1` (`at_start`: with `h = 1`).
struct UndefinedWhereB<'w> {
    seams: crate::hyper_world::Seams<'w>,
    at_start: bool,
}

impl HyperLetters for UndefinedWhereB<'_> {
    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &[ParameterBinding],
        states: &[&ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, fsl_eval::model_subject::AtomStop> {
        let partner = states[1];
        let undefined = if self.at_start {
            high(partner) == 1
        } else {
            low(partner) == 1
        };
        if undefined {
            return Ok(AtomReading::Undefined(UndefinedCause::Kernel(
                Undefined::DivisionByZero,
            )));
        }
        self.seams.atom(atom, instance, states, ctx)
    }
}

/// FR-177 "Undefined and undetermined evaluation": a letter with an atom that
/// has no value at a joint post-position ends the item there, with one path
/// per variable. Over the secure vault with every atom undefined where `b` has
/// `l = 1`, the first such position in canonical order is the one after
/// `step(1)` from `a = (0, 0)`, whose partner also took `step(1)`.
#[trace("TC-602")]
#[test]
fn a_letter_with_no_value_ends_the_item_with_a_path_for_the_partner() {
    let world = secure();
    let letters = UndefinedWhereB {
        seams: world.seams(),
        at_start: false,
    };
    let outcome = world
        .run_through(
            &letters,
            &world.seams(),
            ModelCheckLimits::default(),
            &Cancel::new(),
        )
        .expect("the run is not refused");
    let counterexample = refuted(outcome);
    let HyperCounterexampleKind::Undefined(undefined) = &counterexample.kind else {
        panic!("expected an undefined-evaluation counterexample");
    };
    assert!(matches!(undefined.locus, HyperLocus::Atom(_)));
    assert_eq!(undefined.position, 1);
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
    assert_eq!(counterexample.traces.len(), 2);
    assert_eq!(inputs(&counterexample, 0), [1]);
    assert_eq!(inputs(&counterexample, 1), [1]);
    assert_eq!(counterexample.traces[0].initial, 0);
    assert_eq!(counterexample.traces[1].initial, 1);
    assert_eq!(undefined.state_keys.len(), 2);
    for (index, expected) in undefined.state_keys.iter().enumerate() {
        let HyperStep::Model(step) = &counterexample.traces[index].steps[0] else {
            panic!("a model step");
        };
        assert_eq!(&step.post_state, expected);
    }
}

/// An atom with no value at joint position 0 ends the item there: no step on
/// either path, the partner being the initial state the atom was read at.
#[trace("TC-602")]
#[test]
fn a_letter_with_no_value_at_position_zero_ends_the_item_with_empty_paths() {
    let world = secure();
    let letters = UndefinedWhereB {
        seams: world.seams(),
        at_start: true,
    };
    let counterexample = refuted(
        world
            .run_through(
                &letters,
                &world.seams(),
                ModelCheckLimits::default(),
                &Cancel::new(),
            )
            .expect("the run is not refused"),
    );
    let HyperCounterexampleKind::Undefined(undefined) = &counterexample.kind else {
        panic!("expected an undefined-evaluation counterexample");
    };
    assert_eq!(undefined.position, 0);
    assert_eq!(counterexample.trace_position, 0);
    assert_eq!(counterexample.traces.len(), 2);
    assert!(counterexample
        .traces
        .iter()
        .all(|trace| trace.steps.is_empty()));
    assert_eq!(counterexample.traces[0].initial, 0);
    assert_eq!(
        counterexample.traces[1].initial, 1,
        "the partner from (1, 0)"
    );
}

/// FR-177 "Violation": the fairness filter is scoped to the universal
/// components. With `reset` always enabled, a weak fairness constraint on it
/// for `a` makes `a`'s loop take `reset`, so the lasso of AC-1 is no longer
/// fair and the counterexample is one whose loop does.
#[trace("TC-602")]
#[test]
fn a_universal_variables_fairness_set_shapes_the_lasso() {
    let clause = "hyper Opaque using inf over behaviours (v: V::Vault) \
         forall trace a of V fair weak V::Vault::reset; exists trace b of V \
         match { a.step.Vault::step.i = b.step.Vault::step.i } \
         { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }";
    let world = World::new(Vault::Leaky, true, &STARTS, clause);
    let counterexample = refuted(run(&world, ModelCheckLimits::default()));
    // The stem `step(0)` into the empty set, then the loop `reset`, which is
    // not the stem's last step, so the entry stays at 1.
    assert_eq!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 1,
            position: 1
        }
    );
    let operations: Vec<bool> = counterexample.traces[0]
        .steps
        .iter()
        .map(|step| match step {
            HyperStep::Model(step) => step.transition.operation().contains("/Vault/reset\""),
            HyperStep::TerminalStutter => panic!("the vault has no terminal state"),
        })
        .collect();
    assert_eq!(operations, [false, true]);
    assert_eq!(
        positions(&world, &counterexample, 0),
        [(0, 0), (0, 0), (0, 0)]
    );
}

/// ADR-023 HM-7 as FR-176 states it, for an HP-3 clause: a non-empty `μ_U`
/// that no universal behaviour satisfies is vacuous, never `Holds`.
#[trace("TC-602")]
#[test]
fn an_unsatisfiable_universal_match_is_vacuous() {
    let clause = "hyper Opaque using inf over behaviours (v: V::Vault) \
         forall trace a of V exists trace b of V \
         match { a.step.op = stutter and a.step.Vault::step.i = b.step.Vault::step.i } \
         { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }";
    let world = World::new(Vault::Secure, false, &STARTS, clause);
    let HyperOutcome::Undecided { cause, .. } = run(&world, ModelCheckLimits::default()) else {
        panic!("expected no decision");
    };
    assert_eq!(cause, UndecidedCause::VacuousMatch);
}

/// A cancelled run stops with its source and no limit.
#[trace("TC-602")]
#[test]
fn a_cancelled_run_stops_with_its_source() {
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let outcome = leaky()
        .run(ModelCheckLimits::default(), &cancel)
        .expect("the run is not refused");
    let HyperOutcome::Stopped { stop, .. } = outcome else {
        panic!("expected the run to be cancelled, got {outcome:?}");
    };
    assert_eq!(
        stop.cause,
        fsl_foundation::stop_record::StopCause::Cancelled
    );
    assert_eq!(stop.needed, None);
}

/// The same request run twice, as FR-176 states for HP-2, gives equal
/// gives equal outcomes.
#[trace("TC-602")]
#[test]
fn the_leaky_request_run_twice_gives_equal_outcomes() {
    let world = leaky();
    let first = run(&world, ModelCheckLimits::default());
    let second = run(&world, ModelCheckLimits::default());
    assert!(
        matches!((&first, &second), (HyperOutcome::Violated { counterexample: a, stats: sa }, HyperOutcome::Violated { counterexample: b, stats: sb }) if a.kind == b.kind && a.trace_position == b.trace_position && a.instance == b.instance && a.traces == b.traces && sa == sb)
    );
}

/// First half of FR-184's first criterion: a request that sets neither member runs
/// under 65,536 and 16,777,216, whatever the verdict: a proof, a refutation
/// and a stop. The terminal record that reports them marked as published
/// defaults is FR-182's and is not built, so the criterion is not tagged.
#[trace("TC-609")]
#[test]
fn a_request_that_sets_neither_budget_runs_under_the_published_defaults() {
    let defaults = ModelCheckLimits::default();
    assert_eq!(defaults.max_witness_set, 65_536);
    assert_eq!(defaults.max_relation_tuples, 16_777_216);
    assert_eq!(DEFAULT_MAX_WITNESS_SET, 65_536);
    assert_eq!(DEFAULT_MAX_RELATION_TUPLES, 16_777_216);
    assert_eq!(
        ModelCheckLimit::MaxWitnessSet.setting(),
        "model_check.max_witness_set"
    );
    assert_eq!(
        ModelCheckLimit::MaxRelationTuples.setting(),
        "model_check.max_relation_tuples"
    );
    assert!(matches!(
        run(&secure(), defaults),
        HyperOutcome::Holds { .. }
    ));
    assert!(matches!(
        run(&leaky(), defaults),
        HyperOutcome::Violated { .. }
    ));
    let mut tight = defaults;
    tight.limits.max_states = 3;
    assert!(matches!(
        run(&secure(), tight),
        HyperOutcome::Stopped { .. }
    ));
}

/// FR-184-AC-2: ADR-023 section 8.2's leaky `Opaque` with `max_witness_set` 0
/// stops with value 0, count 1 and no counterexample; with `max_witness_set` 1
/// it completes with FR-177-AC-1's outcome.
#[trace("TC-609", "FR-184-AC-2")]
#[test]
fn max_witness_set_stops_the_leaky_run_at_zero_and_completes_it_at_one() {
    let world = leaky();
    let zero = witness_budget(0);
    let HyperOutcome::Stopped { stop, .. } = run(&world, zero) else {
        panic!("expected the run to stop");
    };
    assert_eq!(stop.setting, Some(ModelCheckLimit::MaxWitnessSet.setting()));
    assert_eq!(stop.bound, Some(0));
    assert!(
        matches!(
            stop.needed.map(|needed| needed.amount),
            Some(filament_exact::Needed::Exact(1) | filament_exact::Needed::AtLeast(1))
        ),
        "{stop:?}"
    );

    let one = witness_budget(1);
    assert!(matches!(run(&world, one), HyperOutcome::Violated { .. }));
    assert!(matches!(run(&world, one), HyperOutcome::Violated { .. }));
}

/// FR-184 "Behavior": the budget counts the members of one set and stops when
/// a set would hold more. `X_0` of FR-177-AC-3's clause holds two members
/// (each ordered pair of distinct secrets) and `X_1` four: a budget of 1 stops
/// at count 2 in `X_0`, a budget of 2 at count 3 in `X_1`, and a budget of 4
/// completes. The run never continues past a reached budget.
#[trace("TC-609")]
#[test]
fn the_budget_counts_the_members_of_one_set() {
    let world = World::new(Vault::Secure, false, &STARTS, TWO_EXISTENTIAL);
    let one = witness_budget(1);
    let HyperOutcome::Stopped { stop, .. } = run(&world, one) else {
        panic!("expected the run to stop");
    };
    assert_eq!(stop.setting, Some(ModelCheckLimit::MaxWitnessSet.setting()));
    assert_eq!(stop.bound, Some(1));
    assert!(
        matches!(
            stop.needed.map(|needed| needed.amount),
            Some(filament_exact::Needed::Exact(2) | filament_exact::Needed::AtLeast(2))
        ),
        "{stop:?}"
    );

    let two = witness_budget(2);
    let HyperOutcome::Stopped { stop, .. } = run(&world, two) else {
        panic!("expected the run to stop");
    };
    assert_eq!(stop.setting, Some(ModelCheckLimit::MaxWitnessSet.setting()));
    assert_eq!(stop.bound, Some(2));
    assert!(
        matches!(
            stop.needed.map(|needed| needed.amount),
            Some(filament_exact::Needed::Exact(3) | filament_exact::Needed::AtLeast(3))
        ),
        "{stop:?}"
    );

    let four = witness_budget(4);
    assert!(matches!(run(&world, four), HyperOutcome::Holds { .. }));
}

/// The leaky `step`, enabled only while `l = 0`, and a `reset` that sets `l`
/// to 1 (and enabled only while `l = 0`): from `(0, 0)` a step can reach the
/// empty witness set in a state with
/// a `step(0)` loop on which `reset` is enabled and never taken, and both
/// moves lead on to the state `l = 1`, where neither is enabled.
const RESETTING: Vault = Vault::Custom(
    "pre Fresh using v on V::Vault::step { self.l = 0 }\n\
     post Step using v on V::Vault::step { (i = self.h and self.l = 0) or (i != self.h and self.l = 1) }\n\
     pre Ready using v on V::Vault::reset { self.l = 0 }\n\
     post Reset using v on V::Vault::reset { self.l = 1 }\n",
);

/// FR-177 "Violation": the counterexample is the lasso through the first
/// state whose witness set is empty, reaching its fair cycle by a connecting
/// path when the state is not on one. With weak fairness on `reset`, the
/// empty state after `step(0)` has only the unfair loop `step(0)`, so the
/// lasso goes on to the state `l = 1`, where `reset` is disabled and the
/// terminal stutter is fair; `position`
/// stays the joint position at which the set first empties, not the length of
/// the stem.
#[trace("TC-602")]
#[test]
fn the_lasso_reaches_its_fair_cycle_by_a_connecting_path() {
    let clause = "hyper Opaque using inf over behaviours (v: V::Vault) \
         forall trace a of V fair weak V::Vault::reset; exists trace b of V \
         match { a.step.Vault::step.i = b.step.Vault::step.i } \
         { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }";
    let world = World::new(RESETTING, true, &STARTS, clause);
    let counterexample = refuted(run(&world, ModelCheckLimits::default()));
    assert_eq!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 2,
            position: 1
        }
    );
    assert_eq!(counterexample.trace_position, 1);
    // The stem is `step(0)` into the empty set and one connecting step to
    // `l = 1`, where nothing is enabled; the loop is the terminal stutter.
    let steps = &counterexample.traces[0].steps;
    assert_eq!(steps.len(), 3);
    assert!(matches!(steps[0], HyperStep::Model(_)));
    assert!(matches!(steps[1], HyperStep::Model(_)));
    assert_eq!(steps[2], HyperStep::TerminalStutter);
}

/// Two instances of the clause, over two initial states that each hold a
/// vault `v` and a vault `w` with the same secret.
fn two_instances(vault: Vault, limits: &[(i64, i64)], conjuncts: &str) -> World {
    World::with_snapshots(
        vault,
        limits
            .iter()
            .map(|start| vec![("v", *start), ("w", *start)])
            .collect(),
        &["v", "w"],
        &opaque(conjuncts),
    )
}

/// a divisor over a `match` conjunct of a two-instance clause is
/// refused at S3.
#[trace("TC-602")]
#[test]
fn a_two_instance_match_divisor_is_refused_at_s3() {
    let divided = " and (if present(b.step.Vault::step.i) then 1 mod value(b.step.Vault::step.i) \
                   else 0) = 0";
    assert_hyper_division_refused(&opaque(divided), "value(b.step.Vault::step.i)");
}

/// FR-177-AC-11: with one initial state the two variables share the secret,
/// so instance `v` is violated at joint position 0 by an empty witness set.
/// The item takes it, and a `max_states` under which `v` alone is decided
/// returns it, whatever instance `w` would need.
#[trace("TC-3219", "FR-177-AC-11")]
#[test]
fn the_first_instances_violation_ends_the_search() {
    for max_depth in [None, Some(5)] {
        let mut world = two_instances(Vault::Secure, &[(0, 0)], "");
        world.extra.max_depth = max_depth;
        // The initial product state and its three successors, one for each of
        // `(1, 0)`, `(0, 1)` and the unchanged `(0, 0)`, decide instance `v`.
        for max_states in [4, 6, 9] {
            let mut limits = ModelCheckLimits::default();
            limits.limits.max_states = max_states;
            let counterexample = refuted(run(&world, limits));
            assert_eq!(
                counterexample.kind,
                HyperCounterexampleKind::WitnessExhausted {
                    loop_entry: 0,
                    position: 0
                },
                "max_states {max_states}"
            );
            assert_eq!(counterexample.instance, [("v".to_owned(), "v".to_owned())]);
        }
    }
}

/// A clause with two universal variables: the counterexample holds a trace for
/// each of them and none for the existential one, and the universal tuple is
/// two components of every product state.
#[trace("TC-602")]
#[test]
fn two_universal_variables_each_have_a_trace_in_the_counterexample() {
    let clause = "hyper Opaque using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace c of V exists trace b of V \
         match { a.step.Vault::step.i = b.step.Vault::step.i } \
         { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }";
    let world = World::new(Vault::Leaky, false, &STARTS, clause);
    let counterexample = refuted(run(&world, ModelCheckLimits::default()));
    assert_eq!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 1
        }
    );
    let variables: Vec<_> = counterexample
        .traces
        .iter()
        .map(|trace| trace.variable.as_str())
        .collect();
    assert_eq!(variables, ["a", "c"]);
    assert_eq!(counterexample.traces[0].steps.len(), 1);
    assert_eq!(counterexample.traces[1].steps.len(), 1);
    let explored = world.explore_witness();
    assert!(explored
        .states
        .iter()
        .all(|state| state.components.len() == 2));
}

/// `max_automaton_states` bounds the safety automaton of the witness product:
/// the two states `Opaque` needs do not fit in one.
#[trace("TC-602")]
#[test]
fn the_safety_automaton_stops_at_max_automaton_states() {
    let limits = ModelCheckLimits {
        max_automaton_states: 1,
        ..ModelCheckLimits::default()
    };
    let HyperOutcome::Stopped { stop, .. } = run(&leaky(), limits) else {
        panic!("expected the automaton to stop the run");
    };
    assert_eq!(
        stop.setting,
        Some(ModelCheckLimit::MaxAutomatonStates.setting())
    );
    assert_eq!(stop.bound, Some(1));
    assert_eq!(stop.needed, None);
}

/// The guarded vault with its division inside a Kernel-checked call.
pub(crate) const KERNEL_GUARDED: Vault = Vault::Custom(
    "pre Guard using v on V::Vault::step { q(1 - self.l + self.h) >= 0 }\n\
     post Step using v on V::Vault::step { (i = self.h and self.l = 0) or (i != self.h and self.l = 1) }\n",
);
/// A Kernel-checked division callable from Linked contracts.
pub(crate) const KERNEL_DIV_FUNCTION: &str =
    "function q using v(x: Integer): Integer pure { 1 div x }\n";

/// `Opaque` over [`KERNEL_GUARDED`] with a `match` that confines `a` to `step(0)`.
pub(crate) const GUARDED_CLAUSE: &str = "hyper Opaque using inf over behaviours (v: V::Vault) \
     forall trace a of V exists trace b of V \
     match { (if present(a.step.Vault::step.i) then value(a.step.Vault::step.i) else 0) = 0 \
     and b.step.op != stutter } \
     { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }";

/// The outcome is the undefined counterexample at joint position 1 whose
/// locus is the existential member's `Guard` conjunction, naming `b` alone,
/// with the division by zero as cause (ADR-018 UE-6).
fn assert_the_member_guard_refutes(outcome: HyperOutcome) {
    let counterexample = refuted(outcome);
    assert_eq!(counterexample.trace_position, 1);
    let HyperCounterexampleKind::Undefined(undefined) = counterexample.kind else {
        panic!("expected the undefined kind");
    };
    assert_eq!(undefined.position, 1);
    assert_eq!(undefined.locus, HyperLocus::Contract("Guard".to_owned()));
    assert_eq!(undefined.variables, [("b".to_owned(), "V".to_owned())]);
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
}

/// An existential member whose guard has no value refutes the item at the
/// member's tuple (ADR-018 UE-6). `a` takes only `step(0)`, so it never
/// reaches `(0, 1)`; its partner from `(0, 0)` takes `step(1)` there.
fn assert_an_existential_member_with_an_undefined_contract_refutes_the_item() {
    let world = World::new_with_kernel_function(
        KERNEL_GUARDED,
        false,
        &STARTS,
        GUARDED_CLAUSE,
        KERNEL_DIV_FUNCTION,
    );
    assert_the_member_guard_refutes(run(&world, ModelCheckLimits::default()));
}

/// A `μ_U` seam that refuses the universal `step(1)` transition.
struct RefuseStepOne<'w> {
    seams: crate::hyper_world::Seams<'w>,
}

impl StepMatch for RefuseStepOne<'_> {
    fn universal(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        let one = matches!(steps[0], StepLabel::Operation(step)
            if step.arguments().first().is_some_and(|argument| argument.contains("\"value\":\"1\"")));
        if one {
            Ok(MatchReading::Refused {
                conjunct: 0,
                outcome: fsl_eval::simulation::model::ClauseOutcome::NotBoolean,
            })
        } else {
            self.seams.universal(instance, steps, ctx)
        }
    }

    fn existential(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        self.seams.existential(instance, steps, ctx)
    }
}

/// A refused `μ_U` at joint position 2 does not hide the member's undefined
/// contract at position 1: the undefined counterexample is returned
/// (ADR-018 UE-6).
fn assert_a_refused_match_does_not_hide_the_undefined_contract() {
    let world = World::new_with_kernel_function(
        KERNEL_GUARDED,
        false,
        &STARTS,
        GUARDED_CLAUSE,
        KERNEL_DIV_FUNCTION,
    );
    let matcher = RefuseStepOne {
        seams: world.seams(),
    };
    let outcome = world
        .run_through(
            &world.seams(),
            &matcher,
            ModelCheckLimits::default(),
            &Cancel::new(),
        )
        .expect("the run is not refused");
    assert_the_member_guard_refutes(outcome);
}

/// FR-177-AC-7: the Linked precondition calls Kernel-checked `q`; its
/// division is undefined in the state `(0, 1)`. The item is refuted at
/// position 1, and a refused `μ_U` evaluation at position 2 gives the same
/// counterexample.
#[trace("TC-602", "FR-177-AC-7", "FR-495-AC-3", "FR-952-AC-1")]
#[test]
fn an_undefined_contract_at_position_one_comes_before_a_refused_match_at_position_two() {
    assert_an_existential_member_with_an_undefined_contract_refutes_the_item();
    assert_a_refused_match_does_not_hide_the_undefined_contract();
}

/// the same divisor refusal is reported for a clause with two
/// universal variables.
#[test]
fn a_two_universal_clause_with_an_unproved_divisor_is_refused_at_s3() {
    let clause = "hyper Opaque using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace c of V exists trace b of V \
         match { (if present(a.step.Vault::step.i) then 1 mod value(a.step.Vault::step.i) else 0) = 0 \
         and a.step.Vault::step.i = b.step.Vault::step.i } \
         { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }";
    assert_hyper_division_refused(clause, "value(a.step.Vault::step.i)");
}

/// Reads the vault world's atoms and `match`, except for one instance: with
/// `undefined_at_w`, the atoms of instance `w` have no value at position 0;
/// otherwise the atoms of the instance `silent` are all false, so no partner
/// survives position 0, and its `μ_U` has no value on any step.
struct PerInstance<'w> {
    seams: crate::hyper_world::Seams<'w>,
    undefined_at_w: bool,
    silent: &'static str,
}

impl HyperLetters for PerInstance<'_> {
    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &[ParameterBinding],
        states: &[&ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, fsl_eval::model_subject::AtomStop> {
        let key = instance[0].instance.key.as_str();
        if self.undefined_at_w && key == "w" {
            return Ok(AtomReading::Undefined(UndefinedCause::Kernel(
                Undefined::DivisionByZero,
            )));
        }
        if !self.undefined_at_w && key == self.silent {
            return Ok(AtomReading::False);
        }
        self.seams.atom(atom, instance, states, ctx)
    }
}

impl StepMatch for PerInstance<'_> {
    fn universal(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        if instance[0].instance.key == self.silent && !self.undefined_at_w {
            return Ok(MatchReading::Undefined {
                conjunct: 0,
                cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
            });
        }
        self.seams.universal(instance, steps, ctx)
    }

    fn existential(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        self.seams.existential(instance, steps, ctx)
    }
}

/// FR-177-AC-11: instance `v` is violated at position 0 by an empty witness
/// set (the vaults share their secret in the one initial state) and instance
/// `w` has an atom with no value at position 0. The item takes `v`'s, the
/// first refuted instance in order.
#[trace("TC-3219", "FR-177-AC-11")]
#[test]
fn a_later_undefined_atom_does_not_displace_the_first_refuted_instance() {
    let world = two_instances(Vault::Secure, &[(0, 0)], "");
    let both = PerInstance {
        seams: world.seams(),
        undefined_at_w: true,
        silent: "v",
    };
    let counterexample = refuted(
        world
            .run_through(&both, &both, ModelCheckLimits::default(), &Cancel::new())
            .expect("the run is not refused"),
    );
    assert_eq!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 0
        }
    );
    assert_eq!(counterexample.instance, [("v".to_owned(), "v".to_owned())]);
}

/// The first instance in order has a `μ_U` with no value over an empty
/// witness set: the refusal ends the item, although instance `w` would be
/// violated.
#[trace("TC-602", "FR-177-AC-12")]
#[test]
fn the_first_instances_refusal_ends_the_item() {
    let world = two_instances(Vault::Leaky, &[(0, 0), (1, 0)], " and a.step.op != stutter");
    let both = PerInstance {
        seams: world.seams(),
        undefined_at_w: false,
        silent: "v",
    };
    let refusal = world
        .run_through(&both, &both, ModelCheckLimits::default(), &Cancel::new())
        .expect_err("the undefined evaluation comes first");
    assert!(
        matches!(
            refusal,
            ModelCheckRefusal::Hyper(HyperRefusal::NoPartnerPath)
        ),
        "{refusal:?}"
    );
}

/// The model refusal of a refused replay.
fn refusal(result: Result<ModelTraceSettlement, ReplayRefusal>) -> ModelTraceRefusal {
    match result {
        Err(ReplayRefusal::ModelTrace(refusal)) => *refusal,
        other => panic!("expected a model-trace refusal, got {other:?}"),
    }
}

/// The `Undefined` counterexample of an HP-3 clause (FR-177-AC-5) calls
/// Kernel-checked `q` from its Linked match body. Replay preserves `q`'s
/// recorded mode; removing the existential path is refused before replay.
#[trace(
    "TC-602",
    "FR-177-AC-5",
    "FR-183-AC-6",
    "FR-495-AC-3",
    "FR-952-AC-1",
    "FR-952-AC-2"
)]
#[test]
fn an_undefined_existential_match_counterexample_replays_and_needs_its_existential_path() {
    let divided = " and (if present(b.step.Vault::step.i) then q(value(b.step.Vault::step.i)) \
                   else 0) = 0";
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &STARTS,
        &opaque(divided),
        KERNEL_MOD_FUNCTION,
    );
    let counterexample = refuted(run(&world, ModelCheckLimits::default()));
    let HyperCounterexampleKind::Undefined(claimed) = &counterexample.kind else {
        panic!("expected an undefined-evaluation counterexample");
    };
    assert!(
        matches!(world.replay(&counterexample).expect("the replay settles").into_observation(),
        ModelTraceObservation::Reproduced { value: ModelTraceValue::HyperUndefined(value), trace_position: Some(1) } if &value == claimed)
    );

    let mut universal_only = counterexample;
    universal_only.traces.truncate(1);
    let refused = refusal(world.replay(&universal_only));
    assert!(matches!(refused, ModelTraceRefusal::HyperShape { .. }));
    assert_eq!(
        (refused.code(), refused.cause()),
        (
            fsl_foundation::diagnostic::Code::InvalidRuntimeInput,
            "invalid-value"
        )
    );
}

/// A search horizon on an HP-3 item (ADR-023 HV-3): the leaky vault's
/// counterexample is the lasso at the empty set, a self-loop at product depth
/// 1, so a horizon of 1 creates that state and expands nothing past it and
/// returns `BoundReached`, while a horizon of 2 finds the counterexample an
/// unbounded run finds. A horizon of 0 expands nothing at all.
#[trace("TC-602")]
#[test]
fn a_horizon_cuts_the_witness_set_search_before_its_lasso() {
    let mut world = leaky();
    let unbounded = refuted(run(&world, ModelCheckLimits::default()));
    for depth in [0, 1] {
        world.extra.max_depth = Some(depth);
        let HyperOutcome::BoundReached {
            depth: reached,
            covers,
            ..
        } = run(&world, ModelCheckLimits::default())
        else {
            panic!("expected the horizon to be reached at {depth}");
        };
        assert_eq!(
            (reached, covers),
            (depth as u64, fsl_replay::BoundCovers::ProductDepth)
        );
    }
    world.extra.max_depth = Some(2);
    assert_eq!(refuted(run(&world, ModelCheckLimits::default())), unbounded);
}

/// A run that completes inside its horizon holds, as it does with none; a
/// horizon shorter than the product reaches `BoundReached` instead of `Holds`.
#[trace("TC-602")]
#[test]
fn a_witness_set_run_that_completes_inside_its_horizon_holds() {
    let mut world = secure();
    world.extra.max_depth = Some(64);
    assert!(matches!(
        run(&world, ModelCheckLimits::default()),
        HyperOutcome::Holds { .. }
    ));
    world.extra.max_depth = Some(1);
    assert!(matches!(
        run(&world, ModelCheckLimits::default()),
        HyperOutcome::BoundReached { depth: 1, .. }
    ));
}

/// FR-177-AC-8: over the leaky vault a `μ_U` conjunct with no value on `step(1)`
/// from joint position 1 on (a joint step that enters position 2) does not
/// replace the empty `X` at position 1, which returns `WitnessExhausted` at
/// position 1. A refused `μ_E` returns `Undecided(MatchUndetermined)` although
/// the members it drops would empty `X` at the same position: the same world
/// without the refusal does empty `X` at position 1.
#[trace("TC-602", "FR-177-AC-8")]
#[test]
fn a_late_undefined_match_refutes_but_a_cancelled_existential_stop_propagates() {
    let world = World::new(
        Vault::Leaky,
        false,
        &STARTS,
        &opaque(" and a.step.op != stutter"),
    );
    let late = LateUndefined {
        seams: world.seams(),
        calls: std::cell::Cell::new(0),
        undefined: std::cell::Cell::new(0),
    };
    let counterexample = refuted(
        world
            .run_through(
                &world.seams(),
                &late,
                ModelCheckLimits::default(),
                &Cancel::new(),
            )
            .expect("the run is not refused"),
    );
    assert!(
        late.undefined.get() >= 1,
        "the seam returned Undefined, so the empty X won on rank and position"
    );
    assert_eq!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 1
        }
    );
    assert_eq!(counterexample.trace_position, 1);

    // The empty `X` the cancelled `μ_E` would otherwise leave at position 1.
    let leaky = leaky();
    let empty = refuted(run(&leaky, ModelCheckLimits::default()));
    assert!(matches!(
        empty.kind,
        HyperCounterexampleKind::WitnessExhausted { position: 1, .. }
    ));
    let outcome = leaky
        .run_through(
            &leaky.seams(),
            &ExhaustedExistential(leaky.seams()),
            ModelCheckLimits::default(),
            &Cancel::new(),
        )
        .expect("the run is not refused");
    assert!(
        matches!(
            outcome,
            HyperOutcome::Stopped { ref stop, .. }
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ),
        "the matcher cancellation propagates: {outcome:?}"
    );
}

/// FR-177-AC-9: AC-1's lasso is the canonical one: the stem is `step(0)` into
/// the empty `X`, the loop is `step(0)` from that state, and since the loop's
/// step repeats the stem's step from an equal universal state the loop entry
/// rotates back to 0. Over the leaky vault with `step` requiring `l = 0`, an
/// added `reset` requiring `l = 0` with postcondition `l = 1`, and
/// `fair { weak V::Vault::reset }` on `a`, the empty state after `step(0)` has
/// only the unfair loop `step(0)`: the lasso goes on by one connecting step to
/// `l = 1`, where nothing is enabled, and loops on the terminal stutter, with
/// `position: 1` and loop entry 2.
#[trace("TC-602", "FR-177-AC-9")]
#[test]
fn the_lasso_rotates_to_entry_zero_and_goes_on_by_a_connecting_step_when_the_loop_is_unfair() {
    let plain = refuted(run(&leaky(), ModelCheckLimits::default()));
    assert_eq!(
        plain.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 1
        }
    );
    assert_eq!(plain.traces[0].steps.len(), 1, "stem and loop are one step");
    assert_eq!(inputs(&plain, 0), [0]);
    let world = leaky();
    assert_eq!(positions(&world, &plain, 0), [(0, 0), (0, 0)]);

    let clause = "hyper Opaque using inf over behaviours (v: V::Vault) \
         forall trace a of V fair weak V::Vault::reset; exists trace b of V \
         match { a.step.Vault::step.i = b.step.Vault::step.i } \
         { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }";
    let world = World::new(RESETTING, true, &STARTS, clause);
    let fair = refuted(run(&world, ModelCheckLimits::default()));
    assert_eq!(
        fair.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 2,
            position: 1
        }
    );
    assert_eq!(fair.trace_position, 1);
    let steps = &fair.traces[0].steps;
    assert_eq!(steps.len(), 3);
    assert_eq!(input(&steps[0]), 0, "the stem is step(0)");
    assert!(matches!(steps[1], HyperStep::Model(_)));
    assert_eq!(steps[2], HyperStep::TerminalStutter);
    let mut stem = fair;
    stem.traces[0].steps.truncate(2);
    let reached = positions(&world, &stem, 0);
    assert_eq!(reached[0], (0, 0));
    assert_eq!(reached[1], (0, 0), "step(0) keeps the empty state");
    assert_eq!(reached[2].1, 1, "the connecting step reaches l = 1");
}

/// the declared hyper universal-match divisor is refused at S3 at the
/// divisor expression.
#[test]
fn an_unproved_universal_match_divisor_is_refused_at_s3() {
    let modded = " and (if present(a.step.Vault::step.i) then 1 mod value(a.step.Vault::step.i) \
                  else 0) = 0";
    assert_hyper_division_refused(&opaque(modded), "value(a.step.Vault::step.i)");

    let clause = format!(
        "hyper Opaque using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace c of V exists trace b of V \
         match {{ a.step.Vault::step.i = b.step.Vault::step.i{modded} }} \
         {{ holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }}"
    );
    assert_hyper_division_refused(&clause, "value(a.step.Vault::step.i)");
}

/// FR-495 refuses the division-bearing clause at S3. The remaining control
/// checks that hand-modelled undefined readings keep their instance ranking.
#[trace("TC-602", "FR-177-AC-11")]
#[test]
fn the_item_takes_the_first_refuted_instance_in_order() {
    let modded = " and (if present(b.step.Vault::step.i) then 1 mod value(b.step.Vault::step.i) \
                  else 0) = 0";
    assert_hyper_division_refused(&opaque(modded), "value(b.step.Vault::step.i)");

    let world = two_instances(Vault::Secure, &[(0, 0)], "");
    let counterexample = refuted(run(&world, ModelCheckLimits::default()));
    assert_eq!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 0
        }
    );
    assert_eq!(counterexample.instance, [("v".to_owned(), "v".to_owned())]);
    let with_states = |max_states| {
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = max_states;
        run(&world, limits)
    };
    let counterexample = refuted(with_states(6));
    assert_eq!(counterexample.instance, [("v".to_owned(), "v".to_owned())]);
}

/// FR-177-AC-12: `Opaque` over the secure vault from the one initial state
/// `(0, 0)`, where both variables share the secret so `X_0` is empty, with a
/// `μ_U` conjunct that has no value on every joint step, is refused with
/// `HyperRefusal::NoPartnerPath` and returns no outcome. With another instance
/// whose empty `X` is at the same position as the refusal, the refusal ranks
/// first and ends the item.
#[trace("TC-602", "FR-177-AC-12")]
#[test]
fn an_undefined_universal_match_over_an_empty_set_is_refused_and_ranks_first() {
    let world = World::new(
        Vault::Secure,
        false,
        &STARTS[..1],
        &opaque(" and a.step.op != stutter"),
    );
    let explored = world.explore_witness();
    assert!(
        explored
            .graph
            .initial()
            .iter()
            .all(|id| members(&explored.states[id.index()]).is_empty()),
        "X_0 is empty from the one initial state"
    );
    let refusal = world
        .run_through(
            &world.seams(),
            &UndefinedUniversal(world.seams()),
            ModelCheckLimits::default(),
            &Cancel::new(),
        )
        .expect_err("no existential path to state");
    assert!(
        matches!(
            refusal,
            ModelCheckRefusal::Hyper(HyperRefusal::NoPartnerPath)
        ),
        "{refusal:?}"
    );

    let world = two_instances(Vault::Leaky, &[(0, 0), (1, 0)], " and a.step.op != stutter");
    // Instance `w`'s empty `X` is at joint position 1, the position at which
    // `v`'s `μ_U` refusal is made (the step out of the initial states enters
    // position 1), so rank and not position decides.
    let plain = refuted(run(&world, ModelCheckLimits::default()));
    assert!(
        matches!(
            plain.kind,
            HyperCounterexampleKind::WitnessExhausted { position: 1, .. }
        ),
        "{:?}",
        plain.kind
    );
    assert_eq!(plain.trace_position, 1);
    let both = PerInstance {
        seams: world.seams(),
        undefined_at_w: false,
        silent: "v",
    };
    let refusal = world
        .run_through(&both, &both, ModelCheckLimits::default(), &Cancel::new())
        .expect_err("the refusal comes first");
    assert!(
        matches!(
            refusal,
            ModelCheckRefusal::Hyper(HyperRefusal::NoPartnerPath)
        ),
        "{refusal:?}"
    );

    // The refusing instance second: the first instance's `Violated` is the
    // item's.
    let second = PerInstance {
        seams: world.seams(),
        undefined_at_w: false,
        silent: "w",
    };
    let counterexample = refuted(
        world
            .run_through(
                &second,
                &second,
                ModelCheckLimits::default(),
                &Cancel::new(),
            )
            .expect("the first instance ends the item"),
    );
    assert_eq!(counterexample.instance, [("v".to_owned(), "v".to_owned())]);
    assert_eq!(counterexample.trace_position, 1);
}

/// Reads the vault world's atoms and universal `match`; every existential
/// `match` conjunct has no value.
struct UndefinedExistential<'w>(crate::hyper_world::Seams<'w>);

impl StepMatch for UndefinedExistential<'_> {
    fn universal(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        self.0.universal(instance, steps, ctx)
    }

    fn existential(
        &self,
        _instance: &[ParameterBinding],
        _steps: &[StepLabel<'_>],
        _ctx: &mut EvalContext<'_>,
    ) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
        Ok(MatchReading::Undefined {
            conjunct: 0,
            cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
        })
    }
}

/// FR-177-AC-11: when both instances end at an undefined `μ_E` at joint
/// position 1, the item returns `v`'s, the first in order.
#[trace("TC-3219", "FR-177-AC-11")]
#[test]
fn of_two_undefined_existential_matches_the_first_instances_is_returned() {
    let world = two_instances(Vault::Secure, &[(0, 0), (1, 0)], "");
    let counterexample = refuted(
        world
            .run_through(
                &world.seams(),
                &UndefinedExistential(world.seams()),
                ModelCheckLimits::default(),
                &Cancel::new(),
            )
            .expect("the run is not refused"),
    );
    assert!(matches!(
        counterexample.kind,
        HyperCounterexampleKind::Undefined(_)
    ));
    assert_eq!(counterexample.trace_position, 1);
    assert_eq!(counterexample.instance, [("v".to_owned(), "v".to_owned())]);
}

/// FR-177-AC-11 and FR-621-AC-26: the vault `v` has both secrets among its
/// initial states and `w` only one, so `v` is violated at joint position 1 and
/// `w` at position 0. The item returns `v`'s; under `max_witness_set` 0 `v`
/// stops and the item returns `w`'s. With `v`'s counterexample replaced by one
/// whose replay finds a witness set that is not empty, the item is
/// `inconclusive`, `replay-parity`, not refuted by `w`.
#[trace("TC-3219", "FR-177-AC-11", "FR-621-AC-26")]
#[test]
fn a_later_instance_violated_earlier_does_not_displace_the_first() {
    let world = World::with_snapshots(
        Vault::Leaky,
        vec![
            vec![("v", (0, 0)), ("w", (0, 0))],
            vec![("v", (1, 0)), ("w", (0, 0))],
        ],
        &["v", "w"],
        &opaque(""),
    );
    let exhausted = |outcome: &HyperOutcome, key: &str, position: u64| {
        let HyperOutcome::Violated { counterexample, .. } = outcome else {
            panic!("expected violation")
        };
        assert!(
            matches!(
                counterexample.kind,
                HyperCounterexampleKind::WitnessExhausted { position: found, .. }
                    if found == position
            ),
            "{:?}",
            counterexample.kind
        );
        assert_eq!(counterexample.instance, [("v".to_owned(), key.to_owned())]);
    };
    let mut outcome = run(&world, ModelCheckLimits::default());
    exhausted(&outcome, "v", 1);
    let none = ModelCheckLimits {
        max_witness_set: 0,
        ..ModelCheckLimits::default()
    };
    let none_outcome = run(&world, none);
    exhausted(&none_outcome, "w", 0);

    let HyperOutcome::Violated { counterexample, .. } = &mut outcome else {
        panic!("expected a violation");
    };
    let HyperCounterexampleKind::WitnessExhausted { position, .. } = &mut counterexample.kind
    else {
        panic!("an empty witness set");
    };
    *position = 0;
    counterexample.trace_position = 0;
    let selected_instance = counterexample.instance.clone();
    let limits = ModelCheckLimits::default();
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let cancel = Cancel::new();
    let mut replay = world.replay_request(&cancel);
    replay.instance = selected_instance;
    let record = fsl_replay::settle_hyper_check(
        outcome,
        &fsl_replay::HyperSettlementRequest {
            replay,
            limits,
            requested: &[],
        },
        &mut output_owner,
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("the outcome settles");
    assert!(
        matches!(
            record.value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                fsl_replay::DisagreementCause::Verdicts { .. }
            ))
        ),
        "{:?}",
        record.value()
    );
}
