// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126's liveness phase over ADR-018 §6's ConfigVersion units and
//! FR-126-AC-4's `Health` units (`crate::units`), the subjects the spec's
//! acceptance criteria name.
//!
//! The example unit is the shipped unit of `examples/config-version` with
//! the post clause `Cycles` in place of `VersionUnchanged`, universe `{a,
//! b}`, both versions 0. The `holds` atoms are read through the test's own
//! letters. FR-126-AC-1's `Holds` row and AC-4's `Holds` row are
//! FR-339's component certificate, checked by `component_certificate`; their
//! `Violated` rows are verified here.
//!
//! Both instances give a lasso of length 3 under AC-1's no-granularity claim,
//! and a tie goes to the earlier binding, so the counterexample is bound to
//! `c = a` and loops on `b`. AC-10 to AC-15 verify canonical-first binding
//! evaluation, including cases where later bindings have shallower findings.

use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, CancelCause, ObjectId, ObjectReference};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::model_check::{check_model, ModelCheckRefusal, ModelCheckRequest};
use fsl_eval::model_subject::{
    AtomStop, C4MaterializedPosition, C4MaterializedRead, ModelInstance, ModelLetters,
};
use fsl_eval::simulation::model::{
    BorrowedPredicateError, BoundPredicateReader, ModelSimState, ModelSystem, PreparedClauseLetters,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::{AtomReading, UndefinedCause};
use fsl_replay::{
    CounterexampleKind, IncompleteCause, ModelCheckItem, ModelCheckLimit, ModelCheckLimits,
    ModelCheckOutcome, TemporalCounterexample, UndefinedLocus,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::FixtureContext};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::declared_type_universe_for;
use ix_trace_rs::trace;

use fsl_eval::context::EvalContext;

use crate::units::config_version::unit_text as shipped_unit_text;
use crate::units::{clause, config_object, health, unit, Atoms, Domain, World};

pub(crate) const FORMULA: &str = "always eventually holds(c.versionNumber = 2)";
pub(crate) const WHOLE: &str = "fair weak Config::ConfigVersion::attemptUpdate;";
pub(crate) const EACH: &str = "fair weak each Config::ConfigVersion::attemptUpdate;";
pub(crate) const OVER: &str = "c: Config::ConfigVersion";

/// The example unit's post clause: the version advances modulo 3 (the unit
/// reaches versions 0 to 2 only, so the wrap is spelled out).
pub(crate) const CYCLES: &str = "post Cycles using v on Config::ConfigVersion::attemptUpdate { \
     (pre(self.versionNumber) < 2 and self.versionNumber = pre(self.versionNumber) + 1) \
     or (pre(self.versionNumber) = 2 and self.versionNumber = 0) }\n";

/// The ConfigVersion world: the example unit when `shipped` is false, the
/// shipped unit of `examples/config-version` when true, with `fairness`,
/// universe `{a, b}`.
pub(crate) fn config(shipped: bool, fairness: &str) -> World {
    config_over(shipped, fairness, FORMULA, (0, 0))
}

/// [`config`] with the claim `formula` and the initial versions of `a` and
/// `b`.
pub(crate) fn config_over(
    shipped: bool,
    fairness: &str,
    formula: &str,
    versions: (i64, i64),
) -> World {
    // Both units reach versions 0 to 2 only (`CYCLES` wraps at 2; the shipped
    // unit keeps the version).
    let domain = Domain::config_version().with_versions_up_to(2);
    let formula = formula.replace(
        "6 mod (2 - c.versionNumber) >= 0",
        "mod_defined(c.versionNumber)",
    );
    let clause = clause(OVER, fairness, &formula);
    let function =
        "function mod_defined using v(n: Int[0, 2]): Boolean pure { 6 mod (2 - n) >= 0 }\n";
    let text = if shipped {
        let header = "profile v = \"filament.model.complete/v1\";\n";
        let shipped = shipped_unit_text();
        assert!(shipped.contains(header), "the shipped unit's profile line");
        let shipped = shipped.replace(
            header,
            &format!("{header}profile t0 = \"filament.temporal.infinite-trace/v1\";\n"),
        );
        format!("{shipped}{function}{clause}")
    } else {
        unit(&domain, "Config", &format!("{CYCLES}{function}{clause}"))
    };
    World::new_with_mode(
        domain,
        &text,
        &[
            ("a", config_object(versions.0)),
            ("b", config_object(versions.1)),
        ],
        CheckMode::Kernel,
    )
}

pub(crate) fn reaches_two(world: &World) -> Atoms<'_> {
    Atoms::new(
        world,
        vec![Box::new(move |state, object| {
            world.integer(state, object, "versionNumber") == 2
        })],
    )
}

type Outcome = Result<ModelCheckOutcome, ModelCheckRefusal>;

fn run(
    world: &World,
    letters: &dyn ModelLetters,
    max_depth: Option<usize>,
    limits: ModelCheckLimits,
    cancel: &Cancel,
) -> Outcome {
    let root = crate::route::TestRoot::with_cancel(cancel);
    let node = &world.package.checked().temporal_clauses()[0];
    let setup = crate::route::TestRoot::new();
    let mut prepare = setup.exec();
    let model = (node.clause().property_form()
        == Some(filament_semantic_value::fairness::PropertyForm::Liveness)
        && letters.prepared_clause().is_none())
    .then(|| {
        ModelSystem::new(world.unlimited().simulation, &mut prepare)
            .expect("the fixture model admits")
    });
    let checked = model.as_ref().map(|model| {
        model
            .clause_letters(node, &prepare)
            .expect("the fixture clause has a C4 reader")
    });
    let letters: &dyn ModelLetters = checked.as_ref().map_or(letters, |letters| letters);
    check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: world.subject(),
            item: ModelCheckItem::Clause {
                clause: &world.extra.clauses[0],
                letters,
            },
            max_depth,
            limits,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut root.exec(),
    )
}

pub(crate) fn decide(world: &World) -> Outcome {
    run(
        world,
        &reaches_two(world),
        None,
        ModelCheckLimits::default(),
        &Cancel::new(),
    )
}

pub(crate) fn violated(outcome: &Outcome) -> &TemporalCounterexample {
    match outcome {
        Ok(ModelCheckOutcome::Violated { counterexample, .. }) => counterexample,
        other => panic!("expected a violation, got {other:?}"),
    }
}

/// The model states a counterexample's steps reach (each step's post-state
/// is the successor of its transition whose state key it records).
fn positions(world: &World, counterexample: &TemporalCounterexample) -> Vec<ModelSimState> {
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system =
        ModelSystem::new(world.unlimited().simulation, &mut exec).expect("the subject admits");
    let mut current = system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs")[counterexample.initial_state]
        .clone();
    let mut states = vec![current.clone()];
    for step in &counterexample.prefix {
        current = system
            .successors(&current, &mut exec)
            .expect("the state expands")
            .successors
            .into_iter()
            .find(|(transition, state)| {
                *transition == step.transition
                    && system
                        .state_key(
                            state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &exec,
                        )
                        .expect("encodes")
                        .0
                        .as_slice()
                        == step.post_state.as_bytes()
            })
            .map(|(_, state)| state)
            .expect("the recorded step is a successor");
        states.push(current.clone());
    }
    states
}

/// Which object a step's receiver is: the receiver text carries the object
/// key.
pub(crate) fn receiver(step: &fsl_replay::ModelStep) -> char {
    let text = step.transition.receiver().expect("a receiver");
    if text.contains("\"identity\":\"a\"") {
        'a'
    } else if text.contains("\"identity\":\"b\"") {
        'b'
    } else {
        panic!("an unknown receiver: {text}")
    }
}

/// The counts of a run that held with a component certificate.
fn explored(outcome: &Outcome) -> fsl_replay::RunStats {
    match outcome {
        Ok(ModelCheckOutcome::Holds {
            certificate: fsl_replay::ProofCertificate::Component(_),
            stats,
        }) => *stats,
        other => panic!("expected a component certificate: {other:?}"),
    }
}

/// ADR-018 §6 "Product": for `c = b` over the example unit the reachable
/// product has 15 states, 9 with the waiting automaton state and 6 with the
/// accepting one (`vb` in `{0, 1}`). `fair weak each` leaves no fair
/// accepting cycle, so the run holds with a component certificate (FR-339)
/// after exploring that product; both instances together explore it twice.
#[test]
fn the_example_unit_has_a_fifteen_state_product_per_instance() {
    let world = config(false, EACH);
    assert_eq!(explored(&decide(&world)).product_states, 30);
}

/// FR-126-AC-1, the `Violated` row with no granularity (`Verifies` TC-521
/// step 1, not the `Holds` row, so AC-1 stays untagged): the weak constraint
/// on `attemptUpdate` as a whole is met by either receiver, so the lasso has
/// an empty stem and a loop of three steps of one receiver, which keeps the
/// bound object's version at 0 while the other cycles `0, 1, 2`. Both
/// bindings give length 3, so it is bound to `a`, the first.
#[trace("TC-521", "FR-126-AC-1")]
#[test]
fn without_granularity_the_loop_is_three_steps_of_the_other_object() {
    let world = config(false, WHOLE);
    let outcome = decide(&world);
    let counterexample = violated(&outcome);
    let lasso = counterexample.lasso.as_ref().expect("a lasso");
    assert_eq!((lasso.entry, lasso.terminal_stutter), (0, false));
    assert_eq!(counterexample.len(), 3);
    let looping = receiver(&counterexample.prefix[0]);
    assert!(counterexample
        .prefix
        .iter()
        .all(|step| receiver(step) == looping));
    let bound = counterexample
        .over_binding
        .as_ref()
        .expect("a bound object")
        .key
        .clone();
    assert_eq!(bound, "a", "both bindings give length 3: the earlier wins");
    assert_eq!(looping, 'b', "the loop moves the other object");
    let states = positions(&world, counterexample);
    assert_eq!(states.len(), 4);
    let bound_versions: Vec<i64> = states
        .iter()
        .map(|state| world.integer(state, &bound, "versionNumber"))
        .collect();
    assert_eq!(bound_versions, [0, 0, 0, 0]);
    let moved: Vec<i64> = states
        .iter()
        .map(|state| world.integer(state, &looping.to_string(), "versionNumber"))
        .collect();
    assert_eq!(moved, [0, 1, 2, 0]);
}

/// FR-126-AC-1, the `Violated` row over the shipped unit (`Verifies` TC-521
/// step 1): every transition is a self-loop, so under `fair weak each` the
/// loop must take both `upd(a)` and `upd(b)`: `(0,0) -upd(a)-> (0,0)
/// -upd(b)-> (0,0)`, with an empty stem.
#[trace("TC-521", "FR-126-AC-1")]
#[test]
fn over_the_shipped_unit_each_needs_both_updates_in_the_loop() {
    let world = config(true, EACH);
    let outcome = decide(&world);
    let counterexample = violated(&outcome);
    let lasso = counterexample.lasso.as_ref().expect("a lasso");
    assert_eq!((lasso.entry, lasso.terminal_stutter), (0, false));
    let receivers: Vec<char> = counterexample.prefix.iter().map(receiver).collect();
    assert_eq!(receivers, ['a', 'b']);
    for state in positions(&world, counterexample) {
        assert_eq!(world.integer(&state, "a", "versionNumber"), 0);
        assert_eq!(world.integer(&state, "b", "versionNumber"), 0);
    }
}

/// FR-126-AC-5: over the example subject and the TP-4 claim with no
/// granularity, `max_depth` 2 returns `BoundReached{depth: 2}` (the length-3
/// loop needs an edge out of depth 2); `max_depth` 3 returns `Violated` with
/// the AC-1 loop, found by the second phase over the retained graph although
/// depth 3 left a frontier; `max_states` 2 and `max_transitions` 3 stop the
/// run naming the limit; an already-cancelled handle returns `Stopped{
/// Cancelled, None}`.
#[trace("TC-521", "FR-126-AC-5")]
#[test]
fn the_horizon_and_every_limit_stop_the_example_run_naming_what_stopped_it() {
    let world = config(false, WHOLE);
    let letters = reaches_two(&world);
    let defaults = ModelCheckLimits::default();
    let with = |max_depth, limits: ModelCheckLimits, cancel: &Cancel| {
        run(&world, &letters, max_depth, limits, cancel).expect("checked")
    };
    let live = Cancel::new();

    assert!(matches!(
        with(Some(2), defaults, &live),
        ModelCheckOutcome::BoundReached { depth: 2, .. }
    ));
    let found = Ok(with(Some(3), defaults, &live));
    let counterexample = violated(&found);
    assert_eq!(counterexample.len(), 3);
    assert_eq!(
        counterexample.lasso.as_ref().map(|lasso| lasso.entry),
        Some(0)
    );

    let stopped = |outcome: ModelCheckOutcome| match outcome {
        ModelCheckOutcome::Stopped { stop, .. } => stop,
        other => panic!("expected a stopped run, got {other:?}"),
    };
    let reached = |limit: ModelCheckLimit, value| limit.stop_record(value, None);
    let mut states = defaults;
    states.limits.max_states = 2;
    crate::liveness_support::assert_stop(
        stopped(with(None, states, &live)),
        reached(ModelCheckLimit::MaxStates, 2),
    );
    let mut transitions = defaults;
    transitions.limits.max_transitions = 3;
    crate::liveness_support::assert_stop(
        stopped(with(None, transitions, &live)),
        reached(ModelCheckLimit::MaxTransitions, 3),
    );
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancelled);
    assert!(matches!(
        stopped(with(None, defaults, fixture.bounds().cancel())),
        stop if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
}

/// FR-126-AC-7's determinism, over AC-1's two requests: run each request
/// twice, compare the actual outcomes, and compare the canonical wire bytes
/// of the no-granularity request's counterexample.
#[trace("TC-521", "FR-126-AC-7")]
#[test]
fn the_example_requests_give_the_same_answer_twice() {
    let each = config(false, EACH);
    let whole = config(false, WHOLE);
    let each_first = decide(&each);
    let each_second = decide(&each);
    assert_eq!(
        format!("{each_first:?}").as_bytes(),
        format!("{each_second:?}").as_bytes()
    );
    assert_eq!(explored(&each_first).product_states, 30);

    let whole_first = decide(&whole);
    let whole_second = decide(&whole);
    assert_eq!(
        format!("{whole_first:?}").as_bytes(),
        format!("{whole_second:?}").as_bytes()
    );
    let first_counterexample = violated(&whole_first);
    let second_counterexample = violated(&whole_second);
    assert_eq!(first_counterexample.len(), 3);
    assert_eq!(
        first_counterexample
            .over_binding
            .as_ref()
            .expect("AC-1 binds the first canonical instance")
            .key,
        "a"
    );
    assert_eq!(receiver(&first_counterexample.prefix[0]), 'b');
    assert_eq!(
        first_counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['b', 'b', 'b']
    );
    let config_version = DeclarationKey {
        package: whole.extra.domain.package.to_owned(),
        node: format!("ix://{}/ConfigVersion", whole.extra.domain.package),
    };
    let (effective_type, universe) = declared_type_universe_for(
        whole.package.checked().model_selections(),
        &whole.documents.packages,
        ModelNormalizationLimits::default(),
        &config_version,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the model reference resolves")
    .expect("ConfigVersion is selected");
    let bound_reference = ObjectReference::construct(
        universe,
        effective_type,
        ObjectId::construct("a".to_owned(), fixture_bounds(), fixture_storage())
            .expect("the expected bound key is valid"),
    );
    let first_bytes = fsl_foundation::canonical_json::encode(
        &fsl_replay::temporal_wire(first_counterexample, Some(&bound_reference), None)
            .expect("the canonical counterexample wire form"),
    )
    .expect("canonical counterexample bytes");
    let second_bytes = fsl_foundation::canonical_json::encode(
        &fsl_replay::temporal_wire(second_counterexample, Some(&bound_reference), None)
            .expect("the second canonical counterexample wire form"),
    )
    .expect("second canonical counterexample bytes");
    assert_eq!(first_bytes, second_bytes);
}

/// FR-126-AC-4's `Restless` row: over `Health` (object `s`; `healthy: Bool`,
/// `failures: Int[0, 1]`; `fail` with precondition `self.failures = 0`
/// setting `healthy` false and `failures` 1; `recover` with precondition
/// `not self.healthy` setting `healthy` true; `terminal any`; `healthy` true
/// and `failures` 0 initially) the recovery-stability formula holds in the
/// spec's base variant, and in the `Restless` variant, where `fail` has no
/// precondition and can repeat, it is violated by a lasso on which `healthy`
/// never holds at three consecutive positions. Only the `Restless` row is
/// verified here.
#[trace("TC-521", "FR-126-AC-4")]
#[test]
fn health_recovers_stably_but_restless_health_has_a_nonrecovering_lasso() {
    const FORMULA: &str =
        "always (holds(not s.healthy) implies eventually always[0,2] holds(s.healthy))";
    let contract = |fail_pre: &str| {
        format!(
            "{fail_pre}\
             post Fail using v on H::Health::fail {{ not self.healthy and self.failures = 1 }}\n\
             pre CanRecover using v on H::Health::recover {{ not self.healthy }}\n\
             post Recover using v on H::Health::recover {{ self.healthy }}\n\
             terminal Halt using v on H any;\n"
        )
    };
    let base = contract("pre CanFail using v on H::Health::fail { self.failures = 0 }\n");
    let domain = health();
    let base_text = unit(
        &domain,
        "H",
        &format!("{base}{}", clause("s: H::Health", "", FORMULA)),
    );
    let base_world = World::new(
        domain,
        &base_text,
        &[(
            "s",
            serde_json::json!({"healthy": {"boolean": true},
                "failures": {"integer": "0"}}),
        )],
    );
    let base_outcome = run(
        &base_world,
        &Atoms::new(
            &base_world,
            vec![
                Box::new(|state, object| !base_world.boolean(state, object, "healthy")),
                Box::new(|state, object| base_world.boolean(state, object, "healthy")),
            ],
        ),
        None,
        ModelCheckLimits::default(),
        &Cancel::new(),
    );
    let ModelCheckOutcome::Holds {
        certificate: fsl_replay::ProofCertificate::Component(_),
        ..
    } = base_outcome
        .as_ref()
        .expect("the recovery-stability claim is checked")
    else {
        panic!("expected exhaustive recovery stability, got {base_outcome:?}");
    };

    let restless = contract("");
    let restless_text = unit(
        &health(),
        "H",
        &format!("{restless}{}", clause("s: H::Health", "", FORMULA)),
    );
    let world = World::new(
        health(),
        &restless_text,
        &[(
            "s",
            serde_json::json!({"healthy": {"boolean": true},
                "failures": {"integer": "0"}}),
        )],
    );
    let letters = Atoms::new(
        &world,
        vec![
            Box::new(|state, object| !world.boolean(state, object, "healthy")),
            Box::new(|state, object| world.boolean(state, object, "healthy")),
        ],
    );
    let outcome = run(
        &world,
        &letters,
        None,
        ModelCheckLimits::default(),
        &Cancel::new(),
    );
    let counterexample = violated(&outcome);
    let lasso = counterexample.lasso.as_ref().expect("a lasso");
    assert!(!lasso.terminal_stutter);
    let states = positions(&world, counterexample);
    let healthy: Vec<bool> = states
        .iter()
        .map(|state| world.boolean(state, "s", "healthy"))
        .collect();
    // Unroll the loop (it re-enters at `entry`) over enough positions.
    let loop_part = &healthy[lasso.entry..healthy.len() - 1];
    let mut unrolled: Vec<bool> = healthy[..lasso.entry].to_vec();
    for _ in 0..4 {
        unrolled.extend_from_slice(loop_part);
    }
    assert!(
        unrolled
            .windows(3)
            .all(|window| window.iter().any(|healthy| !healthy)),
        "healthy never holds at three consecutive positions: {unrolled:?}"
    );
    assert!(
        unrolled.iter().any(|healthy| !healthy),
        "the claim's antecedent holds on the lasso"
    );
}

/// The example world's letters, each atom of the clause (in clause-node
/// order) a function of the bound object's version: `Some(truth)`, or `None`
/// for an undefined division by zero.
pub(crate) struct Versions<'w> {
    world: &'w World,
    atoms: Vec<FormulaNodeId>,
    reads: Vec<fn(i64) -> Option<bool>>,
}

impl<'w> Versions<'w> {
    pub(crate) fn new(world: &'w World, reads: Vec<fn(i64) -> Option<bool>>) -> Self {
        let atoms = fsl_eval::automaton::translate(&world.extra.clauses[0], 1 << 20, Cancel::new())
            .expect("the clause translates")
            .atoms()
            .to_vec();
        assert_eq!(atoms.len(), reads.len(), "one read per atom");
        Self {
            world,
            atoms,
            reads,
        }
    }
}

impl ModelLetters for Versions<'_> {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        let index = self
            .atoms
            .iter()
            .position(|known| *known == atom)
            .expect("the clause's own atom");
        let version = self.world.integer(state, &instance.key, "versionNumber");
        Ok(match (self.reads[index])(version) {
            Some(true) => AtomReading::True,
            Some(false) => AtomReading::False,
            None => AtomReading::Undefined(UndefinedCause::Kernel(
                filament_exact::Undefined::DivisionByZero,
            )),
        })
    }
}

fn is_zero_version(version: i64) -> Option<bool> {
    Some(version == 0)
}

/// `6 mod (2 - version) >= 0`: undefined at version 2.
fn mod_is_defined(version: i64) -> Option<bool> {
    (version != 2).then_some(true)
}

/// The key of the object a counterexample is bound to.
fn bound(counterexample: &TemporalCounterexample) -> &str {
    &counterexample
        .over_binding
        .as_ref()
        .expect("a bound object")
        .key
}

/// The position of an undefined-evaluation counterexample.
fn undefined_at(counterexample: &TemporalCounterexample) -> (u64, UndefinedLocus) {
    let CounterexampleKind::UndefinedEvaluation(found) = &counterexample.kind else {
        panic!(
            "expected an undefined evaluation: {:?}",
            counterexample.kind
        );
    };
    (found.site.position, found.site.locus.clone())
}

fn with_limits(world: &World, letters: &dyn ModelLetters, limits: ModelCheckLimits) -> Outcome {
    run(world, letters, None, limits, &Cancel::new())
}

/// FR-126-AC-10: the first binding `a` wins even though `b` has a shorter
/// lasso. Binding `a` has a one-transition stem and a three-transition loop.
#[trace("TC-521", "FR-126-AC-10")]
#[test]
fn the_first_binding_wins_even_when_a_later_binding_has_a_shorter_lasso() {
    let world = config_over(false, WHOLE, FORMULA, (2, 0));
    let outcome = decide(&world);
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "a");
    assert_eq!(counterexample.len(), 4);
    let lasso = counterexample.lasso.as_ref().expect("a lasso");
    assert_eq!((lasso.entry, lasso.terminal_stutter), (1, false));
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['a', 'b', 'b', 'b']
    );
    let versions: Vec<(i64, i64)> = positions(&world, counterexample)
        .iter()
        .map(|state| {
            (
                world.integer(state, "a", "versionNumber"),
                world.integer(state, "b", "versionNumber"),
            )
        })
        .collect();
    assert_eq!(versions, [(2, 0), (0, 0), (0, 1), (0, 2), (0, 0)]);
}

/// FR-126-AC-11: `always holds(6 mod (2 - c.versionNumber) >= 0)` over both
/// versions 0 is violated
/// bound to `a` by `(0,0) -upd(a)-> (1,0) -upd(a)-> (2,0)` undefined at
/// position 2. With `a` at 0 and `b` at 1 it is still bound to `a` at
/// position 2, although binding `b` has a shallower finding at position 1.
#[trace("TC-521", "FR-126-AC-11")]
#[test]
fn a_safety_claim_uses_canonical_binding_order_before_finding_depth() {
    let formula = "always holds(6 mod (2 - c.versionNumber) >= 0)";
    let both = config_over(false, EACH, formula, (0, 0));
    let outcome = with_limits(
        &both,
        &Versions::new(&both, vec![mod_is_defined]),
        ModelCheckLimits::default(),
    );
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "a");
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['a', 'a']
    );
    assert_eq!(undefined_at(counterexample).0, 2);

    let apart = config_over(false, EACH, formula, (0, 1));
    let outcome = with_limits(
        &apart,
        &Versions::new(&apart, vec![mod_is_defined]),
        ModelCheckLimits::default(),
    );
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "a");
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['a', 'a']
    );
    assert_eq!(undefined_at(counterexample).0, 2);
}

const DEAD_AT_ZERO: &str =
    "eventually (holds(c.versionNumber = 0) and holds(6 mod (2 - c.versionNumber) >= 0))";

fn dead_at_zero(world: &World) -> Versions<'_> {
    Versions::new(world, vec![is_zero_version, mod_is_defined])
}

/// FR-126-AC-12: over both versions 0, `eventually (holds(c.versionNumber =
/// 0) and holds(6 mod (2 - c.versionNumber) >= 0))` negates to an automaton
/// with no move at position 0, so the model-only pass finds the undefined
/// letter at position 2: bound to `a`, prefix `(0,0) -upd(a)-> (1,0)
/// -upd(a)-> (2,0)`, and no product state for the dead positions. With
/// `max_states` 1 the pass's second state exhausts the budget.
#[trace("TC-1085", "FR-126-AC-12")]
#[test]
fn the_model_only_pass_finds_the_undefined_letter_a_dead_automaton_leaves() {
    let world = config_over(false, WHOLE, DEAD_AT_ZERO, (0, 0));
    let letters = dead_at_zero(&world);
    let outcome = with_limits(&world, &letters, ModelCheckLimits::default());
    let Ok(ModelCheckOutcome::Violated {
        counterexample,
        stats,
    }) = &outcome
    else {
        panic!("expected a violation, got {outcome:?}");
    };
    assert_eq!(bound(counterexample), "a");
    assert_eq!(undefined_at(counterexample).0, 2);
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['a', 'a']
    );
    assert_eq!(
        stats.product_states, 0,
        "no product state for a dead position"
    );

    let mut states = ModelCheckLimits::default();
    states.limits.max_states = 1;
    let outcome = with_limits(&world, &letters, states);
    assert!(
        matches!(
            &outcome,
            Ok(ModelCheckOutcome::Stopped {
                stop,
                ..
            }) if stop.setting == Some(ModelCheckLimit::MaxStates.setting()) && stop.bound == Some(1)),
        "{outcome:?}"
    );
}

/// FR-126-AC-14: with `a` at 0 and `b` at 1, the AC-12 claim is bound to the
/// first binding `a` at position 2, despite the shallower finding for `b`.
/// The same holds for a claim with an atom undefined at version 2
/// (`always eventually holds(6 mod (2 - c.versionNumber) >= 0)`) over
/// versions (0, 1) and (0, 2); a budget too small to decide `a` stops the run.
#[trace("TC-1085", "FR-126-AC-14")]
#[test]
fn the_first_binding_wins_over_a_later_shallower_finding() {
    let world = config_over(false, WHOLE, DEAD_AT_ZERO, (0, 1));
    let outcome = with_limits(&world, &dead_at_zero(&world), ModelCheckLimits::default());
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "a");
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['a', 'a']
    );
    assert_eq!(undefined_at(counterexample).0, 2);
    {
        const CLAIM: &str = "always eventually holds(6 mod (2 - c.versionNumber) >= 0)";
        for versions in [(0, 1), (0, 2)] {
            let world = config_over(false, WHOLE, CLAIM, versions);
            let letters = Versions::new(&world, vec![mod_is_defined]);
            let outcome = with_limits(&world, &letters, ModelCheckLimits::default());
            let counterexample = violated(&outcome);
            assert_eq!(bound(counterexample), "a", "{versions:?}");
            assert_eq!(undefined_at(counterexample).0, 2, "{versions:?}");
        }
        let world = config_over(false, WHOLE, CLAIM, (0, 1));
        let letters = Versions::new(&world, vec![mod_is_defined]);
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_transitions = 1;
        assert!(matches!(
            with_limits(&world, &letters, limits),
            Ok(ModelCheckOutcome::Stopped { .. })
        ));
    }
}

/// FR-126-AC-27 (its TP-4 sentence, FR-126 "TP-4 items": "decide the next
/// binding"), FSpec FR-361-AC-10: binding `a`, whose version is at most 1 to
/// depth 1, only reaches the horizon, and binding `b` reads version 2 at
/// `(0,2)`, one step from the initial `(0,1)`. The item is refuted by `b`:
/// prefix `(0,1) -upd(b)-> (0,2)`, undefined at position 1, though `a` is
/// first in the universe order and ended at the bound.
#[trace("TC-1085", "FR-126-AC-27", "FSpec-TC-290", "FSpec-FR-361-AC-10")]
#[test]
fn a_tp4_binding_that_reaches_the_horizon_does_not_end_the_item() {
    const CLAIM: &str = "always eventually holds(6 mod (2 - c.versionNumber) >= 0)";
    let world = config_over(false, "", CLAIM, (0, 1));
    let letters = Versions::new(&world, vec![mod_is_defined]);
    let outcome = run(
        &world,
        &letters,
        Some(1),
        ModelCheckLimits::default(),
        &Cancel::new(),
    );
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "b", "{outcome:?}");
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['b']
    );
    assert_eq!(undefined_at(counterexample).0, 1);
}

const SAFETY_UNDEFINED: &str = "always holds(6 mod (2 - c.versionNumber) >= 0)";

fn safety_past_horizon(max_depth: usize, limits: ModelCheckLimits) -> Outcome {
    let world = config_over(false, "", SAFETY_UNDEFINED, (0, 1));
    let letters = Versions::new(&world, vec![mod_is_defined]);
    run(&world, &letters, Some(max_depth), limits, &Cancel::new())
}

/// FR-126-AC-27 (its safety sentences): over `a` 0 and `b` 1, `always
/// holds(mod_defined(c.versionNumber))` with `max_depth` 1 is refuted by `b`
/// at `(0,2)`, one step from `(0,1)`, though `a` only reached the horizon;
/// with `max_depth` 2 it is AC-11's finding for `a`.
#[trace("TC-1085", "FR-126-AC-27")]
#[test]
fn a_safety_binding_that_reaches_the_horizon_does_not_hide_a_later_refutation() {
    let outcome = safety_past_horizon(1, ModelCheckLimits::default());
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "b", "{outcome:?}");
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['b']
    );
    assert_eq!(undefined_at(counterexample).0, 1);

    let outcome = safety_past_horizon(2, ModelCheckLimits::default());
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "a", "{outcome:?}");
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['a', 'a']
    );
    assert_eq!(undefined_at(counterexample).0, 2);
}

/// FR-126-AC-28: a run limit does not discard a refutation the run found.
/// With `max_depth` 2 and `max_states` 3 the states `(0,1)`, `(1,1)` and
/// `(0,2)` use the budget, so `(2,1)` is not reached and AC-27's violation
/// bound to `b` is returned.
#[trace("TC-1085", "FR-126-AC-28")]
#[test]
fn a_run_limit_does_not_discard_a_safety_refutation_the_run_found() {
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 3;
    let outcome = safety_past_horizon(2, limits);
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "b", "{outcome:?}");
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['b']
    );
    assert_eq!(undefined_at(counterexample).0, 1);
}

/// FR-126-AC-15: the engine decides `a` before evaluating `b`. A budget too
/// small to finish `a` returns an incomplete result; once `a` is decided, its
/// finding is returned and no later binding is explored.
#[trace("TC-1085", "FR-126-AC-15")]
#[test]
fn an_incomplete_first_binding_blocks_later_findings() {
    let world = config_over(false, WHOLE, DEAD_AT_ZERO, (0, 1));
    let letters = dead_at_zero(&world);
    let mut limits = ModelCheckLimits::default();
    let stopped_in = |limits: ModelCheckLimits| match with_limits(&world, &letters, limits) {
        Ok(ModelCheckOutcome::Stopped { stop, stats })
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting()) =>
        {
            (
                stop.bound.expect("the stop has a bound"),
                stats.product_states,
            )
        }
        other => panic!("expected a stop on max_states, got {other:?}"),
    };
    limits.limits.max_states = 1;
    assert_eq!(
        stopped_in(limits),
        (1, 0),
        "`a` is incomplete: `b` is not evaluated"
    );
    limits.limits.max_states = 6;
    let outcome = with_limits(&world, &letters, limits);
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "a");
    assert_eq!(undefined_at(counterexample).0, 2);
    limits.limits.max_states = 1_000;
    let outcome = with_limits(&world, &letters, limits);
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "a");
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(receiver)
            .collect::<Vec<_>>(),
        ['a', 'a']
    );
    assert_eq!(undefined_at(counterexample).0, 2);

    let tied = config_over(false, WHOLE, DEAD_AT_ZERO, (0, 0));
    let outcome = with_limits(&tied, &dead_at_zero(&tied), limits);
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "a");
    assert_eq!(undefined_at(counterexample).0, 2);
}

/// The AC-15 world's letters, with `on_b` run when the clause is read for
/// `b`: used to ensure a later binding is not evaluated after `a` refutes.
struct Interfering<'w> {
    inner: &'w dyn ModelLetters,
    on_b: Box<dyn Fn() -> Option<filament_exact::Stop> + 'w>,
}

impl ModelLetters for Interfering<'_> {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::units::Reads {
        crate::units::unread()
    }

    fn prepared_clause(&self) -> Option<&PreparedClauseLetters<'_, '_>> {
        self.inner.prepared_clause()
    }

    fn with_c4_position(
        &self,
        authority: &C4MaterializedRead<'_>,
        instance: &ModelInstance,
        position: C4MaterializedPosition<'_>,
        ctx: &mut EvalContext<'_>,
        visit: &mut dyn FnMut(&mut BoundPredicateReader<'_, '_, '_, '_>),
    ) -> Result<(), BorrowedPredicateError> {
        if instance.key == "b" {
            if let Some(stop) = (self.on_b)() {
                return Err(AtomStop::from(stop).into());
            }
        }
        self.inner
            .with_c4_position(authority, instance, position, ctx, visit)
    }

    fn c4_stop(&self, error: BorrowedPredicateError) -> AtomStop {
        self.inner.c4_stop(error)
    }

    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.inner.atom(atom, instance, state, ctx)
    }
}

/// FR-126 "Bindings and ranking": once the first binding refutes, an
/// incomplete result injected into a later binding cannot replace it. The
/// `b` callback must not run in AC-15's world (`a` at 0, `b` at 1).
#[trace("TC-1085")]
#[test]
fn a_later_binding_is_not_evaluated_or_cancelled_after_the_first_refutes() {
    let world = config_over(false, WHOLE, DEAD_AT_ZERO, (0, 1));
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let model = ModelSystem::new(world.unlimited().simulation, &mut exec)
        .expect("the fixture model admits");
    let inner = model
        .clause_letters(&world.package.checked().temporal_clauses()[0], &exec)
        .expect("the fixture clause has a C4 reader");
    let later_was_read = std::cell::Cell::new(false);
    let cancel = Cancel::new();
    let cancel_if_read = cancel.clone();
    let metered = Interfering {
        inner: &inner,
        on_b: Box::new(|| {
            later_was_read.set(true);
            cancel_if_read.cancel(CancelCause::Requested);
            None
        }),
    };
    let outcome = run(&world, &metered, None, ModelCheckLimits::default(), &cancel);
    let counterexample = violated(&outcome);
    assert_eq!(bound(counterexample), "a");
    assert_eq!(undefined_at(counterexample).0, 2);
    assert!(!later_was_read.get());
}
