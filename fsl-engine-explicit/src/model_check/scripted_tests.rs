// SPDX-License-Identifier: AGPL-3.0-or-later
//! Focused tests for the analyzer-owned scripted expansion behavior.

use fsl_engine_kernel::model_check::scripted::{Script, Scripted};

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, Value};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::checking::CheckMode;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{ClauseOutcome, ModelFinding, ModelSimState, ModelSystem};
use fsl_eval::simulation::test_route::with_ctx;
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop, TransitionSystem};
use fsl_eval::temporal::{AtomReading, UndefinedCause};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, TemporalCounterexample, UndefinedLocus,
};
use fsl_replay_base::model_check::item::ModelCheckItem;
use fsl_replay_base::model_check::outcome::ModelCheckOutcome;
use ix_trace_rs::trace;

use crate::model_check::refusal::ModelCheckRefusal;
use crate::model_check::{check_model, ModelCheckRequest};
use crate::units::{clause, config_object, unit, Domain, World};

/// The example unit's post clause: the version advances modulo 3.
const CYCLES: &str = "post Cycles using v on Config::ConfigVersion::attemptUpdate { \
         (pre(self.versionNumber) < 2 and self.versionNumber = pre(self.versionNumber) + 1) \
         or (pre(self.versionNumber) = 2 and self.versionNumber = 0) }\n";
const SAFETY: &str = "always holds(6 mod (2 - c.versionNumber) >= 0)";
const LIVE: &str = "always eventually holds(6 mod (2 - c.versionNumber) >= 0)";

/// The example world (FR-126-AC-11): objects `a` and `b` at `versions`,
/// `formula` over `c: Config::ConfigVersion`, `mod_defined` checked under
/// `Kernel`.
fn world(formula: &str, versions: (i64, i64)) -> World {
    world_in_order(formula, versions, false)
}

/// [`world`] whose universe lists `b` before `a` when `reversed`.
fn world_in_order(formula: &str, versions: (i64, i64), reversed: bool) -> World {
    let domain = Domain::config_version().with_versions_up_to(2);
    let formula = formula.replace(
        "6 mod (2 - c.versionNumber) >= 0",
        "mod_defined(c.versionNumber)",
    );
    let clause = clause("c: Config::ConfigVersion", "", &formula);
    let function =
        "function mod_defined using v(n: Int[0, 2]): Boolean pure { 6 mod (2 - n) >= 0 }\n";
    let text = unit(&domain, "Config", &format!("{CYCLES}{function}{clause}"));
    let (a, b) = (
        ("a", config_object(versions.0)),
        ("b", config_object(versions.1)),
    );
    let objects = if reversed { [b, a] } else { [a, b] };
    World::new_with_mode(domain, &text, &objects, CheckMode::Kernel)
}

/// The versions of `a` and `b` at a state, read without the world.
fn versions_of(world: &World) -> impl Fn(&ModelSimState) -> (i64, i64) + 'static {
    let population = world.extra.domain.key(world.extra.domain.population);
    let field = world
        .extra
        .domain
        .key(&format!("{}/versionNumber", world.extra.domain.object));
    move |state| {
        let read = |object: &str| match state.state().populations[&population][object]
            .fields
            .get(&field)
        {
            Some(value) => match &**value {
                Value::Integer(version) => i64::try_from(version.to_u64().expect("nonnegative version"))
                    .expect("small version"),
                other => panic!("{object}.versionNumber is not an integer: {other:?}"),
            },
            other => panic!("{object}.versionNumber is not an integer: {other:?}"),
        };
        (read("a"), read("b"))
    }
}

/// The letters of the clause's one atom: `6 mod (2 - version) >= 0`,
/// undefined at version 2.
struct Letters<'w> {
    world: &'w World,
    atom: FormulaNodeId,
    /// Cancelled when binding `b` is first read (FR-126-AC-31).
    cancel_at_b: Option<Cancel>,
}

impl<'w> Letters<'w> {
    fn new(world: &'w World) -> Self {
        let atoms = fsl_eval::automaton::translate(
            &world.extra.clauses[0],
            1 << 20,
            Cancel::new(),
        )
        .expect("the clause translates")
        .atoms()
        .to_vec();
        let [atom] = atoms.as_slice() else {
            panic!("one atom, got {atoms:?}");
        };
        Self {
            world,
            atom: *atom,
            cancel_at_b: None,
        }
    }
}

impl ModelLetters for Letters<'_> {
    crate::units::unguarded!();

    fn reads(
        &self,
        _atom: FormulaNodeId,
        _ctx: &EvalContext<'_>,
    ) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        assert_eq!(atom, self.atom);
        if instance.key == "b" {
            if let Some(cancel) = &self.cancel_at_b {
                cancel.cancel(filament_exact::CancelCause::Requested);
            }
        }
        let version = self.world.integer(state, &instance.key, "versionNumber");
        Ok(if version == 2 {
            AtomReading::Undefined(UndefinedCause::Kernel(
                filament_exact::Undefined::DivisionByZero,
            ))
        } else {
            AtomReading::True
        })
    }
}

fn check(
    world: &World,
    max_depth: Option<usize>,
    limits: ModelCheckLimits,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    with_ctx(|ctx| run(
        world,
        max_depth,
        limits,
        Letters::new(world),
        ctx,
    ))
}

fn run(
    world: &World,
    max_depth: Option<usize>,
    limits: ModelCheckLimits,
    letters: Letters<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: world.subject(),
            item: ModelCheckItem::Clause {
                clause: &world.extra.clauses[0],
                letters: &letters,
            },
            max_depth,
            limits,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        ctx,
    )
}

fn violated(outcome: &Result<ModelCheckOutcome, ModelCheckRefusal>) -> &TemporalCounterexample {
    match outcome {
        Ok(ModelCheckOutcome::Violated { counterexample, .. }) => counterexample,
        other => panic!("expected a violation, got {other:?}"),
    }
}

/// AC-27's finding: bound to `b`, the prefix `(0,1) -upd(b)-> (0,2)`,
/// undefined at position 1 by a division by zero.
fn is_the_finding_for_b(counterexample: &TemporalCounterexample) {
    let bound = counterexample.over_binding.as_ref().expect("a binding");
    assert_eq!(bound.key, "b");
    let receivers: Vec<_> = counterexample
        .prefix
        .iter()
        .map(|step| step.transition.receiver().expect("a receiver").to_owned())
        .collect();
    assert_eq!(receivers.len(), 1);
    assert!(receivers[0].contains("\"identity\":\"b\""), "{receivers:?}");
    let CounterexampleKind::UndefinedEvaluation(found) = &counterexample.kind else {
        panic!(
            "expected an undefined evaluation: {:?}",
            counterexample.kind
        );
    };
    assert_eq!(found.site.position, 1);
    assert!(
        matches!(found.site.locus, UndefinedLocus::Atom(_)),
        "{found:?}"
    );
    assert!(
        matches!(
            found.cause,
            UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
        ),
        "{found:?}"
    );
}

/// One transition of the world, to name in a scripted finding.
fn some_transition(world: &World) -> filament_semantic_value::model_transition::ModelTransition {
    with_ctx(|ctx| {
        let system = ModelSystem::new(world.subject().simulation, ctx)
            .expect("the world admits");
        let initial = system.try_initial(ctx).expect("an initial state");
        let expansion = system.successors(&initial[0], ctx).expect("expands");
        expansion.successors[0].0.clone()
    })
}

/// FR-126-AC-29 (TC-1085): over AC-27's subject with the expansion of
/// `(1,1)` recording FR-120's `ContractUndetermined`, `a`'s search ends
/// undecided at `(1,1)`, the first state after the initial one in
/// breadth-first order, while `b`'s undefined letter was read at `(0,2)`,
/// a successor of the initial state: the item returns `b`'s violation.
#[trace("TC-1085", "FR-126-AC-29")]
#[test]
fn a_later_safety_refutation_is_reported_past_an_earlier_undecided_binding() {
    let world = world(SAFETY, (0, 1));
    let versions = versions_of(&world);
    let transition = some_transition(&world);
    let original = fsl_eval::simulation::model::SharedClauseOutcome::from_shared(
        "Guard".to_owned(),
        std::sync::Arc::new(ClauseOutcome::NotBoolean),
    );
    let _script = Scripted::install(move |state| {
        (versions(state) == (1, 1)).then(|| {
            Script::Finding(ModelFinding::ContractUndetermined {
                transition: transition.clone(),
                candidate: None,
                clause: "Guard".to_owned(),
                evaluation: original.clone(),
            })
        })
    });
    let outcome = check(&world, None, ModelCheckLimits::default());
    is_the_finding_for_b(violated(&outcome));
}

/// FR-126-AC-30 (TC-1085): AC-29's subject with the expansion of `(1,1)`
/// ending on FR-120's `max_candidates`, `always eventually
/// holds(mod_defined(c.versionNumber))` with no fairness and no
/// `max_depth` returns `b`'s violation: `a` has no finding, and `b`'s
/// `(0,2)` was discovered by the expansion of `(0,1)`.
#[trace("TC-1085", "FR-126-AC-30")]
#[test]
fn a_tp4_binding_that_ends_on_max_candidates_does_not_end_the_item() {
    let world = world(LIVE, (0, 1));
    let versions = versions_of(&world);
    let _script = Scripted::install(move |state| {
        (versions(state) == (1, 1)).then(|| {
            Script::Stop(ExpansionStop {
                allocation_requested: None,
                cause: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                limit: Some(ExpansionLimit::MaxCandidates),
                kernel: None,
            })
        })
    });
    let outcome = check(&world, None, ModelCheckLimits::default());
    is_the_finding_for_b(violated(&outcome));
}

/// FR-126-AC-30 (TC-1085), the universe list `[b, a]`: the same expansion
/// ending on `max_candidates` at `(1,1)` gives the same violation, bound
/// to `b`, which is now decided first; `a` is not decided.
#[trace("TC-1085", "FR-126-AC-30")]
#[test]
fn a_tp4_binding_that_ends_on_max_candidates_does_not_end_the_item_in_either_order() {
    let world = world_in_order(LIVE, (0, 1), true);
    let versions = versions_of(&world);
    let _script = Scripted::install(move |state| {
        (versions(state) == (1, 1)).then(|| {
            Script::Stop(ExpansionStop {
                allocation_requested: None,
                cause: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                limit: Some(ExpansionLimit::MaxCandidates),
                kernel: None,
            })
        })
    });
    let outcome = check(&world, None, ModelCheckLimits::default());
    is_the_finding_for_b(violated(&outcome));
}

/// FR-126-AC-31 (TC-1085): `always eventually
/// holds(mod_defined(c.versionNumber))` with no fairness constraint and
/// `max_depth` 1 over `[a, b]` ends binding `a` at `BoundReached{depth: 1}`;
/// the run cancelled when binding `b` is first read returns
/// `Stopped{Cancelled, limit: None}`, not `a`'s outcome.
#[trace("TC-1085", "FR-126-AC-31")]
#[test]
fn a_cancellation_when_binding_b_is_read_overrides_binding_a() {
    let world = world(LIVE, (0, 1));
    let outcome = with_ctx(|ctx| {
        let mut letters = Letters::new(&world);
        letters.cancel_at_b = Some(ctx.bounds().cancel().clone());
        run(&world, Some(1), ModelCheckLimits::default(), letters, ctx)
    });
    assert!(
        matches!(
            outcome,
            Ok(ModelCheckOutcome::Stopped {
                cause: fsl_replay_base::result::terminal_data::IncompleteCause::Cancelled { .. },
                limit: None,
                ..
            })
        ),
        "{outcome:?}"
    );
}
