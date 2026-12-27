// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-420 "Windows on an idle tail" through the shipped sampled
//! readers, on TC-709's `Wake` (`go` at 1 ms, then an idle tail at
//! `phase = 1`, `x = 1 ms`, `x` never reset).
//!
//! Each claim here is a checked discrete claim of the same shape whose
//! predicates are replaced, through the provider constructors, by
//! clock-reading ones, so that shapes and bounds the source spells less
//! directly are read too: FR-230 convex parts
//! built from the checked `phase` predicates and atomic constraints on the
//! call's clock `x`. Each is then settled by `check_statistical`, so the
//! window start, the run end and the idle-tail rules are the ones that ship.
//! The expected values are the step 2 design note's, derived by hand.

use filament_checked::model::temporal::{CheckedFormula, CheckedInterval, FormulaNode};
use filament_checked::model::timed::CheckedClockConstraint;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};

use filament_checked::model::probabilistic::Bound;
use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::FractionMeasure;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::ClockId;
use filament_exact::{Cancel, Rational};
use filament_semantic_value::selection::DefinitionRef;
use fsl_analyze::statistical::{
    check_statistical, monotone, witness_reader, Monotone, StatisticalRequest,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::TimedSystem;
use fsl_eval::simulation::{SampleEnd, StateKey};
use fsl_replay::statistical::{
    replay_sampled_witness, Decision, IdleTailReason, SampledWitnessReplay, StatisticalLimits,
    StatisticalMethod, StatisticalOutcome, StatisticalStop, StatisticalUnsupported,
    StatisticalVerdict, TimedSampling, WitnessReplay,
};
use fsl_semantics::source::ClaimFacts;
use ix_trace_rs::trace;

use super::clock_predicate::{body, document};
use super::models::PROFILES;
use crate::timed_world::{self, World};

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn ms(value: i64) -> Rational {
    ratio(value, 1)
}

/// The claims over `Wake` whose shapes the tests take, each over the
/// discrete `phase` only, so that they check.
const TEMPLATES: &[(&str, &str)] = &[
    (
        "Ge",
        "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
         within 2 ms <= 1 ms]",
    ),
    (
        "Le",
        "probability <= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
         within 2 ms <= 1 ms]",
    ),
    (
        "Quantile",
        "quantile 0.5 of (elapsed from holds(c.phase = 0) until holds(c.phase = 0) \
         within 2 ms) <= 1 ms",
    ),
    (
        "Mean4",
        "mean of (fraction holds(c.phase = 0) over [0, 4 ms]) <= 0.25",
    ),
    (
        "Mean1",
        "mean of (fraction holds(c.phase = 0) over [0, 1 ms]) <= 0.25",
    ),
    (
        "AtMostQuarter",
        "probability >= 0.5 [fraction holds(c.phase = 0) over [0, 4 ms] <= rational(1, 4)]",
    ),
    (
        "AtLeastHalf",
        "probability >= 0.5 [fraction holds(c.phase = 0) over [0, 4 ms] >= rational(1, 2)]",
    ),
    (
        "ByDelay",
        "mean of (fraction holds(c.phase = 0) over [0, 4 ms] weighted by delay) <= 0.25",
    ),
    (
        "ByCost",
        "mean of (fraction holds(c.phase = 0) over [0, 4 ms] weighted by cost) <= 0.25",
    ),
    (
        "Steps4",
        "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 1) \
         within 4 ms <= 0]",
    ),
    (
        "Steps1",
        "probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 1) \
         within 1 ms <= 0]",
    ),
    (
        "Eventually4",
        "probability >= 0.5 [eventually[0 ms, 4 ms] holds(c.phase = 0)]",
    ),
    (
        "Eventually1",
        "probability >= 0.5 [eventually[0 ms, 1 ms] holds(c.phase = 0)]",
    ),
    (
        "Always4",
        "probability >= 0.5 [always[0 ms, 4 ms] holds(c.phase = 0)]",
    ),
    (
        "NotAlways",
        "probability >= 0.5 [not always[0 ms, 4 ms] holds(c.phase = 0)]",
    ),
    (
        "Implies",
        "probability >= 0.5 [eventually[0 ms, 4 ms] holds(c.phase = 0) implies holds(c.phase = 1)]",
    ),
];

/// `Wake` with every template claim and the reward `cost` of `go`.
fn wake() -> World {
    let claims: String = TEMPLATES
        .iter()
        .map(|(name, form)| {
            format!(
                "probabilistic {name} using ev on M over (c: M::Call) under W on origin \
                 with alpha 0.1, beta 0.1, indifference 0.005 {{ {form} }}\n"
            )
        })
        .collect();
    timed_world::world(
        &document(),
        PROFILES,
        &body(&format!("reward cost on M::Call::go = 1;\n{claims}")),
    )
}

fn template<'w>(world: &'w World, name: &str) -> fsl_replay::ClaimRef<'w> {
    crate::claims::claim_ref(world.package.checker_record(), name)
}

/// The checked `phase = 0` and `phase = 1` predicates of the `Ge` template.
fn phases(world: &World) -> (CheckedPredicate, CheckedPredicate) {
    let ProbForm::Probability {
        event:
            Event::Compare {
                measure: BoundedMeasure::Elapsed { from, until, .. },
                ..
            },
        ..
    } = template(world, "Ge").claim().form()
    else {
        panic!("an elapsed comparison");
    };
    (source_predicate(from), source_predicate(until))
}

/// A copy of `predicate`, which must read a source body.
fn source_predicate(predicate: &CheckedPredicate) -> CheckedPredicate {
    let body = predicate.body().expect("a source predicate");
    filament_checked::construct::checked_probabilistic_predicate(
        Some(
            body.checked_copy(fixture_bounds(), fixture_storage())
                .expect("fixture predicate fits"),
        ),
        None,
        predicate.slots(),
    )
}

fn copy_bound(bound: &Bound) -> Bound {
    match bound {
        Bound::AtLeast(value) => Bound::AtLeast(value.fixture_copy()),
        Bound::AtMost(value) => Bound::AtMost(value.fixture_copy()),
    }
}

/// `x op bound ms` on the call's clock, its only clock place.
fn x(op: ClockOp, bound: Rational) -> CheckedClockConstraint {
    filament_checked::construct::checked_clock_constraint(
        ClockId::from_index(0),
        Vec::new(),
        Vec::new(),
        None,
        op,
        bound,
        None,
    )
}

/// The clock-reading predicate `data and x op bound`, `x op bound` alone
/// when `data` is `None`.
fn clocked(data: Option<CheckedPredicate>, op: ClockOp, bound: Rational) -> CheckedPredicate {
    filament_checked::construct::checked_clocked_predicate(
        1,
        vec![filament_checked::construct::claim_clock_part(
            data,
            vec![x(op, bound)],
        )],
    )
}

/// A template claim rebuilt with another form, beside the facts of the
/// template it was rebuilt from.
pub(super) struct Rebuilt<'w> {
    claim: CheckedProbabilisticClaim,
    facts: &'w ClaimFacts,
}

impl<'a> From<&'a Rebuilt<'_>> for fsl_replay::ClaimRef<'a> {
    fn from(rebuilt: &'a Rebuilt<'_>) -> Self {
        fsl_replay::ClaimRef::new(&rebuilt.claim, rebuilt.facts)
    }
}

/// `base` with `form` in place of its own.
///
/// # Panics
///
/// When `base` is an `on each` claim.
fn with_form<'w>(base: fsl_replay::ClaimRef<'w>, form: ProbForm) -> Rebuilt<'w> {
    assert!(!base.activation().is_each(), "an on-origin claim");
    let claim = filament_checked::construct::checked_probabilistic_claim(
        base.name().to_owned(),
        base.subject().clone(),
        base.profile(),
        base.scheduler().clone(),
        base.fairness().to_vec(),
        filament_checked::construct::claim_activation(None, None, None),
        form,
        base.confidence().map(|confidence| {
            filament_checked::construct::confidence(
                confidence.alpha().fixture_copy(),
                confidence.beta().fixture_copy(),
                confidence.indifference().fixture_copy(),
            )
        }),
        base.over().map(|(binder, value_type, node)| {
            (
                binder.to_owned(),
                value_type
                    .checked_copy(fixture_bounds(), fixture_storage())
                    .expect("fixture over type fits"),
                node.cloned(),
            )
        }),
        base.claim().occurrence().cloned(),
    );
    Rebuilt {
        claim,
        facts: base.facts(),
    }
}

/// The template `name`'s elapsed or steps measure with `A` and `B` replaced.
fn measured<'w>(
    world: &'w World,
    name: &str,
    from: CheckedPredicate,
    until: CheckedPredicate,
) -> Rebuilt<'w> {
    let base = template(world, name);
    let measure = |measure: &BoundedMeasure| match measure {
        BoundedMeasure::Elapsed { within, .. } => BoundedMeasure::Elapsed {
            from: Box::new(from),
            until: Box::new(until),
            within: within.fixture_copy(),
        },
        BoundedMeasure::Steps {
            within,
            timed_within,
            ..
        } => BoundedMeasure::Steps {
            from: Box::new(from),
            until: Box::new(until),
            within: *within,
            timed_within: timed_within.as_ref().map(FixtureCheckedCopy::fixture_copy),
        },
        other => panic!("an elapsed or steps measure: {other:?}"),
    };
    let form = match base.form() {
        ProbForm::Probability {
            bound,
            event:
                Event::Compare {
                    measure: m,
                    bound: compared,
                },
        } => ProbForm::Probability {
            bound: copy_bound(bound),
            event: Event::Compare {
                measure: measure(m),
                bound: copy_bound(compared),
            },
        },
        ProbForm::Quantile {
            q,
            measure: m,
            threshold,
        } => ProbForm::Quantile {
            q: q.fixture_copy(),
            measure: measure(m),
            threshold: copy_bound(threshold),
        },
        other => panic!("a measured form: {other:?}"),
    };
    with_form(base, form)
}

/// The template `name`'s fraction with its predicate replaced.
fn fraction<'w>(world: &'w World, name: &str, predicate: CheckedPredicate) -> Rebuilt<'w> {
    let base = template(world, name);
    let replaced = |fraction: &FractionMeasure| {
        filament_checked::construct::fraction_measure(
            predicate,
            fraction.window(),
            fraction
                .timed_window()
                .map(FixtureCheckedCopy::fixture_copy),
            fraction.weight().cloned(),
        )
    };
    let form = match base.form() {
        ProbForm::MeanOfFraction { bound, fraction } => ProbForm::MeanOfFraction {
            bound: copy_bound(bound),
            fraction: replaced(fraction),
        },
        ProbForm::Probability {
            bound,
            event:
                Event::Compare {
                    measure: BoundedMeasure::Fraction(fraction),
                    bound: compared,
                },
        } => ProbForm::Probability {
            bound: copy_bound(bound),
            event: Event::Compare {
                measure: BoundedMeasure::Fraction(replaced(fraction)),
                bound: copy_bound(compared),
            },
        },
        other => panic!("a fraction form: {other:?}"),
    };
    with_form(base, form)
}

fn copy_formula(formula: &CheckedFormula) -> CheckedFormula {
    use filament_semantic_value::bound::TimedInterval;
    let copy_interval = |interval: &CheckedInterval| match interval {
        CheckedInterval::Steps(interval) => CheckedInterval::Steps(*interval),
        CheckedInterval::Timed(interval) => {
            let lower = interval.lower().fixture_copy();
            let copied = match interval.upper() {
                Some(upper) => TimedInterval::new(
                    lower,
                    interval.lower_closed(),
                    upper.fixture_copy(),
                    interval.upper_closed(),
                    fixture_bounds(),
                    fixture_storage(),
                ),
                None => TimedInterval::unbounded(lower, interval.lower_closed(), fixture_bounds()),
            };
            CheckedInterval::Timed(copied.expect("the checked fixture interval copies"))
        }
    };
    let nodes = formula
        .nodes()
        .iter()
        .map(|node| match node {
            FormulaNode::Constant(value) => FormulaNode::Constant(*value),
            FormulaNode::Holds => FormulaNode::Holds,
            FormulaNode::Aggregate => FormulaNode::Aggregate,
            FormulaNode::Not(operand) => FormulaNode::Not(*operand),
            FormulaNode::And(left, right) => FormulaNode::And(*left, *right),
            FormulaNode::Or(left, right) => FormulaNode::Or(*left, *right),
            FormulaNode::Implies(left, right) => FormulaNode::Implies(*left, *right),
            FormulaNode::Unary {
                operator,
                interval,
                operand,
            } => FormulaNode::Unary {
                operator: *operator,
                interval: interval.as_ref().map(copy_interval),
                operand: *operand,
            },
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => FormulaNode::Binary {
                operator: *operator,
                interval: interval.as_ref().map(copy_interval),
                left: *left,
                right: *right,
            },
        })
        .collect();
    filament_checked::construct::checked_formula(nodes, formula.root())
}

/// The template `name`'s formula with its one `holds` atom replaced by
/// `atom`, and its other atoms kept.
fn formula<'w>(world: &'w World, name: &str, atom: CheckedPredicate) -> Rebuilt<'w> {
    let base = template(world, name);
    let ProbForm::Probability {
        bound,
        event:
            Event::Formula {
                formula,
                horizon,
                timed_horizon,
            },
    } = base.form()
    else {
        panic!("a formula event");
    };
    let first = formula
        .formula()
        .nodes()
        .iter()
        .position(|node| matches!(node, FormulaNode::Holds { .. }))
        .expect("a holds atom");
    assert!(
        formula.conditions().contains_key(&first),
        "the holds atom is read by a predicate"
    );
    let mut conditions: std::collections::BTreeMap<_, _> = formula
        .conditions()
        .iter()
        .filter(|(index, _)| **index != first)
        .map(|(index, predicate)| (*index, source_predicate(predicate)))
        .collect();
    conditions.insert(first, atom);
    let form = ProbForm::Probability {
        bound: copy_bound(bound),
        event: Event::Formula {
            formula: filament_checked::construct::checked_probabilistic_temporal_formula(
                copy_formula(formula.formula()),
                conditions,
            ),
            horizon: *horizon,
            timed_horizon: timed_horizon.as_ref().map(FixtureCheckedCopy::fixture_copy),
        },
    };
    with_form(base, form)
}

fn sampler() -> DefinitionRef {
    DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").expect("a valid DefinitionRef")
}

/// `claim` settled by EN-4 under TC-709 step 5's method and seed, keeping
/// one witness. A decided run here draws 46,052 samples; the draw limit
/// stops a run whose samples are never counted (a quantile that no sample
/// activates) after about twice that, instead of FR-191's default 2^26.
pub(super) fn settle<'c>(
    world: &World,
    claim: impl Into<fsl_replay::ClaimRef<'c>>,
) -> StatisticalOutcome {
    let claim = claim.into();
    check_statistical(
        StatisticalRequest {
            workers: 1,
            audit_samples: None,
            subject: ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            method: StatisticalMethod::Okamoto,
            seed: 7,
            sampler: sampler(),
            limits: StatisticalLimits {
                max_draws: 100_000,
                ..StatisticalLimits::default()
            },
            max_witnesses: 1,
            symmetry: Vec::new(),
            timed_sampling: TimedSampling::default(),
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the claim runs")
}

pub(super) fn verdict(outcome: StatisticalOutcome) -> StatisticalVerdict {
    match outcome {
        StatisticalOutcome::Completed(verdict) => *verdict,
        other => panic!("a completed run: {other:?}"),
    }
}

/// The estimate and decision of a completed run.
fn decided<'c>(
    world: &World,
    claim: impl Into<fsl_replay::ClaimRef<'c>>,
) -> (Option<Rational>, Decision) {
    let verdict = verdict(settle(world, claim));
    (verdict.estimate, verdict.decision)
}

/// The timed state just after `go`, the idle tail's first position.
pub(super) fn after_go(world: &World) -> StateKey {
    let system = world.system();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&system, "M", &exec).expect("the subject is timed");
    let initial = timed
        .initial(&exec)
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let delayed = timed
        .delay(&initial, &ms(1), &mut exec)
        .expect("the delay reads")
        .expect("the delay is admissible");
    let (_, after) = timed
        .steps(&delayed, &mut exec)
        .expect("the steps read")
        .remove(0);
    timed.state_key(&after, &exec).expect("the state encodes")
}

fn assert_not_stochastic<'c>(
    world: &World,
    claim: impl Into<fsl_replay::ClaimRef<'c>>,
    case: &str,
) {
    match settle(world, claim) {
        StatisticalOutcome::Unsupported {
            cause: StatisticalUnsupported::NotStochasticIdleTail { state },
            ..
        } => assert_eq!(state, after_go(world), "{case}"),
        other => panic!("{case}: not stochastic on the idle tail, got {other:?}"),
    }
}

fn assert_undecided<'c>(world: &World, claim: impl Into<fsl_replay::ClaimRef<'c>>, case: &str) {
    match settle(world, claim) {
        StatisticalOutcome::Stopped {
            stop: StatisticalStop::IdleTailUndecided(stopped),
            ..
        } => assert_eq!(
            (stopped.state, stopped.reason),
            (after_go(world), IdleTailReason::ClockPredicate),
            "{case}"
        ),
        other => panic!("{case}: idle-tail-undecided, got {other:?}"),
    }
}

/// FR-254-AC-11's quantile: `x >= 2 ms` holds at neither sampled position
/// and after a delay of 1 ms on the tail. The empty completion is not
/// counted; one with a stutter at 2 ms or later is counted and censored, so
/// the readings differ at trace 0.
///
/// An `elapsed` window starts at `A`, so `A`'s activating delays are not cut
/// at a window end: `probability >= 0.5 [elapsed from holds(x >= 3 ms) until
/// holds(phase = 1) within 2 ms <= 1 ms]` activates after a delay of 2 ms,
/// past `within` from the tail's first position, with `B` holding (elapsed
/// 0, true) where the empty completion is false: not stochastic, never
/// rejected as if no completion could activate.
#[trace("TC-709")]
#[test]
fn a_clock_start_measure_that_differs_between_completions_is_not_stochastic() {
    let world = wake();
    let (phase_zero, phase_one) = phases(&world);
    let quantile = measured(
        &world,
        "Quantile",
        clocked(None, ClockOp::GreaterOrEqual, ms(2)),
        phase_zero,
    );
    assert_not_stochastic(&world, &quantile, "AC-11's quantile");
    let late = measured(
        &world,
        "Ge",
        clocked(None, ClockOp::GreaterOrEqual, ms(3)),
        phase_one,
    );
    assert_not_stochastic(&world, &late, "x >= 3 ms");
}

/// The `elapsed` comparisons of the design note (T4, T6, T7, T8b, T8c, T9):
/// - T4 (FR-254-AC-12): `x >= 1 ms` and `phase = 1` both first hold at the
///   sampled 1 ms position, so elapsed is 0: estimate 1, accepted.
/// - T6: the ticket's model, `x >= 2 ms` until `phase = 0`. Not activated
///   counts false under `>=`; activated is censored, false: estimate 0,
///   rejected, and its witness ends `idle-tail`.
/// - T7: `phase = 0 and x >= 2 ms` can never hold on the tail: not activated
///   on every completion, rejected, and its witness ends `complete`.
/// - T8b: `x > 1 ms` until `phase = 1`: activated reads 0, true; the empty
///   completion false under `>=`: not stochastic.
/// - T8c: the same under `<=`, where not activated counts true: estimate
///   1 against `<= 0.5`, rejected.
/// - T9: `phase = 1` until `x >= 2 ms`: the window starts at 1 ms and `B`
///   can still hold in it, at a stutter from 2 ms: undecided.
#[trace("TC-709", "FR-254-AC-12")]
#[test]
fn clock_reading_elapsed_measures_read_over_every_completion() {
    let world = wake();
    let (phase_zero, phase_one) = phases(&world);
    let copy = source_predicate;

    let t4 = measured(
        &world,
        "Ge",
        clocked(None, ClockOp::GreaterOrEqual, ms(1)),
        copy(&phase_one),
    );
    assert_eq!(
        decided(&world, &t4),
        (Some(ms(1)), Decision::Accepted),
        "T4"
    );

    let t6 = measured(
        &world,
        "Ge",
        clocked(None, ClockOp::GreaterOrEqual, ms(2)),
        copy(&phase_zero),
    );
    let t6_verdict = verdict(settle(&world, &t6));
    assert_eq!(
        (&t6_verdict.estimate, &t6_verdict.decision),
        (&Some(ms(0)), &Decision::Rejected),
        "T6"
    );
    assert_eq!(
        t6_verdict.witnesses.first().and_then(|w| w.end.clone()),
        Some(SampleEnd::DenseIdleTail),
        "T6's witness"
    );

    let t7 = measured(
        &world,
        "Ge",
        clocked(Some(copy(&phase_zero)), ClockOp::GreaterOrEqual, ms(2)),
        copy(&phase_one),
    );
    let t7_verdict = verdict(settle(&world, &t7));
    assert_eq!(
        (&t7_verdict.estimate, &t7_verdict.decision),
        (&Some(ms(0)), &Decision::Rejected),
        "T7"
    );
    assert_eq!(
        t7_verdict.witnesses.first().and_then(|w| w.end.clone()),
        Some(SampleEnd::Complete),
        "T7's witness"
    );

    let t8b = measured(
        &world,
        "Ge",
        clocked(None, ClockOp::Greater, ms(1)),
        copy(&phase_one),
    );
    assert_not_stochastic(&world, &t8b, "T8b");

    let t8c = measured(
        &world,
        "Le",
        clocked(None, ClockOp::Greater, ms(1)),
        copy(&phase_one),
    );
    assert_eq!(
        decided(&world, &t8c),
        (Some(ms(1)), Decision::Rejected),
        "T8c"
    );

    let t9 = measured(
        &world,
        "Ge",
        copy(&phase_one),
        clocked(None, ClockOp::GreaterOrEqual, ms(2)),
    );
    assert_undecided(&world, &t9, "T9");
}

/// FSpec FR-410 "Witness replay" through the shipped reader: T6's and T7's
/// trace-0 records replay as written, and each with its end rewritten (T6's
/// to `complete`, T7's to `idle-tail`) disagrees.
#[trace("TC-709")]
#[test]
fn a_clock_start_witness_replays_only_with_its_own_end() {
    let world = wake();
    let (phase_zero, phase_one) = phases(&world);
    let copy = source_predicate;
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .expect("a timed subject");
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("W")
        .expect("the workload checks");
    let cancel = Cancel::new();
    for (claim, rewritten) in [
        (
            measured(
                &world,
                "Ge",
                clocked(None, ClockOp::GreaterOrEqual, ms(2)),
                copy(&phase_zero),
            ),
            SampleEnd::Complete,
        ),
        (
            measured(
                &world,
                "Ge",
                clocked(Some(copy(&phase_zero)), ClockOp::GreaterOrEqual, ms(2)),
                copy(&phase_one),
            ),
            SampleEnd::DenseIdleTail,
        ),
    ] {
        let verdict = verdict(settle(&world, &claim));
        let mut witness = verdict
            .witnesses
            .into_iter()
            .next()
            .expect("a witness of trace 0");
        let replay_root = crate::route::TestRoot::with_cancel(&cancel);
        let mut reader = witness_reader(
            &system,
            &world.package,
            fsl_replay::ClaimRef::from(&claim),
            &sampler(),
            replay_root.exec(),
        )
        .expect("the timed claim is readable");
        let replay = WitnessReplay {
            system: &system,
            timed: Some(&timed),
            workload,
            provenance: &verdict.provenance,
        };
        assert!(
            matches!(
                replay_sampled_witness(&replay, &witness, &mut reader, &mut replay_root.exec()),
                Ok(SampledWitnessReplay::Reproduced)
            ),
            "{:?}",
            witness.end
        );
        witness.end = Some(rewritten);
        assert!(
            matches!(
                replay_sampled_witness(&replay, &witness, &mut reader, &mut replay_root.exec()),
                Ok(SampledWitnessReplay::Inconclusive(_))
            ),
            "{:?}",
            witness.end
        );
    }
}

/// FND-003's `steps` vectors. `steps from holds(x >= 2 ms) until
/// holds(phase = 1) within 4 ms <= 0`: the window is `[0, 4 ms]`, so `A`
/// activates at a stutter after a delay in `[1 ms, 3 ms]` with `B` holding:
/// 0 steps, true, while the empty completion is false: not stochastic.
/// Within 1 ms the tail starts at the window's end, so no completion
/// activates: rejected, estimate 0. With `x >= 5 ms` within 4 ms the tail is
/// inside the window, but `A` holds only after a delay of 4 ms, past the
/// window's last delay, 3 ms: no completion activates, rejected, estimate 0.
#[trace("TC-709")]
#[test]
fn a_clock_start_steps_measure_reads_only_inside_its_window() {
    let world = wake();
    let (_, phase_one) = phases(&world);
    let copy = source_predicate;
    let open = measured(
        &world,
        "Steps4",
        clocked(None, ClockOp::GreaterOrEqual, ms(2)),
        copy(&phase_one),
    );
    assert_not_stochastic(&world, &open, "within 4 ms");
    let closed = measured(
        &world,
        "Steps1",
        clocked(None, ClockOp::GreaterOrEqual, ms(2)),
        copy(&phase_one),
    );
    assert_eq!(
        decided(&world, &closed),
        (Some(ms(0)), Decision::Rejected),
        "within 1 ms"
    );
    let late = measured(
        &world,
        "Steps4",
        clocked(None, ClockOp::GreaterOrEqual, ms(5)),
        copy(&phase_one),
    );
    assert_eq!(
        decided(&world, &late),
        (Some(ms(0)), Decision::Rejected),
        "x >= 5 ms within 4 ms"
    );
}

/// The fractions of the design note and of FND-002, `k` and `n` the
/// sampled positions where `P` holds and all of them (0 and 1 ms):
/// - T3 (FR-254-AC-11): `x >= 2 ms` over `[0, 4 ms]` changes truth on the
///   tail's delays `(0, 3 ms]`: undecided.
/// - T5 (FR-254-AC-12): over `[0, 1 ms]` the tail starts at the window's
///   end, so only the empty completion: value 0, accepted.
/// - `x > 1 ms` over `[0, 4 ms] <= 1/4`: `k = 0`, `n = 2` and the tail's
///   one truth true, so `m / (2 + m)` is at most 1/4 at `m = 0` only: not
///   stochastic. Reading the tail by the 1 ms position (false) would give 0
///   on every completion instead.
/// - `x >= 1 ms` over `[0, 4 ms] >= 1/2`: `k = 1`, the tail true, so
///   `(1 + m) / (2 + m) >= 1/2` for every `m`: estimate 1, accepted.
/// - delay-weighted `x >= 2 ms`: the truth changes after `t0`: undecided;
///   `x >= 1 ms` is one truth from `t0` on, and the delays weigh 0 ms to 1 ms
///   false and 1 ms to 4 ms true: 3/4, rejected.
/// - `weighted by cost`: a stutter weighs 0, so the value is `go`'s weight on
///   the first position, where `x >= 2 ms` is false: 0, accepted.
#[trace("TC-709", "FR-254-AC-12")]
#[test]
fn clock_reading_fractions_read_their_tail_truth() {
    let world = wake();
    assert_undecided(
        &world,
        &fraction(
            &world,
            "Mean4",
            clocked(None, ClockOp::GreaterOrEqual, ms(2)),
        ),
        "T3",
    );
    assert_eq!(
        decided(
            &world,
            &fraction(
                &world,
                "Mean1",
                clocked(None, ClockOp::GreaterOrEqual, ms(2))
            )
        ),
        (Some(ms(0)), Decision::Accepted),
        "T5"
    );
    assert_not_stochastic(
        &world,
        &fraction(
            &world,
            "AtMostQuarter",
            clocked(None, ClockOp::Greater, ms(1)),
        ),
        "x > 1 ms <= 1/4",
    );
    assert_eq!(
        decided(
            &world,
            &fraction(
                &world,
                "AtLeastHalf",
                clocked(None, ClockOp::GreaterOrEqual, ms(1))
            )
        ),
        (Some(ms(1)), Decision::Accepted),
        "x >= 1 ms >= 1/2"
    );
    assert_undecided(
        &world,
        &fraction(
            &world,
            "ByDelay",
            clocked(None, ClockOp::GreaterOrEqual, ms(2)),
        ),
        "by delay, x >= 2 ms",
    );
    assert_eq!(
        decided(
            &world,
            &fraction(
                &world,
                "ByDelay",
                clocked(None, ClockOp::GreaterOrEqual, ms(1))
            )
        ),
        (Some(ratio(3, 4)), Decision::Rejected),
        "by delay, x >= 1 ms"
    );
    assert_eq!(
        decided(
            &world,
            &fraction(
                &world,
                "ByCost",
                clocked(None, ClockOp::GreaterOrEqual, ms(2))
            )
        ),
        (Some(ms(0)), Decision::Accepted),
        "by cost"
    );
}

/// The design note's T10 and the formula rule:
/// - `eventually[0 ms, 4 ms] holds(x >= 2 ms)` is false at the sampled
///   positions and true with a stutter at 2 ms: undecided.
/// - `eventually[0 ms, 1 ms] holds(x >= 1 ms)` holds at 1 ms, the window's
///   end: estimate 1, accepted.
/// - `eventually[0 ms, 4 ms] holds(x >= 1 ms)` holds at 1 ms and a later
///   position only adds a witness: accepted.
/// - `always[0 ms, 4 ms] holds(x <= 1/2 ms)` fails at 1 ms and a later
///   position only adds a counterexample: rejected.
/// - `not always[0 ms, 4 ms] holds(x <= 3 ms)` is false at the sampled
///   positions and true with a stutter at 7/2 ms: undecided, never decided as
///   though `not` kept the direction of `always`.
/// - `eventually[0 ms, 4 ms] holds(x >= 2 ms) implies holds(phase = 1)` is
///   true at the sampled positions and false with a stutter at 2 ms:
///   undecided, never decided as though `implies` were `or`.
#[trace("TC-709")]
#[test]
fn a_clock_atom_formula_is_decided_only_where_the_sampled_positions_fix_it() {
    let world = wake();
    let atom = |op, bound| clocked(None, op, bound);
    assert_undecided(
        &world,
        &formula(&world, "Eventually4", atom(ClockOp::GreaterOrEqual, ms(2))),
        "T10",
    );
    assert_eq!(
        decided(
            &world,
            &formula(&world, "Eventually1", atom(ClockOp::GreaterOrEqual, ms(1)))
        ),
        (Some(ms(1)), Decision::Accepted),
        "T10's control"
    );
    assert_eq!(
        decided(
            &world,
            &formula(&world, "Eventually4", atom(ClockOp::GreaterOrEqual, ms(1)))
        ),
        (Some(ms(1)), Decision::Accepted),
        "rising and met"
    );
    assert_eq!(
        decided(
            &world,
            &formula(&world, "Always4", atom(ClockOp::LessOrEqual, ratio(1, 2)))
        ),
        (Some(ms(0)), Decision::Rejected),
        "falling and failed"
    );
    assert_undecided(
        &world,
        &formula(&world, "NotAlways", atom(ClockOp::LessOrEqual, ms(3))),
        "not always",
    );
    assert_undecided(
        &world,
        &formula(&world, "Implies", atom(ClockOp::GreaterOrEqual, ms(2))),
        "implies",
    );
}

/// The direction rule over checked formulas that read the discrete state:
/// `eventually` under `and`/`or` rises, `always` falls, a mix of the two,
/// a temporal operand under `not` or `implies`, a nested temporal operator
/// and `until` move both ways, and a state-level `not` keeps the direction.
#[trace("TC-709")]
#[test]
fn the_direction_of_a_formula_is_read_from_its_operators() {
    let cases: [(&str, Option<Monotone>); 9] = [
        (
            "eventually[0 ms, 4 ms] holds(c.phase = 0) or eventually[0 ms, 2 ms] holds(c.phase = 1)",
            Some(Monotone::Rising),
        ),
        (
            "always[0 ms, 4 ms] holds(c.phase = 0) and always[0 ms, 2 ms] holds(c.phase = 1)",
            Some(Monotone::Falling),
        ),
        (
            "holds(not (c.phase = 0)) and eventually[0 ms, 4 ms] holds(c.phase = 1)",
            Some(Monotone::Rising),
        ),
        (
            "eventually[0 ms, 4 ms] holds(c.phase = 0) and always[0 ms, 2 ms] holds(c.phase = 1)",
            None,
        ),
        ("not always[0 ms, 4 ms] holds(c.phase = 0)", None),
        ("not eventually[0 ms, 4 ms] holds(c.phase = 0)", None),
        (
            "holds(c.phase = 0) implies eventually[0 ms, 4 ms] holds(c.phase = 1)",
            None,
        ),
        (
            "eventually[0 ms, 4 ms] always[0 ms, 1 ms] holds(c.phase = 1)",
            None,
        ),
        (
            "holds(c.phase = 0) until[0 ms, 4 ms] holds(c.phase = 1)",
            None,
        ),
    ];
    let claims: String = cases
        .iter()
        .enumerate()
        .map(|(index, (event, _))| {
            format!(
                "probabilistic Case{index} using ev on M over (c: M::Call) under W on origin \
                 with alpha 0.1, beta 0.1, indifference 0.005 \
                 {{ probability >= 0.5 [{event}] }}\n"
            )
        })
        .collect();
    let world = timed_world::world(&document(), PROFILES, &body(&claims));
    for (index, (event, expected)) in cases.iter().enumerate() {
        let ProbForm::Probability {
            event: Event::Formula { formula, .. },
            ..
        } = template(&world, &format!("Case{index}")).claim().form()
        else {
            panic!("{event}: a formula event");
        };
        assert_eq!(monotone(formula.formula()), *expected, "{event}");
    }
}
