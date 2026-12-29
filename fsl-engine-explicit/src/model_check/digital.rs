// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-243's digital-clock route of EN-1: an authored temporal clause over a
//! closed timed subject decided by explicit-state search over the subject's
//! integer-clock reading (ADR-028 TA-1 to TA-3), the cross-check of EN-6's
//! zone verdict a caller selects with `options.method` `digital-clocks`
//! (FR-632). EN-6 never digitises (FR-239); this route is EN-1's.
//!
//! **The closed condition (TA-2).** Before any state is explored, every
//! clock constraint of the subject's guards and time invariants and every
//! timed interval of the claim must be non-strict; a strict one declines
//! the item naming it ([`DigitalRefusal::Strict`]). A closed claim whose
//! verdict digitisation does not preserve is declined next, naming the rule
//! and the part ([`DigitalRefusal::NotDigitisable`], FR-243).
//! Every delay a counterexample takes is a valid dense delay.
//!
//! **The reading (TA-3).** Every constant of the model and of the claim is
//! scaled by their common denominator to whole units. A timed state is the
//! discrete state with each clock at a whole number of units, capped one
//! unit past the largest constant, where every constraint reads it as it
//! reads any larger value. A delay move advances every clock by one unit and
//! is admissible where the subject's time invariants hold after it and the
//! state is not urgent (FR-231 "Delay"); a discrete move is FR-231's step at
//! the state's clocks.
//!
//! **The product.** The clause's negation automaton read over positions
//! ([`fsl_eval::automaton::position_automaton`]), untimed or FR-242's timed
//! automaton, whose clocks are read on the same units and advance with each
//! delay, is multiplied with the reading as EN-6's liveness product
//! multiplies it with zones (FR-240): a vertex entered by a step, the
//! initial position or an idle-tail stutter is a position; a vertex entered
//! by a delay is divergent, since a cycle through one lets time advance by
//! at least a unit each repetition; at a quiescent state the behaviour may
//! stutter forever (FR-231's idle tail). A fair cycle through every
//! acceptance set, a position and a divergent vertex is a violation, found
//! by FR-126's fairness kernels; none, over every `over` instance, is a
//! proof with basis `exhaustive` (FR-235). Before any claim product, the
//! timed outcome layer ([`admitted_start`]) classifies a subject with no
//! initial state (`no-initial-state`) and one that admits no fair
//! time-divergent behaviour (`inconclusive` `no-admitted-behaviour`, FR-232
//! and FR-240 "Vacuity"). An undefined reading on a time-locked state
//! refutes nothing and the search goes on ([`admitted_refutation`]).
//!
//! **Counterexamples.** The canonical lasso is written with its exact
//! delays, whole units as rationals, its loop repeated until each clock it
//! never resets is past every constant at its entry, so FR-237's replay
//! closes it; an idle tail ends in the terminal stutter.

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::FormulaNode;
use fsl_replay_base::model_check::fingerprint::{fingerprint, FingerprintOptions};
use fsl_replay_base::model_check::spill::{Resident, Scratch, SeenSet, SpillStorageError};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{
    evaluate_rational_arithmetic, order_numbers, CancelCause, Integer, OrderedOperands,
    OrderingOperator, Outcome, Rational, RationalArithmetic, Stop,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{
    position_automaton, translate_position_clause, Atom, AutomatonError, Letter, Monitor,
    PositionAutomaton, StateId, TimedClaimError,
};
use fsl_eval::context::EvalContext;
use fsl_eval::fairness::{analyze, Analysis, EdgeLabel, FairnessError, Graph, Identity, Vertex};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{
    admitted_refutation, admitted_start, claim_start, states_non_zeno, ClockValuation, GuardedStep,
    ModelKeyError, ModelSimState, TimedState, TimedStop, TimedSystem, TimedVacuity,
};
use fsl_eval::simulation::{ExpansionFailure, NotSimulated, StateKeyError};
use fsl_eval::temporal::{AtomReading, CaptureReading, UndefinedCause};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::source::Span;
use fsl_foundation::{Setting, SettingLimits};
use fsl_replay_base::instance_records::vocabulary::{Combined, InstanceVerdict};
use fsl_replay_base::not_digitisable::vocabulary::NotDigitisable;
use num_bigint::BigInt;
use std::num::NonZeroUsize;

use super::digitisable::{digitisation_decline, DigitalItem};
use super::fair_walk::{fairness_constraints, FairModel};
use super::instance_end::{instance_end, End};
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::CaptureSite;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::FormulaNodeId as SourceFormulaNodeId;
use fsl_engine_kernel::exact_probabilistic::digital_grid;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::certificate::zone_certificate::vocabulary::NonZeno;
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, Lasso, ModelStep, TemporalCounterexample, TimedPoint, UndefinedEvaluation,
    UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::model_check::outcome::{ModelCheckOutcome, RunStats};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

use crate::model_check::exec;
use ix_trace_rs::implements;

/// The budgets of one digital-clock run (FR-625's limits).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DigitalLimits {
    /// The most product vertices the run stores.
    pub max_states: u64,
    /// The most product edges the run explores.
    pub max_transitions: u64,
    /// The most claim-automaton states the run materialises.
    pub max_automaton_states: u64,
}

impl SettingLimits for DigitalLimits {
    #[implements("FR-255-AC-3")]
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (Setting::ModelCheckMaxStates, self.max_states),
            (Setting::ModelCheckMaxTransitions, self.max_transitions),
            (
                Setting::ModelCheckMaxAutomatonStates,
                self.max_automaton_states,
            ),
        ]
    }

    #[implements("FR-255-AC-3")]
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let slot = match setting {
            Setting::ModelCheckMaxStates => &mut self.max_states,
            Setting::ModelCheckMaxTransitions => &mut self.max_transitions,
            Setting::ModelCheckMaxAutomatonStates => &mut self.max_automaton_states,
            _ => return false,
        };
        *slot = bound;
        true
    }
}

/// One digital-clock item: an authored clause over a timed subject.
pub struct DigitalRequest<'r, 's, 'a, L> {
    /// The timed subject (FR-230).
    pub subject: &'r TimedSystem<'s, 'a>,
    /// The authored clause.
    pub clause: &'r CheckedTemporalClause,
    /// The facts the checker keeps beside the clause.
    pub facts: &'r fsl_semantics::source::TemporalClauseFacts,
    /// The facts the checker keeps beside the subject's timed model.
    pub model_facts: &'r fsl_semantics::source::TimedModelFacts,
    /// The clause's letters over the subject's model states.
    pub letters: &'r L,
    /// The run's budgets.
    pub limits: DigitalLimits,
}

/// EN-1's digital-clock outcome and its non-Zeno premise, if the result was
/// decided by the liveness SCC phase (FR-235).
#[derive(Debug)]
pub struct DigitalCheckOutcome {
    /// The ordinary EN-1 result.
    pub outcome: ModelCheckOutcome,
    /// The liveness premise accompanying a settled result.
    pub non_zeno: Option<NonZeno>,
}

/// What a strict element the closed condition refuses is.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Strict {
    /// A strict clock constraint of a guard or a time invariant, by its
    /// source span.
    Constraint(Span),
    /// A strict clock constraint read from a package, by its checked node.
    PackageConstraint(filament_exact::NodeKey),
    /// A strict (open or half-open) timed interval of the claim, spelled in
    /// the clause's time unit.
    Interval(String),
}

/// Why the digital-clock route decided nothing and settles no outcome.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DigitalRefusal {
    /// A supplied byte ceiling must be positive.
    SpillMemoryCeiling,
    /// A scratch failure precludes a model verdict.
    SpillStorage(SpillStorageError),
    /// TA-2: the subject or the claim is not closed; no state is explored.
    Strict(Strict),
    /// FR-243: digitisation does not preserve the claim's verdict; no state
    /// is explored.
    NotDigitisable(NotDigitisable),
    /// The clause has no claim automaton the route reads: a punctual
    /// interval started at many positions, or more automaton clocks than the
    /// construction builds (as EN-6 reads them, `UnsupportedForm`).
    UnsupportedForm,
    /// The claim's instance set is refused before any run is read (FR-125
    /// "Instancing"): a population needs a bound, or the extent check failed.
    Instances(NotSimulated),
    /// A `holds` atom stopped with no reading.
    Atom(String),
    /// A broken invariant of the route.
    Fault(&'static str),
}

/// Why a run stopped early: an outcome to return, or a refusal.
enum Halt {
    Outcome(Box<ModelCheckOutcome>),
    Refusal(DigitalRefusal),
}

impl From<SpillStorageError> for Halt {
    fn from(error: SpillStorageError) -> Self {
        Self::Refusal(DigitalRefusal::SpillStorage(error))
    }
}

impl From<DigitalRefusal> for Halt {
    fn from(refusal: DigitalRefusal) -> Self {
        Self::Refusal(refusal)
    }
}

/// A kernel stop as the run's end: a bound or an interruption of the route
/// is the run's stopped outcome with `stats`; a semantic or physical stop,
/// which has no route record, refuses the run carrying the stop unchanged.
fn stop_halt(stop: Stop, stats: RunStats, ctx: &EvalContext<'_>) -> Halt {
    match exec::record(ctx, stop) {
        Ok(record) => Halt::Outcome(Box::new(ModelCheckOutcome::Stopped {
            stop: *record,
            stats,
        })),
        Err(stop) => DigitalRefusal::Instances(NotSimulated::KernelFailure(
            ExpansionFailure::from_stop(stop),
        ))
        .into(),
    }
}

fn record_halt(stop: fsl_foundation::stop_record::StopRecord, stats: RunStats) -> Halt {
    Halt::Outcome(Box::new(ModelCheckOutcome::Stopped { stop, stats }))
}

/// An expansion stop as the run's end: a carried kernel stop stays the
/// stop ([`stop_halt`]); any other is the instance set's construction
/// refusal.
fn expansion_halt(stop: ExpansionFailure, stats: RunStats, ctx: &EvalContext<'_>) -> Halt {
    let _ = ctx;
    match stop {
        ExpansionFailure::Stopped(record) => record_halt(record, stats),
        stop @ (ExpansionFailure::Allocation { .. } | ExpansionFailure::Fault(_)) => {
            DigitalRefusal::Instances(NotSimulated::native_construction(stop)).into()
        }
    }
}

/// A claim-automaton failure as the run's end: a kernel stop or a
/// cancellation stays a stop, the state limit is `max_automaton_states`,
/// and any other failure is a form the route does not read.
fn claim_halt(error: TimedClaimError, stats: RunStats, ctx: &EvalContext<'_>) -> Halt {
    match error {
        TimedClaimError::Stopped(stop) => stop_halt(stop, stats, ctx),
        TimedClaimError::Automaton(AutomatonError::Cancelled(cause)) => {
            stop_halt(Stop::Cancelled { cause }, stats, ctx)
        }
        TimedClaimError::Automaton(AutomatonError::StateLimit { limit }) => {
            Halt::Outcome(Box::new(ModelCheckOutcome::Stopped {
                stop: ModelCheckLimit::MaxAutomatonStates.stop_record(limit, None),
                stats,
            }))
        }
        TimedClaimError::Automaton(_) => DigitalRefusal::UnsupportedForm.into(),
    }
}

/// The digital result a run that ended before its search settles.
fn settled(halt: Halt) -> Result<DigitalCheckOutcome, DigitalRefusal> {
    match halt {
        Halt::Outcome(outcome) => Ok(DigitalCheckOutcome {
            outcome: *outcome,
            non_zeno: None,
        }),
        Halt::Refusal(refusal) => Err(refusal),
    }
}

type CombineDigitalInstances = fn(
    NonZeroUsize,
    &mut dyn FnMut() -> Result<Option<InstanceVerdict<ModelCheckOutcome>>, DigitalRefusal>,
) -> Result<Option<Combined<ModelCheckOutcome>>, DigitalRefusal>;

/// FR-243's digital-clock producer run over `request`.
///
/// The caller supplies faithful instance combination: pull verdicts in canonical
/// order, combine them using the route's instance-selection rules, stop pulling
/// when the item settles, and propagate a pull refusal before finishing. Return
/// `None` only for an unfinished combination. This operation selects producer
/// behavior; the callback type does not enforce faithful combination.
///
/// # Errors
///
/// [`DigitalRefusal::Strict`] before any search when the subject or the
/// claim is not closed, [`DigitalRefusal::NotDigitisable`] when its verdict
/// is not digitisable; the other [`DigitalRefusal`]s as they state.
#[implements("FR-243-AC-5", "FR-243-AC-7")]
#[implements("FR-126-AC-33", "FR-126-AC-35")]
pub fn run_digital<L: ModelLetters>(
    request: &DigitalRequest<'_, '_, '_, L>,
    fingerprint: Option<FingerprintOptions>,
    ceiling: Option<u64>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    combine_instances: CombineDigitalInstances,
    ctx: &mut EvalContext<'_>,
) -> Result<DigitalCheckOutcome, DigitalRefusal> {
    if ceiling == Some(0) {
        return Err(DigitalRefusal::SpillMemoryCeiling);
    }
    // FR-337 "Capture observation" (QSL-4251): this route keeps no capture
    // lanes, so a clause whose `holds` condition reads a capture is refused
    // before any state is read.
    if !request.letters.captured_reads().is_empty() {
        return Err(DigitalRefusal::UnsupportedForm);
    }
    match strict_element(request.subject, (request.clause, request.model_facts), ctx) {
        Ok(Some(strict)) => return Err(DigitalRefusal::Strict(strict)),
        Ok(None) => {}
        Err(stop) => return settled(stop_halt(stop, RunStats::default(), ctx)),
    }
    if let Some(declined) = digitisation_decline(DigitalItem::Temporal {
        subject: request.subject,
        clause: request.clause,
        facts: request.facts,
    })
    .map_err(|broken| DigitalRefusal::Fault(broken.invariant()))?
    {
        return Err(DigitalRefusal::NotDigitisable(declined));
    }
    let evaluator_clause = request.clause;
    let budget = Budget::from_settings(&request.limits, ctx.bounds().cancel());
    let mut automaton = match position_automaton(
        evaluator_clause,
        budget.held_bound(fsl_foundation::held_setting!(
            Setting::ModelCheckMaxAutomatonStates
        )),
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(automaton) => automaton,
        // The run has no state yet, so its stop carries no counts.
        Err(
            error @ (TimedClaimError::Stopped(_)
            | TimedClaimError::Automaton(AutomatonError::Cancelled(_))),
        ) => return settled(claim_halt(error, RunStats::default(), ctx)),
        Err(TimedClaimError::Automaton(AutomatonError::StateLimit { .. })) => {
            return Err(DigitalRefusal::Fault("automaton-initial"))
        }
        Err(TimedClaimError::Automaton(_)) => return Err(DigitalRefusal::UnsupportedForm),
    };
    let resident = Resident::new(ceiling);
    let search = Search {
        fingerprint,
        ceiling,
        accounting,
        resident: &resident,
        inputs: 0,
        active: false,
    };
    let mut run = match Digital::new(request, &automaton, budget, combine_instances, search, ctx) {
        Ok(run) => run,
        Err(halt) => return settled(halt),
    };
    let outcome = match run.decide(&mut automaton, ctx) {
        Ok(outcome) => outcome,
        Err(Halt::Outcome(outcome)) => *outcome,
        Err(Halt::Refusal(refusal)) => return Err(refusal),
    };
    let outcome = match (fingerprint, outcome) {
        (
            Some(options),
            ModelCheckOutcome::HoldsReduced { stats, .. }
            | ModelCheckOutcome::Undecided {
                cause: fsl_replay_base::model_check::outcome::UndecidedCause::NoAdmittedBehaviour,
                stats,
            },
        ) if run.search.inputs != 0 => ModelCheckOutcome::FingerprintComplete {
            fingerprint_bits: options.bits.get(),
            fingerprint_seed: options.seed.bytes(),
            fingerprint_key_inputs: run.search.inputs,
            stats,
        },
        (_, outcome) => outcome,
    };
    let non_zeno = match &outcome {
        _ if !states_non_zeno(request.clause) => None,
        ModelCheckOutcome::HoldsReduced { .. } => run.non_zeno,
        ModelCheckOutcome::Violated { counterexample, .. }
            if counterexample.lasso.is_some()
                && matches!(&counterexample.kind, CounterexampleKind::Formula) =>
        {
            Some(NonZeno::Checked)
        }
        ModelCheckOutcome::Undecided {
            cause: fsl_replay_base::model_check::outcome::UndecidedCause::NoAdmittedBehaviour,
            ..
        } => Some(NonZeno::Refuted),
        ModelCheckOutcome::Undecided { .. }
        | ModelCheckOutcome::Incomplete { .. }
        | ModelCheckOutcome::FingerprintComplete { .. }
        | ModelCheckOutcome::Violated { .. }
        | ModelCheckOutcome::ViolatedUnchecked { .. }
        | ModelCheckOutcome::Holds { .. }
        | ModelCheckOutcome::HoldsUnchecked { .. }
        | ModelCheckOutcome::FiniteInduction
        | ModelCheckOutcome::Reduction { .. }
        | ModelCheckOutcome::Memory { .. }
        | ModelCheckOutcome::RecoveryView { .. }
        | ModelCheckOutcome::StoppedShared { .. }
        | ModelCheckOutcome::RefutedIgnoringConstraints { .. }
        | ModelCheckOutcome::BoundReached { .. }
        | ModelCheckOutcome::Stopped { .. } => None,
    };
    Ok(DigitalCheckOutcome { outcome, non_zeno })
}

/// TA-2: the first strict clock constraint of the subject, in declaration
/// order, then the first strict timed interval of the claim.
fn strict_element(
    timed: &TimedSystem<'_, '_>,
    (clause, model_facts): (
        &CheckedTemporalClause,
        &fsl_semantics::source::TimedModelFacts,
    ),
    ctx: &EvalContext<'_>,
) -> Result<Option<Strict>, Stop> {
    let constraint =
        fsl_engine_kernel::exact_probabilistic::model_constraints::model_constraint_sites(
            timed.model(),
            model_facts,
        )
        .into_iter()
        .find(|(constraint, _)| matches!(constraint.op(), ClockOp::Less | ClockOp::Greater));
    if let Some((_, site)) = constraint {
        return Ok(match site {
            fsl_semantics::source::TimedSite::PackageOrigin(node) => {
                Some(Strict::PackageConstraint(node.clone()))
            }
            source => source.source_span().map(Strict::Constraint),
        });
    }
    let strict = clause.formula().nodes().iter().find_map(|node| match node {
        FormulaNode::Unary {
            interval: Some(CheckedInterval::Timed(interval)),
            ..
        }
        | FormulaNode::Binary {
            interval: Some(CheckedInterval::Timed(interval)),
            ..
        } if !interval.lower_closed() || (interval.is_bounded() && !interval.upper_closed()) => {
            Some(interval)
        }
        _ => None,
    });
    let Some(interval) = strict else {
        return Ok(None);
    };
    let upper = match interval.upper() {
        Some(upper) => rational_text(upper, ctx)?,
        None => "*".to_owned(),
    };
    Ok(Some(Strict::Interval(format!(
        "{}{}, {}{}",
        if interval.lower_closed() { '[' } else { '(' },
        rational_text(interval.lower(), ctx)?,
        upper,
        if interval.upper_closed() { ']' } else { ')' },
    ))))
}

/// `value` spelled `n` or `n/d`, its parts rendered under the route's bounds.
fn rational_text(value: &Rational, ctx: &EvalContext<'_>) -> Result<String, Stop> {
    let numerator = value
        .numerator()
        .to_decimal_text(ctx.bounds(), ctx.builder())?;
    if value.is_integer() {
        return Ok(numerator.as_str().to_owned());
    }
    let denominator = value
        .denominator()
        .to_decimal_text(ctx.bounds(), ctx.builder())?;
    Ok(format!("{}/{}", numerator.as_str(), denominator.as_str()))
}

/// The rational 0, admitted under the route's bounds.
fn zero(ctx: &EvalContext<'_>) -> Result<Rational, Stop> {
    Rational::from_parts(
        &Integer::zero(),
        &Integer::one(),
        ctx.bounds(),
        ctx.builder(),
    )
}

/// `count` clocks at 0.
fn zeros(count: usize, ctx: &EvalContext<'_>) -> Result<ClockValuation, Stop> {
    ClockValuation::from_fn(count, ctx.bounds(), ctx.builder(), |_| zero(ctx))
}

/// The completed value of a bounded kernel operation, or its stop.
fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// `operation` evaluated under the route's bounds.
fn arithmetic(operation: RationalArithmetic<'_>, ctx: &EvalContext<'_>) -> Result<Rational, Stop> {
    completed(evaluate_rational_arithmetic(
        operation,
        None,
        ctx.bounds(),
        ctx.builder(),
    ))
}

/// The largest of `values` by a bounded comparison, `None` for none.
fn largest<'v>(
    values: impl IntoIterator<Item = &'v Rational>,
    ctx: &EvalContext<'_>,
) -> Result<Option<&'v Rational>, Stop> {
    let mut most: Option<&'v Rational> = None;
    for value in values {
        most = Some(match most {
            Some(held)
                if !completed(order_numbers(
                    OrderingOperator::Less,
                    OrderedOperands::Rationals(held, value),
                    ctx.bounds(),
                    ctx.builder(),
                ))? =>
            {
                held
            }
            _ => value,
        });
    }
    Ok(most)
}

/// A copy of `value`, or 0 for none, under the route's bounds.
fn copy_or_zero(value: Option<&Rational>, ctx: &EvalContext<'_>) -> Result<Rational, Stop> {
    match value {
        Some(value) => value.checked_copy(ctx.bounds(), ctx.builder()),
        None => zero(ctx),
    }
}

/// `value` as an unbounded integer, read from its bounded decimal spelling;
/// `None` only for a spelling that is no decimal integer, a broken invariant.
fn big(value: &Integer, ctx: &EvalContext<'_>) -> Result<Option<BigInt>, Stop> {
    let text = value.to_decimal_text(ctx.bounds(), ctx.builder())?;
    Ok(BigInt::parse_bytes(text.as_bytes(), 10))
}

/// One vertex of the digital product.
#[derive(Clone, Debug)]
struct DVertex {
    /// The timed state, each clock capped.
    state: TimedState,
    /// The claim automaton's state.
    q: StateId,
    /// The automaton's clocks, each capped.
    clocks: ClockValuation,
    /// Entered by a position: a step, the initial position or a stutter.
    positioned: bool,
    /// Entered by a delay of one unit.
    divergent: bool,
    /// In the idle tail: the behaviour takes no further step.
    tail: bool,
    /// The initial state's index, for an initial vertex.
    initial: Option<usize>,
}

/// How an edge of the product is taken.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Via {
    /// The step at this index of the source's steps.
    Step(usize),
    /// A delay of one unit.
    Delay,
    /// An idle-tail stutter position.
    Stutter,
}

#[derive(Clone, Copy, Debug)]
struct DEdge {
    from: usize,
    to: usize,
    via: Via,
}

/// A position's letter, or the first condition undefined there.
#[derive(Clone, Debug)]
enum Reading {
    Defined(Letter),
    Undefined(UndefinedLocus, UndefinedCause),
}

/// One instance's product.
#[derive(Default)]
struct Product {
    vertices: Vec<DVertex>,
    edges: Vec<DEdge>,
    out: Vec<Vec<usize>>,
    parent: Vec<Option<usize>>,
    index: SeenSet,
    scratch: Option<Scratch>,
}

struct Search<'a> {
    fingerprint: Option<FingerprintOptions>,
    ceiling: Option<u64>,
    accounting: Option<&'a mut Result<ItemAccounting, AccountingError>>,
    resident: &'a Resident,
    inputs: u64,
    active: bool,
}

/// A step guard or protocol expression an expansion evaluated undefined
/// (ADR-018 UE-6), with the transition whose precondition it is.
#[derive(Clone)]
struct UndefinedGuard {
    locus: UndefinedLocus,
    guard_of: Option<ModelTransition>,
    cause: UndefinedCause,
}

/// An undefined position the product reached: the vertex it is read at
/// (or the initial state's index) and what is undefined.
struct UndefinedAt {
    path: Vec<usize>,
    initial: usize,
    locus: UndefinedLocus,
    cause: UndefinedCause,
    instance: ModelInstance,
}

type CombineInstances = fn(
    NonZeroUsize,
    &mut dyn FnMut() -> Result<Option<InstanceVerdict<ModelCheckOutcome>>, DigitalRefusal>,
) -> Result<Option<Combined<ModelCheckOutcome>>, DigitalRefusal>;

struct Digital<'q, 'r, 's, 'a, L> {
    search: Search<'q>,
    request: &'q DigitalRequest<'r, 's, 'a, L>,
    budget: Budget,
    combine_instances: CombineInstances,
    /// One unit, `1 / scale`.
    unit: Rational,
    /// The model clocks' cap: one unit past the largest constant.
    cap: Rational,
    /// The automaton clocks' cap.
    automaton_cap: Rational,
    /// The largest constant of the model and the claim, which every clock
    /// a loop never resets passes at its entry.
    ceiling: Rational,
    stats: RunStats,
    non_zeno: Option<NonZeno>,
    steps: BTreeMap<Vec<u8>, Vec<(GuardedStep, TimedState)>>,
    /// Each searched state's [`Digital::diverges`].
    divergence: BTreeMap<Vec<u8>, bool>,
    /// Each state's [`Digital::continues`] under the clause's fairness.
    fair_continuation: BTreeMap<Vec<u8>, bool>,
    /// Each discrete state's first step guard evaluated undefined, if any
    /// (ADR-018 UE-6).
    guards: std::cell::RefCell<BTreeMap<Vec<u8>, Option<UndefinedGuard>>>,
}

impl<'q, 'r, 's, 'a, L: ModelLetters> Digital<'q, 'r, 's, 'a, L> {
    fn new(
        request: &'q DigitalRequest<'r, 's, 'a, L>,
        automaton: &PositionAutomaton,
        budget: Budget,
        combine_instances: CombineInstances,
        search: Search<'q>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, Halt> {
        let timed = request.subject;
        let stats = RunStats::default();
        let stopped = |stop| stop_halt(stop, stats, ctx);
        let mut model_constants: Vec<&Rational> =
            fsl_engine_kernel::exact_probabilistic::model_constraints::model_constraints(timed)
                .into_iter()
                .map(|constraint| constraint.bound())
                .collect();
        for resets in timed.model().resets() {
            for reset in resets.resets() {
                model_constants.push(reset.value());
            }
        }
        let claim_constants = automaton
            .all_constants(ctx.bounds(), ctx.builder())
            .map_err(|error| claim_halt(error, stats, ctx))?;
        let mut denominators = Vec::new();
        for value in model_constants.iter().copied().chain(&claim_constants) {
            denominators.push(
                big(value.denominator(), ctx)
                    .map_err(stopped)?
                    .ok_or(DigitalRefusal::Fault("digital-scale"))?,
            );
        }
        let scale = match digital_grid::common_scale(denominators, |_, _| {
            Ok::<(), std::convert::Infallible>(())
        }) {
            Ok(scale) => scale,
            Err(never) => match never {},
        };
        let unit = digital_grid::unit(&scale, ctx.bounds(), ctx.builder())
            .map_err(stopped)?
            .ok_or(DigitalRefusal::Fault("digital-scale"))?;
        let model_most = largest(model_constants.iter().copied(), ctx).map_err(stopped)?;
        let claim_most = largest(&claim_constants, ctx).map_err(stopped)?;
        let cap = digital_grid::rational_cap(
            &copy_or_zero(model_most, ctx).map_err(stopped)?,
            &unit,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(stopped)?;
        let automaton_cap = digital_grid::rational_cap(
            &copy_or_zero(claim_most, ctx).map_err(stopped)?,
            &unit,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(stopped)?;
        let ceiling = largest(model_most.into_iter().chain(claim_most), ctx).map_err(stopped)?;
        let ceiling = copy_or_zero(ceiling, ctx).map_err(stopped)?;
        Ok(Self {
            search,
            request,
            budget,
            combine_instances,
            unit,
            cap,
            automaton_cap,
            ceiling,
            stats: RunStats::default(),
            non_zeno: None,
            steps: BTreeMap::new(),
            divergence: BTreeMap::new(),
            fair_continuation: BTreeMap::new(),
            guards: std::cell::RefCell::default(),
        })
    }

    fn timed(&self) -> &'r TimedSystem<'s, 'a> {
        self.request.subject
    }

    fn poll(&self, ctx: &EvalContext<'_>) -> Result<(), Halt> {
        exec::poll(ctx).map_err(|stop| self.kernel_stop(stop, ctx))
    }

    /// The route's cancellation, observed by a kernel that reports no cause.
    fn cancelled(&self, ctx: &EvalContext<'_>) -> Halt {
        let cause = ctx
            .bounds()
            .cancel()
            .cause()
            .unwrap_or(CancelCause::Requested);
        self.kernel_stop(Stop::Cancelled { cause }, ctx)
    }

    /// A kernel stop at the run's current counts ([`stop_halt`]).
    fn kernel_stop(&self, stop: Stop, ctx: &EvalContext<'_>) -> Halt {
        stop_halt(stop, self.stats, ctx)
    }

    /// An expansion stop at the run's current counts ([`expansion_halt`]).
    fn expansion(&self, stop: ExpansionFailure, ctx: &EvalContext<'_>) -> Halt {
        expansion_halt(stop, self.stats, ctx)
    }

    /// A `holds` atom with no reading: a kernel stop stays the stop; any
    /// other refuses the run naming it.
    fn atom_halt(&self, stop: AtomStop, ctx: &EvalContext<'_>) -> Halt {
        match stop {
            AtomStop::Stopped(stop) => record_halt(stop, self.stats),
            AtomStop::Unobservable(stop) => self.expansion(stop, ctx),
            other => DigitalRefusal::Atom(format!("{other:?}")).into(),
        }
    }

    /// A state key failure: a kernel stop stays the stop; an encoding
    /// failure is a broken invariant of the route.
    fn key_halt(&self, error: StateKeyError, ctx: &EvalContext<'_>) -> Halt {
        match error {
            StateKeyError::Stopped(stop) => self.stopped(stop),
            StateKeyError::NotAStop(stop) => {
                self.expansion(super::liveness::non_stop_expansion(stop), ctx)
            }
            StateKeyError::Encoding(_) => DigitalRefusal::Fault("state-key").into(),
        }
    }

    /// A timed state key failure, as [`Self::key_halt`].
    fn model_key_halt(&self, error: ModelKeyError, ctx: &EvalContext<'_>) -> Halt {
        match error {
            ModelKeyError::Stopped(stop) => self.stopped(stop),
            ModelKeyError::KernelFailure(stop) => {
                self.expansion(super::liveness::non_stop_expansion(stop), ctx)
            }
            _ => DigitalRefusal::Fault("state-key").into(),
        }
    }

    fn stopped(&self, stop: StopRecord) -> Halt {
        Halt::Outcome(Box::new(ModelCheckOutcome::Stopped {
            stop,
            stats: self.stats,
        }))
    }

    fn limit(&self, limit: ModelCheckLimit, value: u64) -> Halt {
        self.stopped(limit.stop_record(value, None))
    }

    /// A timed move that could not be decided: `max_clocks` ends the run
    /// with its limit; a kernel stop, observed by the move or carried by its
    /// expansion, stays the stop; any other leaves the successor undecided.
    fn timed_stop<T>(
        &self,
        result: Result<T, TimedStop>,
        ctx: &EvalContext<'_>,
    ) -> Result<T, Halt> {
        result.map_err(|stop| match stop {
            TimedStop::MaxClocks { max_clocks } => {
                self.limit(ModelCheckLimit::MaxClocks, max_clocks)
            }
            TimedStop::PredicateStopped(stop) => self.kernel_stop(stop, ctx),
            TimedStop::Expansion(ExpansionFailure::Stopped(stop)) => record_halt(stop, self.stats),
            TimedStop::Expansion(_) => self.undecided(),
            _ => self.undecided(),
        })
    }

    fn undecided(&self) -> Halt {
        Halt::Outcome(Box::new(ModelCheckOutcome::Undecided {
            cause: fsl_replay_base::model_check::outcome::UndecidedCause::UndecidedSuccessor,
            stats: self.stats,
        }))
    }

    /// A claim-automaton or monitor failure at the run's current counts
    /// ([`claim_halt`]).
    fn automaton_stop<T, E: Into<TimedClaimError>>(
        &self,
        result: Result<T, E>,
        ctx: &EvalContext<'_>,
    ) -> Result<T, Halt> {
        result.map_err(|error| claim_halt(error.into(), self.stats, ctx))
    }

    /// `values`, each saturated at `cap`.
    fn capped(
        values: &ClockValuation,
        cap: &Rational,
        ctx: &EvalContext<'_>,
    ) -> Result<ClockValuation, Stop> {
        let held = values.values();
        ClockValuation::from_fn(held.len(), ctx.bounds(), ctx.builder(), |place| {
            digital_grid::cap_rational(&held[place], cap, ctx.bounds(), ctx.builder())
        })
    }

    fn capped_state(&self, state: &TimedState, ctx: &EvalContext<'_>) -> Result<TimedState, Halt> {
        let clocks = Self::capped(state.clocks(), &self.cap, ctx)
            .map_err(|stop| self.kernel_stop(stop, ctx))?;
        Ok(TimedState::new(state.discrete().clone(), clocks))
    }

    /// The discrete state's canonical bytes.
    fn discrete_key(&self, state: &ModelSimState, ctx: &EvalContext<'_>) -> Result<Vec<u8>, Halt> {
        self.timed()
            .system()
            .state_key(state, IdentityLimits::default(), ctx)
            .map(|(bytes, _)| bytes)
            .map_err(|error| self.key_halt(error, ctx))
    }

    /// The timed state's key: its discrete bytes, then its clocks.
    fn timed_key(&self, state: &TimedState, ctx: &EvalContext<'_>) -> Result<Vec<u8>, Halt> {
        let mut key = self.discrete_key(state.discrete(), ctx)?;
        push_clocks(&mut key, state.clocks(), ctx).map_err(|stop| self.kernel_stop(stop, ctx))?;
        Ok(key)
    }

    /// The steps from the capped timed state `state`, computed once.
    fn steps_of(
        &mut self,
        state: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(GuardedStep, TimedState)>, Halt> {
        let key = self.timed_key(state, ctx)?;
        if let Some(known) = self.steps.get(&key) {
            return Ok(known.clone());
        }
        let found = self.timed_stop(
            self.timed().steps_reading_undefined_as_disabled(state, ctx),
            ctx,
        )?;
        self.steps.insert(key, found.clone());
        Ok(found)
    }

    /// The vertex a one-unit delay from `state` reaches, capped, or `None`
    /// where the delay is not admissible.
    fn delayed(
        &self,
        state: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<TimedState>, Halt> {
        let delayed = self.timed_stop(self.timed().delay(state, &self.unit, ctx), ctx)?;
        delayed
            .map(|state| self.capped_state(&state, ctx))
            .transpose()
    }

    fn quiescent(&self, state: &TimedState, ctx: &mut EvalContext<'_>) -> Result<bool, Halt> {
        let discrete = state.discrete();
        Ok(
            self.timed_stop(self.timed().is_quiescent(discrete, ctx), ctx)?
                && !self.timed_stop(self.timed().is_urgent(discrete, ctx), ctx)?,
        )
    }

    /// The first step guard or protocol expression the expansion of `state`
    /// evaluated undefined (ADR-018 UE-6), computed once per discrete state.
    #[implements("FR-243-AC-9")]
    fn guard_undefined(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<UndefinedGuard>, Halt> {
        let key = self.discrete_key(state, ctx)?;
        if let Some(known) = self.guards.borrow().get(&key) {
            return Ok(known.clone());
        }
        let found = self
            .timed_stop(self.timed().guarded_expansion(state, ctx), ctx)?
            .undefined
            .and_then(|finding| {
                fsl_replay_base::model_check::counterexample::undefined_finding(
                    std::slice::from_ref(&finding),
                )
                .map(|(locus, guard_of, cause)| UndefinedGuard {
                    locus,
                    guard_of,
                    cause,
                })
            });
        self.guards.borrow_mut().insert(key, found.clone());
        Ok(found)
    }

    /// The letter at `state` for `instance`, `initial` at position 0.
    #[implements("FR-243-AC-9")]
    fn reading(
        &self,
        instance: &ModelInstance,
        automaton: &PositionAutomaton,
        universal: bool,
        state: &ModelSimState,
        initial: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Reading, Halt> {
        // ADR-018 UE-6: a step guard with no value at `state` is an
        // undefined position, whatever the claim reads there. The product
        // read by no claim (`universal`) only asks whether time can diverge
        // and reads the guard as a disabled step.
        if !universal {
            if let Some(guard) = self.guard_undefined(state, ctx)? {
                return Ok(Reading::Undefined(guard.locus, guard.cause));
            }
        }
        self.reading_atoms(
            instance,
            automaton.when(),
            automaton.atoms(),
            universal,
            state,
            initial,
            ctx,
        )
    }

    /// The letter at `state` from an automaton's atom table.
    fn reading_atoms(
        &self,
        instance: &ModelInstance,
        when: Option<Atom>,
        atoms: &[FormulaNodeId],
        universal: bool,
        state: &ModelSimState,
        initial: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Reading, Halt> {
        if universal {
            return Ok(Reading::Defined(Letter::default()));
        }
        let letters = self.request.letters;
        let mut letter = Letter::default();
        if let Some(when) = when {
            match letters
                .activation(instance, state, ctx)
                .map_err(|stop| self.atom_halt(stop, ctx))?
            {
                AtomReading::True => letter = letter.with(when),
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    return Ok(Reading::Undefined(UndefinedLocus::Activation, cause));
                }
            }
        }
        let capturing = match self.request.clause.capture_site() {
            CaptureSite::Never => false,
            CaptureSite::Origin => initial,
            CaptureSite::Activations => when.is_none_or(|when| letter.holds(when)),
        };
        if capturing {
            if let CaptureReading::Undefined { capture, cause } = letters
                .captures(instance, state, ctx)
                .map_err(|stop| self.atom_halt(stop, ctx))?
            {
                return Ok(Reading::Undefined(UndefinedLocus::Capture(capture), cause));
            }
        }
        for (index, atom) in atoms.iter().enumerate() {
            match letters
                .atom(*atom, instance, state, ctx)
                .map_err(|stop| self.atom_halt(stop, ctx))?
            {
                AtomReading::True => {
                    let atom = Atom::new(index).map_err(|_| DigitalRefusal::Fault("atom-index"))?;
                    letter = letter.with(atom);
                }
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    return Ok(Reading::Undefined(
                        UndefinedLocus::Atom(SourceFormulaNodeId::from_arena_index(atom.index())),
                        cause,
                    ));
                }
            }
        }
        Ok(Reading::Defined(letter))
    }

    /// The automaton transitions a position reads `letter` by from `q` at
    /// the automaton clocks `clocks`: each enabled one's target and clocks
    /// after its resets.
    fn reads(
        &self,
        automaton: &mut PositionAutomaton,
        universal: bool,
        q: StateId,
        letter: Letter,
        clocks: &ClockValuation,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(StateId, ClockValuation)>, Halt> {
        // The product read by no claim stays at `q` with its clocks.
        if universal {
            return Ok(vec![(q, clocks.clone())]);
        }
        let edges = self.automaton_stop(
            automaton.successors(q, letter, ctx.bounds(), ctx.builder()),
            ctx,
        )?;
        let stopped = |stop| self.kernel_stop(stop, ctx);
        let mut reached = Vec::new();
        for edge in edges.iter() {
            let mut enabled = true;
            for constraint in edge.guard.iter() {
                if !constraint
                    .holds(clocks, ctx.bounds(), ctx.builder())
                    .map_err(stopped)?
                {
                    enabled = false;
                    break;
                }
            }
            if !enabled {
                continue;
            }
            let values = clocks.values();
            let after =
                ClockValuation::from_fn(values.len(), ctx.bounds(), ctx.builder(), |place| {
                    if edge.resets.contains(&place) {
                        zero(ctx)
                    } else {
                        values[place].checked_copy(ctx.bounds(), ctx.builder())
                    }
                })
                .map_err(stopped)?;
            reached.push((edge.target, after));
        }
        Ok(reached)
    }

    /// A continuation can start while an outer product is still growing.
    /// Only their indexes overlap; both traverse retained nodes in insertion order.
    #[implements("FR-126-AC-34", "FR-126-AC-35", "FR-621-AC-37")]
    fn indexed<T>(
        &mut self,
        operation: impl FnOnce(&mut Self, &mut Product) -> Result<T, Halt>,
    ) -> Result<T, Halt> {
        let nested = self.search.active;
        if let Some(accounting) = self.search.accounting.as_deref_mut() {
            fsl_engine_kernel::analyze::accounting::update(accounting, |core| {
                if let Some(bytes) = self.search.ceiling {
                    core.set_spill_memory_ceiling(bytes)?;
                }
                if let Some(fp) = self.search.fingerprint {
                    core.add_fingerprint_key_inputs(fp.bits.get(), &fp.seed.bytes(), 0)?;
                }
                Ok(())
            });
        }
        let _reservation = match self.search.ceiling {
            Some(bytes) => {
                let owner = self.search.resident;
                if nested {
                    Some(
                        owner
                            .try_reserve(Resident::nested_index_bytes())
                            .ok_or_else(|| self.limit(ModelCheckLimit::SpillMemoryBytes, bytes))?,
                    )
                } else if Resident::fits(owner, 0) {
                    None
                } else {
                    return Err(self.limit(ModelCheckLimit::SpillMemoryBytes, bytes));
                }
            }
            None => None,
        };
        self.search.active = true;
        let mut product = Product::default();
        let result = operation(self, &mut product);
        self.search.active = nested;
        let cleanup = product
            .index
            .close()
            .and(product.scratch.as_mut().map_or(Ok(()), Scratch::remove));
        if !matches!(result, Err(Halt::Refusal(DigitalRefusal::SpillStorage(_)))) {
            cleanup?;
        }
        result
    }

    #[implements("FR-126-AC-33", "FR-621-AC-37")]
    fn identity(&mut self, key: Vec<u8>) -> Vec<u8> {
        let Some(options) = self.search.fingerprint else {
            return key;
        };
        self.search.inputs = self.search.inputs.saturating_add(1);
        if let Some(accounting) = self.search.accounting.as_deref_mut() {
            fsl_engine_kernel::analyze::accounting::update(accounting, |core| {
                core.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 1)
            });
        }
        fingerprint(options, &key)
    }

    /// Store a new vertex, or record the edge to its existing representative.
    #[implements("FR-126-AC-33", "FR-126-AC-34")]
    fn add_vertex(
        &mut self,
        product: &mut Product,
        vertex: DVertex,
        from: Option<(usize, Via)>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), Halt> {
        let mut key = self.timed_key(&vertex.state, ctx)?;
        key.extend_from_slice(
            &u64::try_from(vertex.q.index())
                .unwrap_or(u64::MAX)
                .to_be_bytes(),
        );
        push_clocks(&mut key, &vertex.clocks, ctx).map_err(|stop| self.kernel_stop(stop, ctx))?;
        key.push(u8::from(vertex.positioned));
        key.push(u8::from(vertex.divergent));
        key.push(u8::from(vertex.tail));
        key.push(u8::from(vertex.initial.is_some()));
        let key = self.identity(key);
        if let Some(held) = product.index.get(&key)? {
            if let Some((from, via)) = from {
                self.add_edge(product, from, held, via, ctx)?;
            }
            return Ok(());
        }
        let limits = self.request.limits;
        let automaton_states = u64::try_from(vertex.q.index())
            .unwrap_or(u64::MAX)
            .saturating_add(1);
        if let Err(stop) = self
            .budget
            .admit_size(Setting::ModelCheckMaxAutomatonStates, automaton_states)
        {
            if matches!(stop, BudgetStop::Cancelled(_)) {
                return Err(self.cancelled(ctx));
            }
            return Err(self.limit(
                ModelCheckLimit::MaxAutomatonStates,
                limits.max_automaton_states,
            ));
        }
        if let Err(stop) = self.budget.charge(Setting::ModelCheckMaxStates, 1) {
            if matches!(stop, BudgetStop::Cancelled(_)) {
                return Err(self.cancelled(ctx));
            }
            return Err(self.limit(ModelCheckLimit::MaxStates, limits.max_states));
        }
        self.stats.product_states += 1;
        let index = product.vertices.len();
        product.vertices.push(vertex);
        product.out.push(Vec::new());
        product.parent.push(None);
        product
            .index
            .insert(&key, index, self.search.ceiling, &mut product.scratch)?;
        if let Some((from, via)) = from {
            self.add_edge(product, from, index, via, ctx)?;
            product.parent[index] = Some(product.edges.len() - 1);
        }
        Ok(())
    }

    fn add_edge(
        &mut self,
        product: &mut Product,
        from: usize,
        to: usize,
        via: Via,
        ctx: &EvalContext<'_>,
    ) -> Result<(), Halt> {
        let limits = self.request.limits;
        if let Err(stop) = self.budget.charge(Setting::ModelCheckMaxTransitions, 1) {
            if matches!(stop, BudgetStop::Cancelled(_)) {
                return Err(self.cancelled(ctx));
            }
            return Err(self.limit(ModelCheckLimit::MaxTransitions, limits.max_transitions));
        }
        self.stats.product_edges += 1;
        if via == Via::Stutter {
            self.stats.stutter_edges += 1;
        }
        product.out[from].push(product.edges.len());
        product.edges.push(DEdge { from, to, via });
        Ok(())
    }

    /// The edges from an initial vertex to `vertex`.
    fn path_to(product: &Product, vertex: usize) -> Vec<usize> {
        let mut path = Vec::new();
        let mut at = vertex;
        while let Some(edge) = product.parent[at] {
            path.push(edge);
            at = product.edges[edge].from;
        }
        path.reverse();
        path
    }

    /// Build one instance's product breadth first: the first undefined
    /// position it reaches on a state time can diverge from, if any. An
    /// undefined position on a time-locked state is left out of the product
    /// and the rest is built.
    #[implements("FR-239-AC-5", "FR-243-AC-9")]
    fn build(
        &mut self,
        product: &mut Product,
        automaton: &mut PositionAutomaton,
        universal: bool,
        instance: &ModelInstance,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<UndefinedAt>, Halt> {
        let start = self.automaton_stop(automaton.initial(ctx.bounds(), ctx.builder()), ctx)?;
        let zeros =
            zeros(automaton.clock_count(), ctx).map_err(|stop| self.kernel_stop(stop, ctx))?;
        let initials = self
            .timed()
            .initial(ctx)
            .map_err(|stop| self.expansion(stop, ctx))?;
        for (index, initial) in initials.iter().enumerate() {
            self.poll(ctx)?;
            let state = self.capped_state(initial, ctx)?;
            match self.reading(instance, automaton, universal, state.discrete(), true, ctx)? {
                Reading::Undefined(locus, cause) => {
                    let admitted = self.continues(automaton, instance, &state, ctx)?;
                    let found = admitted_refutation(admitted, || {
                        Ok::<_, Halt>(UndefinedAt {
                            path: Vec::new(),
                            initial: index,
                            locus,
                            cause,
                            instance: instance.clone(),
                        })
                    })?;
                    if found.is_some() {
                        return Ok(found);
                    }
                }
                Reading::Defined(letter) => {
                    for (q, clocks) in
                        self.reads(automaton, universal, start, letter, &zeros, ctx)?
                    {
                        let vertex = DVertex {
                            state: state.clone(),
                            q,
                            clocks,
                            positioned: true,
                            divergent: false,
                            tail: false,
                            initial: Some(index),
                        };
                        self.add_vertex(product, vertex, None, ctx)?;
                    }
                }
            }
        }
        self.grow(product, automaton, universal, instance, ctx)
    }

    /// [`Self::build`] from the initial vertices: every vertex they
    /// reach, then the idle tails and theirs.
    #[implements("FR-126-AC-34")]
    fn grow(
        &mut self,
        product: &mut Product,
        automaton: &mut PositionAutomaton,
        universal: bool,
        instance: &ModelInstance,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<UndefinedAt>, Halt> {
        // Each new vertex is appended once. Its ordinal is its FIFO position.
        let mut at = 0;
        while at < product.vertices.len() {
            self.poll(ctx)?;
            if let Err(undefined) = self.expand(product, automaton, universal, instance, at, ctx)? {
                return Ok(Some(undefined));
            }
            at += 1;
        }
        // The idle tails after every stepping vertex.
        for at in 0..product.vertices.len() {
            self.poll(ctx)?;
            let vertex = product.vertices[at].clone();
            if !vertex.tail && self.quiescent(&vertex.state, ctx)? {
                if let Err(undefined) =
                    self.stutter(product, automaton, universal, instance, at, ctx)?
                {
                    return Ok(Some(undefined));
                }
            }
        }
        while at < product.vertices.len() {
            self.poll(ctx)?;
            if let Err(undefined) = self.expand(product, automaton, universal, instance, at, ctx)? {
                return Ok(Some(undefined));
            }
            at += 1;
        }
        Ok(None)
    }

    /// Append the vertices `at`'s edges create, or return the undefined position a step
    /// from it reaches.
    #[implements("FR-239-AC-5", "FR-243-AC-9")]
    fn expand(
        &mut self,
        product: &mut Product,
        automaton: &mut PositionAutomaton,
        universal: bool,
        instance: &ModelInstance,
        at: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<(), UndefinedAt>, Halt> {
        let vertex = product.vertices[at].clone();
        if vertex.tail {
            if let Err(undefined) =
                self.stutter(product, automaton, universal, instance, at, ctx)?
            {
                return Ok(Err(undefined));
            }
        } else {
            for (index, (_, post)) in self.steps_of(&vertex.state, ctx)?.into_iter().enumerate() {
                self.poll(ctx)?;
                let post = self.capped_state(&post, ctx)?;
                match self.reading(instance, automaton, universal, post.discrete(), false, ctx)? {
                    Reading::Undefined(locus, cause) => {
                        let admitted = self.continues(automaton, instance, &post, ctx)?;
                        let found = admitted_refutation(admitted, || {
                            let mut path = Self::path_to(product, at);
                            let initial = root(product, &path, at)?;
                            // The step to the undefined position closes the path.
                            product.edges.push(DEdge {
                                from: at,
                                to: at,
                                via: Via::Step(index),
                            });
                            path.push(product.edges.len() - 1);
                            Ok::<_, Halt>(UndefinedAt {
                                path,
                                initial,
                                locus,
                                cause,
                                instance: instance.clone(),
                            })
                        })?;
                        if let Some(found) = found {
                            return Ok(Err(found));
                        }
                    }
                    Reading::Defined(letter) => {
                        for (q, clocks) in
                            self.reads(automaton, universal, vertex.q, letter, &vertex.clocks, ctx)?
                        {
                            let next = DVertex {
                                state: post.clone(),
                                q,
                                clocks,
                                positioned: true,
                                divergent: false,
                                tail: false,
                                initial: None,
                            };
                            self.add_vertex(product, next, Some((at, Via::Step(index))), ctx)?;
                        }
                    }
                }
            }
        }
        if let Some(later) = self.delayed(&vertex.state, ctx)? {
            let clocks = self
                .delayed_clocks(&vertex.clocks, &self.unit, ctx)
                .map_err(|stop| self.kernel_stop(stop, ctx))?;
            let next = DVertex {
                state: later,
                clocks,
                positioned: false,
                divergent: true,
                initial: None,
                ..vertex
            };
            self.add_vertex(product, next, Some((at, Via::Delay)), ctx)?;
        }
        Ok(Ok(()))
    }

    /// The automaton clocks `clocks` after `delay`, each capped.
    fn delayed_clocks(
        &self,
        clocks: &ClockValuation,
        delay: &Rational,
        ctx: &EvalContext<'_>,
    ) -> Result<ClockValuation, Stop> {
        let later = clocks.delayed(delay, ctx.bounds(), ctx.builder())?;
        Self::capped(&later, &self.automaton_cap, ctx)
    }

    /// The idle-tail stutters from `at`: the state's letter read again.
    #[implements("FR-243-AC-5")]
    fn stutter(
        &mut self,
        product: &mut Product,
        automaton: &mut PositionAutomaton,
        universal: bool,
        instance: &ModelInstance,
        at: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<(), UndefinedAt>, Halt> {
        let vertex = product.vertices[at].clone();
        let Some(later) = self.delayed(&vertex.state, ctx)? else {
            return Ok(Ok(()));
        };
        let clocks = match self.timed().tick_period() {
            Some(period) => self.delayed_clocks(&vertex.clocks, period, ctx),
            None => Rational::from_parts(
                &Integer::one(),
                &Integer::one(),
                ctx.bounds(),
                ctx.builder(),
            )
            .and_then(|one| self.delayed_clocks(&vertex.clocks, &one, ctx)),
        }
        .map_err(|stop| self.kernel_stop(stop, ctx))?;
        let letter =
            match self.reading(instance, automaton, universal, later.discrete(), false, ctx)? {
                Reading::Defined(letter) => letter,
                Reading::Undefined(locus, cause) => {
                    let mut path = Self::path_to(product, at);
                    let initial = root(product, &path, at)?;
                    let edge = product.edges.len();
                    self.add_edge(product, at, at, Via::Stutter, ctx)?;
                    path.push(edge);
                    return Ok(Err(UndefinedAt {
                        path,
                        initial,
                        locus,
                        cause,
                        instance: instance.clone(),
                    }));
                }
            };
        for (q, clocks) in self.reads(automaton, universal, vertex.q, letter, &clocks, ctx)? {
            let next = DVertex {
                state: later.clone(),
                q,
                clocks,
                positioned: true,
                divergent: true,
                tail: true,
                initial: None,
            };
            self.add_vertex(product, next, Some((at, Via::Stutter)), ctx)?;
        }
        Ok(Ok(()))
    }

    /// The product as the fairness kernels read it.
    fn fair_model(
        &mut self,
        product: &Product,
        automaton: &PositionAutomaton,
        universal: bool,
        include_divergence: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<FairModel, Halt> {
        let mut transitions: Vec<ModelTransition> = Vec::new();
        let mut graph = Graph::new();
        let mut handles = Vec::with_capacity(product.vertices.len());
        let mut steps = Vec::with_capacity(product.vertices.len());
        for vertex in &product.vertices {
            let found = self.steps_of(&vertex.state, ctx)?;
            let mut enabled = Vec::with_capacity(found.len());
            for (step, _) in &found {
                enabled.push(number(&mut transitions, step.transition()));
            }
            handles.push(graph.add_vertex(enabled));
            steps.push(found);
        }
        let fault = |_: FairnessError| Halt::from(DigitalRefusal::Fault("fairness-graph"));
        for &index in product.out.iter().flatten() {
            let edge = product.edges[index];
            let label = match edge.via {
                Via::Step(index) => {
                    let (step, _) = steps[edge.from]
                        .get(index)
                        .ok_or(DigitalRefusal::Fault("edge-step"))?;
                    EdgeLabel::Transition(number(&mut transitions, step.transition()))
                }
                Via::Delay | Via::Stutter => EdgeLabel::Stutter,
            };
            graph
                .add_edge(handles[edge.from], handles[edge.to], label)
                .map_err(fault)?;
        }
        let sets = if universal {
            0
        } else {
            automaton.acceptance_set_count()
        };
        for set in 0..sets {
            let members: Vec<Vertex> = handles
                .iter()
                .zip(&product.vertices)
                .filter(|(_, vertex)| automaton.is_accepting_in(set, vertex.q))
                .map(|(handle, _)| *handle)
                .collect();
            graph.add_acceptance_set(members).map_err(fault)?;
        }
        if include_divergence {
            let members: Vec<Vertex> = handles
                .iter()
                .zip(&product.vertices)
                .filter(|(_, vertex)| vertex.divergent || vertex.tail)
                .map(|(handle, _)| *handle)
                .collect();
            graph.add_acceptance_set(members).map_err(fault)?;
        }
        let positioned: Vec<Vertex> = handles
            .iter()
            .zip(&product.vertices)
            .filter(|(_, vertex)| vertex.positioned)
            .map(|(handle, _)| *handle)
            .collect();
        graph.add_acceptance_set(positioned).map_err(fault)?;
        let constraints = fairness_constraints(
            self.timed().system(),
            self.request.clause.fairness(),
            &transitions,
            |transition| {
                transitions
                    .iter()
                    .position(|held| held == transition)
                    .map(|index| Identity::new(u64::try_from(index).unwrap_or(u64::MAX)))
                    .ok_or_else(|| {
                        super::ModelCheckRefusal::Fault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "digital-clocks",
                                "a-constrained-transition-is-numbered",
                            ),
                        )
                    })
            },
        )
        .map_err(|_| DigitalRefusal::Fault("fairness-constraints"))?;
        Ok(FairModel { graph, constraints })
    }

    /// The first fair accepting component's lasso edges: its entry and the
    /// loop's product edges.
    fn fair_cycle(
        &mut self,
        product: &Product,
        model: &FairModel,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<(usize, Vec<usize>)>, Halt> {
        let all: BTreeSet<Vertex> = model.graph.vertices().collect();
        let analyses = analyze(
            &model.graph,
            &all,
            &model.constraints,
            ctx.bounds().cancel(),
        )
        .map_err(|error| match error {
            FairnessError::Cancelled => self.cancelled(ctx),
            _ => DigitalRefusal::Fault("fairness-analysis").into(),
        })?;
        let Some(component) = Analysis::fair_in(&analyses).next() else {
            return Ok(None);
        };
        let Some(&entry) = component.vertices().first() else {
            return Err(DigitalRefusal::Fault("empty-component").into());
        };
        let members: BTreeSet<Vertex> = component.vertices().iter().copied().collect();
        let walk = model
            .greedy_loop(&members, component.removed(), entry)
            .map_err(|_| DigitalRefusal::Fault("component-loop"))?;
        let mut cycle = Vec::with_capacity(walk.len());
        for (from, edge) in &walk {
            let position = model
                .graph
                .edges_from(*from)
                .iter()
                .position(|held| held == edge)
                .ok_or(DigitalRefusal::Fault("walk-edge"))?;
            let index = graph_edges(product, from.index())
                .get(position)
                .copied()
                .ok_or(DigitalRefusal::Fault("walk-edge"))?;
            cycle.push(index);
        }
        Ok(Some((entry.index(), cycle)))
    }

    /// A finite bad prefix at position 0 when the clause's safety monitor
    /// rejects its initial letter. The GBA route still handles violations
    /// that need an infinite continuation.
    #[implements("FR-239-AC-5", "FR-243-AC-8")]
    fn initial_bad_prefix(
        &mut self,
        automaton: &mut PositionAutomaton,
        instance: &ModelInstance,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<TemporalCounterexample>, Halt> {
        let evaluator_clause = self.request.clause;
        let property = match translate_position_clause(
            evaluator_clause,
            self.request.limits.max_automaton_states,
            ctx.bounds().cancel().clone(),
        ) {
            Ok(property) => property,
            Err(AutomatonError::ProfileNotTranslated { .. }) => return Ok(None),
            Err(error) => return Err(claim_halt(error.into(), self.stats, ctx)),
        };
        let mut monitor =
            match Monitor::bad_prefix(property, self.request.limits.max_automaton_states) {
                Ok(monitor) => monitor,
                Err(AutomatonError::NotSafetyAutomaton { .. }) => return Ok(None),
                Err(error) => return Err(claim_halt(error.into(), self.stats, ctx)),
            };
        let start = self.automaton_stop(monitor.initial(), ctx)?;
        let initials = self
            .timed()
            .initial(ctx)
            .map_err(|stop| self.expansion(stop, ctx))?;
        for (initial_state, initial) in initials.iter().enumerate() {
            self.poll(ctx)?;
            let state = self.capped_state(initial, ctx)?;
            let Reading::Defined(letter) = self.reading_atoms(
                instance,
                monitor.automaton().when(),
                monitor.automaton().atoms(),
                false,
                state.discrete(),
                true,
                ctx,
            )?
            else {
                continue;
            };
            let after = self.automaton_stop(monitor.step(start, letter), ctx)?;
            // A time-locked initial state is no admitted behaviour: a bad
            // letter read there refutes nothing (FR-239-AC-5).
            if self.automaton_stop(monitor.is_rejecting(after), ctx)?
                && self.continues(automaton, instance, &state, ctx)?
            {
                return Ok(Some(TemporalCounterexample {
                    initial_state,
                    prefix: Vec::new(),
                    over_binding: Some(instance.clone()),
                    fairness: self.request.clause.fairness().to_vec(),
                    kind: CounterexampleKind::Formula,
                    lasso: None,
                    blocked: Vec::new(),
                    refinement: None,
                    final_delay: None,
                    closure_stutters: Vec::new(),
                }));
            }
        }
        Ok(None)
    }

    /// The decision over every instance (FR-240, FR-126). A would-be proof
    /// is classified first, once, by the timed outcome layer: a subject with
    /// no admitted behaviour has no counterexample either, so no claim
    /// product is built over it.
    #[implements(
        "FR-125-AC-7",
        "FR-232-AC-3",
        "FR-240-AC-4",
        "FR-243-AC-8",
        "FR-243-AC-10"
    )]
    fn decide(
        &mut self,
        automaton: &mut PositionAutomaton,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelCheckOutcome, Halt> {
        let system = self.timed().system();
        let initial_states = self
            .timed()
            .initial(ctx)
            .map_err(|stop| self.expansion(stop, ctx))?
            .len();
        let over =
            system.claim_instances(&self.request.clause.over().1, ctx.bounds(), ctx.builder());
        let instances =
            match claim_start(initial_states, over).map_err(DigitalRefusal::Instances)? {
                Ok(instances) => instances,
                Err(vacuity) => return Ok(self.vacuous(vacuity)),
            };
        let start = admitted_start(initial_states, || {
            let admitted = self.admits_behaviour(automaton, instances.first(), ctx)?;
            Ok::<_, Halt>(admitted.then_some(()))
        })?;
        if let Err(vacuity) = start {
            return Ok(self.vacuous(vacuity));
        }
        let count = NonZeroUsize::new(instances.as_slice().len())
            .ok_or(DigitalRefusal::Fault("a-digital-run-has-an-instance"))?;
        let combine_instances = self.combine_instances;
        let mut remaining = instances.as_slice().iter();
        let mut next = || {
            let Some(instance) = remaining.next() else {
                return Ok(None);
            };
            let verdict = match self.decide_instance(instance, ctx) {
                Ok(verdict) => verdict,
                Err(Halt::Refusal(refusal)) => return Err(refusal),
                Err(Halt::Outcome(outcome)) => Self::halt_verdict(*outcome),
            };
            Ok(Some(verdict))
        };
        let combined = combine_instances(count, &mut next)?
            .ok_or(DigitalRefusal::Fault("every-instance-was-decided"))?;
        if let Combined::Refuted { outcome, .. }
        | Combined::Stopped { outcome, .. }
        | Combined::NotProved { outcome, .. } = combined
        {
            return Ok(outcome.with_stats(self.stats));
        }
        if self.non_zeno.is_none() {
            self.non_zeno = Some(NonZeno::NotRequired);
        }
        Ok(ModelCheckOutcome::HoldsReduced {
            reductions: Vec::new(),
            stats: self.stats,
        })
    }

    /// One instance's verdict (FR-126 "TP-4 items"): a refutation, a proof,
    /// a stop that ends only this instance, or a run-level end.
    #[implements("FR-243-AC-10")]
    fn decide_instance(
        &mut self,
        instance: &ModelInstance,
        ctx: &mut EvalContext<'_>,
    ) -> Result<InstanceVerdict<ModelCheckOutcome>, Halt> {
        // The claim automaton is this instance's own, so a state limit is
        // counted over what this instance's walk touches (arch ruling Q6).
        let evaluator_clause = self.request.clause;
        let mut automaton = match position_automaton(
            evaluator_clause,
            self.request.limits.max_automaton_states,
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok(automaton) => automaton,
            Err(
                error @ (TimedClaimError::Stopped(_)
                | TimedClaimError::Automaton(AutomatonError::Cancelled(_))),
            ) => return Err(claim_halt(error, self.stats, ctx)),
            Err(TimedClaimError::Automaton(AutomatonError::StateLimit { .. })) => {
                return Err(DigitalRefusal::Fault("automaton-initial").into())
            }
            Err(TimedClaimError::Automaton(_)) => {
                return Err(DigitalRefusal::UnsupportedForm.into())
            }
        };
        let automaton = &mut automaton;
        if let Some(counterexample) = self.initial_bad_prefix(automaton, instance, ctx)? {
            return Ok(InstanceVerdict::Refuted(self.violated(counterexample)));
        }
        self.indexed(|run, product| run.decide_product(product, automaton, instance, ctx))
    }

    fn decide_product(
        &mut self,
        product: &mut Product,
        automaton: &mut PositionAutomaton,
        instance: &ModelInstance,
        ctx: &mut EvalContext<'_>,
    ) -> Result<InstanceVerdict<ModelCheckOutcome>, Halt> {
        let built = self.build(product, automaton, false, instance, ctx)?;
        let automaton_states: BTreeSet<usize> = product
            .vertices
            .iter()
            .map(|vertex| vertex.q.index())
            .collect();
        self.stats.automaton_states = self
            .stats
            .automaton_states
            .max(u64::try_from(automaton_states.len()).unwrap_or(u64::MAX));
        if let Some(undefined) = built {
            let found = self.undefined(product, undefined, ctx)?;
            return Ok(InstanceVerdict::Refuted(self.violated(found)));
        }
        let model = self.fair_model(product, automaton, false, true, ctx)?;
        if let Some((entry, cycle)) = self.fair_cycle(product, &model, ctx)? {
            let found = self.lasso(product, instance, entry, &cycle, ctx)?;
            self.non_zeno = Some(NonZeno::Checked);
            return Ok(InstanceVerdict::Refuted(self.violated(found)));
        }
        let without_divergence = self.fair_model(product, automaton, false, false, ctx)?;
        if self
            .fair_cycle(product, &without_divergence, ctx)?
            .is_some()
        {
            self.non_zeno = Some(NonZeno::Assumed);
        }
        Ok(InstanceVerdict::Proved(ModelCheckOutcome::HoldsReduced {
            reductions: Vec::new(),
            stats: self.stats,
        }))
    }

    /// The verdict of an instance that ended in a stop: a run-level end
    /// ends the run, any other stop only the instance (arch rulings Q1-Q3).
    #[implements("FR-243-AC-10")]
    fn halt_verdict(outcome: ModelCheckOutcome) -> InstanceVerdict<ModelCheckOutcome> {
        let end = match &outcome {
            ModelCheckOutcome::Stopped { stop, .. } => instance_end(stop),
            _ => End::Instance,
        };
        match end {
            End::Run { cancel } => InstanceVerdict::RunStop { outcome, cancel },
            End::Instance => InstanceVerdict::NotProved(outcome),
        }
    }

    /// FR-240 and FR-232 "Vacuity", this route's evidence: whether the
    /// subject read by no claim has a fair time-divergent cycle or reaches a
    /// quiescent state, with or without a declared fairness. The product
    /// depends on no instance's letters.
    fn admits_behaviour(
        &mut self,
        automaton: &mut PositionAutomaton,
        instance: &ModelInstance,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, Halt> {
        self.indexed(|run, product| {
            run.build(product, automaton, true, instance, ctx)?;
            if product.vertices.iter().any(|vertex| vertex.tail) {
                return Ok(true);
            }
            let model = run.fair_model(product, automaton, true, true, ctx)?;
            Ok(run.fair_cycle(product, &model, ctx)?.is_some())
        })
    }

    fn vacuous(&self, vacuity: TimedVacuity) -> ModelCheckOutcome {
        ModelCheckOutcome::Undecided {
            cause: vacuity.into(),
            stats: self.stats,
        }
    }

    fn violated(&self, counterexample: TemporalCounterexample) -> ModelCheckOutcome {
        ModelCheckOutcome::Violated {
            counterexample: Box::new(counterexample),
            stats: self.stats,
        }
    }

    /// The concrete steps of `edges` from the initial state `initial`, with
    /// exact clocks: the steps, the reached state and its time stamp.
    fn concrete(
        &mut self,
        product: &Product,
        initial: usize,
        edges: &[usize],
        ctx: &mut EvalContext<'_>,
    ) -> Result<(Vec<ModelStep>, TimedState, Rational), Halt> {
        let mut state = self
            .timed()
            .initial(ctx)
            .map_err(|stop| self.expansion(stop, ctx))?
            .get(initial)
            .cloned()
            .ok_or(DigitalRefusal::Fault("initial-state"))?;
        let mut delay = zero(ctx).map_err(|stop| self.kernel_stop(stop, ctx))?;
        let mut stamp = zero(ctx).map_err(|stop| self.kernel_stop(stop, ctx))?;
        let mut steps = Vec::new();
        for &edge in edges {
            let edge = product.edges[edge];
            match edge.via {
                Via::Delay => {
                    delay = arithmetic(RationalArithmetic::Add(&delay, &self.unit), ctx)
                        .map_err(|stop| self.kernel_stop(stop, ctx))?;
                    stamp = arithmetic(RationalArithmetic::Add(&stamp, &self.unit), ctx)
                        .map_err(|stop| self.kernel_stop(stop, ctx))?;
                    let clocks = state
                        .clocks()
                        .delayed(&self.unit, ctx.bounds(), ctx.builder())
                        .map_err(|stop| self.kernel_stop(stop, ctx))?;
                    state = TimedState::new(state.discrete().clone(), clocks);
                }
                Via::Step(index) => {
                    let source = &product.vertices[edge.from].state;
                    let (step, _) = self
                        .steps_of(source, ctx)?
                        .get(index)
                        .cloned()
                        .ok_or(DigitalRefusal::Fault("edge-step"))?;
                    let clocks = step
                        .reset(state.clocks(), ctx.bounds(), ctx.builder())
                        .map_err(|stop| self.kernel_stop(stop, ctx))?;
                    state = TimedState::new(step.post().clone(), clocks);
                    let post_state = self
                        .timed()
                        .state_key(&state, ctx)
                        .map_err(|error| self.model_key_halt(error, ctx))?;
                    let restart = zero(ctx).map_err(|stop| self.kernel_stop(stop, ctx))?;
                    steps.push(ModelStep {
                        transition: step.transition().clone(),
                        post_state,
                        delay: Some(std::mem::replace(&mut delay, restart)),
                    });
                }
                Via::Stutter => {}
            }
        }
        Ok((steps, state, stamp))
    }

    /// FR-241 over digital clocks: the lasso of the stem to `entry` and the
    /// loop `cycle`.
    fn lasso(
        &mut self,
        product: &Product,
        instance: &ModelInstance,
        entry: usize,
        cycle: &[usize],
        ctx: &mut EvalContext<'_>,
    ) -> Result<TemporalCounterexample, Halt> {
        let stem = Self::path_to(product, entry);
        let initial = root(product, &stem, entry)?;
        let counterexample = |prefix, lasso| TemporalCounterexample {
            initial_state: initial,
            prefix,
            over_binding: Some(instance.clone()),
            fairness: self.request.clause.fairness().to_vec(),
            kind: CounterexampleKind::Formula,
            lasso: Some(lasso),
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        if product.vertices[entry].tail {
            // The stem to the quiescent state, then its stutter forever.
            let tail = stem
                .iter()
                .position(|&edge| product.edges[edge].via == Via::Stutter)
                .unwrap_or(stem.len());
            let (prefix, _, _) = self.concrete(product, initial, &stem[..tail], ctx)?;
            let entry = prefix.len();
            return Ok(counterexample(
                prefix,
                Lasso {
                    entry,
                    terminal_stutter: true,
                    terminal_stutter_delay: None,
                },
            ));
        }
        // Start the loop just after a step, so its entry is a position.
        let first = cycle
            .iter()
            .position(|&edge| matches!(product.edges[edge].via, Via::Step(_)))
            .ok_or(DigitalRefusal::Fault("loop-position"))?;
        let mut stem = stem;
        stem.extend_from_slice(&cycle[..=first]);
        let rotated: Vec<usize> = cycle[first + 1..]
            .iter()
            .chain(&cycle[..=first])
            .copied()
            .collect();
        let units = rotated
            .iter()
            .filter(|&&edge| product.edges[edge].via == Via::Delay)
            .count();
        // A loop with no delay has no total to divide the ceiling by.
        if units == 0 {
            return Err(DigitalRefusal::Fault("loop-delay").into());
        }
        let rounds = (|| {
            let units = Rational::from_parts(
                &Integer::from(units),
                &Integer::one(),
                ctx.bounds(),
                ctx.builder(),
            )?;
            let total = arithmetic(RationalArithmetic::Multiply(&self.unit, &units), ctx)?;
            // Copies of the loop until each clock it never resets is past the
            // ceiling at the last copy's entry.
            let rounds = arithmetic(RationalArithmetic::Divide(&self.ceiling, &total), ctx)?;
            Ok::<_, Stop>((
                big(rounds.numerator(), ctx)?,
                big(rounds.denominator(), ctx)?,
            ))
        })()
        .map_err(|stop| self.kernel_stop(stop, ctx))?;
        let (Some(numerator), Some(denominator)) = rounds else {
            return Err(DigitalRefusal::Fault("loop-delay").into());
        };
        let copies = usize::try_from(numerator / denominator)
            .unwrap_or(usize::MAX)
            .saturating_add(2);
        let mut edges = stem;
        for _ in 1..copies {
            edges.extend_from_slice(&rotated);
        }
        let (head, _, _) = self.concrete(product, initial, &edges, ctx)?;
        let entry = head.len();
        edges.extend_from_slice(&rotated);
        let (prefix, _, _) = self.concrete(product, initial, &edges, ctx)?;
        Ok(counterexample(
            prefix,
            Lasso {
                entry,
                terminal_stutter: false,
                terminal_stutter_delay: None,
            },
        ))
    }

    /// The counterexample of an undefined position the product reached
    /// (FR-241).
    fn undefined(
        &mut self,
        product: &Product,
        undefined: UndefinedAt,
        ctx: &mut EvalContext<'_>,
    ) -> Result<TemporalCounterexample, Halt> {
        let UndefinedAt {
            path,
            initial,
            locus,
            cause,
            instance,
        } = undefined;
        let (prefix, reached, stamp) = self.concrete(product, initial, &path, ctx)?;
        let discrete_key = self.discrete_key(reached.discrete(), ctx)?;
        let mut clocks: Vec<Rational> = Vec::new();
        for (place, value) in self.timed().places().iter().zip(reached.clocks().values()) {
            let live = self
                .timed()
                .live(place, reached.discrete(), ctx)
                .map_err(|stop| self.expansion(stop, ctx))?;
            if live {
                clocks.push(
                    value
                        .checked_copy(ctx.bounds(), ctx.builder())
                        .map_err(|stop| self.kernel_stop(stop, ctx))?,
                );
            }
        }
        // The guarded transition of an undefined precondition, which a
        // replay rebuilds the site with.
        let transition = match &locus {
            UndefinedLocus::Contract(_) | UndefinedLocus::Protocol(_) => self
                .guard_undefined(reached.discrete(), ctx)?
                .and_then(|guard| guard.guard_of),
            _ => None,
        };
        Ok(TemporalCounterexample {
            initial_state: initial,
            kind: CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                site: UndefinedSite {
                    position: u64::try_from(prefix.len()).unwrap_or(u64::MAX),
                    state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(discrete_key),
                    locus,
                    transition,
                    time: Some(Box::new(TimedPoint { stamp, clocks })),
                },
                cause,
            }),
            prefix,
            over_binding: Some(instance),
            fairness: self.request.clause.fairness().to_vec(),
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        })
    }

    /// Whether an admitted behaviour passes through `start`: a
    /// time-divergent one ([`Self::diverges`]) and, where the clause declares
    /// a fairness, a fair one. Fairness reads a behaviour's tail only, so the
    /// subject read by no claim from `start` decides it. This route's
    /// evidence for an undefined reading, searched once per state.
    #[implements("FSpec-FR-161-AC-16")]
    fn continues(
        &mut self,
        automaton: &mut PositionAutomaton,
        instance: &ModelInstance,
        start: &TimedState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, Halt> {
        if self.request.clause.fairness().is_empty() {
            return self.diverges(start, ctx);
        }
        let from = self.timed_key(start, ctx)?;
        if let Some(&known) = self.fair_continuation.get(&from) {
            return Ok(known);
        }
        let root = DVertex {
            state: start.clone(),
            q: self.automaton_stop(automaton.initial(ctx.bounds(), ctx.builder()), ctx)?,
            clocks: zeros(automaton.clock_count(), ctx)
                .map_err(|stop| self.kernel_stop(stop, ctx))?,
            positioned: true,
            divergent: false,
            tail: false,
            initial: None,
        };
        let found = self.indexed(|run, product| {
            run.add_vertex(product, root, None, ctx)?;
            run.grow(product, automaton, true, instance, ctx)?;
            let model = run.fair_model(product, automaton, true, true, ctx)?;
            Ok(run.fair_cycle(product, &model, ctx)?.is_some())
        })?;
        self.fair_continuation.insert(from, found);
        Ok(found)
    }

    /// Whether `start` has a time-divergent continuation: it reaches a
    /// quiescent state, or a cycle that takes a delay. This route's evidence
    /// for the time-lock rule, searched once per state.
    fn diverges(&mut self, start: &TimedState, ctx: &mut EvalContext<'_>) -> Result<bool, Halt> {
        let from = self.timed_key(start, ctx)?;
        if let Some(&known) = self.divergence.get(&from) {
            return Ok(known);
        }
        let found = self.indexed(|run, product| run.search_divergence(start, product, ctx))?;
        self.divergence.insert(from, found);
        Ok(found)
    }

    #[implements("FR-239-AC-5")]
    #[implements("FR-126-AC-33", "FR-126-AC-34")]
    fn search_divergence(
        &mut self,
        start: &TimedState,
        product: &mut Product,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, Halt> {
        let mut states: Vec<TimedState> = Vec::new();
        let mut edges: Vec<(usize, usize, bool)> = Vec::new();
        let key =
            |run: &mut Self, state: &TimedState, ctx: &EvalContext<'_>| -> Result<Vec<u8>, Halt> {
                let key = run.timed_key(state, ctx)?;
                Ok(run.identity(key))
            };
        product.index.insert(
            &key(self, start, ctx)?,
            0,
            self.search.ceiling,
            &mut product.scratch,
        )?;
        states.push(start.clone());
        let mut cursor = 0;
        while cursor < states.len() {
            let at = cursor;
            cursor += 1;
            self.poll(ctx)?;
            let state = states[at].clone();
            if self.quiescent(&state, ctx)? {
                return Ok(true);
            }
            let mut next: Vec<(TimedState, bool)> = Vec::new();
            for (_, post) in self.steps_of(&state, ctx)? {
                next.push((self.capped_state(&post, ctx)?, false));
            }
            if let Some(later) = self.delayed(&state, ctx)? {
                next.push((later, true));
            }
            for (post, delay) in next {
                let found = key(self, &post, ctx)?;
                let to = match product.index.get(&found)? {
                    Some(to) => to,
                    None => {
                        let limits = self.request.limits;
                        if u64::try_from(states.len()).unwrap_or(u64::MAX) >= limits.max_states {
                            return Err(self.limit(ModelCheckLimit::MaxStates, limits.max_states));
                        }
                        product.index.insert(
                            &found,
                            states.len(),
                            self.search.ceiling,
                            &mut product.scratch,
                        )?;
                        states.push(post);
                        states.len() - 1
                    }
                };
                edges.push((at, to, delay));
            }
        }
        // A delay edge with both ends in one strongly connected component.
        // Each delay edge passes through a vertex of its own, so a component
        // holding that vertex holds the whole edge.
        let mut graph = Graph::new();
        let handles: Vec<Vertex> = (0..states.len())
            .map(|_| graph.add_vertex(Vec::new()))
            .collect();
        let fault = |_: FairnessError| Halt::from(DigitalRefusal::Fault("divergence-graph"));
        let mut delays = Vec::new();
        for &(from, to, delay) in &edges {
            let mut source = handles[from];
            if delay {
                let middle = graph.add_vertex(Vec::new());
                graph
                    .add_edge(source, middle, EdgeLabel::Stutter)
                    .map_err(fault)?;
                delays.push(middle);
                source = middle;
            }
            graph
                .add_edge(source, handles[to], EdgeLabel::Stutter)
                .map_err(fault)?;
        }
        graph.add_acceptance_set(delays).map_err(fault)?;
        let all: BTreeSet<Vertex> = graph.vertices().collect();
        let analyses =
            analyze(&graph, &all, &[], ctx.bounds().cancel()).map_err(|error| match error {
                FairnessError::Cancelled => self.cancelled(ctx),
                _ => DigitalRefusal::Fault("divergence-analysis").into(),
            })?;
        let found = Analysis::first_fair_in(&analyses).is_some();
        Ok(found)
    }
}

/// The product edges out of vertex `from`, in the order the fairness graph
/// holds them: an undefined position's closing edge is never added.
fn graph_edges(product: &Product, from: usize) -> Vec<usize> {
    product.out.get(from).cloned().unwrap_or_default()
}

/// The initial state's index of the path `path` to `at`.
fn root(product: &Product, path: &[usize], at: usize) -> Result<usize, DigitalRefusal> {
    let first = path.first().map_or(at, |&edge| product.edges[edge].from);
    product.vertices[first]
        .initial
        .ok_or(DigitalRefusal::Fault("path-root"))
}

/// Number `transition` among `transitions`, adding it when new.
fn number(transitions: &mut Vec<ModelTransition>, transition: &ModelTransition) -> Identity {
    let index = match transitions.iter().position(|held| held == transition) {
        Some(index) => index,
        None => {
            transitions.push(transition.clone());
            transitions.len() - 1
        }
    };
    Identity::new(u64::try_from(index).unwrap_or(u64::MAX))
}

/// Append each clock value of `clocks` to `key`, its parts spelled in
/// decimal under the route's bounds.
fn push_clocks(
    key: &mut Vec<u8>,
    clocks: &ClockValuation,
    ctx: &EvalContext<'_>,
) -> Result<(), Stop> {
    for value in clocks.values() {
        let numerator = value
            .numerator()
            .to_decimal_text(ctx.bounds(), ctx.builder())?;
        key.extend_from_slice(numerator.as_bytes());
        key.push(b'/');
        let denominator = value
            .denominator()
            .to_decimal_text(ctx.bounds(), ctx.builder())?;
        key.extend_from_slice(denominator.as_bytes());
        key.push(b';');
    }
    key.push(b'|');
    Ok(())
}
