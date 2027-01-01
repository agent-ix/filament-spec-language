// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-4, statistical model checking (FR-189 to FR-191; ADR-024 ST-1 to
//! ST-10, RP-1 to RP-3): decide a probabilistic claim from sampled
//! behaviours by Okamoto's fixed-sample bound, Wald's SPRT, or the
//! regenerative estimator for a long-run fraction, in exact rationals, with
//! Bonferroni over the tests, caller-set budgets and a provenance the run
//! reproduces from.
//!
//! The engine reads behaviours through [`BehaviourSampler`], the narrowest
//! seam FR-189's per-sample rules imply: for sample `i` of test `j` it asks
//! for the sample at trace index `i · m + j` and receives the evaluated
//! event, the fraction, or that the sample was not activated; for the
//! regenerative method it walks one behaviour from the test's initial state
//! and receives, per position, whether `P` holds, the position's weight and
//! whether the next position regenerates. [`check_sampled`] decides at that
//! seam; [`check_statistical`] is FR-189's entry point over a model subject
//! and a checked claim, whose sampler draws FR-188's behaviours and reads the
//! claim on each with the layer-5 evaluator (`model`). This module owns the
//! statistics, the budgets, the trace-index assignment and the outcome.
//!
//! [`require_statistical`] is the negotiation gate before any of it: it
//! refuses a checked claim only exact evidence decides, so no sample is drawn
//! for it.

mod audit;
mod bounds;
mod claim;
pub mod manifest;
mod method;
mod model;
pub(crate) mod numbers;
mod regenerative;
#[cfg(test)]
mod tests;

use filament_exact::{Cancel, CancelCause, Integer, Rational, Stop, StorageBox};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ClauseOutcome, NotMarkov};
use fsl_eval::simulation::{ExpansionFailure, SampleEnd, SampledStep};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::setting::{Setting, SettingLimits};
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use fsl_replay_base::limits::statistical_limits::{StatisticalLimit, StatisticalLimits};
use fsl_replay_base::model_check::bound::verdict::{Decision, SampledUndefined, UndecidedCause};
use fsl_replay_base::model_check::counterexample::UndefinedEvaluation;
use fsl_replay_base::result::terminal_data::IdleTailUndecided;
use fsl_replay_base::statistical::claim::{
    ClaimForm, MeasureHorizon, MeasureValue, StatisticalMethod, VerdictBound,
};
use fsl_replay_base::statistical::verdict::{
    SampledWitness, StatisticalBasis, StatisticalConfidence, StatisticalProvenance,
    StatisticalVerdict, TestProvenance, TestResult, TraceRange, WitnessValue,
};
use fsl_replay_base::statistical::vocabulary::{
    StatisticalOutcome, StatisticalRefusal, StatisticalStop, StatisticalUnsupported,
};
use ix_trace_rs::implements;

pub use audit::{AuditDifference, AuditReplayFailure, AuditSample, InterpreterAudit};
pub use claim::{
    reduce_quantile, require_statistical, ClaimBound, ClaimRefusal, Comparison, MeasureEvent,
    QuantileComparison, StatisticalClaim,
};
/// Test support: FSpec FR-420 "Windows on an idle tail", the direction a
/// formula's truth moves in as positions are appended, which decides a
/// formula with a clock atom from its sampled positions.
#[cfg(feature = "test-support")]
pub use model::idle_clock::{monotone, Monotone};
pub use model::{
    check_statistical, witness_reader, witness_reader_with_timed_sampling, ModelWitnessReader,
    StatisticalRequest,
};
pub use model::{check_statistical_with_references, StatisticalOutput, StatisticalOutputRefusal};
#[cfg(feature = "test-support")]
pub use model::{check_statistical_with_worker_observer, ModelSampleEvent};

pub use numbers::Numbers;

use audit::Audit;
use bounds::{normal_quantile_upper, quotient, BoundsFailure, QuantileFailure};
use claim::Comparison as Cmp;
use method::{
    clopper_pearson_decision, clopper_pearson_interval, clopper_pearson_sample_count,
    interval_decision, okamoto_sample_count, Sprt, TailStop,
};
use regenerative::{Cycles, RatioInterval};

/// One statistical test's subject: an (initial state, `over` binding) pair
/// of the subject, in subject order, after any symmetry reduction (FR-189
/// "Tests").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TestSubject {
    /// The initial state's index in the subject's ordered initial states.
    pub initial: u32,
    /// The `over` binding, when the claim has one.
    pub binding: Option<ModelInstance>,
    /// The reference `binding` names, for the wire (FR-410).
    pub reference: Option<filament_exact::ObjectReference>,
}

/// A statistical request at the [`BehaviourSampler`] seam: FR-189's
/// [`StatisticalRequest`] with its subject read into tests and its checked
/// claim reduced to the [`StatisticalClaim`] the statistics decide.
#[derive(Clone, Copy, Debug)]
pub struct SampledRequest<'a> {
    /// The claim's form, bound and confidence.
    pub claim: &'a StatisticalClaim,
    /// The tests to run, `m` in all, in subject order.
    pub tests: &'a [TestSubject],
    /// The method.
    pub method: StatisticalMethod,
    /// The seed.
    pub seed: u64,
    /// The maximum sample workers requested by the caller (FR-191). A
    /// sampler may retain the serial route while still honoring this input.
    pub workers: usize,
    /// The sampler identity, recorded in the provenance.
    pub sampler: &'a DefinitionRef,
    /// The budgets.
    pub limits: StatisticalLimits,
    /// The most sampled witnesses kept beside an undefined one (FR-193);
    /// [`DEFAULT_MAX_WITNESSES`] by default.
    pub max_witnesses: u32,
    /// The timed sampler settings (FR-254); used only by timed claims.
    pub timed_sampling: fsl_replay_base::limits::statistical_limits::TimedSampling,
}

/// FR-189's published default for `max_witnesses`: 8.
pub const DEFAULT_MAX_WITNESSES: u32 = 8;

/// A fraction in `[0, 1]`: one sample's value for a mean of a fraction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnitFraction(StorageBox<Rational>);

/// Why a rational is not a [`UnitFraction`].
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NotAFraction {
    /// The rational lies outside `[0, 1]`.
    #[error("a fraction lies in [0, 1]")]
    Outside,
    /// The kernel stopped the check: nothing is known of the rational.
    #[error("the fraction check stopped: {0:?}")]
    Stopped(Stop),
}

impl UnitFraction {
    /// `value` as a fraction.
    ///
    /// # Errors
    ///
    /// [`NotAFraction::Outside`] when `value` is not in `[0, 1]`;
    /// [`NotAFraction::Stopped`] when the kernel stopped the check.
    pub fn new(value: Rational, n: &Numbers<'_>) -> Result<Self, NotAFraction> {
        let stopped = NotAFraction::Stopped;
        if n.ge(&value, &n.int(0).map_err(stopped)?).map_err(stopped)?
            && n.le(&value, &n.int(1).map_err(stopped)?).map_err(stopped)?
        {
            Ok(Self(n.boxed(value).map_err(stopped)?))
        } else {
            Err(NotAFraction::Outside)
        }
    }

    /// The fraction's value.
    #[must_use]
    pub fn value(&self) -> &Rational {
        &self.0
    }
}

/// A non-negative position weight: 1 unweighted, the reward of the step
/// that leaves the position under `weighted by R` (FR-190).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Weight(StorageBox<Rational>);

/// Why a rational is not a [`Weight`].
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NegativeWeight {
    /// The rational is negative.
    #[error("a position weight is not negative")]
    Negative,
    /// The kernel stopped the check: nothing is known of the rational.
    #[error("the weight check stopped: {0:?}")]
    Stopped(Stop),
}

impl Weight {
    /// The unweighted position's weight, 1.
    ///
    /// # Errors
    ///
    /// The kernel stop of the construction.
    pub fn unit(n: &Numbers<'_>) -> Result<Self, Stop> {
        Ok(Self(n.boxed(n.int(1)?)?))
    }

    /// `value` as a weight.
    ///
    /// # Errors
    ///
    /// [`NegativeWeight::Negative`] when `value` is below 0;
    /// [`NegativeWeight::Stopped`] when the kernel stopped the check.
    pub fn new(value: Rational, n: &Numbers<'_>) -> Result<Self, NegativeWeight> {
        let stopped = NegativeWeight::Stopped;
        if n.ge(&value, &n.int(0).map_err(stopped)?).map_err(stopped)? {
            Ok(Self(n.boxed(value).map_err(stopped)?))
        } else {
            Err(NegativeWeight::Negative)
        }
    }

    /// The weight's value.
    #[must_use]
    pub fn value(&self) -> &Rational {
        &self.0
    }
}

/// One drawn sample, as the claim reads it (FR-189 "Per sample").
#[derive(Debug, Eq, PartialEq)]
pub enum Sample {
    /// The event, on a sample.
    Event(bool),
    /// A quantile claim's activated sample: whether its reduced event
    /// ([`MeasureEvent::holds`]) holds, and the measure it holds of, which a
    /// witness keeps (FR-193).
    Measured {
        /// Whether the reduced event holds.
        holds: bool,
        /// The sample's measure.
        value: MeasureValue,
    },
    /// A mean-of-fraction claim's fraction.
    Fraction(UnitFraction),
    /// A quantile sample with no activation: drawn, not counted.
    NotActivated,
    /// The event, measure or comparison evaluated undefined.
    Undefined(UndefinedEvaluation),
    /// A contract conjunction evaluated undecided during a sampled step.
    UndecidedSuccessor,
}

/// One drawn sample and the steps it took (FR-188), which EN-4 keeps when
/// the sample is a witness (FR-193).
#[derive(Debug, Eq, PartialEq)]
pub struct Drawn {
    /// The sample, as the claim reads it.
    pub sample: Sample,
    /// The sample's steps, one per position after the first.
    pub steps: Vec<SampledStep>,
    /// How a timed run ended after its last position; `None` for an untimed
    /// sample (FSpec FR-410 "Sampled witness").
    pub end: Option<SampleEnd>,
}

/// One step of a regeneration walk (FR-190).
#[derive(Debug, Eq, PartialEq)]
pub enum WalkStep {
    /// The step leaving the current position.
    Position {
        /// Whether `P` holds at the position.
        holds: bool,
        /// The position's weight.
        weight: Weight,
        /// Whether the next position's state key equals the initial
        /// state's, closing the cycle.
        returned: bool,
    },
    /// `P` evaluated undefined at the position.
    Undefined {
        /// Where, and why.
        evaluation: UndefinedEvaluation,
        /// The walk's steps from its initial state to the position.
        steps: Vec<SampledStep>,
        /// Whether the walk is over a timed subject, whose witness ends
        /// `complete` there: it draws no step from the position and has no
        /// window to cross or idle in (FSpec FR-410 "Sampled witness").
        timed: bool,
    },
    /// A contract conjunction evaluated undecided during the step.
    UndecidedSuccessor,
    /// The behaviour reached a terminal state: it ends in an idle tail of
    /// unbounded weight, so its long-run fraction is 1 when `P` holds at the
    /// terminal position and 0 otherwise (FSpec FR-420 "Delay-weighted
    /// cycles").
    Terminal {
        /// Whether `P` holds at the terminal position.
        holds: bool,
    },
    /// The behaviour reached a time-lock: it counts 0 in numerator and
    /// denominator, so its long-run fraction is 0 (FSpec FR-420-AC-19).
    TimeLocked,
}

/// Why a sample or a walk could not continue (FR-188 `SampleStop`).
#[derive(Debug)]
pub enum SampleHalt {
    /// A drawn step broke the Markov condition.
    NotMarkov(Box<NotMarkov>),
    /// A choice's scaled weight total exceeds `2^256`.
    TotalAboveDrawRange {
        /// The scaled total.
        total: StorageBox<Integer>,
    },
    /// The expansion stopped.
    Expansion(ExpansionFailure),
    /// A semantic family stopped independently of the meter.
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The original semantic family cause retained by its producing request.
    FamilyIncompleteShared(fsl_foundation::semantic_incomplete::SharedSemanticIncomplete),
    /// The sampler is not `filament.simulation.sampler/v1`.
    GeneratorMismatch {
        /// The supplied sampler.
        supplied: DefinitionRef,
    },
    /// The sampler observed the run's `Cancel` handle cancelled.
    Cancelled(CancelCause),
    /// The bounded event's automaton would exceed its state limit, at the
    /// value it was set to (FR-126 `ResourceExhausted`).
    AutomatonStates {
        /// The limit's value.
        value: u64,
    },
    /// A claim predicate's read was refused with no value undefined.
    PredicateRefused(ClauseOutcome),
    /// The same original predicate outcome retained by a native reading.
    PredicateShared(std::sync::Arc<ClauseOutcome>),
    /// FR-254: a free-delay identity raced in a timed sample.
    NotStochastic {
        /// The state of the first unsupported race.
        state: fsl_eval::simulation::StateKey,
        /// The scheduled identity with no law.
        identity: filament_semantic_value::model_transition::ModelTransition,
    },
    /// FR-254: two completions of a dense idle tail read differently.
    NotStochasticIdleTail {
        /// The idle tail's first timed state.
        state: fsl_eval::simulation::StateKey,
    },
    /// FR-254: the completions of a dense idle tail are not decided.
    IdleTailUndecided(IdleTailUndecided),
    /// FR-254's per-sample step budget was reached.
    MaxSampleSteps {
        /// The request's `max_sample_steps` value.
        value: u64,
    },
}

/// The behaviours EN-4 decides from: FR-188's sampler and the layer-5
/// evaluator over one subject, workload and claim.
pub trait BehaviourSampler {
    /// A regeneration walk.
    type Walk: RegenerationWalk;

    /// The sampler's maximum concurrent sample width.
    fn sample_batch_width(&self) -> usize;

    /// The sample at `trace` under `seed`, from `test`'s initial state,
    /// evaluated against the claim's event, fraction or activation, with
    /// the steps it took.
    ///
    /// # Errors
    ///
    /// A [`SampleHalt`] when the sample cannot be drawn to its end.
    fn sample(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Result<Drawn, SampleHalt>;

    /// Draw a bounded speculative batch. Entries may be returned in
    /// completion order; the engine merges them by trace index.
    fn sample_batch(
        &mut self,
        test: &TestSubject,
        seed: u64,
        traces: &[u64],
    ) -> Vec<(u64, Result<Drawn, SampleHalt>)>;

    /// Stream a bounded batch to the ordered merger. The default validates
    /// the complete buffered reply before sending any observation. Return
    /// `false` from `receive` to stop admission before the next logical
    /// trace. Streaming model samplers use this acknowledgement to prevent
    /// discarded samples from consuming cumulative model work.
    ///
    /// A malformed buffered reply delivers no observations. The merger
    /// reports the omitted traces when it still needs a result.
    #[implements("FR-191-AC-8", "FR-1073-AC-3")]
    fn sample_batch_with(
        &mut self,
        test: &TestSubject,
        seed: u64,
        traces: &[u64],
        cancel: &Cancel,
        receive: &mut dyn FnMut(u64, Result<Drawn, SampleHalt>) -> bool,
    ) {
        let mut batch = self.sample_batch(test, seed, traces);
        if cancelled(cancel).is_some() || batch.len() != traces.len() {
            return;
        }
        batch.sort_unstable_by_key(|(trace, _)| {
            traces
                .iter()
                .position(|requested| requested == trace)
                .unwrap_or(usize::MAX)
        });
        if batch.iter().map(|(trace, _)| trace).ne(traces)
            || batch.windows(2).any(|pair| pair[0].0 == pair[1].0)
        {
            return;
        }
        for (trace, result) in batch {
            if !receive(trace, result) {
                break;
            }
        }
    }

    /// A walk of one behaviour at `trace` under `seed` from `test`'s
    /// initial state, for the regenerative method.
    fn walk(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Self::Walk;
}

/// One behaviour sampled step by step (FR-190).
pub trait RegenerationWalk {
    /// Take the next step.
    ///
    /// # Errors
    ///
    /// A [`SampleHalt`] when the step cannot be drawn.
    fn step(&mut self) -> Result<WalkStep, SampleHalt>;

    /// Whether the behaviour's initial state is recurrent: every state
    /// reachable from it can reach it again, shown over at most
    /// `max_states` states. The regenerative method decides only when it is.
    ///
    /// # Errors
    ///
    /// A [`SampleHalt`] when the state space cannot be expanded.
    fn start_recurs(&mut self, max_states: u64) -> Result<bool, SampleHalt>;
}

/// What a test decided, before its counts are attached.
struct Decided {
    decision: Decision,
    estimate: Option<Rational>,
    interval: Option<(Rational, Rational)>,
    undefined: Option<SampledUndefined>,
}

/// How one test ended.
enum TestEnd {
    /// The method completed, or a sample decided the test at once.
    Decided(Decided),
    /// A sample evaluated undefined: the test is rejected and the run
    /// stops (FR-189 "Per sample").
    Undefined(Decided),
    /// The run stops with no decision.
    Stopped(StatisticalStop),
    /// The run is unsupported.
    Unsupported(StatisticalUnsupported),
}

/// One test's running counts.
struct Tally {
    counted: u64,
    draws: u64,
    /// The independent behaviours a terminating long-run test drew; 0 for a
    /// test of one behaviour.
    behaviours: u64,
    /// The counted samples that held, kept as a count so a Bernoulli draw
    /// costs an increment, not a rational addition.
    held: u64,
    /// The sum of the counted fractions.
    sum: Rational,
    /// The counted measures of a quantile claim by value, ascending: the
    /// distinct values are few, so the tally holds counts, not samples.
    measures: Vec<(Rational, u64)>,
    /// The counted samples whose measure is censored, which exceeds every
    /// value.
    censored: u64,
    /// The common horizon of censored measures, when the producer recorded it.
    censored_horizon: Option<Option<MeasureHorizon>>,
}

/// A copy of a measure's horizon under the run's bounds.
fn copy_horizon(
    horizon: Option<&MeasureHorizon>,
    n: &Numbers<'_>,
) -> Result<Option<MeasureHorizon>, Stop> {
    horizon
        .map(|horizon| {
            Ok(match horizon {
                MeasureHorizon::Steps(steps) => MeasureHorizon::Steps(*steps),
                MeasureHorizon::Time { value, unit } => MeasureHorizon::Time {
                    value: n.copy(value)?,
                    unit: unit.clone(),
                },
            })
        })
        .transpose()
}

/// A copy of a measure under the run's bounds.
fn copy_measure(measure: &MeasureValue, n: &Numbers<'_>) -> Result<MeasureValue, Stop> {
    Ok(match measure {
        MeasureValue::Value(value) => MeasureValue::Value(n.copy(value)?),
        MeasureValue::Censored { horizon } => MeasureValue::Censored {
            horizon: copy_horizon(horizon.as_ref(), n)?,
        },
    })
}

impl Tally {
    fn new(n: &Numbers<'_>) -> Result<Self, Stop> {
        Ok(Self {
            counted: 0,
            draws: 0,
            behaviours: 0,
            held: 0,
            sum: n.int(0)?,
            measures: Vec::new(),
            censored: 0,
            censored_horizon: None,
        })
    }

    /// Keep one counted sample's `measure`.
    #[implements("FSpec-FR-410-AC-7")]
    fn measured(&mut self, measure: &MeasureValue, n: &Numbers<'_>) -> Result<(), Stop> {
        match measure {
            MeasureValue::Value(value) => {
                let mut low = 0;
                let mut high = self.measures.len();
                while low < high {
                    let middle = low + (high - low) / 2;
                    match n.order(&self.measures[middle].0, value)? {
                        std::cmp::Ordering::Less => low = middle + 1,
                        std::cmp::Ordering::Greater => high = middle,
                        std::cmp::Ordering::Equal => {
                            let count = &mut self.measures[middle].1;
                            *count = count.saturating_add(1);
                            return Ok(());
                        }
                    }
                }
                let kept = n.copy(value)?;
                self.measures.try_reserve(1).map_err(|_| {
                    numbers::allocation_stop(std::mem::size_of::<(Rational, u64)>())
                })?;
                self.measures.insert(low, (kept, 1));
            }
            MeasureValue::Censored { horizon } => {
                if self.censored_horizon.is_none() {
                    self.censored_horizon = Some(copy_horizon(horizon.as_ref(), n)?);
                }
                self.censored = self.censored.saturating_add(1);
            }
        }
        Ok(())
    }

    /// The nearest-rank `q`-quantile of the measures kept (ADR-024 WA-3):
    /// the `⌈q · n⌉`-th smallest of the `n` counted. `None` when none was
    /// kept.
    #[implements("FSpec-FR-410-AC-7")]
    fn quantile(&self, q: &Rational, n: &Numbers<'_>) -> Result<Option<MeasureValue>, Stop> {
        let kept = self
            .measures
            .iter()
            .fold(self.censored, |sum, (_, count)| sum.saturating_add(*count));
        if kept == 0 {
            return Ok(None);
        }
        let rank = n.mul(q, &n.count(kept)?)?;
        let mut seen = 0_u64;
        for (value, count) in &self.measures {
            seen = seen.saturating_add(*count);
            if n.ge(&n.count(seen)?, &rank)? {
                return Ok(Some(MeasureValue::Value(n.copy(value)?)));
            }
        }
        let horizon = copy_horizon(self.censored_horizon.as_ref().and_then(Option::as_ref), n)?;
        Ok(Some(MeasureValue::Censored { horizon }))
    }

    fn estimate(&self, n: &Numbers<'_>) -> Result<Option<Rational>, Stop> {
        n.div(
            &n.add(&self.sum, &n.count(self.held)?)?,
            &n.count(self.counted)?,
        )
    }
}

/// The sampled witnesses of a run (FR-193): every undefined one, and the
/// `max` others first in trace-index order across tests.
struct Witnesses {
    max: usize,
    kept: Vec<SampledWitness>,
    undefined: Option<SampledWitness>,
    found: u64,
}

fn witness(
    test: u32,
    trace: u64,
    steps: Vec<SampledStep>,
    end: Option<SampleEnd>,
    value: WitnessValue,
    n: &Numbers<'_>,
) -> Result<SampledWitness, Stop> {
    let mut path_probability = n.int(1)?;
    for step in &steps {
        path_probability = n.mul(&path_probability, &step.probability)?;
    }
    Ok(SampledWitness {
        test,
        trace,
        steps,
        end,
        path_probability,
        value,
        wire: None,
    })
}

/// A copy of an undefined evaluation as a witness's value.
fn undefined_value(
    evaluation: &UndefinedEvaluation,
    n: &Numbers<'_>,
) -> Result<WitnessValue, Stop> {
    Ok(WitnessValue::Undefined(
        evaluation.copy_within(n.bounds(), n.storage())?,
    ))
}

impl Witnesses {
    fn new(max: u32) -> Self {
        Self {
            max: usize::try_from(max).unwrap_or(usize::MAX),
            kept: Vec::new(),
            undefined: None,
            found: 0,
        }
    }

    /// Keep `witness` when it is among the first `max` in trace-index order.
    #[implements("FR-621-AC-15")]
    fn offer(&mut self, witness: SampledWitness) {
        self.found = self.found.saturating_add(1);
        let at = self.kept.partition_point(|kept| kept.trace < witness.trace);
        if at < self.max {
            self.kept.insert(at, witness);
            self.kept.truncate(self.max);
        }
    }

    fn found(&self) -> u64 {
        self.found
    }

    /// The undefined witness first (FSpec FR-408-AC-11), then the others in
    /// trace-index order.
    fn into_vec(self) -> Vec<SampledWitness> {
        self.undefined.into_iter().chain(self.kept).collect()
    }
}

/// What a sample on the violating side of `bound` evaluated to (FR-193): an
/// event false against `>= θ` or true against `<= θ` (the reduced strict
/// bound of a quantile among them), or a fraction below or above `θ`.
fn violating(
    bound: &ClaimBound,
    sample: &Sample,
    n: &Numbers<'_>,
) -> Result<Option<WitnessValue>, Stop> {
    Ok(match sample {
        Sample::Event(held) => {
            let violates = match bound.comparison {
                Cmp::AtLeast => !held,
                Cmp::AtMost | Cmp::Below => *held,
            };
            violates.then_some(WitnessValue::Event(*held))
        }
        Sample::Measured { holds, value } => {
            let violates = match bound.comparison {
                Cmp::AtLeast => !holds,
                Cmp::AtMost | Cmp::Below => *holds,
            };
            if violates {
                Some(WitnessValue::Measure(copy_measure(value, n)?))
            } else {
                None
            }
        }
        Sample::Fraction(fraction) => {
            let value = fraction.value();
            let violates = match bound.comparison {
                Cmp::AtLeast => n.lt(value, &bound.threshold)?,
                Cmp::AtMost | Cmp::Below => n.gt(value, &bound.threshold)?,
            };
            if violates {
                Some(WitnessValue::Fraction(n.copy(value)?))
            } else {
                None
            }
        }
        Sample::NotActivated | Sample::Undefined(_) | Sample::UndecidedSuccessor => None,
    })
}

/// The regenerative method's per-run constants.
struct Regeneration {
    /// The upper bound on `z_{1 − min(α', β')}`.
    z_upper: Rational,
    /// The fewest cycles a test closes before it decides.
    min_cycles: u64,
}

/// One behaviour's closed cycles and the cycle being walked.
struct Run {
    /// The closed cycles by weight.
    cycles: Cycles,
    /// The closed cycles by position count: the fraction a behaviour takes
    /// when every cycle has total weight 0 (FSpec FR-420).
    unweighted: Cycles,
    held: Rational,
    weight: Rational,
    held_positions: u64,
    positions: u64,
    /// Steps since the last closed cycle.
    cycle_steps: u64,
}

impl Run {
    fn new(n: &Numbers<'_>) -> Result<Self, Stop> {
        Ok(Self {
            cycles: Cycles::new(n)?,
            unweighted: Cycles::new(n)?,
            held: n.int(0)?,
            weight: n.int(0)?,
            held_positions: 0,
            positions: 0,
            cycle_steps: 0,
        })
    }

    /// Take one position of the open cycle.
    fn position(&mut self, holds: bool, weight: &Rational, n: &Numbers<'_>) -> Result<(), Stop> {
        let held = if holds {
            Some(n.add(&self.held, weight)?)
        } else {
            None
        };
        let total = n.add(&self.weight, weight)?;
        self.cycle_steps += 1;
        self.positions += 1;
        if let Some(held) = held {
            self.held = held;
            self.held_positions += 1;
        }
        self.weight = total;
        Ok(())
    }

    /// Close the open cycle. Under a timed claim a cycle of total delay 0 is
    /// kept only in the unweighted tally: it adds nothing to the weighted
    /// denominator, the weighted cycle count or the half-width.
    fn close(&mut self, timed: bool, n: &Numbers<'_>) -> Result<(), Stop> {
        if !(timed && self.weight.is_zero()) {
            self.cycles.close(&self.held, &self.weight, n)?;
        }
        self.unweighted
            .close(&n.count(self.held_positions)?, &n.count(self.positions)?, n)?;
        self.held = n.int(0)?;
        self.weight = n.int(0)?;
        self.held_positions = 0;
        self.positions = 0;
        self.cycle_steps = 0;
        Ok(())
    }

    /// The cycles the estimate reads: the weighted ones, or the unweighted
    /// ones for a timed claim that has closed no cycle of positive delay, so
    /// a run decides before its first positive-delay cycle only when every
    /// cycle so far has delay 0.
    fn counted(&self, timed: bool) -> &Cycles {
        if timed && self.cycles.count() == 0 {
            &self.unweighted
        } else {
            &self.cycles
        }
    }

    fn estimate(&self, timed: bool, n: &Numbers<'_>) -> Result<Option<Rational>, Stop> {
        self.counted(timed).estimate(n)
    }

    fn interval_within(
        &self,
        timed: bool,
        z_upper: &Rational,
        limit: &Rational,
        n: &Numbers<'_>,
    ) -> Result<Option<RatioInterval>, BoundsFailure> {
        self.counted(timed).interval_within(z_upper, limit, n)
    }
}

/// The per-test constants of one run (FR-189 "Tests").
struct Plan<'r> {
    request: SampledRequest<'r>,
    /// The run's value bounds, storage owner and cancellation handle, which
    /// is polled before each draw.
    num: Numbers<'r>,
    tests: u32,
    alpha: Rational,
    beta: Rational,
}

/// Why a test cannot continue: the request is refused, or the kernel stopped
/// an exact operation. A stop stays a stop: it ends the run with no decision
/// and is never a refusal, a fault or a verdict.
#[derive(Debug)]
enum Flow {
    /// The request is refused (FR-189 "Decision and stops").
    Refused(StatisticalRefusal),
    /// The kernel stopped an operation of the test.
    Stopped(Stop),
}

impl From<StatisticalRefusal> for Flow {
    fn from(refusal: StatisticalRefusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<Stop> for Flow {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<InternalFault> for Flow {
    fn from(fault: InternalFault) -> Self {
        Self::Refused(StatisticalRefusal::Internal(fault))
    }
}

impl From<BoundsFailure> for Flow {
    fn from(failure: BoundsFailure) -> Self {
        match failure {
            BoundsFailure::Fault(fault) => fault.into(),
            BoundsFailure::Stopped(stop) => stop.into(),
        }
    }
}

/// An exact Clopper–Pearson tail that stops. A cancellation or deadline
/// keeps its `cancelled` cause and a value or storage bound its kernel stop;
/// neither is a verdict (FSpec FR-408-AC-8, FR-192-AC-8). A broken invariant
/// stays a refusal.
#[implements("FR-741-AC-6", "FR-192-AC-8", "FSpec-FR-408-AC-8")]
impl From<TailStop> for Flow {
    fn from(stop: TailStop) -> Self {
        match stop {
            TailStop::Cancelled(cause) => Self::Stopped(Stop::Cancelled { cause }),
            TailStop::Kernel(stop) => Self::Stopped(stop),
            TailStop::Fault(fault) => fault.into(),
        }
    }
}

impl Flow {
    /// The test's end for a flow that is not a refusal.
    fn into_end(self) -> Result<TestEnd, StatisticalRefusal> {
        match self {
            Self::Refused(refusal) => Err(refusal),
            Self::Stopped(stop) => Ok(TestEnd::Stopped(stopped(stop))),
        }
    }

    /// The refusal of a flow met where no test is running to end: a stop
    /// there is reported as a stopped native construction.
    fn into_refusal(self) -> StatisticalRefusal {
        match self {
            Self::Refused(refusal) => refusal,
            Self::Stopped(stop) => setup_kernel_stop(stop),
        }
    }
}

/// A copy of a test's interval under the run's bounds.
fn copy_interval(
    interval: Option<&(Rational, Rational)>,
    n: &Numbers<'_>,
) -> Result<Option<(Rational, Rational)>, Stop> {
    interval
        .map(|(lower, upper)| Ok((n.copy(lower)?, n.copy(upper)?)))
        .transpose()
}

/// The run's stop for a kernel `stop`: a cancellation or deadline is the
/// run's `cancelled` cause, every other kernel stop names what ran out.
fn stopped(stop: Stop) -> StatisticalStop {
    match ExpansionFailure::from_stop(stop) {
        ExpansionFailure::Stopped(record) => StatisticalStop::Stopped(record),
        failure => StatisticalStop::Expansion(failure),
    }
}

fn named_stop(
    setting: &'static str,
    bound: u64,
    needed: Option<filament_exact::Needed>,
) -> StatisticalStop {
    StatisticalStop::Stopped(StopRecord {
        cause: StopCause::SearchLimit,
        setting: Some(setting),
        bound: Some(bound),
        needed: needed.map(|amount| StopNeeded {
            amount,
            unit: StopUnit::Count,
        }),
        location: None,
        call_stack: Vec::new(),
        position: None,
        steps: None,
    })
}

/// The samples a preflight test needs, as a stop record states them.
fn sample_count_needed(required: &Integer) -> filament_exact::Needed {
    required.to_u64().map_or(
        filament_exact::Needed::Unrepresentable,
        filament_exact::Needed::Exact,
    )
}

/// The refusal for a kernel `stop` met before any test began: no value
/// existed yet, so no partial basis is reported.
fn setup_stop(stop: StopRecord) -> StatisticalRefusal {
    StatisticalRefusal::NativeConstruction(ExpansionFailure::Stopped(stop))
}

fn setup_kernel_stop(stop: Stop) -> StatisticalRefusal {
    StatisticalRefusal::NativeConstruction(ExpansionFailure::from_stop(stop))
}

#[derive(Clone, Debug)]
struct RuntimeSettingBounds(Vec<(Setting, u64)>);

impl SettingLimits for RuntimeSettingBounds {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        self.0.clone()
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let Some((_, current)) = self
            .0
            .iter_mut()
            .find(|(candidate, _)| *candidate == setting)
        else {
            return false;
        };
        *current = bound;
        true
    }
}

/// Whether `cancel` has been cancelled, and why.
fn cancelled(cancel: &Cancel) -> Option<CancelCause> {
    if cancel.poll() {
        cancel.cause()
    } else {
        None
    }
}

/// The test's end for a sampler stop (FR-189 "Decision and stops"), or
/// the request's refusal for a generator mismatch.
fn halted(halt: SampleHalt, n: &Numbers<'_>) -> Result<TestEnd, Flow> {
    Ok(match halt {
        SampleHalt::NotMarkov(cause) => {
            TestEnd::Unsupported(StatisticalUnsupported::NotMarkov(cause))
        }
        SampleHalt::TotalAboveDrawRange { total } => {
            TestEnd::Unsupported(StatisticalUnsupported::TotalAboveDrawRange {
                total: n.copy_integer(&total).map_err(Flow::Stopped)?,
            })
        }
        SampleHalt::Expansion(stop) => TestEnd::Stopped(StatisticalStop::Expansion(stop)),
        SampleHalt::FamilyIncomplete(cause) => {
            TestEnd::Stopped(StatisticalStop::FamilyIncomplete(cause))
        }
        SampleHalt::FamilyIncompleteShared(cause) => {
            TestEnd::Stopped(StatisticalStop::FamilyIncompleteShared(cause))
        }
        SampleHalt::Cancelled(cause) => TestEnd::Stopped(stopped(Stop::Cancelled { cause })),
        SampleHalt::AutomatonStates { value } => {
            TestEnd::Stopped(named_stop("model_check.max_automaton_states", value, None))
        }
        SampleHalt::PredicateRefused(outcome) => {
            return Err(StatisticalRefusal::PredicateRefused(outcome).into());
        }
        SampleHalt::PredicateShared(outcome) => {
            return Err(StatisticalRefusal::PredicateShared(outcome).into());
        }
        SampleHalt::NotStochastic { state, identity } => {
            TestEnd::Unsupported(StatisticalUnsupported::NotStochastic { state, identity })
        }
        SampleHalt::NotStochasticIdleTail { state } => {
            TestEnd::Unsupported(StatisticalUnsupported::NotStochasticIdleTail { state })
        }
        SampleHalt::IdleTailUndecided(stop) => {
            TestEnd::Stopped(StatisticalStop::IdleTailUndecided(stop))
        }
        SampleHalt::MaxSampleSteps { value } => TestEnd::Stopped(named_stop(
            StatisticalLimit::MaxSampleSteps { value }.setting(),
            value,
            None,
        )),
        SampleHalt::GeneratorMismatch { supplied } => {
            return Err(StatisticalRefusal::GeneratorMismatch { supplied }.into());
        }
    })
}

#[implements("FR-191-AC-8")]
#[allow(clippy::too_many_arguments)] // each argument is a distinct input of one merge
fn merge_sample(
    index: u32,
    trace: u64,
    drawn: Result<Drawn, SampleHalt>,
    claim: &StatisticalClaim,
    tally: &mut Tally,
    witnesses: &mut Witnesses,
    sequential: &mut Option<Sprt>,
    n: &Numbers<'_>,
) -> Result<Option<TestEnd>, Flow> {
    let Drawn { sample, steps, end } = match drawn {
        Err(halt) => return halted(halt, n).map(Some),
        Ok(drawn) => drawn,
    };
    if let Some(value) = violating(claim.bound(), &sample, n)? {
        witnesses.offer(witness(index, trace, steps, end, value, n)?);
    } else if let Sample::Undefined(evaluation) = &sample {
        let value = undefined_value(evaluation, n)?;
        witnesses.undefined = Some(witness(index, trace, steps, end, value, n)?);
    }
    let immediate = match sample {
        Sample::NotActivated => None,
        Sample::Event(held) | Sample::Measured { holds: held, .. } => {
            tally.counted += 1;
            if let (Sample::Measured { value, .. }, ClaimForm::Quantile) = (&sample, claim.form()) {
                tally.measured(value, n)?;
            }
            if held {
                tally.held += 1;
            }
            if let Some(test) = sequential.as_mut() {
                test.count(held);
                match test.decision(n)? {
                    Some(decision) => Some(TestEnd::Decided(Decided {
                        decision,
                        estimate: tally.estimate(n)?,
                        interval: None,
                        undefined: None,
                    })),
                    None => None,
                }
            } else {
                None
            }
        }
        Sample::Fraction(fraction) => {
            if sequential.is_some() || claim.form() != ClaimForm::MeanOfFraction {
                return Err(StatisticalRefusal::FractionForEvent.into());
            }
            tally.sum = n.add(&tally.sum, fraction.value())?;
            tally.counted += 1;
            None
        }
        Sample::Undefined(evaluation) => {
            return Ok(Some(undefined(
                index,
                trace,
                tally.estimate(n)?,
                evaluation,
            )));
        }
        Sample::UndecidedSuccessor => {
            return Ok(Some(undecided_successor(tally.estimate(n)?)));
        }
    };
    Ok(immediate)
}

/// The fault of a fixed-sample test that completed with no counted sample:
/// `N >= 1` always.
const EMPTY_FIXED_SAMPLE: InternalFault =
    InternalFault::new("statistical", "fixed-sample-count-positive");

/// A test decided at once: undecided by a successor, with no interval.
fn undecided_successor(estimate: Option<Rational>) -> TestEnd {
    TestEnd::Decided(Decided {
        decision: Decision::Undecided(UndecidedCause::UndecidedSuccessor),
        estimate,
        interval: None,
        undefined: None,
    })
}

/// A test rejected by an undefined evaluation at `trace` (ADR-024 SV-11).
fn undefined(
    index: u32,
    trace: u64,
    estimate: Option<Rational>,
    evaluation: UndefinedEvaluation,
) -> TestEnd {
    TestEnd::Undefined(Decided {
        decision: Decision::Rejected,
        estimate,
        interval: None,
        undefined: Some(SampledUndefined {
            test: index,
            trace,
            evaluation,
        }),
    })
}

impl Plan<'_> {
    #[implements("FR-254-AC-3")]
    fn budget(&self) -> Budget {
        let mut limits = RuntimeSettingBounds(self.request.limits.bounds());
        if !limits.set_bound(
            Setting::StatisticalMaxSampleSteps,
            self.request.timed_sampling.max_sample_steps,
        ) {
            limits.0.push((
                Setting::StatisticalMaxSampleSteps,
                self.request.timed_sampling.max_sample_steps,
            ));
        }
        Budget::from_settings(&limits, self.num.bounds().cancel())
    }

    fn budget_stop(&self, stop: BudgetStop, limit: StatisticalLimit) -> Result<TestEnd, Flow> {
        match stop {
            BudgetStop::Cancelled(cause) => {
                Ok(TestEnd::Stopped(stopped(Stop::Cancelled { cause })))
            }
            BudgetStop::Limit(_) => Ok(self.limit_stop(limit)),
            BudgetStop::Kernel(stop) => Err(Flow::Stopped(stop)),
            BudgetStop::NotHeld(_) => Err(Flow::Refused(StatisticalRefusal::Internal(
                InternalFault::new("statistical", "engine-budget-is-held"),
            ))),
        }
    }

    fn limit_stop(&self, limit: StatisticalLimit) -> TestEnd {
        TestEnd::Stopped(named_stop(
            limit.setting(),
            self.request.limits.value(limit),
            None,
        ))
    }

    /// One Okamoto or SPRT test (FR-189 "Methods"): sample `i` at trace
    /// index `i · m + j`, until the method decides or a budget is reached.
    #[implements("FR-191-AC-8", "FR-254-AC-3", "FR-1055-AC-2")]
    fn sampled_test<S: BehaviourSampler>(
        &self,
        index: u32,
        subject: &TestSubject,
        sampler: &mut S,
        tally: &mut Tally,
        witnesses: &mut Witnesses,
        mut audit: Option<&mut Audit<'_>>,
    ) -> Result<TestEnd, Flow> {
        let n = self.num;
        let claim = self.request.claim;
        let iota = claim.confidence().indifference();
        let limits = self.request.limits;
        let budget = self.budget();
        let mut sequential = match self.request.method {
            StatisticalMethod::Sprt => {
                Some(Sprt::new(claim.bound(), iota, &self.alpha, &self.beta, &n)?)
            }
            StatisticalMethod::Okamoto
            | StatisticalMethod::ClopperPearson
            | StatisticalMethod::Regenerative { .. } => None,
        };
        // The fixed sample count `N`, computed once; SPRT has none.
        let count = match self.request.method {
            StatisticalMethod::ClopperPearson => Some(clopper_pearson_sample_count(
                &self.alpha,
                &self.beta,
                iota,
                &n,
            )?),
            StatisticalMethod::Okamoto | StatisticalMethod::Regenerative { .. } => {
                Some(okamoto_sample_count(&self.alpha, &self.beta, iota, &n)?)
            }
            StatisticalMethod::Sprt => None,
        };
        // `None` when `N` exceeds every count a test can reach, so only a
        // budget ends the test.
        let fixed = count.as_ref().and_then(Integer::to_u64);
        // A method with a fixed `N` compares it with the budgets before it
        // draws (FR-191): `N` counted samples need at least `N` draws.
        if let (StatisticalMethod::Okamoto | StatisticalMethod::ClopperPearson, Some(required)) =
            (self.request.method, count)
        {
            for limit in [StatisticalLimit::MaxSamples, StatisticalLimit::MaxDraws] {
                let value = limits.value(limit);
                if required > Integer::from(value) {
                    return Ok(TestEnd::Stopped(named_stop(
                        limit.setting(),
                        value,
                        Some(sample_count_needed(&required)),
                    )));
                }
            }
        }
        // A quantile can commit draws that do not activate. Its counted
        // target does not bound the eligible draws in the finished prefix.
        if let (Some(audit), Some(fixed), ClaimForm::Probability | ClaimForm::MeanOfFraction) =
            (&audit, fixed, claim.form())
        {
            audit.admit(fixed)?;
        }
        let stride = u64::from(self.tests);
        loop {
            if fixed == Some(tally.counted) {
                let estimate = tally
                    .estimate(&n)?
                    .ok_or(StatisticalRefusal::Internal(EMPTY_FIXED_SAMPLE))?;
                let (decision, interval) = match self.request.method {
                    StatisticalMethod::ClopperPearson => {
                        let decision = clopper_pearson_decision(
                            claim.bound(),
                            tally.held,
                            tally.counted,
                            &self.alpha,
                            &self.beta,
                            &n,
                        )?;
                        let interval = clopper_pearson_interval(
                            tally.held,
                            tally.counted,
                            &self.alpha,
                            &self.beta,
                            &n,
                        )?;
                        (decision, Some(interval))
                    }
                    StatisticalMethod::Okamoto | StatisticalMethod::Regenerative { .. } => {
                        let (decision, interval) =
                            interval_decision(claim.bound(), &estimate, iota, &n)?;
                        (decision, Some(interval))
                    }
                    StatisticalMethod::Sprt => {
                        return Err(StatisticalRefusal::Internal(InternalFault::new(
                            "statistical",
                            "sprt-has-no-fixed-sample-count",
                        ))
                        .into());
                    }
                };
                return Ok(TestEnd::Decided(Decided {
                    decision,
                    estimate: Some(estimate),
                    interval,
                    undefined: None,
                }));
            }
            if let Err(stop) = budget.admit_size(
                Setting::StatisticalMaxSamples,
                tally.counted.saturating_add(1),
            ) {
                return self.budget_stop(stop, StatisticalLimit::MaxSamples);
            }
            if let Err(stop) =
                budget.admit_size(Setting::StatisticalMaxDraws, tally.draws.saturating_add(1))
            {
                return self.budget_stop(stop, StatisticalLimit::MaxDraws);
            }
            if let Some(cause) = cancelled(self.num.bounds().cancel()) {
                return Ok(TestEnd::Stopped(stopped(Stop::Cancelled { cause })));
            }
            {
                let remaining = limits.max_draws.saturating_sub(tally.draws).max(1);
                let batch_len = self
                    .request
                    .workers
                    .min(sampler.sample_batch_width())
                    .min(usize::try_from(remaining).unwrap_or(usize::MAX));
                if batch_len == 0 {
                    return Err(StatisticalRefusal::Internal(InternalFault::new(
                        "statistical",
                        "sampler-declared-zero-sample-batch-width",
                    ))
                    .into());
                }
                let mut traces = Vec::with_capacity(batch_len);
                for offset in 0..batch_len {
                    let sample_trace = tally
                        .draws
                        .checked_add(offset as u64)
                        .and_then(|draw| draw.checked_mul(stride))
                        .and_then(|base| base.checked_add(u64::from(index)))
                        .ok_or(StatisticalRefusal::TraceIndexRange {
                            max_draws: limits.max_draws,
                            tests: self.tests,
                        })?;
                    traces.push(sample_trace);
                }
                let mut end = None;
                let mut failure = None;
                let mut expected_index = 0;
                sampler.sample_batch_with(
                    subject,
                    self.request.seed,
                    &traces,
                    self.num.bounds().cancel(),
                    &mut |sample_trace, drawn| {
                        if traces.get(expected_index) != Some(&sample_trace) {
                            failure = Some(Flow::from(StatisticalRefusal::Internal(
                                InternalFault::new(
                                    "statistical",
                                    "worker-batch-omitted-or-reordered-a-trace",
                                ),
                            )));
                            return false;
                        }
                        expected_index += 1;
                        let sample_steps = match &drawn {
                            Ok(draw) => Some(u64::try_from(draw.steps.len()).unwrap_or(u64::MAX)),
                            Err(SampleHalt::MaxSampleSteps { value }) => {
                                Some(value.saturating_add(1))
                            }
                            Err(_) => None,
                        };
                        let completed = drawn.is_ok();
                        // Preserve a completed result and its size accounting
                        // in the ordered prefix before honoring cancellation.
                        if let Some(sample_steps) = sample_steps {
                            let admission = if completed {
                                budget.admit_completed_size(
                                    Setting::StatisticalMaxSampleSteps,
                                    sample_steps,
                                )
                            } else {
                                budget.admit_size(Setting::StatisticalMaxSampleSteps, sample_steps)
                            };
                            match admission {
                                Err(BudgetStop::Cancelled(cause)) => {
                                    end =
                                        Some(TestEnd::Stopped(stopped(Stop::Cancelled { cause })));
                                    return false;
                                }
                                Err(stop) => {
                                    let limit = StatisticalLimit::MaxSampleSteps {
                                        value: self.request.timed_sampling.max_sample_steps,
                                    };
                                    match self.budget_stop(stop, limit) {
                                        Ok(stopped) => end = Some(stopped),
                                        Err(error) => failure = Some(error),
                                    }
                                    return false;
                                }
                                Ok(()) => {}
                            }
                        }
                        let draw_admission = if completed {
                            budget.admit_completed_size(
                                Setting::StatisticalMaxDraws,
                                tally.draws.saturating_add(1),
                            )
                        } else {
                            budget.admit_size(
                                Setting::StatisticalMaxDraws,
                                tally.draws.saturating_add(1),
                            )
                        };
                        match draw_admission {
                            Err(BudgetStop::Cancelled(cause)) => {
                                end = Some(TestEnd::Stopped(stopped(Stop::Cancelled { cause })));
                                return false;
                            }
                            Err(stop) => {
                                match self.budget_stop(stop, StatisticalLimit::MaxDraws) {
                                    Ok(stopped) => end = Some(stopped),
                                    Err(error) => failure = Some(error),
                                }
                                return false;
                            }
                            Ok(()) => {}
                        }
                        tally.draws += 1;
                        if let (Some(audit), Ok(drawn)) = (audit.as_deref_mut(), &drawn) {
                            let sample = AuditSample {
                                seed: self.request.seed,
                                test: index,
                                trace: sample_trace,
                            };
                            if let Err(stop) = audit.record(sample, drawn, &n) {
                                failure = Some(stop.into());
                                return false;
                            }
                        }
                        let counted_before = tally.counted;
                        let sample_end = match merge_sample(
                            index,
                            sample_trace,
                            drawn,
                            claim,
                            tally,
                            witnesses,
                            &mut sequential,
                            &n,
                        ) {
                            Ok(sample_end) => sample_end,
                            Err(error) => {
                                failure = Some(error);
                                return false;
                            }
                        };
                        if tally.counted > counted_before {
                            let admission = if completed {
                                budget.admit_completed_size(
                                    Setting::StatisticalMaxSamples,
                                    tally.counted,
                                )
                            } else {
                                budget.admit_size(Setting::StatisticalMaxSamples, tally.counted)
                            };
                            if let Err(stop) = admission {
                                match self.budget_stop(stop, StatisticalLimit::MaxSamples) {
                                    Ok(stopped) => end = Some(stopped),
                                    Err(error) => failure = Some(error),
                                }
                                return false;
                            }
                        }
                        if let Some(sample_end) = sample_end {
                            end = Some(sample_end);
                            return false;
                        }
                        fixed != Some(tally.counted)
                            && tally.counted < limits.max_samples
                            && tally.draws < limits.max_draws
                            && cancelled(self.num.bounds().cancel()).is_none()
                    },
                );
                if end.is_none()
                    && failure.is_none()
                    && expected_index < traces.len()
                    && fixed != Some(tally.counted)
                    && tally.counted < limits.max_samples
                    && tally.draws < limits.max_draws
                    && cancelled(self.num.bounds().cancel()).is_none()
                {
                    return Err(StatisticalRefusal::Internal(InternalFault::new(
                        "statistical",
                        "worker-batch-omitted-a-trace",
                    ))
                    .into());
                }
                if let Some(error) = failure {
                    return Err(error);
                }
                if let Some(sample_end) = end {
                    return Ok(sample_end);
                }
                if let Some(cause) = cancelled(self.num.bounds().cancel()) {
                    return Ok(TestEnd::Stopped(stopped(Stop::Cancelled { cause })));
                }
            }
        }
    }

    /// One regenerative test (FR-190): one behaviour at trace index `j`,
    /// cut at each return to the initial state. A delay-weighted behaviour
    /// that reaches a terminal state ends the regenerative method for the
    /// test: the test then decides on the mean of the limits of independent
    /// behaviours ([`Plan::terminal_behaviours`]).
    fn regenerative_test<S: BehaviourSampler>(
        &self,
        index: u32,
        subject: &TestSubject,
        sampler: &mut S,
        regeneration: &Regeneration,
        tally: &mut Tally,
        witnesses: &mut Witnesses,
    ) -> Result<TestEnd, Flow> {
        let n = self.num;
        let claim = self.request.claim;
        let iota = claim.confidence().indifference();
        let budget = self.budget();
        let trace = u64::from(index);
        let mut walk = sampler.walk(subject, self.request.seed, trace);
        let mut run = Run::new(&n)?;
        loop {
            tally.counted = run.counted(claim.timed).count();
            if let Err(stop) = budget.admit_size(
                Setting::StatisticalMaxSamples,
                run.counted(claim.timed).count().saturating_add(1),
            ) {
                return self.budget_stop(stop, StatisticalLimit::MaxSamples);
            }
            if let Err(stop) =
                budget.admit_size(Setting::StatisticalMaxDraws, tally.draws.saturating_add(1))
            {
                return self.budget_stop(stop, StatisticalLimit::MaxDraws);
            }
            if let Err(stop) = budget.admit_size(
                Setting::StatisticalMaxCycleSteps,
                run.cycle_steps.saturating_add(1),
            ) {
                return self.budget_stop(stop, StatisticalLimit::MaxCycleSteps);
            }
            if let Some(cause) = cancelled(self.num.bounds().cancel()) {
                return Ok(TestEnd::Stopped(stopped(Stop::Cancelled { cause })));
            }
            let step = walk.step();
            tally.draws += 1;
            let (holds, step_weight, returned) = match step {
                Err(halt) => return halted(halt, &n),
                // FR-193: a long-run fraction keeps no witness but an
                // undefined one.
                Ok(WalkStep::Undefined {
                    evaluation,
                    steps,
                    timed,
                }) => {
                    let value = undefined_value(&evaluation, &n)?;
                    let end = timed.then_some(SampleEnd::Complete);
                    witnesses.undefined = Some(witness(index, trace, steps, end, value, &n)?);
                    return Ok(undefined(
                        index,
                        trace,
                        run.estimate(claim.timed, &n)?,
                        evaluation,
                    ));
                }
                Ok(WalkStep::UndecidedSuccessor) => {
                    return Ok(undecided_successor(run.estimate(claim.timed, &n)?));
                }
                Ok(WalkStep::Terminal { .. } | WalkStep::TimeLocked) => {
                    return self.terminal_behaviours(
                        index,
                        subject,
                        sampler,
                        tally,
                        witnesses,
                        &budget,
                    );
                }
                Ok(WalkStep::Position {
                    holds,
                    weight,
                    returned,
                }) => (holds, weight, returned),
            };
            run.position(holds, step_weight.value(), &n)?;
            if !returned {
                continue;
            }
            run.close(claim.timed, &n)?;
            tally.counted = run.counted(claim.timed).count();
            if let Err(stop) = budget.admit_size(Setting::StatisticalMaxSamples, tally.counted) {
                return self.budget_stop(stop, StatisticalLimit::MaxSamples);
            }
            if run.counted(claim.timed).count() < regeneration.min_cycles {
                continue;
            }
            let Some(interval) =
                run.interval_within(claim.timed, &regeneration.z_upper, iota, &n)?
            else {
                continue;
            };
            // The cycles estimate the long-run fraction only of a chain
            // that keeps returning to its start state. A sample cannot show
            // that: it may leave for good after the test has decided.
            let max_states = self.request.limits.max_cycle_steps;
            match walk.start_recurs(max_states) {
                Ok(true) => {}
                Ok(false) => {
                    return Ok(TestEnd::Stopped(named_stop(
                        StatisticalLimit::MaxCycleSteps.setting(),
                        max_states,
                        None,
                    )));
                }
                Err(halt) => return halted(halt, &n),
            }
            let (decision, bounds) =
                interval_decision(claim.bound(), &interval.estimate, &interval.half_width, &n)?;
            return Ok(TestEnd::Decided(Decided {
                decision,
                estimate: Some(interval.estimate),
                interval: Some(bounds),
                undefined: None,
            }));
        }
    }

    /// FSpec FR-420 "Delay-weighted cycles": the first behaviour of the test
    /// terminated, so the test draws `N` fresh independent behaviours,
    /// behaviour `j` (from 1) at trace index `j · m + test`. Each gives its terminal limit, 0 or 1.
    /// A terminal state is reachable, so the start state is transient and no
    /// number of closed cycles gives a behaviour's limit: a behaviour that
    /// does not terminate runs to `max_cycle_steps` without a return, or to
    /// `max_draws`. The estimate is the mean of the limits and the interval
    /// the fixed-sample one, `v̄ ± ι`, over Okamoto's `N`.
    #[allow(clippy::too_many_arguments)] // the test's own context, passed once
    fn terminal_behaviours<S: BehaviourSampler>(
        &self,
        index: u32,
        subject: &TestSubject,
        sampler: &mut S,
        tally: &mut Tally,
        witnesses: &mut Witnesses,
        budget: &Budget,
    ) -> Result<TestEnd, Flow> {
        let n = self.num;
        let claim = self.request.claim;
        let iota = claim.confidence().indifference();
        let limits = self.request.limits;
        let count = okamoto_sample_count(&self.alpha, &self.beta, iota, &n)?;
        for limit in [StatisticalLimit::MaxSamples, StatisticalLimit::MaxDraws] {
            let value = limits.value(limit);
            if count > Integer::from(value) {
                return Ok(TestEnd::Stopped(named_stop(
                    limit.setting(),
                    value,
                    Some(sample_count_needed(&count)),
                )));
            }
        }
        let required = count
            .to_u64()
            .ok_or(StatisticalRefusal::Internal(EMPTY_FIXED_SAMPLE))?;
        let stride = u64::from(self.tests);
        // The probe behaviour at trace index `test` is not counted: the test
        // entered this mode because it terminated, so it is not an
        // independent draw. `N` fresh behaviours follow it.
        let mut sum = n.int(0)?;
        let mut behaviours: u64 = 0;
        while behaviours < required {
            if let Err(stop) =
                budget.admit_size(Setting::StatisticalMaxSamples, behaviours.saturating_add(1))
            {
                return self.budget_stop(stop, StatisticalLimit::MaxSamples);
            }
            let trace = behaviours
                .checked_add(1)
                .and_then(|next| next.checked_mul(stride))
                .and_then(|base| base.checked_add(u64::from(index)))
                .ok_or(StatisticalRefusal::TraceIndexRange {
                    max_draws: limits.max_draws,
                    tests: self.tests,
                })?;
            let mut walk = sampler.walk(subject, self.request.seed, trace);
            let mut since_return: u64 = 0;
            let value = loop {
                if let Err(stop) =
                    budget.admit_size(Setting::StatisticalMaxDraws, tally.draws.saturating_add(1))
                {
                    return self.budget_stop(stop, StatisticalLimit::MaxDraws);
                }
                if let Err(stop) = budget.admit_size(
                    Setting::StatisticalMaxCycleSteps,
                    since_return.saturating_add(1),
                ) {
                    return self.budget_stop(stop, StatisticalLimit::MaxCycleSteps);
                }
                if let Some(cause) = cancelled(self.num.bounds().cancel()) {
                    return Ok(TestEnd::Stopped(stopped(Stop::Cancelled { cause })));
                }
                let step = walk.step();
                tally.draws += 1;
                match step {
                    Err(halt) => return halted(halt, &n),
                    Ok(WalkStep::Undefined {
                        evaluation,
                        steps,
                        timed,
                    }) => {
                        let value = undefined_value(&evaluation, &n)?;
                        let end = timed.then_some(SampleEnd::Complete);
                        witnesses.undefined = Some(witness(index, trace, steps, end, value, &n)?);
                        return Ok(undefined(index, trace, None, evaluation));
                    }
                    Ok(WalkStep::UndecidedSuccessor) => return Ok(undecided_successor(None)),
                    Ok(WalkStep::Terminal { holds }) => break n.int(i64::from(holds))?,
                    Ok(WalkStep::TimeLocked) => break n.int(0)?,
                    Ok(WalkStep::Position { returned, .. }) => {
                        since_return = if returned { 0 } else { since_return + 1 };
                    }
                }
            };
            sum = n.add(&sum, &value)?;
            behaviours += 1;
            // The probe's trace is part of the test's range, uncounted.
            tally.behaviours = behaviours + 1;
            tally.counted = behaviours;
        }
        let estimate = quotient(&sum, &n.count(required)?, &n)?;
        let (decision, interval) = interval_decision(claim.bound(), &estimate, iota, &n)?;
        Ok(TestEnd::Decided(Decided {
            decision,
            estimate: Some(estimate),
            interval: Some(interval),
            undefined: None,
        }))
    }

    /// The outcome of a run stopped by the kernel before or between tests,
    /// with the basis and provenance it had reached.
    fn stopped_outcome(
        &self,
        stop: Stop,
        provenance: Vec<TestProvenance>,
    ) -> Result<StatisticalOutcome, StatisticalRefusal> {
        Ok(StatisticalOutcome::Stopped {
            stop: stopped(stop),
            partial: Box::new(self.basis(0, 0).map_err(Flow::into_refusal)?),
            provenance: self.provenance(provenance).map_err(Flow::into_refusal)?,
        })
    }

    fn basis(&self, samples: u64, draws: u64) -> Result<StatisticalBasis, Flow> {
        self.num.reporting(|n| {
            let confidence = self.request.claim.confidence();
            Ok(StatisticalBasis {
                method: self.request.method,
                delay_grid_bits: self
                    .request
                    .claim
                    .timed
                    .then_some(self.request.timed_sampling.q),
                confidence: StatisticalConfidence::new(
                    n.copy(confidence.alpha())?,
                    n.copy(confidence.beta())?,
                    n.copy(confidence.indifference())?,
                )
                .map_err(|_| internal_refusal("a-claim-confidence-is-in-the-open-unit-interval"))?,
                samples,
                draws,
                tests: self.tests,
                alpha_per_test: n.copy(&self.alpha)?,
                beta_per_test: n.copy(&self.beta)?,
                coverage: self.request.method.coverage(),
            })
        })
    }

    fn provenance(&self, tests: Vec<TestProvenance>) -> Result<StatisticalProvenance, Flow> {
        self.num.reporting(|n| {
            Ok(StatisticalProvenance {
                seed: self.request.seed,
                sampler: self.request.sampler.clone(),
                timed_horizon: n.copy_option(self.request.claim.timed_horizon())?,
                delay_grid_bits: self
                    .request
                    .claim
                    .timed
                    .then_some(self.request.timed_sampling.q),
                max_sample_steps: self
                    .request
                    .claim
                    .timed
                    .then_some(self.request.timed_sampling.max_sample_steps),
                tests,
            })
        })
    }
}

fn test_result(
    index: u32,
    subject: &TestSubject,
    decided: Decided,
    tally: &Tally,
    quantile: Option<&Rational>,
    n: &Numbers<'_>,
) -> Result<TestResult, Stop> {
    Ok(TestResult {
        index,
        initial: subject.initial,
        binding: subject.binding.clone(),
        reference: subject.reference.clone(),
        decision: decided.decision,
        estimate: decided.estimate,
        interval: decided.interval,
        quantile: quantile
            .map(|q| tally.quantile(q, n))
            .transpose()?
            .flatten(),
        samples: tally.counted,
        draws: tally.draws,
        undefined: decided.undefined,
    })
}

/// How unfavourable a decision is to the claim: a rejection most.
fn severity(decision: Decision) -> u8 {
    match decision {
        Decision::Rejected => 0,
        Decision::Undecided(_) => 1,
        Decision::Accepted => 2,
    }
}

/// The least favourable test (FR-189): the worst decision (Rejected, then
/// Undecided, then Accepted), then the smallest margin (`estimate − θ` for
/// `>= θ`, `θ − estimate` for `<= θ` and the strict `< θ`; no estimate is
/// the worst margin), then the lowest index.
fn least_favourable<'t>(
    tests: &'t [TestResult],
    comparison: Cmp,
    n: &Numbers<'_>,
) -> Result<Option<&'t TestResult>, Stop> {
    let worse = |candidate: &TestResult, current: &TestResult| -> Result<bool, Stop> {
        let (a, b) = (severity(candidate.decision), severity(current.decision));
        if a != b {
            return Ok(a < b);
        }
        match (&candidate.estimate, &current.estimate) {
            (None, Some(_)) => Ok(true),
            (Some(_) | None, None) => Ok(false),
            (Some(candidate), Some(current)) => match comparison {
                Cmp::AtLeast => n.lt(candidate, current),
                Cmp::AtMost | Cmp::Below => n.gt(candidate, current),
            },
        }
    };
    let mut chosen: Option<&TestResult> = None;
    for test in tests {
        chosen = match chosen {
            Some(current) if !worse(test, current)? => Some(current),
            _ => Some(test),
        };
    }
    Ok(chosen)
}

/// The claim's decision from its tests' (FR-189 "Decision and stops"):
/// Rejected when any test rejects, Accepted when every test accepts,
/// otherwise the first undecided test's cause.
fn claim_decision(tests: &[TestResult]) -> Decision {
    if tests.iter().any(|test| test.decision == Decision::Rejected) {
        return Decision::Rejected;
    }
    tests
        .iter()
        .map(|test| test.decision)
        .find(|decision| matches!(decision, Decision::Undecided(_)))
        .unwrap_or(Decision::Accepted)
}

/// Decide `request`'s claim from `sampler`'s behaviours (FR-189 to
/// FR-191), polling the run's cancellation before each draw. Its exact
/// arithmetic runs under `numbers`: the run's value limits and storage owner.
///
/// The outcome is a function of the claim, the tests, the method, the
/// seed, the sampler's behaviours and the limits (FR-191
/// "Reproduction").
/// A selected non-interpreter backend uses [`check_sampled_audited`].
///
/// # Errors
///
/// [`StatisticalRefusal::NotStatistical`] for a method the claim's form does
/// not admit, [`StatisticalRefusal::NoTest`] and
/// [`StatisticalRefusal::TooManyTests`] for a test list of no or too many
/// tests, [`StatisticalRefusal::TraceIndexRange`] when `max_draws · m`
/// overflows the trace index for Okamoto or SPRT, and
/// [`StatisticalRefusal::ConfidenceBeyondPrecision`] for a regenerative
/// request whose `min(α', β')` has no normal-quantile bound, each before any
/// sample is drawn; [`StatisticalRefusal::GeneratorMismatch`] when the
/// sampler refuses its generator; [`StatisticalRefusal::FractionForEvent`]
/// when the sampler returns a fraction for a Bernoulli test;
/// [`StatisticalRefusal::Internal`] when an exact-arithmetic invariant
/// breaks.
#[implements("FR-621-AC-15")]
pub fn check_sampled<S: BehaviourSampler>(
    request: SampledRequest<'_>,
    sampler: &mut S,
    numbers: &Numbers<'_>,
) -> Result<StatisticalOutcome, StatisticalRefusal> {
    check_sampled_inner(request, sampler, None, numbers)
}

/// Decide from the primary sampler and certify its committed samples using
/// the independent interpreter replay owner before publishing a verdict.
///
/// # Errors
///
/// The primary sampling refusals, an invalid `statistical.audit_samples`
/// setting, an audit mismatch, or a method without per-sample replay.
#[implements("FR-1055-AC-2", "FR-1055-AC-3")]
pub fn check_sampled_audited<S: BehaviourSampler>(
    request: SampledRequest<'_>,
    sampler: &mut S,
    audit_samples: Option<u64>,
    interpreter: &mut dyn InterpreterAudit,
    numbers: &Numbers<'_>,
) -> Result<StatisticalOutcome, StatisticalRefusal> {
    let mut audit = Audit::new(audit_samples, interpreter)?;
    if matches!(request.method, StatisticalMethod::Regenerative { .. }) {
        return Err(StatisticalRefusal::AuditMethod(request.method));
    }
    check_sampled_inner(request, sampler, Some(&mut audit), numbers)
}

fn check_sampled_inner<S: BehaviourSampler>(
    request: SampledRequest<'_>,
    sampler: &mut S,
    mut audit: Option<&mut Audit<'_>>,
    numbers: &Numbers<'_>,
) -> Result<StatisticalOutcome, StatisticalRefusal> {
    if request.workers == 0 {
        return Err(StatisticalRefusal::Workers);
    }
    let form = request.claim.form();
    if !form.admits(request.method) {
        return Err(StatisticalRefusal::NotStatistical {
            method: request.method,
            form,
        });
    }
    if request.tests.is_empty() {
        return Err(StatisticalRefusal::NoTest);
    }
    let tests =
        u32::try_from(request.tests.len()).map_err(|_| StatisticalRefusal::TooManyTests {
            count: request.tests.len(),
        })?;
    // Only Okamoto and SPRT step through `i · m + j`; regenerative test `j`
    // walks one behaviour at trace index `j < m`.
    let interleaved = !matches!(request.method, StatisticalMethod::Regenerative { .. });
    if interleaved
        && request
            .limits
            .max_draws
            .checked_mul(u64::from(tests))
            .is_none()
    {
        return Err(StatisticalRefusal::TraceIndexRange {
            max_draws: request.limits.max_draws,
            tests,
        });
    }
    let n = *numbers;
    let before_tests = |flow: Flow| flow.into_refusal();
    // The per-test levels are the run's basis: they are built without
    // observing the cancellation so that a run cancelled before it starts
    // still ends as a stopped run with its basis, at its first checkpoint.
    let confidence = request.claim.confidence();
    let (alpha, beta) = n
        .reporting(|quiet| -> Result<_, Flow> {
            let m = quiet.int(i64::from(tests))?;
            Ok((
                quotient(confidence.alpha(), &m, quiet)?,
                quotient(confidence.beta(), &m, quiet)?,
            ))
        })
        .map_err(before_tests)?;
    let plan = Plan {
        request,
        num: n,
        tests,
        alpha,
        beta,
    };
    let regenerative = match request.method {
        StatisticalMethod::Regenerative { min_cycles } => {
            let least = match n.least(&plan.alpha, &plan.beta) {
                Ok(least) => least,
                Err(stop) => return plan.stopped_outcome(stop, Vec::new()),
            };
            let z = match normal_quantile_upper(least, &n) {
                Ok(z) => z,
                Err(QuantileFailure::BeyondPrecision) => {
                    return Err(StatisticalRefusal::ConfidenceBeyondPrecision);
                }
                Err(QuantileFailure::Fault(inner)) => {
                    return Err(StatisticalRefusal::Internal(inner));
                }
                Err(QuantileFailure::Stopped(stop)) => {
                    return plan.stopped_outcome(stop, Vec::new());
                }
            };
            Some(Regeneration {
                z_upper: z,
                min_cycles,
            })
        }
        StatisticalMethod::Okamoto
        | StatisticalMethod::Sprt
        | StatisticalMethod::ClopperPearson => None,
    };

    let mut results = Vec::with_capacity(request.tests.len());
    let mut provenance = Vec::with_capacity(request.tests.len());
    let (mut samples, mut draws) = (0_u64, 0_u64);
    let mut witnesses = Witnesses::new(request.max_witnesses);
    // A quantile claim's `q` is its reduced bound's threshold (ADR-024 PF-4).
    let q = (request.claim.form() == ClaimForm::Quantile)
        .then(|| request.claim.bound().threshold.clone());
    for (index, subject) in (0_u32..).zip(request.tests) {
        let mut tally = match Tally::new(&n) {
            Ok(tally) => tally,
            Err(stop) => return plan.stopped_outcome(stop, provenance),
        };
        let flow = match &regenerative {
            Some(regeneration) => plan.regenerative_test(
                index,
                subject,
                sampler,
                regeneration,
                &mut tally,
                &mut witnesses,
            ),
            None => plan.sampled_test(
                index,
                subject,
                sampler,
                &mut tally,
                &mut witnesses,
                audit.as_deref_mut(),
            ),
        };
        let end = flow.or_else(Flow::into_end)?;
        let used = match regenerative {
            Some(_) => tally.behaviours.max(u64::from(tally.draws > 0)),
            None => tally.draws,
        };
        provenance.push(TestProvenance {
            index,
            initial: subject.initial,
            binding: subject.binding.clone(),
            reference: subject.reference.clone(),
            binding_wire: None,
            traces: TraceRange {
                first: u64::from(index),
                step: u64::from(tests),
                count: used,
            },
        });
        // Each test's counts are bounded by `u64` budgets; their sum over
        // `m` tests saturates rather than wraps.
        samples = samples.saturating_add(tally.counted);
        draws = draws.saturating_add(tally.draws);
        match end {
            TestEnd::Decided(decided) => results.push(
                n.reporting(|r| test_result(index, subject, decided, &tally, q.as_deref(), r))
                    .map_err(setup_kernel_stop)?,
            ),
            TestEnd::Undefined(decided) => {
                results.push(
                    n.reporting(|r| test_result(index, subject, decided, &tally, q.as_deref(), r))
                        .map_err(setup_kernel_stop)?,
                );
                break;
            }
            TestEnd::Stopped(stop) => {
                return Ok(StatisticalOutcome::Stopped {
                    stop,
                    partial: Box::new(plan.basis(samples, draws).map_err(Flow::into_refusal)?),
                    provenance: plan.provenance(provenance).map_err(Flow::into_refusal)?,
                });
            }
            TestEnd::Unsupported(cause) => {
                return Ok(StatisticalOutcome::Unsupported {
                    cause,
                    provenance: plan.provenance(provenance).map_err(Flow::into_refusal)?,
                });
            }
        }
    }
    let decision = claim_decision(&results);
    let (bound, chosen_values) = n
        .reporting(|r| -> Result<_, Stop> {
            let own = request.claim.verdict_bound();
            let bound = VerdictBound {
                form: own.form,
                comparison: own.comparison,
                threshold: r.copy(&own.threshold)?,
                level: r.copy_option(own.level.as_ref())?,
            };
            let chosen = least_favourable(&results, request.claim.bound().comparison, r)?;
            let values = match chosen {
                Some(test) => (
                    r.copy_option(test.estimate.as_ref())?,
                    copy_interval(test.interval.as_ref(), r)?,
                    test.quantile
                        .as_ref()
                        .map(|quantile| copy_measure(quantile, r))
                        .transpose()?,
                ),
                None => (None, None, None),
            };
            Ok((bound, values))
        })
        .map_err(setup_kernel_stop)?;
    if let Some(audit) = audit {
        match audit.recheck(request.seed, &provenance, &n) {
            Ok(()) => {}
            Err(Flow::Refused(refusal)) => return Err(refusal),
            Err(Flow::Stopped(stop)) => {
                return Ok(StatisticalOutcome::Stopped {
                    stop: stopped(stop),
                    partial: Box::new(plan.basis(samples, draws).map_err(Flow::into_refusal)?),
                    provenance: plan.provenance(provenance).map_err(Flow::into_refusal)?,
                });
            }
        }
    }
    let (estimate, interval, quantile) = chosen_values;
    let witnesses_found = witnesses.found();
    Ok(StatisticalOutcome::Completed(Box::new(
        StatisticalVerdict {
            decision,
            bound,
            estimate,
            interval,
            quantile,
            basis: plan.basis(samples, draws).map_err(Flow::into_refusal)?,
            provenance: plan.provenance(provenance).map_err(Flow::into_refusal)?,
            tests: results,
            witnesses: witnesses.into_vec(),
            witnesses_found,
        },
    )))
}

/// Builds a statistical-stage fault from its stable invariant name.
pub(crate) fn internal_refusal(invariant: &'static str) -> StatisticalRefusal {
    StatisticalRefusal::Internal(InternalFault::new("statistical", invariant))
}
