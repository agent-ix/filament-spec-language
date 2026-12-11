// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-4's result types (FR-189 to FR-191; ADR-024 ST-1, SV-2, RP-1): the
//! method and budgets of a statistical request, each test's result, the
//! verdict, its basis and provenance, and the outcome and refusals of a
//! run.
//!
//! The engine that computes them is `fsl-analyze`'s `statistical` module
//! (layer A). They live here, in layer 6, because ADR-024 ST-1 places every
//! verdict type the settlement map and CG read in `fsl-replay`.

pub use self::claim::{
    Coverage, IdleTailReason, IdleTailUndecided, MeasureHorizon, MeasureValue, StatisticalMethod,
};
pub use self::verdict::{
    ConfidenceRefusal, SampledWitness, StatisticalBasis, StatisticalConfidence,
    StatisticalProvenance, StatisticalVerdict, TestProvenance, TestResult, TraceRange,
    WitnessValue,
};
use filament_exact::{CancelCause, Integer, Rational};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ClauseOutcome, NotMarkov};
use fsl_eval::simulation::{Draw, ExpansionStop, RequiresBound, SampleEnd, SampledStep};
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

pub use crate::limits::statistical_limits::{StatisticalLimit, StatisticalLimits};
use crate::proof_result::SymmetryRefusal;
pub use crate::shared_wire::bound::verdict::{
    BoundComparison, Decision, SampledUndefined, UndecidedCause,
};
use crate::{ProbabilityDocumentError, UndefinedEvaluation};

pub(crate) mod claim;
mod result_reader;
mod settle;
pub(crate) mod verdict;
mod witness;

pub use claim::{ClaimForm, TimedSampling, VerdictBound};
pub use result_reader::{
    read_statistical_verdict, verify_statistical_result_bound, StatisticalBoundReadError,
    StatisticalVerdictRead, StatisticalVerdictReadError,
};
pub use settle::{
    settle_statistical, settle_statistical_refusal, NotStatisticalRequest, StatisticalRecord,
    SubjectLimits, UnsettledRefusal,
};
pub use witness::{
    replay_sampled_witness, RecordedReading, SampledParity, SampledWitnessRefusal,
    SampledWitnessReplay, WitnessReadStop, WitnessReader, WitnessReading, WitnessReplay,
};

impl ClaimForm {
    /// Whether `method` decides this form (FR-189 "Methods", FR-190):
    /// regeneration decides exactly a long-run fraction, SPRT and
    /// Clopper–Pearson decide a probability bound or quantile, and Okamoto
    /// decides every form but a long-run fraction.
    pub const fn admits(self, method: StatisticalMethod) -> bool {
        match (self, method) {
            (Self::LongRunFraction, StatisticalMethod::Regenerative { .. })
            | (Self::Probability | Self::Quantile, StatisticalMethod::Sprt)
            | (Self::Probability | Self::Quantile, StatisticalMethod::ClopperPearson)
            | (
                Self::Probability | Self::Quantile | Self::MeanOfFraction,
                StatisticalMethod::Okamoto,
            ) => true,
            (
                Self::LongRunFraction,
                StatisticalMethod::Okamoto
                | StatisticalMethod::Sprt
                | StatisticalMethod::ClopperPearson,
            )
            | (
                Self::Probability | Self::Quantile | Self::MeanOfFraction,
                StatisticalMethod::Regenerative { .. },
            )
            | (Self::MeanOfFraction, StatisticalMethod::Sprt | StatisticalMethod::ClopperPearson) => {
                false
            }
        }
    }
}

/// Why a run stopped before its method completed (FR-191; ADR-024 SV-4).
/// A stopped run carries no decision.
#[derive(Debug)]
pub enum StatisticalStop {
    /// A reading over a dense idle tail is not decided over every
    /// completion (FR-254 "Undecided completions").
    IdleTailUndecided(IdleTailUndecided),
    /// A test would exceed a budget: the budget and the value it was set
    /// to; [`StatisticalLimit::setting`] names the member that raises it.
    Limit {
        /// The budget.
        limit: StatisticalLimit,
        /// Its value in the run.
        value: u64,
    },
    /// A method with a fixed sample count `N` known before drawing needs
    /// more than a budget allows (FR-191): the run stops with no draw,
    /// naming the budget, the value it was set to and the `N` the method
    /// requires, exactly.
    PreflightLimit {
        /// The budget `N` exceeds.
        limit: StatisticalLimit,
        /// Its value in the run.
        value: u64,
        /// The sample count the method requires.
        required: filament_exact::Integer,
    },
    /// A sample's expansion stopped (ADR-024 ST-10), for example on the
    /// clause meter.
    Expansion(ExpansionStop),
    /// A semantic family stopped independently of the meter.
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The original shared semantic-family stop, retained without copying its cause.
    FamilyIncompleteShared(std::sync::Arc<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The caller's `Cancel` handle was cancelled (FR-276).
    Cancelled(CancelCause),
    /// The bounded event's automaton would exceed FR-126's
    /// `max_automaton_states`, at the value it was set to: FR-126's
    /// `ResourceExhausted`. EN-4 has no member of its own for the budget, so
    /// the run reads FR-126's published default.
    AutomatonStates {
        /// The limit's value in the run.
        value: u64,
    },
}

/// Why a run is unsupported once sampling began (FR-189).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StatisticalUnsupported {
    /// A drawn step broke the Markov condition (ADR-024 PM-3): the state,
    /// the scheduled identity, the drawn vector and its post-state count.
    NotMarkov(Box<NotMarkov>),
    /// A choice's scaled weight total exceeds `2^256`, so no draw is
    /// accepted (FSpec FR-181-AC-14).
    TotalAboveDrawRange {
        /// The scaled total.
        total: Integer,
    },
    /// A free-delay identity raced at this state (FR-254).
    NotStochastic {
        /// State at the first free-delay race.
        state: fsl_eval::simulation::StateKey,
        /// Scheduled identity with no law.
        identity: filament_semantic_value::model_transition::ModelTransition,
    },
    /// Two completions of a dense idle tail give different readings
    /// (FR-254; wire `not-stochastic` with `idle_tail`).
    NotStochasticIdleTail {
        /// The idle tail's first timed state.
        state: fsl_eval::simulation::StateKey,
    },
}

/// The outcome of a statistical run (FR-189 `StatisticalOutcome`).
#[derive(Debug)]
pub enum StatisticalOutcome {
    /// Every test completed its method, or a sample evaluated undefined.
    Completed(Box<StatisticalVerdict>),
    /// A budget, an expansion stop or a cancellation ended the run before
    /// its method completed.
    Stopped {
        /// Why.
        stop: StatisticalStop,
        /// The counts reached.
        partial: Box<StatisticalBasis>,
        /// The tests begun and the traces they used.
        provenance: StatisticalProvenance,
    },
    /// The run reached a step the method cannot sample.
    Unsupported {
        /// Why.
        cause: StatisticalUnsupported,
        /// The tests begun and the traces they used.
        provenance: StatisticalProvenance,
    },
}

/// FR-875 "Profile boundary": what reading an `on each` claim's instance set
/// found when statistical evidence was requested. No sample is drawn.
#[derive(Debug)]
pub enum OnEachRead {
    /// The subject has no initial state: the item settles `no-initial-state`,
    /// before `no-instance` (FR-125 "Instancing").
    NoInitialState,
    /// The instance set is empty: the item settles `no-instance`.
    NoInstance,
    /// The set is not empty. FR-875 admits only exact evidence, so the item is
    /// not yet implemented.
    Unimplemented,
    /// The request was cancelled while the set was read.
    Cancelled(CancelCause),
    /// FR-120's admission of the subject failed.
    Admission(Box<AdmissionFailure>),
    /// The claim or its populations could not be read.
    Document(ProbabilityDocumentError),
}

/// Why EN-4 refuses a request with no outcome (FR-189 `StatisticalRefusal`).
#[derive(Debug, thiserror::Error)]
pub enum StatisticalRefusal {
    /// The original native model constructor stopped before a value existed.
    #[error("native model construction stopped: {0:?}")]
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// A claim predicate's read was refused with no value undefined: its
    /// truth at the state is not known (FR-196's `PredicateRefused`, which
    /// EN-5 returns for the same read).
    #[error("a claim predicate's read was refused: {0:?}")]
    PredicateRefused(ClauseOutcome),
    /// A refused read retained by its original predicate owner.
    #[error("a claim predicate's shared read was refused: {0:?}")]
    PredicateShared(std::sync::Arc<ClauseOutcome>),
    /// FR-120's admission of the subject's `ModelSystem` failed.
    #[error("the subject's model system did not admit: {0:?}")]
    Admission(Box<AdmissionFailure>),
    /// A symmetry declaration of the request is malformed (FR-151 "Form").
    #[error(transparent)]
    Symmetry(SymmetryRefusal),
    /// The claim's `over` type has an admitting population with no universe
    /// (FR-101), so the subject's tests are not finitely many.
    #[error("the subject has an unbounded population and requires a bound")]
    RequiresBound(RequiresBound),
    /// A claim `under every scheduler` has no sampling route (ADR-024 PM-8,
    /// ADR-028 XF-7); only exact evidence decides it.
    #[error("a claim under every scheduler is decided by exact evidence only")]
    EveryScheduler,
    /// A claim form only EN-5 decides: an unbounded reachability or an
    /// expected-reward form (ADR-028 XF-4, XF-5, XF-7).
    #[error("this claim form is decided by exact evidence only")]
    ExactOnlyForm,
    /// An `on each` claim, which no sample decides (FR-875 "Profile
    /// boundary"), with what reading its instance set found.
    #[error("an `on each` claim is not sampled: {0:?}")]
    OnEach(Box<OnEachRead>),
    /// A claim that states no confidence parameters is decided by exact
    /// evidence only (ADR-024 PF-10).
    #[error("a claim with no confidence parameters is decided by exact evidence only")]
    MissingConfidence,
    /// FR-191: the request selected no sample workers.
    #[error("statistical.workers must be greater than zero")]
    Workers,
    /// The method does not decide the claim's form (FR-189, FR-190).
    #[error("{method:?} does not decide a {form:?} claim")]
    NotStatistical {
        /// The requested method.
        method: StatisticalMethod,
        /// The claim's form.
        form: ClaimForm,
    },
    /// The sampler is not `filament.simulation.sampler/v1` (FR-188).
    #[error("sampler {supplied:?} is not the filament.simulation.sampler/v1 generator")]
    GeneratorMismatch {
        /// The supplied sampler.
        supplied: DefinitionRef,
    },
    /// The request has no test to run: the subject has no (initial state,
    /// binding) pair.
    #[error("the request has no test to run")]
    NoTest,
    /// The subject has an initial state but the claim's `over` type has no
    /// admitted instance (FR-125 `NoInstance`).
    #[error("the claim has no admitted instance")]
    NoInstance,
    /// More tests than a test index (`u32`) counts.
    #[error("{count} tests exceed the test-index range")]
    TooManyTests {
        /// The number of tests requested.
        count: usize,
    },
    /// `min(α', β')` is so small that FSpec's `Φ` bounds cannot separate
    /// `1 − min(α', β')` from 1, so the regenerative method has no normal
    /// quantile bound.
    #[error("min(alpha', beta') is beyond the normal-quantile precision")]
    ConfidenceBeyondPrecision,
    /// An exact-arithmetic invariant broke.
    #[error("internal fault: {0:?}")]
    Internal(InternalFault),
    /// `max_draws · m` exceeds the trace-index range, so sample `i` of test
    /// `j` has no trace index `i · m + j`.
    #[error("max_draws {max_draws} times {tests} tests exceeds the trace-index range")]
    TraceIndexRange {
        /// The request's `max_draws`.
        max_draws: u64,
        /// The test count `m`.
        tests: u32,
    },
    /// The sampler reported a value the claim's form cannot take: a
    /// fraction for a Bernoulli test.
    #[error("the sampler returned a fraction for a Bernoulli test")]
    FractionForEvent,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator)).expect("ratio")
    }

    #[test]
    fn confidence_parameters_lie_in_the_open_unit_interval() {
        let hundredth = ratio(1, 100);
        assert!(StatisticalConfidence::new(
            hundredth.clone(),
            hundredth.clone(),
            hundredth.clone()
        )
        .is_ok());
        assert_eq!(
            StatisticalConfidence::new(ratio(0, 1), hundredth.clone(), hundredth.clone()),
            Err(ConfidenceRefusal::Alpha)
        );
        assert_eq!(
            StatisticalConfidence::new(hundredth.clone(), ratio(1, 1), hundredth.clone()),
            Err(ConfidenceRefusal::Beta)
        );
        assert_eq!(
            StatisticalConfidence::new(hundredth.clone(), hundredth, ratio(3, 2)),
            Err(ConfidenceRefusal::Indifference)
        );
    }

    #[test]
    fn timed_sample_limit_reports_the_caller_configured_value() {
        let configured_steps = 1;
        let limit = StatisticalLimit::MaxSampleSteps {
            value: configured_steps,
        };

        assert_eq!(StatisticalLimits::default().value(limit), configured_steps);
        assert_eq!(limit.as_str(), "max_sample_steps");
        assert_eq!(limit.setting(), "statistical.max_sample_steps");
    }

    #[test]
    fn each_form_admits_exactly_its_methods() {
        let regenerative = StatisticalMethod::Regenerative { min_cycles: 1 };
        for (form, okamoto, sprt, clopper_pearson, regenerates) in [
            (ClaimForm::Probability, true, true, true, false),
            (ClaimForm::Quantile, true, true, true, false),
            (ClaimForm::MeanOfFraction, true, false, false, false),
            (ClaimForm::LongRunFraction, false, false, false, true),
        ] {
            assert_eq!(form.admits(StatisticalMethod::Okamoto), okamoto);
            assert_eq!(form.admits(StatisticalMethod::Sprt), sprt);
            assert_eq!(
                form.admits(StatisticalMethod::ClopperPearson),
                clopper_pearson
            );
            assert_eq!(form.admits(regenerative), regenerates);
        }
        assert_eq!(regenerative.coverage(), Coverage::Asymptotic);
        assert_eq!(StatisticalMethod::Sprt.coverage(), Coverage::FiniteSample);
        assert_eq!(
            StatisticalMethod::ClopperPearson.coverage(),
            Coverage::FiniteSample
        );
    }
}
