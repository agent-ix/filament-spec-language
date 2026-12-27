// SPDX-License-Identifier: AGPL-3.0-or-later
//! A statistical run's stops, outcome and refusals (ADR-039 rank 0).

use filament_exact::{CancelCause, Integer};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::simulation::model::{ClauseOutcome, NotMarkov};
use fsl_eval::simulation::{ExpansionFailure, RequiresBound};
use fsl_semantics::model::observation::AdmissionFailure;

use crate::probability_certificate::document::vocabulary::ProbabilityDocumentError;
use crate::proof_result::SymmetryRefusal;
use crate::result::terminal_data::IdleTailUndecided;
use crate::statistical::claim::{ClaimForm, StatisticalMethod};
use crate::statistical::verdict::{StatisticalBasis, StatisticalProvenance, StatisticalVerdict};

/// Why a run stopped before its method completed (FR-191; ADR-024 SV-4).
/// A stopped run carries no decision.
#[derive(Debug)]
pub enum StatisticalStop {
    /// A reading over a dense idle tail is not decided over every
    /// completion (FR-254 "Undecided completions").
    IdleTailUndecided(IdleTailUndecided),
    /// A test would exceed a budget: the budget and the value it was set
    /// to, plus the attempted amount and its unit.
    Stopped(fsl_foundation::stop_record::StopRecord),
    /// A sample's expansion stopped (ADR-024 ST-10), for example on the
    /// clause meter.
    Expansion(ExpansionFailure),
    /// A semantic family stopped independently of the meter.
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The original shared semantic-family stop, retained without copying its cause.
    FamilyIncompleteShared(fsl_foundation::semantic_incomplete::SharedSemanticIncomplete),
}

/// Why a run is unsupported once sampling began (FR-189).
#[derive(Debug, Eq, PartialEq)]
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
    /// Missing or out-of-range request count for an interpreter audit.
    #[error(transparent)]
    AuditCount(AuditSampleCount),
    /// A backend selected a statistical method with no qualified audit route.
    #[error("interpreter auditing does not support {0:?} on the selected backend")]
    AuditMethod(StatisticalMethod),
    /// The interpreter recheck disagreed with the selected backend.
    #[error(transparent)]
    AuditFault(Box<AuditFault>),
    /// The original native model constructor stopped before a value existed.
    #[error("native model construction stopped: {0:?}")]
    NativeConstruction(fsl_eval::simulation::ExpansionFailure),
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

/// FR-1055's invalid `statistical.audit_samples` setting.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error(
    "invalid statistical.audit_samples: {requested:?} requested, {available:?} samples available"
)]
pub struct AuditSampleCount {
    /// The explicit count the caller supplied.
    pub requested: Option<u64>,
    /// The count of eligible samples when the engine has established it.
    pub available: Option<u64>,
}

/// The FR-188 coordinates of a logically merged sample audited by FR-1055.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AuditSample {
    /// The request's original seed.
    pub seed: u64,
    /// The index of the test within the request.
    pub test: u32,
    /// The sample's interleaved trace index.
    pub trace: u64,
}

/// The differing evaluation of one committed sample.
#[derive(Debug, thiserror::Error)]
#[error(
    "statistical interpreter audit disagreed for seed {}, test {}, sample {}",
    .sample.seed,
    .sample.test,
    .sample.trace
)]
pub struct AuditFault {
    /// The rechecked sample's coordinates.
    pub sample: AuditSample,
    /// The two evaluations of the same checked entry and inputs.
    pub difference: AuditDifference,
}

/// Raw evaluations retained when the interpreter and primary backend disagree.
#[derive(Debug)]
pub struct AuditDifference {
    /// The original selected-backend evaluation.
    pub primary: Result<filament_eval::Evaluation, filament_eval::CallFailure>,
    /// The evaluation on the same recorded inputs through the interpreter.
    pub interpreter: Result<filament_eval::Evaluation, filament_eval::CallFailure>,
}
