// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact-product construction outcomes produced before certificate checking.

use filament_exact::{CancelCause, ObjectReference, Rational, Value as SemanticValue};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{ClauseOutcome, ModelSimState, RegionCause, ScheduledIdentity};
use fsl_eval::simulation::ExpansionStop;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package_base::ObligationIdentity;
use ix_trace_rs::implements;
use std::sync::Arc;

use crate::model_check::counterexample::UndefinedEvaluation;
use crate::model_check::limits::ModelCheckLimit;
use crate::product_action::{ProbabilityProductKey, ProductAction};
use crate::proof_result::certificate_refusals::ExactProbabilityGraphError;
use crate::proof_result::claim_forms::ProbabilisticSchedulerChoice;
use crate::proof_result::{TerminalRecord, TerminalValue};

/// Preserve the producer's error boundary without calling checker-monitor code.
impl From<fsl_eval::automaton::QualifiedBoundedError> for ProbabilityWitnessError {
    #[implements("FR-203-AC-33", "FR-202-AC-16")]
    fn from(error: fsl_eval::automaton::QualifiedBoundedError) -> Self {
        use fsl_eval::automaton::{AutomatonError, QualifiedBoundedError};
        match error {
            QualifiedBoundedError::Translation(_) => {
                ExactProbabilityGraphError::UnsupportedClaimForm.into()
            }
            QualifiedBoundedError::Automaton(AutomatonError::StateLimit { limit }) => Self::Limit {
                limit: ModelCheckLimit::ExactProbMaxAutomatonStates,
                value: limit,
            },
            QualifiedBoundedError::Automaton(AutomatonError::Cancelled(cause)) => {
                ExactProbabilityGraphError::Cancelled(cause).into()
            }
            QualifiedBoundedError::Automaton(_) | QualifiedBoundedError::Key(_) => {
                ExactProbabilityGraphError::ExpansionRefused.into()
            }
        }
    }
}

/// The build result's settlement-relevant cause.
#[derive(Debug)]
pub enum ExactProbBuildIssue {
    /// An exact-product budget stopped exploration.
    Limit {
        /// The request limit reached.
        limit: ModelCheckLimit,
        /// The configured value.
        value: u64,
    },
    /// A subject-owned extent check reached a resource bound before the
    /// product build could begin.
    ResourceExhausted,
    /// The request was cancelled.
    Cancelled(CancelCause),
    /// Dyadic refinement reached its maximum precision with this interval
    /// still containing the threshold.
    PrecisionBudget {
        /// Lower endpoint.
        lower: Rational,
        /// Upper endpoint.
        upper: Rational,
    },
    /// The workload does not define a Markov chain.
    NotMarkov(Box<fsl_eval::simulation::model::NotMarkov>),
    /// A product successor's contract was undecided.
    UndecidedSuccessor,
    /// State expansion failed or reached a subject-owned limit.
    Expansion(ExpansionStop),
    /// A claim predicate was refused or incomplete.
    Predicate(ClauseOutcome),
    /// A claim predicate's original shared outcome, retained without copying it.
    PredicateShared(Arc<ClauseOutcome>),
    /// An internal product invariant, automaton translation, or evaluator
    /// invariant failed.
    BrokenInvariant,
    /// A refusal carrying its own catalog diagnostic.
    Failed(CatalogCode),
    /// A timed-product form the digital engine recognizes but does not admit.
    Unsupported(crate::proof_result::UnavailabilityCause),
    /// A timed claim that needs a region process that is not built (ADR-038
    /// RL-3).
    RegionNotBuilt(RegionCause),
}

impl ExactProbBuildIssue {
    /// Borrow the physical request and its original predicate location.
    #[implements("FSpec-FR-331-AC-74")]
    pub fn allocation(
        &self,
    ) -> Option<(
        usize,
        Option<&filament_semantic_value::location::ExpressionLocation>,
    )> {
        let outcome = match self {
            Self::Predicate(outcome) => outcome,
            Self::PredicateShared(outcome) => outcome.as_ref(),
            Self::Expansion(stop) => {
                return stop.allocation_requested.map(|requested| (requested, None))
            }
            _ => return None,
        };
        match outcome {
            ClauseOutcome::Allocation {
                requested,
                location,
            } => Some((*requested, location.as_ref())),
            _ => None,
        }
    }
}

/// One exact-product build issue retained for replay-side settlement.
#[derive(Debug)]
pub struct ExactProbBuildRecord {
    pub(crate) value: crate::proof_result::TerminalValue,
    pub(crate) diagnostic: Option<CatalogCode>,
    pub(crate) region: Option<RegionCause>,
    pub(crate) backend_transition: Option<crate::reference_codec::ReferenceOutput>,
}

impl ExactProbBuildRecord {
    /// Retain the backend spelling prepared before the original runtime ended.
    #[must_use]
    pub fn with_backend_transition(
        mut self,
        transition: crate::reference_codec::ReferenceOutput,
    ) -> Self {
        self.backend_transition = Some(transition);
        self
    }

    /// Why the claim leaves digital clocks, when the run stopped because the
    /// region process it needs is not built.
    pub fn region_cause(&self) -> Option<RegionCause> {
        self.region
    }

    /// The FR-331 result kind this stop settles.
    #[implements("FSpec-FR-331-AC-74", "FR-203-AC-2")]
    pub fn value(&self) -> &crate::proof_result::TerminalValue {
        &self.value
    }

    /// Its one diagnostic, when this is a failed result.
    pub fn diagnostic(&self) -> Option<CatalogCode> {
        self.diagnostic
    }

    /// Build this non-refuted EN-5 result's terminal record.
    #[implements("FSpec-FR-331-AC-74", "FR-203-AC-2")]
    pub fn into_terminal(self, request_index: RequestIndex, backend: BackendId) -> TerminalRecord {
        let record = match (self.value, self.diagnostic) {
            (TerminalValue::Incomplete(cause), None) => {
                TerminalRecord::incomplete(request_index, backend, cause)
            }
            (TerminalValue::Inconclusive(cause), None) => {
                TerminalRecord::inconclusive(request_index, backend, cause)
            }
            (TerminalValue::Unsupported(cause), None) => {
                TerminalRecord::unsupported(request_index, backend, cause)
            }
            (TerminalValue::Failed, Some(diagnostic)) => {
                TerminalRecord::failed_with(request_index, backend, diagnostic)
            }
            _ => unreachable!("an exact build issue has a non-refuted terminal value"),
        };
        match self.backend_transition {
            Some(transition) => record.with_backend_transition(transition),
            None => record,
        }
    }
}

/// An exact certificate rejection and the first canonical state at fault.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProbabilityCertificateRejection {
    /// The failed FR-201 condition.
    pub rule: ProbabilityCertificateRule,
    /// The state or member at which it failed.
    pub at: ProbabilityCertificateLocus,
}

/// The exact-certificate rejection rules implemented by this checker core.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilityCertificateRule {
    /// A certificate value does not equal the recomputed Bellman value.
    InequalityFails,
    /// A structurally valid certificate's initial value misses the claim bound.
    ThresholdMissed,
    /// A certificate omits, duplicates, or adds a state value.
    Malformed,
    /// A positive non-target state has no required progress rank.
    RankMissing,
    /// A rank fails its profile's progress or exact-height/debt condition.
    RankBroken,
}

/// The checked component of a conditional probability certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilityCertificatePart {
    /// The satisfied-and-activated numerator.
    Numerator,
    /// The activation denominator.
    Denominator,
    /// The original active-history long-run envelope.
    Post,
    /// The proper conditional reset optimum.
    Reset,
}
impl ProbabilityCertificatePart {
    /// Canonical published part spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Numerator => "numerator",
            Self::Denominator => "denominator",
            Self::Post => "post",
            Self::Reset => "reset",
        }
    }
}

/// The locus of an exact-certificate rejection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProbabilityCertificateLocus {
    /// A full probabilistic product state key.
    ProductState(ProbabilityProductKey),
    /// A full state key and its failing conditional-certificate component.
    ProductPart {
        /// Complete probabilistic product key.
        key: ProbabilityProductKey,
        /// The independently checked part.
        part: ProbabilityCertificatePart,
    },
    /// A malformed certificate member.
    Member(&'static str),
}

/// A replay could not complete; none of these outcomes contains a token.
#[derive(Debug)]
pub enum ProbabilityWitnessError {
    /// Independent original-subject admission retained its native cause.
    Subject(Box<fsl_semantics::model::observation::AdmissionFailure>),
    /// A subject expansion stopped with its original accounting or failure cause.
    Build(Box<ExactProbBuildIssue>),
    /// Model admission, graph enumeration, unsupported shape or cancellation.
    Graph(ExactProbabilityGraphError),
    /// The witness names an invalid semantic choice, state or claim binding.
    Refused,
    /// The independent subsystem checker rejected a certificate condition.
    CertificateRejected(ProbabilityCertificateRejection),
    /// A witness storage or arithmetic budget stopped replay.
    Limit {
        /// The exhausted caller limit.
        limit: ModelCheckLimit,
        /// Its configured bound.
        value: u64,
    },
}

impl From<fsl_eval::simulation::ExpansionStop> for ProbabilityWitnessError {
    fn from(stop: fsl_eval::simulation::ExpansionStop) -> Self {
        Self::Build(Box::new(ExactProbBuildIssue::Expansion(stop)))
    }
}

impl From<ExactProbabilityGraphError> for ProbabilityWitnessError {
    fn from(value: ExactProbabilityGraphError) -> Self {
        Self::Graph(value)
    }
}

/// The exact rational value certified for one probabilistic product state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExactProbabilityValue {
    /// The complete canonical product-state key.
    pub state: ProbabilityProductKey,
    /// The exact value at that state.
    pub value: Rational,
}

/// An exact-value certificate's state values (FR-201).
///
/// This certificate form does not itself establish graph completeness. The
/// replay facade must re-enumerate the subject and pass that checker-owned
/// graph to the independent checker before accepting the certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExactProbabilityCertificate {
    /// One value for every state in the checker-owned graph, in key order.
    pub values: Vec<ExactProbabilityValue>,
}

/// A semantic operation, draw and resulting state in a finite witness.
#[derive(Clone, Debug)]
pub struct ProbabilityWitnessStep {
    /// The complete FR-202 choice, including digital delay and idle-tail
    /// actions. Identity choices carry the semantic operation below.
    pub choice: ProductAction,
    /// The scheduled operation, receiver and non-random arguments, when this
    /// step is an identity choice.
    pub action: Option<ScheduledIdentity>,
    /// The actual resolved transition, including its random arguments, when
    /// this step is an identity choice.
    pub transition: Option<ModelTransition>,
    /// The random argument vector in declaration order, when this step is an
    /// identity choice.
    pub draw: Option<Vec<SemanticValue>>,
    /// The actual post-state.
    pub post: ModelSimState,
    /// The complete canonical post-product key.
    pub post_key: ProbabilityProductKey,
    /// The complete post-state key selected by the scheduler after a draw
    /// with multiple successors. The checker uses this key to validate the
    /// selected resolution independently of the model-state payload.
    pub resolved: Option<ProbabilityProductKey>,
    /// Exact time elapsed in the subject's declared time unit. Delay actions
    /// carry their positive duration; non-delay actions carry zero.
    pub elapsed: Rational,
}

/// One finite path from the witness's initial state.
#[derive(Clone, Debug)]
pub struct ProbabilityWitnessPath {
    /// The semantic steps in execution order.
    pub steps: Vec<ProbabilityWitnessStep>,
}

/// A bounded, canonical subsystem certificate carried as unchecked evidence.
#[derive(Clone, Debug)]
pub struct ProbabilitySubsystemCertificate {
    bytes: Box<[u8]>,
}

impl ProbabilitySubsystemCertificate {
    /// Wrap the canonical bytes a `from_*` constructor admitted or wrote.
    pub(crate) fn from_canonical_bytes(bytes: Box<[u8]>) -> Self {
        Self { bytes }
    }

    /// Canonical certificate bytes, independently checked again by native replay.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// Typed path-set evidence for one exact checked claim and binding.
#[derive(Clone, Debug)]
pub struct ProbabilisticCounterexample {
    /// The checked claim occurrence, including its owning package identity.
    pub item: ObligationIdentity,
    /// The claim's object binding, absent for an unbound claim.
    pub binding: Option<ObjectReference>,
    /// The `on each` instance the evidence refutes, absent for any other claim.
    pub instance: Option<ObjectReference>,
    /// Actual initial state content.
    pub initial: ModelSimState,
    /// Complete initial product key.
    pub initial_key: ProbabilityProductKey,
    /// Ordered deterministic or randomized scheduler entries in full-key order.
    pub scheduler: Vec<(ProbabilityProductKey, ProbabilisticSchedulerChoice)>,
    /// Prefix-free finite paths.
    pub paths: Vec<ProbabilityWitnessPath>,
    /// A mean, long-run, expected-reward or event-avoidance subsystem
    /// certificate; mutually exclusive with paths.
    pub subsystem: Option<Box<ProbabilitySubsystemCertificate>>,
}

/// Untrusted path and the exact pre-read location it claims is undefined.
#[derive(Clone, Debug)]
pub struct ProbabilityUndefinedWitness {
    /// Exactly one positive-probability path, with its scheduler and binding.
    pub path: ProbabilisticCounterexample,
    /// First undefined evaluation, including predicate locus and position.
    pub evaluation: UndefinedEvaluation,
    /// Complete product key before the failing observation advances control.
    pub product_state: ProbabilityProductKey,
}
