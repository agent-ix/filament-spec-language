// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact-product construction outcomes produced before certificate checking.

use filament_exact::{CancelCause, Rational};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::{ClauseOutcome, RegionCause};
use fsl_eval::simulation::ExpansionStop;
use ix_trace_rs::implements;
use std::sync::Arc;

use crate::model_check::limits::ModelCheckLimit;
use crate::product_action::ProbabilityProductKey;
use crate::proof_result::certificate_refusals::ExactProbabilityGraphError;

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
    pub(crate) backend_transition: Option<crate::ReferenceOutput>,
}

impl ExactProbBuildRecord {
    /// Retain the backend spelling prepared before the original runtime ended.
    #[must_use]
    pub fn with_backend_transition(mut self, transition: crate::ReferenceOutput) -> Self {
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
