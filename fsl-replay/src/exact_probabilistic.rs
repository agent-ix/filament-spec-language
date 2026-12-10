// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact-product construction outcomes produced before certificate checking.

use filament_exact::{CancelCause, Rational};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::{ClauseOutcome, RegionCause};
use fsl_eval::simulation::ExpansionStop;
use ix_trace_rs::implements;
use std::sync::Arc;

use crate::model_check::limits::ModelCheckLimit;

/// Preserve the producer's error boundary without calling checker-monitor code.
impl From<fsl_eval::automaton::QualifiedBoundedError> for crate::ProbabilityWitnessError {
    #[implements("FR-203-AC-33", "FR-202-AC-16")]
    fn from(error: fsl_eval::automaton::QualifiedBoundedError) -> Self {
        use fsl_eval::automaton::{AutomatonError, QualifiedBoundedError};
        match error {
            QualifiedBoundedError::Translation(_) => {
                crate::ExactProbabilityGraphError::UnsupportedClaimForm.into()
            }
            QualifiedBoundedError::Automaton(AutomatonError::StateLimit { limit }) => Self::Limit {
                limit: ModelCheckLimit::ExactProbMaxAutomatonStates,
                value: limit,
            },
            QualifiedBoundedError::Automaton(AutomatonError::Cancelled(cause)) => {
                crate::ExactProbabilityGraphError::Cancelled(cause).into()
            }
            QualifiedBoundedError::Automaton(_) | QualifiedBoundedError::Key(_) => {
                crate::ExactProbabilityGraphError::ExpansionRefused.into()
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
