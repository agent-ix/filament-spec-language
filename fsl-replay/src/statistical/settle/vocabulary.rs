// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stored statistical records, request bounds and refusals shared with the
//! statistical engine; settlement rules stay in the parent module.

use filament_exact::ScalarLimits;
use filament_semantic_value::catalog::{CatalogCode, Category};
use fsl_eval::simulation::model::{ClauseOutcome, ExpansionLimits};
use fsl_eval::simulation::ExpansionStop;
use ix_trace_rs::implements;

use crate::proof_result::TerminalValue;
use crate::statistical::{ClaimForm, Decision, StatisticalMethod};

/// One EN-4 item's terminal record (FR-192).
#[derive(Debug)]
pub struct StatisticalRecord {
    /// The terminal value.
    pub value: TerminalValue,
    /// The one diagnostic a `failed` record carries: an internal failure's
    /// `runtime_invariant`/`established-invariant-broken`, or the stop's own
    /// cause for an expansion stop that names no limit.
    pub diagnostic: Option<CatalogCode>,
}

impl StatisticalRecord {
    /// The record's FSpec FR-409 `measured` decision; `None` for every
    /// record that is not `measured`.
    #[implements("FR-192-AC-1")]
    pub fn measured(&self) -> Option<Decision> {
        match self.value.native_value() {
            TerminalValue::Shared(_) => unreachable!("native_value resolves shared storage"),
            TerminalValue::Measured(verdict) => Some(verdict.decision),
            TerminalValue::Proved { .. }
            | TerminalValue::ProofView(_)
            | TerminalValue::Tested
            | TerminalValue::Refuted
            | TerminalValue::Declined { .. }
            | TerminalValue::Unsupported(_)
            | TerminalValue::Incomplete(_)
            | TerminalValue::IncompleteShared(_)
            | TerminalValue::Inconclusive(_)
            | TerminalValue::Failed
            | TerminalValue::SpillStorageFailed(_)
            | TerminalValue::ToolFailed(_) => None,
        }
    }

    /// The record's ADR-013 O-16 category.
    pub fn category(&self) -> Category {
        self.value.category()
    }
}

/// The FR-120 limits of a statistical request's subject: the configured
/// bound a `Stopped` by an expansion that names a limit takes as its value,
/// since the stop carries only its cause and limit.
#[derive(Clone, Copy, Debug)]
pub struct SubjectLimits<'a> {
    /// The per-expansion candidate bound.
    pub expansion: ExpansionLimits,
    /// The evaluation meter budget.
    pub meter: &'a ScalarLimits,
}

/// FR-192's `NotStatistical` row: the method does not decide the claim's
/// form, so the request is a negotiation `invalid-request` with no terminal
/// record (FSpec FR-408 Admission, FR-331).
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{method:?} does not decide a {form:?} claim")]
pub struct NotStatisticalRequest {
    /// The requested method.
    pub method: StatisticalMethod,
    /// The claim's form.
    pub form: ClaimForm,
}

impl NotStatisticalRequest {
    /// The negotiation diagnostic, `invalid_capability`/`not-statistical`.
    pub const fn diagnostic(&self) -> CatalogCode {
        CatalogCode::new("invalid_capability", "not-statistical")
    }
}

/// A refusal FR-192 settles with no terminal record.
#[derive(Debug, thiserror::Error)]
pub enum UnsettledRefusal {
    /// The original native resource failure has no statistical verdict row.
    #[error("native model construction stopped: {0:?}")]
    NativeConstruction(ExpansionStop),
    /// An original owned predicate stop has no statistical verdict row.
    #[error("predicate construction stopped: {0:?}")]
    PredicateRefused(ClauseOutcome),
    /// An original shared predicate stop has no statistical verdict row.
    #[error("shared predicate construction stopped: {0:?}")]
    PredicateShared(std::sync::Arc<ClauseOutcome>),
    /// FR-191's `Workers` refusal: invalid request input reported by EN-4's
    /// caller, not a terminal statistical outcome.
    #[error("statistical.workers must be greater than zero")]
    Workers,
    /// FR-192's `NotStatistical` row: a negotiation outcome.
    #[error(transparent)]
    NotStatistical(NotStatisticalRequest),
    /// The subject requires a bound (FR-101): a disposition, not an outcome
    /// (ADR-016 EX-8).
    #[error("the subject requires a bound")]
    RequiresBound,
    /// The subject did not admit (FR-120): FR-192's map has no row for it,
    /// so the refusal is the caller's to report as FR-106's admission
    /// failure.
    #[error("the subject did not admit")]
    Admission,
    /// A symmetry declaration of the request is malformed (FR-151): the
    /// request is invalid, so the refusal is the caller's to report.
    #[error("a symmetry declaration is malformed")]
    Symmetry,
}

impl UnsettledRefusal {
    /// Borrow the original physical request and available evaluation location.
    /// Non-allocation refusals have no allocation metadata.
    #[implements("FR-192-AC-7", "FSpec-FR-331-AC-74")]
    pub fn allocation(
        &self,
    ) -> Option<(
        usize,
        Option<&filament_semantic_value::location::ExpressionLocation>,
    )> {
        let outcome = match self {
            Self::NativeConstruction(stop) => {
                return stop.allocation_requested.map(|requested| (requested, None));
            }
            Self::PredicateRefused(outcome) => outcome,
            Self::PredicateShared(outcome) => outcome.as_ref(),
            Self::Workers
            | Self::NotStatistical(_)
            | Self::RequiresBound
            | Self::Admission
            | Self::Symmetry => return None,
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
