// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-805 and FR-800 to FR-804: adapt admitted command inputs to the
//! native plan search and return its typed result.

use filament_exact::ScalarLimits;
use fsl_eval::simulation::model::ModelSystem;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{CheckedSynthesis, TemporalClauseNode};
use ix_trace_rs::implements;

use crate::plan_search::{self, PlanLengths, PlanResult, PlanSearchError, PlanSearchLimits};
use crate::plan_source::{PlanSourceError, SourcePlan};

/// A failure while adapting a checked plan to the plan search.
#[derive(Debug, thiserror::Error)]
pub enum PlanAdapterError {
    /// The checked declaration or its rules could not be adapted.
    #[error(transparent)]
    Source(#[from] PlanSourceError),
    /// A checked plan expression faulted while search evaluated it.
    #[error("a checked plan expression faulted: {0}")]
    EvaluationFault(String),
    /// The search stopped without a settled plan result.
    #[error(transparent)]
    Search(#[from] PlanSearchError),
}

/// Inputs the command edge has admitted before asking for a plan search.
pub struct PlanAdapterInput<'a> {
    /// The checked package carrying the declaration.
    pub package: &'a CheckedPackage,
    /// The selected declaration.
    pub synthesis: &'a CheckedSynthesis,
    /// The admitted initial model and snapshots.
    pub system: &'a ModelSystem<'a>,
    /// Temporal policies selected by the request.
    pub policies: Vec<&'a TemporalClauseNode>,
    /// The plan length range.
    pub lengths: PlanLengths,
    /// Evaluation meter limits for source expressions.
    pub scalar_limits: ScalarLimits,
    /// Plan search limits from the request.
    pub search_limits: PlanSearchLimits,
    /// Cancellation and deadline signal for this run.
    pub cancel: &'a filament_exact::Cancel,
    /// Test-only search fault injection.
    pub fault: Option<&'a plan_search::PlanFault>,
}

/// The search result and the source rules the command renderer needs to
/// name each reported operation.
pub struct PlanAdapterOutput<'a> {
    /// The rules evaluated during search, retained for result rendering.
    pub rules: SourcePlan<'a>,
    /// The typed plan result.
    pub result: PlanResult,
}

/// Build the checked source rules and run native plan search.
#[implements("FSpec-FR-801", "FSpec-FR-804", "FR-1011-AC-1")]
pub fn search_plan(input: PlanAdapterInput<'_>) -> Result<PlanAdapterOutput<'_>, PlanAdapterError> {
    let PlanAdapterInput {
        package,
        synthesis,
        system,
        policies,
        lengths,
        scalar_limits,
        search_limits,
        cancel,
        fault,
    } = input;
    let mut rules = SourcePlan::new(package, synthesis, system, policies, scalar_limits)?;
    let result = plan_search::search(
        system,
        &mut rules,
        plan_search::PlanSearchRequest {
            lengths,
            limits: search_limits,
            cancel,
            fault,
        },
    );
    if let Some(fault) = rules.fault() {
        return Err(PlanAdapterError::EvaluationFault(fault.to_owned()));
    }
    Ok(PlanAdapterOutput {
        rules,
        result: result.map_err(PlanAdapterError::from)?,
    })
}
