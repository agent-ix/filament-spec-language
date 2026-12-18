// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-derived evaluator requirements for explicit-state routes.

use filament_semantic_value::catalog::InternalFault;
use fsl_engine_kernel::execution_plan::ModelEvaluationRequirement;
use fsl_engine_kernel::execution_plan::{
    select_model_evaluators, ExecutionBackendChoice, ExecutionPlan, ExplorationMode,
    PlanExecutionContext, PlanPreflight, PlanSelectionFailure, PlanSelectionRefusal,
    PlannedRunOutcome, WorkerCohort, WorkerPlanRefusal, WorkerPlanStop,
};
use fsl_eval::execution::EntrySelection;
use fsl_eval::execution::PrepareFailure;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::ModelEvaluatorBinding;
use fsl_eval::simulation::model::{ModelEvaluationSource, ModelTerminalDeclaration, TerminalWhen};
use fsl_foundation::QualifiedName;
use ix_trace_rs::implements;
use std::num::NonZeroUsize;

/// Build the checked roots needed by one model subject and its route request.
///
/// Every state clause retained by this subject can be reached by its model
/// transition or invariant work. `route_entries` adds only roots selected by
/// the producer request, such as temporal atoms or protocol event reads; the
/// backend prepares each root's transitive calls.
pub fn model_evaluation_requirement_for_subject<'a>(
    subject: &ModelSubject<'a>,
    route_entries: impl IntoIterator<Item = EntrySelection>,
) -> Result<ModelEvaluationRequirement<'a>, InternalFault> {
    let simulation = &subject.simulation;
    let source = if let Some(package) = simulation.source_package() {
        ModelEvaluationSource::Checked(package)
    } else if let Some(owner) = simulation.input.package_owner() {
        ModelEvaluationSource::Bare(owner.package())
    } else {
        return Err(InternalFault::new(
            "execution-plan",
            "model-evaluation-source-is-authenticated",
        ));
    };

    let mut entries = Vec::new();
    for clause in &simulation.input.state_clauses {
        let name = QualifiedName::unqualified(clause.name.clone()).map_err(|_| {
            InternalFault::new("execution-plan", "model-state-clause-name-is-qualified")
        })?;
        let entry = EntrySelection::clause(name);
        if !entries.contains(&entry) {
            entries.push(entry);
        }
    }
    // Terminal classification reads its predicate only when no transition
    // is enabled, so a reachable `terminal when` is a prepared entry too.
    if let Ok(terminals) = &simulation.input.terminals {
        for terminal in terminals {
            let ModelTerminalDeclaration::When(predicate) = terminal.declaration else {
                continue;
            };
            let root = match (predicate, simulation.source_package()) {
                (TerminalWhen::Source(predicate), Some(package)) => {
                    package.checked().node_key(predicate.body()).cloned()
                }
                _ => None,
            };
            let entry = EntrySelection::expression(root);
            if !entries.contains(&entry) {
                entries.push(entry);
            }
        }
    }
    for entry in route_entries {
        if !entries.contains(&entry) {
            entries.push(entry);
        }
    }

    Ok(ModelEvaluationRequirement::new(source, entries))
}

/// Select an EN-1 plan, prepare every worker's complete route requirements,
/// then run one coordinated route across the worker cohort.
///
/// Each worker receives only its own prepared bindings. `run` must draw
/// partitioned work from one shared queue and return a partial result; the
/// route's canonical coordinator merges those partials before the cohort
/// returns. No worker starts route work until all workers are ready.
#[implements(
    "FR-1054-AC-2",
    "FR-1054-AC-3",
    "FR-126-AC-33",
    "FR-126-AC-34",
    "FR-126-AC-35"
)]
pub fn with_model_execution_workers<'a, Output: Send, Failure: Send>(
    context: PlanExecutionContext<'a, ExecutionBackendChoice>,
    requirements: &[ModelEvaluationRequirement<'a>],
    workers: NonZeroUsize,
    run: impl Fn(
            ExecutionPlan<ExecutionBackendChoice>,
            usize,
            Vec<Option<ModelEvaluatorBinding<'a>>>,
        ) -> Result<Output, Failure>
        + Sync,
) -> Result<
    PlannedRunOutcome<
        'a,
        ExecutionBackendChoice,
        WorkerCohort<Output, Failure>,
        WorkerPlanRefusal<PlanSelectionRefusal>,
    >,
    PlanSelectionFailure<
        ExecutionBackendChoice,
        WorkerPlanRefusal<PlanSelectionRefusal>,
        WorkerPlanStop<PrepareFailure>,
    >,
> {
    let selected = select_model_evaluators(
        context,
        requirements,
        workers,
        |backend| backend,
        |plan: ExecutionPlan<ExecutionBackendChoice>| match plan.exploration {
            Some(ExplorationMode::Standard) => PlanPreflight::Ready(()),
            Some(mode) => {
                PlanPreflight::EligibleRefusal(PlanSelectionRefusal::UnsupportedExploration(mode))
            }
            None => PlanPreflight::EligibleRefusal(PlanSelectionRefusal::MissingExplorationMode),
        },
        run,
    )?;
    let (record, cohort) = selected.into_record_and_prepared();
    Ok(record.with_outcome(cohort))
}
