// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade for the FR-650 plan search engine.

pub use fsl_engine_plan::plan_search::{
    certificate, replay, Certificate, CertificateOutcome, CertificateReport, CertificateRule,
    CheckedPackagePlanCertificateChecker, Direction, MonitorStep, ObjectiveEvaluation,
    ObjectiveKind, PlanBound, PlanCertificateChecker, PlanExplored, PlanFault, PlanLengths,
    PlanLimit, PlanOutcome, PlanResult, PlanScenario, PlanSearchError, PlanSearchLimits,
    PlanSearchRequest, PlanStatus, PlanStopCause, ReportedPlan, StepTotal,
};

use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::plan_certificate::{
    CheckedPlanReader, PlanStep, RetainedPlanSemanticIncomplete, RuleStop,
};

/// Search with the original native reader and caller-selected checker under
/// the route's evaluation context. The checked reader and request remain
/// borrowed for this call only.
pub fn search<'a, T, C>(
    system: &ModelSystem<'a>,
    rules: &mut CheckedPlanReader<'a, T>,
    checker: &mut C,
    request: PlanSearchRequest<'_>,
    exec: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>, PlanSearchError<RuleStop>>
where
    T: fsl_eval::value::PlanTerms<'a>,
    C: PlanCertificateChecker<RuleStop, RetainedPlanSemanticIncomplete>,
{
    fsl_engine_plan::plan_search::search(
        system,
        rules,
        &crate::plan_source::NativePlanOperations,
        checker,
        request,
        exec,
    )
}
