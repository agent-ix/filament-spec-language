// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade for the FR-650 plan search engine.

// Keep the analyzer's established public item surface. This crate-private
// helper feeds the analyzer item adapter's limit diagnostic.
pub(crate) use fsl_engine_plan::plan_search::accounting_limit;
pub use fsl_engine_plan::plan_search::{
    certificate, replay, Certificate, CertificateKind, CertificateOutcome, CertificateReport,
    CertificateRule, CheckedPackagePlanCertificateChecker, Direction, MonitorStep,
    ObjectiveEvaluation, ObjectiveKind, PlanBound, PlanCertificateChecker, PlanExplored, PlanFault,
    PlanLengths, PlanLimit, PlanOutcome, PlanResult, PlanRules, PlanScenario, PlanSearchError,
    PlanSearchLimits, PlanSearchRequest, PlanStatus, PlanStep, PlanStopCause, PlanView,
    ReportedPlan, RetainedPlanSemanticIncomplete, RuleStop, StepTotal, search,
};
