// SPDX-License-Identifier: AGPL-3.0-or-later
//! Data passed between the planning engine and replay's independent checker.

use filament_checked::model::temporal::CheckedTemporalClauseNode as TemporalClauseNode;
use filament_exact::{Cancel, CancelCause, Rational, ScalarLimits};
use fsl_eval::simulation::model::{ClauseOutcome, ExpansionLimits, SharedClauseOutcome};
use fsl_eval::simulation::ExpansionStop;
use fsl_foundation::budget::Budget;
use fsl_package::CheckedPackage;
use fsl_semantics::check::CheckedSynthesis;

use crate::plan_certificate_transport::PlanCertificateTransport;

/// Checked model binding evidence from which the checker constructs its own
/// model reader. This carries input documents and limits, never a producer
/// `ModelSystem` or a decision made by one.
pub struct PlanCertificateBinding<'a> {
    /// The admitted model package inputs.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// Model normalization limits selected for the checked run.
    pub normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
    /// The admitted observation documents.
    pub snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    /// Initial document references in the subject binding.
    pub initial: Vec<fsl_semantics::model::observation::DocumentRef>,
    /// Finite key sets for selected populations.
    pub universes: Vec<fsl_eval::simulation::model::PopulationUniverse>,
    /// Native expansion bound in force for the bound model input.
    pub expansion: ExpansionLimits,
    /// Observation admission limits.
    pub observation: fsl_semantics::model::observation::ObservationLimits,
    /// Package emission limit for model evaluation.
    pub emit: fsl_package_base::EmitLimits,
}

/// A rule the independent checker evaluates for each plan certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanCertificateRule {
    /// A re-derived step or closure record is absent or inconsistent.
    Closure,
    /// A potential does not decrease by at least the step cost.
    Descent,
    /// A goal entry does not satisfy the potential bound.
    Goal,
    /// The initial entry or potential does not match the checked model.
    Initial,
    /// A checked goal has an objective better than the reported plan.
    Improvement,
    /// A closure certificate reaches no goal when one is required.
    GoalFree,
}

/// The independent checker's verdict for a plan certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PlanCertificateOutcome {
    /// The checker independently verified the certificate.
    Accepted,
    /// The first failed rule and entry in the certificate.
    Rejected {
        /// The first rule the certificate failed.
        rule: PlanCertificateRule,
        /// The certificate entry where the rule failed.
        entry: usize,
    },
}

/// The native failures encountered while independently re-deriving a plan.
#[derive(Debug)]
pub enum PlanCertificateCheckFailure {
    /// The model system could not expand the requested native state.
    Expansion(ExpansionStop),
    /// A native clause failed during model transition derivation.
    NativeEvaluation(Box<ClauseOutcome>),
    /// A retained native clause failed during stochastic derivation.
    RetainedNativeEvaluation(SharedClauseOutcome),
    /// The checked package could not be read by the checker.
    CheckerInput(String),
}

/// A stopped certificate check, kept independent of engine result payloads.
#[derive(Debug)]
pub enum PlanCertificateCheckStop {
    /// Native model evaluation failed.
    NativeFailure(Box<PlanCertificateCheckFailure>),
    /// A named counter reached its bound.
    LimitReached {
        /// The counter name.
        limit: &'static str,
        /// The active bound.
        value: u64,
        /// The setting name for the bound.
        setting: String,
    },
    /// A caller or request deadline cancelled checking.
    Cancelled(CancelCause),
    /// A contract clause was undefined at this state.
    ContractUndefined {
        /// The clause name.
        clause: String,
        /// The canonical model state.
        state: Vec<u8>,
    },
    /// An invariant was undetermined at this state.
    InvariantUndetermined {
        /// The invariant name.
        invariant: String,
        /// The canonical model state.
        state: Vec<u8>,
    },
    /// A semantic family could not complete the requested evaluation.
    FamilySemanticIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The original native clause outcome retaining its source authority.
    RetainedFamilySemanticIncomplete(SharedClauseOutcome),
}

/// All admitted inputs for one independent certificate check.
pub struct PlanCertificateCheckRequest<'a> {
    /// The checked model package whose plan is being verified.
    pub package: &'a CheckedPackage,
    /// The checked synthesis declaration whose certificate is being verified.
    pub synthesis: &'a CheckedSynthesis,
    /// Evidence and limits needed to construct the checker's own model reader.
    pub binding: &'a PlanCertificateBinding<'a>,
    /// The checked policy clauses, in the request's order.
    pub policies: Vec<&'a TemporalClauseNode>,
    /// Scalar limits selected for checker-owned model evaluation.
    pub scalar_limits: ScalarLimits,
    /// The data-only certificate supplied as evidence to the checker.
    pub transport: PlanCertificateTransport,
    /// Search budget available to certificate re-derivation.
    pub budget: Budget,
    /// Cancellation handle for checker-owned evaluation.
    pub cancel: &'a Cancel,
    /// Reported objective value, or `None` when checking infeasibility.
    pub plan_value: Option<&'a Rational>,
}
