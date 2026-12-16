// SPDX-License-Identifier: AGPL-3.0-or-later
//! Data passed between the planning engine and replay's independent checker.

use crate::certificate::subject::vocabulary::CheckedSubject;
use filament_checked::model::temporal::CheckedTemporalClauseNode as TemporalClauseNode;
use filament_contract_model::CheckedNodeId;
use filament_exact::{Cancel, CancelCause, NodeKey, Rational};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{plan_ledger::PlanLedger, ClauseOutcome, SharedClauseOutcome};
use fsl_eval::simulation::ExpansionStop;
use fsl_foundation::budget::Budget;
use fsl_package_base::CheckedPackage;
use fsl_package_read::BarePackage;
use fsl_semantics::check::CheckedSynthesis;

use crate::plan_certificate_transport::PlanCertificateTransport;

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
    /// An original package read or selected occurrence could not admit.
    PackageInput(Box<fsl_eval::simulation::model::PendingPackageForm>),
    /// An actual policy clause could not be selected or prepared.
    PackagePolicy(Box<fsl_eval::simulation::model::PendingClauseForm>),
    /// The original independent temporal refusal.
    Temporal(fsl_eval::temporal::TemporalRefusal),
    /// The original independent checked call or consuming-use preparation.
    NativeUse(fsl_eval::value::TemporalUseFailure),
    /// Original native numeric capacity/allocation failure, retained whole.
    NativeCopy(filament_exact::IdentityCopyError<std::convert::Infallible>),
    /// Original model-policy operation failure not reduced to cancellation.
    NativePolicy(fsl_eval::automaton::PolicyStateError),
    /// Original native timed predicate or move stop, retained whole.
    NativeTimed(fsl_eval::simulation::model::TimedStop),
    /// The original independent native clause binding refusal.
    Letters(fsl_eval::simulation::model::LettersRefusal),
    /// The original independent temporal settlement without a policy truth.
    TemporalOutcome(fsl_eval::temporal::TemporalOutcome),
    /// The original independent evaluator contract fault.
    Fault(filament_semantic_value::catalog::InternalFault),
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
    /// The original family cause retained in its native shared storage.
    SharedFamilySemanticIncomplete(
        std::sync::Arc<fsl_foundation::semantic_incomplete::SemanticIncomplete>,
    ),
    /// The original native clause outcome retaining its source authority.
    RetainedFamilySemanticIncomplete(SharedClauseOutcome),
}

/// All admitted inputs for one independent certificate check.
///
/// FR-1051-AC-4. Search cannot supply its evaluator to R-64.
///
/// ```compile_fail,E0609
/// use fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateCheckRequest;
/// use fsl_eval::simulation::model::ModelSystem;
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-4")]
/// fn inject<'a>(mut request: PlanCertificateCheckRequest<'a>, system: &'a ModelSystem<'a>) {
///     request.system = system;
/// }
/// ```
pub struct PlanCertificateCheckRequest<'a> {
    /// Checked package, model documents, universes and run limits for independent admission.
    pub subject: &'a CheckedSubject<'a>,
    /// The selected original declaration and original policy identities.
    pub selection: &'a PlanCertificateSelection<'a>,
    /// The active evaluation allowance, including the work spent in search.
    pub ledger: PlanLedger,
    /// The data-only certificate supplied as evidence to the checker.
    pub transport: PlanCertificateTransport,
    /// Search budget available to certificate re-derivation.
    pub budget: Budget,
    /// Cancellation handle for checker-owned evaluation.
    pub cancel: &'a Cancel,
    /// Reported objective value, or `None` when checking infeasibility.
    pub plan_value: Option<&'a Rational>,
}

/// Original declaration authority for the independent plan checker.
/// The checker resolves these identities in its own subject again.
pub enum PlanCertificateSelection<'a> {
    /// The source package's admitted declaration and claim occurrences.
    Source(SourcePlanSelection<'a>),
    /// The original strict package and selected structural declaration.
    Package {
        /// The declaring package associated with the incoming selection.
        package: &'a BarePackage<'a>,
        /// The native synthesis request id as it appears in that package.
        declaration: &'a CheckedNodeId,
        /// Native declarations and their actual claim occurrences, in order.
        policies: &'a [(&'a CheckedNodeId, OccurrenceKey)],
    },
}

/// The identities obtained from checked declarations of one source package.
pub struct SourcePlanSelection<'a> {
    package: &'a CheckedPackage,
    declaration: &'a NodeKey,
    policies: Vec<OccurrenceKey>,
}

impl<'a> SourcePlanSelection<'a> {
    /// Bind existing checked declarations to this actual package authority.
    /// Equal-looking declarations owned by another package do not bind.
    pub fn new(
        package: &'a CheckedPackage,
        synthesis: &CheckedSynthesis,
        policies: &[&TemporalClauseNode],
    ) -> Option<Self> {
        let declaration = package
            .checker_record()
            .syntheses()
            .iter()
            .zip(package.checker_record().synthesis_claims())
            .find_map(|(owned, claim)| std::ptr::eq(owned, synthesis).then(|| claim.node()))?;
        for policy in policies {
            if !package.checked().temporal_clauses().iter().any(|owned| std::ptr::eq(owned, *policy)) {
                return None;
            }
        }
        let policies = policies.iter().map(|node| crate::model_check::identity::node_occurrence(node)).collect();
        Some(Self { package, declaration, policies })
    }

    /// Source authority of the already bound identities.
    pub fn package(&self) -> &'a CheckedPackage {
        self.package
    }

    /// Identity of the declared synthesis in that authority.
    pub fn declaration(&self) -> &'a NodeKey {
        self.declaration
    }

    /// Actual source claim occurrences in the request's order.
    pub fn policies(&self) -> &[OccurrenceKey] {
        &self.policies
    }
}
