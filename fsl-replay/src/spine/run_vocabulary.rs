// SPDX-License-Identifier: AGPL-3.0-or-later
//! The clause-run vocabulary the spine stages, the request reader and the
//! native result name: data the clause runner fills.

use filament_exact::Identifier;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package::occurrence_source::UseSourceRefusal;

/// FR-115: the operation a `Frame` selection names, `M::T::op`: model
/// alias `M`, object type `T` and operation `op`, as FR-104 spells a
/// clause's operation. [`SourceCheckedGraph::resolve_operation`](fsl_semantics::check::SourceCheckedGraph::resolve_operation) resolves it once
/// against the compiled package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationName {
    /// The model alias `M`.
    pub model: Identifier,
    /// The object type `T`.
    pub object: Identifier,
    /// The operation `op`.
    pub operation: Identifier,
}

impl std::fmt::Display for OperationName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}::{}::{}",
            self.model.as_str(),
            self.object.as_str(),
            self.operation.as_str()
        )
    }
}

/// FR-109's disposition stage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClauseRunStage {
    /// Compile (S1 to S4).
    Compile,
    /// Name resolution.
    Select,
    /// FR-106 admission.
    Admit,
    /// S6a evaluation.
    Evaluate,
}

/// FR-641: the per-expansion candidate bound of a `model` trace that names
/// none.
pub const DEFAULT_MODEL_MAX_CANDIDATES: u64 = 1_000_000;

/// The authority label of a position that carries a record sample.
pub const SAMPLE_AUTHORITY: &str = "record-sample";

/// A mandatory source attribution unavailable beside an original result.
#[derive(Debug)]
pub struct PackageAtomAttributionFailure {
    /// The actual selected claim occurrence.
    pub selector: OccurrenceKey,
    /// The formula use that required attribution, when one was selected.
    pub atom: Option<usize>,
    /// The exact consuming slot supplied by the evaluator's caller.
    pub slot: Option<filament_contract_model::CheckedUseLocationSlot>,
    /// The helper's untouched typed reason.
    pub reason: UseSourceRefusal,
    /// The exact owning artifact row or member.
    pub pointer: String,
    /// The original budget denial, when the owning reader supplied one.
    pub budget_context: Option<fsl_foundation::diagnostic::BudgetDenial>,
    /// The original finite-window result, before any label was rendered.
    pub original_window: Option<Box<crate::PackageWindowEvaluation>>,
    /// The original condition refusal, before any locus was rendered.
    pub original_refusal: Option<super::CallOutcome>,
    /// The whole original evaluation when attribution itself refused.
    pub original_evaluation: Option<Box<filament_eval::Evaluation>>,
}

/// The model operation clause that failed during a `frame` run (FR-702).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationContractViolation {
    /// The operation's checked declaration key.
    pub operation: filament_checked::key::DeclarationKey,
    /// The operation's authored name.
    pub operation_name: String,
    /// Whether the failed clause is a `requires` or an `ensures`.
    pub kind: filament_semantic_value::location::OperationClauseKind,
    /// The failed clause's zero-based position in its list.
    pub position: usize,
    /// The kept clause's source artifact id, when its origin names one.
    pub artifact: Option<String>,
    /// The kept clause's source span, when its origin carries one.
    pub span: Option<fsl_foundation::source::LocatedSpan>,
    /// The FR-103 model-operation-clause origin.
    pub origin: filament_semantic_value::location::ExpressionOwner,
    /// The authored operation member, such as `Operation.post[0]`.
    pub member: fsl_semantics::model::refusal::MemberPath,
}

/// Trace-refusal reasons accepted by the evaluated-record form of the
/// native result reader. Admission records retain their generic fields.
pub(super) const TRACE_REFUSAL_REASONS: [&str; 4] = [
    "trace-kind-mismatch",
    "empty-finite-trace",
    "empty-lasso-loop",
    "ledger-without-progress",
];
