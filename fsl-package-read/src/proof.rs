// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reader-owned proof selections and authenticated local protocol targets.

use filament_contract_model::{
    CapabilityKind, CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole, CheckedPackageV2,
    CheckedSemanticNodeV2, CheckedTerm, FunctionForm, ProtocolForm, RequirementItemRow,
    ScalarTypeForm,
};
use filament_exact::{Bounds, Stop, StorageBudget};
use fsl_proof_ir::rule::RuleKind;
use ix_trace_rs::implements;

pub use fsl_proof_ir::term::{
    checked_operation, CheckedOperation, InvariantProofMember, InvariantProofMembers, Occurrence,
};
use fsl_proof_ir::term::{invariant_members, DiagnosticCode, ProofRefusal};

mod member;
mod protocol_targets;
mod source_invariant;
mod target;
pub use member::{CheckedDeclarations, CheckedProofMember};
pub use protocol_targets::{ProtocolCall, ProtocolVisit};
pub use source_invariant::{
    BareInvariantMembers, BareInvariantOperation, MissingOperationResult, ReadOperationResult,
    SourceInvariantSelection,
};
pub use target::{CheckedInvocation, ProofSubject, ProofTarget};

/// The authenticated checked subject of a proof. The request owner lends
/// the request position and limits in its dispatch.
#[derive(Debug)]
pub struct ProofJob<'a> {
    original: Occurrence<'a>,
    source: ProofSource<'a>,
    function_value_validity: bool,
}

/// The checked requirement or generated body that supplies the proof's terms.
#[derive(Clone, Copy, Debug)]
pub enum ProofSource<'a> {
    /// A checked package requirement in its original requirement table.
    Requirement(&'a RequirementItemRow),
    /// The function whose retained Boolean body carries the original clause.
    Function(&'a CheckedSemanticNodeV2),
}

impl<'a> ProofJob<'a> {
    pub(super) fn selected_function_rule(&self) -> Option<RuleKind> {
        match self.source {
            ProofSource::Function(_) => Some(if self.function_value_validity {
                RuleKind::Value
            } else {
                RuleKind::Function
            }),
            ProofSource::Requirement(_) => None,
        }
    }

    /// Borrow the selected requirement only after it joins the exact original
    /// package occurrence and requested capability.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn select(
        package: &'a CheckedPackageV2,
        original: Occurrence<'a>,
        row: usize,
        capability: CapabilityKind,
        bounds: &Bounds,
    ) -> Result<Self, ProofSelectionRefusal> {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        if !core::ptr::eq(package, original.package()) {
            return Err(ProofSelectionRefusal::ForeignPackage);
        }
        let requirement = package
            .requirement_items()
            .get(row)
            .filter(|row| row.kind == capability)
            .filter(|row| &row.occurrence == original.site())
            .ok_or(ProofSelectionRefusal::WrongRequirement)?;
        let same_node = package
            .structural_key(&requirement.claim)
            .zip(package.structural_key(original.node()))
            .is_some_and(|(left, right)| core::ptr::eq(left, right));
        if !same_node {
            return Err(ProofSelectionRefusal::WrongRequirement);
        }
        Ok(Self {
            original,
            source: ProofSource::Requirement(requirement),
            function_value_validity: false,
        })
    }

    /// Join the checked Boolean function clause to the function whose
    /// admitted body supplies it.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn for_function(
        original: Occurrence<'a>,
        function: &crate::ValueFunction,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ProofSelectionRefusal> {
        Self::admit_function(original, function, false, bounds, storage)
    }

    fn admit_function(
        original: Occurrence<'a>,
        function: &crate::ValueFunction,
        function_value_validity: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ProofSelectionRefusal> {
        use crate::AnalysisView as _;
        let package = original.package();
        let declaration = local_node(package, &function.node, bounds)?
            .ok_or(ProofSelectionRefusal::WrongRequirement)?;
        let name = declaration
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.qualified_name.last());
        if !matches!(
            package.node_kind(&declaration.node_id),
            Some(CheckedNodeKind::Function(
                FunctionForm::PureFunction | FunctionForm::Predicate
            ))
        ) || name.is_none_or(|name| name.as_ref() != function.name)
            || function.declaration.role != CheckedOccurrenceRole::Declaration
            || Occurrence::from_checked(package, &function.node, &function.declaration).is_none()
        {
            return Err(ProofSelectionRefusal::WrongRequirement);
        }
        if function_value_validity
            && package.node_kind(&declaration.semantic_type)
                != Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Boolean))
        {
            return Err(ProofSelectionRefusal::WrongRequirement);
        }
        let bare = crate::BarePackage::new(package);
        let body = bare
            .value_function_clause(function, bounds, storage)
            .map_err(ProofSelectionRefusal::Stopped)?
            .ok_or(ProofSelectionRefusal::WrongRequirement)?;
        let original_node = bare
            .node_key(original.node(), bounds, storage)
            .map_err(ProofSelectionRefusal::Stopped)?
            .ok_or(ProofSelectionRefusal::WrongRequirement)?;
        let same_site = |occurrence: &filament_semantic_value::provenance::OccurrenceKey| {
            occurrence.origin().role().as_str() == original.site().role.as_wire()
                && occurrence.origin().ordinal() == original.site().ordinal
        };
        let selected_site = if function_value_validity {
            body.named_value_occurrence(bounds)
                .map_err(ProofSelectionRefusal::Stopped)?
                .is_some_and(same_site)
        } else {
            body.occurrences.iter().any(same_site)
        };
        if body.node != original_node || !selected_site {
            return Err(ProofSelectionRefusal::WrongRequirement);
        }
        if package.node_kind(original.node())
            == Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolReference))
        {
            if !protocol_targets::is_exact_body_carrier(original, declaration, bounds, storage)? {
                return Err(ProofSelectionRefusal::WrongProtocolOccurrence);
            }
        } else if !matches!(
            original.site().role,
            CheckedOccurrenceRole::Claim | CheckedOccurrenceRole::Declaration
        ) {
            return Err(ProofSelectionRefusal::WrongRequirement);
        }
        Ok(Self {
            original,
            source: ProofSource::Function(declaration),
            function_value_validity,
        })
    }

    /// Authenticate the body occurrence of a named Boolean value-validity request.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn for_function_value_validity(
        original: Occurrence<'a>,
        function: &crate::ValueFunction,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ProofSelectionRefusal> {
        Self::admit_function(original, function, true, bounds, storage)
    }

    /// The exact original claim or generated body occurrence.
    pub const fn original(&self) -> Occurrence<'a> {
        self.original
    }

    /// The checked requirement or generated function declaration.
    pub const fn source(&self) -> ProofSource<'a> {
        self.source
    }

    /// Lend the shared census for the original invariant and its optional constraint.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn invariant_members(
        &self,
        constraint: Option<Occurrence<'a>>,
        (bounds, storage): (&Bounds, &StorageBudget),
    ) -> Result<InvariantProofMembers<'a>, ProofSelectionRefusal> {
        let ProofSource::Requirement(row) = self.source else {
            return Err(ProofSelectionRefusal::WrongRequirement);
        };
        invariant_members(self.original, row, constraint, bounds, storage).map_err(|error| {
            match error {
                ProofRefusal::Stopped(stop) => ProofSelectionRefusal::Stopped(stop),
                ProofRefusal::Admission(diagnostic)
                    if diagnostic.code() == DiagnosticCode::ForeignOwner =>
                {
                    ProofSelectionRefusal::ForeignPackage
                }
                ProofRefusal::Admission(diagnostic) => {
                    ProofSelectionRefusal::InvariantOperationCensus(diagnostic.code())
                }
            }
        })
    }
}

fn local_node<'a>(
    package: &'a CheckedPackageV2,
    key: &CheckedNodeId,
    bounds: &Bounds,
) -> Result<Option<&'a CheckedSemanticNodeV2>, ProofSelectionRefusal> {
    let Some(key) = package.structural_key(key) else {
        return Ok(None);
    };
    for (candidate, node) in package
        .structural_keys()
        .iter()
        .zip(&package.resolved_graph().nodes)
    {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        if core::ptr::eq(candidate.as_ref(), key) {
            return Ok(Some(node));
        }
    }
    Ok(None)
}

/// A local protocol carrier and the exact node its admitted body selects.
#[derive(Debug)]
pub struct ProtocolTarget<'a> {
    carrier: Occurrence<'a>,
    target: &'a CheckedSemanticNodeV2,
    visit: ProtocolVisit<'a>,
    calls: fsl_foundation::eval_storage::LeasedVec<ProtocolCall<'a>>,
}

impl<'a> ProtocolTarget<'a> {
    /// Project the local, already-admitted protocol edge at `/body/target`.
    #[implements("FSpec-FR-322-AC-66", "FSpec-FR-330-AC-4")]
    fn select(
        package: &'a CheckedPackageV2,
        carrier: Occurrence<'a>,
        visit: ProtocolVisit<'a>,
        calls: fsl_foundation::eval_storage::LeasedVec<ProtocolCall<'a>>,
        bounds: &Bounds,
    ) -> Result<Self, ProofSelectionRefusal> {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        if !core::ptr::eq(package, carrier.package()) {
            return Err(ProofSelectionRefusal::ForeignPackage);
        }
        if carrier.site().role != CheckedOccurrenceRole::Expression
            || package.node_kind(carrier.node())
                != Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolReference))
        {
            return Err(ProofSelectionRefusal::WrongProtocolOccurrence);
        }
        let CheckedTerm::Reference { target } = &carrier.original().body else {
            return Err(ProofSelectionRefusal::MissingProtocolTarget);
        };
        for (node, kind) in package
            .resolved_graph()
            .nodes
            .iter()
            .zip(package.node_kinds())
        {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if &node.node_id != target {
                continue;
            }
            if !matches!(kind, CheckedNodeKind::Protocol(_))
                || node.semantic_type != carrier.original().semantic_type
            {
                return Err(ProofSelectionRefusal::IneligibleProtocolTarget);
            }
            return Ok(Self {
                carrier,
                target: node,
                visit,
                calls,
            });
        }
        Err(ProofSelectionRefusal::MissingProtocolTarget)
    }

    /// The original carrier occurrence, for source attribution.
    pub const fn carrier(&self) -> Occurrence<'a> {
        self.carrier
    }

    /// The local protocol node selected by the checked body.
    pub const fn target(&self) -> &'a CheckedSemanticNodeV2 {
        self.target
    }

    /// The original admitted body or consuming-use visit carrying this target.
    pub const fn visit(&self) -> ProtocolVisit<'a> {
        self.visit
    }

    /// The checked call that selected this callee, if reached through a call.
    pub fn caller(&self) -> Option<ProtocolCall<'a>> {
        self.calls.last().copied()
    }

    /// The checked invocation chain from the selected subject to this carrier.
    pub fn calls(&self) -> &[ProtocolCall<'a>] {
        self.calls.as_slice()
    }

    /// Whether another loan has this exact checked carrier and visit authority.
    #[implements("FR-531-AC-86", "FSpec-FR-322-AC-685")]
    pub fn same_visit(&self, other: &Self) -> bool {
        same_occurrence(self.carrier, other.carrier)
            && self.visit.same(other.visit)
            && self.calls.len() == other.calls.len()
            && self
                .calls()
                .iter()
                .zip(other.calls())
                .all(|(left, right)| left.same(*right))
    }
}

fn same_occurrence(left: Occurrence<'_>, right: Occurrence<'_>) -> bool {
    std::ptr::eq(left.package(), right.package())
        && std::ptr::eq(left.original(), right.original())
        && std::ptr::eq(left.site(), right.site())
}

/// A proof selection refused before any physical backend work.
#[derive(Debug, thiserror::Error)]
pub enum ProofSelectionRefusal {
    /// The selected occurrence belongs to a different admitted package.
    #[error("the selected occurrence belongs to a different admitted package")]
    ForeignPackage,
    /// This row does not select the supplied original claim and capability.
    #[error("the requirement row does not match the original occurrence and capability")]
    WrongRequirement,
    /// The shared checked producer refused the complete invariant member census.
    #[error("the invariant operation census was refused: {0:?}")]
    InvariantOperationCensus(DiagnosticCode),
    /// An original bare preservation member lacks its required result signature.
    #[error(transparent)]
    MissingOperationResult(#[from] MissingOperationResult),
    /// The selected checked subject cannot lend the required target.
    #[error("the selected checked occurrence has no matching proof target")]
    Target,
    /// Verification requires an explicit target loan from the checked declaration.
    #[error("the checked verification declaration supplies no target binding")]
    VerificationTargetMissing,
    /// The original occurrence does not select a checked protocol carrier.
    #[error("the proof occurrence is not a protocol-reference carrier")]
    WrongProtocolOccurrence,
    /// The carrier has no admitted local target.
    #[error("the checked protocol reference has no local target at /body/target")]
    MissingProtocolTarget,
    /// The local target does not have the carrier's checked protocol type.
    #[error("the checked local protocol target is ineligible at /body/target")]
    IneligibleProtocolTarget,
    /// The caller's original owner stopped the selection.
    #[error("proof selection stopped: {0:?}")]
    Stopped(Stop),
    /// An admitted temporary identity allocation failed.
    #[error(transparent)]
    Allocation(std::collections::TryReserveError),
}
