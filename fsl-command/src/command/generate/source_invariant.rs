// SPDX-License-Identifier: AGPL-3.0-or-later
//! Effective operations retained by the original native source checker.

use filament_checked::model::capability::Capability;
use filament_checked::model::operation::OperationDeclaration;
use filament_contract_model::{
    ApplicationOperator, CapabilityKind, CheckedNodeId, CheckedNodeKind, CheckedNodeOwner,
    CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm, StateClauseKind, StateForm,
};
use filament_exact::{Bounds, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::eval_storage::LeasedVec;
use fsl_foundation::exec::StorageOwner;
use fsl_foundation::Source;
use fsl_package::proof::{
    checked_operation, CheckedOperation, Occurrence, ProofJob, ProofSelectionRefusal, ProofSource,
};
use fsl_package_base::wire_id::{try_structural_id_bounded, BoundedStructuralIdError};
use ix_trace_rs::implements;

use super::{GenerateAdmittedInputs, GenerateClaimContext, GeneratePrepared};

/// The original source invariant and its checked effective operations.
pub struct NativeInvariantMembers<'a> {
    initial: Occurrence<'a>,
    operations: LeasedVec<NativeInvariantOperation<'a>>,
}

impl<'a> NativeInvariantMembers<'a> {
    /// The original initialization premise, at ordinal zero.
    pub const fn initial(&self) -> Occurrence<'a> {
        self.initial
    }

    /// All preservation operations in checked effective-view order.
    pub fn operations(&self) -> &[NativeInvariantOperation<'a>] {
        self.operations.as_slice()
    }
}

/// An effective operation of the invariant's native source object.
pub struct NativeInvariantOperation<'a> {
    ordinal: usize,
    declaring: &'a CheckedSemanticNodeV2,
    operation: &'a OperationDeclaration,
    anchor: Option<CheckedOperation<'a>>,
}

impl<'a> NativeInvariantOperation<'a> {
    /// The preservation position after initialization at ordinal zero.
    pub const fn ordinal(&self) -> usize {
        self.ordinal
    }

    /// The original checked declaring object, including inherited declarations.
    pub const fn declaring(&self) -> &'a CheckedSemanticNodeV2 {
        self.declaring
    }

    /// The exact operation signature in the original source checker's scope.
    pub const fn operation(&self) -> &'a OperationDeclaration {
        self.operation
    }

    /// The checked anchor when a contract clause or attempt supplied one.
    pub const fn anchor(&self) -> Option<CheckedOperation<'a>> {
        self.anchor
    }
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
pub(super) fn select<'a>(
    inputs: &GenerateAdmittedInputs,
    original_document: Option<&Source>,
    prepared: &'a impl GeneratePrepared,
    job: &ProofJob<'a>,
    claim: &GenerateClaimContext,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<NativeInvariantMembers<'a>>, ProofSelectionRefusal> {
    let original = job.original();
    let Some(context) = native_context(job, bounds)? else {
        return Ok(None);
    };
    if !std::ptr::eq(original.package(), prepared.checked_package()) {
        return Err(ProofSelectionRefusal::ForeignPackage);
    }
    let source = inputs
        .proof_source(original_document, prepared, bounds)?
        .ok_or(ProofSelectionRefusal::Target)?;
    lend_members(
        original,
        context,
        source.package(),
        claim.occurrence(),
        bounds,
        storage,
    )
    .map(Some)
}

fn native_context<'a>(
    job: &ProofJob<'a>,
    bounds: &Bounds,
) -> Result<Option<&'a CheckedNodeId>, ProofSelectionRefusal> {
    let original = job.original();
    let package = original.package();
    if !matches!(job.source(), ProofSource::Requirement(row) if row.kind == CapabilityKind::OperationContract)
        || package.node_kind(original.node())
            != Some(CheckedNodeKind::State(StateForm::StateClause))
    {
        return Ok(None);
    }
    let CheckedTerm::Application {
        operator: ApplicationOperator::StateClause,
        operation,
        arguments,
        ..
    } = &original.original().body
    else {
        return Ok(None);
    };
    if operation.state_clause_kind().ok().flatten() != Some(StateClauseKind::Invariant) {
        return Ok(None);
    }
    let [_, CheckedTerm::Reference { target }, _] = arguments.as_slice() else {
        return Ok(None);
    };
    Ok(matches!(
        local_node(package, target, bounds)?.and_then(|node| node.owner.as_ref()),
        Some(CheckedNodeOwner::Source { .. })
    )
    .then_some(target))
}

#[ix_trace_rs::string_edge]
fn lend_members<'a>(
    original: Occurrence<'a>,
    context: &CheckedNodeId,
    source: &'a fsl_package::CheckedPackage,
    claim: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NativeInvariantMembers<'a>, ProofSelectionRefusal> {
    let foreign = || ProofSelectionRefusal::ForeignPackage;
    let stopped = ProofSelectionRefusal::Stopped;
    let target = || ProofSelectionRefusal::Target;
    let package = original.package();
    let source = source.checker_record();
    let source_claim =
        try_structural_id_bounded(claim.node(), bounds, storage).map_err(key_refusal)?;
    let source_key = package.structural_key(&source_claim).ok_or_else(foreign)?;
    if package.structural_key(original.node()) != Some(source_key)
        || original.site().role.as_wire() != claim.origin().role().as_str()
        || original.site().ordinal != claim.origin().ordinal()
        || source
            .requirements()
            .get_kind(claim, Capability::OperationContract)
            .is_none()
    {
        return Err(foreign());
    }
    let key = fsl_package::BarePackage::new(package)
        .node_key(context, bounds, storage)
        .map_err(stopped)?
        .ok_or_else(target)?;
    let checked = source.checked();
    let declaration = checked.resolve_declaration(&key).ok_or_else(foreign)?;
    let effective = checked
        .object_types()
        .get(declaration)
        .ok_or_else(foreign)?;
    let scope = source.scope();
    let ordered = scope
        .operations()
        .effective(scope.types(), effective.clone(), bounds, storage)
        .map_err(stopped)?;
    let owner = StorageOwner::new(storage.clone(), "storage.builder_bytes");
    let mut operations = LeasedVec::new(&owner).map_err(stopped)?;
    for (index, (declaring, operation)) in ordered.into_iter().enumerate() {
        let mut declaring_node = None;
        for (declaration, effective) in checked.object_types() {
            bounds.poll().map_err(stopped)?;
            if effective == &declaring {
                declaring_node = checked.object_nodes().get(declaration);
                break;
            }
        }
        let declaring_node = declaring_node.ok_or_else(target)?;
        let key =
            try_structural_id_bounded(declaring_node, bounds, storage).map_err(key_refusal)?;
        let declaring_node = local_node(package, &key, bounds)?.ok_or_else(foreign)?;
        let anchor = match source.operation_anchor_of(declaring, operation.name()) {
            Some(anchor) => {
                let anchor =
                    try_structural_id_bounded(&anchor, bounds, storage).map_err(key_refusal)?;
                let checked = checked_operation(package, &anchor, bounds, storage)
                    .map_err(stopped)?
                    .ok_or_else(foreign)?;
                if package.structural_key(checked.context()) != package.structural_key(&key)
                    || checked.operation() != operation.name()
                {
                    return Err(foreign());
                }
                Some(checked)
            }
            None => None,
        };
        operations
            .push(NativeInvariantOperation {
                ordinal: index + 1,
                declaring: declaring_node,
                operation,
                anchor,
            })
            .map_err(stopped)?;
    }
    Ok(NativeInvariantMembers {
        initial: original,
        operations,
    })
}

fn local_node<'a>(
    package: &'a CheckedPackageV2,
    id: &CheckedNodeId,
    bounds: &Bounds,
) -> Result<Option<&'a CheckedSemanticNodeV2>, ProofSelectionRefusal> {
    let Some(key) = package.structural_key(id) else {
        return Ok(None);
    };
    for (candidate, node) in package
        .structural_keys()
        .iter()
        .zip(&package.resolved_graph().nodes)
    {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        if std::ptr::eq(candidate.as_ref(), key) {
            return Ok(Some(node));
        }
    }
    Ok(None)
}

fn key_refusal(error: BoundedStructuralIdError) -> ProofSelectionRefusal {
    match error {
        BoundedStructuralIdError::Stopped(stop) => ProofSelectionRefusal::Stopped(stop),
        BoundedStructuralIdError::Allocation(error) => ProofSelectionRefusal::Allocation(error),
    }
}
