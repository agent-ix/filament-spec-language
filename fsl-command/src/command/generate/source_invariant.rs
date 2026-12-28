// SPDX-License-Identifier: AGPL-3.0-or-later
//! Effective operations retained by the original native source checker.

use filament_checked::model::operation::OperationDeclaration;
use filament_contract_model::{
    ApplicationOperator, CapabilityKind, CheckedNodeId, CheckedNodeKind, CheckedNodeOwner,
    CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm, StateClauseKind, StateForm,
};
use filament_exact::{Bounds, StorageBudget};
use fsl_foundation::eval_storage::LeasedVec;
use fsl_foundation::exec::StorageOwner;
use fsl_package::proof::{
    checked_operation, CheckedOperation, Occurrence, ProofJob, ProofSelectionRefusal, ProofSource,
};
use fsl_package_base::wire_id::{try_structural_id_bounded, BoundedStructuralIdError};
use ix_trace_rs::implements;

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
    source: Option<&'a super::GenerateSourceHandoff>,
    job: &ProofJob<'a>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<NativeInvariantMembers<'a>>, ProofSelectionRefusal> {
    let original = job.original();
    let Some(context) = native_context(job, bounds)? else {
        return Ok(None);
    };
    let source = source.ok_or(ProofSelectionRefusal::Target)?;
    lend_members(original, context, source, bounds, storage).map(Some)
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
    handoff: &'a super::GenerateSourceHandoff,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NativeInvariantMembers<'a>, ProofSelectionRefusal> {
    let foreign = || ProofSelectionRefusal::ForeignPackage;
    let stopped = ProofSelectionRefusal::Stopped;
    let target = || ProofSelectionRefusal::Target;
    let package = original.package();
    let source = handoff.source_unit().package().checker_record();
    let emission = handoff.emitted().emission();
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
        let anchor = if source.operation_anchor_of(declaring, operation.name()).is_some() {
            Some(operation_anchor(
                package,
                emission,
                declaring_node,
                operation.name(),
                bounds,
                storage,
            )?)
        } else {
            None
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

/// Use the writer's final structural anchor for the same source-declared operation.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-840-AC-6")]
fn operation_anchor<'a>(
    package: &'a CheckedPackageV2,
    emission: &fsl_package_base::Emission,
    declaring: &CheckedSemanticNodeV2,
    name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedOperation<'a>, ProofSelectionRefusal> {
    let foreign = || ProofSelectionRefusal::ForeignPackage;
    let stopped = ProofSelectionRefusal::Stopped;
    let context = package
        .structural_key(&declaring.node_id)
        .ok_or_else(foreign)?;
    let mut owner = None;
    for row in emission.selected_source_object_rows() {
        bounds.poll().map_err(stopped)?;
        if package.structural_key(&row.structural_node) == Some(context)
            && owner.replace(row).is_some()
        {
            return Err(foreign());
        }
    }
    let owner = owner.ok_or_else(foreign)?;
    let mut anchor = None;
    for row in emission.selected_source_operation_rows() {
        bounds.poll().map_err(stopped)?;
        let operation = row
            .source_identity
            .strip_prefix(owner.source_identity.as_ref())
            .and_then(|suffix| suffix.strip_prefix("::"));
        if row.source_authority == owner.source_authority && operation == Some(name) {
            let checked = checked_operation(package, &row.anchor_id, bounds, storage)
                .map_err(stopped)?
                .filter(|checked| {
                    let anchor = package.structural_key(&checked.anchor().node_id);
                    anchor.is_some()
                        && package.structural_key(&row.structural_node) == anchor
                        && package.structural_key(checked.context()) == Some(context)
                        && checked.operation() == name
                })
                .ok_or_else(foreign)?;
            if anchor.replace(checked).is_some() {
                return Err(foreign());
            }
        }
    }
    anchor.ok_or_else(foreign)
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
