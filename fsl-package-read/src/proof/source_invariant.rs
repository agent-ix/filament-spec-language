// SPDX-License-Identifier: AGPL-3.0-or-later
//! The exact bare operation census and existing signature evidence.

use std::sync::Arc;

use filament_checked::{construct, model::operation::OperationDeclaration};
use filament_contract_model::{
    ApplicationOperator, CapabilityKind, CheckedNodeId, CheckedNodeKind, CheckedNodeOwner,
    CheckedOccurrence, CheckedSourceOperationReadErrorCode, CheckedTerm, OperationBody,
    SelectedSourceObjectMember, SelectedSourceObjectOperation, StateClauseKind, StateForm,
};
use filament_exact::{
    length_amount, Bounds, EffectiveId, PhysicalStop, Stop, StorageBudget, StorageLease,
};
use fsl_foundation::eval_storage::LeasedVec;
use fsl_foundation::exec::StorageOwner;
use ix_trace_rs::implements;

use super::{
    checked_operation, local_node, CheckedOperation, Occurrence, ProofJob, ProofSelectionRefusal,
    ProofSource,
};
use crate::{BarePackage, BareSupply};

/// Reader-authorized source invariant and the object selected by its original condition.
///
/// ```compile_fail,E0451
/// use fsl_package_read::proof::{Occurrence, SourceInvariantSelection};
/// use filament_contract_model::CheckedNodeId;
/// fn replace_context<'a>(original: Occurrence<'a>, context: &'a CheckedNodeId)
///     -> SourceInvariantSelection<'a> {
///     SourceInvariantSelection { original, context }
/// }
/// ```
#[derive(Clone, Copy)]
pub struct SourceInvariantSelection<'a> {
    original: Occurrence<'a>,
    context: &'a CheckedNodeId,
}

impl<'a> ProofJob<'a> {
    /// Select a source invariant's original context for the effective-operation census.
    #[implements("FSpec-FR-840-AC-6", "FSpec-FR-610-AC-10")]
    pub fn source_invariant(
        &self,
        bounds: &Bounds,
    ) -> Result<Option<SourceInvariantSelection<'a>>, ProofSelectionRefusal> {
        let original = self.original();
        let package = original.package();
        if !matches!(self.source(), ProofSource::Requirement(row) if row.kind == CapabilityKind::OperationContract)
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
        let [_, CheckedTerm::Reference { target: context }, _] = arguments.as_slice() else {
            return Ok(None);
        };
        Ok(matches!(
            local_node(package, context, bounds)?.and_then(|node| node.owner.as_ref()),
            Some(CheckedNodeOwner::Source { .. })
        )
        .then_some(SourceInvariantSelection { original, context }))
    }
}

impl<'a> SourceInvariantSelection<'a> {
    /// The original invariant, including its exact claimed occurrence.
    pub const fn original(self) -> Occurrence<'a> {
        self.original
    }

    /// The checked source object the selected invariant names.
    pub const fn context(self) -> &'a CheckedNodeId {
        self.context
    }

    /// Borrow all effective operations from the original package and its joined identity supply.
    #[implements(
        "FSpec-FR-610-AC-10",
        "FSpec-FR-610-AC-11",
        "FSpec-FR-610-AC-12",
        "FSpec-FR-610-AC-13"
    )]
    pub fn bare_members(
        self,
        supply: BareSupply<'a>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BareInvariantMembers<'a>, ProofSelectionRefusal> {
        BareInvariantMembers::select(self.original, self.context, supply, bounds, storage)
    }
}

/// The original preservation member whose result signature is unavailable.
#[derive(Debug, thiserror::Error)]
#[error("{cause} for {operation} (member {ordinal}) in package {package}", package = .declaring.package)]
pub struct MissingOperationResult {
    /// The exact admitted declaring-object key, including its package identity.
    pub declaring: Arc<CheckedNodeId>,
    /// The original source operation identity.
    pub operation: String,
    /// The original position in the effective census, after initialization at zero.
    pub ordinal: usize,
    /// The invariant claim's exact admitted structural key.
    pub claim: Arc<CheckedNodeId>,
    /// The original invariant occurrence's role and ordinal.
    pub occurrence: CheckedOccurrence,
    #[source]
    cause: CheckedSourceOperationReadErrorCode,
    _lease: StorageLease,
}

impl MissingOperationResult {
    /// The checked reader's stable signature refusal code.
    pub const fn code(&self) -> CheckedSourceOperationReadErrorCode {
        self.cause
    }
}

/// Original declaration result evidence retained for a bare operation.
#[derive(Clone, Copy, Debug)]
pub enum ReadOperationResult<'a> {
    /// The selected declaration explicitly states that the operation has no result.
    NoResult,
    /// The source-object row carries this operation's typed data or clock result.
    Declared(&'a SelectedSourceObjectMember),
    /// The same admitted operation's checked body supplies its older row's result type.
    CheckedData(&'a CheckedNodeId),
}

/// One preservation member of the selected bare source invariant.
pub struct BareInvariantOperation<'a> {
    package: &'a filament_contract_model::CheckedPackageV2,
    ordinal: usize,
    declaring: &'a CheckedNodeId,
    name: &'a str,
    declaration: &'a SelectedSourceObjectOperation,
    result: ReadOperationResult<'a>,
    body: Option<&'a OperationBody>,
    anchor: Option<CheckedOperation<'a>>,
}

impl<'a> BareInvariantOperation<'a> {
    /// The original strict admission that owns this member.
    pub const fn package(&self) -> &'a filament_contract_model::CheckedPackageV2 {
        self.package
    }

    /// The preservation member's ordinal after initialization at zero.
    pub const fn ordinal(&self) -> usize {
        self.ordinal
    }

    /// The original operation's declaring object type.
    pub const fn declaring(&self) -> &'a CheckedNodeId {
        self.declaring
    }

    /// The declared operation's unqualified name.
    pub const fn name(&self) -> &'a str {
        self.name
    }

    /// The original same-operation declaration row.
    pub const fn declaration(&self) -> &'a SelectedSourceObjectOperation {
        self.declaration
    }

    /// The complete result fact, independent of the body carrier.
    pub const fn result(&self) -> ReadOperationResult<'a> {
        self.result
    }

    /// The optional body fact in the original strict package.
    pub const fn body(&self) -> Option<&'a OperationBody> {
        self.body
    }

    /// The original checked anchor when an associated clause or attempt retained one.
    pub const fn anchor(&self) -> Option<CheckedOperation<'a>> {
        self.anchor
    }
}

/// The source invariant and its complete bare preservation census.
pub struct BareInvariantMembers<'a> {
    initial: Occurrence<'a>,
    operations: LeasedVec<BareInvariantOperation<'a>>,
}

impl<'a> BareInvariantMembers<'a> {
    /// The selected invariant's initialization premise, at proof ordinal zero.
    pub const fn initial(&self) -> Occurrence<'a> {
        self.initial
    }

    /// Every preservation member in the source effective-view order.
    pub fn operations(&self) -> &[BareInvariantOperation<'a>] {
        self.operations.as_slice()
    }

    #[ix_trace_rs::string_edge]
    #[implements("FSpec-FR-610-AC-13")]
    fn select(
        original: Occurrence<'a>,
        context: &CheckedNodeId,
        supply: BareSupply<'a>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ProofSelectionRefusal> {
        let package = original.package();
        let bare = BarePackage::new(package)
            .with_supply(supply, bounds, storage)
            .map_err(|failure| refused(failure.stop()))?;
        let world = bare
            .world_with_source_objects(bounds, storage)
            .map_err(|failure| refused(failure.stop()))?;
        let effective = bare
            .source_object_effective_ids(bounds, storage)
            .map_err(|failure| match failure {
                crate::source_model_read::SourceModelFault::Stopped(stop) => {
                    ProofSelectionRefusal::Stopped(stop)
                }
                _ => ProofSelectionRefusal::Target,
            })?;
        let context = package
            .structural_key(context)
            .ok_or(ProofSelectionRefusal::Target)?;
        let target = effective
            .get(context)
            .ok_or(ProofSelectionRefusal::Target)?;
        let identity_rows = supply.identities;
        let joined = identity_rows
            .selected_source_objects(package, bounds, storage)
            .map_err(|failure| refused(failure.stop.as_ref()))?;
        identity_rows
            .selected_source_operations(package, bounds, storage)
            .map_err(|failure| match failure {
                filament_contract_model::SelectedSourceOperationBoundedError::Stopped(stop) => {
                    ProofSelectionRefusal::Stopped(stop)
                }
                _ => ProofSelectionRefusal::Target,
            })?;
        let mut lease = storage.reserve(0).map_err(ProofSelectionRefusal::Stopped)?;
        let mut table = construct::operation_table();
        let owner = StorageOwner::new(storage.clone(), "storage.builder_bytes");
        let mut sources = LeasedVec::new(&owner).map_err(ProofSelectionRefusal::Stopped)?;
        for row in identity_rows.source_objects() {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            let key = package
                .structural_key(&row.structural_node)
                .ok_or(ProofSelectionRefusal::Target)?;
            let declaring = effective.get(key).ok_or(ProofSelectionRefusal::Target)?;
            let mut declarations = Vec::new();
            let bytes = reserve_census_slots(&mut lease, row.operations.len())
                .map_err(ProofSelectionRefusal::Stopped)?;
            declarations
                .try_reserve_exact(row.operations.len())
                .map_err(|_| {
                    ProofSelectionRefusal::Stopped(Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: bytes,
                    }))
                })?;
            // The shared effective view decides name shadowing and order
            // independently of signatures. The actual signatures stay in the
            // joined identity rows, including operations with missing results.
            for operation in &row.operations {
                bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
                let name = operation
                    .identity
                    .strip_prefix(row.source_identity.as_ref())
                    .and_then(|suffix| suffix.strip_prefix("::"))
                    .ok_or(ProofSelectionRefusal::Target)?;
                lease
                    .resize(lease.bytes().saturating_add(length_amount(name.len())))
                    .map_err(ProofSelectionRefusal::Stopped)?;
                declarations.push(construct::operation_declaration(
                    name,
                    Vec::new(),
                    None,
                    Default::default(),
                ));
            }
            sources
                .push((declaring, row))
                .map_err(ProofSelectionRefusal::Stopped)?;
            construct::declare_operations(&mut table, declaring.clone(), declarations);
        }
        let sources = sources.as_mut_slice();
        sources.sort_unstable_by_key(|(declaring, _)| *declaring);
        let ordered = table
            .effective(world.types(), target.clone(), bounds, storage)
            .map_err(ProofSelectionRefusal::Stopped)?;
        let mut operations = LeasedVec::new(&owner).map_err(ProofSelectionRefusal::Stopped)?;
        for (index, (declaring, operation)) in ordered.into_iter().enumerate() {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            let source_index = sources
                .binary_search_by(|(key, _)| (*key).cmp(&declaring))
                .map_err(|_| ProofSelectionRefusal::Target)?;
            let (_, original_row) = sources[source_index];
            let row = joined
                .read(package, &original_row.structural_node)
                .ok_or(ProofSelectionRefusal::ForeignPackage)?;
            let name = operation.name();
            let position = original_row
                .operations
                .iter()
                .position(|entry| {
                    entry
                        .identity
                        .strip_prefix(original_row.source_identity.as_ref())
                        .and_then(|suffix| suffix.strip_prefix("::"))
                        == Some(name)
                })
                .ok_or(ProofSelectionRefusal::Target)?;
            let original_operation = &original_row.operations[position];
            let joined_operation = row
                .operations
                .get(position)
                .filter(|selected| *selected == original_operation)
                .ok_or(ProofSelectionRefusal::ForeignPackage)?;
            let key = package
                .structural_key(&original_row.structural_node)
                .ok_or(ProofSelectionRefusal::Target)?;
            let result = match &original_operation.result {
                Some(None) => ReadOperationResult::NoResult,
                Some(Some(member)) => ReadOperationResult::Declared(member),
                None => {
                    // The signature reader takes a node of this admission;
                    // the structural key is used for the census comparisons.
                    let declaring = local_node(package, key, bounds)?
                        .ok_or(ProofSelectionRefusal::ForeignPackage)?;
                    let checked = joined
                        .checked_operation_result_type_bounded(
                            package,
                            &declaring.node_id,
                            joined_operation,
                            bounds,
                        )
                        .map_err(ProofSelectionRefusal::Stopped)?
                        .and_then(|node| package.structural_key(node));
                    let Some(checked) = checked else {
                        return Err(missing_result(
                            original,
                            key,
                            &original_operation.identity,
                            index + 1,
                            bounds,
                            storage,
                        )?
                        .into());
                    };
                    ReadOperationResult::CheckedData(checked)
                }
            };
            let name = original_operation
                .identity
                .strip_prefix(original_row.source_identity.as_ref())
                .and_then(|suffix| suffix.strip_prefix("::"))
                .ok_or(ProofSelectionRefusal::Target)?;
            let mut body = None;
            for entry in package.operation_body_rows().into_iter().flatten() {
                bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
                if package.structural_key(&entry.declaring) == Some(key)
                    && entry.operation.as_ref() == name
                {
                    body = Some(&entry.body);
                    break;
                }
            }
            let mut anchor = None;
            for source in identity_rows.source_operations() {
                bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
                if source.source_identity != original_operation.identity
                    || source.source_authority != original_row.source_authority
                {
                    continue;
                }
                let checked = checked_operation(package, &source.anchor_id, bounds, storage)
                    .map_err(ProofSelectionRefusal::Stopped)?;
                if let Some(checked) = checked.filter(|checked| {
                    package.structural_key(checked.context()) == Some(key)
                        && checked.operation() == name
                }) {
                    if anchor.replace(checked).is_some() {
                        return Err(ProofSelectionRefusal::Target);
                    }
                }
            }
            operations
                .push(BareInvariantOperation {
                    package,
                    ordinal: index + 1,
                    declaring: key,
                    name,
                    declaration: original_operation,
                    result,
                    body,
                    anchor,
                })
                .map_err(ProofSelectionRefusal::Stopped)?;
        }
        Ok(Self {
            initial: original,
            operations,
        })
    }
}

#[implements("FSpec-FR-610-AC-13")]
fn missing_result(
    original: Occurrence<'_>,
    declaring: &CheckedNodeId,
    operation: &str,
    ordinal: usize,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<MissingOperationResult, ProofSelectionRefusal> {
    let package = original.package();
    let claim = package
        .structural_key(original.node())
        .ok_or(ProofSelectionRefusal::WrongRequirement)?;
    let mut declaring_key = None;
    let mut claim_key = None;
    for key in package.structural_keys() {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        if core::ptr::eq(key.as_ref(), declaring) {
            declaring_key = Some(key);
        }
        if core::ptr::eq(key.as_ref(), claim) {
            claim_key = Some(key);
        }
        if declaring_key.is_some() && claim_key.is_some() {
            break;
        }
    }
    let declaring = declaring_key.ok_or(ProofSelectionRefusal::ForeignPackage)?;
    let claim = claim_key.ok_or(ProofSelectionRefusal::WrongRequirement)?;
    let lease = storage
        .reserve(length_amount(operation.len()))
        .map_err(ProofSelectionRefusal::Stopped)?;
    let mut identity = String::new();
    identity
        .try_reserve_exact(operation.len())
        .map_err(ProofSelectionRefusal::Allocation)?;
    identity.push_str(operation);
    Ok(MissingOperationResult {
        declaring: Arc::clone(declaring),
        operation: identity,
        ordinal,
        claim: Arc::clone(claim),
        occurrence: original.site().clone(),
        cause: CheckedSourceOperationReadErrorCode::UnavailableSignature,
        _lease: lease,
    })
}

/// Reserve record storage before adding an object to the checked operation table.
#[implements("FR-277-AC-1", "FSpec-FR-610-AC-10")]
fn reserve_census_slots(lease: &mut StorageLease, operation_count: usize) -> Result<usize, Stop> {
    let bytes = operation_count.saturating_mul(std::mem::size_of::<OperationDeclaration>());
    // Reserve a complete branching node for the table entry, including its
    // unused slots, links and allocation overhead. A zero-operation row
    // still inserts an object and a vector header.
    let entry = std::mem::size_of::<(EffectiveId, Vec<OperationDeclaration>)>()
        .saturating_mul(16)
        .saturating_add(256);
    lease.resize(
        lease
            .bytes()
            .saturating_add(length_amount(entry.saturating_add(bytes))),
    )?;
    Ok(bytes)
}

fn refused(stop: Option<&Stop>) -> ProofSelectionRefusal {
    stop.cloned().map_or(
        ProofSelectionRefusal::Target,
        ProofSelectionRefusal::Stopped,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::StorageClass;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-277-AC-1", "FSpec-FR-610-AC-10")]
    fn a_zero_operation_object_respects_the_census_storage_limit() {
        let storage = StorageBudget::new(StorageClass::Workspace, 0);
        let mut lease = storage.reserve(0).unwrap();
        assert!(matches!(
            reserve_census_slots(&mut lease, 0),
            Err(Stop::Physical(PhysicalStop::WorkspaceLimit { .. }))
        ));
        assert_eq!(lease.bytes(), 0);
    }
}
