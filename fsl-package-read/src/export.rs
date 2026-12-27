// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-307, ADR-017 AR-4: the layer-4 export of the abstraction bindings each
//! requested item references, plus checked operation links for an invariant
//! context.
//!
//! The orchestrating driver calls [`export_bindings`] after S4 and before
//! `route`; the function names no backend. Each item's result depends only
//! on the checked package and requested item, so a refused item never affects
//! another. Operation exports preserve the invariant occurrence as the claim
//! identity while returning one typed link per operation census entry.

use alloc::borrow::ToOwned;
use alloc::string::String;
use alloc::vec::Vec;

use filament_contract_model::{CheckedModelOperationsBounded, CheckedNodeId};
use filament_exact::{Bounds, Stop, StorageBudget};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::Code;
use fsl_semantics::check::{AbstractionKey, BindingValueViews, CheckedBinding};
use ix_trace_rs::implements;

use crate::wire_id::WireIdError;
use crate::CheckedPackage;

mod proof_job;

pub use proof_job::{
    function_helper_name, AdmittedKaniProperties, AdmittedProofScope, ContractArtifact,
    ContractCallSite, ContractProof, ContractProofSelection, ContractSiteProperty,
    EmittedKaniProperties, EmittedKaniProperty, EmittedMemberScope, InvariantMembers,
    LinkedPropertyRole, OperationBinding, PreparedProof, ProofJob, ProofMember, ProofScope,
    ProofSelectionRefusal, ProofSource, SelectedConstraint, Target,
};

/// An item with every binding it references, in ascending key order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundItem {
    /// The requested item.
    pub item: OccurrenceKey,
    /// The bindings the item references.
    pub bindings: Vec<(AbstractionKey, CheckedBinding)>,
    /// The checked value meanings and full member maps attached to each binding.
    pub value_views: Vec<(AbstractionKey, BindingValueViews)>,
}

/// An operation's implementation bindings attached to its invariant claim.
/// `item` in `bound` remains the invariant occurrence; the checked operation
/// frame and context identify which operation this entry calls.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InvariantOperationBinding {
    /// The checked operation frame node that joins to the census operation.
    pub operation_node: filament_contract_model::CheckedNodeId,
    /// The checked invariant context type.
    pub context: CheckedNodeId,
    /// The operation frame and object bindings, under the invariant identity.
    pub bound: BoundItem,
}

/// A model element an item references that the relation does not bind.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnboundElement {
    /// The element's key.
    pub key: AbstractionKey,
    /// The identity of the domain package that owns the element.
    pub package: String,
}

/// Why an item has no bindings.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExportRefusal {
    /// The requested occurrence key names no requirement record.
    UnknownItem {
        /// The requested key.
        item: OccurrenceKey,
    },
    /// A checked operation does not belong to the requested invariant context.
    ForeignOperation {
        /// The invariant occurrence.
        item: OccurrenceKey,
        /// The operation identity from the checked census.
        operation: String,
    },
    /// The checked package has no retained frame for an operation in its census.
    MissingOperationFrame {
        /// The invariant occurrence.
        item: OccurrenceKey,
        /// The operation identity from the checked census.
        operation: String,
    },
    /// The item references elements with no binding.
    Unbound {
        /// The requested item.
        item: OccurrenceKey,
        /// Every unbound element, in ascending key order.
        elements: Vec<UnboundElement>,
    },
    /// The package holds a reference to a declaration it does not admit.
    Fault(InternalFault),
}

impl ExportRefusal {
    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::UnknownItem { .. }
            | Self::ForeignOperation { .. }
            | Self::MissingOperationFrame { .. }
            | Self::Unbound { .. } => Code::MissingDeclaration,
            Self::Fault(_) => Code::RuntimeInvariant,
        }
    }
}

/// Why one export did not complete: a refusal of the item, or a stop of the
/// caller's bounds, which is no refusal and ends the whole export.
enum Failed {
    Refused(ExportRefusal),
    Stopped(Stop),
}

impl From<ExportRefusal> for Failed {
    fn from(refusal: ExportRefusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<Stop> for Failed {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// The refusal `refuse` builds for a key that does not decode; a stop of the
/// caller's bounds stays a stop.
fn key_failure(refuse: impl FnOnce() -> ExportRefusal) -> impl FnOnce(WireIdError) -> Failed {
    move |error| match error {
        WireIdError::Stopped(stop) => Failed::Stopped(stop),
        _ => Failed::Refused(refuse()),
    }
}

/// FR-307: for each of `items`, in order, the item with the bindings it
/// references or a refusal. A package with no relation binds nothing.
///
/// # Errors
///
/// The caller's bounds or storage owner stopped the export; no item is
/// refused for it.
pub fn export_bindings(
    package: &CheckedPackage,
    items: &[OccurrenceKey],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Result<BoundItem, ExportRefusal>>, Stop> {
    let mut exported = Vec::with_capacity(items.len());
    for item in items {
        exported.push(match export_item(package, item, bounds, storage) {
            Ok((bound, _)) => Ok(bound),
            Err(Failed::Refused(refusal)) => Err(refusal),
            Err(Failed::Stopped(stop)) => return Err(stop),
        });
    }
    Ok(exported)
}

/// Export one operation link for every member of `operations`, preserving
/// [`CheckedModelOperationsBounded::operations`] order. The operation census must be
/// the complete read for `context`; a foreign operation, missing checked
/// frame, or unbound context/frame element refuses the whole result. Each
/// returned [`BoundItem`] keeps `item` as its claim identity and contains only
/// the context object, declaring object, and that operation's frame binding.
#[implements("FR-307-AC-7")]
pub fn export_invariant_operation_bindings(
    package: &CheckedPackage,
    item: &OccurrenceKey,
    context: &CheckedNodeId,
    operations: &CheckedModelOperationsBounded<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Vec<InvariantOperationBinding>, ExportRefusal>, Stop> {
    match invariant_operation_bindings(package, item, context, operations, bounds, storage) {
        Ok(links) => Ok(Ok(links)),
        Err(Failed::Refused(refusal)) => Ok(Err(refusal)),
        Err(Failed::Stopped(stop)) => Err(stop),
    }
}

fn invariant_operation_bindings(
    package: &CheckedPackage,
    item: &OccurrenceKey,
    context: &CheckedNodeId,
    operations: &CheckedModelOperationsBounded<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<InvariantOperationBinding>, Failed> {
    let context_key = fsl_package_base::wire_id::structural_key(context, bounds, storage).map_err(
        key_failure(|| ExportRefusal::ForeignOperation {
            item: item.clone(),
            operation: "invariant context".into(),
        }),
    )?;
    let checked = package.checker_record().checked();
    if !checked
        .object_nodes()
        .values()
        .any(|node| node == &context_key)
    {
        return Err(ExportRefusal::ForeignOperation {
            item: item.clone(),
            operation: "invariant context".into(),
        }
        .into());
    }
    let item_contexts = package
        .checker_record()
        .item_object_nodes(item)
        .ok_or_else(|| ExportRefusal::UnknownItem { item: item.clone() })?
        .map_err(ExportRefusal::Fault)?;
    if !item_contexts.contains(&context_key) {
        return Err(ExportRefusal::ForeignOperation {
            item: item.clone(),
            operation: "invariant context".into(),
        }
        .into());
    }
    let mut links = Vec::with_capacity(operations.operations().len());
    for operation in operations.operations() {
        let identity = operation.identity().to_owned();
        if operation.context() != context {
            return Err(ExportRefusal::ForeignOperation {
                item: item.clone(),
                operation: identity,
            }
            .into());
        }
        let declaring_key = fsl_package_base::wire_id::structural_key(
            operation.declaring_node_id(),
            bounds,
            storage,
        )
        .map_err(key_failure(|| ExportRefusal::ForeignOperation {
            item: item.clone(),
            operation: identity.clone(),
        }))?;
        if !checked
            .object_nodes()
            .values()
            .any(|node| node == &declaring_key)
        {
            return Err(ExportRefusal::ForeignOperation {
                item: item.clone(),
                operation: identity,
            }
            .into());
        }
        let name =
            crate::exact::identifier(operation.name(), bounds, storage)?.ok_or_else(|| {
                ExportRefusal::ForeignOperation {
                    item: item.clone(),
                    operation: identity.clone(),
                }
            })?;
        let elements = package
            .checker_record()
            .operation_item_elements(item, &context_key, &declaring_key, &name)
            .ok_or_else(|| ExportRefusal::UnknownItem { item: item.clone() })?
            .map_err(ExportRefusal::Fault)?;
        let frame = checked.operation_frames().iter().find(|frame| {
            frame.operation().declaration().name() == operation.name()
                && checked.object_types().iter().find_map(|(key, id)| {
                    (id == frame.operation().declaring())
                        .then(|| checked.object_nodes().get(key))
                        .flatten()
                }) == Some(&declaring_key)
        });
        let Some(frame) = frame else {
            return Err(ExportRefusal::MissingOperationFrame {
                item: item.clone(),
                operation: identity,
            }
            .into());
        };
        let (bound, frame_binding) = export_elements(package, item, elements)?;
        let Some(CheckedBinding::Frame(frame_binding)) = frame_binding else {
            return Err(ExportRefusal::MissingOperationFrame {
                item: item.clone(),
                operation: operation.identity().to_owned(),
            }
            .into());
        };
        let Some(frame_nodes) = frame_binding.frame_nodes() else {
            return Err(ExportRefusal::MissingOperationFrame {
                item: item.clone(),
                operation: operation.identity().to_owned(),
            }
            .into());
        };
        if frame_nodes.frame() != frame.frame() || frame_nodes.anchor() != frame.anchor() {
            return Err(ExportRefusal::MissingOperationFrame {
                item: item.clone(),
                operation: operation.identity().to_owned(),
            }
            .into());
        }
        let operation_node = frame.frame().clone();
        let operation_node = fsl_package_base::wire_id::structural_id(&operation_node);
        links.push(InvariantOperationBinding {
            operation_node,
            context: context.clone(),
            bound,
        });
    }
    Ok(links)
}

fn export_item(
    package: &CheckedPackage,
    item: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(BoundItem, Option<CheckedBinding>), Failed> {
    let elements = package
        .checker_record()
        .item_elements(item, bounds, storage)?
        .ok_or_else(|| ExportRefusal::UnknownItem { item: item.clone() })?
        .map_err(ExportRefusal::Fault)?;
    Ok(export_elements(package, item, elements)?)
}

fn export_elements(
    package: &CheckedPackage,
    item: &OccurrenceKey,
    elements: impl IntoIterator<Item = AbstractionKey>,
) -> Result<(BoundItem, Option<CheckedBinding>), ExportRefusal> {
    let relation = package.abstraction();
    let elements: Vec<_> = elements.into_iter().collect();
    let mut bindings = Vec::with_capacity(elements.len());
    let mut value_views = Vec::with_capacity(elements.len());
    let mut unbound = Vec::new();
    for key in elements {
        match relation.and_then(|relation| relation.get(&key)) {
            Some(binding) => {
                let views = relation
                    .and_then(|relation| relation.value_views(&key))
                    .cloned()
                    .ok_or_else(|| {
                        ExportRefusal::Fault(InternalFault::new(
                            "package_read.export",
                            "bound-abstraction-value-views-retained",
                        ))
                    })?;
                value_views.push((key.clone(), views));
                bindings.push((key, binding.clone()));
            }
            None => unbound.push(UnboundElement {
                package: key.package().to_owned(),
                key,
            }),
        }
    }
    let frame_binding = bindings.iter().find_map(|(key, binding)| {
        matches!(key, AbstractionKey::Frame(_)).then(|| binding.clone())
    });
    if unbound.is_empty() {
        Ok((
            BoundItem {
                item: item.clone(),
                bindings,
                value_views,
            },
            frame_binding,
        ))
    } else {
        Err(ExportRefusal::Unbound {
            item: item.clone(),
            elements: unbound,
        })
    }
}

// These tests build emitted and dependency-bearing packages, which need `std`;
// `tests/checked_ir_surface.rs` covers `export_bindings` with `std` disabled.
#[cfg(test)]
#[cfg(feature = "std")]
mod tests;
