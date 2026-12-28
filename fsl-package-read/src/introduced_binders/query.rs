// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read an original collection query's introduced parameter.

use filament_contract_model::{
    CheckedNodeComparisonError, CheckedNodeId, CheckedSemanticNodeV2, CheckedTerm, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::{Bounds, PhysicalStop, Stop, StorageBudget};
use fsl_proof_ir::term::{Diagnostic, DiagnosticCode, Occurrence, ProofRefusal};
use ix_trace_rs::implements;

use super::{opening, reach_term_with, Opening, Query};
use crate::input_preparation::InputPreparation;
use crate::reader_protocol_projection::parameter_name;
use crate::wire_id::WireGraphPreparationError;

const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "reader_binders",
};

/// Borrow the parameter introduced by an original, single-binder checked
/// query. An unused binder has no reached parameter and returns `None`.
///
/// # Errors
/// Refuses a foreign application or ambiguous parameter with the original
/// occurrence. The caller's cancellation and storage stops propagate.
#[implements("FR-390-AC-41", "FSpec-FR-840-AC-6")]
pub fn original_query_binder<'a>(
    original: Occurrence<'a>,
    query: &'a CheckedTerm,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<&'a CheckedNodeId>, ProofRefusal<'a>> {
    let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, original);
    bounds.poll()?;
    let CheckedTerm::Application {
        operation,
        arguments,
        ..
    } = query
    else {
        return Err(invalid().into());
    };
    let Opening::Query(Query {
        name,
        body,
        element: None,
        ..
    }) = opening(operation.identity(), arguments)
    else {
        return Err(invalid().into());
    };
    let package = original.package();
    let nodes = &package.resolved_graph().nodes;
    let mut owned = false;
    for node in nodes {
        bounds.poll()?;
        if std::ptr::eq(&node.body, query) {
            owned = true;
            break;
        }
    }
    if !owned {
        return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original).into());
    }

    let mut lookup = |id: &CheckedNodeId, budget: &mut InputPreparation<'_>| {
        let key = package
            .structural_key_with_budget(id, budget, LOCUS)
            .map_err(|error| match error {
                CheckedNodeComparisonError::Budget(stop) => WalkError::Stopped(stop),
                CheckedNodeComparisonError::Allocation { requested, .. } => {
                    WalkError::Stopped(Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: requested,
                    }))
                }
            })?;
        let Some(key) = key else {
            return Ok(None);
        };
        for (node, original) in nodes.iter().zip(package.structural_keys()) {
            budget.poll().map_err(WalkError::Stopped)?;
            if std::ptr::eq(original.as_ref(), key) {
                return Ok(Some(node));
            }
        }
        Ok(None)
    };
    let mut parameter: Option<&'a CheckedSemanticNodeV2> = None;
    reach_term_with(
        &mut lookup,
        body,
        Some(name),
        &mut |node, budget| {
            budget.poll().map_err(WalkError::Stopped)?;
            if parameter_name(&node.body, bounds, storage).map_err(WalkError::Stopped)?
                == Some(name)
            {
                if parameter.is_some_and(|original| !std::ptr::eq(original, node)) {
                    return Err(WalkError::Duplicate);
                }
                parameter = Some(node);
            }
            Ok(())
        },
        &mut InputPreparation::new(bounds, storage, LOCUS),
    )
    .map_err(|error| match error {
        WalkError::Stopped(stop) => ProofRefusal::Stopped(stop),
        WalkError::Duplicate => Diagnostic::at(DiagnosticCode::DuplicateMember, original).into(),
        WalkError::Capacity => Diagnostic::at(DiagnosticCode::Capacity, original).into(),
        WalkError::Invalid => invalid().into(),
    })?;
    Ok(parameter.map(|node| &node.node_id))
}

enum WalkError {
    Stopped(Stop),
    Duplicate,
    Capacity,
    Invalid,
}

impl From<WireGraphPreparationError> for WalkError {
    fn from(error: WireGraphPreparationError) -> Self {
        match error {
            WireGraphPreparationError::Stopped(stop) => Self::Stopped(stop),
            WireGraphPreparationError::Allocation(_) | WireGraphPreparationError::SizeOverflow => {
                Self::Capacity
            }
            WireGraphPreparationError::NativeAllocation { requested, .. } => {
                Self::Stopped(Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: requested,
                }))
            }
            _ => Self::Invalid,
        }
    }
}
