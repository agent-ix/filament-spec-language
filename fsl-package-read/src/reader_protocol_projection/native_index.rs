// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native provisioning of the existing reader's borrowed identity index.
use super::*;
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::wire_id::WireGraphPreparationError;
use filament_contract_model::{
    CheckedTraversalBudget, CheckedTraversalCharge, NativeJoinLocus, NativeJoinLocusSource,
};

#[implements("FR-940-AC-67", "FR-940-AC-39")]
pub(super) fn diagnostic_failure(failure: InputPreparationFailure) -> WireGraphPreparationError {
    match failure {
        InputPreparationFailure::Codec(original) => original,
        _ => unreachable!("the diagnostic constructor does not borrow native admission"),
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-39")]
fn reserve(
    preparation: &mut InputPreparation<'_>,
    bytes: usize,
) -> Result<(), InputPreparationFailure> {
    preparation.charge(CheckedTraversalCharge::AllocationReservation {
        bytes,
        locus: NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "probability-expression-index",
        },
    })?;
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-39")]
pub(super) fn node(
    nodes: &BTreeMap<&CheckedNodeId, &CheckedSemanticNodeV2>,
    id: &CheckedNodeId,
    preparation: &mut InputPreparation<'_>,
) -> Result<(), InputPreparationFailure> {
    // BTreeMap's native insertion is indivisible. The complete original key
    // comparisons bound its search, before any comparison/copy/insertion.
    for candidate in nodes.keys() {
        crate::wire_id::compare_node_ids_native(candidate, id, preparation)?;
        crate::wire_id::compare_node_ids_native(candidate, id, preparation)?;
    }
    preparation.storage(2, 0)?;
    reserve(preparation, 256 + 2 * std::mem::size_of::<usize>())?;
    preparation.work(0)?;
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-39")]
pub(super) fn identity(
    ids: &std::collections::HashMap<NodeKey, &CheckedNodeId>,
    key: &NodeKey,
    preparation: &mut InputPreparation<'_>,
) -> Result<(), InputPreparationFailure> {
    crate::wire_id::admit_node_key_comparisons_native(key, ids.len(), preparation)?;
    preparation.work(1 + ids.len() as u128)?;
    preparation.storage(2, 0)?;
    reserve(preparation, 256 + 2 * std::mem::size_of::<usize>())?;
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-39")]
pub(super) fn room<T>(
    values: &mut Vec<T>,
    preparation: &mut InputPreparation<'_>,
) -> Result<(), InputPreparationFailure> {
    preparation.work(1)?;
    preparation.storage(1, std::mem::size_of::<T>() as u128)?;
    if values.len() == values.capacity() {
        let additional = values.len().max(1);
        let bytes = values
            .len()
            .checked_add(additional)
            .and_then(|length| length.checked_mul(std::mem::size_of::<T>()))
            .ok_or(WireGraphPreparationError::SizeOverflow)?;
        preparation.work(values.len() as u128)?;
        reserve(preparation, bytes)?;
        values
            .try_reserve_exact(additional)
            .map_err(WireGraphPreparationError::Allocation)?;
    }
    Ok(())
}
