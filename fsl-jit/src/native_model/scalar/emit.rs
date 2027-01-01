// SPDX-License-Identifier: AGPL-3.0-or-later
//! Visit ordered action positions directly on a packed predecessor.

use super::Plan;
use fsl_eval::simulation::NativeKernelProviderFailure;
use ix_trace_rs::implements;

/// Lend each visited position in prepared order, including disabled positions.
/// An enabled self-loop lends the predecessor word. Returning false from `emit`
/// counts the current position and stops before evaluating the next guard.
#[implements("FR-1070-AC-1")]
pub(super) fn visit(
    plan: &Plan<'_>,
    parent: u64,
    emit: &mut dyn FnMut(u32, Option<u64>) -> bool,
) -> Result<u32, NativeKernelProviderFailure> {
    let bytes = parent.to_le_bytes();
    'actions: for (index, action) in plan.actions.iter().enumerate() {
        let index = index as u32;
        for predicate in &action.predicates {
            if !plan
                .model
                .clauses
                .evaluate(
                    predicate.entry,
                    &bytes,
                    &bytes,
                    &predicate.locals,
                    predicate.receiver,
                )
                .map_err(|_| NativeKernelProviderFailure::Backend)?
            {
                if !emit(index, None) {
                    return Ok(index + 1);
                }
                continue 'actions;
            }
        }
        if parent & action.guard.mask != action.guard.value {
            if !emit(index, None) {
                return Ok(index + 1);
            }
            continue;
        }

        let mut successor = (parent & !action.write.mask) | action.write.value;
        // Copy operands always come from the predecessor, even for a swap.
        for copy in &action.copies {
            let rank = (parent & copy.source_mask) >> copy.source_shift;
            successor |= (rank + copy.bias) << copy.destination_shift;
        }
        if !emit(index, Some(successor)) {
            return Ok(index + 1);
        }
    }
    Ok(plan.actions.len() as u32)
}
