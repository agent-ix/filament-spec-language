// SPDX-License-Identifier: AGPL-3.0-or-later
//! Specialize only closed assignments and total receiver predicates. All
//! unselected expressions remain with the already bound general relation.

use super::super::compile::CompiledClauses;
use super::{bind_clause_locals, lower_operation, pure_predicate, Action, BoundGuard};
use fsl_eval::simulation::model::compiled_rows::{
    MaskedWrite, NativeCompiledRows, NativeRowPredicates, RankCopy, RowAction,
};
use fsl_eval::simulation::{
    NativeClause, NativeKernelCompileError as Error, NativeKernelPreparationMeter,
    NativeKernelProviderFailure, NativeModelIr, NativeObservation,
};
use ix_trace_rs::implements;
use std::sync::Arc;

struct Predicates {
    code: CompiledClauses,
    bindings: Vec<BoundGuard>,
}

impl NativeRowPredicates for Predicates {
    fn evaluate(
        &self,
        entry: usize,
        row: &[u8],
        post: &[u8],
    ) -> Result<bool, NativeKernelProviderFailure> {
        let binding = self
            .bindings
            .get(entry)
            .ok_or(NativeKernelProviderFailure::MalformedOutput)?;
        self.code
            .evaluate(binding.entry, row, post, &binding.locals, binding.receiver)
            .map_err(|_| NativeKernelProviderFailure::Backend)
    }
}

fn select<'a>(
    clause: &'a NativeClause,
    phase: NativeObservation,
    selected: &mut Vec<&'a NativeClause>,
) -> Option<usize> {
    if !pure_predicate(clause, phase) {
        return None;
    }
    let index = selected.len();
    selected.push(clause);
    Some(index)
}

#[implements("FR-1097-AC-9", "FR-1097-AC-10")]
pub(in crate::native_model) fn compile_rows(
    ir: Arc<NativeModelIr>,
    meter: &mut dyn NativeKernelPreparationMeter,
) -> Result<Option<NativeCompiledRows>, Error> {
    let mut selected = Vec::new();
    let properties = ir
        .invariants
        .iter()
        .map(|clause| select(clause, NativeObservation::Current, &mut selected))
        .collect::<Vec<_>>();
    let guards = ir
        .operations
        .iter()
        .map(|op| {
            op.preconditions
                .iter()
                .map(|clause| select(clause, NativeObservation::Pre, &mut selected))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    // Only residual operations need post-state predicates. Fixed receivers
    // share a field schema, but each gets its own absolute write offsets.
    let Some(fields) = ir
        .layout
        .objects
        .first()
        .and_then(|o| o.variants.first())
        .map(|v| &v.fields)
    else {
        return Ok(None);
    };
    let mut pending = Vec::new();
    let filters = ir
        .operations
        .iter()
        .map(|op| {
            if ir.layout.bit_len > 64
                || !op.parameters.is_empty()
                || op.postconditions.is_empty()
                || lower_operation(op, fields, Action::default(), &mut pending).is_some()
                || !op
                    .postconditions
                    .iter()
                    .all(|c| pure_predicate(c, NativeObservation::Post))
            {
                return None;
            }
            op.postconditions
                .iter()
                .map(|clause| select(clause, NativeObservation::Post, &mut selected))
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Vec<_>>();
    let mut bindings = Vec::new();
    let mut actions = Vec::new();
    let mut invariants = Vec::new();
    let mut specialized = false;
    for (receiver, object) in ir.layout.objects.iter().enumerate() {
        meter.visit().map_err(|_| Error::PreparationStopped)?;
        let [variant] = object.variants.as_slice() else {
            return Ok(None);
        };
        let base = bindings.len();
        for (entry, clause) in selected.iter().enumerate() {
            let locals = bind_clause_locals(clause, None, &[], &ir, receiver as u64)
                .map_err(|_| Error::MalformedIr)?;
            bindings.push(BoundGuard {
                entry,
                receiver: receiver as u64,
                locals,
            });
        }
        invariants.push(
            properties
                .iter()
                .map(|p| p.map(|index| base + index))
                .collect(),
        );
        let mut row = Vec::new();
        for ((op, entries), filter) in ir.operations.iter().zip(&guards).zip(&filters) {
            let guards = entries
                .iter()
                .map(|entry| entry.map(|n| base + n))
                .collect();
            let write = if ir.layout.bit_len <= 64 {
                lower_operation(op, &variant.fields, Action::default(), &mut pending).map(
                    |action| MaskedWrite {
                        test_mask: action.guard.mask,
                        test: action.guard.value,
                        frame: action.write.mask,
                        literal: action.write.value,
                        copies: action
                            .copies
                            .into_iter()
                            .map(|copy| RankCopy {
                                source_mask: copy.source_mask,
                                source_shift: copy.source_shift,
                                destination_shift: copy.destination_shift,
                                bias: copy.bias,
                            })
                            .collect(),
                    },
                )
            } else {
                None
            };
            specialized |= write.is_some();
            let filters = filter
                .as_ref()
                .map(|ids| ids.iter().map(|id| base + id).collect());
            row.push(RowAction {
                guards,
                write,
                filters,
            });
        }
        actions.push(row);
    }
    if !specialized && selected.is_empty() {
        return Ok(None);
    }
    let code = CompiledClauses::predicates(&ir, meter, selected)?;
    Ok(Some(NativeCompiledRows {
        model: ir,
        actions,
        invariants,
        predicates: Box::new(Predicates { code, bindings }),
    }))
}
