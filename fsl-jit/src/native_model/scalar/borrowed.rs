// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generate code for independently checked total predicate sites.

use super::super::compile::CompiledClauses;
use super::super::provider::RunError;
use super::{bind_clause_locals, pure_predicate, BoundGuard};
use fsl_eval::simulation::model::predicate_kernel::{
    CompiledPredicateKernel, NativeCompiledPredicates, NativePredicateBatch,
};
use fsl_eval::simulation::{
    NativeKernelCompileError as Error, NativeKernelPreparationMeter, NativeKernelProviderFailure,
};
use ix_trace_rs::implements;
use std::sync::Arc;

struct PreparedPredicates {
    batch: Arc<NativePredicateBatch>,
    code: CompiledClauses,
    bindings: Vec<(usize, BoundGuard)>,
}

impl CompiledPredicateKernel for PreparedPredicates {
    fn binds(&self, batch: &Arc<NativePredicateBatch>, entry: usize, site: usize) -> bool {
        Arc::ptr_eq(batch, &self.batch)
            && self
                .bindings
                .get(entry)
                .is_some_and(|binding| binding.0 == site)
    }

    fn evaluate(
        &self,
        entry: usize,
        pre: &[u8],
        post: &[u8],
    ) -> Result<bool, NativeKernelProviderFailure> {
        let (_, binding) = self
            .bindings
            .get(entry)
            .ok_or(NativeKernelProviderFailure::MalformedOutput)?;
        self.code
            .evaluate(binding.entry, pre, post, &binding.locals, binding.receiver)
            .map_err(|_| NativeKernelProviderFailure::Backend)
    }
}

#[implements("FR-1097-AC-10")]
pub(in crate::native_model) fn compile_predicates(
    batch: Arc<NativePredicateBatch>,
    meter: &mut dyn NativeKernelPreparationMeter,
) -> Result<Option<NativeCompiledPredicates>, Error> {
    let ir = &batch.model;
    let mut entries = Vec::new();
    let mut bindings = Vec::new();
    let mut selected = Vec::new();
    let mut compiled = vec![None; ir.invariants.len()];
    for (position, site) in batch.sites.iter().enumerate() {
        meter.visit().map_err(|_| Error::PreparationStopped)?;
        let clause = ir.invariants.get(site.clause).ok_or(Error::MalformedIr)?;
        let object = ir
            .layout
            .objects
            .get(site.receiver)
            .ok_or(Error::MalformedIr)?;
        if object.variants.get(site.variant).is_none() {
            return Err(Error::MalformedIr);
        }
        if !pure_predicate(clause, site.phase) {
            entries.push(None);
            continue;
        }
        let receiver = u64::try_from(site.receiver).map_err(|_| Error::MalformedIr)?;
        let locals = match bind_clause_locals(clause, None, &[], ir, receiver) {
            Ok(locals) => locals,
            Err(RunError::Provider(NativeKernelProviderFailure::MalformedOutput)) => {
                entries.push(None);
                continue;
            }
            Err(RunError::Semantic(_) | RunError::Provider(_)) => return Err(Error::Backend),
        };
        let entry = *compiled[site.clause].get_or_insert_with(|| {
            selected.push(clause);
            selected.len() - 1
        });
        entries.push(Some(bindings.len()));
        bindings.push((
            position,
            BoundGuard {
                entry,
                receiver,
                locals,
            },
        ));
    }
    if selected.is_empty() {
        return Ok(None);
    }
    let bytes = u64::try_from(std::mem::size_of::<PreparedPredicates>())
        .ok()
        .and_then(|bytes| bytes.checked_add(table_bytes(&entries)?))
        .and_then(|bytes| bytes.checked_add(table_bytes(&bindings)?))
        .and_then(|bytes| {
            bindings.iter().try_fold(bytes, |bytes, (_, binding)| {
                bytes.checked_add(table_bytes(&binding.locals)?)
            })
        })
        .ok_or(Error::Backend)?;
    meter
        .retain_code(bytes)
        .map_err(|_| Error::PreparationStopped)?;
    let code = CompiledClauses::predicates(ir, meter, selected)?;
    Ok(Some(NativeCompiledPredicates {
        batch: Arc::clone(&batch),
        entries,
        predicates: Box::new(PreparedPredicates {
            batch,
            code,
            bindings,
        }),
    }))
}

fn table_bytes<T>(table: &Vec<T>) -> Option<u64> {
    u64::try_from(table.capacity().checked_mul(std::mem::size_of::<T>())?).ok()
}
