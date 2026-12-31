// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement of values established by the exact product solver.

use filament_checked::model::probabilistic::Bound;
use filament_exact::Rational;
use fsl_replay::{ClaimBinding, ExactEntry, ExactOrBounds, ExactRational, Extremum, ProofBasis};
use ix_trace_rs::implements;

use super::{
    arithmetic, broken, retain_proof_basis, stop, stopped, EngineReport, ExactReport, ExtRational,
    Fail, ItemExec, ModelSystem, ProbProduct, Step,
};

pub(super) fn proof(
    basis: ProofBasis,
    system: &ModelSystem<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match retain_proof_basis(&basis, system, exec) {
        Ok(output) => EngineReport::Exact(Box::new(ExactReport::NativeProved { basis, output })),
        Err(report) => *report,
    }
}

pub(super) fn rational(value: &Rational, exec: &ItemExec<'_>) -> Step<ExactRational> {
    let result = arithmetic::owned_copy(exec, value).and_then(|value| {
        ExactRational::new(value, exec.bounds(), exec.storage()).map_err(|error| exec.fail(error))
    });
    match result {
        Ok(value) => Ok(value),
        Err(Fail::Stopped(record)) => stop(stopped(&record)),
        Err(Fail::Kernel(_)) => stop(broken()),
    }
}

pub(super) fn compare(
    exec: &ItemExec<'_>,
    left: &Rational,
    right: &Rational,
) -> Step<std::cmp::Ordering> {
    match arithmetic::compare(exec, left, right) {
        Ok(ordering) => Ok(ordering),
        Err(Fail::Stopped(record)) => stop(stopped(&record)),
        Err(Fail::Kernel(_)) => stop(broken()),
    }
}

/// Retain one value for each root of a complete product with a single binding.
/// The product builder enumerates the initial stream, including generated roots.
#[implements("FR-203-AC-8", "FR-203-AC-23", "FR-203-AC-24")]
pub(super) fn product_value_basis(
    product: &ProbProduct,
    values: &[ExtRational],
    binding: Option<&ClaimBinding>,
    bound: &Bound,
    extremum: Option<Extremum>,
    exec: &ItemExec<'_>,
) -> Step<ProofBasis> {
    if values.len() != product.states.len() {
        return stop(broken());
    }
    let mut entries = Vec::new();
    if entries.try_reserve_exact(product.initial.len()).is_err() {
        return stop(EngineReport::Exact(Box::new(
            ExactReport::ResourceExhausted,
        )));
    }
    let mut worst: Option<&Rational> = None;
    for (position, (initial, instance, state)) in product.initial.iter().enumerate() {
        if usize::try_from(*initial).ok() != Some(position)
            || instance.as_ref() != binding.map(|binding| &binding.instance)
            || product
                .states
                .get(state.index())
                .is_none_or(|key| key.binding != *instance || key.activation_binding.is_some())
        {
            return stop(broken());
        }
        let Some(ExtRational::Finite(value)) = values.get(state.index()) else {
            return stop(broken());
        };
        let replace = match worst {
            Some(previous) => {
                let ordering = compare(exec, value, previous)?;
                match bound {
                    Bound::AtLeast(_) => ordering.is_lt(),
                    Bound::AtMost(_) => ordering.is_gt(),
                }
            }
            None => true,
        };
        if replace {
            worst = Some(value);
        }
        entries.push(ExactEntry {
            initial: *initial,
            binding: binding.map(|binding| binding.reference.clone()),
            instance: None,
            value: ExactOrBounds::Exact {
                value: rational(value, exec)?,
            },
            extremum,
        });
    }
    let Some(value) = worst else {
        return stop(broken());
    };
    Ok(ProofBasis::ExactValue {
        value: rational(value, exec)?,
        entries,
        reductions: Vec::new(),
    })
}
