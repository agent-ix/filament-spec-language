// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement of values established by the exact product solver.

use filament_checked::model::probabilistic::Bound;
use filament_exact::{ObjectReference, Rational};
use fsl_replay::{
    BoundsExploration, BoundsMethod, ClaimBinding, ExactBound, ExactEntry, ExactOrBounds,
    ExactRational, Extremum, ProofBasis,
};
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

/// A rejecting completion provides a lower end for the source objective.
/// Keep each root's lower end and use the objective's universal upper bound.
#[implements("FR-1042-AC-11", "FSpec-FR-411-AC-8")]
pub(super) fn partial_lower_basis(
    basis: ProofBasis,
    method: BoundsMethod,
    exec: &ItemExec<'_>,
) -> Step<ProofBasis> {
    let (lower, entries) = match basis {
        ProofBasis::ExactValue { value, entries, .. } => (value, entries),
        ProofBasis::ValueBounds { lower, entries, .. } => (lower, entries),
        _ => return stop(broken()),
    };
    let one = match exec.one() {
        Ok(one) => one,
        Err(Fail::Stopped(record)) => return stop(stopped(&record)),
        Err(Fail::Kernel(_)) => return stop(broken()),
    };
    let upper = || rational(&one, exec).map(ExactBound::Finite);
    let entries = entries
        .into_iter()
        .map(|entry| {
            let lower = match entry.value {
                ExactOrBounds::Exact { value } => value,
                ExactOrBounds::Bounds { lower, .. } => lower,
            };
            Ok(ExactEntry {
                value: ExactOrBounds::Bounds {
                    lower,
                    upper: upper()?,
                },
                ..entry
            })
        })
        .collect::<Step<Vec<_>>>()?;
    Ok(ProofBasis::ValueBounds {
        lower,
        upper: upper()?,
        method,
        exploration: BoundsExploration::Partial,
        entries,
        reductions: Vec::new(),
    })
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
    let part = ProductValues {
        product,
        values,
        reference: binding.map(|binding| &binding.reference),
    };
    if product
        .initial
        .iter()
        .any(|(_, instance, _)| instance.as_ref() != binding.map(|binding| &binding.instance))
    {
        return stop(broken());
    }
    product_parts_basis(std::iter::once(part), bound, extremum, exec)?
        .ok_or_else(|| Box::new(broken()))
}

/// The solved values for one projection of the subject's initial stream.
pub(super) struct ProductValues<'a> {
    pub product: &'a ProbProduct,
    pub values: &'a [ExtRational],
    pub reference: Option<&'a ObjectReference>,
}

/// Settle unconditional finite values from the solver's original products.
/// Each product covers one binding over the same ordered initial stream.
#[implements("FR-203-AC-8", "FR-203-AC-23", "FR-203-AC-24")]
pub(super) fn product_parts_basis<'a>(
    parts: impl IntoIterator<Item = ProductValues<'a>>,
    bound: &Bound,
    extremum: Option<Extremum>,
    exec: &ItemExec<'_>,
) -> Step<Option<ProofBasis>> {
    let mut entries = Vec::new();
    let mut worst: Option<&Rational> = None;
    let mut initial_count = None;
    for ProductValues {
        product,
        values,
        reference,
    } in parts
    {
        if values.len() != product.states.len()
            || initial_count.is_some_and(|count| count != product.initial.len())
        {
            return stop(broken());
        }
        initial_count = Some(product.initial.len());
        if entries.try_reserve(product.initial.len()).is_err() {
            return stop(EngineReport::Exact(Box::new(
                ExactReport::ResourceExhausted,
            )));
        }
        let expected_instance = product
            .initial
            .first()
            .and_then(|(_, instance, _)| instance.as_ref());
        if expected_instance.is_some() != reference.is_some() {
            return stop(broken());
        }
        for (position, (initial, instance, state)) in product.initial.iter().enumerate() {
            if usize::try_from(*initial).ok() != Some(position)
                || instance.as_ref() != expected_instance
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
            if !holds(bound, value, exec)? {
                return Ok(None);
            }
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
                binding: reference.cloned(),
                instance: None,
                value: ExactOrBounds::Exact {
                    value: rational(value, exec)?,
                },
                extremum,
            });
        }
    }
    let Some(value) = worst else {
        return stop(broken());
    };
    entries.sort_by_key(|entry| entry.initial);
    Ok(Some(ProofBasis::ExactValue {
        value: rational(value, exec)?,
        entries,
        reductions: Vec::new(),
    }))
}

pub(super) fn holds(bound: &Bound, value: &Rational, exec: &ItemExec<'_>) -> Step<bool> {
    Ok(match bound {
        Bound::AtLeast(threshold) => !compare(exec, value, threshold)?.is_lt(),
        Bound::AtMost(threshold) => !compare(exec, value, threshold)?.is_gt(),
    })
}
