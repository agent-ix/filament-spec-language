// SPDX-License-Identifier: AGPL-3.0-or-later
//! A scalar stationary quotient of the bounded probability recurrence.

use std::collections::BTreeMap;

use super::{
    is_negative, reserve, topological_order, FhError, Integer, ItemExec, MonitorVerdict,
    ProbProduct, ProbStateId, ProductKind, Q,
};
use ix_trace_rs::implements;

/// Compute bounded DTMC root probabilities when all nonzero continuations
/// form layers with a common survival probability. Each such layer has value
/// `mass^depth`: its successful transitions end in the preceding layer, and
/// all other transitions have value zero. Destinations in the same layer can
/// share a value even when the product retains distinct states and occurrences.
///
/// Returns `None` when ordinary backward induction is needed, including
/// products that only fit the configured bounds in interval arithmetic.
///
/// # Errors
/// Refuses malformed state references, missing actions, incorrect row masses
/// and stops observed while validating or evaluating the quotient.
#[implements("FR-197-AC-3", "FR-203-AC-42")]
pub fn stationary_bounded_roots(
    product: &ProbProduct,
    max_rational_bits: u64,
    item: &ItemExec<'_>,
) -> Result<Option<Vec<Q>>, FhError> {
    if product.kind != ProductKind::Dtmc {
        return Ok(None);
    }
    let (order, _order_lease) = match topological_order(product, item) {
        Ok(order) => order,
        Err(FhError::Cycle) => return Ok(None),
        Err(error) => return Err(error),
    };
    let count = product.states.len();
    let _lease = reserve(
        item,
        count
            .saturating_mul(std::mem::size_of::<Layer>())
            .saturating_add(
                product
                    .initial
                    .len()
                    .saturating_mul(std::mem::size_of::<Q>()),
            ),
    )?;
    let mut layers = vec![Layer::Unknown; count];
    for (state, verdict) in &product.decided {
        let layer = layers.get_mut(state.index()).ok_or(FhError::InvalidState)?;
        *layer = match verdict {
            MonitorVerdict::Accept => Layer::Surviving(0),
            MonitorVerdict::Reject => Layer::Rejecting,
        };
    }
    let mut stationary_mass = None;
    let mut max_depth = 0;
    for state in order.into_iter().rev() {
        item.visit()?;
        if layers[state.index()] != Layer::Unknown {
            continue;
        }
        let Some(layer) = classify_row(product, state, &layers, &mut stationary_mass, item)? else {
            return Ok(None);
        };
        if let Layer::Surviving(depth) = layer {
            max_depth = max_depth.max(depth);
        }
        layers[state.index()] = layer;
    }
    let one = item.one()?;
    let zero = item.zero()?;
    let mass = stationary_mass.as_ref().unwrap_or(&one);
    let unit_mass = super::is_one(mass);
    let bit_bound = max_rational_bits.min(item.bounds().limits().integer_bits);
    // Reduced parts remain coprime when powered. This upper bound covers
    // every layer, including a deepest layer whose value is not an output.
    let required = if unit_mass {
        1
    } else {
        mass.max_part_bits().saturating_mul(max_depth)
    };
    if required > bit_bound {
        return Ok(None);
    }
    let mut powers = BTreeMap::new();
    powers.insert(0, one.clone());
    let mut values = Vec::with_capacity(product.initial.len());
    for (_, _, state) in &product.initial {
        item.visit()?;
        let value = match layers[state.index()] {
            Layer::Unknown => return Err(FhError::InvalidState),
            Layer::Rejecting => zero.clone(),
            Layer::Surviving(_) if unit_mass => one.clone(),
            Layer::Surviving(depth) => {
                if let Some(value) = powers.get(&depth) {
                    value.clone()
                } else {
                    let value = item.kernel(mass.pow(&Integer::from(depth), item.bounds()))?;
                    let value = item.copy(&value)?;
                    powers.insert(depth, value.clone());
                    value
                }
            }
        };
        values.push(value);
    }
    Ok(Some(values))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Layer {
    Unknown,
    Rejecting,
    Surviving(u64),
}

fn classify_row(
    product: &ProbProduct,
    state: ProbStateId,
    layers: &[Layer],
    stationary_mass: &mut Option<Q>,
    item: &ItemExec<'_>,
) -> Result<Option<Layer>, FhError> {
    let edges = product.outgoing(state);
    if edges.is_empty() {
        return Err(FhError::MissingAction);
    }
    let mut total_mass = item.zero()?;
    let mut survival_mass = item.zero()?;
    let mut previous_depth = None;
    let mut compatible = true;
    for edge in edges {
        item.visit()?;
        if is_negative(&edge.probability) {
            return Err(FhError::InvalidProbability);
        }
        if edge.probability.is_zero() {
            continue;
        }
        total_mass = item.add(&total_mass, &edge.probability)?;
        match layers[edge.to.index()] {
            Layer::Unknown => return Err(FhError::InvalidState),
            Layer::Rejecting => {}
            Layer::Surviving(depth) => {
                compatible &= previous_depth.is_none_or(|previous| previous == depth);
                previous_depth = Some(depth);
                survival_mass = item.add(&survival_mass, &edge.probability)?;
            }
        }
    }
    if !super::is_one(&total_mass) {
        return Err(FhError::InvalidProbability);
    }
    let Some(previous_depth) = previous_depth else {
        return Ok(Some(Layer::Rejecting));
    };
    if !compatible
        || stationary_mass
            .as_ref()
            .is_some_and(|mass| *mass != survival_mass)
    {
        return Ok(None);
    }
    if stationary_mass.is_none() {
        *stationary_mass = Some(survival_mass);
    }
    let depth = previous_depth.checked_add(1).ok_or(FhError::InvalidState)?;
    Ok(Some(Layer::Surviving(depth)))
}
