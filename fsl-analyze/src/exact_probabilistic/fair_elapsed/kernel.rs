// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite endpoint graph in original reset-root indices, without wire keys.

use fsl_replay::ModelCheckLimit;
use ix_trace_rs::implements;

use super::proper::Context;
use super::{allocation_refusal, fault};
use crate::exact_probabilistic::reset_long_run::Source;
use crate::exact_probabilistic::unbounded::{same_action, Choice, Graph};
use crate::exact_probabilistic::{
    ExactProbLimits, MonitorVerdict, ProbEdge, ProbKey, ProbProduct, ProbStateId, ProductAction,
    ProductKind, ProductRefusal, ProductStop,
};

fn key(model: Vec<u8>) -> ProbKey {
    ProbKey {
        binding: None,
        activation_binding: None,
        model,
        monitor: None,
        accumulator: None,
        pending: None,
        certificate_state: None,
    }
}

/// An action's private tag separates one-sided interval laws from different
/// singleton laws at the same delay. It is not a scheduled identity or a
/// certificate state, and never leaves this numeric graph.
#[implements("FR-198-AC-11", "FR-922-AC-16", "FR-198-AC-15")]
pub(super) fn product(
    source: &Source,
    target: &[bool],
    limits: &ExactProbLimits,
    cx: &mut Context<'_>,
) -> Result<(ProbProduct, Vec<Vec<bool>>), ProductRefusal> {
    cx.step()?;
    if target.len() != source.states.len() || source.initial.len() != 1 {
        return Err(fault("root-kernel-domain"));
    }
    cx.reserve::<ProbKey>(source.states.len())?;
    cx.reserve::<Vec<bool>>(source.states.len())?;
    cx.reserve::<(ProbStateId, MonitorVerdict)>(source.states.len())?;
    let mut states = Vec::new();
    states
        .try_reserve_exact(source.states.len())
        .map_err(|_| allocation_refusal())?;
    let mut included = Vec::new();
    included
        .try_reserve_exact(source.states.len())
        .map_err(|_| allocation_refusal())?;
    let mut decided = Vec::new();
    decided
        .try_reserve_exact(source.states.len())
        .map_err(|_| allocation_refusal())?;
    let mut edges = Vec::new();
    for (from, root) in source.states.iter().enumerate() {
        cx.step()?;
        cx.reserve::<u8>(root.key.len())?;
        states.push(key(root.key.clone()));
        if target[from] {
            decided.push((ProbStateId(from), MonitorVerdict::Accept));
            included.push(Vec::new());
            continue;
        }
        let mut legal = Vec::new();
        for choice in &root.choices {
            cx.step()?;
            let mut endpoints = [
                Some((&choice.interval.lower, choice.interval.lower_closed)),
                None,
            ];
            if choice.interval.upper != choice.interval.lower {
                endpoints[1] = Some((&choice.interval.upper, choice.interval.upper_closed));
            }
            for (delay, closed) in endpoints.into_iter().flatten() {
                cx.step()?;
                cx.reserve::<bool>(1)?;
                legal
                    .try_reserve_exact(1)
                    .map_err(|_| allocation_refusal())?;
                let tag = legal.len().to_le_bytes();
                legal.push(closed);
                for draw in &choice.draws {
                    cx.step()?;
                    let [to] = draw.posts.as_slice() else {
                        return Err(fault("root-kernel-single-post"));
                    };
                    if *to >= source.states.len() {
                        return Err(fault("root-kernel-successor"));
                    }
                    if edges.len() >= limits.model.limits.max_transitions {
                        return Err(ProductRefusal::Stopped(ProductStop::Limit {
                            limit: ModelCheckLimit::ExactProbMaxTransitions,
                            value: u64::try_from(limits.model.limits.max_transitions)
                                .unwrap_or(u64::MAX),
                        }));
                    }
                    cx.value(&draw.probability)?;
                    cx.value(delay)?;
                    cx.reserve::<ProbEdge>(1)?;
                    cx.reserve::<ProbKey>(1)?;
                    cx.reserve::<u8>(tag.len())?;
                    for value in [&draw.probability, delay] {
                        cx.reserve::<u8>(
                            usize::try_from(value.max_part_bits().div_ceil(64).saturating_mul(16))
                                .unwrap_or(usize::MAX),
                        )?;
                    }
                    edges
                        .try_reserve_exact(1)
                        .map_err(|_| allocation_refusal())?;
                    edges.push(ProbEdge {
                        from: ProbStateId(from),
                        choice: ProductAction::PostState(Box::new(key(tag.to_vec()))),
                        action: None,
                        draw: None,
                        to: ProbStateId(*to),
                        probability: draw.probability.clone(),
                        elapsed: delay.clone(),
                        rewards: Vec::new(),
                    });
                }
            }
        }
        included.push(legal);
    }
    cx.reserve::<(
        u32,
        Option<fsl_eval::model_subject::ModelInstance>,
        ProbStateId,
    )>(1)?;
    Ok((
        ProbProduct {
            states,
            kind: ProductKind::Mdp,
            edges,
            initial: vec![(0, None, ProbStateId(source.initial[0]))],
            decided,
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        },
        included,
    ))
}

/// Borrow grouped endpoint edges without the legacy graph constructor's
/// unmetered allocations or probability reductions. The all-action scan owns
/// validation of their complete positive normalized laws.
#[implements("FR-198-AC-11", "FR-198-AC-15")]
pub(super) fn graph<'a>(
    product: &'a ProbProduct,
    cx: &mut Context<'_>,
) -> Result<Graph<'a>, ProductRefusal> {
    let mut choices = cx.filled(product.states.len(), Vec::<Choice<'a>>::new())?;
    for edge in &product.edges {
        cx.step()?;
        let row = choices
            .get_mut(edge.from.index())
            .ok_or_else(|| fault("root-kernel-source"))?;
        if !row.last().is_some_and(|action| {
            action
                .edges
                .first()
                .is_some_and(|first| same_action(&first.choice, &edge.choice))
        }) {
            cx.reserve::<Choice<'a>>(1)?;
            row.try_reserve_exact(1).map_err(|_| allocation_refusal())?;
            row.push(Choice { edges: Vec::new() });
        }
        let action = row.last_mut().ok_or_else(|| fault("root-kernel-action"))?;
        cx.reserve::<&ProbEdge>(1)?;
        action
            .edges
            .try_reserve_exact(1)
            .map_err(|_| allocation_refusal())?;
        action.edges.push(edge);
    }
    Ok(Graph { product, choices })
}
