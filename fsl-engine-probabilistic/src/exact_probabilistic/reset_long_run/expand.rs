// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's three-stage causal expansion of actual reset positions.

use crate::exact_probabilistic::{Rewards, Sid, Values, Q};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::model_subject::ModelInstance;
use fsl_replay_base::product_action::ProbabilityProductKey;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

use super::{limit, Admission, BuildError, BuildResult, Draw, Interval, MacroChoice, Source};
use crate::exact_probabilistic::{
    ExactProbLimits, MonitorVerdict, ProbEdge, ProbKey, ProbProduct, ProbStateId, ProductAction,
    ProductKind,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EndpointSide {
    Lower,
    Upper,
    Point,
}

/// Inputs to the wire owner. No key bytes establish source semantics.
pub enum Stage<'a> {
    Reset {
        held: bool,
    },
    Endpoint {
        held: bool,
        source: &'a ProbabilityProductKey,
        choice: &'a MacroChoice,
        side: EndpointSide,
    },
    Draw {
        held: bool,
        source: &'a ProbabilityProductKey,
        choice: &'a MacroChoice,
        side: EndpointSide,
        draw: &'a Draw,
    },
    Lock {
        held: bool,
        source: &'a ProbabilityProductKey,
        delay: &'a Q,
    },
}

pub struct Endpoint {
    pub root: ProbStateId,
    pub interval: Interval,
    pub side: EndpointSide,
}

pub struct Expanded {
    pub product: ProbProduct,
    /// B keys determine exactly which selected R choices need anchors.
    pub endpoints: BTreeMap<ProbStateId, Endpoint>,
    /// Full nonrandom identity at B, including opaque clock selectors.
    pub identities: BTreeMap<ProbStateId, ModelTransition>,
}

/// Exact row/edge admission size, before allocating the expanded product.
#[implements("FR-204-AC-45")]
pub fn expanded_shape(source: &Source) -> Option<(usize, usize)> {
    let mut states = source.states.len();
    let mut edges = 0_usize;
    for root in &source.states {
        if root.terminal.is_some() {
            continue;
        }
        for choice in &root.choices {
            let endpoints: usize = if choice.interval.lower == choice.interval.upper {
                1
            } else {
                2
            };
            states = states
                .checked_add(endpoints.checked_mul(1_usize.checked_add(choice.draws.len())?)?)?;
            let posts = choice
                .draws
                .iter()
                .try_fold(0_usize, |count, draw| count.checked_add(draw.posts.len()))?;
            edges = edges.checked_add(
                endpoints.checked_mul(
                    1_usize
                        .checked_add(choice.draws.len())?
                        .checked_add(posts)?,
                )?,
            )?;
        }
        if root.lock.is_some() {
            states = states.checked_add(1)?;
            edges = edges.checked_add(1)?;
        }
    }
    Some((states, edges))
}

/// Expand one over-binding. `make_key` calls shared wire codecs with the
/// independently derived places/control; it never reconstructs the graph.
#[allow(clippy::too_many_arguments)]
#[implements("FR-196-AC-25", "FR-204-AC-41", "FR-204-AC-44")]
pub fn expand<'ctx, Funding: crate::exact_probabilistic::route::ProbabilityFundingCore<'ctx>>(
    source: &Source,
    held: &[bool],
    binding: Option<ModelInstance>,
    make_key: &mut dyn FnMut(
        usize,
        Stage<'_>,
        &mut Funding,
    ) -> BuildResult<ProbabilityProductKey>,
    limits: &ExactProbLimits,
    funding: &mut Funding,
) -> BuildResult<Expanded> {
    if held.len() != source.states.len() {
        // every actual position needs one held truth.
        return Err(BuildError::OutsideStage);
    }
    let mut budget: Admission<'_, 'ctx, Funding> = Admission {
        limits,
        funding,
        retained: 0,
        context: std::marker::PhantomData,
    };
    let zero = budget.item().zero()?;
    let one = budget.item().one()?;
    let no_rewards = budget.item().boxed(Vec::new())?;
    let mut product = ProbProduct {
        states: Vec::new(),
        kind: ProductKind::Mdp,
        edges: Vec::new(),
        initial: Vec::new(),
        decided: Vec::new(),
        labels: Vec::new(),
        fairness_operations: Vec::new(),
        fairness: Vec::new(),
    };
    for (source_id, state) in source.states.iter().enumerate() {
        let key = make_key(
            source_id,
            Stage::Reset {
                held: held[source_id],
            },
            budget.funding,
        )?;
        let id = admit(
            &mut product,
            key,
            binding.clone(),
            held[source_id],
            &mut budget,
        )?;
        if let Some(idle) = state.terminal {
            product.decided.push((
                id,
                if idle && held[source_id] {
                    MonitorVerdict::Accept
                } else {
                    MonitorVerdict::Reject
                },
            ));
        }
    }
    for (index, source_id) in source.initial.iter().copied().enumerate() {
        product.initial.push((
            u32::try_from(index)
                .map_err(|_| limit(ModelCheckLimit::ExactProbMaxStates, u64::MAX))?,
            binding.clone(),
            ProbStateId(source_id),
        ));
    }
    let mut endpoints = BTreeMap::new();
    let mut identities = BTreeMap::new();
    for (source_id, state) in source.states.iter().enumerate() {
        if state.terminal.is_some() {
            continue;
        }
        let root = ProbStateId(source_id);
        let root_key = wire_key(&product.states[source_id])?.clone();
        for choice in &state.choices {
            let sides = if choice.interval.lower == choice.interval.upper {
                vec![EndpointSide::Point]
            } else {
                vec![EndpointSide::Lower, EndpointSide::Upper]
            };
            for side in sides {
                let elapsed = match side {
                    EndpointSide::Lower | EndpointSide::Point => choice.interval.lower.clone(),
                    EndpointSide::Upper => choice.interval.upper.clone(),
                };
                let key = make_key(
                    source_id,
                    Stage::Endpoint {
                        held: held[source_id],
                        source: &root_key,
                        choice,
                        side,
                    },
                    budget.funding,
                )?;
                let boundary = admit(
                    &mut product,
                    key,
                    binding.clone(),
                    held[source_id],
                    &mut budget,
                )?;
                budget.reserve(choice.scheduled.retained_bytes())?;
                budget.reserve(std::mem::size_of::<Endpoint>())?;
                budget.scalar(&choice.interval.lower)?;
                budget.scalar(&choice.interval.upper)?;
                identities.insert(boundary, choice.scheduled.clone());
                endpoints.insert(
                    boundary,
                    Endpoint {
                        root,
                        interval: choice.interval.clone(),
                        side,
                    },
                );
                let select =
                    ProductAction::PostState(Box::new(product.states[boundary.index()].clone()));
                edge(
                    &mut product,
                    EdgeEnds {
                        from: root,
                        to: boundary,
                    },
                    select,
                    EdgeLabel {
                        probability: one.clone(),
                        elapsed,
                        action: None,
                        draw: None,
                        rewards: no_rewards.clone(),
                    },
                    &mut budget,
                )?;
                for draw in &choice.draws {
                    let key = make_key(
                        source_id,
                        Stage::Draw {
                            held: held[source_id],
                            source: &root_key,
                            choice,
                            side,
                            draw,
                        },
                        budget.funding,
                    )?;
                    let pending = admit(
                        &mut product,
                        key,
                        binding.clone(),
                        held[source_id],
                        &mut budget,
                    )?;
                    edge(
                        &mut product,
                        EdgeEnds {
                            from: boundary,
                            to: pending,
                        },
                        ProductAction::Identity(choice.identity.clone()),
                        EdgeLabel {
                            probability: draw.probability.clone(),
                            elapsed: zero.clone(),
                            action: Some(choice.identity.clone()),
                            draw: Some(draw.random.clone()),
                            rewards: no_rewards.clone(),
                        },
                        &mut budget,
                    )?;
                    for target in &draw.posts {
                        let post = ProbStateId(*target);
                        let select = ProductAction::PostState(Box::new(
                            product.states[post.index()].clone(),
                        ));
                        edge(
                            &mut product,
                            EdgeEnds {
                                from: pending,
                                to: post,
                            },
                            select,
                            EdgeLabel {
                                probability: one.clone(),
                                elapsed: zero.clone(),
                                action: None,
                                draw: None,
                                rewards: no_rewards.clone(),
                            },
                            &mut budget,
                        )?;
                    }
                }
            }
        }
        if let Some(delay) = &state.lock {
            let key = make_key(
                source_id,
                Stage::Lock {
                    held: held[source_id],
                    source: &root_key,
                    delay,
                },
                budget.funding,
            )?;
            let lock = admit(
                &mut product,
                key,
                binding.clone(),
                held[source_id],
                &mut budget,
            )?;
            product.decided.push((lock, MonitorVerdict::Reject));
            let select = ProductAction::PostState(Box::new(product.states[lock.index()].clone()));
            edge(
                &mut product,
                EdgeEnds {
                    from: root,
                    to: lock,
                },
                select,
                EdgeLabel {
                    probability: one.clone(),
                    elapsed: delay.clone(),
                    action: None,
                    draw: None,
                    rewards: no_rewards.clone(),
                },
                &mut budget,
            )?;
        }
    }
    // ProbProduct's relation owner groups all equal semantic choices in one
    // source block. Preserve draw order within the single B identity choice.
    product.edges.sort_by_key(|edge| edge.from);
    Ok(Expanded {
        product,
        endpoints,
        identities,
    })
}

fn wire_key(key: &ProbKey) -> BuildResult<&ProbabilityProductKey> {
    key.certificate_state
        .as_ref()
        .ok_or(BuildError::OutsideStage)
}

#[implements("FR-204-AC-45")]
fn admit<'borrow, 'ctx, Funding>(
    product: &mut ProbProduct,
    key: ProbabilityProductKey,
    binding: Option<ModelInstance>,
    held: bool,
    budget: &mut Admission<'borrow, 'ctx, Funding>,
) -> BuildResult<ProbStateId>
where
    Funding: crate::exact_probabilistic::route::ProbabilityFundingCore<'ctx>,
{
    let count = u64::try_from(product.states.len())
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    if count > u64::try_from(budget.limits.model.limits.max_states).unwrap_or(u64::MAX) {
        return Err(limit(
            ModelCheckLimit::ExactProbMaxStates,
            u64::try_from(budget.limits.model.limits.max_states).unwrap_or(u64::MAX),
        ));
    }
    budget.reserve(
        std::mem::size_of::<ProbKey>().saturating_add(key.as_bytes().len().saturating_mul(2)),
    )?;
    let id = ProbStateId(product.states.len());
    product.states.push(ProbKey {
        binding,
        model: key.as_bytes().to_vec(),
        activation_binding: None,
        monitor: None,
        accumulator: None,
        pending: None,
        certificate_state: Some(key),
    });
    product.labels.push(vec![held]);
    Ok(id)
}

/// The two product states an edge joins.
struct EdgeEnds {
    from: ProbStateId,
    to: ProbStateId,
}

/// What a product edge carries besides its endpoints and choice.
struct EdgeLabel {
    probability: Q,
    elapsed: Q,
    action: Option<Sid>,
    draw: Option<Values>,
    rewards: Rewards,
}

#[implements("FR-204-AC-45")]
fn edge<'borrow, 'ctx, Funding>(
    product: &mut ProbProduct,
    ends: EdgeEnds,
    choice: ProductAction,
    label: EdgeLabel,
    budget: &mut Admission<'borrow, 'ctx, Funding>,
) -> BuildResult<()>
where
    Funding: crate::exact_probabilistic::route::ProbabilityFundingCore<'ctx>,
{
    let EdgeEnds { from, to } = ends;
    let EdgeLabel {
        probability,
        elapsed,
        action,
        draw,
        rewards,
    } = label;
    let count = u64::try_from(product.edges.len())
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    if count > u64::try_from(budget.limits.model.limits.max_transitions).unwrap_or(u64::MAX) {
        return Err(limit(
            ModelCheckLimit::ExactProbMaxTransitions,
            u64::try_from(budget.limits.model.limits.max_transitions).unwrap_or(u64::MAX),
        ));
    }
    budget.reserve(std::mem::size_of::<ProbEdge>())?;
    budget.scalar(&probability)?;
    budget.scalar(&elapsed)?;
    product.edges.push(ProbEdge {
        from,
        choice,
        action,
        draw,
        to,
        probability,
        elapsed,
        rewards,
    });
    Ok(())
}
