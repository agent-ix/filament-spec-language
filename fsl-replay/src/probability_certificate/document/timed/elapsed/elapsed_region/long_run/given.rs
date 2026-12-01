// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original finite Given laws before free completion or any physical wait.

use super::{physical_choices, physical_templates, unavailable, Budget, Error, Frame};
use crate::{ClockPlace, Schedule};
use filament_exact::{Integer, Rational};
use fsl_eval::simulation::model::TimedSystem;
use ix_trace_rs::implements;
use num_traits::ToPrimitive;

pub(super) struct Racer {
    pub(super) schedule: Schedule,
    pub(super) support: Vec<(u64, Rational)>,
}

/// Exact integer delay on the independently reconstructed full source LCD.
/// Geometry remains owned by CheckerRegion; no rounded valuation is read as
/// source enabledness. This is also used for original window conditioning.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn after_integral_delay(
    frame: &Frame,
    timed: &TimedSystem<'_, '_>,
    ticks: u64,
    scale: u64,
    caps: &[u64],
    budget: &mut Budget<'_>,
) -> Result<Option<Frame>, Error> {
    let delay =
        Rational::new(Integer::from(ticks), Integer::from(scale)).map_err(|_| unavailable())?;
    let point = frame.physical(timed, scale, budget)?;
    budget.work(1)?;
    if timed
        .delay(&point, &delay)
        .map_err(super::reset_long_run::timed_stop)?
        .is_none()
    {
        return Ok(None);
    }
    let mut live_caps = frame
        .live_slots
        .iter()
        .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
        .collect::<Result<Vec<_>, _>>()?;
    if let Some(bound) = frame.commit {
        live_caps.push(bound.checked_add(1).ok_or_else(unavailable)?);
    }
    budget.retain(live_caps.len().saturating_mul(192))?;
    let values = frame.region.representative(scale).ok_or_else(unavailable)?;
    let mut after = Vec::with_capacity(values.len());
    for value in values {
        budget.work(1)?;
        let value = crate::probability_certificate::document::arithmetic(
            filament_exact::RationalArithmetic::Add(&value, &delay),
            budget.meter,
            budget.cancel,
        )?;
        crate::probability_certificate::document::check_scalar(&value, budget.limits)?;
        after.push(value);
    }
    let region =
        super::CheckerRegion::from_valuation(&after, &live_caps, scale).ok_or_else(unavailable)?;
    if frame.corner.len() != live_caps.len() {
        return Err(unavailable());
    }
    let corner = frame
        .corner
        .iter()
        .zip(&live_caps)
        .map(|(coordinate, cap)| {
            coordinate
                .checked_add(ticks)
                .map(|value| value.min(cap - 1))
                .ok_or_else(unavailable)
        })
        .collect::<Result<Vec<_>, _>>()?;
    if !region.closure_vertices().contains(&corner) {
        return Err(unavailable());
    }
    let after = Frame {
        state: frame.state.clone(),
        live_slots: frame.live_slots.clone(),
        region,
        corner,
        commit: frame.commit,
    };
    if !after.lawful_region(timed, scale, budget)? {
        return Err(unavailable());
    }
    Ok(Some(after))
}

/// Each original scheduled identity is conditioned on its OWN complete
/// no-operation window, retaining every positive support point. Current
/// argument draws/posts are reconstructed at the delayed actual region;
/// they are not sampled during this public Given draw.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn conditioned_racers(
    ready: &Frame,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    caps: &[u64],
    budget: &mut Budget<'_>,
) -> Result<Vec<Racer>, Error> {
    if ready.commit.is_some() {
        return Err(unavailable());
    }
    if timed.system().input().probabilistic.delays().is_empty() {
        return Ok(Vec::new());
    }
    let templates = physical_templates(ready, timed, budget)?;
    let mut racers = Vec::new();
    for template in templates {
        budget.work(1)?;
        let Some(declaration) =
            timed
                .system()
                .input()
                .probabilistic
                .delays()
                .iter()
                .find(|declaration| {
                    let operation = declaration.operation();
                    timed
                        .system()
                        .operation_text(operation.declaring().clone(), operation.name())
                        == Some(template.identity.operation.as_str())
                })
        else {
            continue;
        };
        let filament_checked::model::probabilistic::DelayDistribution::Discrete(support) =
            declaration.distribution()
        else {
            return Err(unavailable());
        };
        let mut eligible = Vec::new();
        let mut mass = Rational::from_integer(Integer::from(0_u64));
        for (delay, probability) in support {
            budget.work(1)?;
            crate::probability_certificate::document::check_scalar(probability, budget.limits)?;
            if probability < &Rational::from_integer(Integer::from(0_u64)) {
                return Err(unavailable());
            }
            if probability.is_zero() {
                continue;
            }
            let ticks = budget
                .ticks(delay, scale)?
                .as_big()
                .to_u64()
                .ok_or_else(unavailable)?;
            let Some(frame) = after_integral_delay(ready, timed, ticks, scale, caps, budget)?
            else {
                continue;
            };
            if !physical_choices(&frame, timed, scale, budget)?
                .iter()
                .any(|choice| choice.schedule == template.schedule)
            {
                continue;
            }
            budget.retain(std::mem::size_of::<(u64, Rational)>())?;
            mass = crate::probability_certificate::document::arithmetic(
                filament_exact::RationalArithmetic::Add(&mass, probability),
                budget.meter,
                budget.cancel,
            )?;
            crate::probability_certificate::document::check_scalar(&mass, budget.limits)?;
            eligible.push((ticks, probability.clone()));
        }
        if eligible.is_empty() {
            continue;
        }
        eligible.sort_by_key(|(ticks, _)| *ticks);
        let mut normalized: Vec<(u64, Rational)> = Vec::new();
        for (ticks, probability) in eligible {
            let probability = crate::probability_certificate::document::arithmetic(
                filament_exact::RationalArithmetic::Divide(&probability, &mass),
                budget.meter,
                budget.cancel,
            )?;
            crate::probability_certificate::document::check_scalar(&probability, budget.limits)?;
            if let Some((last_tick, last_probability)) = normalized.last_mut() {
                if *last_tick == ticks {
                    *last_probability = crate::probability_certificate::document::arithmetic(
                        filament_exact::RationalArithmetic::Add(last_probability, &probability),
                        budget.meter,
                        budget.cancel,
                    )?;
                    crate::probability_certificate::document::check_scalar(
                        last_probability,
                        budget.limits,
                    )?;
                    continue;
                }
            }
            budget.retain(std::mem::size_of::<(u64, Rational)>())?;
            normalized.push((ticks, probability));
        }
        budget.retain(
            std::mem::size_of::<Racer>().saturating_add(template.schedule.as_bytes().len()),
        )?;
        racers.push(Racer {
            schedule: template.schedule,
            support: normalized,
        });
    }
    racers.sort_by(|left, right| left.schedule.cmp(&right.schedule));
    if racers
        .windows(2)
        .any(|pair| pair[0].schedule == pair[1].schedule)
    {
        return Err(unavailable());
    }
    Ok(racers)
}

/// Enumerate the entire current public vector, with the product of the
/// original conditioned masses. Empty G is retained for all-free completion;
/// no probability is introduced across any distinct free assignments.
#[implements(
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
pub(super) fn public_vectors(
    racers: &[Racer],
    budget: &mut Budget<'_>,
    mut emit: impl FnMut(Vec<(Schedule, u64)>, Rational, &mut Budget<'_>) -> Result<(), Error>,
) -> Result<(), Error> {
    if racers.iter().any(|racer| racer.support.is_empty()) {
        return Err(unavailable());
    }
    budget.retain(racers.len().saturating_mul(std::mem::size_of::<&Racer>()))?;
    let mut racers = racers.iter().collect::<Vec<_>>();
    racers.sort_by(|left, right| left.schedule.cmp(&right.schedule));
    if racers
        .windows(2)
        .any(|pair| pair[0].schedule == pair[1].schedule)
    {
        return Err(unavailable());
    }
    budget.retain(racers.len().saturating_mul(std::mem::size_of::<usize>()))?;
    let mut at = vec![0_usize; racers.len()];
    loop {
        budget.work(1)?;
        budget.retain(
            racers
                .len()
                .saturating_mul(std::mem::size_of::<(Schedule, u64)>()),
        )?;
        let mut vector = Vec::with_capacity(racers.len());
        let mut probability = Rational::from_integer(Integer::from(1_u64));
        for (racer, selected) in racers.iter().zip(&at) {
            budget.work(1)?;
            let (ticks, weight) = racer.support.get(*selected).ok_or_else(unavailable)?;
            budget.retain(racer.schedule.as_bytes().len())?;
            vector.push((racer.schedule.clone(), *ticks));
            probability = crate::probability_certificate::document::arithmetic(
                filament_exact::RationalArithmetic::Multiply(&probability, weight),
                budget.meter,
                budget.cancel,
            )?;
            crate::probability_certificate::document::check_scalar(&probability, budget.limits)?;
        }
        emit(vector, probability, budget)?;
        let mut cursor = at.len();
        loop {
            if cursor == 0 {
                return Ok(());
            }
            cursor -= 1;
            at[cursor] += 1;
            if at[cursor] < racers[cursor].support.len() {
                break;
            }
            at[cursor] = 0;
        }
    }
}

use super::{
    DigitalTail, GeneralLongRunControl, Payload, PhysicalChoice, SourceAction, SourceGraph,
    SourceNode,
};
use crate::{ProbabilityProductKey, ProductAction};

/// One automatic draw row, named by the native owner's first canonical
/// Given representative. The row is not a fired operation or observation.
#[implements(
    "FR-196-AC-31",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
pub(super) fn draw_public(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    timed: &TimedSystem<'_, '_>,
    caps: &[u64],
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    let racers = conditioned_racers(&current.frame, timed, scale, caps, budget)?;
    let Some(first) = racers.first() else {
        return Ok(false);
    };
    let representative = first.schedule.clone();
    let mut successors = Vec::new();
    public_vectors(&racers, budget, |vector, probability, budget| {
        let count = graph
            .edges
            .checked_add(successors.len())
            .and_then(|count| count.checked_add(1))
            .ok_or(Error::KeySizeOverflow)?;
        if count > budget.limits.edges {
            return Err(crate::probability_certificate::document::exceeded(
                crate::probability_certificate::document::ProbabilityDocumentLimit::Edges,
                u64::try_from(budget.limits.edges).unwrap_or(u64::MAX),
                u64::try_from(count).unwrap_or(u64::MAX),
            ));
        }
        let target = graph.admit(
            timed,
            caps,
            scale,
            SourceNode {
                frame: current.frame.clone(),
                control: GeneralLongRunControl::Given {
                    held: current.control.held(),
                    ready: key.clone(),
                    given: vector,
                },
                binding: current.binding.clone(),
                activation: current.activation.clone(),
                pending: None,
                tail: DigitalTail::Running,
                payload: Payload::None,
                actions: Vec::new(),
            },
            budget,
        )?;
        budget.retain(
            target
                .as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<(ProbabilityProductKey, Rational)>()),
        )?;
        successors.push((target, probability));
        Ok(())
    })?;
    successors.sort_by(|left, right| left.0.cmp(&right.0));
    graph.action(
        key,
        SourceAction {
            choice: ProductAction::Identity(representative),
            successors,
            elapsed: Rational::from_integer(Integer::from(0_u64)),
            taken: None,
            observed: false,
        },
        budget,
    )?;
    Ok(true)
}

/// Pure Given plans have exactly one full completion for each public vector.
/// Mixed-source free completions enter the same Fire/Wait stage only after
/// their whole strict source-law cells and causal post trees are checked.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn commit_fixed_race(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    original: &fsl_semantics::check::CheckedProbabilisticClaim,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<(), Error> {
    let super::SourceContext { timed, caps, scale } = *source;
    if crate::probability_certificate::document::timed::admission::delays_of(
        timed.system(),
        original,
    )? != fsl_eval::simulation::model::DelayClass::Given
    {
        return Err(unavailable());
    }
    let GeneralLongRunControl::Given { held, ready, given } = &current.control else {
        return Err(unavailable());
    };
    let bound = given
        .iter()
        .map(|(_, delay)| *delay)
        .min()
        .ok_or_else(unavailable)?;
    let waiting = current.frame.begin_plan(caps, bound, budget)?;
    let prefire = after_integral_delay(&waiting, timed, bound, scale, caps, budget)?
        .ok_or_else(unavailable)?;
    let tie = given
        .iter()
        .filter(|(_, delay)| *delay == bound)
        .map(|(schedule, _)| schedule.clone())
        .collect::<Vec<_>>();
    let mut choices = physical_choices(&prefire, timed, scale, budget)?;
    choices.retain(|choice| tie.binary_search(&choice.schedule).is_ok());
    if !choices.iter().map(|choice| &choice.schedule).eq(tie.iter()) {
        return Err(unavailable());
    }
    // The fixed integral wait and all original current draws/posts must be
    // legal at the ACTUAL pre-fire region. No future draw selects this plan.
    if !fixed_law(&current.frame, &prefire, given, timed, caps, scale, budget)? {
        return Err(unavailable());
    }
    let fire = graph.admit(
        timed,
        caps,
        scale,
        SourceNode {
            frame: prefire,
            control: GeneralLongRunControl::Fire {
                held: *held,
                ready: ready.clone(),
                given: given.clone(),
                tie,
            },
            binding: current.binding.clone(),
            activation: current.activation.clone(),
            pending: None,
            tail: DigitalTail::Running,
            payload: Payload::Fire(choices),
            actions: Vec::new(),
        },
        budget,
    )?;
    let wait = graph.admit(
        timed,
        caps,
        scale,
        SourceNode {
            frame: waiting,
            control: GeneralLongRunControl::Wait {
                held: *held,
                fire: fire.clone(),
            },
            binding: current.binding.clone(),
            activation: current.activation.clone(),
            pending: None,
            tail: DigitalTail::Running,
            payload: Payload::None,
            actions: Vec::new(),
        },
        budget,
    )?;
    graph.action(
        key,
        super::SourceAction::deterministic(
            ProductAction::PostState(fire),
            wait,
            Rational::from_integer(Integer::from(0_u64)),
            None,
            false,
        ),
        budget,
    )
}

/// A fixed current Given plan cannot idle, redraw or initiate another race.
/// Virtual transitions carry its immutable original Fire reference.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn wait(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    timed: &TimedSystem<'_, '_>,
    caps: &[u64],
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<(), Error> {
    let GeneralLongRunControl::Wait { fire, .. } = &current.control else {
        return Err(unavailable());
    };
    let target = graph.nodes.get(fire).ok_or_else(unavailable)?;
    if super::discrete_key(timed, &current.frame.state, budget)?
        != super::discrete_key(timed, &target.frame.state, budget)?
        || current.binding != target.binding
        || current.activation != target.activation
        || current.control.held() != target.control.held()
    {
        return Err(unavailable());
    }
    if current.frame.region == target.frame.region && current.frame.corner == target.frame.corner {
        return graph.action(
            key,
            super::SourceAction::deterministic(
                ProductAction::PostState(fire.clone()),
                fire.clone(),
                Rational::from_integer(Integer::from(0_u64)),
                None,
                false,
            ),
            budget,
        );
    }
    let (frame, elapsed) = current
        .frame
        .wait_successor(timed, scale, budget)?
        .ok_or_else(unavailable)?;
    let bound = frame.commit.ok_or_else(unavailable)?;
    if frame.region.places().last() == Some(&ClockPlace::Saturated)
        || frame.corner.last().is_none_or(|elapsed| *elapsed > bound)
    {
        return Err(unavailable());
    }
    let next = graph.admit(
        timed,
        caps,
        scale,
        SourceNode {
            frame,
            control: current.control.clone(),
            binding: current.binding.clone(),
            activation: current.activation.clone(),
            pending: None,
            tail: DigitalTail::Running,
            payload: Payload::None,
            actions: Vec::new(),
        },
        budget,
    )?;
    let choice = if elapsed.is_zero() {
        ProductAction::PostState(next.clone())
    } else {
        ProductAction::UnitDelay
    };
    graph.action(
        key,
        super::SourceAction::deterministic(choice, next, elapsed, None, false),
        budget,
    )
}

/// Every original due identity offers its current random draw law. The
/// scheduler selects an identity before that draw, then a physical post
/// after it. Remaining due identities always reference the ORIGINAL Fire.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn dispatch(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    choices: Vec<PhysicalChoice>,
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<(), Error> {
    let (fire, remaining) = match &current.control {
        GeneralLongRunControl::Fire { tie, .. } => (key, tie.as_slice()),
        GeneralLongRunControl::Tied {
            fire, remaining, ..
        } => (fire, remaining.as_slice()),
        _ => return Err(unavailable()),
    };

    let super::SourceContext { timed, caps, scale } = *source;
    for choice in choices {
        if remaining.binary_search(&choice.schedule).is_err() {
            return Err(unavailable());
        }
        let rest = remaining
            .iter()
            .filter(|schedule| *schedule != &choice.schedule)
            .cloned()
            .collect::<Vec<_>>();
        budget.retain(rest.len().saturating_mul(std::mem::size_of::<Schedule>()))?;
        let continuation = (!rest.is_empty()).then(|| (fire.clone(), rest));
        let mut successors = Vec::new();
        for draw in choice.draws {
            budget.work(1)?;
            let target = graph.admit(
                timed,
                caps,
                scale,
                SourceNode {
                    frame: current.frame.clone(),
                    control: GeneralLongRunControl::Operation {
                        held: current.control.held(),
                        physical_pre: key.clone(),
                        identity: Box::new(choice.schedule.clone()),
                    },
                    binding: current.binding.clone(),
                    activation: current.activation.clone(),
                    pending: Some(draw.pending),
                    tail: DigitalTail::Running,
                    payload: Payload::Operation {
                        schedule: choice.schedule.clone(),
                        continuation: continuation.clone(),
                        posts: draw.posts,
                    },
                    actions: Vec::new(),
                },
                budget,
            )?;
            budget.retain(
                target
                    .as_bytes()
                    .len()
                    .saturating_add(std::mem::size_of::<(ProbabilityProductKey, Rational)>()),
            )?;
            successors.push((target, draw.probability));
        }
        successors.sort_by(|left, right| left.0.cmp(&right.0));
        graph.action(
            key,
            SourceAction {
                choice: ProductAction::Identity(choice.schedule),
                successors,
                elapsed: Rational::from_integer(Integer::from(0_u64)),
                taken: None,
                observed: false,
            },
            budget,
        )?;
    }
    Ok(())
}

#[implements(
    "FR-921-AC-33",
    "FR-196-AC-28",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
pub(super) fn tied(
    graph: &mut SourceGraph,
    key: &ProbabilityProductKey,
    current: &SourceNode,
    timed: &TimedSystem<'_, '_>,
    caps: &[u64],
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<(), Error> {
    let GeneralLongRunControl::Tied {
        fire, remaining, ..
    } = &current.control
    else {
        return Err(unavailable());
    };
    let original = graph.nodes.get(fire).ok_or_else(unavailable)?;
    let GeneralLongRunControl::Fire { tie, .. } = &original.control else {
        return Err(unavailable());
    };
    if remaining
        .iter()
        .any(|schedule| tie.binary_search(schedule).is_err())
    {
        return Err(unavailable());
    }
    let mut choices = physical_choices(&current.frame, timed, scale, budget)?;
    choices.retain(|choice| remaining.binary_search(&choice.schedule).is_ok());
    // A prior actual post may disable an original due identity. Retain the
    // original Tied state first, then consume each disabled identity through
    // neutral bookkeeping, without another actual position or P reading.
    for schedule in remaining {
        if choices.iter().any(|choice| &choice.schedule == schedule) {
            continue;
        }
        budget.work(remaining.len())?;
        budget.retain(
            remaining
                .iter()
                .map(|identity| {
                    std::mem::size_of::<Schedule>().saturating_add(identity.as_bytes().len())
                })
                .sum::<usize>(),
        )?;
        let rest = remaining
            .iter()
            .filter(|identity| *identity != schedule)
            .cloned()
            .collect::<Vec<_>>();
        let (frame, control) = if rest.is_empty() {
            (
                current.frame.remove_commit(caps, budget)?,
                GeneralLongRunControl::Ready {
                    held: current.control.held(),
                },
            )
        } else {
            (
                current.frame.clone(),
                GeneralLongRunControl::Tied {
                    held: current.control.held(),
                    fire: fire.clone(),
                    remaining: rest,
                },
            )
        };
        let target = graph.admit(
            timed,
            caps,
            scale,
            SourceNode {
                frame,
                control,
                binding: current.binding.clone(),
                activation: current.activation.clone(),
                pending: None,
                tail: DigitalTail::Running,
                payload: Payload::None,
                actions: Vec::new(),
            },
            budget,
        )?;
        graph.action(
            key,
            super::SourceAction::deterministic(
                ProductAction::PostState(target.clone()),
                target,
                Rational::from_integer(Integer::from(0_u64)),
                None,
                false,
            ),
            budget,
        )?;
    }
    dispatch(
        graph,
        key,
        current,
        choices,
        &super::SourceContext {
            timed: timed,
            caps: caps,
            scale: scale,
        },
        budget,
    )
}

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn is_given(timed: &TimedSystem<'_, '_>, operation: &str) -> bool {
    timed
        .system()
        .input()
        .probabilistic
        .delays()
        .iter()
        .any(|declaration| {
            let declared = declaration.operation();
            timed
                .system()
                .operation_text(declared.declaring().clone(), declared.name())
                == Some(operation)
        })
}

// Append to given.rs; reuses LawCell and the original independent Zone owner.
use super::law_cell::{self, LawCell};

/// Authenticate the WHOLE current Given plan's original source relation,
/// including every racer's proposal window, every positive current draw and
/// all feasible causal posts, before permitting closure at either corner.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
fn fixed_law(
    ready: &Frame,
    fire: &Frame,
    given: &[(Schedule, u64)],
    timed: &TimedSystem<'_, '_>,
    caps: &[u64],
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    let bound = given
        .iter()
        .map(|(_, delay)| *delay)
        .min()
        .ok_or_else(unavailable)?;
    let live_caps = ready
        .live_slots
        .iter()
        .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
        .collect::<Result<Vec<_>, _>>()?;
    let (mut cell, ages) = LawCell::new(
        &ready.region,
        &ready.live_slots,
        &live_caps,
        caps.len(),
        given.len(),
        budget,
    )?;
    let mut tied = Vec::new();
    let original_invariants = timed
        .invariants(&ready.state)
        .map_err(super::reset_long_run::timed_stop)?;
    let pre_live = timed
        .places()
        .iter()
        .map(|place| timed.live(place, &ready.state))
        .collect::<Vec<_>>();
    budget.retain(
        pre_live
            .len()
            .saturating_add(given.len().saturating_mul(std::mem::size_of::<usize>())),
    )?;
    for (index, (schedule, delay)) in given.iter().enumerate() {
        budget.work(1)?;
        cell.given(index, *delay, budget)?;
        if *delay == bound {
            tied.push(index);
        }
        if !cell.constraints(Some(index), &ages, &original_invariants, scale, budget)? {
            return Ok(false);
        }
        let Some(future) = after_integral_delay(ready, timed, *delay, scale, caps, budget)? else {
            return Ok(false);
        };
        let point = future.physical(timed, scale, budget)?;
        let mut choices = physical_choices(&future, timed, scale, budget)?;
        let Some(position) = choices
            .iter()
            .position(|choice| &choice.schedule == schedule)
        else {
            return Ok(false);
        };
        let choice = choices.remove(position);
        for draw in choice.draws {
            if draw.posts.is_empty() {
                return Ok(false);
            }
            for post in draw.posts {
                // All atoms of a guard part are read on the actual region.
                // The full grid makes that part constant on this source R.
                let Some(part) = post
                    .parts()
                    .iter()
                    .find(|part| part.iter().all(|atom| atom.holds(point.clocks())))
                else {
                    return Ok(false);
                };
                if !cell.constraints(Some(index), &ages, part, scale, budget)? {
                    return Ok(false);
                }
                let after = law_cell::post_ages(timed, &pre_live, &ages, &post, scale, budget)?;
                let invariants = timed
                    .invariants(post.post())
                    .map_err(super::reset_long_run::timed_stop)?;
                if !cell.constraints(Some(index), &after, &invariants, scale, budget)? {
                    return Ok(false);
                }
            }
        }
    }
    cell.minimum(&tied, budget)?;
    let mut fire_caps = live_caps.clone();
    fire_caps.push(bound.checked_add(1).ok_or_else(unavailable)?);
    if !cell.prefire_region(
        &fire.region,
        &ready.live_slots,
        &fire_caps,
        &ages,
        bound,
        budget,
    )? {
        return Ok(false);
    }
    let minimum = given
        .iter()
        .filter(|(_, delay)| *delay == bound)
        .map(|(schedule, _)| schedule.clone())
        .collect::<Vec<_>>();
    if !ordered_tree(
        &mut cell,
        fire,
        &ages,
        &minimum,
        &super::SourceContext {
            timed: timed,
            caps: caps,
            scale: scale,
        },
        budget,
    )? {
        return Ok(false);
    }
    if !cell.covers_ready(
        &ready.region,
        &ready.live_slots,
        &live_caps,
        caps.len(),
        budget,
    )? {
        return Ok(false);
    }
    cell.closed_corners(
        &ages,
        &ready.live_slots,
        &ready.corner,
        &fire.corner,
        budget,
    )
}

// Append to given.rs. Entire ordered tie tree is reconstructed before closure.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn ordered_tree(
    cell: &mut LawCell,
    prefire: &Frame,
    ages: &[law_cell::Age],
    original: &[Schedule],
    source: &super::SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    let super::SourceContext { timed, caps, scale } = *source;
    budget.retain(std::mem::size_of::<(
        Frame,
        Vec<law_cell::Age>,
        Vec<Schedule>,
    )>())?;
    let mut pending = vec![(prefire.clone(), ages.to_vec(), original.to_vec())];
    while let Some((frame, before, remaining)) = pending.pop() {
        budget.work(1)?;
        let point = frame.physical(timed, scale, budget)?;
        let pre_live = timed
            .places()
            .iter()
            .map(|place| timed.live(place, &frame.state))
            .collect::<Vec<_>>();
        budget.retain(pre_live.len())?;
        let mut choices = physical_choices(&frame, timed, scale, budget)?;
        choices.retain(|choice| remaining.binary_search(&choice.schedule).is_ok());
        // Identities disabled by a previous actual operation are discarded;
        // no fresh identity or random Given race is introduced into the tie.
        for choice in choices {
            let rest = remaining
                .iter()
                .filter(|schedule| *schedule != &choice.schedule)
                .cloned()
                .collect::<Vec<_>>();
            if rest.len() >= remaining.len() {
                return Err(unavailable());
            }
            for draw in choice.draws {
                if draw.posts.is_empty() {
                    return Ok(false);
                }
                for post in draw.posts {
                    budget.work(1)?;
                    let Some(part) = post
                        .parts()
                        .iter()
                        .find(|part| part.iter().all(|atom| atom.holds(point.clocks())))
                    else {
                        return Ok(false);
                    };
                    if !cell.constraints(None, &before, part, scale, budget)? {
                        return Ok(false);
                    }
                    let after =
                        law_cell::post_ages(timed, &pre_live, &before, &post, scale, budget)?;
                    let invariants = timed
                        .invariants(post.post())
                        .map_err(super::reset_long_run::timed_stop)?;
                    if !cell.constraints(None, &after, &invariants, scale, budget)? {
                        return Ok(false);
                    }
                    let after_frame = frame.post(timed, &post, caps, scale, budget)?;
                    if !after_frame.lawful_region(timed, scale, budget)? {
                        return Ok(false);
                    }
                    if !rest.is_empty() {
                        budget.retain(
                            std::mem::size_of::<(Frame, Vec<law_cell::Age>, Vec<Schedule>)>()
                                .saturating_add(
                                    rest.iter()
                                        .map(|schedule| schedule.as_bytes().len())
                                        .sum::<usize>(),
                                ),
                        )?;
                        pending.push((after_frame, after, rest.clone()));
                    }
                }
            }
        }
    }
    Ok(true)
}
