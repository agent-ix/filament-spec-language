// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101 checked parallel exploration and canonical effect replay.

mod stage;
mod subject;

use std::collections::VecDeque;

use filament_eval::FrameRecord;
use filament_exact::{Stop, StorageLease};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::stop_record::{RoutePosition, StopRecord};
use fsl_foundation::NonEmptyVec;
use ix_trace_rs::implements;

use crate::context::EvalContext;

use super::key::{canonical_bytes, canonical_state_key};
use super::not_simulated::check_requires_bound;
use super::{
    ExpansionFailure, Exploration, ExplorationLimits, Frontier, Limit, NotSimulated, Outcome, Root,
    StateFindings, StateKey, StateKeySet, Stats,
};
pub use stage::ParallelWorkspace;
pub use subject::{
    CheckedParallelSubject, ParallelAction, ParallelDeclaredStop, ParallelDescription,
    ParallelEffect, ParallelRule, ParallelStorage, ParallelSubjectRefusal,
};

/// The ordinary exploration output plus detail for a canonical effect stop.
#[derive(Clone, Debug)]
pub struct ParallelExploration {
    /// The outcome and ordered findings.
    pub exploration: Exploration<u32>,
    /// Present for a declared stop or an interruption at a head effect.
    pub stop: Option<ParallelStopDetail>,
}

/// Identify the canonical operation that stopped a parallel exploration.
#[derive(Clone, Debug)]
pub struct ParallelStopDetail {
    /// Full canonical state key.
    pub state: StateKey,
    /// Identity of the rule, if one had started settlement.
    pub rule: Option<u32>,
    /// Index within the rule's effects, if an effect stopped.
    pub effect: Option<usize>,
    /// The caller's common diagnostic for a canonical effect denial.
    pub record: Option<StopRecord>,
}

const CANCELLED: CatalogCode = CatalogCode::new("cancelled", "caller-cancelled");

/// Explore an admitted subject with canonical effect settlement on the calling
/// thread and isolated guard scans on up to `workers` threads.
///
/// # Errors
/// Invalid worker count, refused extent or key construction, or insufficient
/// staging for one complete expansion. Additional slots are optional.
#[implements("FR-101-AC-16", "FR-101-AC-17", "FR-101-AC-19", "FR-101-AC-25")]
#[allow(clippy::too_many_arguments, reason = "FR-101 request fields")]
pub fn explore_request_parallel<R: Root>(
    subject: &CheckedParallelSubject,
    domains: &[R],
    types: &TypeEnvironment,
    position_limit: u64,
    limits: ExplorationLimits,
    max_depth: Option<usize>,
    workers: usize,
    workspace: &mut ParallelWorkspace<'_>,
    mut poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<ParallelExploration, NotSimulated> {
    if workers == 0 {
        return Err(NotSimulated::Workers);
    }
    check_requires_bound(domains, types, position_limit, ctx.bounds(), ctx.builder())?;
    let (mut search, initial_stop) = Search::new(subject, limits)?;
    if let Some(outcome) = initial_stop {
        return Ok(search.finish(outcome, None));
    }
    loop {
        if let Some(stop) = search.stop_before_head(max_depth, &mut poll, ctx) {
            return Ok(search.finish(stop.outcome, stop.detail));
        }
        let available = workspace.buffer.len();
        let needed = subject.slot_bytes;
        if available < needed {
            return Err(NotSimulated::ParallelWorkspace {
                available: bytes(available),
                needed: bytes(needed),
            });
        }
        let states = search
            .queue
            .iter()
            .take(workers)
            .take_while(|node| max_depth.is_none_or(|depth| node.depth < depth))
            .map(|node| node.state);
        let started = stage::stage_batch(subject, states, workspace.buffer);
        let slots = workspace.buffer.chunks_exact(needed).take(started);
        for (index, slot) in slots.enumerate() {
            // The lead slot has already passed the canonical preflight.
            if index != 0 {
                if let Some(stop) = search.stop_before_head(max_depth, &mut poll, ctx) {
                    return Ok(search.finish(stop.outcome, stop.detail));
                }
            }
            if let Some(stop) = search.merge(subject, slot, ctx)? {
                return Ok(search.finish(stop.outcome, stop.detail));
            }
        }
    }
}

fn bytes(count: usize) -> u64 {
    u64::try_from(count).expect("supported hosts have at most 64-bit addresses")
}

struct Node {
    state: u32,
    key: StateKey,
    depth: usize,
    index: usize,
}

struct Search {
    queue: VecDeque<Node>,
    seen: StateKeySet,
    stats: Stats,
    limits: ExplorationLimits,
    findings: Vec<StateFindings<u32>>,
}

struct End {
    outcome: Outcome,
    detail: Option<ParallelStopDetail>,
}

impl End {
    fn ordinary(outcome: Outcome) -> Self {
        Self {
            outcome,
            detail: None,
        }
    }
}

impl Search {
    fn new(
        subject: &CheckedParallelSubject,
        limits: ExplorationLimits,
    ) -> Result<(Self, Option<Outcome>), NotSimulated> {
        let mut initial = subject
            .initial
            .iter()
            .copied()
            .map(|state| {
                Ok((
                    canonical_state_key(&state, IdentityLimits::default())?,
                    state,
                ))
            })
            .collect::<Result<Vec<_>, NotSimulated>>()?;
        initial.sort_by(|(left, _), (right, _)| left.cmp(right));
        initial.dedup_by(|(left, _), (right, _)| left == right);
        let mut search = Self {
            queue: VecDeque::new(),
            seen: Self::new_seen_set(),
            stats: Stats {
                states: initial.len().min(limits.max_states),
                transitions: 0,
                depth: 0,
            },
            limits,
            findings: Vec::new(),
        };
        if initial.len() > limits.max_states {
            let outcome = Outcome::Bounded {
                stats: search.stats,
                frontier: initial.into_iter().map(|(key, _)| key).collect(),
                limit: Limit::States(limits.max_states),
            };
            return Ok((search, Some(outcome)));
        }
        for (index, (key, state)) in initial.into_iter().enumerate() {
            search.seen.insert(key.clone());
            search.retain_node(Node {
                state,
                key,
                depth: 0,
                index,
            });
        }
        Ok((search, None))
    }

    #[implements("FR-101-AC-20")]
    fn new_seen_set() -> StateKeySet {
        #[cfg(feature = "test-support")]
        if let Some(hash) = super::test_probe::probe().hash {
            return StateKeySet::with_hash(hash);
        }
        StateKeySet::default()
    }

    fn retain_node(&mut self, node: Node) {
        self.queue.push_back(node);
        #[cfg(feature = "test-support")]
        super::test_probe::record_retention(|counts| counts.scalar_native += 1);
    }

    fn finish(self, outcome: Outcome, stop: Option<ParallelStopDetail>) -> ParallelExploration {
        ParallelExploration {
            exploration: Exploration {
                outcome,
                findings: self.findings,
            },
            stop,
        }
    }

    fn frontier(&self, head: Option<&StateKey>) -> Frontier {
        head.into_iter()
            .chain(self.queue.iter().map(|node| &node.key))
            .cloned()
            .collect()
    }

    fn stop_before_head(
        &self,
        max_depth: Option<usize>,
        poll: &mut impl FnMut() -> bool,
        ctx: &EvalContext<'_>,
    ) -> Option<End> {
        let Some(head) = self.queue.front() else {
            return Some(End::ordinary(Outcome::Exhaustive(self.stats)));
        };
        if let Some(depth) = max_depth.filter(|depth| head.depth >= *depth) {
            return Some(End::ordinary(Outcome::BoundReached {
                stats: self.stats,
                depth,
                frontier: self.frontier(None),
            }));
        }
        if poll() {
            return Some(End::ordinary(Outcome::Cancelled {
                stats: self.stats,
                frontier: self.frontier(None),
                cause: CANCELLED,
            }));
        }
        ctx.set_position(RoutePosition {
            kind: "state",
            index: bytes(head.index),
        });
        if let Err(record) = ctx.poll() {
            return Some(End {
                outcome: Outcome::Cancelled {
                    stats: self.stats,
                    frontier: self.frontier(None),
                    cause: CANCELLED,
                },
                detail: Some(ParallelStopDetail {
                    state: head.key.clone(),
                    rule: None,
                    effect: None,
                    record: Some(*record),
                }),
            });
        }
        None
    }

    #[implements("FR-101-AC-17", "FR-101-AC-18")]
    fn merge(
        &mut self,
        subject: &CheckedParallelSubject,
        slot: &[u8],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<End>, NotSimulated> {
        let head = self.queue.pop_front().expect("every staged job has a head");
        debug_assert_eq!(stage::recorded_state(slot), head.state);
        let mut successors = Vec::new();
        let mut findings = Vec::new();
        for (rule, target) in stage::recorded_rules(subject, slot) {
            if let Err(denial) = apply_effects(&rule.effects, ctx) {
                let outcome = if denial.cause == CANCELLED {
                    Outcome::Cancelled {
                        stats: self.stats,
                        frontier: self.frontier(Some(&head.key)),
                        cause: denial.cause,
                    }
                } else {
                    Outcome::Stopped {
                        stats: self.stats,
                        frontier: self.frontier(Some(&head.key)),
                        cause: denial.cause,
                    }
                };
                return Ok(Some(End {
                    outcome,
                    detail: Some(ParallelStopDetail {
                        state: head.key,
                        rule: Some(rule.id),
                        effect: Some(denial.effect),
                        record: denial.record.map(|record| *record),
                    }),
                }));
            }
            let finding = match rule.action {
                ParallelAction::Assign { finding, .. } | ParallelAction::Add { finding, .. } => {
                    finding
                }
                ParallelAction::Stop(stop) => {
                    return Ok(Some(End {
                        outcome: Outcome::Stopped {
                            stats: self.stats,
                            frontier: self.frontier(Some(&head.key)),
                            cause: stop.cause(),
                        },
                        detail: Some(ParallelStopDetail {
                            state: head.key,
                            rule: Some(rule.id),
                            effect: None,
                            record: None,
                        }),
                    }));
                }
            };
            successors.push((rule.id, target));
            findings.extend(finding);
        }
        // Let every logical expansion effect and provisional stop settle
        // before keying anything or examining search limits, as on the serial
        // route. Rule IDs are unique, so no successor identity pair repeats.
        let mut keyed = successors
            .into_iter()
            .map(|(transition, state)| {
                let identity = IdentityLimits::default();
                Ok((
                    canonical_bytes(&transition, identity)?,
                    canonical_state_key(&state, identity)?,
                    state,
                ))
            })
            .collect::<Result<Vec<_>, NotSimulated>>()?;
        keyed.sort_by(|(id_a, key_a, _), (id_b, key_b, _)| {
            id_a.cmp(id_b).then_with(|| key_a.cmp(key_b))
        });
        for (_, key, state) in keyed {
            if self.stats.transitions == self.limits.max_transitions {
                return Ok(Some(End::ordinary(Outcome::Bounded {
                    stats: self.stats,
                    frontier: self.frontier(Some(&head.key)),
                    limit: Limit::Transitions(self.limits.max_transitions),
                })));
            }
            self.stats.transitions += 1;
            if self.seen.contains(&key) {
                continue;
            }
            if self.stats.states == self.limits.max_states {
                let mut frontier = self.frontier(Some(&head.key));
                frontier.push(key);
                return Ok(Some(End::ordinary(Outcome::Bounded {
                    stats: self.stats,
                    frontier,
                    limit: Limit::States(self.limits.max_states),
                })));
            }
            self.seen.insert(key.clone());
            let index = self.stats.states;
            self.stats.states += 1;
            let depth = head.depth + 1;
            self.stats.depth = self.stats.depth.max(depth);
            self.retain_node(Node {
                state,
                key,
                depth,
                index,
            });
        }
        if let Ok(findings) = NonEmptyVec::try_from_vec(findings) {
            self.findings.push(StateFindings {
                state: head.key,
                depth: head.depth,
                findings,
            });
        }
        Ok(None)
    }
}

struct EffectDenial {
    effect: usize,
    cause: CatalogCode,
    record: Option<Box<StopRecord>>,
}

#[implements("FR-101-AC-18", "FR-101-AC-19")]
fn apply_effects(
    effects: &[ParallelEffect],
    ctx: &mut EvalContext<'_>,
) -> Result<(), EffectDenial> {
    let mut slots: [Option<StorageLease>; 2] = [None, None];
    let original_height = ctx.frame_height();
    for (index, effect) in effects.iter().copied().enumerate() {
        if let Err(stop) = apply_effect(effect, &mut slots, ctx) {
            let cause = ExpansionFailure::from_stop(stop.clone()).catalog_code();
            let at = ctx.stop_record(Some(&stop), None);
            let record = ctx.portable_stop(stop, Some(&at)).ok();
            // Record at the denied operation before removing its local
            // leases or frames. The slot's remaining leases drop on return.
            while ctx.frame_height() > original_height {
                ctx.pop_frame();
            }
            return Err(EffectDenial {
                effect: index,
                cause,
                record,
            });
        }
    }
    Ok(())
}

fn apply_effect(
    effect: ParallelEffect,
    leases: &mut [Option<StorageLease>; 2],
    ctx: &mut EvalContext<'_>,
) -> Result<(), Stop> {
    // Dispatch itself tests StopAtStep before polling the original handle.
    if !matches!(effect, ParallelEffect::Dispatch) {
        ctx.bounds().poll()?;
    }
    match effect {
        ParallelEffect::Dispatch => {
            ctx.begin_dispatch()?;
        }
        ParallelEffect::EnterFrame => ctx.push_frame(FrameRecord {
            callee: None,
            site: None,
        }),
        ParallelEffect::LeaveFrame => ctx.pop_frame(),
        ParallelEffect::Acquire { slot, bytes } => {
            let budget = match slot {
                ParallelStorage::Builder => ctx.builder(),
                ParallelStorage::Pending => ctx.pending(),
            };
            leases[slot.index()] = Some(budget.reserve(bytes)?);
        }
        ParallelEffect::Resize { slot, bytes } => {
            leases[slot.index()]
                .as_mut()
                .expect("subject admission checks every resize refers to an acquired lease")
                .resize(bytes)?;
        }
        ParallelEffect::Release { slot } => drop(leases[slot.index()].take()),
    }
    Ok(())
}
