// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101 checked parallel exploration and canonical result publication.

mod stage;
mod subject;

use std::collections::VecDeque;

use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::NonEmptyVec;
use ix_trace_rs::implements;

use crate::context::EvalContext;

use super::key::{canonical_bytes, canonical_state_key};
use super::not_simulated::check_requires_bound;
use super::{
    Exploration, ExplorationLimits, Frontier, Limit, NotSimulated, Outcome, Root, StateFindings,
    StateKey, StateKeySet, Stats,
};
pub use stage::ParallelWorkspace;
pub use subject::{
    CheckedParallelSubject, ParallelAction, ParallelDeclaredStop, ParallelDescription,
    ParallelRule, ParallelSubjectRefusal,
};

const CANCELLED: CatalogCode = CatalogCode::new("cancelled", "caller-cancelled");
const DEADLINE: CatalogCode = CatalogCode::new("cancelled", "deadline");

/// Explore an admitted subject with canonical result publication and isolated
/// guard scans on up to `workers` threads.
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
) -> Result<Exploration<u32>, NotSimulated> {
    if workers == 0 {
        return Err(NotSimulated::Workers);
    }
    check_requires_bound(domains, types, position_limit, ctx.bounds(), ctx.builder())?;
    let (mut search, initial_stop) = Search::new(subject, limits)?;
    if let Some(outcome) = initial_stop {
        return Ok(search.finish(outcome));
    }
    loop {
        if let Some(outcome) = search.stop_before_head(max_depth, &mut poll, ctx) {
            return Ok(search.finish(outcome));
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
                if let Some(outcome) = search.stop_before_head(max_depth, &mut poll, ctx) {
                    return Ok(search.finish(outcome));
                }
            }
            if let Some(outcome) = search.merge(subject, slot)? {
                return Ok(search.finish(outcome));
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
}

struct Search {
    queue: VecDeque<Node>,
    seen: StateKeySet,
    stats: Stats,
    limits: ExplorationLimits,
    findings: Vec<StateFindings<u32>>,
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
        for (key, state) in initial {
            search.seen.insert(key.clone());
            search.retain_node(Node {
                state,
                key,
                depth: 0,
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

    fn finish(self, outcome: Outcome) -> Exploration<u32> {
        Exploration {
            outcome,
            findings: self.findings,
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
    ) -> Option<Outcome> {
        let Some(head) = self.queue.front() else {
            return Some(Outcome::Exhaustive(self.stats));
        };
        if let Some(depth) = max_depth.filter(|depth| head.depth >= *depth) {
            return Some(Outcome::BoundReached {
                stats: self.stats,
                depth,
                frontier: self.frontier(None),
            });
        }
        if poll() {
            return Some(Outcome::Cancelled {
                stats: self.stats,
                frontier: self.frontier(None),
                cause: CANCELLED,
            });
        }
        if let Err(record) = ctx.poll() {
            return Some(Outcome::Cancelled {
                stats: self.stats,
                frontier: self.frontier(None),
                cause: if record.cause == fsl_foundation::stop_record::StopCause::Deadline {
                    DEADLINE
                } else {
                    CANCELLED
                },
            });
        }
        None
    }

    #[implements("FR-101-AC-17", "FR-101-AC-18")]
    fn merge(
        &mut self,
        subject: &CheckedParallelSubject,
        slot: &[u8],
    ) -> Result<Option<Outcome>, NotSimulated> {
        let head = self.queue.pop_front().expect("every staged job has a head");
        debug_assert_eq!(stage::recorded_state(slot), head.state);
        let mut successors = Vec::new();
        let mut findings = Vec::new();
        for (rule, target) in stage::recorded_rules(subject, slot) {
            let finding = match rule.action {
                ParallelAction::Assign { finding, .. } | ParallelAction::Add { finding, .. } => {
                    finding
                }
                ParallelAction::Stop(stop) => {
                    return Ok(Some(Outcome::Stopped {
                        stats: self.stats,
                        frontier: self.frontier(Some(&head.key)),
                        cause: stop.cause(),
                    }));
                }
            };
            successors.push((rule.id, target));
            findings.extend(finding);
        }
        // Rule IDs are unique, so no successor identity pair repeats.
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
                return Ok(Some(Outcome::Bounded {
                    stats: self.stats,
                    frontier: self.frontier(Some(&head.key)),
                    limit: Limit::Transitions(self.limits.max_transitions),
                }));
            }
            self.stats.transitions += 1;
            if self.seen.contains(&key) {
                continue;
            }
            if self.stats.states == self.limits.max_states {
                let mut frontier = self.frontier(Some(&head.key));
                frontier.push(key);
                return Ok(Some(Outcome::Bounded {
                    stats: self.stats,
                    frontier,
                    limit: Limit::States(self.limits.max_states),
                }));
            }
            self.seen.insert(key.clone());
            self.stats.states += 1;
            let depth = head.depth + 1;
            self.stats.depth = self.stats.depth.max(depth);
            self.retain_node(Node { state, key, depth });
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
