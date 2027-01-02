// SPDX-License-Identifier: AGPL-3.0-or-later
//! C5 loop loans. Only the shared temporal checker can issue these values.

use super::TemporalTrace;
use crate::context::EvalContext;
use crate::model_subject::{C4MaterializedPosition, C4MaterializedRead, ModelInstance};
use crate::simulation::model::{
    BorrowedPredicateError, ModelKeyExpansionError, PreparedClauseLetters,
};
use crate::simulation::protocol::{MemoryModel, ProtocolState, ProtocolSystem, ProtocolTransition};
use crate::simulation::{
    ExpansionFailure, InitialStateRefusal, StateKey, StateKeyError, SubjectSystem, TransitionSystem,
};
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::Stop;
use fsl_foundation::{eval_storage::LeasedVec, stop_record::StopRecord};
use ix_trace_rs::implements;

/// The exact row and key produced at one replayed position.
pub struct ReplayedPosition<State> {
    /// The state reached by the real transition, or the chosen initial state.
    pub state: State,
    /// Complete canonical identity before applying the loop quotient.
    pub state_key: StateKey,
}

/// Failure to reconstruct or authenticate a checked protocol path.
#[derive(Debug, thiserror::Error)]
pub enum ProtocolWalkError {
    /// The selected item or instance did not admit the protocol binding.
    #[error("invalid bounded protocol binding: {0:?}")]
    Binding(BorrowedPredicateError),
    /// The selected clause requires a bounded profile.
    #[error("protocol closure requires a bounded clause")]
    Profile,
    /// Initial admission stopped or refused.
    #[error("protocol initial admission: {0}")]
    Initial(#[from] InitialStateRefusal),
    /// No root has the selected ordinal.
    #[error("protocol initial ordinal {index} is out of {count}")]
    InitialOrdinal {
        /// The original request's ordinal.
        index: usize,
        /// The number of initial states.
        count: usize,
    },
    /// Reconstructing the original enabled successors stopped.
    #[error("protocol path expansion: {0:?}")]
    Expansion(ModelKeyExpansionError),
    /// Reading an actual state or cycle key stopped.
    #[error("protocol path identity: {0:?}")]
    Key(StateKeyError),
    /// The declared transition was absent from the complete expansion.
    #[error("protocol step is not enabled")]
    NotEnabled,
    /// An enabled transition did not reach the declared canonical post-state.
    #[error("protocol step did not reach the recorded post-state")]
    PostState {
        /// The actual post-state keys for the transition, in order.
        reached: Vec<StateKey>,
    },
    /// Reporting the actual transition failed.
    #[error("protocol step reporting: {0:?}")]
    Report(ExpansionFailure),
    /// The original path and loop entry do not close.
    #[error("protocol loop entry {entry} does not close over {steps} transitions")]
    Open {
        /// Selected entry index.
        entry: usize,
        /// Number of actual path edges.
        steps: usize,
    },
    /// Path storage could not be reserved.
    #[error("protocol path storage stopped: {0:?}")]
    Storage(Stop),
    /// The caller interrupted the path.
    #[error("protocol path interrupted: {0:?}")]
    Stopped(Box<StopRecord>),
}

/// One checked protocol request and its consecutively authenticated walk.
/// The path owns its original C4 transition and child pairs in visit order.
pub struct CheckedProtocolWalk<'r, 'm, M: MemoryModel, Request> {
    request: &'r Request,
    system: &'r ProtocolSystem<'m, M>,
    authority: C4MaterializedRead<'r>,
    binding: &'r ModelInstance,
    clause: &'r CheckedTemporalClause,
    positions: LeasedVec<ReplayedPosition<ProtocolState<M>>>,
    edges: LeasedVec<ProtocolTransition>,
}

impl<'r, 'm, M: MemoryModel, Request> CheckedProtocolWalk<'r, 'm, M, Request> {
    /// Admit the request's checked clause, binding and root before walking.
    #[implements("FR-1097-AC-11")]
    pub fn start(
        request: &'r Request,
        system: &'r ProtocolSystem<'m, M>,
        prepared: &'r PreparedClauseLetters<'_, '_>,
        binding: &'r ModelInstance,
        initial: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ProtocolWalkError> {
        ctx.poll().map_err(ProtocolWalkError::Stopped)?;
        if !prepared.clause().profile().is_bounded() {
            return Err(ProtocolWalkError::Profile);
        }
        let authority = system
            .model()
            .bind_materialized_c4(prepared)
            .map_err(ProtocolWalkError::Binding)?;
        prepared
            .check_instance(binding)
            .map_err(ProtocolWalkError::Binding)?;
        let roots = system.try_initial(ctx)?;
        let count = roots.len();
        let state = roots
            .into_iter()
            .nth(initial)
            .ok_or(ProtocolWalkError::InitialOrdinal {
                index: initial,
                count,
            })?;
        let state_key = system
            .canonical_state_key(&state, ctx)
            .map_err(ProtocolWalkError::Key)?;
        let mut positions =
            LeasedVec::on_budget(ctx.builder()).map_err(ProtocolWalkError::Storage)?;
        positions
            .push(ReplayedPosition { state, state_key })
            .map_err(ProtocolWalkError::Storage)?;
        Ok(Self {
            request,
            system,
            authority,
            binding,
            clause: prepared.clause(),
            positions,
            edges: LeasedVec::on_budget(ctx.builder()).map_err(ProtocolWalkError::Storage)?,
        })
    }

    /// Borrow the authenticated states in visit order, including the root.
    pub fn positions(&self) -> &[ReplayedPosition<ProtocolState<M>>] {
        self.positions.as_slice()
    }

    /// Borrow each actual transition in the same order as its child position.
    pub fn edges(&self) -> &[ProtocolTransition] {
        self.edges.as_slice()
    }

    /// Lend the admitted binding and observation of this exact path visit.
    pub fn observation(
        &self,
        index: usize,
    ) -> Result<
        (
            &C4MaterializedRead<'_>,
            &ModelInstance,
            C4MaterializedPosition<'_>,
        ),
        ProtocolWalkError,
    > {
        let position = self.positions().get(index).ok_or(ProtocolWalkError::Open {
            entry: index,
            steps: self.edges.len(),
        })?;
        let transition = index
            .checked_sub(1)
            .and_then(|previous| self.edges().get(previous));
        let observation = self
            .system
            .c4_observation(&position.state, transition)
            .map_err(ProtocolWalkError::Binding)?;
        Ok((&self.authority, self.binding, observation))
    }

    /// Take one real enabled successor with the declared identity and exact
    /// post key. Return the reported transition for FR-217's result checks.
    #[implements("FR-1097-AC-11", "FR-217-AC-13")]
    pub fn advance(
        &mut self,
        recorded: &ProtocolTransition,
        post_state: &StateKey,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolTransition, ProtocolWalkError> {
        ctx.poll().map_err(ProtocolWalkError::Stopped)?;
        let current = self
            .positions
            .last()
            .expect("a checked walk owns its initial state");
        let (expansion, _) = self
            .system
            .c4_successors(&current.state, self.system.identity_limits(), ctx)
            .map_err(ProtocolWalkError::Expansion)?;
        let mut reached =
            LeasedVec::on_budget(ctx.builder()).map_err(ProtocolWalkError::Storage)?;
        for (edge, state) in expansion.successors {
            ctx.poll().map_err(ProtocolWalkError::Stopped)?;
            if !edge.matches_recorded_step(recorded) {
                continue;
            }
            let state_key = self
                .system
                .canonical_state_key(&state, ctx)
                .map_err(ProtocolWalkError::Key)?;
            if &state_key != post_state {
                reached
                    .push(state_key)
                    .map_err(ProtocolWalkError::Storage)?;
                continue;
            }
            let reported = self
                .system
                .reported(edge.clone(), &state)
                .map_err(ProtocolWalkError::Report)?;
            self.positions
                .push(ReplayedPosition { state, state_key })
                .map_err(ProtocolWalkError::Storage)?;
            if let Err(stop) = self.edges.push(edge) {
                self.positions.pop();
                return Err(ProtocolWalkError::Storage(stop));
            }
            return Ok(reported);
        }
        if reached.is_empty() {
            Err(ProtocolWalkError::NotEnabled)
        } else {
            Err(ProtocolWalkError::PostState {
                reached: reached.into_vec(),
            })
        }
    }

    /// Issue the bounded exception only for a complete, closed, zero-count
    /// suffix of this authenticated walk. The proof stays in the callback.
    #[implements("FR-1097-AC-11")]
    pub fn with_zero_count_loop<T>(
        &self,
        entry: usize,
        ctx: &mut EvalContext<'_>,
        use_loop: impl for<'proof> FnOnce(
            CompleteLoopObservation<'proof, Request, ProtocolTransition>,
            &mut EvalContext<'_>,
        ) -> T,
    ) -> Result<Option<T>, ProtocolWalkError> {
        ctx.poll().map_err(ProtocolWalkError::Stopped)?;
        let steps = self.edges.len();
        let open = ProtocolWalkError::Open { entry, steps };
        let Some(edges) = self
            .edges
            .as_slice()
            .get(entry..)
            .filter(|edges| !edges.is_empty())
        else {
            return Err(open);
        };
        let Some((entry_state, closing_state)) = self
            .positions
            .as_slice()
            .get(entry)
            .zip(self.positions.last())
        else {
            return Err(open);
        };
        let key = |position: &ReplayedPosition<ProtocolState<M>>, ctx: &mut EvalContext<'_>| {
            self.system
                .loop_state_key(&position.state, ctx)
                .map_err(ProtocolWalkError::Key)
        };
        if key(entry_state, ctx)? != key(closing_state, ctx)? {
            return Err(open);
        }
        for transition in edges {
            ctx.poll().map_err(ProtocolWalkError::Stopped)?;
            if transition.counts() {
                return Ok(None);
            }
        }
        let observation = CompleteLoopObservation {
            original_request: self.request,
            ordered_edges: edges,
            bounded: Some(CheckedProtocolLasso {
                clause: self.clause,
                trace: TemporalTrace::Lasso {
                    prefix: u64::try_from(entry)
                        .map_err(|_| ProtocolWalkError::Open { entry, steps })?,
                    loop_len: u64::try_from(edges.len())
                        .map_err(|_| ProtocolWalkError::Open { entry, steps })?,
                },
            }),
            admission: Some(ZeroCountProtocolAdmission {
                original_request: self.request,
                ordered_edges: edges,
                _private: (),
            }),
        };
        Ok(Some(use_loop(observation, ctx)))
    }
}

/// Scoped FR-329 exception for one independently reconstructed protocol lasso.
#[derive(Debug)]
pub struct CheckedProtocolLasso<'a> {
    clause: &'a CheckedTemporalClause,
    trace: TemporalTrace,
}

impl CheckedProtocolLasso<'_> {
    pub(super) fn admits(&self, clause: &CheckedTemporalClause, trace: TemporalTrace) -> bool {
        std::ptr::eq(self.clause, clause) && self.trace == trace
    }
}

/// Opaque proof that the checked protocol request admits this exact loop with
/// zero counted progress on every edge, including the closing edge.
///
/// The checked protocol owner issues this value only after validating the
/// request and every loop edge, including the closing edge. Consumers cannot
/// create it from a boolean or a `counted_edge` observation.
#[derive(Debug)]
pub struct ZeroCountProtocolAdmission<'a, Request, Edge> {
    original_request: &'a Request,
    ordered_edges: &'a [Edge],
    _private: (),
}

impl<'a, Request, Edge> ZeroCountProtocolAdmission<'a, Request, Edge> {
    /// Original checked request bound to this proof.
    #[must_use]
    pub const fn original_request(&self) -> &'a Request {
        self.original_request
    }

    /// Complete ordered loop edges, including the closing edge.
    #[must_use]
    pub const fn ordered_edges(&self) -> &'a [Edge] {
        self.ordered_edges
    }
}

/// Complete loop observation bound to its original checked request and the
/// full ordered edge sequence, including the closing edge.
///
/// This type has no public constructor. A checked owner may issue it after
/// establishing loop completeness. Ordinary bounded lassos carry no admission
/// proof and remain refused by consumers that require protocol authorization.
#[derive(Debug)]
pub struct CompleteLoopObservation<'a, Request, Edge> {
    original_request: &'a Request,
    ordered_edges: &'a [Edge],
    admission: Option<ZeroCountProtocolAdmission<'a, Request, Edge>>,
    bounded: Option<CheckedProtocolLasso<'a>>,
}

impl<'a, Request, Edge> CompleteLoopObservation<'a, Request, Edge> {
    /// Original checked request that produced this loop.
    #[must_use]
    pub const fn original_request(&self) -> &'a Request {
        self.original_request
    }

    /// Every edge in canonical loop order, including the closing edge.
    #[must_use]
    pub const fn ordered_edges(&self) -> &'a [Edge] {
        self.ordered_edges
    }

    /// Checked protocol admission for the exact request and edge sequence.
    /// Ordinary loops do not carry this proof.
    #[must_use]
    pub const fn protocol_admission(
        &self,
    ) -> Option<&ZeroCountProtocolAdmission<'a, Request, Edge>> {
        self.admission.as_ref()
    }

    /// Lend the bounded exception to FR-329's independent formula evaluator.
    pub const fn bounded_lasso(&self) -> Option<&CheckedProtocolLasso<'a>> {
        self.bounded.as_ref()
    }
}

#[cfg(test)]
mod compile_controls {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-11")]
    fn protocol_observation_lends_its_original_loop() {
        let request = 17_u32;
        let edges = [2_u32, 3, 5];
        let observation = CompleteLoopObservation {
            original_request: &request,
            ordered_edges: &edges,
            bounded: None,
            admission: Some(ZeroCountProtocolAdmission {
                original_request: &request,
                ordered_edges: &edges,
                _private: (),
            }),
        };
        let proof = observation.protocol_admission().expect("checked loop");
        assert!(std::ptr::eq(proof.original_request(), &request));
        assert!(std::ptr::eq(proof.ordered_edges(), &edges[..]));
        let ordinary = CompleteLoopObservation {
            admission: None,
            ..observation
        };
        assert!(ordinary.protocol_admission().is_none());
    }
}
