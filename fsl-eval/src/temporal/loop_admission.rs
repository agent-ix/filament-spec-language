// SPDX-License-Identifier: AGPL-3.0-or-later
//! C5 loop loans. Only the shared temporal checker can issue these values.

use super::{
    AtomReading, CaptureReading, LetterStop, TemporalLetters, TemporalOutcome, TemporalPosition,
    TemporalRefusal, TemporalTrace,
};
use crate::context::EvalContext;
use crate::model_subject::{
    C4MaterializedPosition, C4MaterializedRead, ModelInstance, ModelLetters,
};
use crate::simulation::model::{
    BorrowedPredicateError, ModelKeyExpansionError, PreparedClauseLetters,
};
use crate::simulation::protocol::{
    MemoryModel, ProtocolRefusal, ProtocolState, ProtocolSystem, ProtocolTransition,
};
use crate::simulation::{
    ExpansionFailure, StateKey, StateKeyError, SubjectSystem, TransitionSystem,
};
use filament_checked::model::temporal::{CheckedTemporalClause, FormulaNodeId};
use filament_exact::{Stop, Value};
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
    /// The protocol clause lacks its original checked letter plan.
    #[error("missing checked protocol letter preparation")]
    Preparation,
    /// The selected clause requires a bounded profile.
    #[error("protocol closure requires a bounded clause")]
    Profile,
    /// Initial admission stopped or refused.
    #[error("protocol initial admission: {0}")]
    Initial(#[from] ProtocolRefusal),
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
    prepared: &'r PreparedClauseLetters<'r, 'r>,
    positions: LeasedVec<ReplayedPosition<ProtocolState<M>>>,
    edges: LeasedVec<ProtocolTransition>,
}

impl<'r, 'm, M: MemoryModel, Request> CheckedProtocolWalk<'r, 'm, M, Request> {
    /// Admit the request's checked clause, binding and root before walking.
    #[implements("FR-1097-AC-11")]
    pub fn start(
        request: &'r Request,
        system: &'r ProtocolSystem<'m, M>,
        letters: &'r dyn ModelLetters,
        binding: &'r ModelInstance,
        initial: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ProtocolWalkError> {
        ctx.poll().map_err(ProtocolWalkError::Stopped)?;
        let prepared = letters
            .prepared_clause()
            .ok_or(ProtocolWalkError::Preparation)?;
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
            prepared,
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
        let mut reached =
            LeasedVec::on_budget(ctx.builder()).map_err(ProtocolWalkError::Storage)?;
        for (edge, state) in self.successors(ctx)? {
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
            self.retain_step(edge, state, state_key)?;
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

    /// Match one native wire step among this exact position's real enabled
    /// successors. The wire reader can choose only an index, never a state.
    /// Its own rejection retains its typed member and path.
    #[implements("FR-217-AC-11")]
    #[allow(
        clippy::type_complexity,
        reason = "the selector has its own typed wire rejection"
    )]
    pub fn advance_selected<E>(
        &mut self,
        ctx: &mut EvalContext<'_>,
        select: impl FnOnce(
            &[(ProtocolTransition, ProtocolState<M>)],
            &mut EvalContext<'_>,
        ) -> Result<usize, E>,
    ) -> Result<Result<(ProtocolTransition, StateKey), E>, ProtocolWalkError> {
        let successors = self.successors(ctx)?;
        let index = match select(&successors, ctx) {
            Ok(index) => index,
            Err(error) => return Ok(Err(error)),
        };
        let (edge, state) = successors
            .into_iter()
            .nth(index)
            .ok_or(ProtocolWalkError::NotEnabled)?;
        let state_key = self
            .system
            .canonical_state_key(&state, ctx)
            .map_err(ProtocolWalkError::Key)?;
        self.retain_step(edge.clone(), state, state_key.clone())?;
        Ok(Ok((edge, state_key)))
    }

    fn successors(
        &self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(ProtocolTransition, ProtocolState<M>)>, ProtocolWalkError> {
        ctx.poll().map_err(ProtocolWalkError::Stopped)?;
        let current = self
            .positions
            .last()
            .expect("a checked walk owns its initial state");
        let (expansion, cut) = self
            .system
            .c4_successors(&current.state, self.system.identity_limits(), ctx)
            .map_err(ProtocolWalkError::Expansion)?;
        if let Some(stop) = self.system.checked_path_stop(&cut) {
            return Err(ProtocolWalkError::Expansion(
                ModelKeyExpansionError::Expansion(stop),
            ));
        }
        Ok(expansion.successors)
    }

    fn retain_step(
        &mut self,
        edge: ProtocolTransition,
        state: ProtocolState<M>,
        state_key: StateKey,
    ) -> Result<(), ProtocolWalkError> {
        self.positions
            .push(ReplayedPosition { state, state_key })
            .map_err(ProtocolWalkError::Storage)?;
        if let Err(stop) = self.edges.push(edge) {
            self.positions.pop();
            return Err(ProtocolWalkError::Storage(stop));
        }
        Ok(())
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
            entry: Some(entry),
            trace: Some(TemporalTrace::Lasso {
                // Keep the first entry visit in the stem. Later passes enter
                // that cycle class through the original closing transition.
                prefix: u64::try_from(entry + 1)
                    .map_err(|_| ProtocolWalkError::Open { entry, steps })?,
                loop_len: u64::try_from(edges.len())
                    .map_err(|_| ProtocolWalkError::Open { entry, steps })?,
            }),
            admission: Some(ZeroCountProtocolAdmission {
                original_request: self.request,
                ordered_edges: edges,
                _private: (),
            }),
        };
        Ok(Some(use_loop(observation, ctx)))
    }

    /// Evaluate the original clause on this exact walk after the replay
    /// caller checks scheduler fairness. Letter reads come only from the
    /// walk's checked states, step occurrences, preparation and instance.
    #[implements("FR-1097-AC-11")]
    pub fn evaluate_lasso(
        &self,
        proof: &CompleteLoopObservation<'_, Request, ProtocolTransition>,
        letters: &crate::simulation::model::ClauseLetters<'_, '_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<TemporalOutcome, TemporalRefusal> {
        let refused = || TemporalRefusal::LassoUnderBoundedProfile {
            profile: self.clause.profile(),
        };
        let trace = proof.trace.ok_or_else(refused)?;
        let entry = proof.entry.ok_or_else(refused)?;
        if !letters
            .prepared_clause()
            .is_some_and(|prepared| std::ptr::addr_eq(prepared, self.prepared))
            || !std::ptr::eq(proof.original_request, self.request)
            || !self
                .edges()
                .get(entry..)
                .is_some_and(|edges| std::ptr::eq(edges, proof.ordered_edges))
            || proof.protocol_admission().is_none()
        {
            return Err(refused());
        }
        let mut letters = ProtocolReplayLetters {
            walk: self,
            letters,
            entry,
            captures: std::collections::BTreeMap::new(),
            activation: None,
        };
        super::evaluate_with_enabledness(self.clause, trace, &mut letters, ctx)
    }
}

struct ProtocolReplayLetters<'a, 'r, 'm, M: MemoryModel, Request> {
    walk: &'a CheckedProtocolWalk<'r, 'm, M, Request>,
    letters: &'a crate::simulation::model::ClauseLetters<'a, 'r>,
    entry: usize,
    captures: std::collections::BTreeMap<u64, Vec<Value>>,
    activation: Option<u64>,
}

impl<M: MemoryModel, Request> ProtocolReplayLetters<'_, '_, '_, M, Request> {
    fn state_at(&self, position: TemporalPosition) -> Result<&ProtocolState<M>, LetterStop> {
        let index = usize::try_from(position.index())
            .map_err(|_| super::letters::letter_stop("protocol-loop", "checked-position-index"))?;
        let state = self.walk.positions().get(index).ok_or_else(|| {
            super::letters::letter_stop("protocol-loop", "checked-position-index")
        })?;
        let actual_step = index
            .checked_sub(1)
            .and_then(|edge| self.walk.edges().get(edge));
        if self.letters.step_reads().reads_any() {
            self.letters
                .at_step(self.walk.system.step_position(actual_step));
        }
        Ok(&state.state)
    }
}

impl<M: MemoryModel, Request> TemporalLetters for ProtocolReplayLetters<'_, '_, '_, M, Request> {
    fn begin_position(
        &mut self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(), LetterStop> {
        let state = self.state_at(position)?;
        self.letters
            .begin_temporal_position(&self.walk.system.atom_state(state), position, ctx)
    }

    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let state = self.walk.system.atom_state(self.state_at(position)?);
        if self.reads_captures(atom) {
            let captures = self
                .activation
                .and_then(|activation| self.captures.get(&activation))
                .ok_or_else(|| {
                    super::letters::letter_stop("protocol-loop", "checked-activation-captures")
                })?;
            Ok(self
                .letters
                .atom_under(atom, self.walk.binding, &state, captures, ctx)?)
        } else {
            Ok(self.letters.atom(atom, self.walk.binding, &state, ctx)?)
        }
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let state = self.walk.system.atom_state(self.state_at(position)?);
        Ok(self.letters.activation(self.walk.binding, &state, ctx)?)
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        let state = self.walk.system.atom_state(self.state_at(position)?);
        let (reading, values) = self
            .letters
            .capture_values(self.walk.binding, &state, ctx)?;
        if reading == CaptureReading::Fixed {
            self.captures.insert(position.index(), values);
        }
        Ok(reading)
    }

    fn reads_captures(&self, atom: FormulaNodeId) -> bool {
        self.walk.prepared.atom_reads_captures(atom)
    }

    fn select_activation(&mut self, activation: TemporalPosition) -> Result<(), LetterStop> {
        self.activation = Some(activation.index());
        Ok(())
    }

    fn counts_step(&self, position: TemporalPosition) -> bool {
        usize::try_from(position.index())
            .ok()
            .and_then(|index| index.checked_sub(1))
            .and_then(|edge| self.walk.edges().get(edge))
            .is_none_or(ProtocolTransition::counts)
    }

    fn counts_loop_edge(&self) -> bool {
        self.walk
            .edges()
            .get(self.entry)
            .is_none_or(ProtocolTransition::counts)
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
    entry: Option<usize>,
    trace: Option<TemporalTrace>,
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
            entry: None,
            trace: None,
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
