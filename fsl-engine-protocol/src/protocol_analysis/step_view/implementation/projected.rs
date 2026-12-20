// SPDX-License-Identifier: AGPL-3.0-or-later
//! Channel observations over FR-205 classes, with concrete walk reconstruction.

use std::collections::BTreeSet;

use filament_contract_model::CheckedNodeId;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::protocol::{ProtocolTransition, StepKind};
use fsl_eval::simulation::StateKey;
use fsl_replay_base::protocol_analysis::arena::vocabulary::ArenaNames;
use ix_trace_rs::implements;

use super::{
    expand, explore, keyed, open, step, AbstractProtocolSystem, Exploration,
    ProtocolAssumptionFairness, ProtocolCandidate, ProtocolStep, StateIndex, StepViewRefusal,
    UnsteppedConstruct,
};
pub use fsl_replay_base::refinement::vocabulary::{
    ConcreteRefinementRun, RefinementEdge, RefinementLabel, RefinementPathError,
};
use RefinementPathError::{InvalidPath, StepLimit};

/// A complete projection or the ordered list of constructs preventing one.
#[derive(Debug)]
pub enum ProtocolRefinementView<'a> {
    /// The reachable classes and their observable steps.
    Steps(Box<ProtocolRefinementGraph<'a>>),
    /// The same dynamic or unsupported constructs as in the exact view.
    Unsupported(Vec<UnsteppedConstruct>),
}

/// A channel projection tied to its original system. No representative's
/// concrete transition is retained as evidence for a future visit.
pub struct ProtocolRefinementGraph<'a> {
    system: AbstractProtocolSystem<'a>,
    names: ArenaNames,
    visible: BTreeSet<CheckedNodeId>,
    graph: Exploration<RefinementEdge>,
}

impl std::fmt::Debug for ProtocolRefinementGraph<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ProtocolRefinementGraph")
            .field("states", &self.states())
            .field("edges", &self.edges())
            .finish_non_exhaustive()
    }
}

#[implements("FR-578-AC-8", "FR-578-AC-9", "FR-578-AC-10")]
fn label(step: &ProtocolStep, visible: &BTreeSet<CheckedNodeId>) -> RefinementLabel {
    match (
        step.kind,
        step.channel.as_ref().filter(|id| visible.contains(*id)),
    ) {
        (StepKind::Send, Some(id)) => RefinementLabel::Send(id.clone()),
        (StepKind::Receive, Some(id)) => RefinementLabel::Receive(id.clone()),
        _ => RefinementLabel::Internal,
    }
}

/// Project one admitted protocol onto the supplied checked channels.
///
/// # Errors
/// Returns the exact view's refusals, counting distinct cycle keys against
/// the caller's state limit.
#[implements("FR-578-AC-8")]
pub(crate) fn refinement_view_over<'a>(
    mut unstepped: Vec<UnsteppedConstruct>,
    names: ArenaNames,
    subject: &ProtocolSubject<'a>,
    visible_channels: &[CheckedNodeId],
    max_states: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<ProtocolRefinementView<'a>, StepViewRefusal> {
    let Some(system) = open(subject, &mut unstepped, ctx)? else {
        return Ok(ProtocolRefinementView::Unsupported(unstepped));
    };
    let visible = visible_channels.iter().cloned().collect();
    let graph = explore(
        &system,
        &names,
        max_states,
        |state, ctx| system.loop_state_key(state, ctx),
        |step| RefinementEdge {
            from: step.from,
            to: step.to,
            label: label(&step, &visible),
        },
        ctx,
    )?;
    Ok(ProtocolRefinementView::Steps(Box::new(
        ProtocolRefinementGraph {
            system,
            names,
            visible,
            graph,
        },
    )))
}

impl ProtocolRefinementGraph<'_> {
    /// Number of reachable cycle keys.
    #[must_use]
    pub fn states(&self) -> usize {
        self.graph.index.len()
    }

    /// Initial classes in discovery order.
    #[must_use]
    pub fn initial(&self) -> &[StateIndex] {
        &self.graph.initial
    }

    /// Classes at intended terminals.
    #[must_use]
    pub fn final_states(&self) -> &[StateIndex] {
        &self.graph.final_states
    }

    /// FR-148 assumptions of the admitted subject.
    #[must_use]
    pub fn assumptions(&self) -> &[ProtocolAssumptionFairness] {
        &self.graph.assumptions
    }

    /// One edge per successor, indexed by position in this slice.
    #[must_use]
    pub fn edges(&self) -> &[RefinementEdge] {
        &self.graph.steps
    }

    /// Lift a connected stem and one traversal of a closed internal cycle.
    ///
    /// # Errors
    /// Refuses an invalid path, a step limit overrun or an exploration stop.
    #[implements("FR-578-AC-9", "FR-578-AC-10")]
    pub fn lift(
        &self,
        stem: &[usize],
        cycle: &[usize],
        max_steps: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConcreteRefinementRun, RefinementPathError> {
        let path = self.path(stem, cycle, max_steps, None)?;
        let mut transitions = Vec::with_capacity(path.len());
        let mut state = self.start(path[0].from, ctx)?;
        for edge in path {
            let (taken, next) = self.follow(&state, edge, None, ctx)?;
            transitions.push(taken);
            state = next;
        }
        Ok(ConcreteRefinementRun {
            transitions,
            split: stem.len(),
        })
    }

    /// Verify a concrete walk by expanding afresh from its initial state.
    ///
    /// # Errors
    /// Refuses an invalid path or evidence, a step limit overrun or a system stop.
    #[implements("FR-578-AC-10")]
    pub fn replay(
        &self,
        stem: &[usize],
        cycle: &[usize],
        run: &ConcreteRefinementRun,
        max_steps: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), RefinementPathError> {
        let path = self.path(stem, cycle, max_steps, Some(run))?;
        let mut state = self.start(path[0].from, ctx)?;
        let mut entry = None;
        for (position, (edge, offered)) in path.into_iter().zip(&run.transitions).enumerate() {
            if position == run.split {
                entry = Some(self.key(&state, ctx)?);
            }
            let (_, next) = self.follow(&state, edge, Some(offered), ctx)?;
            state = next;
        }
        if entry != Some(self.key(&state, ctx)?) {
            return Err(InvalidPath);
        }
        Ok(())
    }

    #[implements("FR-578-AC-9", "FR-578-AC-10")]
    fn path(
        &self,
        stem: &[usize],
        cycle: &[usize],
        max_steps: usize,
        run: Option<&ConcreteRefinementRun>,
    ) -> Result<Vec<&RefinementEdge>, RefinementPathError> {
        let count = stem
            .len()
            .checked_add(cycle.len())
            .ok_or(StepLimit { max_steps })?;
        if count > max_steps || run.is_some_and(|r| r.transitions.len() > max_steps) {
            return Err(StepLimit { max_steps });
        }
        if cycle.is_empty()
            || run.is_some_and(|r| r.split != stem.len() || r.transitions.len() != count)
        {
            return Err(InvalidPath);
        }
        let path = stem
            .iter()
            .chain(cycle)
            .map(|&id| self.edges().get(id).ok_or(InvalidPath))
            .collect::<Result<Vec<_>, _>>()?;
        if !self.initial().contains(&path[0].from)
            || path.windows(2).any(|pair| pair[0].to != pair[1].from)
            || path[stem.len()..]
                .iter()
                .any(|edge| edge.label != RefinementLabel::Internal)
            || path[count - 1].to != path[stem.len()].from
        {
            return Err(InvalidPath);
        }
        Ok(path)
    }

    #[implements("FR-578-AC-9", "FR-578-AC-10")]
    fn key(
        &self,
        state: &ProtocolCandidate,
        ctx: &EvalContext<'_>,
    ) -> Result<StateKey, StepViewRefusal> {
        self.system.loop_state_key(state, ctx).map_err(keyed)
    }

    #[implements("FR-578-AC-9", "FR-578-AC-10")]
    fn start(
        &self,
        at: StateIndex,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolCandidate, RefinementPathError> {
        let mut stream = self.system.initial();
        while let Some(initial) = stream.next_with(ctx) {
            let state = initial.map_err(StepViewRefusal::Protocol)?;
            if self.graph.index.get(&self.key(&state, ctx)?) == Some(&at) {
                return Ok(state);
            }
        }
        Err(InvalidPath)
    }

    /// Every comparison concerns this one enabled successor. Another concrete
    /// choice can realize the same projected edge with different evidence.
    #[implements("FR-578-AC-9", "FR-578-AC-10")]
    fn follow(
        &self,
        state: &ProtocolCandidate,
        edge: &RefinementEdge,
        offered: Option<&ProtocolTransition>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(ProtocolTransition, ProtocolCandidate), RefinementPathError> {
        let (successors, _) = expand(&self.system, state, edge.from, ctx)?;
        for (transition, next) in successors {
            if offered.is_some_and(|listed| listed != &transition) {
                continue;
            }
            if self.graph.index.get(&self.key(&next, ctx)?) != Some(&edge.to) {
                continue;
            }
            let actual = step(&self.system, &self.names, edge.from, edge.to, transition)?;
            if label(&actual, &self.visible) != edge.label {
                continue;
            }
            if let Some(listed) = offered {
                if listed.send_record() != actual.transition.send_record()
                    || listed.memory_component() != actual.transition.memory_component()
                    || listed.finished_recovery_summary()
                        != actual.transition.finished_recovery_summary()
                    || self
                        .system
                        .binder_record_bytes(listed)
                        .map_err(StepViewRefusal::Stopped)?
                        != actual.record
                {
                    continue;
                }
            }
            return Ok((actual.transition, next));
        }
        Err(InvalidPath)
    }
}
