// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-578: a read-only view of a linked protocol's steps for a
//! protocol-level refinement decided outside FSL.
//!
//! The view is the protocol's reachable state graph under the one `fsl-eval`
//! protocol transition system, read through [`AbstractProtocolSystem`]: no
//! step rule is stated here. Each step keeps its `fsl-eval` transition, its
//! kind, its control's and channel's checked node ids and its binder record;
//! the view decides nothing about hiding, refinement or composition.
//!
//! A protocol the system steps only up to a bound is never a view: a
//! construct `fsl-eval` refuses to step, an `activation on each` clause and a
//! replicated role are returned as [`UnsteppedConstruct`]s with no steps, and
//! a state a method bound cut, or the caller's state limit, refuses the view.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, VecDeque};

use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::{ModelFinding, ModelSystem, TerminalClass};
use fsl_eval::simulation::protocol::{ProtocolRefusal, ProtocolTransition, StepKind};

use super::protocol_system::AbstractProtocolSystem;
use fsl_replay_base::protocol_analysis::arena::vocabulary::ArenaNames;

pub(super) use fsl_replay_base::refinement::vocabulary::{
    ProtocolStep, ProtocolStepView, ProtocolSteps, StateIndex, StepViewRefusal, UnsteppedConstruct,
};

/// FR-578: the step view over the protocol subject `subject`, whose clause's
/// steps resolve to the linked package's nodes through `names`
/// ([`crate::spine::arena_names`]), after the dynamic constructs
/// `unstepped` the linked package holds, exploring at most `max_states`
/// states. The linked-package entry is `fsl_analyze`'s
/// `protocol_analysis::protocol_step_view`.
///
/// # Errors
///
/// [`StepViewRefusal`] when the subject does not admit, an expansion stops,
/// a state is undetermined or cut, a step's node has no unique name, or the
/// protocol reaches more than `max_states` states.
#[implements("FR-578-AC-1")]
#[implements("FR-578-AC-2")]
#[implements("FR-578-AC-4")]
#[implements("FR-578-AC-7")]
pub fn step_view_over(
    mut unstepped: Vec<UnsteppedConstruct>,
    names: &ArenaNames,
    subject: &ProtocolSubject<'_>,
    max_states: usize,
) -> Result<ProtocolStepView, StepViewRefusal> {
    let model = ModelSystem::new(subject.model.simulation.clone())
        .map_err(|failure| StepViewRefusal::Admission(Box::new(failure)))?;
    let system = match AbstractProtocolSystem::new(model, subject) {
        Ok(system) => system,
        Err(ProtocolRefusal::Unsupported(construct)) => {
            unstepped.push(UnsteppedConstruct::Construct(construct));
            return Ok(ProtocolStepView::Unsupported(unstepped));
        }
        Err(refusal)
            if refusal.code() == fsl_foundation::diagnostic::Code::UnsupportedConstruct =>
        {
            unstepped.push(UnsteppedConstruct::Refused(refusal));
            return Ok(ProtocolStepView::Unsupported(unstepped));
        }
        // A replicated role the subject gives no population is still the
        // dynamic construct, not a request fault.
        Err(_) if !unstepped.is_empty() => return Ok(ProtocolStepView::Unsupported(unstepped)),
        Err(refusal) => return Err(StepViewRefusal::Protocol(refusal)),
    };
    if !unstepped.is_empty() {
        return Ok(ProtocolStepView::Unsupported(unstepped));
    }
    explore(&system, names, max_states).map(ProtocolStepView::Steps)
}

fn explore(
    system: &AbstractProtocolSystem<'_>,
    names: &ArenaNames,
    max_states: usize,
) -> Result<ProtocolSteps, StepViewRefusal> {
    let mut index: BTreeMap<Vec<u8>, StateIndex> = BTreeMap::new();
    let mut pending = VecDeque::new();
    let mut admit = |state, pending: &mut VecDeque<_>| -> Result<StateIndex, StepViewRefusal> {
        let (key, _) = system
            .state_key(&state)
            .map_err(StepViewRefusal::Encoding)?;
        if let Some(found) = index.get(&key) {
            return Ok(*found);
        }
        if index.len() == max_states {
            return Err(StepViewRefusal::StateLimit { max_states });
        }
        let at = StateIndex(index.len());
        index.insert(key, at);
        pending.push_back((at, state));
        Ok(at)
    };
    let mut initial = Vec::new();
    for state in system.initial() {
        initial.push(admit(
            state.map_err(StepViewRefusal::Protocol)?,
            &mut pending,
        )?);
    }
    initial.sort();
    initial.dedup();
    let mut final_states = Vec::new();
    let mut steps = Vec::new();
    // States are expanded in discovery order, so the steps are appended in
    // ascending source index.
    while let Some((at, state)) = pending.pop_front() {
        let ((expansion, terminal), cut) = system
            .successors_cut_and_terminal(&state)?
            .ok_or(StepViewRefusal::Fault)?;
        if cut.memory || cut.instances {
            return Err(StepViewRefusal::Cut(at));
        }
        if expansion.findings.iter().any(undetermined) {
            return Err(StepViewRefusal::Undetermined(at));
        }
        match terminal {
            TerminalClass::Intended => final_states.push(at),
            TerminalClass::NotTerminal | TerminalClass::Deadlocked => {}
            TerminalClass::Undefined { .. } | TerminalClass::Undecided { .. } => {
                return Err(StepViewRefusal::Undetermined(at))
            }
        }
        for (transition, successor) in expansion.successors {
            let to = admit(successor, &mut pending)?;
            steps.push(step(system, names, at, to, transition)?);
        }
    }
    Ok(ProtocolSteps {
        states: index.len(),
        initial,
        final_states,
        steps,
        assumptions: system.assumption_fairness()?,
    })
}

/// Whether `finding` leaves its state's behaviour undetermined: an
/// undecided evaluation, or a weak-access shape `fsl-eval` reports with no
/// successor. A violated invariant is decided and leaves the state served.
fn undetermined(finding: &ModelFinding) -> bool {
    match finding {
        ModelFinding::InvariantUndetermined { .. }
        | ModelFinding::ProtocolExpressionUndetermined { .. }
        | ModelFinding::ContractUndetermined { .. }
        | ModelFinding::WeakAccessShape(_) => true,
        ModelFinding::InvariantViolated { .. }
        | ModelFinding::WeakAccessDeferred { .. }
        | ModelFinding::WeakAccessShared { .. } => false,
    }
}

fn step(
    system: &AbstractProtocolSystem<'_>,
    names: &ArenaNames,
    from: StateIndex,
    to: StateIndex,
    transition: ProtocolTransition,
) -> Result<ProtocolStep, StepViewRefusal> {
    let unnamed = |what: &str| StepViewRefusal::UnnamedNode(what.to_owned());
    // A `finish` step names the clause's `finish` member, not a control.
    let node = match (transition.kind(), transition.node()) {
        (StepKind::Finish, _) => Some(names.finish().clone()),
        (_, Some(path)) => {
            let name = path.rsplit('/').next().unwrap_or(path);
            Some(
                names
                    .control_members()
                    .get(name)
                    .and_then(Option::as_ref)
                    .ok_or_else(|| unnamed(path))?
                    .clone(),
            )
        }
        (_, None) => None,
    };
    let channel = match transition.kind() {
        StepKind::Send => transition.send_record().map(|record| record.channel()),
        StepKind::Receive => transition.received().map(|(channel, _, _)| channel),
        _ => None,
    };
    let channel = match channel {
        Some(qualified) => {
            let name = qualified.rsplit("::").next().unwrap_or(qualified);
            Some(
                names
                    .channel_members()
                    .get(name)
                    .and_then(Option::as_ref)
                    .ok_or_else(|| unnamed(qualified))?
                    .clone(),
            )
        }
        None => None,
    };
    Ok(ProtocolStep {
        from,
        to,
        kind: transition.kind(),
        node,
        channel,
        record: system.binder_record_bytes(&transition)?,
        transition,
    })
}
