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

use std::collections::{BTreeMap, VecDeque};

use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::{ModelFinding, ModelSystem, TerminalClass};
use fsl_eval::simulation::protocol::{ProtocolRefusal, ProtocolTransition, StepKind};
use ix_trace_rs::implements;

use fsl_replay_base::refinement::protocol_system::vocabulary::AbstractProtocolSystem;
use fsl_replay_certificate_check::certificate::refinement_fairness::protocol_assumption_fairness;
use super::protocol_system::{ protocol_binder_record_bytes, protocol_initial,
    protocol_state_key, protocol_successors_cut_and_terminal,
};
use super::vocabulary::{
    ProtocolStep, ProtocolStepView, ProtocolSteps, StateIndex, StepViewRefusal, UnsteppedConstruct,
};
use crate::protocol_analysis::arena::vocabulary::ArenaNames;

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
#[implements("FR-578-AC-3")]
pub fn step_view_over(
    mut unstepped: Vec<UnsteppedConstruct>,
    names: &ArenaNames,
    subject: &ProtocolSubject<'_>,
    max_states: usize,
) -> Result<ProtocolStepView, StepViewRefusal> {
    let model = ModelSystem::new(subject.model.simulation.clone())
        .map_err(|failure| StepViewRefusal::Admission(Box::new(failure)))?;
    let system = match super::protocol_system::protocol_new(model, subject) {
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

#[implements("FR-578-AC-1", "FR-578-AC-2", "FR-578-AC-4", "FR-578-AC-7")]
fn explore(
    system: &AbstractProtocolSystem<'_>,
    names: &ArenaNames,
    max_states: usize,
) -> Result<ProtocolSteps, StepViewRefusal> {
    let mut index: BTreeMap<Vec<u8>, StateIndex> = BTreeMap::new();
    let mut pending = VecDeque::new();
    let mut admit = |state, pending: &mut VecDeque<_>| -> Result<StateIndex, StepViewRefusal> {
        let (key, _) = protocol_state_key(system, &state).map_err(StepViewRefusal::Encoding)?;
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
    for state in protocol_initial(system) {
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
        let ((expansion, terminal), cut) =
            protocol_successors_cut_and_terminal(system, &state)?.ok_or(StepViewRefusal::Fault)?;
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
        assumptions: protocol_assumption_fairness(system)?,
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

#[implements("FR-578-AC-1", "FR-578-AC-7")]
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
        (_, Some(path)) => Some(
            names
                .control_members()
                .get(path.rsplit('/').next().unwrap_or(path))
                .and_then(Option::as_ref)
                .ok_or_else(|| unnamed(path))?
                .clone(),
        ),
        (_, None) => None,
    };
    let channel = match transition.kind() {
        StepKind::Send => transition.send_record().map(|record| record.channel()),
        StepKind::Receive => transition.received().map(|(channel, _, _)| channel),
        _ => None,
    };
    let channel = match channel {
        Some(qualified) => Some(
            names
                .channel_members()
                .get(qualified.rsplit("::").next().unwrap_or(qualified))
                .and_then(Option::as_ref)
                .ok_or_else(|| unnamed(qualified))?
                .clone(),
        ),
        None => None,
    };
    Ok(ProtocolStep {
        from,
        to,
        kind: transition.kind(),
        node,
        channel,
        record: protocol_binder_record_bytes(system, &transition)?,
        transition,
    })
}
