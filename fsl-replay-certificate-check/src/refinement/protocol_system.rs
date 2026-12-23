// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-148: a memory-model-independent handle over the abstract
//! `ProtocolSystem`. Its state variant is fixed when the system is opened,
//! so candidate protocol states keep the selected memory component and
//! canonical protocol identity during refinement exploration and replay.

use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::{ModelFinding, ModelSimState, ModelSystem};
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolRefusal, ProtocolState, ProtocolSystem, ProtocolTransition, Sc,
    SubjectMemory,
};
use fsl_eval::simulation::{
    Cut, Expansion, ExpansionFailure, InitialStream, StateKeyError, SubjectSystem, TransitionSystem,
};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::Setting;
use ix_trace_rs::implements;

use self::vocabulary::AbstractProtocolSystem;
pub(crate) use self::vocabulary::{ProtocolSystemKind, ReplayStop};
pub(crate) use fsl_replay_base::refinement::protocol_system::vocabulary;

use super::vocabulary::RequiredTemporalFairness;
use super::ProtocolCandidate;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

/// A bounded expansion of a protocol candidate with its terminal class.
type ExpandedAndClassified = (
    Expansion<ProtocolTransition, ProtocolCandidate, ModelFinding>,
    fsl_eval::simulation::model::TerminalClass,
);

/// Open a genuine admitted-package protocol while its subject remains live.
#[implements("FR-630-AC-13")]
pub(crate) fn protocol_new_package<'a>(
    model: ModelSystem<'a>,
    subject: &'a ProtocolSubject<'a>,
    ctx: &mut EvalContext<'_>,
) -> Result<AbstractProtocolSystem<'a>, ProtocolRefusal> {
    let bound = fsl_eval::simulation::protocol::live_instance_bound(None);
    let inner = match SubjectMemory::of(&subject.memory, None, None) {
        SubjectMemory::Sc => ProtocolSystemKind::Sc(
            ProtocolSystem::new_package(model, subject, Sc, ctx)?.with_max_live_instances(bound),
        ),
        SubjectMemory::Tso(memory) => ProtocolSystemKind::Tso(
            ProtocolSystem::new_package(model, subject, memory, ctx)?
                .with_max_live_instances(bound),
        ),
        SubjectMemory::Ra(memory) => ProtocolSystemKind::Ra(
            ProtocolSystem::new_package(model, subject, memory, ctx)?
                .with_max_live_instances(bound),
        ),
    };
    Ok(AbstractProtocolSystem {
        inner,
        required_temporal_fairness: Vec::new(),
        replay_transitions: fsl_replay_spine::spine::protocol_replay::default_replay_transitions(
            ctx.bounds().cancel(),
        ),
        protocol: subject.protocol.clone(),
        memory: subject.memory.clone(),
    })
}

/// Open the selected protocol system using the model and bindings already
/// admitted for the refinement's abstract subject.
#[implements("FR-148-AC-6", "FR-148-AC-8")]
pub fn protocol_new<'a>(
    model: ModelSystem<'a>,
    subject: &ProtocolSubject<'a>,
    ctx: &mut EvalContext<'_>,
) -> Result<AbstractProtocolSystem<'a>, ProtocolRefusal> {
    let evaluator = subject.model.simulation.input.evaluator;
    let checked_protocol =
        evaluator
            .protocol(&subject.protocol)
            .ok_or_else(|| ProtocolRefusal::UnknownProtocol {
                protocol: subject.protocol.clone(),
            })?;
    let package = subject
        .model
        .simulation
        .source_package()
        .ok_or(ProtocolRefusal::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "protocol-refinement",
                "the-refinement-reads-source-forms",
            ),
        ))?;
    let mut required_temporal_fairness = Vec::new();
    for requirement in checked_protocol.requirements() {
        let Some(clause) = package
            .checked()
            .temporal_clauses()
            .get(requirement.temporal())
        else {
            return Err(ProtocolRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "protocol-refinement",
                    "a-checked-temporal-requirement-has-a-clause",
                ),
            ));
        };
        required_temporal_fairness.extend(clause.clause().fairness().iter().cloned().map(
            |constraint| RequiredTemporalFairness {
                clause: clause.identity().clone(),
                constraint,
            },
        ));
    }
    let bound = fsl_eval::simulation::protocol::live_instance_bound(None);
    let inner = match SubjectMemory::of(&subject.memory, None, None) {
        SubjectMemory::Sc => ProtocolSystemKind::Sc(
            ProtocolSystem::new(model, subject, Sc, ctx)?.with_max_live_instances(bound),
        ),
        SubjectMemory::Tso(memory) => ProtocolSystemKind::Tso(
            ProtocolSystem::new(model, subject, memory, ctx)?.with_max_live_instances(bound),
        ),
        SubjectMemory::Ra(memory) => ProtocolSystemKind::Ra(
            ProtocolSystem::new(model, subject, memory, ctx)?.with_max_live_instances(bound),
        ),
    };
    Ok(AbstractProtocolSystem {
        inner,
        required_temporal_fairness,
        replay_transitions: fsl_replay_spine::spine::protocol_replay::default_replay_transitions(
            ctx.bounds().cancel(),
        ),
        protocol: subject.protocol.clone(),
        memory: subject.memory.clone(),
    })
}

/// Bound the protocol closures one replay runs over this system to
/// `max_transitions` in total, counting from none consumed (FR-255-AC-30).
#[implements("FR-255-AC-30")]
pub(crate) fn protocol_bound_replay_transitions(
    owner: &AbstractProtocolSystem<'_>,
    max_transitions: u64,
    cancel: &filament_exact::Cancel,
) {
    owner.replay_transitions.max.set(max_transitions);
    owner.replay_transitions.consumed.set(0);
    *owner.replay_transitions.retained.borrow_mut() =
        fsl_replay_spine::spine::protocol_replay::fresh_replay_retained(None, cancel);
}

/// Charge the retained bytes of this replay's closures to the caller's
/// item allowance `retained` instead of a fresh one: a clone shares its
/// counters, so the check and the replay spend one allowance
/// (FR-255-AC-28). Call after [`protocol_bound_replay_transitions`].
#[implements("FR-255-AC-47")]
#[implements("FR-255-AC-28")]
pub(crate) fn protocol_share_replay_retained(
    owner: &AbstractProtocolSystem<'_>,
    retained: &Budget,
) {
    *owner.replay_transitions.retained.borrow_mut() = retained.clone();
}

/// Bound the bytes the closure paths of one replay retain to `bytes`
/// (`analysis.retained_bytes`), counting from none used. Call after
/// [`protocol_bound_replay_transitions`], which restores the default.
#[implements("FR-255-AC-47")]
pub fn protocol_bound_replay_retained(
    owner: &AbstractProtocolSystem<'_>,
    bytes: u64,
    cancel: &filament_exact::Cancel,
) {
    *owner.replay_transitions.retained.borrow_mut() =
        fsl_replay_spine::spine::protocol_replay::fresh_replay_retained(Some(bytes), cancel);
}

/// The `analysis.retained_bytes` allowance the closure paths of this
/// replay are charged to. Clones share its total.
#[must_use]
pub fn protocol_replay_retained(owner: &AbstractProtocolSystem<'_>) -> Budget {
    owner.replay_transitions.retained.borrow().clone()
}

/// Charge `expanded` transitions and `bytes` of retained closure state
/// to the replay's allowance before they are stored.
///
/// # Errors
///
/// The limit reached: `max_transitions` or `analysis.retained_bytes`.
#[implements("FR-255-AC-47")]
pub(crate) fn protocol_charge_replay(
    owner: &AbstractProtocolSystem<'_>,
    expanded: u64,
    bytes: u64,
) -> Result<(), ReplayStop> {
    let (max, consumed) = protocol_replay_transitions(owner);
    let total = consumed.saturating_add(expanded);
    if total > max {
        return Err(ReplayStop::Limit(
            ModelCheckLimit::MaxTransitions.stop_record(max, None),
        ));
    }
    match protocol_replay_retained(owner).charge(Setting::AnalysisRetainedBytes, bytes) {
        Ok(()) => {
            owner.replay_transitions.consumed.set(total);
            Ok(())
        }
        Err(BudgetStop::Limit(limit)) => Err(ReplayStop::Limit(
            ModelCheckLimit::AnalysisRetainedBytes.stop_record(limit.configured_bound(), None),
        )),
        Err(BudgetStop::Cancelled(_)) => Err(ReplayStop::Cancelled),
        Err(BudgetStop::Kernel(_) | BudgetStop::NotHeld(_)) => Err(ReplayStop::Fault),
    }
}

/// The total transition allowance of the replay and what it has used.
#[must_use]
pub fn protocol_replay_transitions(owner: &AbstractProtocolSystem<'_>) -> (u64, u64) {
    (
        owner.replay_transitions.max.get(),
        owner.replay_transitions.consumed.get(),
    )
}

/// Record `expanded` more transitions as used by the replay.
#[implements("FR-255-AC-30")]
pub(crate) fn protocol_charge_replay_transitions(
    owner: &AbstractProtocolSystem<'_>,
    expanded: u64,
) {
    let used = &owner.replay_transitions.consumed;
    used.set(used.get().saturating_add(expanded));
}

/// The abstract model shared with the ordinary refinement mapper.
pub(crate) fn protocol_model<'a, 's>(owner: &'s AbstractProtocolSystem<'a>) -> &'s ModelSystem<'a> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => system.model(),
        ProtocolSystemKind::Tso(system) => system.model(),
        ProtocolSystemKind::Ra(system) => system.model(),
    }
}

/// Initial states of the abstract protocol, settled one at a time.
#[implements("FR-148-AC-1")]
pub fn protocol_initial<'a, 's>(
    owner: &'s AbstractProtocolSystem<'a>,
) -> Box<dyn InitialStream<ProtocolCandidate, ProtocolRefusal> + 's> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => {
            Box::new(Candidates(system.initial_iter(), ProtocolCandidate::Sc))
        }
        ProtocolSystemKind::Tso(system) => {
            Box::new(Candidates(system.initial_iter(), ProtocolCandidate::Tso))
        }
        ProtocolSystemKind::Ra(system) => {
            Box::new(Candidates(system.initial_iter(), ProtocolCandidate::Ra))
        }
    }
}

/// The initial states of one memory variant as protocol candidates.
struct Candidates<S, M: MemoryModel>(S, fn(ProtocolState<M>) -> ProtocolCandidate);

impl<M: MemoryModel, S: InitialStream<ProtocolState<M>, ProtocolRefusal>>
    InitialStream<ProtocolCandidate, ProtocolRefusal> for Candidates<S, M>
{
    fn next_with(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<ProtocolCandidate, ProtocolRefusal>> {
        let candidate = self.1;
        self.0.next_with(ctx).map(|state| state.map(candidate))
    }
}

/// The model state embedded in one protocol candidate.
pub(crate) fn protocol_model_state<'s>(
    owner: &AbstractProtocolSystem<'_>,
    state: &'s ProtocolCandidate,
) -> Option<&'s ModelSimState> {
    match (&owner.inner, state) {
        (ProtocolSystemKind::Sc(_), ProtocolCandidate::Sc(state)) => Some(state.model()),
        (ProtocolSystemKind::Tso(_), ProtocolCandidate::Tso(state)) => Some(state.model()),
        (ProtocolSystemKind::Ra(_), ProtocolCandidate::Ra(state)) => Some(state.model()),
        _ => None,
    }
}

/// The checked binder names of a step node, in the same order as its
/// emitted record. Scalar binders use a one-field observation record.
pub(crate) fn protocol_binder_names(
    owner: &AbstractProtocolSystem<'_>,
    transition: &ProtocolTransition,
) -> Option<Vec<String>> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => system.transition_binder_names(transition),
        ProtocolSystemKind::Tso(system) => system.transition_binder_names(transition),
        ProtocolSystemKind::Ra(system) => system.transition_binder_names(transition),
    }
}

/// The declared types of the binders of the step node a row spells
/// `node`, in the order of its record: the type of the field each
/// node-row argument fills (FR-141-AC-15). `node` is a full control path
/// when it has a `/`, else the node's own name, which must name exactly
/// one control; otherwise no types are returned.
#[implements("FR-141-AC-15", "FR-141-AC-16")]
pub(crate) fn protocol_node_binder_types<'s>(
    owner: &'s AbstractProtocolSystem<'_>,
    node: &str,
) -> Vec<&'s filament_exact::ValueType> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => system.protocol_node_binder_types(node),
        ProtocolSystemKind::Tso(system) => system.protocol_node_binder_types(node),
        ProtocolSystemKind::Ra(system) => system.protocol_node_binder_types(node),
    }
}

/// FR-148/FR-379: classify one admitted protocol candidate with its
/// checked terminal declaration.
#[implements("FR-148-AC-11")]
pub(crate) fn protocol_terminal_class(
    owner: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<fsl_eval::simulation::model::TerminalClass>, ExpansionFailure> {
    protocol_successors_and_terminal(owner, state, ctx)
        .map(|result| result.map(|(_, terminal)| terminal))
}

/// One bounded expansion and its terminal classification for an
/// admitted protocol candidate.
#[implements("FR-148-AC-11")]
pub(crate) fn protocol_successors_and_terminal(
    owner: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ExpandedAndClassified>, ExpansionFailure> {
    protocol_successors_cut_and_terminal(owner, state, ctx)
        .map(|result| result.map(|(expanded, _)| expanded))
}

/// [`protocol_successors_and_terminal`] with what a method bound (the
/// memory bound, the live-instance bound) left of the state unexpanded.
#[implements("FR-148-AC-11")]
fn protocol_successors_cut_and_terminal(
    owner: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<(ExpandedAndClassified, Cut)>, ExpansionFailure> {
    fn wrap<M: MemoryModel>(
        system: &ProtocolSystem<'_, M>,
        state: &ProtocolState<M>,
        candidate: fn(ProtocolState<M>) -> ProtocolCandidate,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<(ExpandedAndClassified, Cut)>, ExpansionFailure> {
        let (expansion, cut) = system.successors_bounded(state, ctx)?;
        let terminal = SubjectSystem::terminal_class(system, state, &expansion, cut.clone(), ctx)?;
        Ok(Some((
            (
                Expansion {
                    successors: expansion
                        .successors
                        .into_iter()
                        .map(|(transition, state)| (transition, candidate(state)))
                        .collect(),
                    findings: expansion.findings,
                },
                terminal,
            ),
            cut,
        )))
    }
    match (&owner.inner, state) {
        (ProtocolSystemKind::Sc(system), ProtocolCandidate::Sc(state)) => {
            wrap(system, state, ProtocolCandidate::Sc, ctx)
        }
        (ProtocolSystemKind::Tso(system), ProtocolCandidate::Tso(state)) => {
            wrap(system, state, ProtocolCandidate::Tso, ctx)
        }
        (ProtocolSystemKind::Ra(system), ProtocolCandidate::Ra(state)) => {
            wrap(system, state, ProtocolCandidate::Ra, ctx)
        }
        _ => Ok(None),
    }
}

/// The protocol transition's complete binder record as FR-181's typed
/// canonical bytes; `None` for a transition with no record binder.
pub fn protocol_binder_record_bytes(
    owner: &AbstractProtocolSystem<'_>,
    transition: &ProtocolTransition,
) -> Result<Option<Vec<u8>>, ExpansionFailure> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => system.binder_record_bytes(transition),
        ProtocolSystemKind::Tso(system) => system.binder_record_bytes(transition),
        ProtocolSystemKind::Ra(system) => system.binder_record_bytes(transition),
    }
}

/// The protocol transition's complete binder record in its admitted
/// typed canonical JSON form.
pub(crate) fn protocol_binder_record_json(
    owner: &AbstractProtocolSystem<'_>,
    transition: &ProtocolTransition,
) -> Result<Option<serde_json::Value>, ExpansionFailure> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => system.binder_record_json(transition),
        ProtocolSystemKind::Tso(system) => system.binder_record_json(transition),
        ProtocolSystemKind::Ra(system) => system.binder_record_json(transition),
    }
}

/// The full canonical key of one state, including protocol control and
/// memory-model components.
pub fn protocol_state_key(
    owner: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
    ctx: &EvalContext<'_>,
) -> Result<(Vec<u8>, fsl_eval::simulation::StateKey), StateKeyError> {
    match (&owner.inner, state) {
        (ProtocolSystemKind::Sc(system), ProtocolCandidate::Sc(state)) => {
            SubjectSystem::state_key(system, state, ctx)
        }
        (ProtocolSystemKind::Tso(system), ProtocolCandidate::Tso(state)) => {
            SubjectSystem::state_key(system, state, ctx)
        }
        (ProtocolSystemKind::Ra(system), ProtocolCandidate::Ra(state)) => {
            SubjectSystem::state_key(system, state, ctx)
        }
        _ => Err(StateKeyError::Encoding(EncodingRefusal::NoEncoding(
            "protocol candidate belongs to its admitted system".to_owned(),
        ))),
    }
}

/// Canonical identity bytes of one abstract protocol transition.
pub(crate) fn protocol_transition_key(
    owner: &AbstractProtocolSystem<'_>,
    transition: &ProtocolTransition,
) -> Result<Vec<u8>, EncodingRefusal> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => system.transition_key(transition),
        ProtocolSystemKind::Tso(system) => system.transition_key(transition),
        ProtocolSystemKind::Ra(system) => system.transition_key(transition),
    }
}

/// Expand one candidate, preserving the transition IDs supplied by the
/// admitted system.
#[implements("FR-148-AC-1")]
pub fn protocol_successors(
    owner: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
    ctx: &mut EvalContext<'_>,
) -> Result<Expansion<ProtocolTransition, ProtocolCandidate, ModelFinding>, ExpansionFailure> {
    match (&owner.inner, state) {
        (ProtocolSystemKind::Sc(system), ProtocolCandidate::Sc(state)) => {
            let expansion = system.successors(state, ctx)?;
            Ok(Expansion {
                successors: expansion
                    .successors
                    .into_iter()
                    .map(|(transition, state)| (transition, ProtocolCandidate::Sc(state)))
                    .collect(),
                findings: expansion.findings,
            })
        }
        (ProtocolSystemKind::Tso(system), ProtocolCandidate::Tso(state)) => {
            let expansion = system.successors(state, ctx)?;
            Ok(Expansion {
                successors: expansion
                    .successors
                    .into_iter()
                    .map(|(transition, state)| (transition, ProtocolCandidate::Tso(state)))
                    .collect(),
                findings: expansion.findings,
            })
        }
        (ProtocolSystemKind::Ra(system), ProtocolCandidate::Ra(state)) => {
            let expansion = system.successors(state, ctx)?;
            Ok(Expansion {
                successors: expansion
                    .successors
                    .into_iter()
                    .map(|(transition, state)| (transition, ProtocolCandidate::Ra(state)))
                    .collect(),
                findings: expansion.findings,
            })
        }
        _ => Err(
            ProtocolRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                "refinement-protocol",
                "candidate-belongs-to-admitted-system",
            ))
            .into(),
        ),
    }
}
