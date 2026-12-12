// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-148: a memory-model-independent handle over the abstract
//! `ProtocolSystem`. Its state variant is fixed when the system is opened,
//! so candidate protocol states keep the selected memory component and
//! canonical protocol identity during refinement exploration and replay.

use filament_checked::model::protocol::CheckedProtocol;
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::{ModelFinding, ModelSimState, ModelSystem};
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolFairness, ProtocolFairnessError, ProtocolRefusal, ProtocolState,
    ProtocolSystem, ProtocolTransition, Sc, SubjectMemory,
};
use fsl_eval::simulation::{
    Cut, EncodingRefusal, Expansion, ExpansionStop, SubjectSystem, TransitionSystem,
};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::Setting;
use ix_trace_rs::implements;

pub(crate) use fsl_replay_base::refinement::protocol_system::vocabulary;
use self::vocabulary::AbstractProtocolSystem;
pub(crate) use self::vocabulary::{ProtocolSystemKind, ReplayStop};

use super::vocabulary::{ProtocolAssumptionFairness, ProtocolCandidate, RequiredTemporalFairness};
use crate::certificate::protocol_fairness::{fairness_set, FairnessInputs};
use crate::model_check::limits::{ModelCheckLimit, ReachedLimit};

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
) -> Result<AbstractProtocolSystem<'a>, ProtocolRefusal> {
    let bound = fsl_eval::simulation::protocol::live_instance_bound(None);
    let inner = match SubjectMemory::of(&subject.memory, None, None) {
        SubjectMemory::Sc => ProtocolSystemKind::Sc(
            ProtocolSystem::new_package(model, subject, Sc)?.with_max_live_instances(bound),
        ),
        SubjectMemory::Tso(memory) => ProtocolSystemKind::Tso(
            ProtocolSystem::new_package(model, subject, memory)?.with_max_live_instances(bound),
        ),
        SubjectMemory::Ra(memory) => ProtocolSystemKind::Ra(
            ProtocolSystem::new_package(model, subject, memory)?.with_max_live_instances(bound),
        ),
    };
    Ok(AbstractProtocolSystem {
        inner,
        required_temporal_fairness: Vec::new(),
        replay_transitions: crate::spine::protocol_replay::default_replay_transitions(),
        protocol: subject.protocol.clone(),
        memory: subject.memory.clone(),
    })
}

/// Open the selected protocol system using the model and bindings already
/// admitted for the refinement's abstract subject.
#[implements("FR-148-AC-6", "FR-148-AC-8")]
#[cfg_attr(
    not(feature = "test-support"),
    expect(unreachable_pub, reason = "exported only through test-support facade")
)]
pub fn protocol_new<'a>(
    model: ModelSystem<'a>,
    subject: &ProtocolSubject<'a>,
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
            ProtocolSystem::new(model, subject, Sc)?.with_max_live_instances(bound),
        ),
        SubjectMemory::Tso(memory) => ProtocolSystemKind::Tso(
            ProtocolSystem::new(model, subject, memory)?.with_max_live_instances(bound),
        ),
        SubjectMemory::Ra(memory) => ProtocolSystemKind::Ra(
            ProtocolSystem::new(model, subject, memory)?.with_max_live_instances(bound),
        ),
    };
    Ok(AbstractProtocolSystem {
        inner,
        required_temporal_fairness,
        replay_transitions: crate::spine::protocol_replay::default_replay_transitions(),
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
) {
    owner.replay_transitions.max.set(max_transitions);
    owner.replay_transitions.consumed.set(0);
    *owner.replay_transitions.retained.borrow_mut() =
        crate::spine::protocol_replay::fresh_replay_retained(None);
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
#[cfg_attr(
    not(feature = "test-support"),
    expect(unreachable_pub, reason = "exported only through test-support facade")
)]
pub fn protocol_bound_replay_retained(owner: &AbstractProtocolSystem<'_>, bytes: u64) {
    *owner.replay_transitions.retained.borrow_mut() =
        crate::spine::protocol_replay::fresh_replay_retained(Some(bytes));
}

/// The `analysis.retained_bytes` allowance the closure paths of this
/// replay are charged to. Clones share its total.
#[must_use]
#[cfg_attr(
    not(feature = "test-support"),
    expect(unreachable_pub, reason = "exported only through test-support facade")
)]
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
        return Err(ReplayStop::Limit(ReachedLimit {
            limit: ModelCheckLimit::MaxTransitions,
            value: max,
        }));
    }
    match protocol_replay_retained(owner).charge(Setting::AnalysisRetainedBytes, bytes) {
        Ok(()) => {
            owner.replay_transitions.consumed.set(total);
            Ok(())
        }
        Err(BudgetStop::Limit(limit)) => Err(ReplayStop::Limit(ReachedLimit {
            limit: ModelCheckLimit::AnalysisRetainedBytes,
            value: limit.configured_bound(),
        })),
        Err(BudgetStop::Cancelled(_)) => Err(ReplayStop::Cancelled),
        Err(BudgetStop::Accounting(_)) => Err(ReplayStop::Fault),
    }
}

/// The total transition allowance of the replay and what it has used.
#[must_use]
#[cfg_attr(
    not(feature = "test-support"),
    expect(unreachable_pub, reason = "exported only through test-support facade")
)]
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
#[cfg_attr(
    not(feature = "test-support"),
    expect(unreachable_pub, reason = "exported only through test-support facade")
)]
pub fn protocol_initial<'a, 's>(
    owner: &'s AbstractProtocolSystem<'a>,
) -> Box<dyn Iterator<Item = Result<ProtocolCandidate, ProtocolRefusal>> + 's> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => Box::new(
            system
                .initial_iter()
                .map(|state| state.map(ProtocolCandidate::Sc)),
        ),
        ProtocolSystemKind::Tso(system) => Box::new(
            system
                .initial_iter()
                .map(|state| state.map(ProtocolCandidate::Tso)),
        ),
        ProtocolSystemKind::Ra(system) => Box::new(
            system
                .initial_iter()
                .map(|state| state.map(ProtocolCandidate::Ra)),
        ),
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

/// The checked clause whose node and binder identities define labels.
pub(crate) fn protocol_protocol<'a, 's>(
    owner: &'s AbstractProtocolSystem<'a>,
) -> &'s CheckedProtocol {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => system.protocol(),
        ProtocolSystemKind::Tso(system) => system.protocol(),
        ProtocolSystemKind::Ra(system) => system.protocol(),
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
pub(crate) fn protocol_node_binder_types(
    owner: &AbstractProtocolSystem<'_>,
    node: &str,
) -> Vec<filament_exact::ValueType> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => system.protocol_node_binder_types(node),
        ProtocolSystemKind::Tso(system) => system.protocol_node_binder_types(node),
        ProtocolSystemKind::Ra(system) => system.protocol_node_binder_types(node),
    }
}

/// The fairness set of the protocol with the authored operation rows
/// `authored`, rebuilt from the checker's own subject (FSpec FR-430).
fn protocol_inputs(owner: &AbstractProtocolSystem<'_>) -> FairnessInputs {
    FairnessInputs::new(owner.protocol.clone(), owner.memory.clone())
}

#[implements("FR-148-AC-6", "FR-148-AC-7", "FR-148-AC-10")]
fn protocol_authored_fairness_set(
    owner: &AbstractProtocolSystem<'_>,
    authored: &[FairnessConstraint],
) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => {
            fairness_set(system, &protocol_inputs(owner), authored, &[])
        }
        ProtocolSystemKind::Tso(system) => {
            fairness_set(system, &protocol_inputs(owner), authored, &[])
        }
        ProtocolSystemKind::Ra(system) => {
            fairness_set(system, &protocol_inputs(owner), authored, &[])
        }
    }
}

/// FR-148's specification environment assumptions: the protocol's
/// derived scheduler and memory fairness members. Authored protocol
/// constraints are supplied by the checked request when present.
#[implements("FR-148-AC-6", "FR-148-AC-7", "FR-148-AC-10")]
#[cfg_attr(
    not(feature = "test-support"),
    expect(unreachable_pub, reason = "exported only through test-support facade")
)]
pub fn protocol_environment_fairness(
    owner: &AbstractProtocolSystem<'_>,
) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
    protocol_authored_fairness_set(owner, &[])
}

/// FR-148's specification assumptions, including only operation-class
/// fairness rows on clauses directly required by the selected protocol.
#[implements("FR-148-AC-6", "FR-148-AC-8")]
#[cfg_attr(
    not(feature = "test-support"),
    expect(unreachable_pub, reason = "exported only through test-support facade")
)]
pub fn protocol_assumption_fairness(
    owner: &AbstractProtocolSystem<'_>,
) -> Result<Vec<ProtocolAssumptionFairness>, ProtocolFairnessError> {
    let mut members: Vec<_> = protocol_environment_fairness(owner)?
        .into_iter()
        .map(|fairness| ProtocolAssumptionFairness {
            fairness,
            required_temporal: None,
        })
        .collect();
    for source in &owner.required_temporal_fairness {
        let authored =
            protocol_authored_fairness_set(owner, std::slice::from_ref(&source.constraint))?;
        let Some(fairness) = authored.into_iter().find(|fairness| {
            fairness.origin() == fsl_eval::simulation::protocol::FairnessOrigin::Authored
        }) else {
            return Err(ProtocolFairnessError::UnknownOperation {
                name: source.constraint.operation().name().to_owned(),
            });
        };
        members.push(ProtocolAssumptionFairness {
            fairness,
            required_temporal: Some(source.clone()),
        });
    }
    Ok(members)
}

/// FR-148/FR-379: classify one admitted protocol candidate with its
/// checked terminal declaration.
#[implements("FR-148-AC-11")]
pub(crate) fn protocol_terminal_class(
    owner: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
) -> Result<Option<fsl_eval::simulation::model::TerminalClass>, ExpansionStop> {
    protocol_successors_and_terminal(owner, state)
        .map(|result| result.map(|(_, terminal)| terminal))
}

/// One bounded expansion and its terminal classification for an
/// admitted protocol candidate.
#[implements("FR-148-AC-11")]
pub(crate) fn protocol_successors_and_terminal(
    owner: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
) -> Result<Option<ExpandedAndClassified>, ExpansionStop> {
    protocol_successors_cut_and_terminal(owner, state)
        .map(|result| result.map(|(expanded, _)| expanded))
}

/// [`protocol_successors_and_terminal`] with what a method bound (the
/// memory bound, the live-instance bound) left of the state unexpanded.
#[implements("FR-148-AC-11")]
pub(crate) fn protocol_successors_cut_and_terminal(
    owner: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
) -> Result<Option<(ExpandedAndClassified, Cut)>, ExpansionStop> {
    fn wrap<M: MemoryModel>(
        system: &ProtocolSystem<'_, M>,
        state: &ProtocolState<M>,
        candidate: fn(ProtocolState<M>) -> ProtocolCandidate,
    ) -> Result<Option<(ExpandedAndClassified, Cut)>, ExpansionStop> {
        let (expansion, cut) = system.successors_bounded(state)?;
        let terminal = SubjectSystem::terminal_class(system, state, &expansion, cut.clone())?;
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
            wrap(system, state, ProtocolCandidate::Sc)
        }
        (ProtocolSystemKind::Tso(system), ProtocolCandidate::Tso(state)) => {
            wrap(system, state, ProtocolCandidate::Tso)
        }
        (ProtocolSystemKind::Ra(system), ProtocolCandidate::Ra(state)) => {
            wrap(system, state, ProtocolCandidate::Ra)
        }
        _ => Ok(None),
    }
}

/// The protocol transition's complete binder record as FR-181's typed
/// canonical bytes; `None` for a transition with no record binder.
#[cfg_attr(
    not(feature = "test-support"),
    expect(unreachable_pub, reason = "exported only through test-support facade")
)]
pub fn protocol_binder_record_bytes(
    owner: &AbstractProtocolSystem<'_>,
    transition: &ProtocolTransition,
) -> Result<Option<Vec<u8>>, ExpansionStop> {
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
) -> Result<Option<serde_json::Value>, ExpansionStop> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => system.binder_record_json(transition),
        ProtocolSystemKind::Tso(system) => system.binder_record_json(transition),
        ProtocolSystemKind::Ra(system) => system.binder_record_json(transition),
    }
}

/// The full canonical key of one state, including protocol control and
/// memory-model components.
#[cfg_attr(
    not(feature = "test-support"),
    expect(unreachable_pub, reason = "exported only through test-support facade")
)]
pub fn protocol_state_key(
    owner: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
) -> Result<(Vec<u8>, fsl_eval::simulation::StateKey), EncodingRefusal> {
    match (&owner.inner, state) {
        (ProtocolSystemKind::Sc(system), ProtocolCandidate::Sc(state)) => system.state_key(state),
        (ProtocolSystemKind::Tso(system), ProtocolCandidate::Tso(state)) => system.state_key(state),
        (ProtocolSystemKind::Ra(system), ProtocolCandidate::Ra(state)) => system.state_key(state),
        _ => Err(EncodingRefusal::NoEncoding(
            "protocol candidate belongs to its admitted system".to_owned(),
        )),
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
#[cfg_attr(
    not(feature = "test-support"),
    expect(unreachable_pub, reason = "exported only through test-support facade")
)]
pub fn protocol_successors(
    owner: &AbstractProtocolSystem<'_>,
    state: &ProtocolCandidate,
) -> Result<Expansion<ProtocolTransition, ProtocolCandidate, ModelFinding>, ExpansionStop> {
    match (&owner.inner, state) {
        (ProtocolSystemKind::Sc(system), ProtocolCandidate::Sc(state)) => {
            let expansion = system.successors(state)?;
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
            let expansion = system.successors(state)?;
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
            let expansion = system.successors(state)?;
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
