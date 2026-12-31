// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-145 (ADR-020 RC-2, RC-3, ADR-018 UE-5): [`replay_refinement_trace`],
//! the replay of a refinement counterexample.
//!
//! It re-executes the concrete steps through the concrete `ModelSystem` as
//! FR-128 does, recomputes the mapped abstract state at every position, and
//! reruns [`check_initial`] and [`check_step`] along the prefix, stopping at
//! the first failure. A failure equal to the recorded one, or an undefined
//! mapping equal to the recorded undefined evaluation, is
//! `reproduced-with-evaluated-witness`; a failure of another kind or at
//! another position, an undetermined check, or no failure at all settles
//! `inconclusive`, `ReplayParity`. Replay needs no model checker and reads no
//! path, environment variable or clock.
//!
//! A lasso (`Divergence`, `AbstractUnfair`, or `HiddenUnfair`, FR-143/FR-899) is replayed over the
//! prefix and one pass of its loop. Its loop must close in the product, with
//! the history values and candidates it entered with. FR-148 observable
//! divergence precedes fairness. The remaining lassos must be fair under
//! `F_C` as FR-128 reads fairness from the concrete system. A violated
//! `F_A` constraint must then satisfy its weak or strong enabledness rule and
//! be taken by no loop step, and the loop is `Divergence` when every step is
//! a `stutter`, `AbstractUnfair` otherwise.
//!
//! Checked-package entries resolve the declaration and open both subjects
//! from their retained checked owner. Byte provisioning and recompilation
//! belong to the separate request facade.

use std::collections::{BTreeMap, BTreeSet};

use fsl_eval::context::EvalContext;

use crate::refinement::protocol_system::{
    protocol_charge_replay, protocol_initial, protocol_model, protocol_model_state,
    protocol_state_key, protocol_successors, protocol_transition_key,
};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::fairness::{Constraint, Identity};
use fsl_eval::simulation::model::{ClockValuation, ModelFinding, TimedSystem};
use fsl_eval::simulation::{ExplorationLimits, TransitionSystem};
use fsl_replay_base::certificate::simulation::vocabulary::ProtocolPathRef;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

use crate::certificate::candidate_liveness::candidate_lasso_has_fair_run;
use crate::certificate::protocol_fairness::class_of;
use crate::certificate::refinement_fairness::{
    protocol_assumption_fairness, protocol_environment_fairness,
};
use crate::certificate::simulation::CertifiedEdge;
use crate::certificate::timed_explore::{explore, widen, Closure};
use crate::execute::refusal::ReplayRefusal;
use crate::model_check::counterexample::{
    CounterexampleKind, Lasso, TemporalCounterexample, UndefinedEvaluation, UndefinedLocus,
};
use crate::model_check::replay::{
    close_loop, disagreement, fault, loop_states_of, native_construction, no_value_cause,
    reexecute, refused, timed_prefix, unfair_constraint, ModelTraceRefusal, Position,
};
use crate::refinement::read::vocabulary::RefinementRead;
use crate::refinement::ReplayStop;
use crate::refinement::{
    abstract_class_is_enabled_in, abstract_class_is_taken_by, abstract_classes,
    candidate_edge_target_ordinal, check_initial, check_protocol_initial,
    check_protocol_state_relations, check_protocol_step, check_step, check_step_for_model,
    initial_history, loop_segments, map_state, row_clock_step, step_history, stop_verdict,
    AssumptionSide, AssumptionTarget, CandidateFairHop, CandidateFairState, CandidateFairStep,
    ConcreteStep, InvariantReading, ProtocolAssumptionReason, ProtocolAssumptionWitness,
    ProtocolRelationError, ProtocolStateRelation, RefinementFailure, RefinementPosition,
    RefinementSystems, RowClockStep, StepVerdict, Taken, Undetermined,
};
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
mod concrete;
mod initial_hypotheses;
mod subject;
use concrete::model_trace;
use fsl_replay_base::certificate::simulation::vocabulary::{ConcreteTransition, ProtocolCandidate};
mod failure;
use crate::result::DisagreementCause;
use failure::settle_failure;
pub use subject::RefinementReplayRequest;
use subject::{
    with_systems as with_replay_systems, with_systems_accounted as with_replay_systems_accounted,
};

type TimedPosition = (usize, Vec<u8>, Vec<ModelTransition>);

/// FR-145's settlement of an assumption-relation witness.
#[derive(Debug)]
pub enum ProtocolAssumptionReplaySettlement {
    /// The paired prefix or lasso and its source-side predicates reproduced.
    Reproduced,
    /// Replay disagreed with the typed witness.
    Inconclusive(DisagreementCause),
    /// A replay expansion reached a caller limit.
    Stopped(StopRecord),
}

/// The contract-operation key a protocol-expansion `undecided_locus` names,
/// `None` for a locus of any other expansion.
#[ix_trace_rs::string_edge]
fn protocol_undetermined_locus(locus: &str) -> Option<&str> {
    locus.strip_prefix("ProtocolContractUndetermined:")
}

/// FR-145: replay one typed FR-148 assumption-relation witness over the same
/// admitted concrete and protocol systems used by the checker. The replay
/// re-executes both sides of every paired edge, checks the recorded loop
/// closes, and rechecks the checked predicate locus for a finite
/// undetermined-relation witness.
#[implements("FR-145-AC-7")]
fn protocol_assumption_witness_on(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    witness: &ProtocolAssumptionWitness,
    ctx: &mut EvalContext<'_>,
) -> Result<ProtocolAssumptionReplaySettlement, ReplayRefusal> {
    let Some(protocol) = systems.abstract_protocol.as_ref() else {
        return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
            disagreement(Category::Success),
        ));
    };
    if !assumption_sources_match(refinement, protocol, &witness.identities)? {
        return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
            disagreement(Category::Success),
        ));
    }
    let mut concrete_candidate = None;
    let initial = if let Some(owner) = &systems.concrete_protocol {
        let mut states = protocol_initial(owner);
        while let Some(state) = states.next_with(ctx) {
            let state = state.map_err(|error| refused(ModelTraceRefusal::Protocol(error)))?;
            if key_read(ctx, protocol_state_key(owner, &state, ctx))?
                .is_some_and(|(_, key)| key == witness.path.concrete_initial)
            {
                concrete_candidate = Some(state);
                break;
            }
        }
        concrete_candidate
            .as_ref()
            .and_then(|state| protocol_model_state(owner, state))
            .cloned()
    } else {
        let mut found = None;
        for state in systems
            .concrete
            .try_initial(ctx)
            .map_err(super::replay::native_construction)?
        {
            let key = systems.concrete.state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                ctx,
            );
            if key_read(ctx, key)?.is_some_and(|(_, key)| key == witness.path.concrete_initial) {
                found = Some(state);
                break;
            }
        }
        found
    };
    let Some(mut concrete) = initial else {
        return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
            disagreement(Category::Success),
        ));
    };
    let closure = match protocol_initial_closure(
        refinement,
        systems,
        protocol,
        &concrete,
        &witness.path.protocol_initial,
        ctx,
    ) {
        Ok(closure) => closure,
        Err(InitialClosureStop::Limit(reached)) => {
            return Ok(ProtocolAssumptionReplaySettlement::Stopped(reached))
        }
        Err(InitialClosureStop::Cancelled) => {
            return Err(match ctx.bounds().cancel().tripped() {
                Some(cause) => super::replay::cancelled(ctx, cause),
                None => fault("a-replay-cancel-is-tripped"),
            })
        }
        Err(InitialClosureStop::Refused(refusal)) => return Err(refusal),
    };
    let Some((mut candidate, initial_closure)) = closure else {
        return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
            disagreement(Category::Success),
        ));
    };

    // Every paired list holds the initial position, its closure and one
    // entry per witness step.
    let positions = witness
        .path
        .steps
        .len()
        .saturating_add(initial_closure.len())
        .saturating_add(1);
    let mut paired_keys = Vec::new();
    let mut concrete_states = Vec::new();
    let mut protocol_states = Vec::new();
    let mut paired_transitions = Vec::new();
    grow(&mut paired_keys, positions, ctx)?;
    grow(&mut concrete_states, positions, ctx)?;
    grow(&mut protocol_states, positions, ctx)?;
    grow(&mut paired_transitions, positions, ctx)?;
    paired_keys.push((
        witness.path.concrete_initial.clone(),
        protocol_key_of(
            protocol,
            &candidate,
            "assumption-replay-protocol-state-has-a-key",
            ctx,
        )?,
    ));
    concrete_states.push((concrete.clone(), concrete_candidate.clone()));
    protocol_states.push(candidate.clone());
    for (transition, next) in initial_closure {
        paired_transitions.push((None, Some(transition)));
        concrete_states.push((concrete.clone(), concrete_candidate.clone()));
        candidate = next;
        protocol_states.push(candidate.clone());
        paired_keys.push((
            witness.path.concrete_initial.clone(),
            protocol_key_of(
                protocol,
                &candidate,
                "assumption-replay-protocol-state-has-a-key",
                ctx,
            )?,
        ));
    }
    let initial_closure_len = paired_transitions.len();
    for step in &witness.path.steps {
        let concrete_transition = step
            .concrete
            .as_ref()
            .and_then(ConcreteTransition::applied_application)
            .cloned();
        if let (Some(owner), Some(state)) = (&systems.concrete_protocol, &concrete_candidate) {
            if let Some(ConcreteTransition::Protocol(transition)) = &step.concrete {
                let expansion = protocol_successors(owner, state, ctx).map_err(|stop| {
                    super::graph_replay::expansion_fault(
                        ctx,
                        stop,
                        "assumption-replay-concrete-protocol-expands",
                    )
                })?;
                let mut reached = None;
                for (edge, next) in expansion.successors {
                    if crate::certificate::simulation::protocol_step_matches(&edge, transition)
                        && key_read(ctx, protocol_state_key(owner, &next, ctx))?
                            .is_some_and(|(_, key)| key == step.concrete_post)
                    {
                        reached = Some(next);
                        break;
                    }
                }
                let Some(next) = reached else {
                    return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                        disagreement(Category::Success),
                    ));
                };
                concrete = protocol_model_state(owner, &next)
                    .ok_or_else(|| fault("protocol-memory-matches"))?
                    .clone();
                concrete_candidate = Some(next);
            } else if step.concrete.is_some()
                || !key_read(ctx, protocol_state_key(owner, state, ctx))?
                    .is_some_and(|(_, key)| key == step.concrete_post)
            {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            }
        } else if let Some(ConcreteTransition::Model(transition)) = &step.concrete {
            let expansion = systems
                .concrete
                .successors(&concrete, ctx)
                .map_err(|stop| {
                    super::graph_replay::expansion_fault(
                        ctx,
                        stop,
                        "assumption-replay-concrete-expansion-succeeds",
                    )
                })?;
            let mut reached = None;
            for (enabled, next) in expansion.successors {
                if enabled != *transition {
                    continue;
                }
                let key = systems.concrete.state_key(
                    &next,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    ctx,
                );
                if key_read(ctx, key)?.is_some_and(|(_, key)| key == step.concrete_post) {
                    reached = Some(next);
                    break;
                }
            }
            let Some(next) = reached else {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            };
            concrete = next;
        } else if step.concrete.is_some() || {
            let key = systems.concrete.state_key(
                &concrete,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                ctx,
            );
            key_read(ctx, key)?.is_none_or(|(_, key)| key != step.concrete_post)
        } {
            return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                disagreement(Category::Success),
            ));
        }

        let protocol_transition = if let Some(identity) = &step.protocol {
            let expansion = protocol_successors(protocol, &candidate, ctx).map_err(|stop| {
                super::graph_replay::expansion_fault(
                    ctx,
                    stop,
                    "assumption-replay-protocol-expansion-succeeds",
                )
            })?;
            let mut reached = None;
            for (transition, next) in expansion.successors {
                if protocol_transition_key(protocol, &transition).is_ok_and(|key| key == *identity)
                    && key_read(ctx, protocol_state_key(protocol, &next, ctx))?
                        .is_some_and(|(key, _)| key == step.protocol_post)
                {
                    reached = Some((transition, next));
                    break;
                }
            }
            let Some((transition, next)) = reached else {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            };
            candidate = next;
            Some(transition)
        } else {
            if !key_read(ctx, protocol_state_key(protocol, &candidate, ctx))?
                .is_some_and(|(key, _)| key == step.protocol_post)
            {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            }
            None
        };
        paired_transitions.push((concrete_transition, protocol_transition));
        concrete_states.push((concrete.clone(), concrete_candidate.clone()));
        protocol_states.push(candidate.clone());
        paired_keys.push((
            step.concrete_post.clone(),
            protocol_state_key(protocol, &candidate, ctx)
                .map_err(|error| {
                    super::graph_replay::key_fault(
                        ctx,
                        error,
                        "assumption-replay-protocol-state-has-a-key",
                    )
                })?
                .0,
        ));
    }

    match witness.reason {
        ProtocolAssumptionReason::Strengthened => {
            let Some(loop_entry) = witness.path.loop_entry else {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            };
            let loop_entry = loop_entry.saturating_add(initial_closure_len);
            if paired_keys.get(loop_entry) != paired_keys.last() {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            }
            let loop_end = paired_transitions.len();
            if loop_entry >= loop_end
                || !assumption_lasso_matches(
                    refinement,
                    systems,
                    protocol,
                    AssumptionLasso {
                        identities: &witness.identities,
                        concrete_states: &concrete_states,
                        protocol_states: &protocol_states,
                        transitions: &paired_transitions,
                        loop_entry,
                        loop_end,
                    },
                    ctx,
                )?
            {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            }
            Ok(ProtocolAssumptionReplaySettlement::Reproduced)
        }
        ProtocolAssumptionReason::RelationUndetermined => {
            // No loop confirms a memberless `each` identity here, so only a
            // forged witness carries one.
            if witness.identities.iter().any(|identity| {
                identity.granularity == FairnessGranularity::Each && identity.selected.is_none()
            }) {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            }
            if witness.path.loop_entry.is_some() {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            }
            let Some(locus) = witness.undecided_locus.as_deref() else {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            };
            let reproduced = if let Some(expected) = protocol_undetermined_locus(locus) {
                let expansion = protocol_successors(protocol, &candidate, ctx).map_err(|stop| {
                    super::graph_replay::expansion_fault(
                        ctx,
                        stop,
                        "assumption-replay-protocol-undetermined-expansion-succeeds",
                    )
                })?;
                expansion.findings.iter().any(|finding| {
                    matches!(finding, ModelFinding::ContractUndetermined { transition, clause, .. }
                        if expected == format!("{clause}:{}", transition.operation()))
                })
            } else {
                let findings = if let (Some(owner), Some(state)) =
                    (&systems.concrete_protocol, &concrete_candidate)
                {
                    protocol_successors(owner, state, ctx).map(|expanded| expanded.findings)
                } else {
                    systems
                        .concrete
                        .successors(&concrete, ctx)
                        .map(|expanded| expanded.findings)
                }
                .map_err(|_| fault("assumption-replay-undetermined-expansion-succeeds"))?;
                findings.iter().any(|finding| {
                    matches!(finding, ModelFinding::ContractUndetermined { clause, .. }
                        if locus == format!("ContractUndetermined:{clause}"))
                })
            };
            if reproduced {
                Ok(ProtocolAssumptionReplaySettlement::Reproduced)
            } else {
                Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ))
            }
        }
    }
}

#[implements("FR-145-AC-7")]
fn assumption_sources_match(
    refinement: &dyn RefinementRead,
    protocol: &crate::refinement::protocol_system::vocabulary::AbstractProtocolSystem<'_>,
    identities: &[crate::refinement::AssumptionIdentity],
) -> Result<bool, ReplayRefusal> {
    for identity in identities {
        // An implementation `each` identity always names its member. A
        // specification one may name none: `assumption_lasso_matches`
        // confirms the class has no member on the loop.
        if identity.side == AssumptionSide::Implementation
            && identity.granularity == FairnessGranularity::Each
            && identity.selected.is_none()
        {
            return Ok(false);
        }
        let matches = match (&identity.side, &identity.target) {
            (AssumptionSide::Implementation, AssumptionTarget::Model(assumption)) => {
                identity.origin == crate::refinement::AssumptionOrigin::Authored
                    && identity.kind == assumption.kind()
                    && identity.granularity == assumption.granularity()
                    && refinement
                        .concrete_operation_fairness()
                        .any(|checked| checked == assumption)
            }
            (AssumptionSide::Specification, AssumptionTarget::Protocol(assumption)) => {
                let expected_origin = match assumption.origin() {
                    fsl_eval::simulation::protocol::FairnessOrigin::Authored => {
                        crate::refinement::AssumptionOrigin::Authored
                    }
                    fsl_eval::simulation::protocol::FairnessOrigin::Scheduler => {
                        crate::refinement::AssumptionOrigin::Scheduler
                    }
                    fsl_eval::simulation::protocol::FairnessOrigin::Memory => {
                        crate::refinement::AssumptionOrigin::Memory
                    }
                };
                identity.origin == expected_origin
                    && identity.kind == assumption.kind()
                    && identity.granularity == assumption.granularity()
                    && protocol_environment_fairness(protocol)
                        .map_err(|_| fault("assumption-replay-protocol-fairness-resolves"))?
                        .contains(assumption)
            }
            (
                AssumptionSide::Specification,
                AssumptionTarget::RequiredTemporal {
                    clause,
                    constraint,
                    fairness,
                },
            ) => {
                identity.origin == crate::refinement::AssumptionOrigin::Authored
                    && identity.kind == constraint.kind()
                    && identity.granularity == constraint.granularity()
                    && fairness.origin() == fsl_eval::simulation::protocol::FairnessOrigin::Authored
                    && protocol
                        .required_temporal_fairness()
                        .iter()
                        .any(|required| {
                            required.clause == *clause && required.constraint == *constraint
                        })
                    && protocol_assumption_fairness(protocol)
                        .map_err(|_| fault("assumption-replay-protocol-fairness-resolves"))?
                        .iter()
                        .any(|member| {
                            member.required_temporal.as_ref().is_some_and(|required| {
                                required.clause == *clause
                                    && required.constraint == *constraint
                                    && member.fairness == *fairness
                            })
                        })
            }
            _ => false,
        };
        if !matches {
            return Ok(false);
        }
    }
    Ok(!identities.is_empty())
}

/// The protocol candidate an initial closure reaches, with the steps taken
/// to reach it.
type InitialClosure = (
    crate::refinement::ProtocolCandidate,
    Vec<(
        fsl_eval::simulation::protocol::ProtocolTransition,
        crate::refinement::ProtocolCandidate,
    )>,
);

/// Why the initial closure of an assumption witness ended without a path.
enum InitialClosureStop {
    /// The replay's transition or retained-byte allowance ran out.
    Limit(StopRecord),
    /// A cancel or deadline stopped the run; it decides nothing. The
    /// route's cancel handle names the cause.
    Cancelled,
    /// The replay cannot be carried out.
    Refused(ReplayRefusal),
}

impl From<ReplayStop> for InitialClosureStop {
    fn from(stop: ReplayStop) -> Self {
        match stop {
            ReplayStop::Limit(reached) => Self::Limit(reached),
            ReplayStop::Cancelled => Self::Cancelled,
            ReplayStop::Fault => Self::Refused(fault("a-byte-charge-is-no-kernel-charge")),
        }
    }
}

impl From<ReplayRefusal> for InitialClosureStop {
    fn from(refusal: ReplayRefusal) -> Self {
        Self::Refused(refusal)
    }
}

/// The closure of the protocol's initial roots over its internal classes,
/// charged to the replay's allowance (FR-255: `model_check.max_transitions`
/// and `analysis.retained_bytes`) before each state is stored.
#[implements("FR-255-AC-47")]
fn protocol_initial_closure(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    protocol: &crate::refinement::protocol_system::vocabulary::AbstractProtocolSystem<'_>,
    concrete: &fsl_eval::simulation::model::ModelSimState,
    target: &[u8],
    ctx: &mut EvalContext<'_>,
) -> Result<Option<InitialClosure>, InitialClosureStop> {
    use std::collections::{BTreeSet, VecDeque};

    let history = initial_history(refinement, &systems.concrete, concrete.state(), ctx)
        .map_err(|stop| super::replay::stop_refusal(ctx, stop))?;
    let mapped = match map_state(
        refinement,
        &systems.concrete,
        &systems.abstract_system,
        concrete.state(),
        &history,
        ctx,
    ) {
        Ok(Ok(mapped)) => mapped,
        Ok(Err(_)) => return Ok(None),
        Err(stop) => {
            mapping_stop(ctx, stop)?;
            return Ok(None);
        }
    };
    let mut visible = mapped.visible;
    for objects in visible.populations.values_mut() {
        for object in std::sync::Arc::make_mut(objects).values_mut() {
            let object = std::sync::Arc::make_mut(object);
            if let Some(row) = refinement
                .objects()
                .find(|row| row.abstract_type() == &object.type_identity)
            {
                for field in row.hidden() {
                    object.fields.remove(field);
                }
            }
        }
    }
    let (mapped_key, _) = systems
        .abstract_system
        .state_key_of(&visible, ctx)
        .map_err(|error| {
            super::graph_replay::key_fault(ctx, error, "assumption-replay-mapped-initial-has-a-key")
        })?;
    let internal: BTreeSet<_> = refinement.abstract_internal_names().collect();
    let mut queue = VecDeque::new();
    let mut seen = BTreeSet::new();
    let mut roots = protocol_initial(protocol);
    while let Some(root) = roots.next_with(ctx) {
        let root = root.map_err(|error| refused(ModelTraceRefusal::Protocol(error)))?;
        let Some(model) = protocol_model_state(protocol, &root) else {
            continue;
        };
        let mut root_visible = model.state().clone();
        for objects in root_visible.populations.values_mut() {
            for object in std::sync::Arc::make_mut(objects).values_mut() {
                let object = std::sync::Arc::make_mut(object);
                if let Some(row) = refinement
                    .objects()
                    .find(|row| row.abstract_type() == &object.type_identity)
                {
                    for field in row.hidden() {
                        object.fields.remove(field);
                    }
                }
            }
        }
        let Some((key, _)) = key_read(
            ctx,
            systems.abstract_system.state_key_of(&root_visible, ctx),
        )?
        else {
            continue;
        };
        if key != mapped_key {
            continue;
        }
        let Some((protocol_key, _)) = key_read(ctx, protocol_state_key(protocol, &root, ctx))?
        else {
            continue;
        };
        let root_bytes = crate::refinement::closure_path_node_bytes(&protocol_key);
        if !seen.insert(protocol_key) {
            continue;
        }
        // A queued root holds a clone of its state, as a stored path node.
        protocol_charge_replay(protocol, 0, root_bytes)?;
        queue.push_back((root.clone(), root, Vec::new()));
    }
    let mut expanded = 0_u64;
    while let Some((root, state, path)) = queue.pop_front() {
        let (key, _) = protocol_state_key(protocol, &state, ctx).map_err(|error| {
            super::graph_replay::key_fault(ctx, error, "assumption-replay-protocol-state-has-a-key")
        })?;
        if key == target {
            return Ok(Some((root, path)));
        }
        let expansion = protocol_successors(protocol, &state, ctx).map_err(|stop| {
            super::graph_replay::expansion_fault(
                ctx,
                stop,
                "assumption-replay-protocol-initial-expands",
            )
        })?;
        // Every successor the expansion yields is a transition expanded.
        protocol_charge_replay(
            protocol,
            u64::try_from(expansion.successors.len()).unwrap_or(u64::MAX),
            0,
        )?;
        for (transition, next) in expansion.successors {
            let Some(class) = crate::refinement::protocol_transition_class(protocol, &transition)
            else {
                continue;
            };
            if !internal.contains(class.as_str()) {
                continue;
            }
            let (next_key, _) = protocol_state_key(protocol, &next, ctx).map_err(|error| {
                super::graph_replay::key_fault(
                    ctx,
                    error,
                    "assumption-replay-protocol-state-has-a-key",
                )
            })?;
            let node_bytes = crate::refinement::closure_path_node_bytes(&next_key);
            if !seen.insert(next_key) {
                continue;
            }
            expanded = expanded.saturating_add(1);
            if expanded > protocol_model(protocol).max_candidates() {
                return Ok(None);
            }
            // The queued entry stores a clone of the whole path to `next`:
            // one path node per step, by the one formula of the step check.
            let stored = node_bytes.saturating_mul(
                u64::try_from(path.len())
                    .unwrap_or(u64::MAX)
                    .saturating_add(1),
            );
            protocol_charge_replay(protocol, 0, stored)?;
            let mut next_path = path.clone();
            grow(&mut next_path, 1, ctx)?;
            next_path.push((transition, next.clone()));
            queue.push_back((root.clone(), next, next_path));
        }
    }
    Ok(None)
}

/// A state key read for comparison: a kernel stop is carried, and a state
/// with no encoding is `None`, which matches no recorded key.
fn key_read(
    ctx: &EvalContext<'_>,
    key: Result<(Vec<u8>, fsl_eval::simulation::StateKey), fsl_eval::simulation::StateKeyError>,
) -> Result<Option<(Vec<u8>, fsl_eval::simulation::StateKey)>, ReplayRefusal> {
    match key {
        Ok(key) => Ok(Some(key)),
        Err(fsl_eval::simulation::StateKeyError::Stopped(stop)) => {
            Err(ReplayRefusal::Stopped(Box::new(stop)))
        }
        Err(fsl_eval::simulation::StateKeyError::NotAStop(failure)) => Err(
            ReplayRefusal::NativeExpansion(crate::state_key_failure(failure)),
        ),
        Err(fsl_eval::simulation::StateKeyError::Encoding(_)) => Ok(None),
    }
}

/// Admit `extra` more entries of `values` against the route's storage.
fn grow<T>(values: &mut Vec<T>, extra: usize, ctx: &EvalContext<'_>) -> Result<(), ReplayRefusal> {
    crate::certificate::exact_ops::growth(values, extra, ctx)
        .map_err(|stop| super::replay::stop_refusal(ctx, stop))
}

/// The step verdict of an expansion failure, after a stop other than the
/// candidate bound is carried: [`stop_verdict`] reads every other failure.
fn kernel_verdict(
    _ctx: &EvalContext<'_>,
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    stop: fsl_eval::simulation::ExpansionFailure,
) -> Result<StepVerdict, ReplayRefusal> {
    match stop {
        fsl_eval::simulation::ExpansionFailure::Stopped(record)
            if record.setting != Some("expansion.max_candidates") =>
        {
            Err(ReplayRefusal::Stopped(Box::new(record)))
        }
        stop => Ok(stop_verdict(system, stop)),
    }
}

/// A mapping's expansion stop: a kernel stop other than a semantic one is
/// carried; any other leaves the mapping unread.
fn mapping_stop(
    _ctx: &EvalContext<'_>,
    stop: fsl_eval::simulation::ExpansionFailure,
) -> Result<(), ReplayRefusal> {
    match stop {
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
            Err(ReplayRefusal::Stopped(Box::new(record)))
        }
        stop @ fsl_eval::simulation::ExpansionFailure::Allocation { .. } => {
            Err(ReplayRefusal::NativeExpansion(stop))
        }
        fsl_eval::simulation::ExpansionFailure::Fault(_)
        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => Ok(()),
    }
}

/// One concrete and one protocol step taken together; either side may stay.
type PairedTransition = (
    Option<ModelTransition>,
    Option<fsl_eval::simulation::protocol::ProtocolTransition>,
);

/// A paired lasso's states and steps with the span `loop_entry..loop_end`
/// that repeats, and the fairness identities checked against that span.
#[derive(Clone, Copy)]
struct AssumptionLasso<'a> {
    identities: &'a [crate::refinement::AssumptionIdentity],
    concrete_states: &'a [(
        fsl_eval::simulation::model::ModelSimState,
        Option<crate::refinement::ProtocolCandidate>,
    )],
    protocol_states: &'a [crate::refinement::ProtocolCandidate],
    transitions: &'a [PairedTransition],
    loop_entry: usize,
    loop_end: usize,
}

#[implements("FR-145-AC-7")]
fn assumption_lasso_matches(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    protocol: &crate::refinement::protocol_system::vocabulary::AbstractProtocolSystem<'_>,
    lasso: AssumptionLasso<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    let AssumptionLasso {
        identities,
        concrete_states,
        protocol_states,
        transitions,
        loop_entry,
        loop_end,
    } = lasso;
    let mut implementation = false;
    // An empty protocol environment-assumption set is vacuously satisfied.
    let mut specification = true;
    for identity in identities {
        let (enabled, taken) = match (&identity.side, &identity.target) {
            (AssumptionSide::Implementation, AssumptionTarget::Model(assumption)) => {
                if !refinement
                    .concrete_operation_fairness()
                    .any(|checked| checked == assumption)
                {
                    return Ok(false);
                }
                let operation = assumption.operation();
                let Some(text) = systems
                    .concrete
                    .operation_text(operation.declaring_type(), operation.name())
                else {
                    return Ok(false);
                };
                let mut enabled = Vec::new();
                let mut taken = false;
                for index in loop_entry..loop_end {
                    let Some((state, candidate)) = concrete_states.get(index) else {
                        return Ok(false);
                    };
                    let matches = |transition: &ModelTransition| {
                        transition.operation() == text
                            && (identity.granularity
                                == filament_semantic_value::fairness::FairnessGranularity::Whole
                                || matches!(identity.selected,
                                    Some(crate::refinement::AssumptionSelectedMember::Model(ref selected))
                                        if selected == transition))
                    };
                    grow(&mut enabled, 1, ctx)?;
                    enabled.push(
                        if let (Some(owner), Some(state)) = (&systems.concrete_protocol, candidate)
                        {
                            protocol_successors(owner, state, ctx)
                                .map_err(|stop| {
                                    super::graph_replay::expansion_fault(
                                        ctx,
                                        stop,
                                        "assumption-replay-concrete-protocol-expands",
                                    )
                                })?
                                .successors
                                .into_iter()
                                .any(|(edge, _)| edge.applied_application().is_some_and(matches))
                        } else {
                            systems
                                .concrete
                                .successors(state, ctx)
                                .map_err(|stop| {
                                    super::graph_replay::expansion_fault(
                                        ctx,
                                        stop,
                                        "assumption-replay-concrete-lasso-expands",
                                    )
                                })?
                                .successors
                                .iter()
                                .any(|(edge, _)| matches(edge))
                        },
                    );
                    taken |= transitions
                        .get(index)
                        .is_some_and(|(edge, _)| edge.as_ref().is_some_and(matches));
                }
                (enabled, taken)
            }
            (
                AssumptionSide::Specification,
                AssumptionTarget::Protocol(assumption)
                | AssumptionTarget::RequiredTemporal {
                    fairness: assumption,
                    ..
                },
            ) => {
                if !protocol_assumption_fairness(protocol)
                    .map_err(|_| fault("assumption-replay-protocol-fairness-resolves"))?
                    .iter()
                    .any(|member| member.fairness == *assumption)
                {
                    return Ok(false);
                }
                let mut enabled = Vec::new();
                let mut taken = false;
                for index in loop_entry..loop_end {
                    let Some(state) = protocol_states.get(index) else {
                        return Ok(false);
                    };
                    let expansion = protocol_successors(protocol, state, ctx).map_err(|stop| {
                        super::graph_replay::expansion_fault(
                            ctx,
                            stop,
                            "assumption-replay-protocol-lasso-expands",
                        )
                    })?;
                    // An `each` identity naming no member is vacuous only
                    // while no loop step or successor belongs to its class.
                    if identity.granularity == FairnessGranularity::Each
                        && identity.selected.is_none()
                        && (expansion
                            .successors
                            .iter()
                            .any(|(transition, _)| class_of(assumption, transition).is_some())
                            || transitions.get(index).is_some_and(|(_, edge)| {
                                edge.as_ref().is_some_and(|transition| {
                                    class_of(assumption, transition).is_some()
                                })
                            }))
                    {
                        return Ok(false);
                    }
                    grow(&mut enabled, 1, ctx)?;
                    enabled.push(expansion.successors.iter().any(|(transition, _)| {
                        class_of(assumption, transition).is_some_and(|class| {
                            identity.granularity
                                == filament_semantic_value::fairness::FairnessGranularity::Whole
                                || matches!(identity.selected,
                                    Some(crate::refinement::AssumptionSelectedMember::Protocol(ref selected))
                                        if selected == &class)
                        })
                    }));
                    taken |= transitions.get(index).is_some_and(|(_, edge)| {
                        edge.as_ref().is_some_and(|transition| {
                            class_of(assumption, transition).is_some_and(|class| {
                                identity.granularity
                                    == filament_semantic_value::fairness::FairnessGranularity::Whole
                                    || matches!(identity.selected,
                                        Some(crate::refinement::AssumptionSelectedMember::Protocol(ref selected))
                                            if selected == &class)
                            })
                        })
                    });
                }
                (enabled, taken)
            }
            _ => return Ok(false),
        };
        let satisfied = match identity.kind {
            FairnessKind::Weak => !enabled.iter().all(|enabled| *enabled) || taken,
            FairnessKind::Strong => !enabled.iter().any(|enabled| *enabled) || taken,
        };
        match identity.side {
            AssumptionSide::Implementation => {
                implementation = true;
                if satisfied {
                    return Ok(false);
                }
            }
            AssumptionSide::Specification => {
                specification = true;
                if !satisfied {
                    return Ok(false);
                }
            }
        }
    }
    Ok(implementation && specification)
}

/// What running the checks along the prefix found.
enum Found {
    /// Every position passed.
    Nothing,
    /// A check failed at `position`.
    Failed(RefinementFailure),
    /// A mapping row or argument was undefined.
    Undefined(Box<UndefinedEvaluation>),
    /// A check could not decide.
    Undetermined,
    /// A budget stopped a check.
    Stopped(StopRecord),
}

/// FR-145: replay `payload` against the checked declaration and subject
/// bindings of `request`, under its original resource policy.
///
/// # Errors
///
/// [`ReplayRefusal`] when the prefix does not re-execute (FR-128's refusals:
/// an `initial_state` out of range, a step not enabled, a post-state no
/// successor has, a loop that does not close), the payload names no
/// refinement failure, a lasso's history values or candidates differ at the
/// end of its loop from its entry, a liveness lasso is unfair under `F_C`, or an
/// internal fault occurs.
#[implements("FR-1051-AC-4", "FR-145-AC-1", "FR-255-AC-28", "FR-255-AC-30")]
pub fn replay_refinement_trace(
    request: &RefinementReplayRequest<'_, '_>,
    payload: &TemporalCounterexample<ConcreteTransition>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    replay_refinement_trace_accounted(request, payload, ctx).map(|(settled, _)| settled)
}

/// Check the Base query's own concrete initial state against its original
/// abstract subject. Later-step and lasso failures cannot decide this query.
/// The original output owner funds the checked concrete hypothesis rows and
/// their stable ordering. Only a defined, true antecedent admits the candidate.
///
/// # Errors
/// Preserves native admission, construction, cancellation, initial-index and
/// original output-owner refusals.
#[implements("FR-1051-AC-43", "FR-1051-AC-44")]
pub fn replay_initial_refinement_query(
    request: &crate::certificate::smt::RefinementSmtRequest<'_>,
    initial: usize,
    payload: &TemporalCounterexample,
    ctx: &mut EvalContext<'_>,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    super::replay::poll_cancel(ctx)?;
    if initial != payload.initial_state
        || !matches!(payload.kind, CounterexampleKind::Formula)
        || payload.over_binding.is_some()
        || !payload.fairness.is_empty()
        || !payload.blocked.is_empty()
        || payload.final_delay.is_some()
        || !payload.prefix.is_empty()
        || payload.lasso.is_some()
        || !payload.closure_stutters.is_empty()
        || !matches!(payload.refinement.as_ref(), Some(RefinementFailure::InitialNotAbstract { initial: recorded }) if *recorded == initial)
    {
        return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
            Category::Success,
        )));
    }
    let graph = request.package.checker_record();
    let (declaration, facts) = graph
        .refinement_emitting(&request.refinement)
        .ok_or_else(|| fault("initial-query-refinement-belongs-to-package"))?;
    if !facts.step_simulations().first().is_some_and(|entry| {
        entry.record().refinement == request.refinement
            && matches!(
                entry.record().obligation,
                filament_semantic_value::step_simulation::StepObligation::Initial
            )
            && entry.occurrence().node() == &request.refinement
            && entry.occurrence().origin().ordinal() == 0
    }) {
        return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
    }
    let refinement = fsl_semantics::source::SourceRefinement::new(declaration, facts);
    request.with_certificate_request(|selected| {
        let concrete = fsl_eval::simulation::model::ModelSystem::over_model(
            selected.concrete.simulation.clone(),
            &facts.concrete_model_selection().identity,
            ctx,
        )
        .map_err(ReplayRefusal::Admission)?;
        let abstract_system = fsl_eval::simulation::model::ModelSystem::over_model(
            selected.abstract_.simulation.clone(),
            &facts.abstract_model_selection().identity,
            ctx,
        )
        .map_err(ReplayRefusal::Admission)?;
        // The Base query selects an initial snapshot, not a trace position.
        // Do not encode unrelated state keys or execute a later-step replay.
        let states = concrete
            .initial_states(ctx)
            .map_err(ReplayRefusal::NativeExpansion)?;
        let state = states.get(initial).ok_or_else(|| {
            refused(ModelTraceRefusal::InitialState {
                index: initial,
                count: states.len(),
            })
        })?;
        if let Some(reading) =
            initial_hypotheses::check(request.package, declaration, &concrete, state, ctx, output)?
        {
            return Ok(reading);
        }
        let verdict = check_initial(
            &refinement,
            &concrete,
            &abstract_system,
            initial,
            state.state(),
            ctx,
        );
        let reading = initial_verdict(verdict, initial, ctx)?;
        if !matches!(reading, RefinementTraceSettlement::Stopped(_)) {
            super::replay::poll_cancel(ctx)?;
        }
        Ok(reading)
    })
}

/// Keep Initial's native interruption separate from semantic disagreement.
#[implements("FR-1051-AC-43", "FR-1051-AC-44")]
fn initial_verdict(
    verdict: StepVerdict,
    initial: usize,
    ctx: &EvalContext<'_>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    match verdict {
        StepVerdict::Fails(failure) if matches!(failure.as_ref(), RefinementFailure::InitialNotAbstract { initial: actual } if *actual == initial) => {
            Ok(RefinementTraceSettlement::Reproduced {
                failure: *failure,
                mapped: Vec::new(),
            })
        }
        StepVerdict::Stopped(reached) => Ok(RefinementTraceSettlement::Stopped(reached)),
        StepVerdict::NativeConstruction(stop) => Err(native_construction(stop)),
        StepVerdict::Fault(error) => Err(ReplayRefusal::Fault(error)),
        StepVerdict::Undetermined(Undetermined::Mapping(mapping)) if matches!(&mapping.cause, fsl_replay_base::proof_result::refinement_values::EvalFailure::Evaluation(outcome) if outcome.allocation_stop().is_some()) => {
            Err(ReplayRefusal::InitialMapping(mapping))
        }
        StepVerdict::Undetermined(cause) => {
            match crate::certificate::simulation::stop_of_undetermined(&cause) {
                Some(stop) => Err(ReplayRefusal::Stopped(Box::new(stop))),
                None => Ok(RefinementTraceSettlement::Inconclusive(no_value_cause())),
            }
        }
        _ => Ok(RefinementTraceSettlement::Inconclusive(disagreement(
            Category::Success,
        ))),
    }
}

#[cfg(test)]
#[path = "refinement_replay/initial_verdict_tests.rs"]
mod initial_verdict_tests;

/// The refinement replay verdict and, when a protocol subject was opened,
/// its actual transition ceiling and expanded count before it is dropped.
/// An initial-admission stop before the protocol exists has no snapshot.
///
/// # Errors
/// Preserves the ordinary entry's typed admission and replay refusals.
#[implements("FR-145-AC-6", "FR-255-AC-30", "FR-255-AC-47")]
pub fn replay_refinement_trace_accounted(
    request: &RefinementReplayRequest<'_, '_>,
    payload: &TemporalCounterexample<ConcreteTransition>,
    ctx: &mut EvalContext<'_>,
) -> Result<(RefinementTraceSettlement, Option<(u64, u64)>), ReplayRefusal> {
    with_replay_systems_accounted(
        request,
        ctx,
        RefinementTraceSettlement::Stopped,
        |refinement, systems, ctx| refinement_trace_on(refinement, systems, payload, ctx),
    )
}

/// Replay the assumption witness against freshly opened checked subjects.
///
/// # Errors
/// Preserves typed subject admission, identity and paired-path refusals.
#[implements("FR-1051-AC-4", "FR-145-AC-7")]
pub fn replay_protocol_assumption_witness(
    request: &RefinementReplayRequest<'_, '_>,
    witness: &ProtocolAssumptionWitness,
    ctx: &mut EvalContext<'_>,
) -> Result<ProtocolAssumptionReplaySettlement, ReplayRefusal> {
    with_replay_systems(
        request,
        ctx,
        ProtocolAssumptionReplaySettlement::Stopped,
        |refinement, systems, ctx| {
            protocol_assumption_witness_on(refinement, systems, witness, ctx)
        },
    )
}

/// Replay a timed refinement counterexample under the original exploration
/// ceilings and retained-byte allowance.
///
/// # Errors
/// Preserves typed subject admission, clock and replay refusals.
#[implements("FR-1051-AC-4", "FR-900-AC-2", "FR-255-AC-30")]
#[implements("FR-145-AC-9", "FR-237-AC-17")]
pub fn replay_timed_refinement_trace(
    request: &RefinementReplayRequest<'_, '_>,
    payload: &TemporalCounterexample,
    max_clocks: std::num::NonZeroU64,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    with_replay_systems(
        request,
        ctx,
        RefinementTraceSettlement::Stopped,
        |refinement, systems, ctx| {
            timed_refinement_trace_on(
                refinement,
                systems,
                payload,
                &request.limits.limits,
                ctx,
                max_clocks,
            )
        },
    )
}

/// Replay the free-delay reading of the retained refinement with fresh
/// checker subjects and the original resource policy.
///
/// # Errors
/// Preserves typed subject admission, clock and replay refusals.
#[implements("FR-1051-AC-4", "FR-900-AC-5", "FR-255-AC-30")]
#[implements("FR-145-AC-9", "FR-237-AC-17")]
pub fn replay_free_delay_refinement_trace(
    request: &RefinementReplayRequest<'_, '_>,
    payload: &TemporalCounterexample,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    with_replay_systems(
        request,
        ctx,
        RefinementTraceSettlement::Stopped,
        |refinement, systems, ctx| {
            free_delay_refinement_trace_on(
                refinement,
                systems,
                payload,
                &request.limits.limits,
                ctx,
            )
        },
    )
}

/// Re-execute against the checker-owned systems whose resource policy has
/// already been installed by the native request admission.
#[implements("FR-255-AC-28")]
#[implements(
    "FR-145-AC-1",
    "FR-145-AC-2",
    "FR-145-AC-3",
    "FR-145-AC-4",
    "FR-145-AC-5",
    "FR-145-AC-6",
    "FR-145-AC-8"
)]
#[implements("FR-145-AC-9")]
fn refinement_trace_on(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample<ConcreteTransition>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    let Some(recorded) = payload.refinement.as_ref() else {
        return Err(refused(ModelTraceRefusal::NoRefinementFailure));
    };
    // A refinement item never selects `stutter_closure`.
    super::replay::refuse_closure_alphabet(payload)?;
    if let Some(owner) = &systems.concrete_protocol {
        let Some(prefix) = concrete::replay_protocol(refinement, owner, payload, ctx)? else {
            return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
        };
        return settle_positions(
            refinement,
            systems,
            payload,
            recorded,
            &prefix.positions,
            &prefix.candidates,
            true,
            ctx,
        );
    }
    let Some(positions) = reexecute(&systems.concrete, &model_trace(payload, ctx)?, ctx)? else {
        return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
    };
    if let Some(lasso) = payload.lasso.as_ref() {
        close_loop(&systems.concrete, &positions, lasso, ctx)?;
    }
    settle_positions(
        refinement,
        systems,
        payload,
        recorded,
        &positions,
        &[],
        true,
        ctx,
    )
}

/// FSpec FR-430: replay `payload`, a refinement counterexample of
/// `refinement` whose concrete model is timed, over `systems`. The prefix
/// is re-executed over time by FR-237's rules, each step after its exact
/// delay; the checks then run along it as [`replay_refinement_trace`]
/// runs them, a delay taking no abstract step. A lasso (FR-143) is replayed
/// as [`replay_refinement_trace`] replays one, its loop closed over time
/// with a positive total delay (ADR-026 TS-4). A reproduced failing step
/// stands only where the behaviour goes on from it with time diverging:
/// the valuation it reaches has a time-divergent continuation (ADR-026
/// TV-1 and TS-4), which a fresh exploration bounded by `exploration`
/// finds; one with none settles `inconclusive`.
///
/// # Errors
///
/// [`ReplayRefusal`] when the concrete subject is not timed, the prefix
/// does not re-execute over time or a lasso's loop does not close over
/// time (FR-237's refusals), the payload names no refinement failure, a
/// lasso's history or candidates drift, it is unfair under `F_C`, or an
/// internal fault occurs.
#[implements("FR-900-AC-2")]
#[implements("FR-145-AC-9", "FR-237-AC-17")]
fn timed_refinement_trace_on(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample,
    exploration: &ExplorationLimits,
    ctx: &mut EvalContext<'_>,
    max_clocks: std::num::NonZeroU64,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    let model = crate::refinement::read::required_concrete_timed_model(
        refinement,
        systems.concrete.input(),
    )
    .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))?;
    let timed = TimedSystem::in_package_with_max_clocks(
        &systems.concrete,
        model.model(),
        model.model_node().package(),
        max_clocks,
        ctx,
    )
    .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))?;
    replay_refinement_trace_with_time_source(refinement, systems, payload, exploration, &timed, ctx)
}

/// FR-900-AC-5: replay a refinement counterexample over an untimed concrete
/// model, whose arbitrary delays are shared with the abstract model's
/// derived clocks. The concrete time source has zero clock placements.
#[implements("FR-900-AC-5")]
#[implements("FR-145-AC-9", "FR-237-AC-17")]
fn free_delay_refinement_trace_on(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample,
    exploration: &ExplorationLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    let timed = TimedSystem::free_delay(
        &systems.concrete,
        fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
        ctx,
    )
    .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))?;
    replay_refinement_trace_with_time_source(refinement, systems, payload, exploration, &timed, ctx)
}

#[implements("FR-145-AC-9", "FR-237-AC-17")]
#[implements("FR-145-AC-10")]
fn replay_refinement_trace_with_time_source(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample,
    exploration: &ExplorationLimits,
    timed: &TimedSystem<'_, '_>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    super::replay::poll_cancel(ctx)?;
    if systems.concrete_protocol.is_some() {
        return Err(refused(ModelTraceRefusal::TraceAlphabet {
            required: "model",
            supplied: "protocol",
        }));
    }
    let Some(recorded) = payload.refinement.as_ref() else {
        return Err(refused(ModelTraceRefusal::NoRefinementFailure));
    };
    super::replay::refuse_closure_alphabet(payload)?;
    let Some((positions, states)) = timed_prefix(timed, payload, ctx)? else {
        return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
    };
    let payload = &concrete::timed_trace(payload, ctx)?;
    if let Some((failure, mapped)) =
        replay_abstract_timed_failure(refinement, systems, payload, &positions, timed, ctx)?
    {
        if &failure != recorded {
            return settle_failure(recorded, &payload.kind, Found::Failed(failure), mapped, ctx);
        }
        let Some(index) = failure
            .position()
            .and_then(|position| usize::try_from(position).ok())
        else {
            return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
                Category::Success,
            )));
        };
        let Some(post) = states.get(index) else {
            return Err(fault("a-failing-step-has-a-post-state"));
        };
        return settle_timed_continuation(
            timed,
            post,
            exploration,
            ctx,
            settle_failure(recorded, &payload.kind, Found::Failed(failure), mapped, ctx)?,
        );
    }
    let settlement = settle_positions(
        refinement,
        systems,
        payload,
        recorded,
        &positions,
        &[],
        false,
        ctx,
    )?;
    let RefinementTraceSettlement::Reproduced { failure, .. } = &settlement else {
        return Ok(settlement);
    };
    // A failing initial state is the failing step of the empty prefix: its
    // post-state is the initial state (FSpec FR-430).
    let Some(post) = failure
        .position()
        .and_then(|position| usize::try_from(position).ok())
    else {
        return Ok(settlement);
    };
    let Some(point) = states.get(post) else {
        return Err(fault("a-failing-step-has-a-post-state"));
    };
    settle_timed_continuation(timed, point, exploration, ctx, settlement)
}

#[implements("FR-145-AC-9", "FR-145-AC-10")]
fn settle_timed_continuation(
    timed: &TimedSystem<'_, '_>,
    point: &fsl_eval::simulation::model::TimedState,
    exploration: &ExplorationLimits,
    ctx: &mut EvalContext<'_>,
    settlement: RefinementTraceSettlement,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    Ok(match explore(timed, point, exploration, ctx) {
        Err(crate::certificate::timed_explore::ExploreStop::Stopped(record)) => {
            return Err(ReplayRefusal::Stopped(record))
        }
        // A physical kernel failure is carried unchanged, never a verdict.
        Err(crate::certificate::timed_explore::ExploreStop::Physical(stop)) => {
            return Err(ReplayRefusal::ValueMaterialization(stop))
        }
        Ok(Closure::Divergent) => settlement,
        Ok(Closure::Locked) => {
            RefinementTraceSettlement::Inconclusive(disagreement(Category::Success))
        }
        Ok(Closure::Stopped { states, .. }) => RefinementTraceSettlement::Stopped(if states {
            ModelCheckLimit::MaxStates.stop_record(widen(exploration.max_states), None)
        } else {
            ModelCheckLimit::MaxTransitions.stop_record(widen(exploration.max_transitions), None)
        }),
        Err(_) => RefinementTraceSettlement::Inconclusive(no_value_cause()),
    })
}

/// How the abstract time invariants of `candidates` read at `clocks`: a
/// failure counts only when every candidate's invariant fails, since a
/// candidate whose invariant holds can still go on (FR-899 "Timed subjects").
fn invariant_reading(
    systems: &RefinementSystems<'_>,
    timed: &TimedSystem<'_, '_>,
    candidates: &[ModelState],
    clocks: &ClockValuation,
    ctx: &mut EvalContext<'_>,
) -> Result<InvariantReading, ReplayRefusal> {
    let mut failing = 0_usize;
    for candidate in candidates {
        let state = systems
            .abstract_system
            .pre_state(candidate.clone(), systems.abstract_system.declared_anchor());
        let invariants = timed.invariants(&state, ctx).map_err(|stop| {
            super::graph_replay::timed_fault(ctx, stop, "timed-abstract-invariant")
        })?;
        for constraint in &invariants {
            if !constraint
                .holds(clocks, ctx.bounds(), ctx.builder())
                .map_err(|stop| super::replay::stop_refusal(ctx, stop))?
            {
                failing += 1;
                break;
            }
        }
    }
    Ok(InvariantReading::of(failing, candidates.len()))
}

/// Whether some convex part of `step`'s guard holds at `clocks`.
fn guard_holds(
    step: &fsl_eval::simulation::model::GuardedStep,
    clocks: &ClockValuation,
    ctx: &EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    for part in step.parts() {
        let mut all = true;
        for constraint in part {
            if !constraint
                .holds(clocks, ctx.bounds(), ctx.builder())
                .map_err(|stop| super::replay::stop_refusal(ctx, stop))?
            {
                all = false;
                break;
            }
        }
        if all {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Replay FR-900's derived abstract clocks along the mapped discrete path.
#[implements("FR-900-AC-2", "FR-900-AC-3")]
fn replay_abstract_timed_failure(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample<ConcreteTransition>,
    positions: &[Position],
    concrete_timed: &TimedSystem<'_, '_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<(RefinementFailure, Vec<ModelState>)>, ReplayRefusal> {
    let Some(timed_model) =
        crate::refinement::read::abstract_timed_model(refinement, systems.abstract_system.input())
    else {
        return Ok(None);
    };
    let timed = TimedSystem::in_package(
        &systems.abstract_system,
        timed_model.model(),
        timed_model.model_node().package(),
        ctx,
    )
    .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))?;
    let bounded = |stop| super::replay::stop_refusal(ctx, stop);
    let mut zeros = Vec::new();
    crate::certificate::exact_ops::growth(&mut zeros, timed.places().len(), &*ctx)
        .map_err(bounded)?;
    for _ in timed.places() {
        zeros.push(
            crate::certificate::exact_ops::whole(&filament_exact::Integer::zero(), &*ctx)
                .map_err(bounded)?,
        );
    }
    let mut clocks = ClockValuation::new(zeros, ctx.bounds(), ctx.builder()).map_err(bounded)?;
    let Some(first) = positions.first() else {
        return Ok(None);
    };
    let mut mapped = Vec::new();
    let mut prior = match systems.abstract_protocol.as_ref() {
        Some(protocol) => match check_protocol_initial(
            refinement,
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            payload.initial_state,
            first.state.state(),
            ctx,
        )
        .map_err(|error| refused(ModelTraceRefusal::Protocol(error)))?
        .verdict
        {
            StepVerdict::Passes { post, .. } => *post,
            _ => return Ok(None),
        },
        None => match check_initial(
            refinement,
            &systems.concrete,
            &systems.abstract_system,
            payload.initial_state,
            first.state.state(),
            ctx,
        ) {
            StepVerdict::Passes { post, .. } => *post,
            _ => return Ok(None),
        },
    };
    grow(&mut mapped, 1, ctx)?;
    mapped.extend(prior.abstract_states.first().cloned());
    match invariant_reading(systems, &timed, &prior.abstract_states, &clocks, ctx)? {
        InvariantReading::Holds => {}
        InvariantReading::Mixed => return Ok(None),
        InvariantReading::Fails => {
            return Ok(Some((
                RefinementFailure::AbstractTimeInvariant {
                    position: 0,
                    model: refinement.abstract_model().to_owned(),
                },
                mapped,
            )));
        }
    }
    for (index, concrete_step) in payload.prefix.iter().enumerate() {
        let Some(delay) = concrete_step.delay.as_ref() else {
            return Ok(None);
        };
        clocks = clocks
            .delayed(delay, ctx.bounds(), ctx.builder())
            .map_err(|stop| super::replay::stop_refusal(ctx, stop))?;
        match invariant_reading(systems, &timed, &prior.abstract_states, &clocks, ctx)? {
            InvariantReading::Holds => {}
            InvariantReading::Mixed => return Ok(None),
            InvariantReading::Fails => {
                return Ok(Some((
                    RefinementFailure::AbstractTimeInvariant {
                        position: u64::try_from(index + 1).unwrap_or(u64::MAX),
                        model: refinement.abstract_model().to_owned(),
                    },
                    mapped,
                )));
            }
        }
        let Some(post_state) = positions.get(index + 1) else {
            return Ok(None);
        };
        let step = ConcreteStep {
            position: u64::try_from(index + 1).unwrap_or(u64::MAX),
            transition: Some(&concrete_step.transition),
            post: &post_state.state,
        };
        let verdict = match systems.abstract_protocol.as_ref() {
            Some(protocol) => {
                check_protocol_step(
                    refinement,
                    &systems.concrete,
                    &systems.abstract_system,
                    protocol,
                    &prior,
                    &step,
                    ctx,
                )
                .verdict
            }
            None => {
                check_step(
                    refinement,
                    &systems.concrete,
                    &systems.abstract_system,
                    &prior,
                    &step,
                    ctx,
                )
                .verdict
            }
        };
        let StepVerdict::Passes { post, taken } = verdict else {
            return Ok(None);
        };
        if let Taken::Abstract(transitions) = *taken {
            let mut selected = None;
            'candidates: for candidate in &prior.abstract_states {
                let state = systems
                    .abstract_system
                    .pre_state(candidate.clone(), systems.abstract_system.declared_anchor());
                for abstract_step in timed.guarded_steps(&state, ctx).map_err(|stop| {
                    super::graph_replay::timed_fault(ctx, stop, "timed-abstract-guard")
                })? {
                    if transitions.contains(abstract_step.transition()) {
                        selected = Some(abstract_step);
                        break 'candidates;
                    }
                }
            }
            let Some(selected) = selected else {
                return Ok(Some((
                    RefinementFailure::AbstractClockGuard {
                        position: u64::try_from(index + 1).unwrap_or(u64::MAX),
                        operation: "mapped-operation".to_owned(),
                    },
                    mapped,
                )));
            };
            if !guard_holds(&selected, &clocks, ctx)? {
                return Ok(Some((
                    RefinementFailure::AbstractClockGuard {
                        position: u64::try_from(index + 1).unwrap_or(u64::MAX),
                        operation: selected.operation().to_owned(),
                    },
                    mapped,
                )));
            }
            clocks = selected
                .reset(&clocks, ctx.bounds(), ctx.builder())
                .map_err(|stop| super::replay::stop_refusal(ctx, stop))?;
        } else if let Taken::CandidateSteps(steps) = *taken {
            // Each row's step is the one of the candidate it starts from; the
            // rows must agree on guard, carries and resets, and a mix of
            // stutter and step settles nothing from the guard.
            match row_clock_step(
                &systems.abstract_system,
                &timed,
                &prior.abstract_states,
                &steps,
                ctx,
            ) {
                Ok(RowClockStep::Stutter) => {}
                Ok(RowClockStep::Agreed(selected)) => {
                    if !guard_holds(&selected, &clocks, ctx)? {
                        return Ok(Some((
                            RefinementFailure::AbstractClockGuard {
                                position: u64::try_from(index + 1).unwrap_or(u64::MAX),
                                operation: selected.operation().to_owned(),
                            },
                            mapped,
                        )));
                    }
                    clocks = selected
                        .reset(&clocks, ctx.bounds(), ctx.builder())
                        .map_err(|stop| super::replay::stop_refusal(ctx, stop))?;
                }
                Ok(RowClockStep::Disagree) => return Ok(None),
                Err(crate::refinement::RowClockError::Stopped(stop)) => {
                    return Err(match stop {
                        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                            ReplayRefusal::Stopped(Box::new(record))
                        }
                        stop @ fsl_eval::simulation::ExpansionFailure::Allocation { .. } => {
                            native_construction(stop)
                        }
                        fsl_eval::simulation::ExpansionFailure::Fault(_)
                        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => {
                            fault("timed-abstract-guard")
                        }
                    });
                }
                Err(_) => return Err(fault("timed-abstract-guard")),
            }
        }
        prior = *post;
        grow(&mut mapped, 1, ctx)?;
        mapped.extend(prior.abstract_states.first().cloned());
        match invariant_reading(systems, &timed, &prior.abstract_states, &clocks, ctx)? {
            InvariantReading::Holds => {}
            InvariantReading::Mixed => return Ok(None),
            InvariantReading::Fails => {
                return Ok(Some((
                    RefinementFailure::AbstractTimeInvariant {
                        position: u64::try_from(index + 1).unwrap_or(u64::MAX),
                        model: refinement.abstract_model().to_owned(),
                    },
                    mapped,
                )));
            }
        }
    }
    let _ = concrete_timed;
    Ok(None)
}

/// The settlement of `payload` along its re-executed `positions`: the
/// checks run at each position, stopping at the first failure.
#[implements(
    "FR-145-AC-1",
    "FR-145-AC-3",
    "FR-145-AC-5",
    "FR-145-AC-6",
    "FR-145-AC-8"
)]
#[implements("FR-145-AC-9")]
#[implements("FR-145-AC-10", "FR-141-AC-18")]
#[allow(
    clippy::too_many_arguments,
    reason = "protocol candidates retain the full states of projected positions"
)]
fn settle_positions(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample<ConcreteTransition>,
    recorded: &RefinementFailure,
    positions: &[Position],
    candidates: &[ProtocolCandidate],
    merge_candidate_states: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    let mut mapped = Vec::new();
    let mut previous: Option<RefinementPosition> = None;
    // The position and the abstract steps taken at each step, for a lasso.
    let mut trail = Vec::new();
    let mut taken_by = Vec::new();
    let mut found = Found::Nothing;
    for (index, position) in positions.iter().enumerate() {
        let verdict = match (&previous, index.checked_sub(1)) {
            (Some(pre), Some(step)) => {
                let Some(taken) = payload.prefix.get(step) else {
                    return Err(fault("a-position-has-a-step"));
                };
                let step = ConcreteStep {
                    position: u64::try_from(index).unwrap_or(u64::MAX),
                    transition: Some(&taken.transition),
                    post: &position.state,
                };
                match systems.abstract_protocol.as_ref() {
                    Some(protocol) => {
                        check_protocol_step(
                            refinement,
                            &systems.concrete,
                            &systems.abstract_system,
                            protocol,
                            pre,
                            &step,
                            ctx,
                        )
                        .verdict
                    }
                    None => {
                        let check = if merge_candidate_states {
                            check_step_for_model
                        } else {
                            check_step
                        };
                        check(
                            refinement,
                            &systems.concrete,
                            &systems.abstract_system,
                            pre,
                            &step,
                            ctx,
                        )
                        .verdict
                    }
                }
            }
            _ => match systems.abstract_protocol.as_ref() {
                Some(protocol) => {
                    check_protocol_initial(
                        refinement,
                        &systems.concrete,
                        &systems.abstract_system,
                        protocol,
                        payload.initial_state,
                        position.state.state(),
                        ctx,
                    )
                    .map_err(|error| refused(ModelTraceRefusal::Protocol(error)))?
                    .verdict
                }
                None => check_initial(
                    refinement,
                    &systems.concrete,
                    &systems.abstract_system,
                    payload.initial_state,
                    position.state.state(),
                    ctx,
                ),
            },
        };
        match verdict {
            StepVerdict::Passes { mut post, taken } => {
                post.concrete_protocol = candidates.get(index).cloned();
                grow(&mut mapped, 1, ctx)?;
                mapped.extend(post.abstract_states.first().cloned());
                grow(&mut trail, 1, ctx)?;
                trail.push(
                    post.copy_within(ctx.bounds(), ctx.builder())
                        .map_err(|stop| super::replay::stop_refusal(ctx, stop))?,
                );
                if index > 0 {
                    grow(&mut taken_by, 1, ctx)?;
                    taken_by.push(*taken);
                }
                previous = Some(
                    post.copy_within(ctx.bounds(), ctx.builder())
                        .map_err(|stop| super::replay::stop_refusal(ctx, stop))?,
                );
                if let Some(protocol) = systems.abstract_protocol.as_ref() {
                    let state_edges = match protocol_relation_edges(
                        refinement,
                        systems,
                        &post,
                        &position.state,
                        u64::try_from(index).unwrap_or(u64::MAX),
                        ctx,
                    )? {
                        Ok(edges) => edges,
                        Err(relation_found) => {
                            found = relation_found;
                            break;
                        }
                    };
                    match check_protocol_state_relations(
                        refinement,
                        &systems.concrete,
                        protocol,
                        &post,
                        &position.state,
                        &state_edges,
                        u64::try_from(index).unwrap_or(u64::MAX),
                        recorded,
                        systems.concrete_protocol.as_ref(),
                        ctx,
                    ) {
                        Ok(ProtocolStateRelation::Decided {
                            failure: Some(failure),
                            ..
                        }) => {
                            found = Found::Failed(failure);
                            break;
                        }
                        Ok(ProtocolStateRelation::Undetermined { .. }) => {
                            found = Found::Undetermined;
                            break;
                        }
                        Ok(ProtocolStateRelation::Decided { failure: None, .. }) => {}
                        Err(ProtocolRelationError::Expansion(stop)) => {
                            match kernel_verdict(ctx, protocol_model(protocol), stop)? {
                                StepVerdict::NativeConstruction(stop) => {
                                    return Err(native_construction(stop))
                                }
                                StepVerdict::Stopped(reached) => found = Found::Stopped(reached),
                                StepVerdict::Undetermined(_) => found = Found::Undetermined,
                                _ => return Err(fault("protocol-relation-expansion")),
                            }
                            break;
                        }
                        Err(ProtocolRelationError::Fault(_)) => {
                            return Err(fault("protocol-state-relation"));
                        }
                    }
                }
            }
            StepVerdict::Fails(failure) => {
                found = Found::Failed(*failure);
                // The failing position's history is the one its step gives.
                let history = match (&previous, payload.prefix.get(index.saturating_sub(1))) {
                    (Some(pre), Some(taken)) if index > 0 => {
                        match taken.transition.applied_application() {
                            Some(operation) => match step_history(
                                refinement,
                                &systems.concrete,
                                &pre.history,
                                &pre.concrete,
                                operation,
                                &position.state,
                                ctx,
                            ) {
                                Ok(Ok(history)) => Some(history),
                                Ok(Err(_)) => None,
                                Err(stop) => {
                                    mapping_stop(ctx, stop)?;
                                    None
                                }
                            },
                            None => Some(
                                pre.history
                                    .copy_within(ctx.bounds(), ctx.builder())
                                    .map_err(|stop| super::replay::stop_refusal(ctx, stop))?,
                            ),
                        }
                    }
                    _ => Some(
                        initial_history(refinement, &systems.concrete, position.state.state(), ctx)
                            .map_err(|stop| super::replay::stop_refusal(ctx, stop))?,
                    ),
                };
                if let Some(history) = history {
                    match map_state(
                        refinement,
                        &systems.concrete,
                        &systems.abstract_system,
                        position.state.state(),
                        &history,
                        ctx,
                    ) {
                        Ok(Ok(state)) => {
                            grow(&mut mapped, 1, ctx)?;
                            mapped.push(state.visible);
                        }
                        Ok(Err(_)) => {}
                        Err(stop) => mapping_stop(ctx, stop)?,
                    }
                }
                break;
            }
            StepVerdict::Undefined(mut evaluation) => {
                if systems.concrete_protocol.is_some()
                    && matches!(evaluation.site.locus, UndefinedLocus::Mapping(_))
                {
                    evaluation.site.state_key.clone_from(&position.state_key);
                }
                found = Found::Undefined(evaluation);
                break;
            }
            StepVerdict::Undetermined(_) | StepVerdict::ProtocolContractUndetermined { .. } => {
                found = Found::Undetermined;
                break;
            }
            StepVerdict::NativeConstruction(stop) => return Err(native_construction(stop)),
            StepVerdict::Stopped(reached) => {
                found = Found::Stopped(reached);
                break;
            }
            StepVerdict::Fault(_) => return Err(fault("refinement-step")),
        }
    }
    // A contract conjunction of the concrete model with no value at the
    // trace's last state (ADR-018 UE-6): every step passed, and the state's
    // own expansion is the one that refutes.
    if matches!(found, Found::Nothing) && payload.lasso.is_none() {
        if let Some(last) = positions.last() {
            let findings = match (&systems.concrete_protocol, candidates.last()) {
                (Some(protocol), Some(candidate)) => {
                    protocol_successors(protocol, candidate, ctx).map(|e| e.findings)
                }
                (None, None) => systems
                    .concrete
                    .successors(&last.state, ctx)
                    .map(|e| e.findings),
                _ => return Err(fault("concrete-prefix-has-the-selected-alphabet")),
            };
            match findings {
                Ok(findings) => {
                    if let Some(contract) =
                        findings.iter().find_map(ModelFinding::undefined_contract)
                    {
                        found = Found::Undefined(Box::new(UndefinedEvaluation::of_contract(
                            u64::try_from(positions.len().saturating_sub(1)).unwrap_or(u64::MAX),
                            last.state_key.clone(),
                            contract,
                        )));
                    }
                }
                Err(stop) => match kernel_verdict(ctx, &systems.concrete, stop)? {
                    StepVerdict::NativeConstruction(stop) => return Err(native_construction(stop)),
                    StepVerdict::Stopped(reached) => found = Found::Stopped(reached),
                    StepVerdict::Undetermined(_) => found = Found::Undetermined,
                    _ => return Err(fault("concrete-contract-expansion")),
                },
            }
        }
    }
    if !matches!(found, Found::Nothing) {
        return settle_failure(recorded, &payload.kind, found, mapped, ctx);
    }
    if let Some(lasso) = payload.lasso.as_ref() {
        let walk = Walk {
            lasso,
            positions,
            trail,
            taken_by,
            mapped,
        };
        return replay_lasso(
            refinement,
            systems,
            payload,
            walk,
            merge_candidate_states,
            ctx,
        );
    }
    settle_failure(recorded, &payload.kind, found, mapped, ctx)
}

/// Recompute the outgoing edges needed by FR-148's state-level relation at
/// one replay position. The product checker only runs these relations after
/// every outgoing step rule has passed, so replay applies the same ordering.
#[implements("FR-148-AC-11", "FR-145-AC-10")]
fn protocol_relation_edges(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    position: &RefinementPosition,
    concrete_state: &fsl_eval::simulation::model::ModelSimState,
    position_index: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<Vec<CertifiedEdge>, Found>, ReplayRefusal> {
    let Some(protocol) = systems.abstract_protocol.as_ref() else {
        return Ok(Ok(Vec::new()));
    };
    let expansion = match concrete::relation_successors(systems, position, concrete_state, ctx) {
        Ok(expansion) => expansion,
        Err(stop) => {
            return Ok(match kernel_verdict(ctx, &systems.concrete, stop)? {
                StepVerdict::NativeConstruction(stop) => return Err(native_construction(stop)),
                StepVerdict::Stopped(reached) => Err(Found::Stopped(reached)),
                StepVerdict::Undetermined(_) => Err(Found::Undetermined),
                _ => return Err(fault("protocol-replay-concrete-expansion")),
            });
        }
    };
    if expansion
        .findings
        .iter()
        .any(ModelFinding::leaves_successors_undecided)
    {
        return Ok(Err(Found::Undetermined));
    }
    let mut edges = Vec::new();
    for (transition, (post, candidate)) in expansion.successors {
        let verdict = check_protocol_step(
            refinement,
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            position,
            &ConcreteStep {
                position: position_index.saturating_add(1),
                transition: Some(&transition),
                post: &post,
            },
            ctx,
        )
        .verdict;
        match verdict {
            StepVerdict::Passes { taken, .. } => {
                grow(&mut edges, 1, ctx)?;
                edges.push(CertifiedEdge {
                    transition: Some(transition),
                    post: 0,
                    taken: *taken,
                });
            }
            StepVerdict::Fails(failure) => return Ok(Err(Found::Failed(*failure))),
            StepVerdict::Undefined(mut evaluation) => {
                if let (Some(owner), Some(state), UndefinedLocus::Mapping(_)) = (
                    &systems.concrete_protocol,
                    candidate.as_ref(),
                    &evaluation.site.locus,
                ) {
                    evaluation.site.state_key = protocol_state_key(owner, state, ctx)
                        .map_err(|error| {
                            super::graph_replay::key_fault(
                                ctx,
                                error,
                                "concrete-protocol-state-has-a-key",
                            )
                        })?
                        .1;
                }
                return Ok(Err(Found::Undefined(evaluation)));
            }
            StepVerdict::Undetermined(_) | StepVerdict::ProtocolContractUndetermined { .. } => {
                return Ok(Err(Found::Undetermined));
            }
            StepVerdict::NativeConstruction(stop) => return Err(native_construction(stop)),
            StepVerdict::Stopped(reached) => return Ok(Err(Found::Stopped(reached))),
            StepVerdict::Fault(_) => return Err(fault("protocol-replay-step")),
        }
    }
    if edges.is_empty() {
        grow(&mut edges, 1, ctx)?;
        edges.push(CertifiedEdge {
            transition: None,
            post: 0,
            taken: Taken::Stutter,
        });
    }
    Ok(Ok(edges))
}

/// What replay recomputed along a lasso's prefix and one pass of its loop.
struct Walk<'p> {
    /// The checked loop location and terminal-stutter status for this walk.
    lasso: &'p Lasso,
    /// The concrete positions, re-executed.
    positions: &'p [Position],
    /// The refinement position at each concrete position.
    trail: Vec<RefinementPosition>,
    /// The abstract steps the step leaving each position took.
    taken_by: Vec<Taken>,
    /// The abstract state each position maps to, as far as the checks ran.
    mapped: Vec<ModelState>,
}

/// Rechecks the extra concrete step required by a terminal-stutter lasso.
#[implements("FR-145-AC-2")]
#[implements("FR-145-AC-9")]
#[implements("FR-145-AC-10")]
fn replay_terminal_stutter(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    walk: &mut Walk<'_>,
    payload: &TemporalCounterexample<ConcreteTransition>,
    steps: usize,
    merge_candidate_states: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<RefinementTraceSettlement>, ReplayRefusal> {
    let (Some(last), Some(position)) = (walk.trail.last(), walk.positions.last()) else {
        return Err(fault("a-lasso-has-a-position"));
    };
    let check = if merge_candidate_states {
        check_step_for_model
    } else {
        check_step
    };
    let step = ConcreteStep {
        position: u64::try_from(steps + 1).unwrap_or(u64::MAX),
        transition: None,
        post: &position.state,
    };
    let checked = if let Some(protocol) = &systems.abstract_protocol {
        check_protocol_step(
            refinement,
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            last,
            &step,
            ctx,
        )
    } else {
        check(
            refinement,
            &systems.concrete,
            &systems.abstract_system,
            last,
            &step,
            ctx,
        )
    };
    let failure = |found| {
        let recorded = payload
            .refinement
            .as_ref()
            .ok_or_else(|| refused(ModelTraceRefusal::NoRefinementFailure))?;
        Ok(Some(settle_failure(
            recorded,
            &payload.kind,
            found,
            walk.mapped.clone(),
            ctx,
        )?))
    };
    match checked.verdict {
        StepVerdict::Passes { mut post, taken } => {
            post.concrete_protocol.clone_from(&last.concrete_protocol);
            grow(&mut walk.trail, 1, ctx)?;
            walk.trail.push(*post);
            grow(&mut walk.taken_by, 1, ctx)?;
            walk.taken_by.push(*taken);
            Ok(None)
        }
        StepVerdict::NativeConstruction(stop) => Err(native_construction(stop)),
        StepVerdict::Stopped(reached) => Ok(Some(RefinementTraceSettlement::Stopped(reached))),
        StepVerdict::Fault(_) => Err(fault("refinement-step")),
        StepVerdict::Fails(actual) => failure(Found::Failed(*actual)),
        StepVerdict::Undefined(evaluation) => failure(Found::Undefined(evaluation)),
        StepVerdict::Undetermined(_) | StepVerdict::ProtocolContractUndetermined { .. } => {
            failure(Found::Undetermined)
        }
    }
}

/// The settlement of a lasso whose prefix and loop `check_step` has run along:
/// `found` is what the checks found, `walk` what they recomputed.
#[implements("FR-145-AC-2")]
#[implements("FR-145-AC-9")]
#[implements("FR-145-AC-10")]
#[implements("FR-145-AC-11")]
fn replay_lasso(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample<ConcreteTransition>,
    mut walk: Walk<'_>,
    merge_candidate_states: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    let lasso = walk.lasso;
    let steps = walk.positions.len() - 1;
    // The terminal stutter step is one more step of the product.
    if lasso.terminal_stutter {
        if let Some(settlement) = replay_terminal_stutter(
            refinement,
            systems,
            &mut walk,
            payload,
            steps,
            merge_candidate_states,
            ctx,
        )? {
            return Ok(settlement);
        }
    }
    let (Some(entry), Some(end)) = (walk.trail.get(lasso.entry), walk.trail.last()) else {
        return Err(fault("a-lasso-has-an-entry-and-an-end"));
    };
    if !same_product_state(systems, entry, end, ctx)? {
        return Err(refused(ModelTraceRefusal::LoopDrifts {
            entry: lasso.entry,
        }));
    }
    let recorded = payload
        .refinement
        .as_ref()
        .ok_or_else(|| refused(ModelTraceRefusal::NoRefinementFailure))?;
    let preferred = match recorded {
        RefinementFailure::Divergence { constraint, .. } => constraint.as_ref(),
        RefinementFailure::AbstractUnfair { constraint }
        | RefinementFailure::HiddenUnfair { constraint } => Some(constraint),
        _ => return Err(refused(ModelTraceRefusal::NoRefinementFailure)),
    };
    let from = lasso.entry;
    let (Some(loop_trail), Some(loop_taken)) = (
        walk.trail.get(from..walk.taken_by.len()),
        walk.taken_by.get(from..),
    ) else {
        return Err(fault("a-lasso-loop-is-in-the-trail"));
    };
    if let Some(protocol) = &systems.abstract_protocol {
        if loop_taken.iter().all(|step| *step == Taken::Stutter) {
            let found = replay_protocol_divergence(refinement, protocol, loop_trail, ctx)?;
            if !matches!(found, Found::Nothing) {
                return settle_failure(recorded, &payload.kind, found, walk.mapped, ctx);
            }
        }
    }
    if let Some(protocol) = &systems.concrete_protocol {
        let found = concrete::check_fairness(protocol, payload, loop_trail, lasso, ctx)?;
        if !matches!(found, Found::Nothing) {
            return settle_failure(recorded, &payload.kind, found, walk.mapped, ctx);
        }
    } else {
        let Some(loop_states) = loop_states_of(
            &systems.concrete,
            &model_trace(payload, ctx)?,
            walk.positions,
            lasso,
            ctx,
        )?
        else {
            return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
        };
        if let Some(constraint) = unfair_constraint(
            &systems.concrete,
            &loop_states,
            lasso,
            &refinement
                .concrete_operation_fairness()
                .cloned()
                .collect::<Vec<_>>(),
        )? {
            return Err(ReplayRefusal::UnfairLasso { constraint });
        }
    }
    let abstract_fairness: Vec<_> = refinement.abstract_operation_fairness().cloned().collect();
    // A timed abstract subject enables its classes over the instants of the
    // loop, not at its positions alone (FR-899 "Timed subjects").
    let segments = match timed_loop_segments(
        refinement, systems, payload, lasso, loop_trail, loop_taken, ctx,
    )? {
        TimedLoop::Untimed => None,
        TimedLoop::Segments(segments) => Some(segments),
        TimedLoop::Unreadable => {
            return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
        }
    };
    let hidden = refinement
        .objects()
        .any(|object| !object.hidden().is_empty());
    let violation = if hidden || systems.abstract_protocol.is_some() {
        type CandidateRow = (
            usize,
            Vec<u8>,
            Option<ModelTransition>,
            Vec<u8>,
            Option<usize>,
            Vec<(Vec<ModelTransition>, Option<ModelTransition>)>,
        );
        let mut identities = BTreeSet::<ModelTransition>::new();
        let (mut positions, mut candidate_rows) =
            if let Some(protocol) = systems.abstract_protocol.as_ref() {
                match protocol_hidden_graph(protocol, loop_trail, loop_taken, ctx)? {
                    ProtocolHiddenGraph::Built(positions, rows) => (positions, rows),
                    ProtocolHiddenGraph::Settled(settlement) => return Ok(settlement),
                }
            } else {
                let mut positions = Vec::new();
                for position in loop_trail {
                    let mut candidates = Vec::new();
                    for (ordinal, candidate) in position.abstract_states.iter().enumerate() {
                        let (key, _) = systems
                            .abstract_system
                            .state_key_of(candidate, ctx)
                            .map_err(|error| {
                                super::graph_replay::key_fault(
                                    ctx,
                                    error,
                                    "hidden-liveness-candidate-has-a-state-key",
                                )
                            })?;
                        let expansion = match systems.abstract_system.expand_state(candidate, ctx) {
                            Ok(expansion) => expansion,
                            Err(stop) => match kernel_verdict(ctx, &systems.abstract_system, stop)?
                            {
                                StepVerdict::NativeConstruction(stop) => {
                                    return Err(native_construction(stop))
                                }
                                StepVerdict::Stopped(reached) => {
                                    return Ok(RefinementTraceSettlement::Stopped(reached));
                                }
                                _ => return Err(fault("hidden-liveness-candidate-expands")),
                            },
                        };
                        if expansion.findings.iter().any(|finding| {
                            matches!(finding, ModelFinding::ContractUndetermined { .. })
                        }) {
                            return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
                        }
                        let transitions: Vec<_> = expansion
                            .successors
                            .into_iter()
                            .map(|(transition, _)| transition)
                            .collect();
                        identities.extend(transitions.iter().cloned());
                        grow(&mut candidates, 1, ctx)?;
                        candidates.push((ordinal, key, transitions));
                    }
                    grow(&mut positions, 1, ctx)?;
                    positions.push(candidates);
                }
                let rows = loop_taken
                    .iter()
                    .map(|taken| match taken {
                        Taken::CandidateSteps(rows) => Ok(rows
                            .iter()
                            .map(|row| {
                                (
                                    row.pre_candidate,
                                    row.pre_state.clone(),
                                    row.transition.clone(),
                                    row.post_state.clone(),
                                    Some(row.post_candidate),
                                    Vec::new(),
                                )
                            })
                            .collect::<Vec<_>>()),
                        _ => Err(fault("hidden-liveness-loop-retains-candidate-steps")),
                    })
                    .collect::<Result<Vec<_>, ReplayRefusal>>()?;
                (positions, rows)
            };
        if let Some(segments) = &segments {
            // Each delay is its segments, the alive candidates staying put
            // between them (a candidate whose own invariant fails is dead: no
            // run along the loop, FR-900 "Delay"); the step's rows leave the
            // last, from the candidates alive there, to those alive when the
            // next delay starts.
            let mut timed_positions: Vec<Vec<TimedPosition>> = Vec::new();
            let mut timed_rows: Vec<Vec<CandidateRow>> = Vec::new();
            for (index, step_segments) in segments.iter().enumerate() {
                let known: Vec<(usize, &Vec<u8>)> = positions[index]
                    .iter()
                    .map(|(ordinal, key, _)| (*ordinal, key))
                    .collect();
                let next_alive = segments[(index + 1) % segments.len()]
                    .first()
                    .map(|segment| segment.alive.as_slice())
                    .unwrap_or_default();
                for (at, segment) in step_segments.iter().enumerate() {
                    let candidates: Vec<(usize, Vec<u8>)> = segment
                        .alive
                        .iter()
                        .filter(|(ordinal, key)| known.contains(&(*ordinal, key)))
                        .cloned()
                        .collect();
                    grow(&mut timed_positions, 1, ctx)?;
                    timed_positions.push(
                        candidates
                            .iter()
                            .map(|(ordinal, key)| {
                                (
                                    *ordinal,
                                    key.clone(),
                                    segment
                                        .enabled
                                        .iter()
                                        .filter(|(candidate_ordinal, candidate, _)| {
                                            candidate_ordinal == ordinal && candidate == key
                                        })
                                        .map(|(_, _, transition)| transition.clone())
                                        .collect::<Vec<_>>(),
                                )
                            })
                            .collect::<Vec<_>>(),
                    );
                    if at + 1 < step_segments.len() {
                        let later = &step_segments[at + 1].alive;
                        grow(&mut timed_rows, 1, ctx)?;
                        timed_rows.push(
                            candidates
                                .iter()
                                .filter(|(ordinal, key)| later.contains(&(*ordinal, key.clone())))
                                .map(|(ordinal, key)| {
                                    (
                                        *ordinal,
                                        key.clone(),
                                        None,
                                        key.clone(),
                                        Some(*ordinal),
                                        Vec::new(),
                                    )
                                })
                                .collect(),
                        );
                    } else {
                        grow(&mut timed_rows, 1, ctx)?;
                        timed_rows.push(
                            candidate_rows[index]
                                .iter()
                                .filter(|(pre_ordinal, pre, _, post, target, _)| {
                                    candidates.contains(&(*pre_ordinal, pre.clone()))
                                        && target.is_some_and(|ordinal| {
                                            next_alive.iter().any(|(alive, key)| {
                                                *alive == ordinal && key == post
                                            })
                                        })
                                })
                                .cloned()
                                .collect::<Vec<_>>(),
                        );
                    }
                }
            }
            positions = timed_positions;
            candidate_rows = timed_rows;
        }
        for candidates in &positions {
            for (_, _, enabled) in candidates {
                identities.extend(enabled.iter().cloned());
            }
        }
        for rows in &candidate_rows {
            for (_, _, transition, _, _, hops) in rows {
                identities.extend(transition.iter().cloned());
                for (enabled, taken) in hops {
                    identities.extend(enabled.iter().cloned());
                    identities.extend(taken.iter().cloned());
                }
            }
        }
        let identities: Vec<_> = identities.into_iter().collect();
        let numbered: BTreeMap<_, _> = identities
            .iter()
            .cloned()
            .enumerate()
            .map(|(index, transition)| (transition, Identity::new(index as u64)))
            .collect();
        let candidate_positions = positions
            .iter()
            .map(|candidates| {
                candidates
                    .iter()
                    .map(|(ordinal, key, enabled)| {
                        Ok(CandidateFairState {
                            ordinal: *ordinal,
                            key: key.clone(),
                            enabled: enabled
                                .iter()
                                .map(|transition| {
                                    numbered.get(transition).copied().ok_or_else(|| {
                                        fault("candidate-enabled-transition-numbered")
                                    })
                                })
                                .collect::<Result<Vec<_>, ReplayRefusal>>()?,
                        })
                    })
                    .collect::<Result<Vec<_>, ReplayRefusal>>()
            })
            .collect::<Result<Vec<_>, ReplayRefusal>>()?;
        let candidate_steps = candidate_rows
            .iter()
            .enumerate()
            .map(|(position, rows)| {
                let next_position = (position + 1) % candidate_positions.len();
                rows.iter()
                    .enumerate()
                    .map(
                        |(
                            row_index,
                            (pre_candidate, pre_state, transition, post_state, target, hops),
                        )| {
                            let post_candidate = match target {
                                Some(ordinal) => *ordinal,
                                None => {
                                    let post_occurrence = rows
                                        .iter()
                                        .enumerate()
                                        .filter(|(prior_index, prior)| {
                                            prior.3 == *post_state
                                                && (prior.0, *prior_index)
                                                    <= (*pre_candidate, row_index)
                                        })
                                        .count()
                                        .saturating_sub(1);
                                    candidate_edge_target_ordinal(
                                        &candidate_positions[position],
                                        &candidate_positions[next_position],
                                        *pre_candidate,
                                        post_state,
                                        post_occurrence,
                                    )
                                    .map_err(|_| fault("candidate-replay-row-target-is-ordinal"))?
                                }
                            };
                            let number = |transition: &ModelTransition| {
                                numbered
                                    .get(transition)
                                    .copied()
                                    .ok_or_else(|| fault("candidate-taken-transition-numbered"))
                            };
                            let interior = hops
                                .iter()
                                .map(|(enabled, taken)| {
                                    Ok(CandidateFairHop {
                                        enabled: enabled.iter().map(number).collect::<Result<
                                            Vec<_>,
                                            ReplayRefusal,
                                        >>(
                                        )?,
                                        transition: taken.as_ref().map(number).transpose()?,
                                    })
                                })
                                .collect::<Result<Vec<_>, ReplayRefusal>>()?;
                            Ok(CandidateFairStep {
                                pre_candidate: *pre_candidate,
                                pre_state: pre_state.clone(),
                                transition: transition
                                    .as_ref()
                                    .map(|transition| {
                                        numbered.get(transition).copied().ok_or_else(|| {
                                            fault("candidate-taken-transition-numbered")
                                        })
                                    })
                                    .transpose()?,
                                post_candidate,
                                post_state: post_state.clone(),
                                interior,
                            })
                        },
                    )
                    .collect::<Result<Vec<_>, ReplayRefusal>>()
            })
            .collect::<Result<Vec<_>, ReplayRefusal>>()?;
        let fair_in = |scope: ConstraintScope| -> Result<bool, ReplayRefusal> {
            let constraints = replay_candidate_constraints(
                &systems.abstract_system,
                &abstract_fairness,
                &numbered,
                scope,
                ctx,
            )?;
            candidate_lasso_has_fair_run(&candidate_positions, &candidate_steps, &constraints, ctx)
                .map_err(|error| match error {
                    crate::refinement::CandidateLivenessError::Fairness(
                        fsl_eval::fairness::FairnessError::Cancelled,
                    ) => match ctx.poll() {
                        Err(record) => ReplayRefusal::Stopped(record),
                        Ok(()) => fault("a-cancelled-candidate-filter-has-its-original-cause"),
                    },
                    _ => fault("candidate-lasso-check-replays"),
                })
        };
        // FR-899's naming rule: the first constraint every candidate cycle
        // violates on its own; when each is satisfiable alone, the least
        // prefix no candidate cycle satisfies jointly.
        let mut alone = Vec::new();
        for constraint in 0..abstract_fairness.len() {
            grow(&mut alone, 1, ctx)?;
            alone.push(fair_in(ConstraintScope::Only(constraint))?);
        }
        let named = match alone.iter().position(|fair| !fair) {
            Some(first) => first,
            None => {
                let mut least = None;
                for prefix in 0..abstract_fairness.len() {
                    if !fair_in(ConstraintScope::Through(prefix))? {
                        least = Some(prefix);
                        break;
                    }
                }
                match least {
                    Some(prefix) => prefix,
                    None => {
                        return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
                            Category::Success,
                        )));
                    }
                }
            }
        };
        Some(named)
    } else {
        let mut enabled = Vec::new();
        for position in loop_trail {
            match abstract_enabled(systems, position, ctx)? {
                Enabledness::Enabled(here) if segments.is_none() => {
                    grow(&mut enabled, 1, ctx)?;
                    enabled.push(here);
                }
                Enabledness::Enabled(_) => {}
                Enabledness::Undecided => {
                    return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
                }
                Enabledness::Stopped(reached) => {
                    return Ok(RefinementTraceSettlement::Stopped(reached));
                }
            }
        }
        if let Some(segments) = &segments {
            enabled = segments
                .iter()
                .flatten()
                .map(|segment| {
                    segment
                        .enabled
                        .iter()
                        .map(|(_, _, transition)| transition.clone())
                        .collect()
                })
                .collect();
        }
        let mut identities: Vec<ModelTransition> = enabled.iter().flatten().cloned().collect();
        for taken in loop_taken {
            match taken {
                Taken::Abstract(transitions) => {
                    grow(&mut identities, transitions.len(), ctx)?;
                    identities.extend(transitions.iter().cloned());
                }
                Taken::CandidateSteps(steps) => {
                    grow(&mut identities, steps.len(), ctx)?;
                    identities.extend(steps.iter().filter_map(|step| step.transition.clone()));
                }
                Taken::Stutter
                | Taken::Protocol(_)
                | Taken::ProtocolTraces(_)
                | Taken::ProtocolPathRefs(_)
                | Taken::Failing => {}
            }
        }
        let classes = abstract_classes(&systems.abstract_system, &abstract_fairness, &identities)
            .map_err(ReplayRefusal::Fault)?;
        let violates = |class: &crate::refinement::AbstractClass| {
            if loop_taken
                .iter()
                .any(|taken| abstract_class_is_taken_by(class, taken))
            {
                return false;
            }
            let Some(constraint) = abstract_fairness.get(class.constraint) else {
                return false;
            };
            match constraint.kind() {
                FairnessKind::Weak => enabled
                    .iter()
                    .all(|here| abstract_class_is_enabled_in(class, here)),
                FairnessKind::Strong => enabled
                    .iter()
                    .any(|here| abstract_class_is_enabled_in(class, here)),
            }
        };
        classes
            .iter()
            .filter(|class| violates(class))
            .map(|class| class.constraint)
            .min_by_key(|&at| (abstract_fairness.get(at) != preferred, at))
    };
    let divergent = loop_taken.iter().all(|taken| match taken {
        Taken::Stutter => true,
        Taken::CandidateSteps(steps) => steps.iter().all(|step| step.transition.is_none()),
        Taken::Abstract(_)
        | Taken::Protocol(_)
        | Taken::ProtocolTraces(_)
        | Taken::ProtocolPathRefs(_)
        | Taken::Failing => false,
    });
    let found = match violation
        .and_then(|index| abstract_fairness.get(index))
        .cloned()
    {
        Some(constraint) if hidden => Found::Failed(RefinementFailure::HiddenUnfair { constraint }),
        Some(constraint) if divergent && systems.abstract_protocol.is_none() => {
            Found::Failed(RefinementFailure::Divergence {
                constraint: Some(constraint),
                protocol_class: None,
            })
        }
        Some(constraint) => Found::Failed(RefinementFailure::AbstractUnfair { constraint }),
        None => Found::Nothing,
    };
    settle_failure(recorded, &payload.kind, found, walk.mapped, ctx)
}

/// How a timed abstract subject reads over a lasso's loop.
enum TimedLoop {
    /// The abstract subject is untimed: enabledness is read at positions.
    Untimed,
    /// For each loop step, the segments of its delay with what each enables.
    Segments(Vec<Vec<crate::refinement::Segment>>),
    /// One abstract clock valuation cannot follow the loop.
    Unreadable,
}

/// The segments of `loop_taken`'s delays over a timed abstract subject
/// (FR-899 "Timed subjects"), replay's own reading of its enabledness over
/// the instants of the loop.
#[implements("FR-899-AC-9")]
fn timed_loop_segments(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample<ConcreteTransition>,
    lasso: &Lasso,
    loop_trail: &[RefinementPosition],
    loop_taken: &[Taken],
    ctx: &mut EvalContext<'_>,
) -> Result<TimedLoop, ReplayRefusal> {
    let Some(timed_model) =
        crate::refinement::read::abstract_timed_model(refinement, systems.abstract_system.input())
    else {
        return Ok(TimedLoop::Untimed);
    };
    let timed = TimedSystem::in_package(
        &systems.abstract_system,
        timed_model.model(),
        timed_model.model_node().package(),
        ctx,
    )
    .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))?;
    // A terminal stutter waits forever; a loop of steps waits each delay.
    let delays: Vec<Option<filament_exact::Rational>> = if lasso.terminal_stutter {
        let mut delays = Vec::new();
        crate::certificate::exact_ops::growth(&mut delays, loop_taken.len(), &*ctx)
            .map_err(|stop| super::replay::stop_refusal(ctx, stop))?;
        delays.extend(loop_taken.iter().map(|_| None));
        delays
    } else {
        let mut delays = Vec::new();
        crate::certificate::exact_ops::growth(&mut delays, loop_taken.len(), &*ctx)
            .map_err(|stop| super::replay::stop_refusal(ctx, stop))?;
        for step in payload.prefix.iter().skip(lasso.entry) {
            let Some(delay) = step.delay.as_ref() else {
                return Ok(TimedLoop::Unreadable);
            };
            delays.push(Some(
                crate::certificate::exact_ops::copy_rational(delay, &*ctx)
                    .map_err(|stop| super::replay::stop_refusal(ctx, stop))?,
            ));
        }
        delays
    };
    let candidates: Vec<&[ModelState]> = loop_trail
        .iter()
        .map(|position| position.abstract_states.as_slice())
        .collect();
    match loop_segments(
        &systems.abstract_system,
        &timed,
        &candidates,
        loop_taken,
        &delays,
        ctx,
    ) {
        Ok(Ok(Some(segments))) => Ok(TimedLoop::Segments(segments)),
        Ok(Ok(None)) => Ok(TimedLoop::Unreadable),
        Ok(Err(unread)) => Err(fault(unread.label())),
        Err(fsl_eval::simulation::ExpansionFailure::Stopped(record)) => {
            Err(ReplayRefusal::Stopped(Box::new(record)))
        }
        Err(stop @ fsl_eval::simulation::ExpansionFailure::Allocation { .. }) => {
            Err(native_construction(stop))
        }
        Err(fsl_eval::simulation::ExpansionFailure::Fault(_)
        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => Err(fault("timed-loop-stop")),
    }
}

/// Replay FR-148's fairness-independent observable divergence check over the
/// same protocol candidate sets and the concrete lasso.
#[implements("FR-148-AC-5")]
#[implements("FR-145-AC-10", "FR-145-AC-11")]
fn replay_protocol_divergence(
    refinement: &dyn RefinementRead,
    protocol: &crate::refinement::protocol_system::vocabulary::AbstractProtocolSystem<'_>,
    loop_trail: &[RefinementPosition],
    ctx: &mut EvalContext<'_>,
) -> Result<Found, ReplayRefusal> {
    let internal: BTreeSet<_> = refinement.abstract_internal_names().collect();
    let mut entry_class = None;
    for position in loop_trail {
        // Every candidate at a position must enable a common visible class.
        // The counterexample names the least such class at the loop entry.
        let mut common = None::<BTreeSet<String>>;
        for candidate in &position.abstract_protocol_states {
            let expansion = match protocol_successors(protocol, candidate, ctx) {
                Ok(expansion) => expansion,
                Err(stop) => return expansion_stop(protocol, stop, ctx),
            };
            if expansion
                .findings
                .iter()
                .any(ModelFinding::leaves_successors_undecided)
            {
                return Ok(Found::Undetermined);
            }
            let classes: BTreeSet<_> = expansion
                .successors
                .iter()
                .filter_map(|(transition, _)| {
                    crate::refinement::protocol_transition_class(protocol, transition)
                })
                .filter(|class| !internal.contains(class.as_str()))
                .collect();
            if let Some(visible) = &mut common {
                visible.retain(|class| classes.contains(class));
            } else {
                common = Some(classes);
            }
        }
        let Some(class) = common.and_then(|mut classes| classes.pop_first()) else {
            return Ok(Found::Nothing);
        };
        entry_class.get_or_insert(class);
    }
    let class = entry_class.ok_or_else(|| fault("a-protocol-divergence-loop-has-a-step"))?;
    Ok(Found::Failed(RefinementFailure::Divergence {
        constraint: None,
        protocol_class: Some(class),
    }))
}

#[implements("FR-145-AC-10")]
fn expansion_stop(
    protocol: &crate::refinement::protocol_system::vocabulary::AbstractProtocolSystem<'_>,
    stop: fsl_eval::simulation::ExpansionFailure,
    ctx: &EvalContext<'_>,
) -> Result<Found, ReplayRefusal> {
    match kernel_verdict(ctx, protocol_model(protocol), stop)? {
        StepVerdict::NativeConstruction(stop) => Err(native_construction(stop)),
        StepVerdict::Stopped(reached) => Ok(Found::Stopped(reached)),
        _ => Err(fault("protocol-replay-expansion")),
    }
}

/// Whether two refinement positions of one concrete state are one product
/// state: equal history values and equal candidate sets.
#[implements("FR-141-AC-18", "FR-145-AC-4")]
fn same_product_state(
    systems: &RefinementSystems<'_>,
    left: &RefinementPosition,
    right: &RefinementPosition,
    ctx: &EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    let encodes = |error| super::graph_replay::key_fault(ctx, error, "a-product-state-encodes");
    let history = |_| fault("a-product-state-encodes");
    let candidates = |position: &RefinementPosition| {
        let mut keys = position
            .abstract_states
            .iter()
            .map(|state| {
                systems
                    .abstract_system
                    .state_key_of(state, ctx)
                    .map(|(key, _)| key)
            })
            .collect::<Result<Vec<_>, _>>()?;
        keys.sort();
        keys.dedup();
        Ok(keys)
    };
    let protocol_candidates = |position: &RefinementPosition| {
        let Some(protocol) = &systems.abstract_protocol else {
            return Ok(Vec::new());
        };
        position
            .abstract_protocol_states
            .iter()
            .map(|state| protocol_state_key(protocol, state, ctx).map(|(key, _)| key))
            .collect::<Result<Vec<_>, _>>()
    };
    if let Some(protocol) = &systems.concrete_protocol {
        let (Some(left), Some(right)) = (&left.concrete_protocol, &right.concrete_protocol) else {
            return Err(fault("a-concrete-protocol-position-has-a-configuration"));
        };
        if protocol_state_key(protocol, left, ctx).map_err(encodes)?.0
            != protocol_state_key(protocol, right, ctx).map_err(encodes)?.0
        {
            return Ok(false);
        }
    }
    Ok(left.history.key(&systems.concrete).map_err(history)?
        == right.history.key(&systems.concrete).map_err(history)?
        && candidates(left).map_err(encodes)? == candidates(right).map_err(encodes)?
        && protocol_candidates(left).map_err(encodes)?
            == protocol_candidates(right).map_err(encodes)?)
}

/// What enabledness at a refinement position is.
enum Enabledness {
    /// The abstract transition identities enabled from the position's
    /// mapped states.
    Enabled(Vec<ModelTransition>),
    /// A contract conjunction of the abstract model was undecided.
    Undecided,
    /// A budget stopped the expansion.
    Stopped(StopRecord),
}

/// The abstract constraints a replayed candidate run must satisfy: the first
/// `Through + 1` jointly, or one alone.
#[derive(Clone, Copy)]
enum ConstraintScope {
    Through(usize),
    Only(usize),
}

/// A candidate configuration key with the operations enabled from it.
type EnabledCandidate = (usize, Vec<u8>, Vec<ModelTransition>);

/// The operations enabled at a configuration and the one a step takes from it.
type HopRow = (Vec<ModelTransition>, Option<ModelTransition>);

/// One candidate step row: source key, first taken operation, target key and
/// the further steps through intermediate configurations.
type CandidateRow = (
    usize,
    Vec<u8>,
    Option<ModelTransition>,
    Vec<u8>,
    Option<usize>,
    Vec<HopRow>,
);

/// The candidate graph of a hidden abstract protocol lasso: per position the
/// candidate configurations' keys with the abstract operations the protocol
/// has a step of from each, and per loop edge the candidate step rows.
enum ProtocolHiddenGraph {
    Built(Vec<Vec<EnabledCandidate>>, Vec<Vec<CandidateRow>>),
    Settled(RefinementTraceSettlement),
}

/// The abstract operations the protocol has a step of from `candidate`'s
/// configuration, or the settlement a stop or an undecided contract ends the
/// replay with.
fn protocol_enabled_at(
    protocol: &crate::refinement::protocol_system::vocabulary::AbstractProtocolSystem<'_>,
    candidate: &crate::refinement::ProtocolCandidate,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<Vec<ModelTransition>, RefinementTraceSettlement>, ReplayRefusal> {
    let expansion = match protocol_successors(protocol, candidate, ctx) {
        Ok(expansion) => expansion,
        Err(stop) => match kernel_verdict(ctx, protocol_model(protocol), stop)? {
            StepVerdict::NativeConstruction(stop) => return Err(native_construction(stop)),
            StepVerdict::Stopped(reached) => {
                return Ok(Err(RefinementTraceSettlement::Stopped(reached)));
            }
            _ => return Err(fault("hidden-liveness-protocol-candidate-expands")),
        },
    };
    if expansion
        .findings
        .iter()
        .any(ModelFinding::leaves_successors_undecided)
    {
        return Ok(Err(RefinementTraceSettlement::Inconclusive(
            no_value_cause(),
        )));
    }
    let mut enabled: Vec<ModelTransition> = Vec::new();
    for (transition, _) in &expansion.successors {
        if let Some(application) = transition.application() {
            if !enabled.contains(application) {
                grow(&mut enabled, 1, ctx)?;
                enabled.push(application.clone());
            }
        }
    }
    Ok(Ok(enabled))
}

/// The state key of a protocol candidate; a kernel stop is carried.
fn protocol_key_of(
    protocol: &crate::refinement::protocol_system::vocabulary::AbstractProtocolSystem<'_>,
    candidate: &crate::refinement::ProtocolCandidate,
    cause: &'static str,
    ctx: &EvalContext<'_>,
) -> Result<Vec<u8>, ReplayRefusal> {
    protocol_state_key(protocol, candidate, ctx)
        .map(|(key, _)| key)
        .map_err(|error| super::graph_replay::key_fault(ctx, error, cause))
}

/// Rebuild the candidate graph of a protocol subject from the recomputed
/// loop positions and the protocol steps each loop edge took (FR-899
/// "Abstract protocol subjects"): a class is enabled at a candidate when the
/// protocol has a step of it from that candidate's configuration, and a
/// trace edge runs through the configurations of its internal closure, each
/// with its own enabledness and its own taken application.
#[implements("FR-899-AC-1")]
fn protocol_hidden_graph(
    protocol: &crate::refinement::protocol_system::vocabulary::AbstractProtocolSystem<'_>,
    loop_trail: &[RefinementPosition],
    loop_taken: &[Taken],
    ctx: &mut EvalContext<'_>,
) -> Result<ProtocolHiddenGraph, ReplayRefusal> {
    let mut positions = Vec::new();
    for position in loop_trail {
        let mut candidates = Vec::new();
        for (ordinal, candidate) in position.abstract_protocol_states.iter().enumerate() {
            let enabled = match protocol_enabled_at(protocol, candidate, ctx)? {
                Ok(enabled) => enabled,
                Err(settlement) => return Ok(ProtocolHiddenGraph::Settled(settlement)),
            };
            grow(&mut candidates, 1, ctx)?;
            candidates.push((
                ordinal,
                protocol_key_of(
                    protocol,
                    candidate,
                    "hidden-liveness-protocol-candidate-has-a-state-key",
                    ctx,
                )?,
                enabled,
            ));
        }
        grow(&mut positions, 1, ctx)?;
        positions.push(candidates);
    }
    let mut steps = Vec::new();
    for (index, taken) in loop_taken.iter().enumerate() {
        let source = loop_trail
            .get(index)
            .ok_or_else(|| fault("a-protocol-loop-edge-has-a-source"))?;
        let target = positions
            .get((index + 1) % positions.len())
            .ok_or_else(|| fault("a-protocol-loop-edge-has-a-target"))?;
        let reaches = |key: &Vec<u8>| target.iter().any(|(_, candidate, _)| candidate == key);
        let mut rows = Vec::new();
        for (pre_candidate, candidate) in source.abstract_protocol_states.iter().enumerate() {
            let pre = protocol_key_of(
                protocol,
                candidate,
                "hidden-liveness-protocol-candidate-has-a-state-key",
                ctx,
            )?;
            match taken {
                Taken::Stutter => {
                    if reaches(&pre) {
                        grow(&mut rows, 1, ctx)?;
                        rows.push((pre_candidate, pre.clone(), None, pre, None, Vec::new()));
                    }
                }
                Taken::Protocol(transitions) => {
                    let expansion =
                        protocol_successors(protocol, candidate, ctx).map_err(|stop| {
                            super::graph_replay::expansion_fault(
                                ctx,
                                stop,
                                "hidden-liveness-protocol-candidate-expands",
                            )
                        })?;
                    for (transition, post) in expansion.successors {
                        if !transitions.contains(&transition) {
                            continue;
                        }
                        let post = protocol_key_of(
                            protocol,
                            &post,
                            "hidden-liveness-protocol-candidate-has-a-state-key",
                            ctx,
                        )?;
                        if reaches(&post) {
                            grow(&mut rows, 1, ctx)?;
                            rows.push((
                                pre_candidate,
                                pre.clone(),
                                transition.applied_application().cloned(),
                                post,
                                None,
                                Vec::new(),
                            ));
                        }
                    }
                }
                Taken::ProtocolTraces(traces) => {
                    for trace in traces.iter().filter(|trace| trace.start_key == pre) {
                        let post = trace
                            .candidate_keys
                            .last()
                            .unwrap_or(&trace.start_key)
                            .clone();
                        if !reaches(&post) {
                            continue;
                        }
                        let first = trace
                            .transitions
                            .first()
                            .and_then(|step| step.applied_application().cloned());
                        // The configuration each later step leaves is the one
                        // the step before it reached.
                        let mut hops = Vec::new();
                        for (step, from) in trace
                            .transitions
                            .iter()
                            .skip(1)
                            .zip(trace.candidates.iter())
                        {
                            let enabled = match protocol_enabled_at(protocol, from, ctx)? {
                                Ok(enabled) => enabled,
                                Err(settlement) => {
                                    return Ok(ProtocolHiddenGraph::Settled(settlement));
                                }
                            };
                            grow(&mut hops, 1, ctx)?;
                            hops.push((enabled, step.applied_application().cloned()));
                        }
                        grow(&mut rows, 1, ctx)?;
                        rows.push((pre_candidate, pre.clone(), first, post, None, hops));
                    }
                }
                Taken::ProtocolPathRefs(paths) => {
                    for path in paths.iter().filter(|path| path.seed.start_key == pre) {
                        let post = ProtocolPathRef::endpoint_key(path).to_vec();
                        if !reaches(&post) {
                            continue;
                        }
                        let first = ProtocolPathRef::first_transition(path)
                            .and_then(|step| step.applied_application().cloned());

                        let mut enabled_union = BTreeSet::new();
                        let mut enabled_intersection = None::<BTreeSet<ModelTransition>>;
                        let mut interior_count = 0_usize;
                        let seed_interior = if path.tail.is_some() {
                            path.seed.candidates.as_slice()
                        } else {
                            path.seed
                                .candidates
                                .get(..path.seed.candidates.len().saturating_sub(1))
                                .unwrap_or_default()
                        };
                        for candidate in seed_interior {
                            let enabled = match protocol_enabled_at(protocol, candidate, ctx)? {
                                Ok(enabled) => enabled,
                                Err(settlement) => {
                                    return Ok(ProtocolHiddenGraph::Settled(settlement));
                                }
                            };
                            let enabled: BTreeSet<_> = enabled.into_iter().collect();
                            enabled_union.extend(enabled.iter().cloned());
                            enabled_intersection = Some(match enabled_intersection.take() {
                                Some(previous) => {
                                    previous.intersection(&enabled).cloned().collect()
                                }
                                None => enabled,
                            });
                            interior_count = interior_count.saturating_add(1);
                        }
                        let mut node = path.tail.as_deref();
                        if let Some(endpoint) = node {
                            node = endpoint.previous.as_deref();
                        }
                        while let Some(current) = node {
                            let enabled = match protocol_enabled_at(
                                protocol,
                                current.candidate.as_ref(),
                                ctx,
                            )? {
                                Ok(enabled) => enabled,
                                Err(settlement) => {
                                    return Ok(ProtocolHiddenGraph::Settled(settlement));
                                }
                            };
                            let enabled: BTreeSet<_> = enabled.into_iter().collect();
                            enabled_union.extend(enabled.iter().cloned());
                            enabled_intersection = Some(match enabled_intersection.take() {
                                Some(previous) => {
                                    previous.intersection(&enabled).cloned().collect()
                                }
                                None => enabled,
                            });
                            interior_count = interior_count.saturating_add(1);
                            node = current.previous.as_deref();
                        }
                        let weak_enabled: Vec<_> = enabled_intersection
                            .unwrap_or_default()
                            .into_iter()
                            .collect();
                        let strong_enabled: Vec<_> = enabled_union.into_iter().collect();
                        let mut hops = Vec::new();
                        if interior_count != 0 {
                            // The intersection vertex preserves weak fairness;
                            // the union vertex preserves strong fairness.
                            grow(&mut hops, 1, ctx)?;
                            hops.push((weak_enabled.clone(), None));
                            grow(&mut hops, 1, ctx)?;
                            hops.push((strong_enabled, None));
                        }
                        let mut taken = BTreeSet::new();
                        for transition in path.seed.transitions.iter().skip(1) {
                            if let Some(application) = transition.applied_application() {
                                taken.insert(application.clone());
                            }
                        }
                        let mut node = path.tail.as_deref();
                        while let Some(current) = node {
                            if let Some(application) = current.transition.applied_application() {
                                taken.insert(application.clone());
                            }
                            node = current.previous.as_deref();
                        }
                        for transition in taken {
                            grow(&mut hops, 1, ctx)?;
                            hops.push((weak_enabled.clone(), Some(transition)));
                        }
                        grow(&mut rows, 1, ctx)?;
                        rows.push((pre_candidate, pre.clone(), first, post, None, hops));
                    }
                }
                Taken::Abstract(_) | Taken::CandidateSteps(_) | Taken::Failing => {
                    return Err(fault("a-protocol-loop-edge-takes-protocol-steps"));
                }
            }
        }
        grow(&mut steps, 1, ctx)?;
        steps.push(rows);
    }
    Ok(ProtocolHiddenGraph::Built(positions, steps))
}

#[implements("FR-145-AC-2", "FR-899-AC-5", "FR-899-AC-7")]
fn replay_candidate_constraints(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    fairness: &[filament_semantic_value::fairness::FairnessConstraint],
    numbered: &BTreeMap<ModelTransition, Identity>,
    scope: ConstraintScope,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Constraint>, ReplayRefusal> {
    let mut constraints = Vec::new();
    for (position, constraint) in fairness.iter().enumerate() {
        let covered = match scope {
            ConstraintScope::Through(last) => position <= last,
            ConstraintScope::Only(only) => position == only,
        };
        if !covered {
            continue;
        }
        let operation = constraint.operation();
        let name = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or_else(|| fault("candidate-fairness-names-declared-operation"))?;
        let covered: Vec<_> = numbered
            .iter()
            .filter_map(|(transition, identity)| {
                (transition.operation() == name).then_some(*identity)
            })
            .collect();
        match constraint.granularity() {
            FairnessGranularity::Whole => {
                grow(&mut constraints, 1, ctx)?;
                constraints.push(crate::certificate::fairness::enablement_constraint(
                    constraint.kind(),
                    covered,
                ));
            }
            FairnessGranularity::Each => {
                grow(&mut constraints, covered.len(), ctx)?;
                constraints.extend(covered.into_iter().map(|identity| {
                    crate::certificate::fairness::enablement_constraint(
                        constraint.kind(),
                        [identity],
                    )
                }));
            }
        }
    }
    Ok(constraints)
}

/// The abstract transition identities enabled from the mapped state of
/// `position` (ADR-020 CO-2).
fn abstract_enabled(
    systems: &RefinementSystems<'_>,
    position: &RefinementPosition,
    ctx: &mut EvalContext<'_>,
) -> Result<Enabledness, ReplayRefusal> {
    let mut enabled = Vec::new();
    for candidate in &position.abstract_states {
        let expansion = match systems.abstract_system.expand_state(candidate, ctx) {
            Ok(expansion) => expansion,
            Err(stop) => {
                return match kernel_verdict(ctx, &systems.abstract_system, stop)? {
                    StepVerdict::NativeConstruction(stop) => return Err(native_construction(stop)),
                    StepVerdict::Stopped(reached) => Ok(Enabledness::Stopped(reached)),
                    _ => Err(fault("abstract-expansion")),
                };
            }
        };
        if expansion
            .findings
            .iter()
            .any(|finding| matches!(finding, ModelFinding::ContractUndetermined { .. }))
        {
            return Ok(Enabledness::Undecided);
        }
        grow(&mut enabled, expansion.successors.len(), ctx)?;
        enabled.extend(
            expansion
                .successors
                .into_iter()
                .map(|(transition, _)| transition),
        );
    }
    Ok(Enabledness::Enabled(enabled))
}

#[cfg(test)]
use crate::refinement_cas as cas_fixture;

#[cfg(test)]
mod tests {
    use fsl_eval::model_subject::ModelInstance;
    use fsl_eval::simulation::model::operation_identity_text;
    use fsl_eval::simulation::protocol::StepKind;
    use ix_trace_rs::trace;

    use super::cas_fixture::{failing_compensation, key, CAS, SPEC};
    use super::*;
    use crate::refinement::open_protocol_systems;
    use crate::{ProtocolPathNode, ProtocolPathRef, ProtocolTrace};

    /// One concrete step of [`failing_compensation`]: in the candidate graph
    /// replay rebuilds, the rows apply `add` and never `inc`, whose
    /// compensation attempt fails along them while `inc` stays enabled.
    #[trace("TC-657", "FR-212-AC-5")]
    #[test]
    fn the_replay_candidate_graph_applies_no_failed_compensation_attempt() {
        fsl_eval::simulation::test_route::with_ctx(|ctx| {
            let world = failing_compensation();
            let systems = open_protocol_systems(
                &world.refinement(),
                &world.concrete_request(),
                world.package(),
                vec![world.abstract_initial()],
                ModelInstance {
                    population: key(SPEC, "counters"),
                    key: "c".to_owned(),
                },
                &[],
                ctx,
            )
            .expect("the compensating protocol opens");
            let protocol = systems.abstract_protocol.as_ref().expect("a protocol side");
            let state = systems
                .concrete
                .initial_states(ctx)
                .expect("the fixture native initial domain constructs")[0]
                .clone();
            let StepVerdict::Passes { post: initial, .. } = check_protocol_initial(
                &world.refinement(),
                &systems.concrete,
                &systems.abstract_system,
                protocol,
                0,
                state.state(),
                ctx,
            )
            .expect("initial states settle")
            .verdict
            else {
                panic!("the root maps");
            };
            let (transition, post) = systems
                .concrete
                .successors(&state, ctx)
                .expect("the concrete state expands")
                .successors
                .into_iter()
                .next()
                .expect("bump is enabled");
            let StepVerdict::Passes { post: after, taken } = check_protocol_step(
                &world.refinement(),
                &systems.concrete,
                &systems.abstract_system,
                protocol,
                &initial,
                &ConcreteStep {
                    position: 1,
                    transition: Some(&ConcreteTransition::Model(transition.clone())),
                    post: &post,
                },
                ctx,
            )
            .verdict
            else {
                panic!("bump passes");
            };

            let paths = match taken.as_ref() {
                Taken::ProtocolTraces(paths) => paths.clone(),
                Taken::ProtocolPathRefs(paths) => {
                    paths.iter().map(|path| path.to_trace()).collect()
                }
                other => panic!("bump takes protocol traces: {other:?}"),
            };

            let ProtocolHiddenGraph::Built(_, steps) =
                protocol_hidden_graph(protocol, &[*initial, *after], &[*taken], ctx)
                    .expect("the candidate graph rebuilds")
            else {
                panic!("the candidate graph is built");
            };
            let fairness: Vec<_> = world
                .refinement()
                .abstract_operation_fairness()
                .cloned()
                .collect();
            let classes = abstract_classes(&systems.abstract_system, &fairness, &[])
                .expect("both constraints name declared operations");
            let [add, inc] = classes.as_slice() else {
                panic!("one class per constraint: {classes:?}");
            };
            let rows: Vec<_> = steps.iter().flatten().collect();
            let mut failed = 0;
            for path in paths.iter().filter(|path| {
                path.transitions
                    .iter()
                    .any(|step| step.kind() == StepKind::CFail)
            }) {
                let end = path.candidate_keys.last().unwrap_or(&path.start_key);
                assert!(
                    rows.iter()
                        .any(|row| row.1 == path.start_key && row.3 == *end),
                    "a path that fails the compensation of inc has no row"
                );
                failed += 1;
            }
            assert!(failed > 0, "some path fails the compensation of inc");
            let applied: Vec<&ModelTransition> = rows
                .iter()
                .flat_map(|row| {
                    row.2
                        .iter()
                        .chain(row.5.iter().filter_map(|hop| hop.1.as_ref()))
                })
                .collect();
            assert!(
                applied
                    .iter()
                    .any(|taken| crate::refinement::abstract_class_covers(add, taken)),
                "{applied:?}"
            );
            assert!(
                !applied
                    .iter()
                    .any(|taken| crate::refinement::abstract_class_covers(inc, taken)),
                "{applied:?}"
            );
            assert!(rows.iter().any(|row| row
                .5
                .iter()
                .any(|hop| { crate::refinement::abstract_class_is_enabled_in(inc, &hop.0) })));
        });
    }

    /// An `any` closure can carry its first internal edge only in the shared
    /// tail; replay must put that edge in the first-taken slot.
    #[trace("TC-2536", "FR-899-AC-1")]
    #[test]
    fn replay_keeps_the_first_internal_transition_of_an_empty_any_seed() {
        fsl_eval::simulation::test_route::with_ctx(|ctx| {
            let world = failing_compensation();
            let systems = open_protocol_systems(
                &world.refinement(),
                &world.concrete_request(),
                world.package(),
                vec![world.abstract_initial()],
                ModelInstance {
                    population: key(SPEC, "counters"),
                    key: "c".to_owned(),
                },
                &[],
                ctx,
            )
            .expect("the compensating protocol opens");
            let protocol = systems.abstract_protocol.as_ref().expect("a protocol side");
            let state = systems
                .concrete
                .initial_states(ctx)
                .expect("the fixture native initial domain constructs")[0]
                .clone();
            let StepVerdict::Passes { post: initial, .. } = check_protocol_initial(
                &world.refinement(),
                &systems.concrete,
                &systems.abstract_system,
                protocol,
                0,
                state.state(),
                ctx,
            )
            .expect("initial states settle")
            .verdict
            else {
                panic!("the root maps");
            };
            let (concrete_transition, concrete_post) = systems
                .concrete
                .successors(&state, ctx)
                .expect("the concrete state expands")
                .successors
                .into_iter()
                .find(|(step, _)| {
                    step.operation() == operation_identity_text(&key(CAS, "Counter/bump")).unwrap()
                })
                .expect("bump is enabled");
            let StepVerdict::Passes { post, taken } = check_protocol_step(
                &world.refinement(),
                &systems.concrete,
                &systems.abstract_system,
                protocol,
                &initial,
                &ConcreteStep {
                    position: 1,
                    transition: Some(&ConcreteTransition::Model(concrete_transition)),
                    post: &concrete_post,
                },
                ctx,
            )
            .verdict
            else {
                panic!("the concrete step passes");
            };
            let Taken::ProtocolPathRefs(paths) = taken.as_ref() else {
                panic!("the concrete step carries shared protocol paths: {taken:?}");
            };
            let fairness: Vec<_> = world
                .refinement()
                .abstract_operation_fairness()
                .cloned()
                .collect();
            let classes = abstract_classes(&systems.abstract_system, &fairness, &[])
                .expect("the protocol fairness operations are declared");
            let [add, inc] = classes.as_slice() else {
                panic!("one class per fairness constraint: {classes:?}");
            };
            let path = paths
                .iter()
                .find(|path| {
                    path.seed
                        .transitions
                        .first()
                        .and_then(|transition| transition.applied_application())
                        .is_some_and(|transition| {
                            crate::refinement::abstract_class_covers(add, transition)
                        })
                })
                .expect("the concrete add has a protocol path");
            let expected_first = path.seed.transitions[0].clone();
            let expected_candidate = path.seed.candidates[0].clone();
            let expected_key = path.seed.candidate_keys[0].clone();
            assert!(crate::refinement::abstract_class_covers(
                add,
                expected_first
                    .applied_application()
                    .expect("the expected path first takes add")
            ));
            assert!(!crate::refinement::abstract_class_covers(
                inc,
                expected_first
                    .applied_application()
                    .expect("the expected path first takes add")
            ));
            let empty_seed = ProtocolTrace {
                start: path.seed.start.clone(),
                start_key: path.seed.start_key.clone(),
                transitions: Vec::new(),
                candidates: Vec::new(),
                candidate_keys: Vec::new(),
            };
            let path_ref = ProtocolPathRef {
                seed: std::sync::Arc::new(empty_seed),
                tail: Some(std::sync::Arc::new(ProtocolPathNode {
                    previous: None,
                    transition: std::sync::Arc::new(expected_first),
                    candidate: std::sync::Arc::new(expected_candidate),
                    candidate_key: expected_key,
                })),
            };
            let empty_seed_taken = Taken::ProtocolPathRefs(vec![path_ref.clone()]);
            let ProtocolHiddenGraph::Built(_, steps) = protocol_hidden_graph(
                protocol,
                &[*initial, *post],
                std::slice::from_ref(&empty_seed_taken),
                ctx,
            )
            .expect("the replay candidate graph rebuilds") else {
                panic!("the candidate graph is built");
            };
            let rows: Vec<_> = steps.iter().flatten().collect();
            assert!(
                rows.iter().any(|row| {
                    row.1 == path_ref.seed.start_key
                        && row.3 == path_ref.endpoint_key()
                        && row.2.as_ref().is_some_and(|transition| {
                            crate::refinement::abstract_class_covers(add, transition)
                        })
                }),
                "replay counts the expected add application in the first-taken slot"
            );
        });
    }
}
