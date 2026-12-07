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
//! the history values and candidates it entered with, and be fair under
//! `F_C` as FR-128 reads fairness from the concrete system. The recorded
//! `F_A` constraint must then satisfy its weak or strong enabledness rule and
//! be taken by no loop step, and the loop is `Divergence` when every step is
//! a `stutter`, `AbstractUnfair` otherwise.
//!
//! Checked-package entries resolve the declaration and open both subjects
//! from their retained checked owner. Byte provisioning and recompilation
//! belong to the separate request facade.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_semantic_value::catalog::Category;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::fairness::{Constraint, Identity};
use fsl_eval::simulation::model::{ClockValuation, ModelFinding, TimedSystem};
use fsl_eval::simulation::{Limits, TransitionSystem};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

use crate::certificate::protocol_fairness::class_of;
use crate::certificate::simulation::CertifiedEdge;
use crate::execute::ReplayRefusal;
use crate::model_check::counterexample::{
    CounterexampleKind, Lasso, TemporalCounterexample, UndefinedEvaluation, UndefinedLocus,
};
use crate::model_check::limits::{ModelCheckLimit, ReachedLimit};
use crate::model_check::replay::{
    close_loop, disagreement, fault, loop_states_of, native_construction, no_value_cause,
    reexecute, refused, timed_prefix, unfair_constraint, ModelTraceRefusal, Position,
};
use crate::refinement::ReplayStop;
use crate::refinement::{
    abstract_classes, candidate_edge_target_ordinal, candidate_lasso_has_fair_run, check_initial,
    check_protocol_initial, check_protocol_state_relations, check_protocol_step, check_step,
    check_step_for_model, initial_history, loop_segments, map_state, row_clock_step, step_history,
    stop_verdict, AssumptionSide, AssumptionTarget, CandidateFairHop, CandidateFairState,
    CandidateFairStep, ConcreteStep, InvariantReading, ProtocolAssumptionReason,
    ProtocolAssumptionWitness, ProtocolRelationError, ProtocolStateRelation, RefinementFailure,
    RefinementPosition, RefinementSystems, RowClockStep, StepVerdict, Taken,
};
use crate::refinement::{
    with_replay_systems, with_replay_systems_accounted, RefinementRead, RefinementReplayRequest,
};
use crate::result::DisagreementCause;
use crate::timed::explore::{explore, widen, Closure};

type TimedPosition = (usize, Vec<u8>, Vec<ModelTransition>);

/// FR-145's settlement of a refinement counterexample's replay.
#[derive(Debug)]
pub enum RefinementTraceSettlement {
    /// `reproduced-with-evaluated-witness`: replay reached the recorded
    /// failure.
    Reproduced {
        /// The failure it reproduced.
        failure: RefinementFailure,
        /// The abstract state each position maps to, from position 0 to the
        /// failing position, the failing one included when it maps.
        mapped: Vec<ModelState>,
    },
    /// `inconclusive`, `ReplayParity`: replay disagrees with the engine.
    Inconclusive(DisagreementCause),
    /// A run budget stopped the replay: V-7 with the limit and its value
    /// (FR-145-AC-6), never `ReplayParity`.
    Stopped(ReachedLimit),
}

#[derive(Debug)]
enum RetainedRefinementTraceStorage {
    Inline(RefinementTraceSettlement),
    Shared(Arc<RefinementTraceSettlement>),
}

/// The last native refinement replay result retained by its provider.
///
/// Reproduced and stopped results stay inline. An inconclusive result shares
/// one admitted allocation with its terminal `ReplayParity` cause.
#[derive(Debug)]
pub struct RetainedRefinementTraceSettlement {
    storage: RetainedRefinementTraceStorage,
}

impl RetainedRefinementTraceSettlement {
    /// Retain the original result, charging shared storage to the request's
    /// existing output owner before allocating it.
    #[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Admission denial must return the original native replay result"
    )]
    pub fn try_retain(
        original: RefinementTraceSettlement,
        owner: &mut OutputAdmission,
    ) -> Result<Self, (RefinementTraceSettlement, OutputAdmissionFailure)> {
        if matches!(&original, RefinementTraceSettlement::Inconclusive(_)) {
            if let Err(failure) = owner.admit_output_materialization(Self::retained_bytes()) {
                return Err((original, failure));
            }
            Ok(Self {
                storage: RetainedRefinementTraceStorage::Shared(Arc::new(original)),
            })
        } else {
            Ok(Self {
                storage: RetainedRefinementTraceStorage::Inline(original),
            })
        }
    }

    /// Borrow the original native settlement without projecting or rebuilding it.
    #[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    pub fn borrowed_settlement(&self) -> &RefinementTraceSettlement {
        match &self.storage {
            RetainedRefinementTraceStorage::Inline(settlement) => settlement,
            RetainedRefinementTraceStorage::Shared(settlement) => settlement.as_ref(),
        }
    }

    /// Share the already-admitted original source with its terminal cause.
    #[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    pub fn replay_parity_handle(&self) -> Option<RetainedRefinementReplayParity> {
        let RetainedRefinementTraceStorage::Shared(source) = &self.storage else {
            return None;
        };
        RetainedRefinementReplayParity::new(Arc::clone(source)).ok()
    }

    fn retained_bytes() -> usize {
        let header = std::alloc::Layout::new::<(
            std::sync::atomic::AtomicUsize,
            std::sync::atomic::AtomicUsize,
        )>();
        header
            .extend(std::alloc::Layout::new::<RefinementTraceSettlement>())
            .expect("Arc header and refinement replay settlement fit address space")
            .0
            .pad_to_align()
            .size()
    }
}

/// The original inconclusive replay shared with its native report.
/// Cloning this handle never copies the settlement or its disagreement.
#[derive(Clone, Debug)]
pub struct RetainedRefinementReplayParity {
    original: std::sync::Arc<RefinementTraceSettlement>,
}

impl RetainedRefinementReplayParity {
    /// Check an already shared source without allocating. The source owner
    /// must admit its storage before creating the Arc. This constructor does
    /// not allocate or charge an owner. Other variants are returned unchanged
    /// rather than reclassified as replay parity.
    #[implements("FR-630-AC-14")]
    pub(crate) fn new(
        original: std::sync::Arc<RefinementTraceSettlement>,
    ) -> Result<Self, std::sync::Arc<RefinementTraceSettlement>> {
        if matches!(
            original.as_ref(),
            RefinementTraceSettlement::Inconclusive(_)
        ) {
            Ok(Self { original })
        } else {
            Err(original)
        }
    }

    /// Borrow the disagreement from the checked original settlement.
    #[implements("FR-630-AC-14")]
    pub fn cause(&self) -> &DisagreementCause {
        match self.original.as_ref() {
            RefinementTraceSettlement::Inconclusive(cause) => cause,
            _ => unreachable!("the retained source was checked before construction"),
        }
    }
}

/// FR-145's settlement of an assumption-relation witness.
#[derive(Debug)]
pub enum ProtocolAssumptionReplaySettlement {
    /// The paired prefix or lasso and its source-side predicates reproduced.
    Reproduced,
    /// Replay disagreed with the typed witness.
    Inconclusive(DisagreementCause),
    /// A replay expansion reached a caller limit.
    Stopped(ReachedLimit),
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
    let Some(mut concrete) = systems
        .concrete
        .try_initial()
        .map_err(super::replay::native_construction)?
        .into_iter()
        .find(|state| {
            systems
                .concrete
                .state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .is_ok_and(|(_, key)| key == witness.path.concrete_initial)
        })
    else {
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
    ) {
        Ok(closure) => closure,
        Err(InitialClosureStop::Limit(reached)) => {
            return Ok(ProtocolAssumptionReplaySettlement::Stopped(reached))
        }
        Err(InitialClosureStop::Cancelled) => {
            return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                disagreement(Category::Success),
            ))
        }
        Err(InitialClosureStop::Refused(refusal)) => return Err(refusal),
    };
    let Some((mut candidate, initial_closure)) = closure else {
        return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
            disagreement(Category::Success),
        ));
    };

    let mut paired_keys = vec![(
        systems
            .concrete
            .state_key(
                &concrete,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| fault("assumption-replay-concrete-state-has-a-key"))?
            .1,
        protocol
            .state_key(&candidate)
            .map_err(|_| fault("assumption-replay-protocol-state-has-a-key"))?
            .0,
    )];
    let mut concrete_states = vec![concrete.clone()];
    let mut protocol_states = vec![candidate.clone()];
    let mut paired_transitions =
        Vec::with_capacity(witness.path.steps.len() + initial_closure.len());
    for (transition, next) in initial_closure {
        paired_transitions.push((None, Some(transition)));
        concrete_states.push(concrete.clone());
        candidate = next;
        protocol_states.push(candidate.clone());
        paired_keys.push((
            systems
                .concrete
                .state_key(
                    &concrete,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .map_err(|_| fault("assumption-replay-concrete-state-has-a-key"))?
                .1,
            protocol
                .state_key(&candidate)
                .map_err(|_| fault("assumption-replay-protocol-state-has-a-key"))?
                .0,
        ));
    }
    let initial_closure_len = paired_transitions.len();
    for step in &witness.path.steps {
        let concrete_transition = step.concrete.clone();
        if let Some(transition) = &step.concrete {
            let expansion = systems
                .concrete
                .successors(&concrete)
                .map_err(|_| fault("assumption-replay-concrete-expansion-succeeds"))?;
            let Some((_, next)) = expansion.successors.into_iter().find(|(enabled, next)| {
                enabled == transition
                    && systems
                        .concrete
                        .state_key(
                            next,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .is_ok_and(|(_, key)| key == step.concrete_post)
            }) else {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            };
            concrete = next;
        } else if systems
            .concrete
            .state_key(
                &concrete,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_or(true, |(_, key)| key != step.concrete_post)
        {
            return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                disagreement(Category::Success),
            ));
        }

        if let Some(identity) = &step.protocol {
            let expansion = protocol
                .successors(&candidate)
                .map_err(|_| fault("assumption-replay-protocol-expansion-succeeds"))?;
            let Some((_, next)) = expansion.successors.into_iter().find(|(transition, next)| {
                protocol
                    .transition_key(transition)
                    .is_ok_and(|key| key == *identity)
                    && protocol
                        .state_key(next)
                        .is_ok_and(|(key, _)| key == step.protocol_post)
            }) else {
                return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                    disagreement(Category::Success),
                ));
            };
            candidate = next;
        } else if protocol
            .state_key(&candidate)
            .map_or(true, |(key, _)| key != step.protocol_post)
        {
            return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                disagreement(Category::Success),
            ));
        }
        let protocol_transition = step.protocol.as_ref().and_then(|identity| {
            // The transition has already been selected by identity above.
            protocol_states
                .last()
                .and_then(|before| protocol.successors(before).ok())
                .and_then(|expansion| {
                    expansion
                        .successors
                        .into_iter()
                        .find_map(|(transition, next)| {
                            (protocol.transition_key(&transition).ok().as_ref() == Some(identity)
                                && protocol
                                    .state_key(&next)
                                    .is_ok_and(|(key, _)| key == step.protocol_post))
                            .then_some(transition)
                        })
                })
        });
        if step.protocol.is_some() && protocol_transition.is_none() {
            return Ok(ProtocolAssumptionReplaySettlement::Inconclusive(
                disagreement(Category::Success),
            ));
        }
        paired_transitions.push((concrete_transition, protocol_transition));
        concrete_states.push(concrete.clone());
        protocol_states.push(candidate.clone());
        paired_keys.push((
            systems
                .concrete
                .state_key(
                    &concrete,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .map_err(|_| fault("assumption-replay-concrete-state-has-a-key"))?
                .1,
            protocol
                .state_key(&candidate)
                .map_err(|_| fault("assumption-replay-protocol-state-has-a-key"))?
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
                let expansion = protocol.successors(&candidate).map_err(|_| {
                    fault("assumption-replay-protocol-undetermined-expansion-succeeds")
                })?;
                expansion.findings.iter().any(|finding| {
                    matches!(finding, ModelFinding::ContractUndetermined { transition, clause, .. }
                        if expected == format!("{clause}:{}", transition.operation()))
                })
            } else {
                let expansion = systems
                    .concrete
                    .successors(&concrete)
                    .map_err(|_| fault("assumption-replay-undetermined-expansion-succeeds"))?;
                expansion.findings.iter().any(|finding| {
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

fn assumption_sources_match(
    refinement: &dyn RefinementRead,
    protocol: &crate::refinement::AbstractProtocolSystem<'_>,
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
                    && protocol
                        .environment_fairness()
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
                    && protocol
                        .assumption_fairness()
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
    Limit(ReachedLimit),
    /// The run was cancelled; it decides nothing.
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
    protocol: &crate::refinement::AbstractProtocolSystem<'_>,
    concrete: &fsl_eval::simulation::model::ModelSimState,
    target: &[u8],
) -> Result<Option<InitialClosure>, InitialClosureStop> {
    use std::collections::{BTreeSet, VecDeque};

    let history = initial_history(refinement, &systems.concrete, concrete.state());
    let Ok(mapped) = map_state(
        refinement,
        &systems.concrete,
        &systems.abstract_system,
        concrete.state(),
        &history,
    ) else {
        return Ok(None);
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
        .state_key_of(&visible)
        .map_err(|_| fault("assumption-replay-mapped-initial-has-a-key"))?;
    let internal: BTreeSet<_> = refinement.abstract_internal_names().collect();
    let mut queue = VecDeque::new();
    let mut seen = BTreeSet::new();
    for root in protocol.initial() {
        let root = root.map_err(|error| refused(ModelTraceRefusal::Protocol(error)))?;
        let Some(model) = protocol.model_state(&root) else {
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
        let Ok((key, _)) = systems.abstract_system.state_key_of(&root_visible) else {
            continue;
        };
        if key != mapped_key {
            continue;
        }
        let Ok((protocol_key, _)) = protocol.state_key(&root) else {
            continue;
        };
        let root_bytes = crate::refinement::closure_path_node_bytes(&protocol_key);
        if !seen.insert(protocol_key) {
            continue;
        }
        // A queued root holds a clone of its state, as a stored path node.
        protocol.charge_replay(0, root_bytes)?;
        queue.push_back((root.clone(), root, Vec::new()));
    }
    let mut expanded = 0_u64;
    while let Some((root, state, path)) = queue.pop_front() {
        let (key, _) = protocol
            .state_key(&state)
            .map_err(|_| fault("assumption-replay-protocol-state-has-a-key"))?;
        if key == target {
            return Ok(Some((root, path)));
        }
        let expansion = protocol
            .successors(&state)
            .map_err(|_| fault("assumption-replay-protocol-initial-expands"))?;
        // Every successor the expansion yields is a transition expanded.
        protocol.charge_replay(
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
            let (next_key, _) = protocol
                .state_key(&next)
                .map_err(|_| fault("assumption-replay-protocol-state-has-a-key"))?;
            let node_bytes = crate::refinement::closure_path_node_bytes(&next_key);
            if !seen.insert(next_key) {
                continue;
            }
            expanded = expanded.saturating_add(1);
            if expanded > protocol.model().max_candidates() {
                return Ok(None);
            }
            // The queued entry stores a clone of the whole path to `next`:
            // one path node per step, by the one formula of the step check.
            let stored = node_bytes.saturating_mul(
                u64::try_from(path.len())
                    .unwrap_or(u64::MAX)
                    .saturating_add(1),
            );
            protocol.charge_replay(0, stored)?;
            let mut next_path = path.clone();
            next_path.push((transition, next.clone()));
            queue.push_back((root.clone(), next, next_path));
        }
    }
    Ok(None)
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
    concrete_states: &'a [fsl_eval::simulation::model::ModelSimState],
    protocol_states: &'a [crate::refinement::ProtocolCandidate],
    transitions: &'a [PairedTransition],
    loop_entry: usize,
    loop_end: usize,
}

#[implements("FR-145-AC-7")]
fn assumption_lasso_matches(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    protocol: &crate::refinement::AbstractProtocolSystem<'_>,
    lasso: AssumptionLasso<'_>,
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
                    let Some(state) = concrete_states.get(index) else {
                        return Ok(false);
                    };
                    let expansion = systems
                        .concrete
                        .successors(state)
                        .map_err(|_| fault("assumption-replay-concrete-lasso-expands"))?;
                    enabled.push(expansion.successors.iter().any(|(transition, _)| {
                        transition.operation() == text
                            && (identity.granularity
                                == filament_semantic_value::fairness::FairnessGranularity::Whole
                                || matches!(identity.selected,
                                    Some(crate::refinement::AssumptionSelectedMember::Model(ref selected))
                                        if selected == transition))
                    }));
                    taken |= transitions.get(index).is_some_and(|(edge, _)| {
                        edge.as_ref().is_some_and(|transition| {
                            transition.operation() == text
                                && (identity.granularity
                                    == filament_semantic_value::fairness::FairnessGranularity::Whole
                                    || matches!(identity.selected,
                                        Some(crate::refinement::AssumptionSelectedMember::Model(ref selected))
                                            if selected == transition))
                        })
                    });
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
                if !protocol
                    .assumption_fairness()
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
                    let expansion = protocol
                        .successors(state)
                        .map_err(|_| fault("assumption-replay-protocol-lasso-expands"))?;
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
    Stopped(ReachedLimit),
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
/// end of its loop from its entry, a lasso is unfair under `F_C`, or an
/// internal fault occurs.
#[implements("FR-1051-AC-4", "FR-145-AC-1", "FR-255-AC-28", "FR-255-AC-30")]
pub fn replay_refinement_trace(
    request: &RefinementReplayRequest<'_, '_>,
    payload: &TemporalCounterexample,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    replay_refinement_trace_accounted(request, payload).map(|(settled, _)| settled)
}

/// The refinement replay verdict and, when a protocol subject was opened,
/// its actual transition ceiling and expanded count before it is dropped.
/// An initial-admission stop before the protocol exists has no snapshot.
///
/// # Errors
/// Preserves the ordinary entry's typed admission and replay refusals.
#[implements("FR-145-AC-6", "FR-255-AC-30", "FR-255-AC-47")]
pub fn replay_refinement_trace_accounted(
    request: &RefinementReplayRequest<'_, '_>,
    payload: &TemporalCounterexample,
) -> Result<(RefinementTraceSettlement, Option<(u64, u64)>), ReplayRefusal> {
    with_replay_systems_accounted(
        request,
        RefinementTraceSettlement::Stopped,
        |refinement, systems| refinement_trace_on(refinement, systems, payload, request.cancel),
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
) -> Result<ProtocolAssumptionReplaySettlement, ReplayRefusal> {
    with_replay_systems(
        request,
        ProtocolAssumptionReplaySettlement::Stopped,
        |refinement, systems| protocol_assumption_witness_on(refinement, systems, witness),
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
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    with_replay_systems(
        request,
        RefinementTraceSettlement::Stopped,
        |refinement, systems| {
            timed_refinement_trace_on(
                refinement,
                systems,
                payload,
                &request.limits.limits,
                request.cancel,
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
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    with_replay_systems(
        request,
        RefinementTraceSettlement::Stopped,
        |refinement, systems| {
            free_delay_refinement_trace_on(
                refinement,
                systems,
                payload,
                &request.limits.limits,
                request.cancel,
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
    payload: &TemporalCounterexample,
    cancel: &filament_exact::Cancel,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    let Some(recorded) = payload.refinement.as_ref() else {
        return Err(refused(ModelTraceRefusal::NoRefinementFailure));
    };
    // A refinement item never selects `stutter_closure`.
    super::replay::refuse_closure_alphabet(payload)?;
    let Some(positions) = reexecute(&systems.concrete, payload)? else {
        return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
    };
    if let Some(lasso) = payload.lasso.as_ref() {
        close_loop(&systems.concrete, &positions, lasso.clone())?;
    }
    settle_positions(
        refinement, systems, payload, recorded, &positions, true, cancel,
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
    exploration: &Limits,
    cancel: &filament_exact::Cancel,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    let model = refinement
        .required_concrete_timed_model(systems.concrete.input())
        .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))?;
    let timed = TimedSystem::in_package(
        &systems.concrete,
        model.model(),
        model.model_node().package(),
    )
    .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))?;
    replay_refinement_trace_with_time_source(
        refinement,
        systems,
        payload,
        exploration,
        &timed,
        cancel,
    )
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
    exploration: &Limits,
    cancel: &filament_exact::Cancel,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    let timed = TimedSystem::free_delay(
        &systems.concrete,
        fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
    )
    .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))?;
    replay_refinement_trace_with_time_source(
        refinement,
        systems,
        payload,
        exploration,
        &timed,
        cancel,
    )
}

#[implements("FR-145-AC-9", "FR-237-AC-17")]
fn replay_refinement_trace_with_time_source(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample,
    exploration: &Limits,
    timed: &TimedSystem<'_, '_>,
    cancel: &filament_exact::Cancel,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    super::replay::poll_cancel(cancel)?;
    let Some(recorded) = payload.refinement.as_ref() else {
        return Err(refused(ModelTraceRefusal::NoRefinementFailure));
    };
    super::replay::refuse_closure_alphabet(payload)?;
    let Some((positions, states)) = timed_prefix(timed, payload)? else {
        return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
    };
    if let Some((failure, mapped)) =
        replay_abstract_timed_failure(refinement, systems, payload, &positions, timed)?
    {
        if &failure != recorded {
            return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
                Category::Success,
            )));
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
        return Ok(match explore(timed, post, exploration, cancel) {
            Err(crate::timed::explore::ExploreStop::Cancelled(cause)) => {
                return Err(ReplayRefusal::Cancelled(cause))
            }
            Ok(Closure::Divergent) => RefinementTraceSettlement::Reproduced { failure, mapped },
            _ => RefinementTraceSettlement::Inconclusive(disagreement(Category::Success)),
        });
    }
    let settlement = settle_positions(
        refinement, systems, payload, recorded, &positions, false, cancel,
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
    Ok(match explore(timed, point, exploration, cancel) {
        Err(crate::timed::explore::ExploreStop::Cancelled(cause)) => {
            return Err(ReplayRefusal::Cancelled(cause))
        }
        Ok(Closure::Divergent) => settlement,
        Ok(Closure::Locked) => {
            RefinementTraceSettlement::Inconclusive(disagreement(Category::Success))
        }
        Ok(Closure::Stopped { states, .. }) => RefinementTraceSettlement::Stopped(if states {
            ReachedLimit {
                limit: ModelCheckLimit::MaxStates,
                value: widen(exploration.max_states),
            }
        } else {
            ReachedLimit {
                limit: ModelCheckLimit::MaxTransitions,
                value: widen(exploration.max_transitions),
            }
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
) -> Result<InvariantReading, ReplayRefusal> {
    let mut failing = 0_usize;
    for candidate in candidates {
        let state = systems
            .abstract_system
            .pre_state(candidate.clone(), systems.abstract_system.declared_anchor());
        if timed
            .invariants(&state)
            .map_err(|_| fault("timed-abstract-invariant"))?
            .iter()
            .any(|constraint| !constraint.holds(clocks))
        {
            failing += 1;
        }
    }
    Ok(InvariantReading::of(failing, candidates.len()))
}

/// Replay FR-900's derived abstract clocks along the mapped discrete path.
fn replay_abstract_timed_failure(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample,
    positions: &[Position],
    concrete_timed: &TimedSystem<'_, '_>,
) -> Result<Option<(RefinementFailure, Vec<ModelState>)>, ReplayRefusal> {
    let Some(timed_model) = refinement.abstract_timed_model(systems.abstract_system.input()) else {
        return Ok(None);
    };
    let timed = TimedSystem::in_package(
        &systems.abstract_system,
        timed_model.model(),
        timed_model.model_node().package(),
    )
    .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))?;
    let zero = filament_exact::Rational::from_integer(filament_exact::Integer::zero());
    let mut clocks = ClockValuation::new(vec![zero; timed.places().len()]);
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
        ) {
            StepVerdict::Passes { post, .. } => *post,
            _ => return Ok(None),
        },
    };
    mapped.extend(prior.abstract_states.first().cloned());
    match invariant_reading(systems, &timed, &prior.abstract_states, &clocks)? {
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
        clocks = clocks.delayed(delay);
        match invariant_reading(systems, &timed, &prior.abstract_states, &clocks)? {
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
                for abstract_step in timed
                    .guarded_steps(&state)
                    .map_err(|_| fault("timed-abstract-guard"))?
                {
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
            if !selected
                .parts()
                .iter()
                .any(|part| part.iter().all(|constraint| constraint.holds(&clocks)))
            {
                return Ok(Some((
                    RefinementFailure::AbstractClockGuard {
                        position: u64::try_from(index + 1).unwrap_or(u64::MAX),
                        operation: selected.operation().to_owned(),
                    },
                    mapped,
                )));
            }
            clocks = selected.reset(&clocks);
        } else if let Taken::CandidateSteps(steps) = *taken {
            // Each row's step is the one of the candidate it starts from; the
            // rows must agree on guard, carries and resets, and a mix of
            // stutter and step settles nothing from the guard.
            match row_clock_step(
                &systems.abstract_system,
                &timed,
                &prior.abstract_states,
                &steps,
            ) {
                Ok(RowClockStep::Stutter) => {}
                Ok(RowClockStep::Agreed(selected)) => {
                    if !selected
                        .parts()
                        .iter()
                        .any(|part| part.iter().all(|constraint| constraint.holds(&clocks)))
                    {
                        return Ok(Some((
                            RefinementFailure::AbstractClockGuard {
                                position: u64::try_from(index + 1).unwrap_or(u64::MAX),
                                operation: selected.operation().to_owned(),
                            },
                            mapped,
                        )));
                    }
                    clocks = selected.reset(&clocks);
                }
                Ok(RowClockStep::Disagree) => return Ok(None),
                Err(_) => return Err(fault("timed-abstract-guard")),
            }
        }
        prior = *post;
        mapped.extend(prior.abstract_states.first().cloned());
        match invariant_reading(systems, &timed, &prior.abstract_states, &clocks)? {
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
fn settle_positions(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample,
    recorded: &RefinementFailure,
    positions: &[Position],
    merge_candidate_states: bool,
    cancel: &filament_exact::Cancel,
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
                ),
            },
        };
        match verdict {
            StepVerdict::Passes { post, taken } => {
                mapped.extend(post.abstract_states.first().cloned());
                trail.push(post.as_ref().clone());
                if index > 0 {
                    taken_by.push(*taken);
                }
                previous = Some(post.as_ref().clone());
                if let Some(protocol) = systems.abstract_protocol.as_ref() {
                    let state_edges = match protocol_relation_edges(
                        refinement,
                        systems,
                        &post,
                        &position.state,
                        u64::try_from(index).unwrap_or(u64::MAX),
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
                            match stop_verdict(protocol.model(), stop) {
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
                    (Some(pre), Some(taken)) if index > 0 => step_history(
                        refinement,
                        &systems.concrete,
                        &pre.history,
                        &pre.concrete,
                        &taken.transition,
                        &position.state,
                    )
                    .ok(),
                    _ => Some(initial_history(
                        refinement,
                        &systems.concrete,
                        position.state.state(),
                    )),
                };
                mapped.extend(history.and_then(|history| {
                    map_state(
                        refinement,
                        &systems.concrete,
                        &systems.abstract_system,
                        position.state.state(),
                        &history,
                    )
                    .ok()
                    .map(|state| state.visible)
                }));
                break;
            }
            StepVerdict::Undefined(evaluation) => {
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
    if matches!(found, Found::Nothing)
        && matches!(
            &payload.kind,
            CounterexampleKind::UndefinedEvaluation(claimed)
                if matches!(claimed.site.locus, UndefinedLocus::Contract(_))
        )
    {
        if let Some(last) = positions.last() {
            match systems.concrete.successors(&last.state) {
                Ok(expansion) => {
                    if let Some(contract) = expansion
                        .findings
                        .iter()
                        .find_map(ModelFinding::undefined_contract)
                    {
                        let Ok((bytes, _)) = systems.concrete.state_key(
                            &last.state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        ) else {
                            return Err(fault("concrete-state-encodes"));
                        };
                        found = Found::Undefined(Box::new(UndefinedEvaluation::of_contract(
                            u64::try_from(positions.len().saturating_sub(1)).unwrap_or(u64::MAX),
                            fsl_eval::simulation::StateKey::from_canonical_bytes(bytes),
                            contract,
                        )));
                    }
                }
                Err(stop) => match stop_verdict(&systems.concrete, stop) {
                    StepVerdict::NativeConstruction(stop) => return Err(native_construction(stop)),
                    StepVerdict::Stopped(reached) => found = Found::Stopped(reached),
                    StepVerdict::Undetermined(_) => found = Found::Undetermined,
                    _ => return Err(fault("concrete-contract-expansion")),
                },
            }
        }
    }
    if let Some(lasso) = payload.lasso.as_ref() {
        if let Some(RefinementFailure::Divergence {
            protocol_class: Some(class),
            ..
        }) = payload.refinement.as_ref()
        {
            return replay_protocol_divergence(
                refinement,
                systems,
                payload,
                lasso.clone(),
                positions,
                mapped,
                class,
            );
        }
        let walk = Walk {
            positions,
            trail,
            taken_by,
            mapped,
        };
        return replay_lasso(
            refinement,
            systems,
            payload,
            lasso.clone(),
            walk,
            found,
            merge_candidate_states,
            cancel,
        );
    }
    Ok(match found {
        Found::Failed(failure)
            if payload.kind == CounterexampleKind::Formula && *recorded == failure =>
        {
            RefinementTraceSettlement::Reproduced { failure, mapped }
        }
        Found::Failed(_) => {
            RefinementTraceSettlement::Inconclusive(disagreement(Category::Violation))
        }
        Found::Undefined(evaluation) => match (&payload.kind, &evaluation.site.locus) {
            (CounterexampleKind::UndefinedEvaluation(claimed), UndefinedLocus::Mapping(site))
                if claimed == evaluation.as_ref()
                    && *recorded
                        == (RefinementFailure::Undefined {
                            position: evaluation.site.position,
                            row: site.row.clone(),
                        }) =>
            {
                RefinementTraceSettlement::Reproduced {
                    failure: recorded.clone(),
                    mapped,
                }
            }
            (
                CounterexampleKind::UndefinedEvaluation(claimed),
                UndefinedLocus::Contract(clause),
            ) if claimed == evaluation.as_ref()
                && *recorded
                    == (RefinementFailure::UndefinedContract {
                        position: evaluation.site.position,
                        clause: clause.clone(),
                    }) =>
            {
                RefinementTraceSettlement::Reproduced {
                    failure: recorded.clone(),
                    mapped,
                }
            }
            _ => RefinementTraceSettlement::Inconclusive(disagreement(Category::Violation)),
        },
        Found::Undetermined => RefinementTraceSettlement::Inconclusive(no_value_cause()),
        Found::Stopped(reached) => RefinementTraceSettlement::Stopped(reached),
        Found::Nothing => RefinementTraceSettlement::Inconclusive(disagreement(Category::Success)),
    })
}

/// Recompute the outgoing edges needed by FR-148's state-level relation at
/// one replay position. The product checker only runs these relations after
/// every outgoing step rule has passed, so replay applies the same ordering.
fn protocol_relation_edges(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    position: &RefinementPosition,
    concrete_state: &fsl_eval::simulation::model::ModelSimState,
    position_index: u64,
) -> Result<Result<Vec<CertifiedEdge>, Found>, ReplayRefusal> {
    let Some(protocol) = systems.abstract_protocol.as_ref() else {
        return Ok(Ok(Vec::new()));
    };
    let expansion = match systems.concrete.successors(concrete_state) {
        Ok(expansion) => expansion,
        Err(stop) => {
            return Ok(match stop_verdict(&systems.concrete, stop) {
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
        .any(|finding| matches!(finding, ModelFinding::ContractUndetermined { .. }))
    {
        return Ok(Err(Found::Undetermined));
    }
    let mut edges = Vec::with_capacity(expansion.successors.len().max(1));
    for (transition, post) in expansion.successors {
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
        )
        .verdict;
        match verdict {
            StepVerdict::Passes { taken, .. } => edges.push(CertifiedEdge {
                transition: Some(transition),
                post: 0,
                taken: *taken,
            }),
            StepVerdict::Fails(failure) => return Ok(Err(Found::Failed(*failure))),
            StepVerdict::Undefined(evaluation) => {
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
    /// The concrete positions, re-executed.
    positions: &'p [Position],
    /// The refinement position at each concrete position.
    trail: Vec<RefinementPosition>,
    /// The abstract steps the step leaving each position took.
    taken_by: Vec<Taken>,
    /// The abstract state each position maps to, as far as the checks ran.
    mapped: Vec<ModelState>,
}

/// The settlement of a lasso whose prefix and loop `check_step` has run along:
/// `found` is what the checks found, `walk` what they recomputed.
#[implements("FR-145-AC-2")]
#[implements("FR-145-AC-9")]
fn replay_lasso(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample,
    lasso: Lasso,
    mut walk: Walk<'_>,
    found: Found,
    merge_candidate_states: bool,
    cancel: &filament_exact::Cancel,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    match found {
        Found::Nothing => {}
        Found::Failed(_) | Found::Undefined(_) => {
            return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
                Category::Violation,
            )));
        }
        Found::Undetermined => {
            return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
        }
        Found::Stopped(reached) => return Ok(RefinementTraceSettlement::Stopped(reached)),
    }
    let (Some(RefinementFailure::Divergence {
        constraint: Some(constraint),
        protocol_class: None,
    })
    | Some(RefinementFailure::AbstractUnfair { constraint })
    | Some(RefinementFailure::HiddenUnfair { constraint })) = payload.refinement.as_ref()
    else {
        return Err(refused(ModelTraceRefusal::NoRefinementFailure));
    };
    let steps = walk.positions.len() - 1;
    // The terminal stutter step is one more step of the product.
    if lasso.terminal_stutter {
        let (Some(last), Some(position)) = (walk.trail.last(), walk.positions.last()) else {
            return Err(fault("a-lasso-has-a-position"));
        };
        let check = if merge_candidate_states {
            check_step_for_model
        } else {
            check_step
        };
        let verdict = check(
            refinement,
            &systems.concrete,
            &systems.abstract_system,
            last,
            &ConcreteStep {
                position: u64::try_from(steps + 1).unwrap_or(u64::MAX),
                transition: None,
                post: &position.state,
            },
        )
        .verdict;
        match verdict {
            StepVerdict::Passes { post, taken } => {
                walk.trail.push(*post);
                walk.taken_by.push(*taken);
            }
            StepVerdict::NativeConstruction(stop) => return Err(native_construction(stop)),
            StepVerdict::Stopped(reached) => {
                return Ok(RefinementTraceSettlement::Stopped(reached));
            }
            StepVerdict::Fault(_) => return Err(fault("refinement-step")),
            StepVerdict::Fails(_)
            | StepVerdict::Undefined(_)
            | StepVerdict::Undetermined(_)
            | StepVerdict::ProtocolContractUndetermined { .. } => {
                return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
                    Category::Violation,
                )));
            }
        }
    }
    let (Some(entry), Some(end)) = (walk.trail.get(lasso.entry), walk.trail.last()) else {
        return Err(fault("a-lasso-has-an-entry-and-an-end"));
    };
    if !same_product_state(systems, entry, end)? {
        return Err(refused(ModelTraceRefusal::LoopDrifts {
            entry: lasso.entry,
        }));
    }
    let Some(loop_states) =
        loop_states_of(&systems.concrete, payload, walk.positions, lasso.clone())?
    else {
        return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
    };
    if let Some(constraint) = unfair_constraint(
        &systems.concrete,
        &loop_states,
        lasso.clone(),
        &refinement
            .concrete_operation_fairness()
            .cloned()
            .collect::<Vec<_>>(),
    )? {
        return Err(ReplayRefusal::UnfairLasso { constraint });
    }
    let Some(index) = refinement
        .abstract_operation_fairness()
        .position(|abstract_constraint| abstract_constraint == constraint)
    else {
        return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
            Category::Success,
        )));
    };
    // The loop's states are the positions from its entry; a terminal stutter
    // loop is the one state it stands at.
    let from = lasso.entry;
    let (Some(loop_trail), Some(loop_taken)) = (walk.trail.get(from..), walk.taken_by.get(from..))
    else {
        return Err(fault("a-lasso-loop-is-in-the-trail"));
    };
    let loop_trail = &loop_trail[..loop_taken.len()];
    let abstract_fairness: Vec<_> = refinement.abstract_operation_fairness().cloned().collect();
    // A timed abstract subject enables its classes over the instants of the
    // loop, not at its positions alone (FR-899 "Timed subjects").
    let segments =
        match timed_loop_segments(refinement, systems, payload, &lasso, loop_trail, loop_taken)? {
            TimedLoop::Untimed => None,
            TimedLoop::Segments(segments) => Some(segments),
            TimedLoop::Unreadable => {
                return Ok(RefinementTraceSettlement::Inconclusive(no_value_cause()));
            }
        };
    let violated = if matches!(
        payload.refinement.as_ref(),
        Some(RefinementFailure::HiddenUnfair { .. })
    ) {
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
                match protocol_hidden_graph(protocol, loop_trail, loop_taken)? {
                    ProtocolHiddenGraph::Built(positions, rows) => (positions, rows),
                    ProtocolHiddenGraph::Settled(settlement) => return Ok(settlement),
                }
            } else {
                let mut positions = Vec::with_capacity(loop_trail.len());
                for position in loop_trail {
                    let mut candidates = Vec::with_capacity(position.abstract_states.len());
                    for (ordinal, candidate) in position.abstract_states.iter().enumerate() {
                        let (key, _) = systems
                            .abstract_system
                            .state_key_of(candidate)
                            .map_err(|_| fault("hidden-liveness-candidate-has-a-state-key"))?;
                        let expansion = match systems.abstract_system.expand_state(candidate) {
                            Ok(expansion) => expansion,
                            Err(stop) => match stop_verdict(&systems.abstract_system, stop) {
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
                        candidates.push((ordinal, key, transitions));
                    }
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
            )?;
            candidate_lasso_has_fair_run(
                &candidate_positions,
                &candidate_steps,
                &constraints,
                cancel,
            )
            .map_err(|error| match error {
                crate::refinement::CandidateLivenessError::Fairness(
                    fsl_eval::fairness::FairnessError::Cancelled,
                ) => cancel
                    .tripped()
                    .map(ReplayRefusal::Cancelled)
                    .unwrap_or_else(|| {
                        fault("a-cancelled-candidate-filter-has-its-original-cause")
                    }),
                _ => fault("candidate-lasso-check-replays"),
            })
        };
        // FR-899's naming rule: the first constraint every candidate cycle
        // violates on its own; when each is satisfiable alone, the least
        // prefix no candidate cycle satisfies jointly.
        let mut alone = Vec::with_capacity(abstract_fairness.len());
        for constraint in 0..abstract_fairness.len() {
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
        if named < index {
            return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
                Category::Success,
            )));
        }
        named == index
    } else {
        let mut enabled = Vec::with_capacity(loop_trail.len());
        for position in loop_trail {
            match abstract_enabled(systems, position)? {
                Enabledness::Enabled(here) if segments.is_none() => enabled.push(here),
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
                Taken::Abstract(transitions) => identities.extend(transitions.iter().cloned()),
                Taken::CandidateSteps(steps) => {
                    identities.extend(steps.iter().filter_map(|step| step.transition.clone()))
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
        classes.iter().any(|class| {
            if class.constraint() != index
                || loop_taken.iter().any(|taken| class.is_taken_by(taken))
            {
                return false;
            }
            let Some(constraint) = abstract_fairness.get(index) else {
                return false;
            };
            match constraint.kind() {
                FairnessKind::Weak => enabled.iter().all(|here| class.is_enabled_in(here)),
                FairnessKind::Strong => enabled.iter().any(|here| class.is_enabled_in(here)),
            }
        })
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
    Ok(match (payload.refinement.as_ref(), violated, divergent) {
        (Some(RefinementFailure::Divergence { .. }), true, true)
            if constraint.kind() == FairnessKind::Weak =>
        {
            RefinementTraceSettlement::Reproduced {
                failure: payload
                    .refinement
                    .clone()
                    .ok_or_else(|| fault("a-lasso-names-a-failure"))?,
                mapped: walk.mapped,
            }
        }
        (Some(RefinementFailure::HiddenUnfair { .. }), true, _) => {
            RefinementTraceSettlement::Reproduced {
                failure: payload
                    .refinement
                    .clone()
                    .ok_or_else(|| fault("a-lasso-names-a-failure"))?,
                mapped: walk.mapped,
            }
        }
        (Some(RefinementFailure::AbstractUnfair { .. }), true, unfair_loop)
            if !unfair_loop || constraint.kind() == FairnessKind::Strong =>
        {
            RefinementTraceSettlement::Reproduced {
                failure: payload
                    .refinement
                    .clone()
                    .ok_or_else(|| fault("a-lasso-names-a-failure"))?,
                mapped: walk.mapped,
            }
        }
        (_, true, _) => RefinementTraceSettlement::Inconclusive(disagreement(Category::Violation)),
        (_, false, _) => RefinementTraceSettlement::Inconclusive(disagreement(Category::Success)),
    })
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
fn timed_loop_segments(
    refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample,
    lasso: &Lasso,
    loop_trail: &[RefinementPosition],
    loop_taken: &[Taken],
) -> Result<TimedLoop, ReplayRefusal> {
    let Some(timed_model) = refinement.abstract_timed_model(systems.abstract_system.input()) else {
        return Ok(TimedLoop::Untimed);
    };
    let timed = TimedSystem::in_package(
        &systems.abstract_system,
        timed_model.model(),
        timed_model.model_node().package(),
    )
    .map_err(|refusal| refused(ModelTraceRefusal::TimedSubject(refusal)))?;
    // A terminal stutter waits forever; a loop of steps waits each delay.
    let delays: Vec<Option<filament_exact::Rational>> = if lasso.terminal_stutter {
        vec![None; loop_taken.len()]
    } else {
        let mut delays = Vec::with_capacity(loop_taken.len());
        for step in payload.prefix.iter().skip(lasso.entry) {
            let Some(delay) = step.delay.clone() else {
                return Ok(TimedLoop::Unreadable);
            };
            delays.push(Some(delay));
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
    ) {
        Ok(Some(segments)) => Ok(TimedLoop::Segments(segments)),
        Ok(None) => Ok(TimedLoop::Unreadable),
        Err(label) => Err(fault(label)),
    }
}

/// Replay FR-148's fairness-independent observable divergence check over the
/// same protocol candidate sets and the concrete lasso.
fn replay_protocol_divergence(
    _refinement: &dyn RefinementRead,
    systems: &RefinementSystems<'_>,
    payload: &TemporalCounterexample,
    lasso: Lasso,
    positions: &[Position],
    mapped: Vec<ModelState>,
    class: &str,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    close_loop(&systems.concrete, positions, lasso.clone())?;
    let (
        Some(protocol),
        Some(RefinementFailure::Divergence {
            protocol_class: Some(_),
            ..
        }),
    ) = (
        systems.abstract_protocol.as_ref(),
        payload.refinement.as_ref(),
    )
    else {
        return Err(fault("a-protocol-divergence-has-an-admitted-protocol"));
    };
    let start = lasso.entry;
    let end = positions.len();
    if start >= end {
        return Err(fault("a-protocol-divergence-loop-has-a-step"));
    }
    let loop_taken = payload
        .prefix
        .get(start..)
        .ok_or_else(|| fault("a-lasso-loop-is-in-the-prefix"))?;
    let terminal = usize::from(lasso.terminal_stutter);
    if loop_taken.len().saturating_add(terminal)
        != end.saturating_sub(start + 1).saturating_add(terminal)
    {
        return Err(fault("a-protocol-divergence-loop-aligns-with-positions"));
    }
    // Replay has already recomputed every protocol candidate in `trail`.
    // Reconstruct them once more from the concrete prefix for explicit class
    // enabledness and require the loop to contain only internal stutters.
    let mut trail = Vec::new();
    let mut previous: Option<RefinementPosition> = None;
    let mut taken_by = Vec::new();
    for (index, position) in positions.iter().enumerate() {
        let checked = if let Some(pre) = &previous {
            let Some(step) = payload.prefix.get(index - 1) else {
                return Err(fault("a-protocol-divergence-position-has-a-step"));
            };
            check_protocol_step(
                _refinement,
                &systems.concrete,
                &systems.abstract_system,
                protocol,
                pre,
                &ConcreteStep {
                    position: u64::try_from(index).unwrap_or(u64::MAX),
                    transition: Some(&step.transition),
                    post: &position.state,
                },
            )
        } else {
            check_protocol_initial(
                _refinement,
                &systems.concrete,
                &systems.abstract_system,
                protocol,
                payload.initial_state,
                position.state.state(),
            )
            .map_err(|error| refused(ModelTraceRefusal::Protocol(error)))?
        };
        match checked.verdict {
            StepVerdict::Passes { post, taken } => {
                previous = Some(post.as_ref().clone());
                trail.push(*post);
                if index > 0 {
                    taken_by.push(*taken);
                }
            }
            StepVerdict::NativeConstruction(stop) => return Err(native_construction(stop)),
            StepVerdict::Stopped(reached) => {
                return Ok(RefinementTraceSettlement::Stopped(reached));
            }
            StepVerdict::Fails(_)
            | StepVerdict::Undefined(_)
            | StepVerdict::Undetermined(_)
            | StepVerdict::ProtocolContractUndetermined { .. } => {
                return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
                    Category::Violation,
                )));
            }
            StepVerdict::Fault(_) => return Err(fault("protocol-divergence-replay-step")),
        }
    }
    if lasso.terminal_stutter {
        let (Some(pre), Some(position)) = (trail.last(), positions.last()) else {
            return Err(fault("a-terminal-stutter-has-a-position"));
        };
        let checked = check_protocol_step(
            _refinement,
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            pre,
            &ConcreteStep {
                position: u64::try_from(positions.len()).unwrap_or(u64::MAX),
                transition: None,
                post: &position.state,
            },
        );
        match checked.verdict {
            StepVerdict::Passes { post, taken } => {
                trail.push(*post);
                taken_by.push(*taken);
            }
            StepVerdict::NativeConstruction(stop) => return Err(native_construction(stop)),
            StepVerdict::Stopped(reached) => {
                return Ok(RefinementTraceSettlement::Stopped(reached));
            }
            StepVerdict::Fault(_) => return Err(fault("protocol-terminal-stutter-replay")),
            StepVerdict::Fails(_)
            | StepVerdict::Undefined(_)
            | StepVerdict::Undetermined(_)
            | StepVerdict::ProtocolContractUndetermined { .. } => {
                return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
                    Category::Violation,
                )));
            }
        }
    }
    let loop_end = start
        .saturating_add(loop_taken.len())
        .saturating_add(terminal);
    let loop_positions = trail
        .get(start..loop_end)
        .ok_or_else(|| fault("a-protocol-divergence-loop-is-in-the-trail"))?;
    if taken_by
        .get(start..)
        .is_none_or(|steps| steps.iter().any(|taken| taken != &Taken::Stutter))
    {
        return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
            Category::Violation,
        )));
    }
    for position in loop_positions {
        for candidate in &position.abstract_protocol_states {
            let expansion = protocol
                .successors(candidate)
                .map_err(|_| fault("protocol-divergence-expansion"))?;
            if !expansion.successors.iter().any(|(transition, _)| {
                crate::refinement::protocol_transition_class(protocol, transition).as_deref()
                    == Some(class)
                    && !_refinement
                        .abstract_internal_names()
                        .any(|internal| internal == class)
            }) {
                return Ok(RefinementTraceSettlement::Inconclusive(disagreement(
                    Category::Success,
                )));
            }
        }
    }
    Ok(RefinementTraceSettlement::Reproduced {
        failure: payload
            .refinement
            .clone()
            .ok_or_else(|| fault("a-protocol-divergence-has-a-failure"))?,
        mapped,
    })
}

/// Whether two refinement positions of one concrete state are one product
/// state: equal history values and equal candidate sets.
fn same_product_state(
    systems: &RefinementSystems<'_>,
    left: &RefinementPosition,
    right: &RefinementPosition,
) -> Result<bool, ReplayRefusal> {
    let encodes = |_| fault("a-product-state-encodes");
    let candidates = |position: &RefinementPosition| {
        let mut keys = position
            .abstract_states
            .iter()
            .map(|state| {
                systems
                    .abstract_system
                    .state_key_of(state)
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
            .map(|state| protocol.state_key(state).map(|(key, _)| key))
            .collect::<Result<Vec<_>, _>>()
    };
    Ok(left.history.key(&systems.concrete).map_err(encodes)?
        == right.history.key(&systems.concrete).map_err(encodes)?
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
    Stopped(ReachedLimit),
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
    protocol: &crate::refinement::AbstractProtocolSystem<'_>,
    candidate: &crate::refinement::ProtocolCandidate,
) -> Result<Result<Vec<ModelTransition>, RefinementTraceSettlement>, ReplayRefusal> {
    let expansion = match protocol.successors(candidate) {
        Ok(expansion) => expansion,
        Err(stop) => match stop_verdict(protocol.model(), stop) {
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
        .any(|finding| matches!(finding, ModelFinding::ContractUndetermined { .. }))
    {
        return Ok(Err(RefinementTraceSettlement::Inconclusive(
            no_value_cause(),
        )));
    }
    let mut enabled: Vec<ModelTransition> = Vec::new();
    for (transition, _) in &expansion.successors {
        if let Some(application) = transition.application() {
            if !enabled.contains(application) {
                enabled.push(application.clone());
            }
        }
    }
    Ok(Ok(enabled))
}

/// Rebuild the candidate graph of a protocol subject from the recomputed
/// loop positions and the protocol steps each loop edge took (FR-899
/// "Abstract protocol subjects"): a class is enabled at a candidate when the
/// protocol has a step of it from that candidate's configuration, and a
/// trace edge runs through the configurations of its internal closure, each
/// with its own enabledness and its own taken application.
#[implements("FR-899-AC-1")]
fn protocol_hidden_graph(
    protocol: &crate::refinement::AbstractProtocolSystem<'_>,
    loop_trail: &[RefinementPosition],
    loop_taken: &[Taken],
) -> Result<ProtocolHiddenGraph, ReplayRefusal> {
    let key_of = |candidate: &crate::refinement::ProtocolCandidate| {
        protocol
            .state_key(candidate)
            .map(|(key, _)| key)
            .map_err(|_| fault("hidden-liveness-protocol-candidate-has-a-state-key"))
    };
    let mut positions = Vec::with_capacity(loop_trail.len());
    for position in loop_trail {
        let mut candidates = Vec::with_capacity(position.abstract_protocol_states.len());
        for (ordinal, candidate) in position.abstract_protocol_states.iter().enumerate() {
            let enabled = match protocol_enabled_at(protocol, candidate)? {
                Ok(enabled) => enabled,
                Err(settlement) => return Ok(ProtocolHiddenGraph::Settled(settlement)),
            };
            candidates.push((ordinal, key_of(candidate)?, enabled));
        }
        positions.push(candidates);
    }
    let mut steps = Vec::with_capacity(loop_taken.len());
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
            let pre = key_of(candidate)?;
            match taken {
                Taken::Stutter => {
                    if reaches(&pre) {
                        rows.push((pre_candidate, pre.clone(), None, pre, None, Vec::new()));
                    }
                }
                Taken::Protocol(transitions) => {
                    let expansion = protocol
                        .successors(candidate)
                        .map_err(|_| fault("hidden-liveness-protocol-candidate-expands"))?;
                    for (transition, post) in expansion.successors {
                        if !transitions.contains(&transition) {
                            continue;
                        }
                        let post = key_of(&post)?;
                        if reaches(&post) {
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
                            let enabled = match protocol_enabled_at(protocol, from)? {
                                Ok(enabled) => enabled,
                                Err(settlement) => {
                                    return Ok(ProtocolHiddenGraph::Settled(settlement));
                                }
                            };
                            hops.push((enabled, step.applied_application().cloned()));
                        }
                        rows.push((pre_candidate, pre.clone(), first, post, None, hops));
                    }
                }
                Taken::ProtocolPathRefs(paths) => {
                    for path in paths.iter().filter(|path| path.seed.start_key == pre) {
                        let post = path.endpoint_key().to_vec();
                        if !reaches(&post) {
                            continue;
                        }
                        let first = path
                            .first_transition()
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
                            let enabled = match protocol_enabled_at(protocol, candidate)? {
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
                            let enabled =
                                match protocol_enabled_at(protocol, current.candidate.as_ref())? {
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
                            hops.push((weak_enabled.clone(), None));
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
                            hops.push((weak_enabled.clone(), Some(transition)));
                        }
                        rows.push((pre_candidate, pre.clone(), first, post, None, hops));
                    }
                }
                Taken::Abstract(_) | Taken::CandidateSteps(_) | Taken::Failing => {
                    return Err(fault("a-protocol-loop-edge-takes-protocol-steps"));
                }
            }
        }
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
            FairnessGranularity::Whole => constraints.push(
                crate::certificate::fairness::enablement_constraint(constraint.kind(), covered),
            ),
            FairnessGranularity::Each => constraints.extend(covered.into_iter().map(|identity| {
                crate::certificate::fairness::enablement_constraint(constraint.kind(), [identity])
            })),
        }
    }
    Ok(constraints)
}

/// The abstract transition identities enabled from the mapped state of
/// `position` (ADR-020 CO-2).
fn abstract_enabled(
    systems: &RefinementSystems<'_>,
    position: &RefinementPosition,
) -> Result<Enabledness, ReplayRefusal> {
    let mut enabled = Vec::new();
    for candidate in &position.abstract_states {
        let expansion = match systems.abstract_system.expand_state(candidate) {
            Ok(expansion) => expansion,
            Err(stop) => {
                return match stop_verdict(&systems.abstract_system, stop) {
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
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    use super::cas_fixture::{failing_compensation, key, CAS, SPEC, UNLIMITED};
    use super::*;
    use crate::refinement::open_protocol_systems;
    use crate::{ProtocolPathNode, ProtocolPathRef, ProtocolTrace};

    #[test]
    #[trace("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    fn retained_refinement_replay_shares_only_admitted_original_inconclusive_source() {
        let original = RefinementTraceSettlement::Inconclusive(disagreement(Category::Success));
        let requested = u64::try_from(RetainedRefinementTraceSettlement::retained_bytes()).unwrap();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: requested,
        });

        let retained = RetainedRefinementTraceSettlement::try_retain(original, &mut owner)
            .expect("the request owner admits the one shared native settlement");
        assert_eq!(owner.output_bytes(), requested);
        let RefinementTraceSettlement::Inconclusive(cause) = retained.borrowed_settlement() else {
            panic!("the source remains its original inconclusive settlement")
        };
        let crate::result::DisagreementCause::Verdicts { proved, replayed } = cause else {
            panic!("retention preserves the original typed verdict disagreement")
        };
        assert_eq!(
            proved.category(),
            filament_semantic_value::catalog::Category::Violation
        );
        assert_eq!(
            replayed.category(),
            filament_semantic_value::catalog::Category::Success
        );
        let parity = retained
            .replay_parity_handle()
            .expect("the admitted inconclusive source yields its checked handle");
        assert!(std::ptr::eq(cause, parity.cause()));

        let denied_original =
            RefinementTraceSettlement::Inconclusive(disagreement(Category::Success));
        let (returned, failure) =
            RetainedRefinementTraceSettlement::try_retain(denied_original, &mut owner)
                .expect_err("the same owner rejects an unbudgeted second source");
        let RefinementTraceSettlement::Inconclusive(returned_cause) = returned else {
            panic!("denial preserves the original settlement variant")
        };
        let crate::result::DisagreementCause::Verdicts { proved, replayed } = returned_cause else {
            panic!("denial preserves the original typed verdict disagreement")
        };
        assert_eq!(
            proved.category(),
            filament_semantic_value::catalog::Category::Violation
        );
        assert_eq!(
            replayed.category(),
            filament_semantic_value::catalog::Category::Success
        );
        assert_eq!(
            failure,
            OutputAdmissionFailure::OutputBytes {
                limit: requested,
                consumed: requested,
                requested,
            }
        );
        assert_eq!(owner.output_bytes(), requested);

        let mut inline_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let reproduced = RetainedRefinementTraceSettlement::try_retain(
            RefinementTraceSettlement::Reproduced {
                failure: crate::refinement::RefinementFailure::InitialNotAbstract { initial: 0 },
                mapped: Vec::new(),
            },
            &mut inline_owner,
        )
        .expect("a reproduced result stays inline without output admission");
        assert!(matches!(
            &reproduced.storage,
            RetainedRefinementTraceStorage::Inline(RefinementTraceSettlement::Reproduced { .. })
        ));
        assert!(reproduced.replay_parity_handle().is_none());

        let inline = RetainedRefinementTraceSettlement::try_retain(
            RefinementTraceSettlement::Stopped(ReachedLimit {
                limit: ModelCheckLimit::MaxStates,
                value: 1,
            }),
            &mut inline_owner,
        )
        .expect("a stopped result stays inline without output admission");
        assert!(matches!(
            &inline.storage,
            RetainedRefinementTraceStorage::Inline(RefinementTraceSettlement::Stopped(_))
        ));
        assert!(inline.replay_parity_handle().is_none());
        assert_eq!(inline_owner.output_bytes(), 0);
    }

    /// One concrete step of [`failing_compensation`]: in the candidate graph
    /// replay rebuilds, the rows apply `add` and never `inc`, whose
    /// compensation attempt fails along them while `inc` stays enabled.
    #[trace("TC-657", "FR-212-AC-5")]
    #[test]
    fn the_replay_candidate_graph_applies_no_failed_compensation_attempt() {
        let world = failing_compensation();
        let systems = open_protocol_systems(
            world.refinement(),
            &world.concrete_request(UNLIMITED),
            world.package(),
            vec![world.abstract_initial()],
            ModelInstance {
                population: key(SPEC, "counters"),
                key: "c".to_owned(),
            },
            &[],
        )
        .expect("the compensating protocol opens");
        let protocol = systems.abstract_protocol.as_ref().expect("a protocol side");
        let state = systems
            .concrete
            .initial_states()
            .expect("the fixture native initial domain constructs")[0]
            .clone();
        let StepVerdict::Passes { post: initial, .. } = check_protocol_initial(
            world.refinement(),
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            0,
            state.state(),
        )
        .expect("initial states settle")
        .verdict
        else {
            panic!("the root maps");
        };
        let (transition, post) = systems
            .concrete
            .successors(&state)
            .expect("the concrete state expands")
            .successors
            .into_iter()
            .next()
            .expect("bump is enabled");
        let StepVerdict::Passes { post: after, taken } = check_protocol_step(
            world.refinement(),
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            &initial,
            &ConcreteStep {
                position: 1,
                transition: Some(&transition),
                post: &post,
            },
        )
        .verdict
        else {
            panic!("bump passes");
        };

        let paths = match taken.as_ref() {
            Taken::ProtocolTraces(paths) => paths.clone(),
            Taken::ProtocolPathRefs(paths) => paths.iter().map(|path| path.to_trace()).collect(),
            other => panic!("bump takes protocol traces: {other:?}"),
        };

        let ProtocolHiddenGraph::Built(_, steps) =
            protocol_hidden_graph(protocol, &[*initial, *after], &[*taken])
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
        assert!(applied.iter().any(|taken| add.covers(taken)), "{applied:?}");
        assert!(
            !applied.iter().any(|taken| inc.covers(taken)),
            "{applied:?}"
        );
        assert!(rows
            .iter()
            .any(|row| row.5.iter().any(|hop| inc.is_enabled_in(&hop.0))));
    }

    /// An `any` closure can carry its first internal edge only in the shared
    /// tail; replay must put that edge in the first-taken slot.
    #[trace("TC-2536", "FR-899-AC-1")]
    #[test]
    fn replay_keeps_the_first_internal_transition_of_an_empty_any_seed() {
        let world = failing_compensation();
        let systems = open_protocol_systems(
            world.refinement(),
            &world.concrete_request(UNLIMITED),
            world.package(),
            vec![world.abstract_initial()],
            ModelInstance {
                population: key(SPEC, "counters"),
                key: "c".to_owned(),
            },
            &[],
        )
        .expect("the compensating protocol opens");
        let protocol = systems.abstract_protocol.as_ref().expect("a protocol side");
        let state = systems
            .concrete
            .initial_states()
            .expect("the fixture native initial domain constructs")[0]
            .clone();
        let StepVerdict::Passes { post: initial, .. } = check_protocol_initial(
            world.refinement(),
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            0,
            state.state(),
        )
        .expect("initial states settle")
        .verdict
        else {
            panic!("the root maps");
        };
        let (concrete_transition, concrete_post) = systems
            .concrete
            .successors(&state)
            .expect("the concrete state expands")
            .successors
            .into_iter()
            .find(|(step, _)| {
                step.operation() == operation_identity_text(&key(CAS, "Counter/bump")).unwrap()
            })
            .expect("bump is enabled");
        let StepVerdict::Passes { post, taken } = check_protocol_step(
            world.refinement(),
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            &initial,
            &ConcreteStep {
                position: 1,
                transition: Some(&concrete_transition),
                post: &concrete_post,
            },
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
                    .is_some_and(|transition| add.covers(transition))
            })
            .expect("the concrete add has a protocol path");
        let expected_first = path.seed.transitions[0].clone();
        let expected_candidate = path.seed.candidates[0].clone();
        let expected_key = path.seed.candidate_keys[0].clone();
        assert!(add.covers(
            expected_first
                .applied_application()
                .expect("the expected path first takes add")
        ));
        assert!(!inc.covers(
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
        )
        .expect("the replay candidate graph rebuilds") else {
            panic!("the candidate graph is built");
        };
        let rows: Vec<_> = steps.iter().flatten().collect();
        assert!(
            rows.iter().any(|row| {
                row.1 == path_ref.seed.start_key
                    && row.3 == path_ref.endpoint_key()
                    && row
                        .2
                        .as_ref()
                        .is_some_and(|transition| add.covers(transition))
            }),
            "replay counts the expected add application in the first-taken slot"
        );
    }
}
