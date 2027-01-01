// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-141 (ADR-020 RS-2 to RS-6): [`check_initial`] and [`check_step`], the
//! two functions that decide a refinement's initial states and steps.
//!
//! The model checker (FR-142) and replay (FR-145) call these and no other
//! step rule, as every temporal engine answers to the trace evaluator
//! (ADR-018 SM-1). A step is decided against the abstract model with the
//! calls the abstract `ModelSystem` makes when it expands the mapped
//! pre-state, applied to the one mapped post-state.
//!
//! A refinement's history values (FR-138) ride in the position beside the
//! concrete state. When it has a hidden abstract field (AX-2) a position
//! holds the candidate set: every abstract state whose visible part is the
//! mapped one and that is consistent with the behaviour so far. A step is
//! decided against each member, over every value the hidden fields of the
//! mapped post-state may take, and the set after it is the union of the
//! accepted ones.

use super::read::vocabulary::{
    MappingExpression, MappingTarget as StepTarget, RefinementRead, StepMapping,
};
use filament_checked::key::DeclarationKey;
use filament_checked::model::refinement::CheckedStepClass;
use filament_exact::{ObjectReference, Stop, StorageBox, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    operation_identity_text, AbstractApplication, Judgement, ModelFinding, ModelSimState,
    ModelSystem, Rejection, ResolvedStep, RowReading,
};
use fsl_eval::simulation::protocol::{ProtocolRefusal, StepKind};
use fsl_eval::simulation::{ExpansionFailure, ExpansionLimit, StateKeyError};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::Setting;
use fsl_replay_base::certificate::simulation::vocabulary::ConcreteTransition;
use fsl_replay_base::certificate::simulation::vocabulary::ProtocolPathRef;
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

pub(crate) use fsl_replay_base::refinement::step::vocabulary;
pub use vocabulary::{
    ConcreteStep, ProtocolRelationError, ProtocolStateRelation, RefinementPosition,
};

use crate::refinement::failure::{
    CandidateStep, ProtocolTrace, RefinementFailure, StepRejection, StepResult, StepVerdict, Taken,
    Undetermined,
};
use crate::refinement::history::{advance, environment, has_update, initial_history};
use crate::refinement::map::{
    lift_value, map_state, object_of, reserve, EvalFailure, Lifting, MapError, MappedState,
    MappingFailure, MappingRowRef, MappingUndetermined, StepArgument,
};
use crate::refinement::protocol_system::vocabulary::AbstractProtocolSystem;
use crate::refinement::protocol_system::{
    protocol_binder_names, protocol_binder_record_json, protocol_charge_replay_transitions,
    protocol_initial, protocol_model, protocol_model_state, protocol_node_binder_types,
    protocol_replay_retained, protocol_replay_transitions, protocol_state_key, protocol_successors,
    protocol_successors_and_terminal, protocol_transition_key,
};
use crate::refinement::ProtocolCandidate;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::model_check::counterexample::{
    MappingSite, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

/// Builds a refinement-step fault.
fn refinement_step(invariant: &'static str) -> StepVerdict {
    StepVerdict::Fault(crate::fault::identity("refinement-step", invariant))
}

fn fails(failure: RefinementFailure) -> StepVerdict {
    StepVerdict::Fails(Box::new(failure))
}

fn passes(post: RefinementPosition, taken: Taken) -> StepVerdict {
    StepVerdict::Passes {
        post: Box::new(post),
        taken: Box::new(taken),
    }
}

fn undefined(evaluation: UndefinedEvaluation) -> StepVerdict {
    StepVerdict::Undefined(Box::new(evaluation))
}

/// `state` without its hidden fields: the part of an abstract state a
/// mapping gives (AX-2), which every member of a candidate set shares.
fn visible_part(refinement: &dyn RefinementRead, state: &ModelState) -> ModelState {
    let mut visible = state.clone();
    for objects in visible.populations.values_mut() {
        for object in std::sync::Arc::make_mut(objects).values_mut() {
            let object = std::sync::Arc::make_mut(object);
            let hidden = refinement
                .objects()
                .find(|row| row.abstract_type() == &object.type_identity)
                .map(|row| row.hidden())
                .unwrap_or_default();
            for field in hidden {
                object.fields.remove(field);
            }
        }
    }
    visible
}

/// `states` in state-key order, each state once.
fn sorted(
    system: &ModelSystem<'_>,
    states: impl IntoIterator<Item = ModelState>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<ModelState>, StepVerdict> {
    let mut keyed = Vec::new();
    for state in states {
        let key = key_bytes(system, &state, ctx, "abstract-state-encodes")?;
        keyed.push((key, state));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|later, earlier| later.0 == earlier.0);
    Ok(keyed.into_iter().map(|(_, state)| state).collect())
}

/// Hidden timed candidates retain one post row per path, even when several
/// paths reach the same discrete state key. Their clock blocks remain
/// independent until the timed checker proves an exact alias.
fn sorted_with_duplicate_candidates(
    system: &ModelSystem<'_>,
    states: impl IntoIterator<Item = ModelState>,
    rows: &[CandidateStep],
    ctx: &EvalContext<'_>,
) -> Result<Vec<ModelState>, StepVerdict> {
    let mut sources_by_key = std::collections::BTreeMap::<Vec<u8>, Vec<usize>>::new();
    for row in rows {
        let sources = sources_by_key.entry(row.post_state.clone()).or_default();
        if !sources.contains(&row.pre_candidate) {
            sources.push(row.pre_candidate);
        }
    }
    let mut keyed = Vec::new();
    for state in states {
        let key = key_bytes(system, &state, ctx, "abstract-state-encodes")?;
        keyed.push((key, state));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    let mut kept_by_key = std::collections::BTreeMap::<Vec<u8>, usize>::new();
    Ok(keyed
        .into_iter()
        .filter_map(|(key, state)| {
            let kept = kept_by_key.entry(key.clone()).or_default();
            let limit = sources_by_key.get(&key).map_or(0, Vec::len);
            if *kept < limit {
                *kept += 1;
                Some(state)
            } else {
                None
            }
        })
        .collect())
}

/// Coalesce equal hidden-state candidates for the untimed product while
/// keeping every incoming path row pointed at the retained state.
fn sorted_merged_candidates(
    system: &ModelSystem<'_>,
    states: impl IntoIterator<Item = ModelState>,
    rows: &mut [CandidateStep],
    ctx: &EvalContext<'_>,
) -> Result<Vec<ModelState>, StepVerdict> {
    let candidates = sorted(system, states, ctx)?;
    let mut ordinals = std::collections::BTreeMap::<Vec<u8>, usize>::new();
    for (ordinal, candidate) in candidates.iter().enumerate() {
        let key = key_bytes(system, candidate, ctx, "candidate-state-encodes")?;
        ordinals.insert(key, ordinal);
    }
    for row in rows {
        row.post_candidate = *ordinals
            .get(&row.post_state)
            .ok_or_else(|| refinement_step("candidate-post-ordinal"))?;
    }
    Ok(candidates)
}

fn assign_post_candidates(
    system: &ModelSystem<'_>,
    candidates: &[ModelState],
    rows: &mut [CandidateStep],
    ctx: &EvalContext<'_>,
) -> Result<(), StepVerdict> {
    let mut keys = Vec::with_capacity(candidates.len());
    for candidate in candidates {
        keys.push(key_bytes(
            system,
            candidate,
            ctx,
            "candidate-state-encodes",
        )?);
    }
    let mut ordinals = std::collections::BTreeMap::<(Vec<u8>, usize), usize>::new();
    let mut sources_by_key = std::collections::BTreeMap::<Vec<u8>, Vec<usize>>::new();
    for row in rows.iter() {
        let sources = sources_by_key.entry(row.post_state.clone()).or_default();
        if !sources.contains(&row.pre_candidate) {
            sources.push(row.pre_candidate);
        }
    }
    for (key, sources) in &mut sources_by_key {
        sources.sort_unstable();
        for (occurrence, source) in sources.iter().enumerate() {
            let ordinal = keys
                .iter()
                .enumerate()
                .filter(|(_, candidate_key)| *candidate_key == key)
                .nth(occurrence)
                .map(|(index, _)| index)
                .ok_or_else(|| refinement_step("candidate-post-ordinal"))?;
            ordinals.insert((key.clone(), *source), ordinal);
        }
    }
    for row in rows {
        row.post_candidate = *ordinals
            .get(&(row.post_state.clone(), row.pre_candidate))
            .ok_or_else(|| refinement_step("candidate-post-ordinal"))?;
    }
    Ok(())
}

/// FR-141 "Initial states" (RS-2): `concrete_initial`, the initial state at
/// `index` of the concrete subject, maps to the abstract subject's own
/// initial states, compared by state key on the visible part (the whole
/// state when no field is hidden).
///
/// `Passes` carries `Taken::Stutter`: an initial state takes no step.
pub fn check_initial(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    index: usize,
    concrete_initial: &ModelState,
    ctx: &mut EvalContext<'_>,
) -> StepVerdict {
    let history = match initial_history(refinement, concrete_system, concrete_initial, ctx) {
        Ok(history) => history,
        Err(stop) => return kernel_verdict(concrete_system, stop),
    };
    let mapped = match map_state(
        refinement,
        concrete_system,
        abstract_system,
        concrete_initial,
        &history,
        ctx,
    ) {
        Ok(Ok(mapped)) => mapped,
        Ok(Err(failure)) => {
            return mapping_verdict(
                || state_key(concrete_system, concrete_initial, ctx),
                0,
                failure,
            );
        }
        Err(stop) => return stop_verdict(concrete_system, stop),
    };
    let mapped_key = match key_bytes(
        abstract_system,
        &mapped.visible,
        ctx,
        "mapped-state-encodes",
    ) {
        Ok(key) => key,
        Err(verdict) => return verdict,
    };
    let mut matching = Vec::new();
    let initial = match abstract_system.initial_states(ctx) {
        Ok(initial) => initial,
        Err(stop) => return stop_verdict(abstract_system, stop),
    };
    for initial in initial {
        let visible = visible_part(refinement, initial.state());
        let key = match key_bytes(abstract_system, &visible, ctx, "initial-state-encodes") {
            Ok(key) => key,
            Err(verdict) => return verdict,
        };
        if key == mapped_key {
            if let Err(stop) = reserve(&mut matching, 1) {
                return stop_verdict(abstract_system, stop);
            }
            matching.push(initial.state().clone());
        }
    }
    let candidates = match sorted(abstract_system, matching, ctx) {
        Ok(candidates) => candidates,
        Err(verdict) => return verdict,
    };
    if candidates.is_empty() {
        return fails(RefinementFailure::InitialNotAbstract { initial: index });
    }
    passes(
        RefinementPosition {
            concrete_protocol: None,
            concrete: concrete_initial.clone(),
            history,
            candidate_clock_blocks: (0..candidates.len()).collect(),
            abstract_states: candidates,
            abstract_protocol_states: Vec::new(),
        },
        Taken::Stutter,
    )
}

/// FR-141 "Deciding the step rules" (RS-3 to RS-6): `step` taken from `pre`.
///
/// The outcome also counts every abstract transition identity the check
/// judged or expanded, which FR-142 adds to the run's `max_transitions`.
pub fn check_step(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    ctx: &mut EvalContext<'_>,
) -> StepResult {
    check_step_inner(
        refinement,
        concrete_system,
        abstract_system,
        pre,
        step,
        StepProduct {
            allow_protocol_node: false,
            merge_candidate_states: false,
        },
        ctx,
    )
}

/// FR-142: check a step in the untimed explicit-state model checker.
///
/// Equal hidden abstract states are one candidate in this product. Candidate
/// step rows still retain every source-to-target path. Timed refinement uses
/// [`check_step`] so equal states with distinct clock blocks remain separate.
pub fn check_step_for_model(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    ctx: &mut EvalContext<'_>,
) -> StepResult {
    check_step_inner(
        refinement,
        concrete_system,
        abstract_system,
        pre,
        step,
        StepProduct {
            allow_protocol_node: false,
            merge_candidate_states: true,
        },
        ctx,
    )
}

/// How the product a step is checked in reads the abstract subject.
#[derive(Clone, Copy)]
struct StepProduct {
    /// Whether a protocol-node row applies, which needs an abstract protocol
    /// subject (FR-148).
    allow_protocol_node: bool,
    /// Whether equal hidden abstract states are one candidate (FR-142).
    merge_candidate_states: bool,
}

fn check_step_inner(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    product: StepProduct,
    ctx: &mut EvalContext<'_>,
) -> StepResult {
    let mut abstract_successors = 0;
    let verdict = decide_step(
        refinement,
        (concrete_system, abstract_system),
        pre,
        step,
        &mut abstract_successors,
        product,
        ctx,
    );
    StepResult {
        verdict,
        abstract_successors,
    }
}

/// FR-148 PR-3: map a concrete initial state to the abstract protocol's
/// initial roots, then close those roots over its admitted internal classes.
///
/// # Errors
///
/// The original refusal when an abstract protocol initial state fails to settle.
#[implements("FR-148-AC-1", "FR-255-AC-47")]
pub fn check_protocol_initial(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    protocol: &AbstractProtocolSystem<'_>,
    index: usize,
    concrete_initial: &ModelState,
    ctx: &mut EvalContext<'_>,
) -> Result<StepResult, ProtocolRefusal> {
    let (max, consumed) = protocol_replay_transitions(protocol);
    let result = check_protocol_initial_with_transition_limit(
        refinement,
        concrete_system,
        abstract_system,
        protocol,
        index,
        concrete_initial,
        max,
        consumed,
        Some(&protocol_replay_retained(protocol)),
        ctx,
    )?;
    protocol_charge_replay_transitions(protocol, result.abstract_successors);
    Ok(result)
}

/// FR-148: check an initial state while charging protocol closure to the
/// caller's total transition limit.
#[implements("FR-148-AC-15")]
#[allow(
    clippy::too_many_arguments,
    reason = "the bounded initial check uses both admitted systems and product bookkeeping"
)]
pub fn check_protocol_initial_with_transition_limit(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    protocol: &AbstractProtocolSystem<'_>,
    index: usize,
    concrete_initial: &ModelState,
    max_transitions: u64,
    already_consumed: u64,
    retained: Option<&Budget>,
    ctx: &mut EvalContext<'_>,
) -> Result<StepResult, ProtocolRefusal> {
    let verdict = check_initial(
        refinement,
        concrete_system,
        abstract_system,
        index,
        concrete_initial,
        ctx,
    );
    let StepVerdict::Passes { post, taken } = verdict else {
        return Ok(StepResult {
            verdict,
            abstract_successors: 0,
        });
    };
    let at = |verdict| StepResult {
        verdict,
        abstract_successors: 0,
    };
    let visible_key = match key_bytes(
        abstract_system,
        &visible_part(refinement, &post.abstract_states[0]),
        ctx,
        "mapped-state-encodes",
    ) {
        Ok(key) => key,
        Err(verdict) => return Ok(at(verdict)),
    };
    let mut roots = Vec::new();
    let mut initial = protocol_initial(protocol);
    while let Some(candidate) = initial.next_with(ctx) {
        let candidate = candidate?;
        let Some(state) = protocol_model_state(protocol, &candidate) else {
            return Ok(at(refinement_step("candidate-belongs-to-admitted-system")));
        };
        let key = match key_bytes(
            abstract_system,
            &visible_part(refinement, state.state()),
            ctx,
            "initial-state-encodes",
        ) {
            Ok(key) => key,
            Err(verdict) => return Ok(at(verdict)),
        };
        if key == visible_key {
            if let Err(stop) = reserve(&mut roots, 1) {
                return Ok(at(stop_verdict(abstract_system, stop)));
            }
            roots.push(candidate);
        }
    }
    let (candidates, abstract_successors) = match protocol_closure(
        refinement,
        protocol,
        roots,
        max_transitions.saturating_sub(already_consumed),
        max_transitions,
        retained,
        ctx,
    ) {
        Ok(closure) => closure,
        Err(verdict) => {
            return Ok(StepResult {
                verdict,
                abstract_successors: 0,
            })
        }
    };
    if candidates.is_empty() {
        return Ok(StepResult {
            verdict: fails(RefinementFailure::InitialNotAbstract { initial: index }),
            abstract_successors,
        });
    }
    let mut model_states = Vec::with_capacity(candidates.len());
    for candidate in &candidates {
        let Some(state) = protocol_model_state(protocol, candidate) else {
            return Ok(StepResult {
                verdict: refinement_step("candidate-belongs-to-admitted-system"),
                abstract_successors,
            });
        };
        model_states.push(state.state().clone());
    }
    let mut post = post;
    post.abstract_states = model_states;
    post.abstract_protocol_states = candidates;
    Ok(StepResult {
        verdict: passes(*post, *taken),
        abstract_successors,
    })
}

/// FR-148: decide a concrete model edge against abstract protocol states.
/// Model operation matching reuses FR-141's argument evaluation and contract
/// decisions; the protocol expansion then retains matching protocol steps.
#[implements("FR-148-AC-1", "FR-255-AC-47")]
pub fn check_protocol_step(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    protocol: &AbstractProtocolSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    ctx: &mut EvalContext<'_>,
) -> StepResult {
    let (max, consumed) = protocol_replay_transitions(protocol);
    let result = check_protocol_step_with_transition_limit(
        refinement,
        concrete_system,
        abstract_system,
        protocol,
        pre,
        step,
        max,
        consumed,
        Some(&protocol_replay_retained(protocol)),
        ctx,
    );
    protocol_charge_replay_transitions(protocol, result.abstract_successors);
    result
}

/// FR-148: decide a protocol step while charging closure to the caller's
/// total transition limit.
#[implements("FR-148-AC-15")]
#[allow(
    clippy::too_many_arguments,
    reason = "the bounded step check uses both admitted systems and product bookkeeping"
)]
pub fn check_protocol_step_with_transition_limit(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    protocol: &AbstractProtocolSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    max_transitions: u64,
    already_consumed: u64,
    retained: Option<&Budget>,
    ctx: &mut EvalContext<'_>,
) -> StepResult {
    let row = step
        .transition
        .and_then(|transition| step_row(refinement, concrete_system, transition));
    let protocol_node = row.is_some_and(|row| matches!(row.target(), StepTarget::Node { .. }));
    let model_result = check_step_inner(
        refinement,
        concrete_system,
        abstract_system,
        pre,
        step,
        StepProduct {
            allow_protocol_node: protocol_node,
            merge_candidate_states: false,
        },
        ctx,
    );
    let StepVerdict::Passes { mut post, taken } = model_result.verdict else {
        if matches!(
            &model_result.verdict,
            StepVerdict::Fails(failure)
                if matches!(failure.as_ref(), RefinementFailure::AbstractStepRejected { .. })
        ) {
            return StepResult {
                verdict: fails(RefinementFailure::NoAbstractMatch {
                    position: step.position,
                }),
                abstract_successors: model_result.abstract_successors,
            };
        }
        return model_result;
    };
    let row = step
        .transition
        .and_then(|transition| step_row(refinement, concrete_system, transition));
    if row.is_some_and(|row| matches!(row.target(), StepTarget::Any)) {
        return check_protocol_any_step(
            refinement,
            abstract_system,
            protocol,
            pre,
            step,
            *post,
            *taken,
            model_result.abstract_successors,
            max_transitions,
            already_consumed,
            retained,
            ctx,
        );
    }
    if protocol_node {
        return check_protocol_node_step(
            refinement,
            concrete_system,
            abstract_system,
            protocol,
            pre,
            step,
            *post,
            model_result.abstract_successors,
            max_transitions,
            already_consumed,
            retained,
            ctx,
        );
    }
    // In a protocol refinement, each protocol candidate already identifies
    // one exact hidden model state. Preserve that candidate unchanged when
    // the refinement row stutters; its CandidateSteps rows merely record the
    // same hidden model stutters for non-protocol liveness checks.
    if matches!(taken.as_ref(), Taken::Stutter)
        || matches!(
            taken.as_ref(),
            Taken::CandidateSteps(steps) if steps.iter().all(|step| step.transition.is_none())
        )
    {
        post.abstract_protocol_states = pre.abstract_protocol_states.clone();
        return StepResult {
            verdict: passes(*post, Taken::Stutter),
            abstract_successors: model_result.abstract_successors,
        };
    }
    let accepted = match *taken {
        Taken::Abstract(accepted) => accepted,
        Taken::CandidateSteps(steps) => steps
            .into_iter()
            .filter_map(|step| step.transition)
            .collect(),
        _ => {
            return StepResult {
                verdict: refinement_step("a-model-operation-row-yields-model-transitions"),
                abstract_successors: model_result.abstract_successors,
            };
        }
    };
    let visible_key = match key_bytes(
        abstract_system,
        &visible_part(refinement, &post.abstract_states[0]),
        ctx,
        "mapped-state-encodes",
    ) {
        Ok(key) => key,
        Err(verdict) => {
            return StepResult {
                verdict,
                abstract_successors: model_result.abstract_successors,
            };
        }
    };
    let mut matching = Vec::new();
    let mut count = model_result.abstract_successors;
    for before in &pre.abstract_protocol_states {
        let expansion = match protocol_successors(protocol, before, ctx) {
            Ok(expansion) => expansion,
            Err(stop) => {
                return StepResult {
                    verdict: evaluation_verdict(abstract_system, stop, "protocol-expansion"),
                    abstract_successors: count,
                };
            }
        };
        count = count.saturating_add(u64::try_from(expansion.successors.len()).unwrap_or(u64::MAX));
        for (transition, candidate) in expansion.successors {
            // FR-148: an operation's label is a step that applies it.
            let Some(application) = transition.applied_application() else {
                continue;
            };
            if !accepted.contains(application) {
                continue;
            }
            let seeded = matching_seed(
                (refinement, abstract_system, protocol),
                &visible_key,
                before,
                (transition, candidate),
                ctx,
            )
            .and_then(|trace| match trace {
                Some(trace) => reserve(&mut matching, 1)
                    .map(|()| matching.push(trace))
                    .map_err(|stop| stop_verdict(abstract_system, stop)),
                None => Ok(()),
            });
            if let Err(verdict) = seeded {
                return StepResult {
                    verdict,
                    abstract_successors: count,
                };
            }
        }
    }
    let remaining_transitions = max_transitions
        .saturating_sub(already_consumed)
        .saturating_sub(count);
    let (paths, closure_count) = match protocol_closure_traces(
        refinement,
        protocol,
        matching,
        remaining_transitions,
        max_transitions,
        retained,
        ctx,
    ) {
        Ok(closure) => closure,
        Err(verdict) => {
            return StepResult {
                verdict: *verdict,
                abstract_successors: count,
            };
        }
    };
    count = count.saturating_add(closure_count);
    match settled_endpoints(protocol, abstract_system, &paths, ctx) {
        Ok(None) => StepResult {
            verdict: fails(RefinementFailure::NoAbstractMatch {
                position: step.position,
            }),
            abstract_successors: count,
        },
        Ok(Some((model_states, candidates))) => {
            post.abstract_states = model_states;
            post.abstract_protocol_states = candidates;
            StepResult {
                verdict: passes(*post, Taken::ProtocolPathRefs(paths)),
                abstract_successors: count,
            }
        }
        Err(verdict) => StepResult {
            verdict,
            abstract_successors: count,
        },
    }
}

/// The trace `before` then `transition` to `candidate` when the candidate's
/// model state has the visible part `visible_key`; `None` when it has
/// another.
fn matching_seed(
    (refinement, abstract_system, protocol): (
        &dyn RefinementRead,
        &ModelSystem<'_>,
        &AbstractProtocolSystem<'_>,
    ),
    visible_key: &[u8],
    before: &ProtocolCandidate,
    (transition, candidate): (
        fsl_eval::simulation::protocol::ProtocolTransition,
        ProtocolCandidate,
    ),
    ctx: &EvalContext<'_>,
) -> Result<Option<ProtocolTrace>, StepVerdict> {
    let Some(state) = protocol_model_state(protocol, &candidate) else {
        return Err(refinement_step("candidate-belongs-to-admitted-system"));
    };
    let key = key_bytes(
        abstract_system,
        &visible_part(refinement, state.state()),
        ctx,
        "protocol-model-state-encodes",
    )?;
    if key != visible_key {
        return Ok(None);
    }
    let mut transitions = Vec::new();
    let mut candidates = Vec::new();
    reserve(&mut transitions, 1)
        .and_then(|()| reserve(&mut candidates, 1))
        .map_err(|stop| stop_verdict(abstract_system, stop))?;
    transitions.push(transition);
    candidates.push(candidate);
    make_protocol_trace(protocol, before.clone(), transitions, candidates, ctx)
        .map(Some)
        .map_err(|verdict| *verdict)
}

/// Settled protocol endpoints: their model states and their candidates.
type Endpoints = (Vec<ModelState>, Vec<ProtocolCandidate>);

/// The protocol candidates `paths` end at, in protocol state-key order and
/// each once, with their model states; `None` when there are none.
fn settled_endpoints(
    protocol: &AbstractProtocolSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    paths: &[ProtocolPathRef],
    ctx: &EvalContext<'_>,
) -> Result<Option<Endpoints>, StepVerdict> {
    let mut keyed = Vec::new();
    reserve(&mut keyed, paths.len()).map_err(|stop| stop_verdict(abstract_system, stop))?;
    for path in paths {
        let candidate = path.endpoint();
        let (key, _) = protocol_state_key(protocol, candidate, ctx)
            .map_err(|error| key_verdict(abstract_system, error, "protocol-state-encodes"))?;
        keyed.push((key, candidate.clone()));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|later, earlier| later.0 == earlier.0);
    if keyed.is_empty() {
        return Ok(None);
    }
    let mut model_states = Vec::new();
    let mut candidates = Vec::new();
    reserve(&mut model_states, keyed.len())
        .and_then(|()| reserve(&mut candidates, keyed.len()))
        .map_err(|stop| stop_verdict(abstract_system, stop))?;
    for (_, candidate) in keyed {
        let Some(state) = protocol_model_state(protocol, &candidate) else {
            return Err(refinement_step("candidate-belongs-to-admitted-system"));
        };
        model_states.push(state.state().clone());
        candidates.push(candidate);
    }
    Ok(Some((model_states, candidates)))
}

#[allow(
    clippy::too_many_arguments,
    reason = "this is one FR-148 step decision over the shared protocol product context"
)]
fn check_protocol_any_step(
    refinement: &dyn RefinementRead,
    abstract_system: &ModelSystem<'_>,
    protocol: &AbstractProtocolSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    mut post: RefinementPosition,
    taken: Taken,
    mut count: u64,
    max_transitions: u64,
    already_consumed: u64,
    retained: Option<&Budget>,
    ctx: &mut EvalContext<'_>,
) -> StepResult {
    let mapped = match post.abstract_states.first() {
        Some(state) => state,
        None => {
            return StepResult {
                verdict: refinement_step("a-mapped-post-state-exists"),
                abstract_successors: count,
            };
        }
    };
    let visible = visible_part(refinement, mapped);
    let visible_key = match key_bytes(abstract_system, &visible, ctx, "mapped-state-encodes") {
        Ok(key) => key,
        Err(verdict) => {
            return StepResult {
                verdict,
                abstract_successors: count,
            };
        }
    };
    // A pre-state with no key did not stutter; a stop is carried.
    let stuttered = match pre
        .abstract_states
        .first()
        .map(|state| abstract_system.state_key_of(&visible_part(refinement, state), ctx))
    {
        None | Some(Err(StateKeyError::Encoding(_))) => false,
        Some(Ok((key, _))) => key == visible_key,
        Some(Err(StateKeyError::Stopped(stop))) => {
            return StepResult {
                verdict: stop_verdict(abstract_system, ExpansionFailure::Stopped(stop)),
                abstract_successors: count,
            };
        }
        Some(Err(StateKeyError::NotAStop(failure))) => {
            return StepResult {
                verdict: stop_verdict(abstract_system, crate::state_key_failure(failure)),
                abstract_successors: count,
            };
        }
    };
    let mut seeds: Vec<ProtocolTrace> = Vec::new();
    if stuttered {
        if let Err(stop) = reserve(&mut seeds, pre.abstract_protocol_states.len()) {
            return StepResult {
                verdict: stop_verdict(abstract_system, stop),
                abstract_successors: count,
            };
        }
        for state in &pre.abstract_protocol_states {
            match make_protocol_trace(protocol, state.clone(), Vec::new(), Vec::new(), ctx) {
                Ok(trace) => seeds.push(trace),
                Err(verdict) => {
                    return StepResult {
                        verdict: *verdict,
                        abstract_successors: count,
                    };
                }
            }
        }
    }
    match taken {
        Taken::Abstract(_) | Taken::CandidateSteps(_) | Taken::Stutter | Taken::Failing => {}
        Taken::Protocol(_) | Taken::ProtocolTraces(_) | Taken::ProtocolPathRefs(_) => {
            return StepResult {
                verdict: refinement_step("any-row-is-decided-before-protocol-matching"),
                abstract_successors: count,
            };
        }
    }
    let internal: std::collections::BTreeSet<&str> = refinement.abstract_internal_names().collect();
    for before in &pre.abstract_protocol_states {
        let expansion = match protocol_successors(protocol, before, ctx) {
            Ok(expansion) => expansion,
            Err(stop) => {
                return StepResult {
                    verdict: evaluation_verdict(abstract_system, stop, "protocol-expansion"),
                    abstract_successors: count,
                };
            }
        };
        count = count.saturating_add(u64::try_from(expansion.successors.len()).unwrap_or(u64::MAX));
        for (transition, candidate) in expansion.successors {
            let Some(class) = protocol_class(protocol, &transition) else {
                continue;
            };
            if internal.contains(class.as_str()) {
                continue;
            }
            let seeded = matching_seed(
                (refinement, abstract_system, protocol),
                &visible_key,
                before,
                (transition, candidate),
                ctx,
            )
            .and_then(|trace| match trace {
                Some(trace) => reserve(&mut seeds, 1)
                    .map(|()| seeds.push(trace))
                    .map_err(|stop| stop_verdict(abstract_system, stop)),
                None => Ok(()),
            });
            if let Err(verdict) = seeded {
                return StepResult {
                    verdict,
                    abstract_successors: count,
                };
            }
        }
    }
    let remaining_transitions = max_transitions
        .saturating_sub(already_consumed)
        .saturating_sub(count);
    let (paths, closure_count) = match protocol_closure_traces(
        refinement,
        protocol,
        seeds,
        remaining_transitions,
        max_transitions,
        retained,
        ctx,
    ) {
        Ok(closure) => closure,
        Err(verdict) => {
            return StepResult {
                verdict: *verdict,
                abstract_successors: count,
            };
        }
    };
    count = count.saturating_add(closure_count);
    let (model_states, candidates) = match settled_endpoints(protocol, abstract_system, &paths, ctx)
    {
        Ok(Some(settled)) => settled,
        Ok(None) => {
            return StepResult {
                verdict: fails(RefinementFailure::NoAbstractMatch {
                    position: step.position,
                }),
                abstract_successors: count,
            };
        }
        Err(verdict) => {
            return StepResult {
                verdict,
                abstract_successors: count,
            };
        }
    };
    post.abstract_states = model_states;
    post.abstract_protocol_states = candidates;
    let traces: Vec<_> = paths
        .into_iter()
        .filter(|path| !path.seed.transitions.is_empty() || path.tail.is_some())
        .collect();
    // The kept paths reuse the allocation of `paths` (in-place collection).
    if stuttered && traces.is_empty() {
        return StepResult {
            verdict: passes(post, Taken::Stutter),
            abstract_successors: count,
        };
    }
    StepResult {
        verdict: passes(post, Taken::ProtocolPathRefs(traces)),
        abstract_successors: count,
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "the node row needs both admitted systems and the concrete step context"
)]
#[implements("FR-141-AC-15", "FR-141-AC-16")]
fn check_protocol_node_step(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    protocol: &AbstractProtocolSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    mut post: RefinementPosition,
    mut count: u64,
    max_transitions: u64,
    already_consumed: u64,
    retained: Option<&Budget>,
    ctx: &mut EvalContext<'_>,
) -> StepResult {
    let Some(transition) = step.transition else {
        return StepResult {
            verdict: refinement_step("a-protocol-node-row-has-a-concrete-transition"),
            abstract_successors: count,
        };
    };
    let Some(row) = step_row(refinement, concrete_system, transition) else {
        return StepResult {
            verdict: refinement_step("a-protocol-node-row-has-a-concrete-transition"),
            abstract_successors: count,
        };
    };
    let StepTarget::Node {
        protocol: target_protocol,
        node,
        arguments: _,
    } = row.target()
    else {
        return StepResult {
            verdict: refinement_step("a-protocol-node-row-names-a-node"),
            abstract_successors: count,
        };
    };
    if target_protocol.rsplit("::").next() != Some(protocol.protocol_name()) {
        return StepResult {
            verdict: refinement_step("a-node-row-names-the-selected-protocol"),
            abstract_successors: count,
        };
    }
    let resolved = if let Some(operation) = transition.applied_application() {
        match concrete_system.resolve_step(&pre.concrete, operation, step.post, ctx) {
            Ok(Some(resolved)) => Some(resolved),
            Ok(None) => {
                return StepResult {
                    verdict: refinement_step("a-protocol-node-row-resolves-its-concrete-step"),
                    abstract_successors: count,
                }
            }
            Err(stop) => {
                return StepResult {
                    verdict: stop_verdict(concrete_system, stop),
                    abstract_successors: count,
                }
            }
        }
    } else {
        None
    };
    let (evaluated, soft) = match evaluate_node_arguments(
        refinement,
        (concrete_system, abstract_system),
        pre,
        step,
        (row, resolved.as_ref()),
        &protocol_node_binder_types(protocol, node),
        ctx,
    ) {
        Ok(result) => result,
        Err(verdict) => {
            return StepResult {
                verdict,
                abstract_successors: count,
            };
        }
    };
    if let Some(verdict) = soft.first() {
        return StepResult {
            verdict,
            abstract_successors: count,
        };
    }
    let Some(evaluated) = evaluated else {
        return StepResult {
            verdict: refinement_step("a-protocol-node-row-arguments-resolve"),
            abstract_successors: count,
        };
    };
    let visible = post
        .abstract_states
        .first()
        .map(|state| visible_part(refinement, state));
    let Some(visible) = visible else {
        return StepResult {
            verdict: refinement_step("a-mapped-post-state-exists"),
            abstract_successors: count,
        };
    };
    let visible_key = match key_bytes(abstract_system, &visible, ctx, "mapped-state-encodes") {
        Ok(key) => key,
        Err(verdict) => {
            return StepResult {
                verdict,
                abstract_successors: count,
            };
        }
    };
    let mut matching = Vec::new();
    for before in &pre.abstract_protocol_states {
        let expansion = match protocol_successors(protocol, before, ctx) {
            Ok(expansion) => expansion,
            Err(stop) => {
                return StepResult {
                    verdict: evaluation_verdict(abstract_system, stop, "protocol-expansion"),
                    abstract_successors: count,
                };
            }
        };
        count = count.saturating_add(u64::try_from(expansion.successors.len()).unwrap_or(u64::MAX));
        for (candidate_transition, candidate) in expansion.successors {
            if candidate_transition.node().is_none_or(|candidate_node| {
                candidate_node != node
                    && candidate_node.rsplit('/').next() != node.rsplit('/').next()
            }) || !protocol_node_arguments_match(
                abstract_system,
                &candidate_transition,
                &evaluated,
            ) {
                continue;
            }
            let seeded = matching_seed(
                (refinement, abstract_system, protocol),
                &visible_key,
                before,
                (candidate_transition, candidate),
                ctx,
            )
            .and_then(|trace| match trace {
                Some(trace) => reserve(&mut matching, 1)
                    .map(|()| matching.push(trace))
                    .map_err(|stop| stop_verdict(abstract_system, stop)),
                None => Ok(()),
            });
            if let Err(verdict) = seeded {
                return StepResult {
                    verdict,
                    abstract_successors: count,
                };
            }
        }
    }
    let remaining_transitions = max_transitions
        .saturating_sub(already_consumed)
        .saturating_sub(count);
    let (paths, closure_count) = match protocol_closure_traces(
        refinement,
        protocol,
        matching,
        remaining_transitions,
        max_transitions,
        retained,
        ctx,
    ) {
        Ok(closure) => closure,
        Err(verdict) => {
            return StepResult {
                verdict: *verdict,
                abstract_successors: count,
            };
        }
    };
    count = count.saturating_add(closure_count);
    match settled_endpoints(protocol, abstract_system, &paths, ctx) {
        Ok(None) => StepResult {
            verdict: fails(RefinementFailure::NoAbstractMatch {
                position: step.position,
            }),
            abstract_successors: count,
        },
        Ok(Some((model_states, candidates))) => {
            post.abstract_states = model_states;
            post.abstract_protocol_states = candidates;
            StepResult {
                verdict: passes(post, Taken::ProtocolPathRefs(paths)),
                abstract_successors: count,
            }
        }
        Err(verdict) => StepResult {
            verdict,
            abstract_successors: count,
        },
    }
}

fn protocol_node_arguments_match(
    model: &ModelSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
    expected: &[Option<Value>],
) -> bool {
    if let Some(record) = transition.binder_record() {
        let actual: Vec<Option<&Value>> = match record {
            Value::Composite(composite) => composite
                .slots()
                .iter()
                .map(|slot| match slot {
                    filament_exact::FieldValue::Present(value) => Some(value),
                    filament_exact::FieldValue::Absent | filament_exact::FieldValue::Null => None,
                })
                .collect(),
            other => vec![Some(other)],
        };
        return actual.len() == expected.len()
            && actual.iter().zip(expected).all(|(actual, expected)| {
                expected.as_ref().is_none_or(|expected| {
                    actual.is_some_and(|actual| {
                        model.value_key(expected).is_ok_and(|expected| {
                            model
                                .value_key(actual)
                                .is_ok_and(|actual| expected == actual)
                        })
                    })
                })
            });
    }
    if let Some(application) = transition.application() {
        let (Some(receiver), arguments) = (application.receiver(), application.arguments()) else {
            return false;
        };
        if expected.len() != arguments.len().saturating_add(1) {
            return false;
        }
        let receiver_matches = expected[0].as_ref().is_none_or(|value| {
            model
                .value_key(value)
                .is_ok_and(|key| key.as_slice() == receiver.as_bytes())
        });
        return receiver_matches
            && arguments
                .iter()
                .zip(&expected[1..])
                .all(|(argument, expected)| {
                    expected.as_ref().is_none_or(|value| {
                        model
                            .value_key(value)
                            .is_ok_and(|key| key.as_slice() == argument.as_bytes())
                    })
                });
    }
    expected.is_empty()
}

#[implements("FR-148-AC-1")]
fn protocol_closure(
    refinement: &dyn RefinementRead,
    system: &AbstractProtocolSystem<'_>,
    seeds: Vec<ProtocolCandidate>,
    remaining_transitions: u64,
    transition_limit: u64,
    retained: Option<&Budget>,
    ctx: &mut EvalContext<'_>,
) -> Result<(Vec<ProtocolCandidate>, u64), StepVerdict> {
    let model = protocol_model(system);
    let mut traces = Vec::new();
    reserve(&mut traces, seeds.len()).map_err(|stop| stop_verdict(model, stop))?;
    for start in seeds {
        traces.push(
            make_protocol_trace(system, start, Vec::new(), Vec::new(), ctx)
                .map_err(|verdict| *verdict)?,
        );
    }
    let (traces, expanded) = protocol_closure_traces(
        refinement,
        system,
        traces,
        remaining_transitions,
        transition_limit,
        retained,
        ctx,
    )
    .map_err(|verdict| *verdict)?;
    let mut keyed = Vec::new();
    reserve(&mut keyed, traces.len()).map_err(|stop| stop_verdict(model, stop))?;
    for trace in traces {
        let candidate = trace.endpoint().clone();
        let (key, _) = protocol_state_key(system, &candidate, ctx)
            .map_err(|error| key_verdict(model, error, "protocol-state-encodes"))?;
        keyed.push((key, candidate));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|later, earlier| later.0 == earlier.0);
    let mut candidates = Vec::new();
    reserve(&mut candidates, keyed.len()).map_err(|stop| stop_verdict(model, stop))?;
    candidates.extend(keyed.into_iter().map(|(_, candidate)| candidate));
    Ok((candidates, expanded))
}

/// The canonical key of the protocol candidate `candidate`.
///
/// # Errors
///
/// [`key_verdict`]'s verdict, boxed.
fn protocol_key(
    system: &AbstractProtocolSystem<'_>,
    candidate: &ProtocolCandidate,
    ctx: &EvalContext<'_>,
) -> Result<Vec<u8>, Box<StepVerdict>> {
    protocol_state_key(system, candidate, ctx)
        .map(|(key, _)| key)
        .map_err(|error| {
            Box::new(key_verdict(
                protocol_model(system),
                error,
                "protocol-state-encodes",
            ))
        })
}

fn make_protocol_trace(
    system: &AbstractProtocolSystem<'_>,
    start: ProtocolCandidate,
    transitions: Vec<fsl_eval::simulation::protocol::ProtocolTransition>,
    candidates: Vec<ProtocolCandidate>,
    ctx: &EvalContext<'_>,
) -> Result<ProtocolTrace, Box<StepVerdict>> {
    let start_key = protocol_key(system, &start, ctx)?;
    let mut candidate_keys = Vec::new();
    reserve(&mut candidate_keys, candidates.len())
        .map_err(|stop| Box::new(stop_verdict(protocol_model(system), stop)))?;
    for candidate in &candidates {
        candidate_keys.push(protocol_key(system, candidate, ctx)?);
    }
    Ok(ProtocolTrace {
        start,
        start_key,
        transitions,
        candidates,
        candidate_keys,
    })
}

/// FR-255 "Retained bytes": the fixed overhead of one stored protocol
/// closure path node, including its owned key and transition representation.
pub(super) const PROTOCOL_CLOSURE_PATH_OVERHEAD_BYTES: u64 = 256;

/// The charged bytes for one newly retained shared protocol path node.
pub(crate) fn closure_path_node_bytes(candidate_key: &[u8]) -> u64 {
    let key_bytes = u64::try_from(candidate_key.len()).unwrap_or(u64::MAX);
    let transition_bytes = u64::try_from(std::mem::size_of::<
        fsl_eval::simulation::protocol::ProtocolTransition,
    >())
    .unwrap_or(u64::MAX);
    PROTOCOL_CLOSURE_PATH_OVERHEAD_BYTES
        .saturating_add(key_bytes)
        .saturating_add(transition_bytes)
}

/// Charge one newly allocated shared closure node to the item's
/// `analysis.retained_bytes` allowance before storing it (FR-255 "Retained
/// bytes"). Shared predecessor prefixes are charged when their node is first
/// inserted, and callers do not charge them again. A caller with no allowance
/// (`None`) charges nothing.
#[implements("FR-255-AC-29")]
fn charge_closure_path(
    retained: Option<&Budget>,
    candidate_key: &[u8],
) -> Result<(), Box<StepVerdict>> {
    let Some(retained) = retained else {
        return Ok(());
    };
    match retained.charge(
        Setting::AnalysisRetainedBytes,
        closure_path_node_bytes(candidate_key),
    ) {
        Ok(()) => Ok(()),
        Err(BudgetStop::Limit(limit)) => Err(Box::new(StepVerdict::Stopped(
            ModelCheckLimit::AnalysisRetainedBytes.stop_record(limit.configured_bound(), None),
        ))),
        // A cancellation or a kernel stop is carried whole, never a verdict.
        Err(BudgetStop::Cancelled(cause)) => {
            Err(Box::new(carried_verdict(Stop::Cancelled { cause })))
        }
        Err(BudgetStop::Kernel(stop)) => Err(Box::new(carried_verdict(stop))),
        Err(BudgetStop::NotHeld(_)) => Err(Box::new(refinement_step(
            "a-byte-charge-is-no-kernel-charge",
        ))),
    }
}

#[implements("FR-148-AC-15")]
#[implements("FR-148-AC-8")]
fn protocol_closure_traces(
    refinement: &dyn RefinementRead,
    system: &AbstractProtocolSystem<'_>,
    seeds: Vec<ProtocolTrace>,
    remaining_transitions: u64,
    transition_limit: u64,
    retained: Option<&Budget>,
    ctx: &mut EvalContext<'_>,
) -> Result<(Vec<crate::refinement::failure::ProtocolPathRef>, u64), Box<StepVerdict>> {
    let internal: std::collections::BTreeSet<&str> = refinement.abstract_internal_names().collect();
    let mut expanded = 0_u64;
    let mut paths = Vec::new();
    let mut expansions = std::collections::BTreeMap::<
        Vec<u8>,
        Vec<(
            Vec<u8>,
            std::sync::Arc<fsl_eval::simulation::protocol::ProtocolTransition>,
            std::sync::Arc<ProtocolCandidate>,
        )>,
    >::new();
    let mut findings = std::collections::BTreeMap::<Vec<u8>, Option<_>>::new();
    let mut closure_states =
        std::collections::BTreeMap::<Vec<u8>, std::sync::Arc<ProtocolCandidate>>::new();
    let mut closure_transitions = std::collections::BTreeMap::new();
    for seed in seeds.into_iter().map(std::sync::Arc::new) {
        let mut known = std::collections::BTreeMap::<
            Vec<u8>,
            Option<std::sync::Arc<crate::refinement::failure::ProtocolPathNode>>,
        >::new();
        let mut queue = std::collections::VecDeque::new();
        let mut closure_edges = std::collections::BTreeSet::new();
        let mut closure_paths = Vec::new();
        let seed_candidate = seed.candidates.last().unwrap_or(&seed.start);
        let seed_key = protocol_key(system, seed_candidate, ctx)?;
        closure_states
            .entry(seed_key.clone())
            .or_insert_with(|| std::sync::Arc::new(seed_candidate.clone()));
        known.insert(seed_key.clone(), None);
        queue.push_back(seed_key.clone());
        while let Some(key) = queue.pop_front() {
            if !known.contains_key(&key) {
                return Err(Box::new(refinement_step(
                    "protocol-closure-queue-has-candidate",
                )));
            }
            let state = known
                .get(&key)
                .and_then(Option::as_ref)
                .map(|predecessor| &predecessor.candidate)
                .or_else(|| closure_states.get(&key))
                .ok_or_else(|| Box::new(refinement_step("protocol-closure-queue-has-candidate")))?
                .clone();
            if !expansions.contains_key(&key) {
                let expansion = protocol_successors(system, state.as_ref(), ctx)
                    .map_err(|stop| Box::new(stop_verdict(protocol_model(system), stop)))?;
                expanded = expanded
                    .saturating_add(u64::try_from(expansion.successors.len()).unwrap_or(u64::MAX));
                if expanded > remaining_transitions {
                    return Err(Box::new(StepVerdict::Stopped(
                        ModelCheckLimit::MaxTransitions.stop_record(transition_limit, None),
                    )));
                }
                if expansion.findings.iter().any(|finding| {
                    matches!(finding, ModelFinding::ProtocolExpressionUndetermined { .. })
                }) {
                    return Err(Box::new(StepVerdict::Undetermined(
                        Undetermined::UndecidedSuccessor,
                    )));
                }
                let finding = expansion.findings.iter().find_map(|finding| {
                    let ModelFinding::ContractUndetermined {
                        transition, clause, ..
                    } = finding
                    else {
                        return None;
                    };
                    Some((transition.clone(), clause.clone()))
                });
                let mut closure_successors = Vec::new();
                for (transition, post) in expansion.successors {
                    let Some(class) = protocol_class(system, &transition) else {
                        continue;
                    };
                    if !internal.contains(class.as_str()) {
                        continue;
                    }
                    let post_key = protocol_key(system, &post, ctx)?;
                    let transition_key = protocol_transition_key(system, &transition)
                        .map_err(|_| Box::new(refinement_step("protocol-transition-encodes")))?;
                    let edge_key = (key.clone(), transition_key.clone(), post_key.clone());
                    let shared_transition = closure_transitions
                        .entry(edge_key)
                        .or_insert_with(|| std::sync::Arc::new(transition))
                        .clone();
                    let shared_candidate = closure_states
                        .entry(post_key.clone())
                        .or_insert_with(|| std::sync::Arc::new(post))
                        .clone();
                    if u64::try_from(closure_states.len()).unwrap_or(u64::MAX)
                        > protocol_model(system).max_candidates()
                    {
                        return Err(Box::new(StepVerdict::Stopped(
                            ModelCheckLimit::MaxCandidates
                                .stop_record(protocol_model(system).max_candidates(), None),
                        )));
                    }
                    reserve(&mut closure_successors, 1)
                        .map_err(|stop| Box::new(stop_verdict(protocol_model(system), stop)))?;
                    closure_successors.push((transition_key, shared_transition, shared_candidate));
                }
                findings.insert(key.clone(), finding);
                expansions.insert(key.clone(), closure_successors);
            }
            let closure_finding = findings
                .get(&key)
                .ok_or_else(|| Box::new(refinement_step("protocol-closure-finding-is-cached")))?;
            if let Some((transition, clause)) = closure_finding {
                let transition = transition.clone();
                let clause = clause.clone();
                let path = crate::refinement::failure::ProtocolPathRef {
                    seed: seed.clone(),
                    tail: known.get(&key).and_then(Clone::clone),
                };
                let trace = ProtocolPathRef::to_trace(&path);
                return Err(Box::new(StepVerdict::ProtocolContractUndetermined {
                    candidate: Box::new(state.as_ref().clone()),
                    transition,
                    clause,
                    trace: Box::new(trace),
                }));
            }
            let closure_successors = expansions
                .get(&key)
                .ok_or_else(|| Box::new(refinement_step("protocol-closure-expansion-is-cached")))?;
            for (transition_key, transition, post_candidate) in closure_successors {
                let post_key = protocol_key(system, post_candidate.as_ref(), ctx)?;
                if known.contains_key(&post_key) {
                    if !closure_edges.insert((
                        key.clone(),
                        transition_key.clone(),
                        post_key.clone(),
                    )) {
                        continue;
                    }
                    reserve(&mut closure_paths, 1)
                        .map_err(|stop| Box::new(stop_verdict(protocol_model(system), stop)))?;
                    closure_paths.push((key.clone(), transition.clone(), post_key));
                    continue;
                }
                let previous = known.get(&key).and_then(Clone::clone);
                charge_closure_path(retained, &post_key)?;
                known.insert(
                    post_key.clone(),
                    Some(std::sync::Arc::new(
                        crate::refinement::failure::ProtocolPathNode {
                            previous,
                            transition: transition.clone(),
                            candidate: post_candidate.clone(),
                            candidate_key: post_key.clone(),
                        },
                    )),
                );
                queue.push_back(post_key);
            }
        }
        reserve(&mut paths, known.len().saturating_add(closure_paths.len()))
            .map_err(|stop| Box::new(stop_verdict(protocol_model(system), stop)))?;
        for tail in known.values() {
            paths.push(crate::refinement::failure::ProtocolPathRef {
                seed: seed.clone(),
                tail: tail.clone(),
            });
        }
        for (key, transition, post_key) in closure_paths {
            let candidate = closure_states.get(&post_key).ok_or_else(|| {
                Box::new(refinement_step("protocol-closure-target-has-candidate"))
            })?;
            let previous = known.get(&key).and_then(Clone::clone);
            charge_closure_path(retained, &post_key)?;
            paths.push(crate::refinement::failure::ProtocolPathRef {
                seed: seed.clone(),
                tail: Some(std::sync::Arc::new(
                    crate::refinement::failure::ProtocolPathNode {
                        previous,
                        transition,
                        candidate: candidate.clone(),
                        candidate_key: post_key,
                    },
                )),
            });
        }
    }
    paths.sort_by(|left, right| left.endpoint_key().cmp(right.endpoint_key()));
    Ok((paths, expanded))
}

pub(crate) fn protocol_class(
    system: &AbstractProtocolSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<String> {
    class_name(system.protocol_name(), transition)
}

#[implements("FR-214-AC-8")]
fn class_name(
    protocol: &str,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<String> {
    let member = transition
        .node()
        .and_then(|node| node.rsplit('/').next())
        .map(str::to_owned);
    Some(match transition.kind() {
        StepKind::Attempt
        | StepKind::Recommend
        | StepKind::Event
        | StepKind::Send
        | StepKind::Receive
        | StepKind::Timeout
        | StepKind::Finish
        | StepKind::Fence => {
            format!("{protocol}::{}", member?)
        }
        StepKind::Fork => format!("fork {protocol}::{}", member?),
        StepKind::Join => format!("join {protocol}::{}", member?),
        // A transition's template name already carries its protocol.
        StepKind::CAttempt => transition.template()?.to_owned(),
        StepKind::CEnd => format!("cend {}", transition.template()?),
        StepKind::CFail => format!("cfail {}", transition.template()?),
        StepKind::CTimeout => format!("ctimeout {}", transition.template()?),
        StepKind::CExpire => format!("cexpire {}", transition.template()?),
        StepKind::Duplicate => format!("duplicate {}", transition.channel_queue()?.0),
        StepKind::Lose => format!("lose {}", transition.channel_queue()?.0),
        StepKind::Spawn => format!("spawn {protocol}::{}", transition.role_instance()?.0),
        StepKind::Retire => format!("retire {protocol}::{}", transition.role_instance()?.0),
        StepKind::Activate => format!("activate {protocol}"),
        StepKind::Memory => format!("memory {}", transition.memory_step()?.step),
    })
}

/// The first undefined and the first undetermined outcome of the step-row
/// arguments, the history updates and the post-state's rows, in reading
/// order. Of the row outcomes the first undefined one outranks the first
/// undetermined one (FSpec FR-377 "Failure precedence").
#[derive(Default)]
struct Soft {
    undefined: Option<StepVerdict>,
    undetermined: Option<StepVerdict>,
}

impl Soft {
    /// Keep `verdict` if it is a row outcome; hand back any other verdict,
    /// which ends the check at once.
    fn record(&mut self, verdict: StepVerdict) -> Result<(), StepVerdict> {
        let slot = match verdict {
            StepVerdict::Undefined(_) => &mut self.undefined,
            StepVerdict::Undetermined(_) => &mut self.undetermined,
            other => return Err(other),
        };
        slot.get_or_insert(verdict);
        Ok(())
    }

    fn first(self) -> Option<StepVerdict> {
        self.undefined.or(self.undetermined)
    }
}

/// A verdict for an `ExpansionFailure` of `system`. A kernel stop or a refused
/// allocation is carried whole in [`StepVerdict::NativeConstruction`], the
/// one variant that holds the stop itself, and is never a verdict; the
/// candidate bound is a [`StepVerdict::Stopped`] naming the limit and its
/// value; a broken invariant is a fault.
pub(crate) fn stop_verdict(system: &ModelSystem<'_>, stop: ExpansionFailure) -> StepVerdict {
    match stop {
        ExpansionFailure::Stopped(record) if record.setting == Some("expansion.max_candidates") => {
            StepVerdict::Stopped(record)
        }
        ExpansionFailure::Stopped(_) | ExpansionFailure::Allocation { .. } => {
            StepVerdict::NativeConstruction(stop)
        }
        ExpansionFailure::Fault(_) | ExpansionFailure::NativePredicateProvider(_) => refinement_step("system-invariant"),
    }
}

/// The verdict that carries the kernel `stop` whole, as [`stop_verdict`]
/// carries it.
fn carried_verdict(stop: Stop) -> StepVerdict {
    StepVerdict::NativeConstruction(ExpansionFailure::from_stop(stop))
}

/// A verdict for a kernel `stop` of `system`, carried as [`stop_verdict`]
/// carries it.
fn kernel_verdict(system: &ModelSystem<'_>, stop: Stop) -> StepVerdict {
    stop_verdict(system, ExpansionFailure::from_stop(stop))
}

/// A verdict for an `ExpansionFailure` of an evaluation whose own failure is the
/// broken invariant `invariant`: a carried stop stays the stop.
fn evaluation_verdict(
    system: &ModelSystem<'_>,
    stop: ExpansionFailure,
    invariant: &'static str,
) -> StepVerdict {
    match stop {
        ExpansionFailure::Stopped(_) | ExpansionFailure::Allocation { .. } => {
            stop_verdict(system, stop)
        }
        ExpansionFailure::Fault(_) | ExpansionFailure::NativePredicateProvider(_) => refinement_step(invariant),
    }
}

/// A verdict for a state key `error` of `system`: an encoding refusal is the
/// broken invariant `invariant`, and a stop is carried.
fn key_verdict(
    system: &ModelSystem<'_>,
    error: StateKeyError,
    invariant: &'static str,
) -> StepVerdict {
    match error {
        StateKeyError::Encoding(_) => refinement_step(invariant),
        StateKeyError::Stopped(stop) => stop_verdict(system, ExpansionFailure::Stopped(stop)),
        StateKeyError::NotAStop(failure) => stop_verdict(system, crate::state_key_failure(failure)),
    }
}

/// The canonical state key bytes of `state` in `system`.
///
/// # Errors
///
/// [`key_verdict`]'s verdict.
fn key_bytes(
    system: &ModelSystem<'_>,
    state: &ModelState,
    ctx: &EvalContext<'_>,
    invariant: &'static str,
) -> Result<Vec<u8>, StepVerdict> {
    system
        .state_key_of(state, ctx)
        .map(|(bytes, _)| bytes)
        .map_err(|error| key_verdict(system, error, invariant))
}

/// A copy of each of `values` under the route's bounds.
fn copied_values(values: &[Value], ctx: &EvalContext<'_>) -> Result<Vec<Value>, ExpansionFailure> {
    let mut copied = Vec::new();
    reserve(&mut copied, values.len())?;
    for value in values {
        copied.push(value.checked_copy(ctx.bounds())?);
    }
    Ok(copied)
}

/// The receiver and arguments of `resolved` as row bindings, each argument
/// copied under the route's bounds.
fn step_bindings(
    resolved: &ResolvedStep,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Value>, ExpansionFailure> {
    let mut bindings = Vec::new();
    reserve(&mut bindings, resolved.arguments.len().saturating_add(1))?;
    bindings.push(Value::Reference(resolved.receiver.clone()));
    for argument in &resolved.arguments {
        bindings.push(argument.checked_copy(ctx.bounds())?);
    }
    Ok(bindings)
}

#[implements("FR-142-AC-9")]
#[implements("FR-214-AC-8", "FR-149-AC-14")]
fn decide_step(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    abstract_successors: &mut u64,
    product: StepProduct,
    ctx: &mut EvalContext<'_>,
) -> StepVerdict {
    let StepProduct {
        allow_protocol_node,
        merge_candidate_states,
    } = product;
    let Some(before) = pre.abstract_states.first() else {
        return refinement_step("a-position-holds-an-abstract-state");
    };
    let row = match step.transition {
        None => None,
        Some(transition) => match step_row(refinement, concrete_system, transition) {
            Some(row) => Some(row),
            None => return refinement_step("every-concrete-operation-has-a-step-row"),
        },
    };
    let applies = matches!(
        row.map(|row| row.target()),
        Some(StepTarget::Abstract { .. })
    ) || (allow_protocol_node
        && matches!(row.map(|row| row.target()), Some(StepTarget::Node { .. })));
    // The step's receiver and arguments, found when a row or an update reads
    // them.
    let mut resolved = None;
    if let Some(transition) = step
        .transition
        .and_then(ConcreteTransition::applied_application)
    {
        let Ok(updates) = has_update(refinement, transition) else {
            return refinement_step("an-operation-has-an-identity-text");
        };
        if applies || updates {
            resolved = match concrete_system.resolve_step(&pre.concrete, transition, step.post, ctx)
            {
                Ok(Some(found)) => Some(found),
                Ok(None) => return refinement_step("concrete-step-names-an-argument-vector"),
                Err(stop) => return stop_verdict(concrete_system, stop),
            };
        }
    }
    // Every receiver and argument of the row is read at the pre-state, the
    // history updates are evaluated and every row of the post-state is
    // mapped, in that order; the first undefined outcome of them outranks
    // the first undetermined one.
    let mut soft = Soft::default();
    let mut arguments = None;
    if applies && row.is_some_and(|row| matches!(row.target(), StepTarget::Abstract { .. })) {
        let Some(row) = row else {
            return refinement_step("an-abstract-row-and-resolved-step-exist");
        };
        match evaluate_arguments(
            refinement,
            (concrete_system, abstract_system),
            pre,
            step,
            (row, resolved.as_ref()),
            ctx,
        ) {
            Ok((evaluated, found)) => {
                arguments = evaluated;
                soft = found;
            }
            Err(verdict) => return verdict,
        }
    }
    let advanced = match advance(
        refinement,
        concrete_system,
        &pre.history,
        (&pre.concrete, step.post),
        step.transition
            .and_then(ConcreteTransition::applied_application)
            .zip(resolved.as_ref()),
        ctx,
    ) {
        Ok(advanced) => advanced,
        Err(MapError::Failed(failure)) => {
            return mapping_verdict(
                || state_key(concrete_system, step.post.state(), ctx),
                step.position,
                *failure,
            );
        }
        Err(MapError::Stopped(stop)) => return stop_verdict(concrete_system, stop),
    };
    for failure in advanced.outcomes.into_failures() {
        let verdict = mapping_verdict(
            || state_key(concrete_system, step.post.state(), ctx),
            step.position,
            failure,
        );
        if let Err(ended) = soft.record(verdict) {
            return ended;
        }
    }
    let history = advanced.values;
    // A row that reads a field whose update failed finds no value there, so
    // it is undetermined and the update's own outcome decides in the read
    // order.
    let mapped = match map_state(
        refinement,
        concrete_system,
        abstract_system,
        step.post.state(),
        &history,
        ctx,
    ) {
        Ok(Ok(mapped)) => Some(mapped),
        Ok(Err(failure)) => {
            let verdict = mapping_verdict(
                || state_key(concrete_system, step.post.state(), ctx),
                step.position,
                failure,
            );
            if let Err(ended) = soft.record(verdict) {
                return ended;
            }
            None
        }
        Err(stop) => return stop_verdict(concrete_system, stop),
    };
    if let Some(verdict) = soft.first() {
        return verdict;
    }
    let Some(mapped) = mapped else {
        return refinement_step("a-mapping-gives-a-state-or-a-verdict");
    };
    let after_key = match key_bytes(
        abstract_system,
        &mapped.visible,
        ctx,
        "mapped-state-encodes",
    ) {
        Ok(key) => key,
        Err(verdict) => return verdict,
    };
    let before_key = match key_bytes(
        abstract_system,
        &visible_part(refinement, before),
        ctx,
        "mapped-state-encodes",
    ) {
        Ok(key) => key,
        Err(verdict) => return verdict,
    };
    let stuttered = after_key == before_key;
    let hidden = !mapped.hidden.is_empty();
    // A position after the step is made once, on the path that passes, so
    // the history moves into it.
    let pass_with_states = move |taken, states: Vec<ModelState>| {
        passes(
            RefinementPosition {
                concrete_protocol: None,
                concrete: step.post.state().clone(),
                history,
                candidate_clock_blocks: (0..states.len()).collect(),
                abstract_states: states,
                abstract_protocol_states: Vec::new(),
            },
            taken,
        )
    };
    let Some(row) = row else {
        let taken = if hidden {
            match candidate_stutters(abstract_system, &pre.abstract_states, ctx) {
                Ok(steps) => Taken::CandidateSteps(steps),
                Err(verdict) => return verdict,
            }
        } else {
            Taken::Stutter
        };
        return stutter(step, stuttered, || {
            pass_with_states(taken, pre.abstract_states.clone())
        });
    };
    match row.target() {
        StepTarget::Stutter => {
            let taken = if hidden {
                match candidate_stutters(abstract_system, &pre.abstract_states, ctx) {
                    Ok(steps) => Taken::CandidateSteps(steps),
                    Err(verdict) => return verdict,
                }
            } else {
                Taken::Stutter
            };
            stutter(step, stuttered, || {
                pass_with_states(taken, pre.abstract_states.clone())
            })
        }
        StepTarget::Any => {
            if stuttered && !hidden {
                return pass_with_states(Taken::Stutter, pre.abstract_states.clone());
            }
            // The members after the step: the set itself for a stutter, and
            // every successor of a member whose visible part is the mapped
            // one.
            let mut next: Vec<ModelState> = if stuttered {
                pre.abstract_states.clone()
            } else {
                Vec::new()
            };
            let mut matched = Vec::new();
            let mut candidate_steps = Vec::new();
            if hidden && stuttered {
                candidate_steps =
                    match candidate_stutters(abstract_system, &pre.abstract_states, ctx) {
                        Ok(steps) => steps,
                        Err(verdict) => return verdict,
                    };
            }
            let mut undecided = false;
            let completed = match completions(abstract_system, &mapped, ctx) {
                Ok(states) => states,
                Err(verdict) => return verdict,
            };
            // A completion with no key names no candidate; a stop is carried.
            let mut mapped_keys: Vec<fsl_eval::simulation::StateKey> = Vec::new();
            if let Err(stop) = reserve(&mut mapped_keys, completed.len()) {
                return stop_verdict(abstract_system, stop);
            }
            for state in &completed {
                match abstract_system.state_key_of(state, ctx) {
                    Ok((bytes, _)) => mapped_keys
                        .push(fsl_eval::simulation::StateKey::from_canonical_bytes(bytes)),
                    Err(StateKeyError::Encoding(_)) => {}
                    Err(StateKeyError::Stopped(stop)) => {
                        return stop_verdict(abstract_system, ExpansionFailure::Stopped(stop));
                    }
                    Err(StateKeyError::NotAStop(failure)) => {
                        return stop_verdict(abstract_system, crate::state_key_failure(failure));
                    }
                }
            }
            for (pre_candidate, candidate) in pre.abstract_states.iter().enumerate() {
                let expansion = match abstract_system.expand_state(candidate, ctx) {
                    Ok(expansion) => expansion,
                    Err(stop) => return stop_verdict(abstract_system, stop),
                };
                *abstract_successors = abstract_successors
                    .saturating_add(u64::try_from(expansion.successors.len()).unwrap_or(u64::MAX));
                for (transition, successor) in &expansion.successors {
                    let visible = visible_part(refinement, successor.state());
                    match abstract_system.state_key_of(&visible, ctx) {
                        Ok((key, _)) if key == after_key => {
                            matched.push(transition.clone());
                            if hidden {
                                let keys = key_bytes(
                                    abstract_system,
                                    candidate,
                                    ctx,
                                    "candidate-state-encodes",
                                )
                                .and_then(|pre_key| {
                                    key_bytes(
                                        abstract_system,
                                        successor.state(),
                                        ctx,
                                        "candidate-state-encodes",
                                    )
                                    .map(|post_key| (pre_key, post_key))
                                });
                                let (pre_key, post_key) = match keys {
                                    Ok(keys) => keys,
                                    Err(verdict) => return verdict,
                                };
                                candidate_steps.push(CandidateStep {
                                    pre_candidate,
                                    pre_state: pre_key,
                                    transition: Some(transition.clone()),
                                    post_state: post_key,
                                    post_candidate: usize::MAX,
                                });
                            }
                            next.push(successor.state().clone());
                        }
                        Ok(_) => {}
                        Err(error) => {
                            return key_verdict(abstract_system, error, "successor-encodes");
                        }
                    }
                }
                // A contract conjunction with no value refutes (ADR-018 UE-6,
                // ADR-020 RE-5): a precondition for every candidate, a
                // postcondition for one whose visible part is the mapped one.
                let relevant_undefined = expansion.findings.iter().find_map(|finding| {
                    let contract = finding.undefined_contract()?;
                    match finding {
                        ModelFinding::ContractUndetermined { candidate, .. }
                            if candidate
                                .as_ref()
                                .is_none_or(|key| mapped_keys.contains(key)) =>
                        {
                            Some(contract)
                        }
                        _ => None,
                    }
                });
                if let Some(contract) = relevant_undefined {
                    let pre_key =
                        match key_bytes(abstract_system, candidate, ctx, "candidate-state-encodes")
                        {
                            Ok(key) => key,
                            Err(verdict) => return verdict,
                        };
                    return StepVerdict::Undefined(Box::new(UndefinedEvaluation::of_contract(
                        step.position,
                        fsl_eval::simulation::StateKey::from_canonical_bytes(pre_key),
                        contract,
                    )));
                }
                // An undecided precondition enables its successors in doubt;
                // an undecided postcondition matters only for a candidate
                // whose visible part is the mapped one.
                undecided |= expansion.findings.iter().any(|finding| {
                    matches!(
                        finding,
                        ModelFinding::ContractUndetermined { candidate, .. }
                            if candidate.as_ref().is_none_or(|key| mapped_keys.contains(key))
                    )
                });
            }
            // A successor whose contracts did not decide may be a member of
            // the set, so the set is not known (AX-2).
            if hidden && undecided {
                return StepVerdict::Undetermined(Undetermined::UndecidedSuccessor);
            }
            if next.is_empty() {
                if undecided {
                    return StepVerdict::Undetermined(Undetermined::UndecidedSuccessor);
                }
                return fails(RefinementFailure::NoAbstractMatch {
                    position: step.position,
                });
            }
            let next = match if hidden && merge_candidate_states {
                sorted_merged_candidates(abstract_system, next, &mut candidate_steps, ctx)
            } else if hidden {
                sorted_with_duplicate_candidates(abstract_system, next, &candidate_steps, ctx)
            } else {
                sorted(abstract_system, next, ctx)
            } {
                Ok(next) => next,
                Err(verdict) => return verdict,
            };
            if hidden && !merge_candidate_states {
                if let Err(verdict) =
                    assign_post_candidates(abstract_system, &next, &mut candidate_steps, ctx)
                {
                    return verdict;
                }
            }
            if stuttered {
                return if hidden {
                    pass_with_states(Taken::CandidateSteps(candidate_steps), next)
                } else {
                    pass_with_states(Taken::Stutter, next)
                };
            }
            if hidden {
                return pass_with_states(Taken::CandidateSteps(candidate_steps), next);
            }
            match canonical(abstract_system, matched) {
                Ok(matched) => pass_with_states(Taken::Abstract(matched), next),
                Err(verdict) => verdict,
            }
        }
        StepTarget::Node { .. } => {
            if !allow_protocol_node {
                return refinement_step("a-protocol-node-row-needs-a-protocol-abstract-subject");
            }
            let candidates = match completions(abstract_system, &mapped, ctx) {
                Ok(candidates) => candidates,
                Err(verdict) => return verdict,
            };
            match sorted(abstract_system, candidates, ctx) {
                Ok(candidates) => pass_with_states(Taken::Abstract(Vec::new()), candidates),
                Err(verdict) => verdict,
            }
        }
        StepTarget::Abstract { operation, .. } => {
            let Some(arguments) = arguments else {
                return refinement_step("an-abstract-row-evaluates-its-arguments");
            };
            judge_operation(
                abstract_system,
                (&pre.abstract_states, &mapped),
                AbstractCall {
                    operation,
                    arguments,
                },
                step,
                (abstract_successors, merge_candidate_states),
                pass_with_states,
                ctx,
            )
        }
    }
}

/// RS-3: the step passes when the mapped state is unchanged.
fn stutter(
    step: &ConcreteStep<'_>,
    stuttered: bool,
    passes: impl FnOnce() -> StepVerdict,
) -> StepVerdict {
    if stuttered {
        passes()
    } else {
        fails(RefinementFailure::StutterChanged {
            position: step.position,
        })
    }
}

fn candidate_stutters(
    abstract_system: &ModelSystem<'_>,
    candidates: &[ModelState],
    ctx: &EvalContext<'_>,
) -> Result<Vec<CandidateStep>, StepVerdict> {
    candidates
        .iter()
        .enumerate()
        .map(|(pre_candidate, candidate)| {
            let key = key_bytes(abstract_system, candidate, ctx, "candidate-state-encodes")?;
            Ok(CandidateStep {
                pre_candidate,
                pre_state: key.clone(),
                transition: None,
                post_state: key,
                post_candidate: pre_candidate,
            })
        })
        .collect()
}

/// Match the selected protocol member first. Only actual attempts can
/// inherit an operation row. Outcome transitions can also carry an
/// application but never inherit its mapping.
#[implements("FR-214-AC-8", "FR-149-AC-14")]
pub(crate) fn step_row<'r>(
    refinement: &'r dyn RefinementRead,
    concrete: &ModelSystem<'_>,
    transition: &ConcreteTransition,
) -> Option<&'r dyn StepMapping> {
    if let ConcreteTransition::Protocol(step) = transition {
        if let Some(row) = protocol_row(refinement, concrete, step) {
            return Some(row);
        }
        if !matches!(step.kind(), StepKind::Attempt | StepKind::CAttempt) {
            return None;
        }
    }
    let operation = transition.application()?;
    refinement.steps().find(|row| {
        let Some(CheckedStepClass::Operation(key)) = row.class() else {
            return false;
        };
        operation_identity_text(key).is_ok_and(|text| text == operation.operation())
    })
}

#[implements("FR-214-AC-8", "FR-149-AC-14")]
fn protocol_row<'r>(
    refinement: &'r dyn RefinementRead,
    concrete: &ModelSystem<'_>,
    step: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<&'r dyn StepMapping> {
    use super::read::vocabulary::RefinementMemberView;
    use filament_checked::model::refinement::{
        CheckedChannelStepKind as Channel, CheckedMemoryStepKind as Memory,
        CheckedProtocolStepKind as Node, CheckedRoleStepKind as Role, CheckedStepClass as Class,
    };
    let selected = refinement.concrete_protocol()?;
    if let RefinementMemberView::Package(package) = refinement.member_view() {
        let class = class_name(package.concrete_protocol_name.as_deref()?, step)?;
        return package
            .steps
            .iter()
            .find(|row| row.class.is_none() && row.source_class == class)
            .map(|row| row as &dyn StepMapping);
    }
    let checked = concrete.input().source_package()?.checked();
    let protocol = checked
        .protocols()
        .iter()
        .find(|protocol| protocol.node() == Some(selected))?;
    let member = step.node().and_then(|node| node.rsplit('/').next());
    let template = step.template().and_then(|name| name.rsplit("::").next());
    let node_matches = |id| {
        protocol
            .controls()
            .control(id)
            .is_some_and(|control| member == Some(control.name()))
    };
    refinement
        .steps()
        .find(|row| match (step.kind(), row.class()) {
            (StepKind::Attempt, Some(Class::AttemptNode(id))) => node_matches(*id),
            (
                kind,
                Some(Class::ProtocolNode {
                    kind: Node::Event,
                    node,
                }),
            ) => {
                use filament_semantic_value::protocol::ProtocolNodeKind;
                node_matches(*node)
                    && protocol.controls().control(*node).is_some_and(|control| {
                        let expected = if control.kind() == ProtocolNodeKind::Fence {
                            StepKind::Fence
                        } else if protocol
                            .recommendations()
                            .iter()
                            .any(|rec| rec.declaration() == node.index())
                        {
                            StepKind::Recommend
                        } else {
                            StepKind::Event
                        };
                        kind == expected
                    })
            }
            (
                StepKind::Finish,
                Some(Class::ProtocolNode {
                    kind: Node::Finish,
                    node,
                }),
            ) => protocol
                .finish()
                .is_some_and(|(id, name)| id == *node && member == Some(name)),
            (
                kind,
                Some(Class::ProtocolNode {
                    kind: expected,
                    node,
                }),
            ) => {
                node_matches(*node)
                    && matches!(
                        (kind, expected),
                        (StepKind::Send, Node::Send)
                            | (StepKind::Receive, Node::Receive)
                            | (StepKind::Fork, Node::Fork)
                            | (StepKind::Join, Node::Join)
                            | (StepKind::Timeout, Node::Timeout)
                    )
            }
            (StepKind::CAttempt, Some(Class::CompensationAttempt(name)))
            | (StepKind::CEnd, Some(Class::CompensationEnd(name)))
            | (StepKind::CFail, Some(Class::CompensationFail(name)))
            | (StepKind::CTimeout, Some(Class::CompensationTimeout(name)))
            | (StepKind::CExpire, Some(Class::CompensationExpire(name))) => {
                template == Some(name.as_str())
            }
            (
                StepKind::Duplicate,
                Some(Class::Channel {
                    kind: Channel::Duplicate,
                    channel,
                }),
            )
            | (
                StepKind::Lose,
                Some(Class::Channel {
                    kind: Channel::Lose,
                    channel,
                }),
            ) => step.channel_queue().is_some_and(|(name, _)| {
                name.rsplit_once("::") == Some((protocol.name(), channel.as_str()))
            }),
            (
                StepKind::Spawn,
                Some(Class::Role {
                    kind: Role::Spawn,
                    role,
                }),
            )
            | (
                StepKind::Retire,
                Some(Class::Role {
                    kind: Role::Retire,
                    role,
                }),
            ) => step
                .role_instance()
                .is_some_and(|(name, _, _)| name == role),
            (StepKind::Activate, Some(Class::Trigger)) => true,
            (StepKind::Memory, Some(Class::MemoryStep(kind))) => {
                step.memory_step().is_some_and(|identity| {
                    matches!(
                        (kind, identity.step),
                        (Memory::Drain, "drain") | (Memory::Flush, "flush")
                    )
                })
            }
            _ => false,
        })
}

/// The effective fields of a protocol record are positional bindings.
/// A plain operation instead binds receiver followed by arguments.
#[implements("FR-214-AC-7")]
fn row_bindings(
    refinement: &dyn RefinementRead,
    row: &dyn StepMapping,
    step: &ConcreteStep<'_>,
    resolved: Option<&ResolvedStep>,
    (system, ctx): (&ModelSystem<'_>, &EvalContext<'_>),
) -> Result<(DeclarationKey, Vec<Value>), StepVerdict> {
    let copy = |value: &Value| {
        value
            .checked_copy(ctx.bounds())
            .map_err(|stop| kernel_verdict(system, stop))
    };
    if let Some(CheckedStepClass::Operation(key)) = row.class() {
        let resolved = resolved.ok_or_else(|| refinement_step("an-operation-row-resolves"))?;
        let values = step_bindings(resolved, ctx).map_err(|stop| stop_verdict(system, stop))?;
        return Ok((key.clone(), values));
    }
    let Some(ConcreteTransition::Protocol(transition)) = step.transition else {
        return Err(refinement_step("a-protocol-row-has-a-protocol-transition"));
    };
    let key = if let Some(applied) = resolved {
        applied.operation.clone()
    } else {
        DeclarationKey {
            package: refinement.concrete_model().to_owned(),
            node: transition
                .node()
                .or_else(|| transition.template())
                .ok_or_else(|| refinement_step("a-bound-protocol-row-names-a-node"))?
                .to_owned(),
        }
    };
    let mut values = Vec::new();
    match transition.binder_record() {
        Some(Value::Composite(record)) => {
            reserve(&mut values, record.slots().len())
                .map_err(|stop| stop_verdict(system, stop))?;
            for field in record.slots() {
                match field {
                    filament_exact::FieldValue::Present(value) => values.push(copy(value)?),
                    _ => return Err(refinement_step("a-bound-protocol-argument-has-a-value")),
                }
            }
        }
        Some(value) => {
            reserve(&mut values, 1).map_err(|stop| stop_verdict(system, stop))?;
            values.push(copy(value)?);
        }
        None => {
            if let Some(operation) = resolved {
                values =
                    step_bindings(operation, ctx).map_err(|stop| stop_verdict(system, stop))?;
            }
        }
    }
    Ok((key, values))
}

/// FR-379: build the exact visible observation label of an admitted protocol
/// transition, including its complete typed binder record.
#[implements("FR-148-AC-11")]
pub fn protocol_observation_label(
    protocol: &AbstractProtocolSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Result<super::failure::ObservationLabel, InternalFault> {
    let step = protocol_class(protocol, transition)
        .ok_or_else(|| InternalFault::new("refinement-relation", "protocol-class-exists"))?;
    let binder = protocol_binder_record_json(protocol, transition)
        .map_err(|_| InternalFault::new("refinement-relation", "protocol-binder-record-encodes"))?;
    let fields = match binder {
        None => Vec::new(),
        Some(value) => match value.get("fields").and_then(serde_json::Value::as_array) {
            Some(entries) => entries
                .iter()
                .map(|entry| {
                    let field = entry
                        .get("name")
                        .and_then(serde_json::Value::as_str)
                        .ok_or_else(|| {
                            InternalFault::new("refinement-relation", "binder-field-has-name")
                        })?;
                    let value = entry.get("value").cloned().ok_or_else(|| {
                        InternalFault::new("refinement-relation", "binder-field-has-value")
                    })?;
                    Ok(super::failure::ObservationField {
                        field: field.to_owned(),
                        value,
                    })
                })
                .collect::<Result<Vec<_>, InternalFault>>()?,
            None => {
                let names = protocol_binder_names(protocol, transition).ok_or_else(|| {
                    InternalFault::new("refinement-relation", "scalar-binder-has-checked-node")
                })?;
                let [field] = names.as_slice() else {
                    return Err(InternalFault::new(
                        "refinement-relation",
                        "scalar-binder-has-one-checked-name",
                    ));
                };
                vec![super::failure::ObservationField {
                    field: field.clone(),
                    value,
                }]
            }
        },
    };
    Ok(super::failure::ObservationLabel {
        step,
        binder: fields,
    })
}

/// Check the protocol-only refusal-set and terminal-success relations at
/// `position`. `edges` are the already-checked outgoing concrete edges of
/// that product state; a `None` transition is the synthetic terminal stutter
/// and is not a concrete enabled action.
#[implements("FR-148-AC-11")]
#[implements("FR-145-AC-10")]
#[allow(
    clippy::too_many_arguments,
    reason = "both independent subjects and the recorded relation are required"
)]
pub fn check_protocol_state_relations(
    refinement: &dyn RefinementRead,
    concrete: &ModelSystem<'_>,
    protocol: &AbstractProtocolSystem<'_>,
    position: &RefinementPosition,
    concrete_state: &ModelSimState,
    edges: &[fsl_replay_base::certificate::simulation::vocabulary::CertifiedEdge],
    position_index: u64,
    recorded: &RefinementFailure,
    concrete_protocol: Option<&AbstractProtocolSystem<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ProtocolStateRelation, ProtocolRelationError> {
    use fsl_eval::simulation::model::TerminalClass;
    use std::collections::{BTreeMap, BTreeSet};

    let internal: BTreeSet<&str> = refinement.abstract_internal_names().collect();
    let mut concrete_stable = true;
    let mut concrete_visible = BTreeSet::<Vec<u8>>::new();
    for edge in edges {
        let Some(transition) = &edge.transition else {
            continue;
        };
        let row = step_row(refinement, concrete, transition);
        if row.is_some_and(|row| matches!(row.target(), StepTarget::Stutter | StepTarget::Any)) {
            concrete_stable = false;
        }
        let mut record_visible =
            |transition: &fsl_eval::simulation::protocol::ProtocolTransition| {
                let class = protocol_class(protocol, transition).ok_or_else(|| {
                    ProtocolRelationError::Fault(InternalFault::new(
                        "refinement-relation",
                        "protocol-transition-has-class",
                    ))
                })?;
                if internal.contains(class.as_str())
                    || transition.kind() == fsl_eval::simulation::protocol::StepKind::Finish
                {
                    return Ok(());
                }
                let label = protocol_observation_label(protocol, transition)
                    .map_err(ProtocolRelationError::Fault)?;
                let encoded = serde_json::to_vec(&label).map_err(|_| {
                    ProtocolRelationError::Fault(InternalFault::new(
                        "refinement-relation",
                        "protocol-observation-label-encodes",
                    ))
                })?;
                concrete_visible.insert(encoded);
                Ok(())
            };
        match &edge.taken {
            Taken::Protocol(transitions) => {
                for transition in transitions {
                    record_visible(transition)?;
                }
            }
            Taken::ProtocolTraces(traces) => {
                for trace in traces {
                    for transition in &trace.transitions {
                        record_visible(transition)?;
                    }
                }
            }
            Taken::ProtocolPathRefs(paths) => {
                for path in paths {
                    for node in
                        std::iter::successors(path.tail.as_deref(), |node| node.previous.as_deref())
                    {
                        record_visible(&node.transition)?;
                    }
                    for transition in &path.seed.transitions {
                        record_visible(transition)?;
                    }
                }
            }
            Taken::Stutter | Taken::Abstract(_) | Taken::CandidateSteps(_) | Taken::Failing => {}
        }
    }
    let mut stable_candidates = Vec::new();
    let mut candidate_labels = Vec::new();
    let mut candidate_success = Vec::new();
    let candidates = position.abstract_protocol_states.len();
    reserve(&mut stable_candidates, candidates)
        .and_then(|()| reserve(&mut candidate_labels, candidates))
        .and_then(|()| reserve(&mut candidate_success, candidates))
        .map_err(ProtocolRelationError::Expansion)?;
    let mut expanded = 0_u64;
    for candidate in &position.abstract_protocol_states {
        let Some((expansion, terminal)) =
            protocol_successors_and_terminal(protocol, candidate, ctx)
                .map_err(ProtocolRelationError::Expansion)?
        else {
            return Err(ProtocolRelationError::Fault(InternalFault::new(
                "refinement-relation",
                "candidate-belongs-to-admitted-system",
            )));
        };
        expanded =
            expanded.saturating_add(u64::try_from(expansion.successors.len()).unwrap_or(u64::MAX));
        if expansion
            .findings
            .iter()
            .any(ModelFinding::leaves_successors_undecided)
        {
            return Ok(ProtocolStateRelation::Undetermined { expanded });
        }
        let mut labels = BTreeMap::<Vec<u8>, super::failure::ObservationLabel>::new();
        let mut stable = true;
        for (transition, _) in &expansion.successors {
            // Finishing establishes the protocol's terminal classification;
            // it is not an observable action offered against a concrete step.
            if transition.kind() == fsl_eval::simulation::protocol::StepKind::Finish {
                continue;
            }
            let Some(class) = protocol_class(protocol, transition) else {
                return Err(ProtocolRelationError::Fault(InternalFault::new(
                    "refinement-relation",
                    "protocol-transition-has-class",
                )));
            };
            if internal.contains(class.as_str()) {
                stable = false;
                continue;
            }
            let label = protocol_observation_label(protocol, transition)
                .map_err(ProtocolRelationError::Fault)?;
            let encoded = serde_json::to_vec(&label).map_err(|_| {
                ProtocolRelationError::Fault(InternalFault::new(
                    "refinement-relation",
                    "protocol-observation-label-encodes",
                ))
            })?;
            labels.entry(encoded).or_insert(label);
        }
        stable_candidates.push(stable);
        candidate_labels.push(labels);
        if stable {
            let offers_successful_finish = expansion.successors.iter().any(|(transition, _)| {
                transition.kind() == fsl_eval::simulation::protocol::StepKind::Finish
            });
            candidate_success
                .push(matches!(terminal, TerminalClass::Intended) || offers_successful_finish);
        }
    }
    let mut first_refusal = None;
    if concrete_stable && stable_candidates.iter().any(|stable| *stable) {
        let stable_indices = stable_candidates
            .iter()
            .enumerate()
            .filter_map(|(index, stable)| stable.then_some(index))
            .collect::<Vec<_>>();
        let mut qualifying = Vec::<(Vec<u8>, super::failure::ObservationLabel)>::new();
        if let Some(first) = stable_indices.first().copied() {
            for (encoded, label) in &candidate_labels[first] {
                let all_enable = stable_indices
                    .iter()
                    .all(|index| candidate_labels[*index].contains_key(encoded));
                if all_enable && !concrete_visible.contains(encoded) {
                    qualifying.push((encoded.clone(), label.clone()));
                }
            }
        }
        for (_, label) in qualifying {
            let failure = RefinementFailure::RefusalNotPermitted {
                position: position_index,
                label,
            };
            if &failure == recorded {
                return Ok(ProtocolStateRelation::Decided {
                    failure: Some(failure),
                    expanded,
                });
            }
            first_refusal.get_or_insert(failure);
        }
    }
    let has_successor = edges.iter().any(|edge| edge.transition.is_some());
    let concrete_terminal = !has_successor;
    if concrete_terminal {
        let class = match (concrete_protocol, position.concrete_protocol.as_ref()) {
            (Some(owner), Some(state)) => {
                super::protocol_system::protocol_terminal_class(owner, state, ctx)
                    .map_err(ProtocolRelationError::Expansion)?
                    .ok_or_else(|| {
                        ProtocolRelationError::Fault(InternalFault::new(
                            "refinement-relation",
                            "concrete-protocol-state-belongs-to-system",
                        ))
                    })?
            }
            _ => concrete
                .terminal_class(concrete_state, false, ctx)
                .map_err(ProtocolRelationError::Expansion)?,
        };
        let concrete_intended = match class {
            TerminalClass::Intended => true,
            TerminalClass::Deadlocked => false,
            TerminalClass::NotTerminal => {
                return Err(ProtocolRelationError::Fault(InternalFault::new(
                    "refinement-relation",
                    "a-terminal-state-is-terminal",
                )));
            }
            TerminalClass::Undefined { .. } | TerminalClass::Undecided { .. } => {
                return Ok(ProtocolStateRelation::Undetermined { expanded });
            }
        };
        let all_abstract_intended =
            !candidate_success.is_empty() && candidate_success.iter().all(|success| *success);
        let any_abstract_intended = candidate_success.iter().any(|success| *success);
        let direction = if concrete_intended && !any_abstract_intended {
            Some(super::failure::TerminalSuccessDirection::ConcreteOnly)
        } else if !concrete_intended && all_abstract_intended {
            Some(super::failure::TerminalSuccessDirection::AbstractOnly)
        } else {
            None
        };
        if let Some(direction) = direction {
            let failure = RefinementFailure::TerminalSuccessMismatch {
                position: position_index,
                direction,
            };
            if &failure == recorded || first_refusal.is_none() {
                return Ok(ProtocolStateRelation::Decided {
                    failure: Some(failure),
                    expanded,
                });
            }
        }
    }
    Ok(ProtocolStateRelation::Decided {
        failure: first_refusal,
        expanded,
    })
}

/// `identities` in canonical order (FR-101): ascending transition-identity
/// bytes.
fn canonical(
    system: &ModelSystem<'_>,
    identities: Vec<ModelTransition>,
) -> Result<Vec<ModelTransition>, StepVerdict> {
    let mut keyed = Vec::with_capacity(identities.len());
    for identity in identities {
        let key = system
            .transition_key(&identity)
            .map_err(|_| refinement_step("transition-encodes"))?;
        keyed.push((key, identity));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|later, earlier| later.0 == earlier.0);
    Ok(keyed.into_iter().map(|(_, identity)| identity).collect())
}

/// What an abstract-operation row reads at the pre-state: the abstract
/// receiver, one value for each argument (`None` is `_`) and the abstract
/// result the concrete step's result binds, when the row binds one.
struct Arguments {
    receiver: ObjectReference,
    supplied: Vec<Option<Value>>,
    result: Option<Value>,
}

/// The call an abstract-operation row makes: the abstract operation it names
/// and what it reads at the pre-state.
struct AbstractCall<'a> {
    operation: &'a DeclarationKey,
    arguments: Arguments,
}

/// RS-4: the receiver and arguments of the abstract-operation row `row`,
/// evaluated at the pre-state over the concrete step's receiver and
/// arguments (FR-141 "Abstract-operation evaluation"), with the history
/// values the pre-state holds.
#[implements("FR-141-AC-13")]
#[implements("FR-214-AC-7")]
fn evaluate_arguments(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    (row, resolved): (&dyn StepMapping, Option<&ResolvedStep>),
    ctx: &mut EvalContext<'_>,
) -> Result<(Option<Arguments>, Soft), StepVerdict> {
    let StepTarget::Abstract {
        operation,
        target_type,
        receiver,
        arguments,
        binds_result,
    } = row.target()
    else {
        return Err(refinement_step("an-abstract-row-names-an-operation"));
    };
    let observed = observed_pre(concrete_system, pre, ctx)?;
    let (concrete_operation, bindings) =
        row_bindings(refinement, row, step, resolved, (concrete_system, ctx))?;
    let object =
        resolved.and_then(|resolved| object_of(concrete_system, &pre.concrete, &resolved.receiver));
    let parameters = abstract_system.operation_parameter_types(operation);
    // The receiver lifts against the row's target type, which is a subtype of
    // the declaring type for an inherited operation (FR-141-AC-16).
    let receiver_type = target_type
        .and_then(|target| abstract_system.type_identity(target))
        .or_else(|| abstract_system.operation_declaring_type(operation))
        .map(filament_exact::ValueType::Reference);
    let evaluate = |expression: &dyn MappingExpression,
                    argument: StepArgument,
                    ctx: &mut EvalContext<'_>|
     -> Result<Value, StepVerdict> {
        let declared = match argument {
            StepArgument::Parameter(index) => parameters
                .as_ref()
                .and_then(|found| found.get(index).copied()),
            StepArgument::Receiver => receiver_type.as_ref(),
        };
        let at = MappingRowRef::Argument {
            operation: concrete_operation.clone(),
            argument,
        };
        let copied =
            copied_values(&bindings, ctx).map_err(|stop| stop_verdict(concrete_system, stop))?;
        match super::read::read_expression(expression, concrete_system, &observed, copied, ctx) {
            Err(stop) => Err(evaluation_verdict(
                concrete_system,
                stop,
                "argument-row-evaluates",
            )),
            Ok(RowReading::Value(value)) => lift_value(
                refinement,
                concrete_system,
                abstract_system,
                declared,
                value,
                ctx,
            )
            .map_err(|stop| stop_verdict(concrete_system, stop))?
            .map_err(|lifting| match lifting {
                Lifting::Unmapped(concrete_type) => StepVerdict::Undetermined(
                    Undetermined::Mapping(Box::new(MappingUndetermined {
                        row: at.clone(),
                        object: object.clone(),
                        cause: EvalFailure::UnmappedType(concrete_type),
                    })),
                ),
                Lifting::Fault => refinement_step("argument-lifts"),
            }),
            Ok(RowReading::Undefined(cause)) => {
                let bytes = key_bytes(
                    concrete_system,
                    step.post.state(),
                    ctx,
                    "post-state-encodes",
                )?;
                Err(undefined(UndefinedEvaluation {
                    site: UndefinedSite {
                        position: step.position,
                        state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(bytes),
                        locus: UndefinedLocus::Mapping(Box::new(MappingSite {
                            row: at,
                            object: object.clone(),
                        })),
                        transition: None,
                        time: None,
                    },
                    cause,
                }))
            }
            Ok(RowReading::Undetermined(outcome)) => Err(StepVerdict::Undetermined(
                Undetermined::Mapping(Box::new(MappingUndetermined {
                    row: at,
                    object: object.clone(),
                    cause: EvalFailure::Evaluation(Box::new(outcome)),
                })),
            )),
        }
    };
    let mut soft = Soft::default();
    let mut read =
        |expression: &dyn MappingExpression, argument: StepArgument, ctx: &mut EvalContext<'_>| {
            match evaluate(expression, argument, ctx) {
                Ok(value) => Ok(Some(value)),
                Err(verdict) => soft.record(verdict).map(|()| None),
            }
        };
    let receiver = read(receiver, StepArgument::Receiver, ctx)?;
    let mut supplied = Vec::new();
    reserve(&mut supplied, arguments.len()).map_err(|stop| stop_verdict(concrete_system, stop))?;
    let mut complete = receiver.is_some();
    for (index, argument) in arguments.iter().enumerate() {
        match argument {
            None => supplied.push(None),
            Some(expression) => match read(*expression, StepArgument::Parameter(index), ctx)? {
                Some(value) => supplied.push(Some(value)),
                None => complete = false,
            },
        }
    }
    let result = match resolved.and_then(|step| step.result.as_ref()) {
        Some(result) if binds_result => Some(
            result
                .checked_copy(ctx.bounds())
                .map_err(|stop| kernel_verdict(concrete_system, stop))?,
        ),
        _ => None,
    };
    let evaluated = match receiver {
        Some(Value::Reference(receiver)) if complete => Some(Arguments {
            receiver,
            supplied,
            result,
        }),
        Some(Value::Reference(_)) | None => None,
        Some(_) => return Err(refinement_step("a-receiver-row-is-a-reference")),
    };
    Ok((evaluated, soft))
}

/// The concrete pre-state of `pre` observed with the history values it holds.
///
/// # Errors
///
/// A fault verdict when the history names an object the state lacks, and the
/// verdict that carries a stop.
fn observed_pre(
    concrete_system: &ModelSystem<'_>,
    pre: &RefinementPosition,
    ctx: &EvalContext<'_>,
) -> Result<fsl_eval::simulation::model::StateObservation, StepVerdict> {
    let history = environment(&pre.history, concrete_system, &pre.concrete, ctx).map_err(
        |error| match error {
            MapError::Failed(_) => refinement_step("pre-history-names-its-objects"),
            MapError::Stopped(stop) => stop_verdict(concrete_system, stop),
        },
    )?;
    concrete_system
        .observe_with_history(&pre.concrete, history, ctx)
        .map_err(|stop| evaluation_verdict(concrete_system, stop, "pre-state-observes"))
}

/// The stop a verdict carries, if it carries one: the verdict of a step that
/// has no arguments to report is otherwise no answer.
fn carried_stop(verdict: StepVerdict) -> Result<(), ExpansionFailure> {
    match verdict {
        StepVerdict::NativeConstruction(stop) => Err(stop),
        _ => Ok(()),
    }
}

/// FSpec FR-485 "Counterexample": the abstract operation's arguments of the
/// step row that maps `step`, in the abstract operation's parameter order,
/// as the row's argument expressions take them at the concrete pre-state. A
/// `_` argument is recorded and never quantified over: it takes the first
/// value of its parameter's domain over the objects of the abstract
/// pre-state. When that pre-state is empty because the first concrete state
/// does not map, its objects are lifted by key through the refinement object
/// row selected by the parameter's declared type. `None` when the row applies
/// no abstract operation or an argument has no value.
///
/// # Errors
///
/// A stop of the route, carried whole.
#[implements("FSpec-FR-485-AC-21")]
pub fn abstract_step_arguments(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<(DeclarationKey, Vec<Value>)>, ExpansionFailure> {
    let Some(transition) = step.transition else {
        return Ok(None);
    };
    let Some(row) = step_row(refinement, concrete_system, transition) else {
        return Ok(None);
    };
    let StepTarget::Abstract { operation, .. } = row.target() else {
        return Ok(None);
    };
    let Some(application) = transition.applied_application() else {
        return Ok(None);
    };
    let Some(resolved) =
        concrete_system.resolve_step(&pre.concrete, application, step.post, ctx)?
    else {
        return Ok(None);
    };
    let arguments = match evaluate_arguments(
        refinement,
        (concrete_system, abstract_system),
        pre,
        step,
        (row, Some(&resolved)),
        ctx,
    ) {
        Ok((Some(arguments), _)) => arguments,
        Ok((None, _)) => return Ok(None),
        Err(verdict) => return carried_stop(verdict).map(|()| None),
    };
    let Some(parameters) = abstract_system.operation_parameter_types(operation) else {
        return Ok(None);
    };
    // An object with no reference is in no domain; a stop is carried.
    let mut abstract_objects: Vec<ObjectReference> = Vec::new();
    for (key, object) in pre.abstract_states.first().into_iter().flat_map(|state| {
        state
            .populations
            .values()
            .flat_map(|objects| objects.iter())
    }) {
        match abstract_system.object_reference(&object.type_identity, key, ctx) {
            Ok(reference) => {
                reserve(&mut abstract_objects, 1)?;
                abstract_objects.push(reference);
            }
            Err(AdmissionFailure::Stopped(stop)) => return Err(ExpansionFailure::from_stop(stop)),
            Err(AdmissionFailure::Recorded(record)) => {
                return Err(ExpansionFailure::Stopped(record))
            }
            Err(
                AdmissionFailure::Refused(_)
                | AdmissionFailure::Incomplete(_)
                | AdmissionFailure::Fault(_),
            ) => {}
        }
    }
    let mut values = Vec::new();
    reserve(&mut values, arguments.supplied.len())?;
    for (supplied, declared) in arguments.supplied.into_iter().zip(parameters) {
        if let Some(value) = supplied {
            values.push(value);
            continue;
        }
        let lifted;
        let objects: &[ObjectReference] = if pre.abstract_states.is_empty() {
            lifted = lifted_objects(
                refinement,
                (concrete_system, abstract_system),
                pre,
                declared,
                ctx,
            )?;
            &lifted
        } else {
            &abstract_objects
        };
        // A domain refused by its semantics has no first value.
        let first = match abstract_system.domain_values(declared, objects, ctx) {
            Ok(domain) => domain.into_iter().next(),
            Err(stop @ (ExpansionFailure::Stopped(_) | ExpansionFailure::Allocation { .. })) => {
                return Err(stop);
            }
            Err(_) => None,
        };
        let Some(first) = first else {
            return Ok(None);
        };
        values.push(first);
    }
    Ok(Some((operation.clone(), values)))
}

/// The concrete objects of `pre` lifted by key through the refinement object
/// row selected by `declared`; an object that does not lift is left out.
fn lifted_objects(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    declared: &filament_exact::ValueType,
    ctx: &EvalContext<'_>,
) -> Result<Vec<ObjectReference>, ExpansionFailure> {
    let mut objects = Vec::new();
    for (key, object) in pre
        .concrete
        .populations
        .values()
        .flat_map(|objects| objects.iter())
    {
        let concrete = match concrete_system.object_reference(&object.type_identity, key, ctx) {
            Ok(concrete) => concrete,
            Err(AdmissionFailure::Stopped(stop)) => return Err(ExpansionFailure::from_stop(stop)),
            Err(AdmissionFailure::Recorded(record)) => {
                return Err(ExpansionFailure::Stopped(record))
            }
            Err(
                AdmissionFailure::Refused(_)
                | AdmissionFailure::Incomplete(_)
                | AdmissionFailure::Fault(_),
            ) => continue,
        };
        if let Ok(Value::Reference(abstracted)) = lift_value(
            refinement,
            concrete_system,
            abstract_system,
            Some(declared),
            Value::Reference(concrete),
            ctx,
        )? {
            reserve(&mut objects, 1)?;
            objects.push(abstracted);
        }
    }
    Ok(objects)
}

fn evaluate_node_arguments(
    refinement: &dyn RefinementRead,
    systems: (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    (row, resolved): (&dyn StepMapping, Option<&ResolvedStep>),
    declared: &[&filament_exact::ValueType],
    ctx: &mut EvalContext<'_>,
) -> Result<NodeArgumentValues, StepVerdict> {
    let (concrete_system, abstract_system) = systems;
    let StepTarget::Node { arguments, .. } = row.target() else {
        return Err(refinement_step("a-protocol-node-row-targets-a-node"));
    };
    let observed = observed_pre(concrete_system, pre, ctx)?;
    let (concrete_operation, bindings) =
        row_bindings(refinement, row, step, resolved, (concrete_system, ctx))?;
    let object =
        resolved.and_then(|resolved| object_of(concrete_system, &pre.concrete, &resolved.receiver));
    let mut soft = Soft::default();
    let mut values = Vec::new();
    reserve(&mut values, arguments.len()).map_err(|stop| stop_verdict(concrete_system, stop))?;
    let mut complete = true;
    for (index, expression) in arguments.iter().enumerate() {
        let Some(expression) = expression else {
            values.push(None);
            continue;
        };
        let site = MappingRowRef::Argument {
            operation: concrete_operation.clone(),
            argument: StepArgument::Parameter(index),
        };
        let copied =
            copied_values(&bindings, ctx).map_err(|stop| stop_verdict(concrete_system, stop))?;
        let evaluated = match super::read::read_expression(
            *expression,
            concrete_system,
            &observed,
            copied,
            ctx,
        ) {
            Err(stop) => {
                return Err(evaluation_verdict(
                    concrete_system,
                    stop,
                    "node-row-argument-evaluates",
                ));
            }
            Ok(RowReading::Value(value)) => {
                match lift_value(
                    refinement,
                    concrete_system,
                    abstract_system,
                    declared.get(index).copied(),
                    value,
                    ctx,
                )
                .map_err(|stop| stop_verdict(concrete_system, stop))?
                {
                    Ok(value) => Ok(value),
                    Err(Lifting::Unmapped(concrete_type)) => Err(StepVerdict::Undetermined(
                        Undetermined::Mapping(Box::new(MappingUndetermined {
                            row: site.clone(),
                            object: object.clone(),
                            cause: EvalFailure::UnmappedType(concrete_type),
                        })),
                    )),
                    Err(Lifting::Fault) => Err(refinement_step("node-row-argument-lifts")),
                }
            }
            Ok(RowReading::Undefined(cause)) => {
                let bytes = key_bytes(
                    concrete_system,
                    step.post.state(),
                    ctx,
                    "post-state-encodes",
                )?;
                Err(undefined(UndefinedEvaluation {
                    site: UndefinedSite {
                        position: step.position,
                        state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(bytes),
                        locus: UndefinedLocus::Mapping(Box::new(MappingSite {
                            row: site,
                            object: object.clone(),
                        })),
                        transition: None,
                        time: None,
                    },
                    cause,
                }))
            }
            Ok(RowReading::Undetermined(outcome)) => Err(StepVerdict::Undetermined(
                Undetermined::Mapping(Box::new(MappingUndetermined {
                    row: site,
                    object: object.clone(),
                    cause: EvalFailure::Evaluation(Box::new(outcome)),
                })),
            )),
        };
        match evaluated {
            Ok(value) => values.push(Some(value)),
            Err(verdict) => {
                complete = false;
                soft.record(verdict)?;
                values.push(None);
            }
        }
    }
    Ok((complete.then_some(values), soft))
}

type NodeArgumentValues = (Option<Vec<Option<Value>>>, Soft);

/// The abstract states a mapped post-state stands for once its hidden fields
/// take each value of their finite domains (AX-2): the visible state itself
/// when no field is hidden.
fn completions(
    system: &ModelSystem<'_>,
    mapped: &MappedState,
    ctx: &EvalContext<'_>,
) -> Result<Vec<ModelState>, StepVerdict> {
    if mapped.hidden.is_empty() {
        let mut states = Vec::new();
        reserve(&mut states, 1).map_err(|stop| stop_verdict(system, stop))?;
        states.push(mapped.visible.clone());
        return Ok(states);
    }
    // A hidden reference ranges over the objects of the mapped state; an
    // object with no reference is not in its domain, and a stop is carried.
    let mut objects: Vec<ObjectReference> = Vec::new();
    for (key, object) in mapped
        .visible
        .populations
        .values()
        .flat_map(|objects| objects.iter())
    {
        match system.object_reference(&object.type_identity, key, ctx) {
            Ok(reference) => {
                reserve(&mut objects, 1).map_err(|stop| stop_verdict(system, stop))?;
                objects.push(reference);
            }
            Err(AdmissionFailure::Stopped(stop)) => {
                return Err(stop_verdict(system, ExpansionFailure::from_stop(stop)));
            }
            Err(AdmissionFailure::Recorded(record)) => {
                return Err(stop_verdict(system, ExpansionFailure::Stopped(record)));
            }
            Err(
                AdmissionFailure::Refused(_)
                | AdmissionFailure::Incomplete(_)
                | AdmissionFailure::Fault(_),
            ) => {}
        }
    }
    let mut domains: Vec<Vec<Option<StorageBox<Value>>>> = Vec::new();
    reserve(&mut domains, mapped.hidden.len()).map_err(|stop| stop_verdict(system, stop))?;
    for slot in &mapped.hidden {
        let Some(object) = mapped
            .visible
            .populations
            .get(&slot.object.population)
            .and_then(|objects| objects.get(slot.object.key.as_str()))
        else {
            return Err(refinement_step("a-hidden-slot-names-an-object"));
        };
        let Some(field) = system
            .fields_of(&object.type_identity)
            .and_then(|fields| fields.iter().find(|field| field.key == slot.field))
        else {
            return Err(refinement_step("a-hidden-slot-names-a-field"));
        };
        let domain = system
            .domain_values(&field.value_type, &objects, ctx)
            .map_err(|stop| stop_verdict(system, stop))?;
        let mut values: Vec<Option<StorageBox<Value>>> = Vec::new();
        reserve(&mut values, domain.len().saturating_add(1))
            .map_err(|stop| stop_verdict(system, stop))?;
        for value in domain {
            values.push(Some(
                StorageBox::admitted(value, ctx.bounds(), ctx.builder())
                    .map_err(|stop| kernel_verdict(system, stop))?,
            ));
        }
        if field.optional {
            values.insert(0, None);
        }
        domains.push(values);
    }
    let total = domains.iter().try_fold(1u64, |total, domain| {
        total.checked_mul(u64::try_from(domain.len()).ok()?)
    });
    if total.is_none_or(|total| total > system.max_candidates()) {
        return Err(StepVerdict::Stopped(
            ModelCheckLimit::MaxCandidates.stop_record(system.max_candidates(), None),
        ));
    }
    let mut digits = vec![0_usize; domains.len()];
    let mut states = Vec::new();
    'assignments: loop {
        if domains.iter().any(Vec::is_empty) {
            break;
        }
        let mut state = mapped.visible.clone();
        for ((slot, domain), digit) in mapped.hidden.iter().zip(&domains).zip(&digits) {
            let Some(Some(value)) = domain.get(*digit) else {
                continue;
            };
            if let Some(object) = state.object_mut(&slot.object.population, &slot.object.key) {
                object.fields.insert(slot.field.clone(), value.clone());
            }
        }
        reserve(&mut states, 1).map_err(|stop| stop_verdict(system, stop))?;
        states.push(state);
        // The last slot moves fastest.
        let mut at = digits.len();
        loop {
            let Some(previous) = at.checked_sub(1) else {
                break 'assignments;
            };
            at = previous;
            digits[at] += 1;
            if digits[at] < domains[at].len() {
                break;
            }
            digits[at] = 0;
        }
    }
    Ok(states)
}

/// RS-4: the abstract operation of `call` over its evaluated arguments,
/// judged against each completion of the mapped post-state from each member
/// of `pre_states`, with the calls the abstract system makes when it expands
/// the member. The members after the step are the accepted completions.
#[implements("FR-142-AC-9")]
fn judge_operation(
    abstract_system: &ModelSystem<'_>,
    (pre_states, mapped): (&[ModelState], &MappedState),
    call: AbstractCall<'_>,
    step: &ConcreteStep<'_>,
    (abstract_successors, merge_candidate_states): (&mut u64, bool),
    passes: impl FnOnce(Taken, Vec<ModelState>) -> StepVerdict,
    ctx: &mut EvalContext<'_>,
) -> StepVerdict {
    let AbstractCall {
        operation,
        arguments,
    } = call;
    let completions = match completions(abstract_system, mapped, ctx) {
        Ok(completions) => completions,
        Err(verdict) => return verdict,
    };
    let mut next = Vec::new();
    let mut accepted = Vec::new();
    let mut candidate_steps = Vec::new();
    let mut rejected = Vec::new();
    let mut undecided = false;
    let mut order = 0_usize;
    for (pre_candidate, before) in pre_states.iter().enumerate() {
        for post in &completions {
            let judged = match abstract_system.judge_application(
                &AbstractApplication {
                    pre: before,
                    receiver: &arguments.receiver,
                    operation,
                    arguments: &arguments.supplied,
                    post,
                    result: arguments.result.as_ref(),
                },
                ctx,
            ) {
                Ok(judged) => judged,
                Err(stop) => return stop_verdict(abstract_system, stop),
            };
            *abstract_successors =
                abstract_successors.saturating_add(u64::try_from(judged.len()).unwrap_or(u64::MAX));
            for found in judged {
                let Ok(key) = abstract_system.transition_key(&found.transition) else {
                    return refinement_step("transition-encodes");
                };
                match found.judgement {
                    Judgement::Accepted => {
                        next.push(post.clone());
                        if !mapped.hidden.is_empty() {
                            let keys =
                                key_bytes(abstract_system, before, ctx, "candidate-state-encodes")
                                    .and_then(|pre_key| {
                                        key_bytes(
                                            abstract_system,
                                            post,
                                            ctx,
                                            "candidate-state-encodes",
                                        )
                                        .map(|post_key| (pre_key, post_key))
                                    });
                            let (pre_key, post_key) = match keys {
                                Ok(keys) => keys,
                                Err(verdict) => return verdict,
                            };
                            candidate_steps.push(CandidateStep {
                                pre_candidate,
                                pre_state: pre_key,
                                transition: Some(found.transition.clone()),
                                post_state: post_key,
                                post_candidate: usize::MAX,
                            });
                        }
                        accepted.push(found.transition);
                    }
                    Judgement::Undecided { guard, conjuncts } => {
                        // A conjunct with no value refutes (ADR-018 UE-6,
                        // ADR-020 RE-5); a refused one stays undecided.
                        if let Some((clause, cause)) =
                            conjuncts.iter().find_map(|(clause, outcome)| {
                                Some((clause.clone(), outcome.undefined_cause()?))
                            })
                        {
                            let pre_key = match key_bytes(
                                abstract_system,
                                before,
                                ctx,
                                "candidate-state-encodes",
                            ) {
                                Ok(key) => key,
                                Err(verdict) => return verdict,
                            };
                            return StepVerdict::Undefined(Box::new(
                                UndefinedEvaluation::of_contract(
                                    step.position,
                                    fsl_eval::simulation::StateKey::from_canonical_bytes(pre_key),
                                    fsl_eval::simulation::model::UndefinedContract {
                                        clause,
                                        guard_of: guard.then(|| found.transition.clone()),
                                        cause,
                                    },
                                ),
                            ));
                        }
                        undecided = true;
                    }
                    Judgement::Rejected(rejection) => {
                        rejected.push((key, order, found.transition, rejection));
                    }
                }
                order += 1;
            }
        }
    }
    // With a hidden field a completion that did not decide may be a member of
    // the set after the step, so the set is not known (AX-2).
    if !mapped.hidden.is_empty() && undecided {
        return StepVerdict::Undetermined(Undetermined::UndecidedSuccessor);
    }
    if !accepted.is_empty() {
        let next_result = if mapped.hidden.is_empty() {
            sorted(abstract_system, next, ctx)
        } else if merge_candidate_states {
            sorted_merged_candidates(abstract_system, next, &mut candidate_steps, ctx)
        } else {
            sorted_with_duplicate_candidates(abstract_system, next, &candidate_steps, ctx)
        };
        let (taken, next) = match (canonical(abstract_system, accepted), next_result) {
            (Ok(taken), Ok(next)) => (taken, next),
            (Err(verdict), _) | (_, Err(verdict)) => return verdict,
        };
        if !mapped.hidden.is_empty() && !merge_candidate_states {
            if let Err(verdict) =
                assign_post_candidates(abstract_system, &next, &mut candidate_steps, ctx)
            {
                return verdict;
            }
        }
        return if mapped.hidden.is_empty() {
            passes(Taken::Abstract(taken), next)
        } else {
            candidate_steps.sort_by(|left, right| {
                left.pre_state
                    .cmp(&right.pre_state)
                    .then_with(|| left.post_state.cmp(&right.post_state))
            });
            candidate_steps.dedup();
            passes(Taken::CandidateSteps(candidate_steps), next)
        };
    }
    if undecided {
        return StepVerdict::Undetermined(Undetermined::UndecidedSuccessor);
    }
    // A set that comes out empty has no abstract match, whichever candidate
    // and completion rejected (FSpec FR-378).
    if !mapped.hidden.is_empty() {
        return fails(RefinementFailure::NoAbstractMatch {
            position: step.position,
        });
    }
    rejected.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
    match rejected.into_iter().next() {
        Some((_, _, transition, rejection)) => fails(RefinementFailure::AbstractStepRejected {
            position: step.position,
            transition,
            cause: match rejection {
                Rejection::Precondition { clause } => StepRejection::Precondition { clause },
                Rejection::Frame { code } => StepRejection::Frame { code },
                Rejection::Postcondition => StepRejection::Postcondition,
            },
        }),
        None => fails(RefinementFailure::NoAbstractMatch {
            position: step.position,
        }),
    }
}

/// The canonical state key of `state` in `system`.
fn state_key(
    system: &ModelSystem<'_>,
    state: &ModelState,
    ctx: &EvalContext<'_>,
) -> Result<fsl_eval::simulation::StateKey, StepVerdict> {
    key_bytes(system, state, ctx, "concrete-state-encodes")
        .map(fsl_eval::simulation::StateKey::from_canonical_bytes)
}

/// The verdict of a mapping that gave no state, for the state at `position`,
/// whose state key the evaluation reads.
fn mapping_verdict(
    state_key: impl FnOnce() -> Result<fsl_eval::simulation::StateKey, StepVerdict>,
    position: u64,
    failure: MappingFailure,
) -> StepVerdict {
    match failure {
        MappingFailure::Undefined { row, object, cause } => {
            let state_key = match state_key() {
                Ok(state_key) => state_key,
                Err(verdict) => return verdict,
            };
            undefined(UndefinedEvaluation {
                site: UndefinedSite {
                    position,
                    state_key,
                    locus: UndefinedLocus::Mapping(Box::new(MappingSite { row, object })),
                    transition: None,
                    time: None,
                },
                cause: *cause,
            })
        }
        MappingFailure::Undetermined(undetermined) => {
            StepVerdict::Undetermined(Undetermined::Mapping(Box::new(undetermined)))
        }
        MappingFailure::WrongSystem(_) => {
            refinement_step("the-engine-passed-the-refinements-own-systems")
        }
        MappingFailure::Fault(_) => refinement_step("mapping-evaluation"),
    }
}

#[cfg(test)]
mod tests {
    use filament_semantic_value::catalog::CatalogCode;
    use ix_trace_rs::trace;

    use super::*;

    /// FR-141 (TC-555): an undetermined row outcome is kept for the
    /// precedence, and any other verdict ends the check at once.
    #[trace("TC-555")]
    #[test]
    fn an_undetermined_row_is_kept_and_any_other_verdict_ends_the_check() {
        let mut soft = Soft::default();
        assert!(soft
            .record(StepVerdict::Undetermined(Undetermined::UndecidedSuccessor))
            .is_ok());
        assert!(soft
            .record(fails(RefinementFailure::NoAbstractMatch { position: 1 }))
            .is_err());
        assert!(matches!(
            soft.first(),
            Some(StepVerdict::Undetermined(Undetermined::UndecidedSuccessor))
        ));
    }

    /// FR-141 (TC-555): of the row outcomes recorded the undefined one
    /// outranks an undetermined one recorded before it.
    #[trace("TC-555")]
    #[test]
    fn an_undefined_row_outranks_an_undetermined_one_recorded_first() {
        let undefined = undefined(UndefinedEvaluation {
            site: UndefinedSite {
                position: 2,
                state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(b"null".to_vec()),
                locus: UndefinedLocus::Constraint("c".to_owned()),
                transition: None,
                time: None,
            },
            cause: fsl_eval::temporal::UndefinedCause::InsufficientData(
                fsl_eval::temporal::InsufficientData {
                    count: 0,
                    min_count: 1,
                },
            ),
        });
        let mut soft = Soft::default();
        assert!(soft
            .record(StepVerdict::Undetermined(Undetermined::UndecidedSuccessor))
            .is_ok());
        assert!(soft.record(undefined).is_ok());
        assert!(matches!(soft.first(), Some(StepVerdict::Undefined(_))));
    }

    /// FR-141-AC-8 (TC-555 step 4): a `Fault` and a `WrongSystem` from
    /// FR-140 are each a `StepVerdict::Fault`, never `Undefined`,
    /// `Undetermined` or `Fails`, and the state is not even keyed for them.
    #[trace("TC-555", "FR-141-AC-8")]
    #[test]
    fn a_mapping_fault_and_a_wrong_system_are_faults() {
        let code = CatalogCode::new("runtime_invariant", "established-invariant-broken");
        for failure in [
            MappingFailure::Fault(code),
            MappingFailure::WrongSystem(code),
        ] {
            let verdict = mapping_verdict(|| unreachable!("a fault keys no state"), 3, failure);
            assert!(matches!(verdict, StepVerdict::Fault(_)), "{verdict:?}");
        }
    }

    fn retained_budget(bound: u64) -> Budget {
        let mut limits = crate::limits::EngineLimits::default();
        limits.analysis_retained_bytes = bound;
        Budget::from_settings(&limits, &filament_exact::Cancel::new())
    }

    /// FR-255-AC-29: charge a shared root once, then each branch node once;
    /// the exact retained-byte total admits all three nodes and one byte less
    /// stops before the last node is stored.
    #[trace("FR-255-AC-29")]
    #[test]
    fn retained_bytes_charge_shared_protocol_path_nodes_once() {
        let keys: [&[u8]; 3] = [b"shared-root", b"left-leaf", b"right-leaf"];
        let charges = keys.map(closure_path_node_bytes);
        let total = charges.into_iter().fold(0_u64, u64::saturating_add);

        let exact = retained_budget(total);
        for key in keys {
            assert!(charge_closure_path(Some(&exact), key).is_ok());
        }
        assert_eq!(exact.consumed(Setting::AnalysisRetainedBytes), Some(total));

        let short = retained_budget(total - 1);
        for key in &keys[..2] {
            assert!(charge_closure_path(Some(&short), key).is_ok());
        }
        let stopped = charge_closure_path(Some(&short), keys[2])
            .expect_err("one byte below the exact total stops on the last node");
        assert!(matches!(
            stopped.as_ref(),
            StepVerdict::Stopped(StopRecord {
                setting: Some("analysis.retained_bytes"),
                bound: Some(value),
                ..
            }) if *value == total - 1
        ));
        assert_eq!(
            short.consumed(Setting::AnalysisRetainedBytes),
            Some(charges[0] + charges[1])
        );
    }
}
