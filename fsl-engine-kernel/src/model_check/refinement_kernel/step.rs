// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-141 (ADR-020 RS-2 to RS-6): [`check_initial`] and [`check_step`], the
//! two functions that decide a refinement's initial states and steps.
//!
//! The producer decides each step against the abstract model with the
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

use filament_checked::key::DeclarationKey;
use filament_checked::model::refinement::CheckedStepClass;
use filament_exact::{ObjectReference, Stop, StorageBox, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    operation_identity_text, AbstractApplication, Judgement, ModelFinding, ModelSystem, Rejection,
    ResolvedStep, RowReading,
};
use fsl_eval::simulation::protocol::StepKind;
use fsl_eval::simulation::{ExpansionFailure, ExpansionLimit, StateKeyError};
use fsl_replay_base::refinement::read::vocabulary::{
    MappingExpression, MappingTarget as StepTarget, RefinementRead, StepMapping,
};
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

use super::expression::read_expression;
use super::history::{advance, has_update, history_environment, initial_history};
use super::map::{
    lift_value, map_state, object_of, reserve, EvalFailure, Lifting, MapError, MappedState,
    MappingFailure, MappingRowRef, MappingUndetermined, StepArgument,
};
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::certificate::simulation::vocabulary::{
    CandidateStep, ConcreteTransition, Taken,
};
use fsl_replay_base::model_check::counterexample::{
    MappingSite, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::model_check::counterexample::{RefinementFailure, StepRejection};
use fsl_replay_base::proof_result::refinement_values::Undetermined;
use fsl_replay_base::refinement::failure::vocabulary::{StepResult, StepVerdict};

use fsl_replay_base::refinement::step::vocabulary::{ConcreteStep, RefinementPosition};

/// Build a fault verdict for a violated native invariant.
pub fn fault(invariant: &'static str) -> StepVerdict {
    StepVerdict::Fault(InternalFault::new("refinement-step", invariant))
}

/// Convert a concrete refinement failure into its verdict.
pub fn fails(failure: RefinementFailure) -> StepVerdict {
    StepVerdict::Fails(Box::new(failure))
}

/// Build a passing verdict from the post-position and selected transition.
pub fn passes(post: RefinementPosition, taken: Taken) -> StepVerdict {
    StepVerdict::Passes {
        post: Box::new(post),
        taken: Box::new(taken),
    }
}

/// Build an undefined verdict from the failing evaluation.
pub fn undefined(evaluation: UndefinedEvaluation) -> StepVerdict {
    StepVerdict::Undefined(Box::new(evaluation))
}

/// `state` without its hidden fields: the part of an abstract state a
/// mapping gives (AX-2), which every member of a candidate set shares.
pub fn visible_part(refinement: &dyn RefinementRead, state: &ModelState) -> ModelState {
    let mut visible = state.clone();
    for objects in visible.populations.values_mut() {
        for object in std::sync::Arc::make_mut(objects).values_mut() {
            let object = std::sync::Arc::make_mut(object);
            let hidden = super::read::object_mappings(refinement)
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
            .ok_or_else(|| fault("candidate-post-ordinal"))?;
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
                .ok_or_else(|| fault("candidate-post-ordinal"))?;
            ordinals.insert((key.clone(), *source), ordinal);
        }
    }
    for row in rows {
        row.post_candidate = *ordinals
            .get(&(row.post_state.clone(), row.pre_candidate))
            .ok_or_else(|| fault("candidate-post-ordinal"))?;
    }
    Ok(())
}

/// FR-141 "Initial states" (RS-2): `concrete_initial`, the initial state at
/// `index` of the concrete subject, maps to the abstract subject's own
/// initial states, compared by state key on the visible part (the whole
/// state when no field is hidden).
///
/// `Passes` carries `Taken::Stutter`: an initial state takes no step.
#[implements("FR-141-AC-1")]
pub fn check_initial(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    index: usize,
    concrete_initial: &ModelState,
    ctx: &mut EvalContext<'_>,
) -> StepVerdict {
    check_initial_with_failure_image(
        refinement, concrete_system, abstract_system, index, concrete_initial, &mut None, ctx,
    )
}

/// The initial judgement with the visible image it already computed when
/// no abstract initial candidate matches.
pub fn check_initial_with_failure_image(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    index: usize,
    concrete_initial: &ModelState,
    failed_image: &mut Option<ModelState>,
    ctx: &mut EvalContext<'_>,
) -> StepVerdict {
    let history = match initial_history(refinement, concrete_system, concrete_initial, ctx) {
        Ok(history) => history,
        Err(stop) => return stop_verdict(concrete_system, ExpansionFailure::from_stop(stop)),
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
    let initial_states = match abstract_system.initial_states(ctx) {
        Ok(initial) => initial,
        Err(stop) => return stop_verdict(abstract_system, stop),
    };
    for initial in initial_states {
        let visible = visible_part(refinement, initial.state());
        let key = match key_bytes(abstract_system, &visible, ctx, "initial-state-encodes") {
            Ok(key) => key,
            Err(verdict) => return verdict,
        };
        if key == mapped_key {
            matching.push(initial.state().clone());
        }
    }
    let candidates = match sorted(abstract_system, matching, ctx) {
        Ok(candidates) => candidates,
        Err(verdict) => return verdict,
    };
    if candidates.is_empty() {
        *failed_image = Some(mapped.visible);
        return fails(RefinementFailure::InitialNotAbstract { initial: index });
    }
    passes(
        RefinementPosition {
            concrete: concrete_initial.clone(),
            concrete_protocol: None,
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
#[implements("FR-141-AC-1")]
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

/// How the product a step is checked in reads the abstract subject.
#[derive(Clone, Copy)]
pub struct StepProduct {
    /// Whether a protocol-node row applies, which needs an abstract protocol
    /// subject (FR-148).
    pub allow_protocol_node: bool,
    /// Whether equal hidden abstract states are one candidate (FR-142).
    pub merge_candidate_states: bool,
}

/// Check a concrete step against the selected abstract successor product.
pub fn check_step_inner(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    product: StepProduct,
    ctx: &mut EvalContext<'_>,
) -> StepResult {
    check_step_with_failure_image(
        refinement, concrete_system, abstract_system, pre, step, product, &mut None, ctx,
    )
}

/// The step judgement with the visible image from its own mapping on a
/// semantic failure. Undefined mapping keeps the failed image absent.
#[allow(clippy::too_many_arguments, reason = "Preserve the original step judgement inputs")]
pub fn check_step_with_failure_image(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    product: StepProduct,
    failed_image: &mut Option<ModelState>,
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
        failed_image,
        ctx,
    );
    StepResult {
        verdict,
        abstract_successors,
    }
}

#[implements("FR-214-AC-8")]
/// Resolve the class declared for a named protocol transition.
pub fn protocol_class_named(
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
pub struct Soft {
    undefined: Option<StepVerdict>,
    undetermined: Option<StepVerdict>,
}

impl Soft {
    /// Keep `verdict` if it is a row outcome; hand back any other verdict,
    /// which ends the check at once.
    pub fn record(&mut self, verdict: StepVerdict) -> Result<(), StepVerdict> {
        let slot = match verdict {
            StepVerdict::Undefined(_) => &mut self.undefined,
            StepVerdict::Undetermined(_) => &mut self.undetermined,
            other => return Err(other),
        };
        slot.get_or_insert(verdict);
        Ok(())
    }

    /// Return the first deferred row outcome in its specified precedence.
    pub fn first(self) -> Option<StepVerdict> {
        self.undefined.or(self.undetermined)
    }
}

/// A verdict for an `ExpansionFailure` of `system`. A kernel stop or a refused
/// allocation is carried whole in [`StepVerdict::NativeConstruction`], the
/// one variant that holds the stop itself, and is never a verdict; the
/// candidate bound (a result domain too large to order counts against it)
/// is a [`StepVerdict::Stopped`] naming the bound and its value; a broken
/// invariant is a fault.
pub fn stop_verdict(system: &ModelSystem<'_>, stop: ExpansionFailure) -> StepVerdict {
    if stop.allocation_requested().is_some() || stop.stop_record().is_some() {
        return StepVerdict::NativeConstruction(stop);
    }
    if stop.is_internal_failure() {
        return fault("system-invariant");
    }
    match stop.limit() {
        Some(ExpansionLimit::MaxCandidates) | None => {
            let bound = system.max_candidates();
            StepVerdict::Stopped(StopRecord::search_limit(
                fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxCandidates.setting(),
                bound,
                u128::from(bound) + 1,
            ))
        }
        Some(ExpansionLimit::ValueLimit(_) | ExpansionLimit::Storage(_)) => {
            StepVerdict::NativeConstruction(stop)
        }
    }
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
    if stop.allocation_requested().is_some() || stop.stop_record().is_some() {
        stop_verdict(system, stop)
    } else {
        fault(invariant)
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
        StateKeyError::Encoding(_) => fault(invariant),
        StateKeyError::Stopped(stop) => stop_verdict(system, stop.into()),
        StateKeyError::NotAStop(failure) => {
            stop_verdict(system, super::super::state_key_failure(failure))
        }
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
        bindings.push(argument.checked_copy(ctx.bounds(), ctx.builder())?);
    }
    Ok(bindings)
}

#[implements("FR-142-AC-9")]
#[implements("FR-214-AC-8")]
#[allow(clippy::too_many_arguments, reason = "Keep the failure image with the same step judgement")]
fn decide_step(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    abstract_successors: &mut u64,
    product: StepProduct,
    failed_image: &mut Option<ModelState>,
    ctx: &mut EvalContext<'_>,
) -> StepVerdict {
    let StepProduct {
        allow_protocol_node,
        merge_candidate_states,
    } = product;
    let Some(before) = pre.abstract_states.first() else {
        return fault("a-position-holds-an-abstract-state");
    };
    let row = match step.transition {
        None => None,
        Some(transition) => match step_row(refinement, transition) {
            Some(row) => Some(row),
            None => return fault("every-concrete-operation-has-a-step-row"),
        },
    };
    let applies = matches!(
        row.map(|row| super::read::step_target(row)),
        Some(StepTarget::Abstract { .. })
    ) || (allow_protocol_node
        && matches!(
            row.map(|row| super::read::step_target(row)),
            Some(StepTarget::Node { .. })
        ));
    // The step's receiver and arguments, found when a row or an update reads
    // them.
    let mut resolved = None;
    let applied = step
        .transition
        .and_then(ConcreteTransition::applied_application);
    if let Some(transition) = applied {
        let Ok(updates) = has_update(refinement, transition) else {
            return fault("an-operation-has-an-identity-text");
        };
        if applies || updates {
            resolved = match concrete_system.resolve_step(&pre.concrete, transition, step.post, ctx)
            {
                Ok(Some(found)) => Some(found),
                Ok(None) => return fault("concrete-step-names-an-argument-vector"),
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
    if applies
        && row
            .is_some_and(|row| matches!(super::read::step_target(row), StepTarget::Abstract { .. }))
    {
        let (Some(row), Some(resolved)) = (row, resolved.as_ref()) else {
            return fault("an-abstract-row-and-resolved-step-exist");
        };
        match evaluate_arguments(
            refinement,
            (concrete_system, abstract_system),
            pre,
            step,
            (row, resolved),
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
        applied.zip(resolved.as_ref()),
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
    for failure in advanced.1.into_failures() {
        let verdict = mapping_verdict(
            || state_key(concrete_system, step.post.state(), ctx),
            step.position,
            failure,
        );
        if let Err(ended) = soft.record(verdict) {
            return ended;
        }
    }
    let history = advanced.0;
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
        return fault("a-mapping-gives-a-state-or-a-verdict");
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
                concrete: step.post.state().clone(),
                concrete_protocol: None,
                history,
                candidate_clock_blocks: (0..states.len()).collect(),
                abstract_states: states,
                abstract_protocol_states: Vec::new(),
            },
            taken,
        )
    };
    let target = row.map(super::read::step_target).unwrap_or(StepTarget::Stutter);
    let verdict = match target {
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
        StepTarget::Any => decide_any_step(
            refinement,
            abstract_system,
            pre,
            step,
            after_key,
            &mapped,
            hidden,
            stuttered,
            merge_candidate_states,
            abstract_successors,
            pass_with_states,
            ctx,
        ),
        StepTarget::Node { .. } => {
            if !allow_protocol_node {
                return fault("a-protocol-node-row-needs-a-protocol-abstract-subject");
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
                return fault("an-abstract-row-evaluates-its-arguments");
            };
            judge_operation(
                abstract_system,
                (&pre.abstract_states, &mapped),
                AbstractCall {
                    operation,
                    arguments,
                    merge_candidate_states,
                },
                step,
                abstract_successors,
                pass_with_states,
                ctx,
            )
        }
    };
    if matches!(&verdict, StepVerdict::Fails(_)) {
        *failed_image = Some(mapped.visible);
    }
    verdict
}

#[allow(
    clippy::too_many_arguments,
    reason = "the any-target case uses the complete precomputed refinement context"
)]
fn decide_any_step(
    refinement: &dyn RefinementRead,
    abstract_system: &ModelSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    after_key: Vec<u8>,
    mapped: &MappedState,
    hidden: bool,
    stuttered: bool,
    merge_candidate_states: bool,
    abstract_successors: &mut u64,
    pass_with_states: impl FnOnce(Taken, Vec<ModelState>) -> StepVerdict,
    ctx: &mut EvalContext<'_>,
) -> StepVerdict {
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
        candidate_steps = match candidate_stutters(abstract_system, &pre.abstract_states, ctx) {
            Ok(steps) => steps,
            Err(verdict) => return verdict,
        };
    }
    let mut undecided = false;
    let completed = match completions(abstract_system, mapped, ctx) {
        Ok(states) => states,
        Err(verdict) => return verdict,
    };
    // A completion with no key names no candidate; a stop is carried.
    let mut mapped_keys: Vec<fsl_eval::simulation::StateKey> = Vec::new();
    for state in &completed {
        match abstract_system.state_key_of(state, ctx) {
            Ok((bytes, _)) => {
                mapped_keys.push(fsl_eval::simulation::StateKey::from_canonical_bytes(bytes));
            }
            Err(StateKeyError::Encoding(_)) => {}
            Err(StateKeyError::Stopped(stop)) => return stop_verdict(abstract_system, stop.into()),
            Err(StateKeyError::NotAStop(failure)) => {
                return stop_verdict(abstract_system, super::super::state_key_failure(failure))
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
                        let pre_key = match key_bytes(
                            abstract_system,
                            candidate,
                            ctx,
                            "candidate-state-encodes",
                        ) {
                            Ok(key) => key,
                            Err(verdict) => return verdict,
                        };
                        let post_key = match key_bytes(
                            abstract_system,
                            successor.state(),
                            ctx,
                            "candidate-state-encodes",
                        ) {
                            Ok(key) => key,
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
                Err(error) => return key_verdict(abstract_system, error, "successor-encodes"),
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
                match key_bytes(abstract_system, candidate, ctx, "candidate-state-encodes") {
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

/// The selected protocol owns every non-operation row. Only an attempted
/// application can fall through to its operation's row (FR-432).
#[implements("FR-214-AC-8")]
pub fn step_row<'r>(
    refinement: &'r dyn RefinementRead,
    transition: &ConcreteTransition,
) -> Option<&'r dyn StepMapping> {
    if let ConcreteTransition::Protocol(step) = transition {
        use fsl_replay_base::refinement::read::vocabulary::RefinementMemberView;
        let matches = |class: &str| {
            let name = class.split_once(' ').map_or(class, |(_, tail)| tail);
            let protocol = name.split("::").next()?;
            Some(protocol_class_named(protocol, step)? == class)
        };
        let exact: Option<&dyn StepMapping> = match refinement.member_view() {
            RefinementMemberView::Source(owner) => {
                owner.facts().row_keys()?.steps.iter().find_map(|row| {
                    let source = owner.refinement().steps().get(row.source)?;
                    (!matches!(source.class(), CheckedStepClass::Operation(_))
                        && matches(&row.source_class) == Some(true))
                    .then_some(source as &dyn StepMapping)
                })
            }
            RefinementMemberView::Package(owner) => owner
                .steps
                .iter()
                .find(|row| row.class.is_none() && matches(row.source_class) == Some(true))
                .map(|row| row as &dyn StepMapping),
        };
        if exact.is_some() || !matches!(step.kind(), StepKind::Attempt | StepKind::CAttempt) {
            return exact;
        }
    }
    let transition = transition.application()?;
    super::read::step_mappings(refinement).find(|row| {
        let Some(CheckedStepClass::Operation(operation)) = row.class() else {
            return false;
        };
        operation_identity_text(operation).is_ok_and(|text| text == transition.operation())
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
            .map_err(|_| fault("transition-encodes"))?;
        keyed.push((key, identity));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|later, earlier| later.0 == earlier.0);
    Ok(keyed.into_iter().map(|(_, identity)| identity).collect())
}

/// What an abstract-operation row reads at the pre-state: the abstract
/// receiver, one value for each argument (`None` is `_`) and the abstract
/// result the concrete step's result binds, when the row binds one.
pub struct Arguments {
    receiver: ObjectReference,
    /// Values supplied to the abstract transition, in binder order.
    pub supplied: Vec<Option<Value>>,
    result: Option<StorageBox<Value>>,
}

/// The call an abstract-operation row makes: the abstract operation it names
/// and what it reads at the pre-state.
struct AbstractCall<'a> {
    operation: &'a DeclarationKey,
    arguments: Arguments,
    /// Whether equal hidden abstract states are one candidate (FR-142).
    merge_candidate_states: bool,
}

/// RS-4: the receiver and arguments of the abstract-operation row `row`,
/// evaluated at the pre-state over the concrete step's receiver and
/// arguments (FR-141 "Abstract-operation evaluation"), with the history
/// values the pre-state holds.
pub fn evaluate_arguments(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    (row, resolved): (&dyn StepMapping, &ResolvedStep),
    ctx: &mut EvalContext<'_>,
) -> Result<(Option<Arguments>, Soft), StepVerdict> {
    let concrete_operation = &resolved.operation;
    let StepTarget::Abstract {
        operation,
        target_type,
        receiver,
        arguments,
        binds_result,
    } = super::read::step_target(row)
    else {
        return Err(fault("an-abstract-row-names-an-operation"));
    };
    let history = history_environment(&pre.history, concrete_system, &pre.concrete, ctx).map_err(
        |error| match error {
            MapError::Failed(_) => fault("pre-history-names-its-objects"),
            MapError::Stopped(stop) => stop_verdict(concrete_system, stop),
        },
    )?;
    let observed = concrete_system
        .observe_with_history(&pre.concrete, history, ctx)
        .map_err(|stop| evaluation_verdict(concrete_system, stop, "pre-state-observes"))?;
    let bindings =
        step_bindings(resolved, ctx).map_err(|stop| stop_verdict(concrete_system, stop))?;
    let object = object_of(concrete_system, &pre.concrete, &resolved.receiver);
    let parameters = abstract_system.operation_parameter_types(operation);
    // The receiver lifts against the row's target type, which is a subtype of
    // the declaring type for an inherited operation (FR-141-AC-16).
    let receiver_type = target_type
        .and_then(|target| abstract_system.type_identity(target))
        .or_else(|| abstract_system.operation_declaring_type(operation))
        .map(filament_exact::ValueType::Reference);
    let mut evaluate = |expression: &dyn MappingExpression,
                        argument: StepArgument|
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
        let mut copied = Vec::new();
        reserve(&mut copied, bindings.len()).map_err(|stop| stop_verdict(concrete_system, stop))?;
        for binding in &bindings {
            copied.push(
                binding
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(|stop| kernel_verdict(concrete_system, stop))?,
            );
        }
        match read_expression(expression, concrete_system, &observed, copied, ctx) {
            Err(stop) => Err(evaluation_verdict(
                concrete_system,
                stop,
                "argument-row-evaluates",
            )),
            Ok(RowReading::Value(value)) => match lift_value(
                refinement,
                concrete_system,
                abstract_system,
                declared,
                value,
                ctx,
            ) {
                Ok(lifted) => lifted,
                Err(stop) => return Err(stop_verdict(concrete_system, stop)),
            }
            .map_err(|lifting| match lifting {
                Lifting::Unmapped(concrete_type) => StepVerdict::Undetermined(
                    Undetermined::Mapping(Box::new(MappingUndetermined {
                        row: at.clone(),
                        object: object.clone(),
                        cause: EvalFailure::UnmappedType(concrete_type),
                    })),
                ),
                Lifting::Fault => fault("argument-lifts"),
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
    let mut read = |expression: &dyn MappingExpression, argument: StepArgument| match evaluate(
        expression, argument,
    ) {
        Ok(value) => Ok(Some(value)),
        Err(verdict) => soft.record(verdict).map(|()| None),
    };
    let receiver = read(receiver, StepArgument::Receiver)?;
    let mut supplied = Vec::with_capacity(arguments.len());
    let mut complete = receiver.is_some();
    for (index, argument) in arguments.iter().enumerate() {
        match argument {
            None => supplied.push(None),
            Some(expression) => match read(*expression, StepArgument::Parameter(index))? {
                Some(value) => supplied.push(Some(value)),
                None => complete = false,
            },
        }
    }
    let evaluated = match receiver {
        Some(Value::Reference(receiver)) if complete => Some(Arguments {
            receiver,
            supplied,
            result: if binds_result {
                resolved.result.clone()
            } else {
                None
            },
        }),
        Some(Value::Reference(_)) | None => None,
        Some(_) => return Err(fault("a-receiver-row-is-a-reference")),
    };
    Ok((evaluated, soft))
}

/// The abstract states a mapped post-state stands for once its hidden fields
/// take each value of their finite domains (AX-2): the visible state itself
/// when no field is hidden.
fn completions(
    system: &ModelSystem<'_>,
    mapped: &MappedState,
    ctx: &EvalContext<'_>,
) -> Result<Vec<ModelState>, StepVerdict> {
    if mapped.hidden.is_empty() {
        return Ok(vec![mapped.visible.clone()]);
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
        ctx.bounds()
            .poll()
            .map_err(|stop| kernel_verdict(system, stop))?;
        match system.object_reference(&object.type_identity, key, ctx) {
            Ok(reference) => {
                reserve(&mut objects, 1).map_err(|stop| stop_verdict(system, stop))?;
                objects.push(reference);
            }
            Err(AdmissionFailure::Stopped(stop)) => return Err(kernel_verdict(system, stop)),
            Err(AdmissionFailure::Recorded(record)) => {
                return Err(stop_verdict(system, record.into()))
            }
            Err(_) => {}
        }
    }
    let mut domains: Vec<Vec<Option<StorageBox<Value>>>> = Vec::with_capacity(mapped.hidden.len());
    for slot in &mapped.hidden {
        ctx.bounds()
            .poll()
            .map_err(|stop| kernel_verdict(system, stop))?;
        let Some(object) = mapped
            .visible
            .populations
            .get(&slot.object.population)
            .and_then(|objects| objects.get(slot.object.key.as_str()))
        else {
            return Err(fault("a-hidden-slot-names-an-object"));
        };
        let Some(field) = system
            .fields_of(&object.type_identity)
            .and_then(|fields| fields.iter().find(|field| field.key == slot.field))
        else {
            return Err(fault("a-hidden-slot-names-a-field"));
        };
        let domain = system
            .domain_values(&field.value_type, &objects, ctx)
            .map_err(|stop| stop_verdict(system, stop))?;
        let mut values: Vec<Option<StorageBox<Value>>> = Vec::new();
        reserve(&mut values, domain.len().saturating_add(1))
            .map_err(|stop| stop_verdict(system, stop))?;
        for value in domain {
            ctx.bounds()
                .poll()
                .map_err(|stop| kernel_verdict(system, stop))?;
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
    let mut total = Some(1_u64);
    let mut empty_domain = false;
    for domain in &domains {
        ctx.bounds()
            .poll()
            .map_err(|stop| kernel_verdict(system, stop))?;
        empty_domain |= domain.is_empty();
        total = total.and_then(|total| total.checked_mul(u64::try_from(domain.len()).ok()?));
    }
    if total.is_none_or(|total| total > system.max_candidates()) {
        let bound = system.max_candidates();
        return Err(StepVerdict::Stopped(StopRecord::search_limit(
            fsl_replay_base::result::terminal_data::ModelCheckLimit::MaxCandidates.setting(),
            bound,
            u128::from(bound) + 1,
        )));
    }
    let mut digits = vec![0_usize; domains.len()];
    let mut states = Vec::new();
    'assignments: loop {
        ctx.bounds()
            .poll()
            .map_err(|stop| kernel_verdict(system, stop))?;
        if empty_domain {
            break;
        }
        let mut state = mapped.visible.clone();
        for ((slot, domain), digit) in mapped.hidden.iter().zip(&domains).zip(&digits) {
            ctx.bounds()
                .poll()
                .map_err(|stop| kernel_verdict(system, stop))?;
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
            ctx.bounds()
                .poll()
                .map_err(|stop| kernel_verdict(system, stop))?;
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
    abstract_successors: &mut u64,
    passes: impl FnOnce(Taken, Vec<ModelState>) -> StepVerdict,
    ctx: &mut EvalContext<'_>,
) -> StepVerdict {
    let AbstractCall {
        operation,
        arguments,
        merge_candidate_states,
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
            if let Err(stop) = ctx.bounds().poll() {
                return kernel_verdict(abstract_system, stop);
            }
            let judged = match abstract_system.judge_application(
                &AbstractApplication {
                    pre: before,
                    receiver: &arguments.receiver,
                    operation,
                    arguments: &arguments.supplied,
                    post,
                    result: arguments.result.as_deref(),
                },
                ctx,
            ) {
                Ok(judged) => judged,
                Err(stop) => return stop_verdict(abstract_system, stop),
            };
            *abstract_successors =
                abstract_successors.saturating_add(u64::try_from(judged.len()).unwrap_or(u64::MAX));
            for found in judged {
                if let Err(stop) = ctx.bounds().poll() {
                    return kernel_verdict(abstract_system, stop);
                }
                let Ok(key) = abstract_system.transition_key(&found.transition) else {
                    return fault("transition-encodes");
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
///
/// # Errors
///
/// A fault verdict when the state has no key, and the verdict that carries
/// a stop.
pub fn state_key(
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
        MappingFailure::WrongSystem(_) => fault("the-engine-passed-the-refinements-own-systems"),
        MappingFailure::Fault(_) => fault("mapping-evaluation"),
    }
}
