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
use filament_exact::{ObjectReference, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    operation_identity_text, AbstractApplication, Judgement, ModelFinding, ModelSystem, Rejection,
    ResolvedStep, RowReading,
};
use fsl_eval::simulation::protocol::StepKind;
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop};
use fsl_replay_base::refinement::read::vocabulary::{
    MappingExpression, MappingTarget as StepTarget, RefinementRead, StepMapping,
};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

use super::expression::read_expression;
use super::history::{
    advance_with_admission, has_update, history_environment, initial_history, AdvanceAdmissionError,
};
use super::map::{
    lift_value, map_state_with_admission, object_of, EvalFailure, Lifting, MapAdmissionError,
    MappedState, MappingFailure, MappingRowRef, MappingUndetermined, StepArgument,
};
use fsl_replay_base::certificate::simulation::vocabulary::{
    CandidateStep, ConcreteTransition, Taken,
};
use fsl_replay_base::model_check::counterexample::{
    MappingSite, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::model_check::counterexample::{RefinementFailure, StepRejection};
use fsl_replay_base::proof_result::refinement_values::Undetermined;
use fsl_replay_base::refinement::failure::vocabulary::{StepResult, StepVerdict};
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};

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
) -> Result<Vec<ModelState>, StepVerdict> {
    let mut keyed = Vec::new();
    for state in states {
        let (key, _) = system
            .state_key_of(&state)
            .map_err(|_| fault("abstract-state-encodes"))?;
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
        let (key, _) = system
            .state_key_of(&state)
            .map_err(|_| fault("abstract-state-encodes"))?;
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
) -> Result<Vec<ModelState>, StepVerdict> {
    let candidates = sorted(system, states)?;
    let mut ordinals = std::collections::BTreeMap::<Vec<u8>, usize>::new();
    for (ordinal, candidate) in candidates.iter().enumerate() {
        let key = system
            .state_key_of(candidate)
            .map_err(|_| fault("candidate-state-encodes"))?
            .0;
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
) -> Result<(), StepVerdict> {
    let mut keys = Vec::with_capacity(candidates.len());
    for candidate in candidates {
        keys.push(
            system
                .state_key_of(candidate)
                .map_err(|_| fault("candidate-state-encodes"))?
                .0,
        );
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
) -> StepVerdict {
    check_initial_with_admission(
        refinement,
        concrete_system,
        abstract_system,
        index,
        concrete_initial,
        &mut || Ok::<(), StepVerdict>(()),
        &mut |_| Ok(()),
    )
}

/// Initial refinement mapping with request-owned admission before each
/// mapping row and each abstract initial candidate is examined.
pub fn check_initial_with_admission(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    index: usize,
    concrete_initial: &ModelState,
    admit_work: &mut dyn FnMut() -> Result<(), StepVerdict>,
    admit_retained: &mut dyn FnMut(u64) -> Result<(), StepVerdict>,
) -> StepVerdict {
    let history = initial_history(refinement, concrete_system, concrete_initial);
    let mapped = match map_state_with_admission(
        refinement,
        concrete_system,
        abstract_system,
        concrete_initial,
        &history,
        admit_work,
    ) {
        Ok(mapped) => mapped,
        Err(MapAdmissionError::Mapping(failure)) => {
            return mapping_verdict(|| state_key(concrete_system, concrete_initial), 0, failure);
        }
        Err(MapAdmissionError::Admission(verdict)) => return verdict,
    };
    let Ok((mapped_key, _)) = abstract_system.state_key_of(&mapped.visible) else {
        return fault("mapped-state-encodes");
    };
    if let Err(verdict) = admit_retained(
        u64::try_from(mapped_key.len())
            .unwrap_or(u64::MAX)
            .saturating_mul(2),
    ) {
        return verdict;
    }
    let mut matching = Vec::new();
    let mut initial_states = abstract_system.initial_candidates_for_admission();
    loop {
        let Some(candidate) = initial_states.next() else {
            break;
        };
        if let Err(verdict) = admit_work() {
            return verdict;
        }
        let candidate = match candidate {
            Ok(candidate) => candidate,
            Err(fsl_eval::simulation::subject::InitialStateRefusal::Expansion(stop)) => {
                return stop_verdict(abstract_system, stop)
            }
            Err(fsl_eval::simulation::subject::InitialStateRefusal::Encoding(_))
            | Err(fsl_eval::simulation::subject::InitialStateRefusal::OverBudget(_))
            | Err(fsl_eval::simulation::subject::InitialStateRefusal::Construction(_)) => {
                return fault("initial-candidate-projects")
            }
        };
        let initial = match candidate.materialize() {
            Ok(initial) => initial,
            Err(fsl_eval::simulation::subject::InitialStateRefusal::Expansion(stop)) => {
                return stop_verdict(abstract_system, stop)
            }
            Err(fsl_eval::simulation::subject::InitialStateRefusal::Encoding(_))
            | Err(fsl_eval::simulation::subject::InitialStateRefusal::OverBudget(_))
            | Err(fsl_eval::simulation::subject::InitialStateRefusal::Construction(_)) => {
                return fault("initial-candidate-materializes")
            }
        };
        let visible = visible_part(refinement, initial.state());
        let Ok((key, _)) = abstract_system.state_key_of(&visible) else {
            return fault("initial-state-encodes");
        };
        if key == mapped_key {
            if let Err(verdict) = admit_retained(
                u64::try_from(key.len())
                    .unwrap_or(u64::MAX)
                    .saturating_mul(2),
            ) {
                return verdict;
            }
            matching.push(initial.state().clone());
        }
    }
    let candidates = match sorted(abstract_system, matching) {
        Ok(candidates) => candidates,
        Err(verdict) => return verdict,
    };
    if candidates.is_empty() {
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
) -> StepResult {
    check_step_inner_with_admission(
        refinement,
        concrete_system,
        abstract_system,
        pre,
        step,
        product,
        &mut || Ok(()),
    )
}

/// Check one step while charging route-owned logical work at nested mapping
/// and candidate-evaluation checkpoints.
pub fn check_step_inner_with_admission(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    product: StepProduct,
    admit_work: &mut dyn FnMut() -> Result<(), StepVerdict>,
) -> StepResult {
    let mut abstract_successors = 0;
    let verdict = decide_step(
        refinement,
        concrete_system,
        abstract_system,
        pre,
        step,
        &mut abstract_successors,
        product,
        admit_work,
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

/// A verdict for an `ExpansionStop` of `system`: a budget stop is a
/// [`StepVerdict::Stopped`] naming the limit and its value (a result domain
/// too large to order counts against the candidate bound), a broken
/// invariant a fault.
pub fn stop_verdict(system: &ModelSystem<'_>, stop: ExpansionStop) -> StepVerdict {
    if stop.allocation_requested.is_some() {
        return StepVerdict::NativeConstruction(stop);
    }
    if stop.is_internal_failure() {
        return fault("system-invariant");
    }
    StepVerdict::Stopped(match stop.limit {
        Some(ExpansionLimit::EvaluationMeter(counter)) => ReachedLimit {
            limit: ModelCheckLimit::EvaluationMeter { counter },
            value: fsl_replay_base::model_check::limits::meter_bound(&system.meter(), counter),
        },
        Some(ExpansionLimit::MaxCandidates) | None => ReachedLimit {
            limit: ModelCheckLimit::MaxCandidates,
            value: system.max_candidates(),
        },
    })
}

#[implements("FR-142-AC-9")]
#[implements("FR-214-AC-8")]
fn decide_step(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    abstract_successors: &mut u64,
    product: StepProduct,
    admit_work: &mut dyn FnMut() -> Result<(), StepVerdict>,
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
            if let Err(verdict) = admit_work() {
                return verdict;
            }
            resolved = match concrete_system.resolve_step(&pre.concrete, transition, step.post) {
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
        match evaluate_arguments_with_admission(
            refinement,
            (concrete_system, abstract_system),
            pre,
            step,
            (row, resolved),
            admit_work,
        ) {
            Ok((evaluated, found)) => {
                arguments = evaluated;
                soft = found;
            }
            Err(verdict) => return verdict,
        }
    }
    let advanced = match advance_with_admission(
        refinement,
        concrete_system,
        &pre.history,
        (&pre.concrete, step.post),
        applied.zip(resolved.as_ref()),
        admit_work,
    ) {
        Ok(advanced) => advanced,
        Err(AdvanceAdmissionError::Admission(verdict)) => return verdict,
        Err(AdvanceAdmissionError::Mapping(failure)) => {
            return mapping_verdict(
                || state_key(concrete_system, step.post.state()),
                step.position,
                failure,
            );
        }
    };
    for failure in advanced.1.into_failures() {
        let verdict = mapping_verdict(
            || state_key(concrete_system, step.post.state()),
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
    let mapped = match map_state_with_admission(
        refinement,
        concrete_system,
        abstract_system,
        step.post.state(),
        &history,
        admit_work,
    ) {
        Ok(mapped) => Some(mapped),
        Err(MapAdmissionError::Admission(verdict)) => return verdict,
        Err(MapAdmissionError::Mapping(failure)) => {
            let verdict = mapping_verdict(
                || state_key(concrete_system, step.post.state()),
                step.position,
                failure,
            );
            if let Err(ended) = soft.record(verdict) {
                return ended;
            }
            None
        }
    };
    if let Some(verdict) = soft.first() {
        return verdict;
    }
    let Some(mapped) = mapped else {
        return fault("a-mapping-gives-a-state-or-a-verdict");
    };
    let Ok((after_key, _)) = abstract_system.state_key_of(&mapped.visible) else {
        return fault("mapped-state-encodes");
    };
    let Ok((before_key, _)) = abstract_system.state_key_of(&visible_part(refinement, before))
    else {
        return fault("mapped-state-encodes");
    };
    let stuttered = after_key == before_key;
    let hidden = !mapped.hidden.is_empty();
    let pass_with_states = |taken, states: Vec<ModelState>| {
        passes(
            RefinementPosition {
                concrete: step.post.state().clone(),
                concrete_protocol: None,
                history: history.clone(),
                candidate_clock_blocks: (0..states.len()).collect(),
                abstract_states: states,
                abstract_protocol_states: Vec::new(),
            },
            taken,
        )
    };
    let Some(row) = row else {
        let taken = if hidden {
            match candidate_stutters(abstract_system, &pre.abstract_states) {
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
    match super::read::step_target(row) {
        StepTarget::Stutter => {
            let taken = if hidden {
                match candidate_stutters(abstract_system, &pre.abstract_states) {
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
            admit_work,
            pass_with_states,
        ),
        StepTarget::Node { .. } => {
            if !allow_protocol_node {
                return fault("a-protocol-node-row-needs-a-protocol-abstract-subject");
            }
            let candidates = match completions_with_admission(abstract_system, &mapped, admit_work)
            {
                Ok(candidates) => candidates,
                Err(verdict) => return verdict,
            };
            match sorted(abstract_system, candidates) {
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
                },
                step,
                abstract_successors,
                merge_candidate_states,
                admit_work,
                pass_with_states,
            )
        }
    }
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
    admit_work: &mut dyn FnMut() -> Result<(), StepVerdict>,
    pass_with_states: impl Fn(Taken, Vec<ModelState>) -> StepVerdict,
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
        for _ in &pre.abstract_states {
            if let Err(verdict) = admit_work() {
                return verdict;
            }
        }
        candidate_steps = match candidate_stutters(abstract_system, &pre.abstract_states) {
            Ok(steps) => steps,
            Err(verdict) => return verdict,
        };
    }
    let mut undecided = false;
    let mapped_keys: Vec<fsl_eval::simulation::StateKey> =
        match completions_with_admission(abstract_system, mapped, admit_work) {
            Ok(states) => states
                .iter()
                .filter_map(|state| abstract_system.state_key_of(state).ok())
                .map(|(bytes, _)| fsl_eval::simulation::StateKey::from_canonical_bytes(bytes))
                .collect(),
            Err(verdict) => return verdict,
        };
    for (pre_candidate, candidate) in pre.abstract_states.iter().enumerate() {
        if let Err(verdict) = admit_work() {
            return verdict;
        }
        let expansion = match abstract_system.expand_state(candidate) {
            Ok(expansion) => expansion,
            Err(stop) => return stop_verdict(abstract_system, stop),
        };
        *abstract_successors = abstract_successors
            .saturating_add(u64::try_from(expansion.successors.len()).unwrap_or(u64::MAX));
        for (transition, successor) in &expansion.successors {
            let visible = visible_part(refinement, successor.state());
            match abstract_system.state_key_of(&visible) {
                Ok((key, _)) if key == after_key => {
                    matched.push(transition.clone());
                    if hidden {
                        let Ok((pre_key, _)) = abstract_system.state_key_of(candidate) else {
                            return fault("candidate-state-encodes");
                        };
                        let Ok((post_key, _)) = abstract_system.state_key_of(successor.state())
                        else {
                            return fault("candidate-state-encodes");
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
                Err(_) => return fault("successor-encodes"),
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
            let Ok((pre_key, _)) = abstract_system.state_key_of(candidate) else {
                return fault("candidate-state-encodes");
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
        sorted_merged_candidates(abstract_system, next, &mut candidate_steps)
    } else if hidden {
        sorted_with_duplicate_candidates(abstract_system, next, &candidate_steps)
    } else {
        sorted(abstract_system, next)
    } {
        Ok(next) => next,
        Err(verdict) => return verdict,
    };
    if hidden && !merge_candidate_states {
        if let Err(verdict) = assign_post_candidates(abstract_system, &next, &mut candidate_steps) {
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
) -> Result<Vec<CandidateStep>, StepVerdict> {
    candidates
        .iter()
        .enumerate()
        .map(|(pre_candidate, candidate)| {
            let (key, _) = abstract_system
                .state_key_of(candidate)
                .map_err(|_| fault("candidate-state-encodes"))?;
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
pub fn evaluate_arguments(
    refinement: &dyn RefinementRead,
    systems: (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    row_and_step: (&dyn StepMapping, &ResolvedStep),
) -> Result<(Option<Arguments>, Soft), StepVerdict> {
    evaluate_arguments_with_admission(refinement, systems, pre, step, row_and_step, &mut || Ok(()))
}

pub fn evaluate_arguments_with_admission(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    (row, resolved): (&dyn StepMapping, &ResolvedStep),
    admit_work: &mut dyn FnMut() -> Result<(), StepVerdict>,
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
    let observed = history_environment(&pre.history, concrete_system, &pre.concrete)
        .map_err(|_| fault("pre-history-names-its-objects"))
        .and_then(|history| {
            concrete_system
                .observe_with_history(&pre.concrete, history)
                .map_err(|_| fault("pre-state-observes"))
        })?;
    let mut bindings = vec![Value::Reference(resolved.receiver.clone())];
    bindings.extend(resolved.arguments.iter().cloned());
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
        admit_work()?;
        let declared = match argument {
            StepArgument::Parameter(index) => {
                parameters.as_ref().and_then(|found| found.get(index))
            }
            StepArgument::Receiver => receiver_type.as_ref(),
        };
        let at = MappingRowRef::Argument {
            operation: concrete_operation.clone(),
            argument,
        };
        match read_expression(expression, concrete_system, &observed, bindings.clone()) {
            Err(_) => Err(fault("argument-row-evaluates")),
            Ok(RowReading::Value(value)) => lift_value(
                refinement,
                concrete_system,
                abstract_system,
                declared,
                value,
            )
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
                let Ok((bytes, _)) = concrete_system.state_key_of(step.post.state()) else {
                    return Err(fault("post-state-encodes"));
                };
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
fn completions_with_admission(
    system: &ModelSystem<'_>,
    mapped: &MappedState,
    admit_work: &mut dyn FnMut() -> Result<(), StepVerdict>,
) -> Result<Vec<ModelState>, StepVerdict> {
    if mapped.hidden.is_empty() {
        return Ok(vec![mapped.visible.clone()]);
    }
    // A hidden reference ranges over the objects of the mapped state.
    let objects: Vec<ObjectReference> = mapped
        .visible
        .populations
        .values()
        .flat_map(|objects| objects.iter())
        .filter_map(|(key, object)| system.object_reference(&object.type_identity, key).ok())
        .collect();
    let mut domains: Vec<Vec<Option<Value>>> = Vec::with_capacity(mapped.hidden.len());
    for slot in &mapped.hidden {
        admit_work()?;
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
        let mut values: Vec<Option<Value>> = system
            .domain_values(&field.value_type, &objects)
            .map_err(|stop| stop_verdict(system, stop))?
            .into_iter()
            .map(Some)
            .collect();
        if field.optional {
            values.insert(0, None);
        }
        domains.push(values);
    }
    let total = domains.iter().try_fold(1u64, |total, domain| {
        total.checked_mul(u64::try_from(domain.len()).ok()?)
    });
    if total.is_none_or(|total| total > system.max_candidates()) {
        return Err(StepVerdict::Stopped(ReachedLimit {
            limit: ModelCheckLimit::MaxCandidates,
            value: system.max_candidates(),
        }));
    }
    let mut digits = vec![0_usize; domains.len()];
    let mut states = Vec::new();
    'assignments: loop {
        if domains.iter().any(Vec::is_empty) {
            break;
        }
        admit_work()?;
        let mut state = mapped.visible.clone();
        for ((slot, domain), digit) in mapped.hidden.iter().zip(&domains).zip(&digits) {
            let Some(Some(value)) = domain.get(*digit) else {
                continue;
            };
            if let Some(object) = state.object_mut(&slot.object.population, &slot.object.key) {
                object.fields.insert(slot.field.clone(), value.clone());
            }
        }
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
    abstract_successors: &mut u64,
    merge_candidate_states: bool,
    admit_work: &mut dyn FnMut() -> Result<(), StepVerdict>,
    passes: impl FnOnce(Taken, Vec<ModelState>) -> StepVerdict,
) -> StepVerdict {
    let AbstractCall {
        operation,
        arguments,
    } = call;
    let completions = match completions_with_admission(abstract_system, mapped, admit_work) {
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
            if let Err(verdict) = admit_work() {
                return verdict;
            }
            let judged = match abstract_system.judge_application(&AbstractApplication {
                pre: before,
                receiver: &arguments.receiver,
                operation,
                arguments: &arguments.supplied,
                post,
                result: arguments.result.as_ref(),
            }) {
                Ok(judged) => judged,
                Err(stop) => return stop_verdict(abstract_system, stop),
            };
            *abstract_successors =
                abstract_successors.saturating_add(u64::try_from(judged.len()).unwrap_or(u64::MAX));
            for found in judged {
                let Ok(key) = abstract_system.transition_key(&found.transition) else {
                    return fault("transition-encodes");
                };
                match found.judgement {
                    Judgement::Accepted => {
                        next.push(post.clone());
                        if !mapped.hidden.is_empty() {
                            let Ok((pre_key, _)) = abstract_system.state_key_of(before) else {
                                return fault("candidate-state-encodes");
                            };
                            let Ok((post_key, _)) = abstract_system.state_key_of(post) else {
                                return fault("candidate-state-encodes");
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
                            let Ok((pre_key, _)) = abstract_system.state_key_of(before) else {
                                return fault("candidate-state-encodes");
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
            sorted(abstract_system, next)
        } else if merge_candidate_states {
            sorted_merged_candidates(abstract_system, next, &mut candidate_steps)
        } else {
            sorted_with_duplicate_candidates(abstract_system, next, &candidate_steps)
        };
        let (taken, next) = match (canonical(abstract_system, accepted), next_result) {
            (Ok(taken), Ok(next)) => (taken, next),
            (Err(verdict), _) | (_, Err(verdict)) => return verdict,
        };
        if !mapped.hidden.is_empty() && !merge_candidate_states {
            if let Err(verdict) =
                assign_post_candidates(abstract_system, &next, &mut candidate_steps)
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
pub fn state_key(
    system: &ModelSystem<'_>,
    state: &ModelState,
) -> Option<fsl_eval::simulation::StateKey> {
    system
        .state_key_of(state)
        .ok()
        .map(|(bytes, _)| fsl_eval::simulation::StateKey::from_canonical_bytes(bytes))
}

/// The verdict of a mapping that gave no state, for the state at `position`,
/// whose state key the evaluation reads.
fn mapping_verdict(
    state_key: impl FnOnce() -> Option<fsl_eval::simulation::StateKey>,
    position: u64,
    failure: MappingFailure,
) -> StepVerdict {
    match failure {
        MappingFailure::Undefined { row, object, cause } => {
            let Some(state_key) = state_key() else {
                return fault("concrete-state-encodes");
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
