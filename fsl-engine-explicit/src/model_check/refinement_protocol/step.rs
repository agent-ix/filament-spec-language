// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit-state checking of protocol refinement steps.

mod closure;
pub(crate) use closure::ClosureSearch;
use closure::{protocol_closure_traces, ClosureError};

use filament_exact::Value;
use filament_semantic_value::catalog::InternalFault;
use fsl_engine_kernel::model_check::refinement_kernel::{
    expression::read_expression,
    history::history_environment,
    map::{lift_value, object_of, MapError},
    read::step_target,
    step::{
        check_initial, check_step_inner, fails, fault, passes, protocol_class_named, step_row,
        stop_verdict, undefined, visible_part, Soft, StepProduct,
    },
};
use fsl_engine_kernel::model_check::refinement_protocol_system::AbstractProtocolSystem;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ModelFinding, ModelSimState, ModelSystem, ResolvedStep, RowReading,
};
use fsl_eval::simulation::{ExpansionFailure, StateKeyError};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::Setting;
use fsl_replay_base::certificate::simulation::vocabulary::{
    ProtocolCandidate, ProtocolTrace, Taken,
};
use fsl_replay_base::model_check::counterexample::{
    MappingRowRef, MappingSite, RefinementFailure, StepArgument, UndefinedEvaluation,
    UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::model_check::refusal::ModelCheckRefusal;
use fsl_replay_base::proof_result::refinement_values::{
    EvalFailure, MappingUndetermined, Undetermined,
};
use fsl_replay_base::refinement::failure::vocabulary::{StepResult, StepVerdict};
use fsl_replay_base::refinement::map::vocabulary::Lifting;
use fsl_replay_base::refinement::read::vocabulary::{
    MappingTarget as StepTarget, RefinementRead, StepMapping,
};
use fsl_replay_base::refinement::step::vocabulary::{ConcreteStep, RefinementPosition};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

/// FR-148: check an initial state while charging protocol closure to the
/// caller's total transition limit.
#[allow(
    clippy::too_many_arguments,
    reason = "the bounded initial check uses both admitted systems and product accounting"
)]
#[implements("FR-148-AC-15")]
pub(crate) fn check_protocol_initial_with_transition_limit(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    protocol: &AbstractProtocolSystem<'_>,
    index: usize,
    concrete_initial: &ModelState,
    max_transitions: u64,
    already_consumed: u64,
    retained: Option<&Budget>,
    search: ClosureSearch<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<StepResult, ModelCheckRefusal> {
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
    let visible_key = match abstract_system
        .state_key_of(&visible_part(refinement, &post.abstract_states[0]), ctx)
    {
        Ok((key, _)) => key,
        Err(error) => {
            return Ok(StepResult {
                verdict: key_verdict(abstract_system, error, "mapped-state-encodes"),
                abstract_successors: 0,
            })
        }
    };
    let mut roots = Vec::new();
    let mut initial = protocol.initial();
    while let Some(candidate) = initial.next_with(ctx) {
        let candidate = candidate.map_err(ModelCheckRefusal::Protocol)?;
        let Some(state) = protocol.model_state(&candidate) else {
            return Ok(StepResult {
                verdict: fault("candidate-belongs-to-admitted-system"),
                abstract_successors: 0,
            });
        };
        let key = match abstract_system.state_key_of(&visible_part(refinement, state.state()), ctx)
        {
            Ok((key, _)) => key,
            Err(error) => {
                return Ok(StepResult {
                    verdict: key_verdict(abstract_system, error, "initial-state-encodes"),
                    abstract_successors: 0,
                });
            }
        };
        if key == visible_key {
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
        search,
        ctx,
    ) {
        Ok(closure) => closure,
        Err(ClosureError::Storage(error)) => return Err(error.into()),
        Err(ClosureError::Verdict(verdict)) => {
            return Ok(StepResult {
                verdict: *verdict,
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
        let Some(state) = protocol.model_state(candidate) else {
            return Ok(StepResult {
                verdict: fault("candidate-belongs-to-admitted-system"),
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

/// FR-148: decide a protocol step while charging closure to the caller's
/// total transition limit.
#[allow(
    clippy::too_many_arguments,
    reason = "the bounded step check uses both admitted systems and product accounting"
)]
#[implements("FR-148-AC-15")]
pub(crate) fn check_protocol_step_with_transition_limit(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    protocol: &AbstractProtocolSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    max_transitions: u64,
    already_consumed: u64,
    retained: Option<&Budget>,
    search: ClosureSearch<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<StepResult, ModelCheckRefusal> {
    let row = step
        .transition
        .and_then(|transition| step_row(refinement, transition));
    let protocol_node = row.is_some_and(|row| matches!(step_target(row), StepTarget::Node { .. }));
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
            return Ok(StepResult {
                verdict: fails(RefinementFailure::NoAbstractMatch {
                    position: step.position,
                }),
                abstract_successors: model_result.abstract_successors,
            });
        }
        return Ok(model_result);
    };
    let row = step
        .transition
        .and_then(|transition| step_row(refinement, transition));
    if row.is_some_and(|row| matches!(step_target(row), StepTarget::Any)) {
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
            search,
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
            search,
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
        return Ok(StepResult {
            verdict: passes(*post, Taken::Stutter),
            abstract_successors: model_result.abstract_successors,
        });
    }
    let accepted = match *taken {
        Taken::Abstract(accepted) => accepted,
        Taken::CandidateSteps(steps) => steps
            .into_iter()
            .filter_map(|step| step.transition)
            .collect(),
        _ => {
            return Ok(StepResult {
                verdict: fault("a-model-operation-row-yields-model-transitions"),
                abstract_successors: model_result.abstract_successors,
            });
        }
    };
    let visible_key = match abstract_system
        .state_key_of(&visible_part(refinement, &post.abstract_states[0]), ctx)
    {
        Ok((key, _)) => key,
        Err(error) => {
            return Ok(StepResult {
                verdict: key_verdict(abstract_system, error, "mapped-state-encodes"),
                abstract_successors: model_result.abstract_successors,
            });
        }
    };
    let mut matching = Vec::new();
    let mut count = model_result.abstract_successors;
    for before in &pre.abstract_protocol_states {
        let expansion = match protocol.successors(before, ctx) {
            Ok(expansion) => expansion,
            Err(stop) => {
                return Ok(StepResult {
                    verdict: carried(protocol.model(), stop, "protocol-expansion"),
                    abstract_successors: count,
                });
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
            let Some(state) = protocol.model_state(&candidate) else {
                return Ok(StepResult {
                    verdict: fault("candidate-belongs-to-admitted-system"),
                    abstract_successors: count,
                });
            };
            let key =
                match abstract_system.state_key_of(&visible_part(refinement, state.state()), ctx) {
                    Ok((key, _)) => key,
                    Err(error) => {
                        return Ok(StepResult {
                            verdict: key_verdict(
                                abstract_system,
                                error,
                                "protocol-model-state-encodes",
                            ),
                            abstract_successors: count,
                        });
                    }
                };
            if key == visible_key {
                match make_protocol_trace(
                    protocol,
                    before.clone(),
                    vec![transition],
                    vec![candidate],
                    ctx,
                ) {
                    Ok(trace) => matching.push(trace),
                    Err(verdict) => {
                        return Ok(StepResult {
                            verdict: *verdict,
                            abstract_successors: count,
                        });
                    }
                }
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
        search,
        ctx,
    ) {
        Ok(closure) => closure,
        Err(ClosureError::Storage(error)) => return Err(error.into()),
        Err(ClosureError::Verdict(verdict)) => {
            return Ok(StepResult {
                verdict: *verdict,
                abstract_successors: count,
            });
        }
    };
    count = count.saturating_add(closure_count);
    let mut candidates = paths
        .iter()
        .map(|path| path.endpoint().clone())
        .collect::<Vec<_>>();
    let keys: &EvalContext<'_> = ctx;
    candidates
        .sort_by_key(|candidate| protocol.state_key(candidate, keys).ok().map(|(key, _)| key));
    candidates.dedup_by(|later, earlier| {
        protocol.state_key(later, keys).ok().map(|(key, _)| key)
            == protocol.state_key(earlier, keys).ok().map(|(key, _)| key)
    });
    if candidates.is_empty() {
        return Ok(StepResult {
            verdict: fails(RefinementFailure::NoAbstractMatch {
                position: step.position,
            }),
            abstract_successors: count,
        });
    }
    let mut model_states = Vec::with_capacity(candidates.len());
    for candidate in &candidates {
        let Some(state) = protocol.model_state(candidate) else {
            return Ok(StepResult {
                verdict: fault("candidate-belongs-to-admitted-system"),
                abstract_successors: count,
            });
        };
        model_states.push(state.state().clone());
    }
    post.abstract_states = model_states;
    post.abstract_protocol_states = candidates;
    Ok(StepResult {
        verdict: passes(*post, Taken::ProtocolPathRefs(paths)),
        abstract_successors: count,
    })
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
    search: ClosureSearch<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<StepResult, ModelCheckRefusal> {
    let mapped = match post.abstract_states.first() {
        Some(state) => state,
        None => {
            return Ok(StepResult {
                verdict: fault("a-mapped-post-state-exists"),
                abstract_successors: count,
            });
        }
    };
    let visible = visible_part(refinement, mapped);
    let visible_key = match abstract_system.state_key_of(&visible, ctx) {
        Ok((key, _)) => key,
        Err(error) => {
            return Ok(StepResult {
                verdict: key_verdict(abstract_system, error, "mapped-state-encodes"),
                abstract_successors: count,
            });
        }
    };
    let pre_visible = pre
        .abstract_states
        .first()
        .map(|state| visible_part(refinement, state));
    let stuttered = match pre_visible.map(|state| abstract_system.state_key_of(&state, ctx)) {
        None => false,
        Some(Ok((key, _))) => key == visible_key,
        Some(Err(fsl_eval::simulation::StateKeyError::Encoding(_))) => false,
        Some(Err(error)) => {
            return Ok(StepResult {
                verdict: key_verdict(abstract_system, error, "pre-state-encodes"),
                abstract_successors: count,
            });
        }
    };
    let mut seeds: Vec<ProtocolTrace> = if stuttered {
        let mut traces = Vec::new();
        for state in &pre.abstract_protocol_states {
            match make_protocol_trace(protocol, state.clone(), Vec::new(), Vec::new(), ctx) {
                Ok(trace) => traces.push(trace),
                Err(verdict) => {
                    return Ok(StepResult {
                        verdict: *verdict,
                        abstract_successors: count,
                    });
                }
            }
        }
        traces
    } else {
        Vec::new()
    };
    match taken {
        Taken::Abstract(_) | Taken::CandidateSteps(_) | Taken::Stutter | Taken::Failing => {}
        Taken::Protocol(_) | Taken::ProtocolTraces(_) | Taken::ProtocolPathRefs(_) => {
            return Ok(StepResult {
                verdict: fault("any-row-is-decided-before-protocol-matching"),
                abstract_successors: count,
            });
        }
    }
    let internal: std::collections::BTreeSet<&str> =
        super::read::abstract_internal_names(refinement).collect();
    for before in &pre.abstract_protocol_states {
        let expansion = match protocol.successors(before, ctx) {
            Ok(expansion) => expansion,
            Err(stop) => {
                return Ok(StepResult {
                    verdict: carried(protocol.model(), stop, "protocol-expansion"),
                    abstract_successors: count,
                });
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
            let Some(state) = protocol.model_state(&candidate) else {
                return Ok(StepResult {
                    verdict: fault("candidate-belongs-to-admitted-system"),
                    abstract_successors: count,
                });
            };
            let key =
                match abstract_system.state_key_of(&visible_part(refinement, state.state()), ctx) {
                    Ok((key, _)) => key,
                    Err(error) => {
                        return Ok(StepResult {
                            verdict: key_verdict(
                                abstract_system,
                                error,
                                "protocol-model-state-encodes",
                            ),
                            abstract_successors: count,
                        });
                    }
                };
            if key == visible_key {
                match make_protocol_trace(
                    protocol,
                    before.clone(),
                    vec![transition],
                    vec![candidate],
                    ctx,
                ) {
                    Ok(trace) => seeds.push(trace),
                    Err(verdict) => {
                        return Ok(StepResult {
                            verdict: *verdict,
                            abstract_successors: count,
                        });
                    }
                }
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
        search,
        ctx,
    ) {
        Ok(closure) => closure,
        Err(ClosureError::Storage(error)) => return Err(error.into()),
        Err(ClosureError::Verdict(verdict)) => {
            return Ok(StepResult {
                verdict: *verdict,
                abstract_successors: count,
            });
        }
    };
    count = count.saturating_add(closure_count);
    let mut candidates = paths
        .iter()
        .map(|path| path.endpoint().clone())
        .collect::<Vec<_>>();
    let keys: &EvalContext<'_> = ctx;
    candidates
        .sort_by_key(|candidate| protocol.state_key(candidate, keys).ok().map(|(key, _)| key));
    candidates.dedup_by(|later, earlier| {
        protocol.state_key(later, keys).ok().map(|(key, _)| key)
            == protocol.state_key(earlier, keys).ok().map(|(key, _)| key)
    });
    if candidates.is_empty() {
        return Ok(StepResult {
            verdict: fails(RefinementFailure::NoAbstractMatch {
                position: step.position,
            }),
            abstract_successors: count,
        });
    }
    let mut model_states = Vec::with_capacity(candidates.len());
    for candidate in &candidates {
        let Some(state) = protocol.model_state(candidate) else {
            return Ok(StepResult {
                verdict: fault("candidate-belongs-to-admitted-system"),
                abstract_successors: count,
            });
        };
        model_states.push(state.state().clone());
    }
    post.abstract_states = model_states;
    post.abstract_protocol_states = candidates;
    let traces: Vec<_> = paths
        .into_iter()
        .filter(|path| !path.seed.transitions.is_empty() || path.tail.is_some())
        .collect();
    if stuttered && traces.is_empty() {
        return Ok(StepResult {
            verdict: passes(post, Taken::Stutter),
            abstract_successors: count,
        });
    }
    Ok(StepResult {
        verdict: passes(post, Taken::ProtocolPathRefs(traces)),
        abstract_successors: count,
    })
}

#[allow(
    clippy::too_many_arguments,
    reason = "the node row needs both admitted systems and the concrete step context"
)]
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
    search: ClosureSearch<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<StepResult, ModelCheckRefusal> {
    let Some(transition) = step.transition else {
        return Ok(StepResult {
            verdict: fault("a-protocol-node-row-has-a-concrete-transition"),
            abstract_successors: count,
        });
    };
    let Some(row) = step_row(refinement, transition) else {
        return Ok(StepResult {
            verdict: fault("a-protocol-node-row-has-a-concrete-transition"),
            abstract_successors: count,
        });
    };
    let StepTarget::Node {
        protocol: target_protocol,
        node,
        arguments: _,
    } = step_target(row)
    else {
        return Ok(StepResult {
            verdict: fault("a-protocol-node-row-names-a-node"),
            abstract_successors: count,
        });
    };
    if target_protocol.rsplit("::").next() != Some(protocol.protocol_name()) {
        return Ok(StepResult {
            verdict: fault("a-node-row-names-the-selected-protocol"),
            abstract_successors: count,
        });
    }
    let Some(application) = transition.applied_application() else {
        return Ok(StepResult {
            verdict: fault("protocol-node-arguments-require-an-applied-operation"),
            abstract_successors: count,
        });
    };
    let resolved = match concrete_system.resolve_step(&pre.concrete, application, step.post, ctx) {
        Ok(Some(resolved)) => resolved,
        Ok(None) => {
            return Ok(StepResult {
                verdict: fault("a-protocol-node-row-resolves-its-concrete-step"),
                abstract_successors: count,
            });
        }
        Err(stop) => {
            return Ok(StepResult {
                verdict: carried(
                    concrete_system,
                    stop,
                    "a-protocol-node-row-resolves-its-concrete-step",
                ),
                abstract_successors: count,
            });
        }
    };
    let (evaluated, soft) = match evaluate_node_arguments(
        refinement,
        (concrete_system, abstract_system),
        pre,
        step,
        (row, &resolved),
        &protocol.node_binder_types(node),
        ctx,
    ) {
        Ok(result) => result,
        Err(verdict) => {
            return Ok(StepResult {
                verdict,
                abstract_successors: count,
            });
        }
    };
    if let Some(verdict) = soft.first() {
        return Ok(StepResult {
            verdict,
            abstract_successors: count,
        });
    }
    let Some(evaluated) = evaluated else {
        return Ok(StepResult {
            verdict: fault("a-protocol-node-row-arguments-resolve"),
            abstract_successors: count,
        });
    };
    let visible = post
        .abstract_states
        .first()
        .map(|state| visible_part(refinement, state));
    let Some(visible) = visible else {
        return Ok(StepResult {
            verdict: fault("a-mapped-post-state-exists"),
            abstract_successors: count,
        });
    };
    let visible_key = match abstract_system.state_key_of(&visible, ctx) {
        Ok((key, _)) => key,
        Err(error) => {
            return Ok(StepResult {
                verdict: key_verdict(abstract_system, error, "mapped-state-encodes"),
                abstract_successors: count,
            });
        }
    };
    let mut matching = Vec::new();
    for before in &pre.abstract_protocol_states {
        let expansion = match protocol.successors(before, ctx) {
            Ok(expansion) => expansion,
            Err(stop) => {
                return Ok(StepResult {
                    verdict: carried(protocol.model(), stop, "protocol-expansion"),
                    abstract_successors: count,
                });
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
            let Some(state) = protocol.model_state(&candidate) else {
                return Ok(StepResult {
                    verdict: fault("candidate-belongs-to-admitted-system"),
                    abstract_successors: count,
                });
            };
            let key =
                match abstract_system.state_key_of(&visible_part(refinement, state.state()), ctx) {
                    Ok((key, _)) => key,
                    Err(error) => {
                        return Ok(StepResult {
                            verdict: key_verdict(
                                abstract_system,
                                error,
                                "protocol-model-state-encodes",
                            ),
                            abstract_successors: count,
                        });
                    }
                };
            if key == visible_key {
                match make_protocol_trace(
                    protocol,
                    before.clone(),
                    vec![candidate_transition],
                    vec![candidate],
                    ctx,
                ) {
                    Ok(trace) => matching.push(trace),
                    Err(verdict) => {
                        return Ok(StepResult {
                            verdict: *verdict,
                            abstract_successors: count,
                        });
                    }
                }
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
        search,
        ctx,
    ) {
        Ok(closure) => closure,
        Err(ClosureError::Storage(error)) => return Err(error.into()),
        Err(ClosureError::Verdict(verdict)) => {
            return Ok(StepResult {
                verdict: *verdict,
                abstract_successors: count,
            });
        }
    };
    count = count.saturating_add(closure_count);
    let mut candidates = paths
        .iter()
        .map(|path| path.endpoint().clone())
        .collect::<Vec<_>>();
    let keys: &EvalContext<'_> = ctx;
    candidates
        .sort_by_key(|candidate| protocol.state_key(candidate, keys).ok().map(|(key, _)| key));
    candidates.dedup_by(|later, earlier| {
        protocol.state_key(later, keys).ok().map(|(key, _)| key)
            == protocol.state_key(earlier, keys).ok().map(|(key, _)| key)
    });
    if candidates.is_empty() {
        return Ok(StepResult {
            verdict: fails(RefinementFailure::NoAbstractMatch {
                position: step.position,
            }),
            abstract_successors: count,
        });
    }
    let mut model_states = Vec::with_capacity(candidates.len());
    for candidate in &candidates {
        let Some(state) = protocol.model_state(candidate) else {
            return Ok(StepResult {
                verdict: fault("candidate-belongs-to-admitted-system"),
                abstract_successors: count,
            });
        };
        model_states.push(state.state().clone());
    }
    post.abstract_states = model_states;
    post.abstract_protocol_states = candidates;
    Ok(StepResult {
        verdict: passes(post, Taken::ProtocolPathRefs(paths)),
        abstract_successors: count,
    })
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

fn protocol_closure(
    refinement: &dyn RefinementRead,
    system: &AbstractProtocolSystem<'_>,
    seeds: Vec<ProtocolCandidate>,
    remaining_transitions: u64,
    transition_limit: u64,
    retained: Option<&Budget>,
    search: ClosureSearch<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<(Vec<ProtocolCandidate>, u64), ClosureError> {
    let mut traces = Vec::with_capacity(seeds.len());
    for start in seeds {
        traces.push(make_protocol_trace(
            system,
            start,
            Vec::new(),
            Vec::new(),
            ctx,
        )?);
    }
    let (traces, expanded) = protocol_closure_traces(
        refinement,
        system,
        traces,
        remaining_transitions,
        transition_limit,
        retained,
        search,
        ctx,
    )?;
    let mut keyed = Vec::new();
    for trace in traces {
        let candidate = trace.endpoint().clone();
        let (key, _) = system
            .state_key(&candidate, ctx)
            .map_err(|error| Box::new(protocol_key_verdict(system, error)))?;
        keyed.push((key, candidate));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|later, earlier| later.0 == earlier.0);
    Ok((
        keyed.into_iter().map(|(_, candidate)| candidate).collect(),
        expanded,
    ))
}

fn make_protocol_trace(
    system: &AbstractProtocolSystem<'_>,
    start: ProtocolCandidate,
    transitions: Vec<fsl_eval::simulation::protocol::ProtocolTransition>,
    candidates: Vec<ProtocolCandidate>,
    ctx: &EvalContext<'_>,
) -> Result<ProtocolTrace, Box<StepVerdict>> {
    let start_key = system
        .state_key(&start, ctx)
        .map_err(|error| Box::new(protocol_key_verdict(system, error)))?
        .0;
    let candidate_keys = candidates
        .iter()
        .map(|candidate| {
            system
                .state_key(candidate, ctx)
                .map(|(key, _)| key)
                .map_err(|error| Box::new(protocol_key_verdict(system, error)))
        })
        .collect::<Result<Vec<_>, _>>()?;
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
        // A cancelled run decides nothing; the product polls its handle
        // before each edge and settles the cancellation itself.
        Err(BudgetStop::Cancelled(_)) => Err(Box::new(StepVerdict::Undetermined(
            Undetermined::UndecidedSuccessor,
        ))),
        // A kernel stop stays the route's stop.
        Err(BudgetStop::Kernel(stop)) => Err(Box::new(StepVerdict::NativeConstruction(
            ExpansionFailure::from_stop(stop),
        ))),
        Err(BudgetStop::NotHeld(_)) => Err(Box::new(fault("a-byte-charge-is-no-kernel-charge"))),
    }
}

/// The verdict for a stopped evaluation whose own failure is the broken
/// invariant `invariant`: a carried stop stays the stop.
pub(super) fn carried(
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

/// The verdict for a state key `error` of `system`: an encoding refusal is
/// the broken invariant `invariant`, and a stop is carried.
pub(super) fn key_verdict(
    system: &ModelSystem<'_>,
    error: StateKeyError,
    invariant: &'static str,
) -> StepVerdict {
    match error {
        StateKeyError::Encoding(_) => fault(invariant),
        StateKeyError::Stopped(stop) => stop_verdict(system, ExpansionFailure::Stopped(stop)),
        StateKeyError::NotAStop(stop) => {
            stop_verdict(system, super::super::liveness::non_stop_expansion(stop))
        }
    }
}

/// [`key_verdict`] for a protocol candidate's state key.
pub(super) fn protocol_key_verdict(
    system: &AbstractProtocolSystem<'_>,
    error: StateKeyError,
) -> StepVerdict {
    key_verdict(system.model(), error, "protocol-state-encodes")
}

pub(crate) fn protocol_class(
    system: &AbstractProtocolSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<String> {
    protocol_class_named(system.protocol_name(), transition)
}

/// FR-379: build the exact visible observation label of an admitted protocol
/// transition, including its complete typed binder record.
pub(super) fn protocol_observation_label(
    protocol: &AbstractProtocolSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Result<fsl_replay_base::model_check::counterexample::refinement::ObservationLabel, InternalFault>
{
    let step = protocol_transition_class(protocol, transition)
        .ok_or_else(|| InternalFault::new("refinement-relation", "protocol-class-exists"))?;
    let binder = protocol
        .binder_record_json(transition)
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
                    Ok(
                        fsl_replay_base::model_check::counterexample::refinement::ObservationField {
                            field: field.to_owned(),
                            value,
                        },
                    )
                })
                .collect::<Result<Vec<_>, InternalFault>>()?,
            None => {
                let names = protocol.binder_names(transition).ok_or_else(|| {
                    InternalFault::new("refinement-relation", "scalar-binder-has-checked-node")
                })?;
                let [field] = names.as_slice() else {
                    return Err(InternalFault::new(
                        "refinement-relation",
                        "scalar-binder-has-one-checked-name",
                    ));
                };
                vec![
                    fsl_replay_base::model_check::counterexample::refinement::ObservationField {
                        field: field.clone(),
                        value,
                    },
                ]
            }
        },
    };
    Ok(
        fsl_replay_base::model_check::counterexample::refinement::ObservationLabel {
            step,
            binder: fields,
        },
    )
}

pub(super) use fsl_replay_base::refinement::step::vocabulary::{
    ProtocolRelationError, ProtocolStateRelation,
};

/// Check the protocol-only refusal-set and terminal-success relations at
/// `position`. `edges` are the already-checked outgoing concrete edges of
/// that product state; a `None` transition is the synthetic terminal stutter
/// and is not a concrete enabled action.
#[implements("FR-136-AC-15")]
pub(crate) fn check_protocol_state_relations(
    refinement: &dyn RefinementRead,
    concrete: &ModelSystem<'_>,
    protocol: &AbstractProtocolSystem<'_>,
    position: &RefinementPosition,
    (concrete_state, terminal): (
        &ModelSimState,
        Option<fsl_eval::simulation::model::TerminalClass>,
    ),
    edges: &[fsl_replay_base::certificate::simulation::vocabulary::CertifiedEdge],
    position_index: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<ProtocolStateRelation, ProtocolRelationError> {
    use fsl_eval::simulation::model::TerminalClass;
    use std::collections::{BTreeMap, BTreeSet};

    let internal: BTreeSet<&str> = super::read::abstract_internal_names(refinement).collect();
    let mut concrete_stable = true;
    let mut concrete_visible = BTreeSet::<Vec<u8>>::new();
    for edge in edges {
        let Some(transition) = &edge.transition else {
            continue;
        };
        let row = step_row(refinement, transition);
        if row.is_some_and(|row| matches!(step_target(row), StepTarget::Stutter | StepTarget::Any))
        {
            concrete_stable = false;
        }
        let mut record_visible =
            |transition: &fsl_eval::simulation::protocol::ProtocolTransition| {
                let class = protocol_transition_class(protocol, transition).ok_or_else(|| {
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
    let mut expanded = 0_u64;
    for candidate in &position.abstract_protocol_states {
        let Some((expansion, terminal)) = protocol
            .successors_and_terminal(candidate, ctx)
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
            .any(|finding| matches!(finding, ModelFinding::ContractUndetermined { .. }))
        {
            return Ok(ProtocolStateRelation::Undetermined { expanded });
        }
        let mut labels = BTreeMap::<
            Vec<u8>,
            fsl_replay_base::model_check::counterexample::refinement::ObservationLabel,
        >::new();
        let mut stable = true;
        for (transition, _) in &expansion.successors {
            // Finishing establishes the protocol's terminal classification;
            // it is not an observable action offered against a concrete step.
            if transition.kind() == fsl_eval::simulation::protocol::StepKind::Finish {
                continue;
            }
            let Some(class) = protocol_transition_class(protocol, transition) else {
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
    if concrete_stable && stable_candidates.iter().any(|stable| *stable) {
        let stable_indices = stable_candidates
            .iter()
            .enumerate()
            .filter_map(|(index, stable)| stable.then_some(index))
            .collect::<Vec<_>>();
        let mut qualifying = Vec::<(
            Vec<u8>,
            fsl_replay_base::model_check::counterexample::refinement::ObservationLabel,
        )>::new();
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
        qualifying.sort_by(|left, right| left.0.cmp(&right.0));
        if let Some((_, label)) = qualifying.into_iter().next() {
            return Ok(ProtocolStateRelation::Decided {
                failure: Some(RefinementFailure::RefusalNotPermitted {
                    position: position_index,
                    label,
                }),
                expanded,
            });
        }
    }
    let has_successor = edges.iter().any(|edge| edge.transition.is_some());
    let concrete_terminal = !has_successor;
    if concrete_terminal {
        let class = match terminal {
            Some(class) => class,
            None => concrete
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
            Some(fsl_replay_base::model_check::counterexample::refinement::TerminalSuccessDirection::ConcreteOnly)
        } else if !concrete_intended && all_abstract_intended {
            Some(fsl_replay_base::model_check::counterexample::refinement::TerminalSuccessDirection::AbstractOnly)
        } else {
            None
        };
        if let Some(direction) = direction {
            return Ok(ProtocolStateRelation::Decided {
                failure: Some(RefinementFailure::TerminalSuccessMismatch {
                    position: position_index,
                    direction,
                }),
                expanded,
            });
        }
    }
    Ok(ProtocolStateRelation::Decided {
        failure: None,
        expanded,
    })
}

fn evaluate_node_arguments(
    refinement: &dyn RefinementRead,
    systems: (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
    (row, resolved): (&dyn StepMapping, &ResolvedStep),
    declared: &[&filament_exact::ValueType],
    ctx: &mut EvalContext<'_>,
) -> Result<NodeArgumentValues, StepVerdict> {
    let (concrete_system, abstract_system) = systems;
    let concrete_operation = &resolved.operation;
    let StepTarget::Node { arguments, .. } = step_target(row) else {
        return Err(fault("a-protocol-node-row-targets-a-node"));
    };
    let history = history_environment(&pre.history, concrete_system, &pre.concrete, ctx).map_err(
        |error| match error {
            MapError::Failed(_) => fault("pre-history-names-its-objects"),
            MapError::Stopped(stop) => stop_verdict(concrete_system, stop),
        },
    )?;
    let observed = concrete_system
        .observe_with_history(&pre.concrete, history, ctx)
        .map_err(|stop| carried(concrete_system, stop, "pre-state-observes"))?;
    let bindings =
        |ctx: &EvalContext<'_>| -> Result<Vec<Value>, StepVerdict> {
            let mut bindings = Vec::with_capacity(resolved.arguments.len().saturating_add(1));
            bindings.push(Value::Reference(resolved.receiver.clone()));
            for argument in &resolved.arguments {
                bindings.push(argument.checked_copy(ctx.bounds(), ctx.builder()).map_err(
                    |stop| stop_verdict(concrete_system, ExpansionFailure::from_stop(stop)),
                )?);
            }
            Ok(bindings)
        };
    let object = object_of(concrete_system, &pre.concrete, &resolved.receiver);
    let mut soft = Soft::default();
    let mut values = Vec::with_capacity(arguments.len());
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
        let copied = bindings(ctx)?;
        let evaluated = match read_expression(*expression, concrete_system, &observed, copied, ctx)
        {
            Err(stop) => {
                return Err(carried(
                    concrete_system,
                    stop,
                    "node-row-argument-evaluates",
                ))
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
                    Err(Lifting::Fault) => Err(fault("node-row-argument-lifts")),
                }
            }
            Ok(RowReading::Undefined(cause)) => {
                let bytes = match concrete_system.state_key_of(step.post.state(), ctx) {
                    Ok((bytes, _)) => bytes,
                    Err(error) => {
                        return Err(key_verdict(concrete_system, error, "post-state-encodes"))
                    }
                };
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

/// Resolve a protocol transition to the operation class used by refinement checks.
pub(crate) fn protocol_transition_class(
    system: &AbstractProtocolSystem<'_>,
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<String> {
    protocol_class(system, transition)
}
