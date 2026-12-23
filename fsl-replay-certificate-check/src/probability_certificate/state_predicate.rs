// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct infinite-trace labels on a checker-owned acyclic model graph.

use super::*;
use fsl_eval::simulation::model::PredicateReading;
use ix_trace_rs::implements;

#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-23")]
pub(super) fn enumerate(
    system: &ModelSystem<'_>,
    target: &ReachTarget,
    binding: Option<&ObjectReference>,
    workload: Option<&Workload>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    acyclic: bool,
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
) -> Result<
    (
        ProbabilityStateEvent,
        CheckerGraph,
        Vec<ProbabilityProductKey>,
    ),
    ProbabilityDocumentError,
> {
    let event = match target {
        ReachTarget::Until(..) => ProbabilityStateEvent::Until,
        ReachTarget::Always(_) => ProbabilityStateEvent::Always,
        ReachTarget::Eventually(_) => return Err(ProbabilityDocumentError::Unsupported),
    };
    let mut model_states = BTreeMap::new();
    let key_error = std::cell::RefCell::new(None);
    let key_of = |state: &ModelSimState| {
        let (bytes, _) = system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &meter.ctx(),
            )
            .map_err(state_key_error)?;
        model_product_key(
            binding,
            &bytes,
            None,
            ProbabilityDocumentIoLimits {
                bytes: limits.bytes,
                storage_bytes: limits.storage_bytes,
            },
            cancel,
        )
        .map_err(|error| {
            *key_error.borrow_mut() = Some(error);
            ExactProbabilityGraphError::ExpansionRefused
        })
    };
    let mut graph = enumerate_model_graph_with_keys(
        system,
        None::<&filament_checked::model::probabilistic::CheckedPredicate>,
        binding,
        workload,
        limits.states,
        limits.edges,
        cancel,
        meter,
        false,
        &key_of,
        &mut |key, state| {
            let copy = system
                .clone_state_within(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    meter.bounds(),
                    meter.storage(),
                )
                .map_err(|error| {
                    *key_error.borrow_mut() = Some(meter.key_refusal(error));
                    ExactProbabilityGraphError::ExpansionRefused
                })?;
            model_states.insert(key.clone(), copy);
            Ok(())
        },
        failure,
    )
    .map_err(|error| {
        if let Some(error) = key_error.borrow_mut().take() {
            return error;
        }
        match error {
            ExactProbabilityGraphError::LimitReached => ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::States,
                bound: limits.states as u64,
                actual: (limits.states as u64).saturating_add(1),
            },
            ExactProbabilityGraphError::EdgeLimitReached => ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Edges,
                bound: limits.edges as u64,
                actual: (limits.edges as u64).saturating_add(1),
            },
            other => other.into(),
        }
    })?;
    // Proof admission is about the original graph, even beyond an initial
    // boundary; FR-202's counterexample role also admits a cyclic subject.
    if acyclic {
        topological_order(&graph, cancel)?;
    }
    let mut pending = VecDeque::from(graph.initial_states.clone());
    let mut stopped = BTreeMap::new();
    let mut failures = Vec::new();
    while let Some(key) = pending.pop_front() {
        poll_cancel(cancel)?;
        if stopped.contains_key(&key) {
            continue;
        }
        let mut state = graph
            .states
            .remove(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let model = model_states
            .remove(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let (verdict, failure) = outcome(
            system,
            target,
            binding,
            &model,
            state.choices.is_empty(),
            cancel,
            meter,
            #[cfg(feature = "test-support")]
            &mut |_| {},
        )?;
        state.terminal = verdict;
        if failure {
            failures.push(key.clone());
        }
        if state.terminal.is_some() {
            state.choices.clear();
        } else {
            for edge in state.choices.iter().flatten() {
                pending.push_back(edge.target.clone());
            }
        }
        stopped.insert(key, state);
    }
    failures.sort();
    graph.states = stopped;
    Ok((event, graph, failures))
}

/// Direct infinite-trace first-state outcome and explicit predicate-failure label.
#[allow(clippy::too_many_arguments)]
#[implements("FR-202-AC-22")]
pub(super) fn outcome(
    system: &ModelSystem<'_>,
    target: &ReachTarget,
    binding: Option<&ObjectReference>,
    model: &ModelSimState,
    terminal: bool,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    #[cfg(feature = "test-support")] observe: &mut dyn FnMut(ProbabilityWitnessSemanticPhase),
) -> Result<(Option<bool>, bool), ProbabilityDocumentError> {
    // The test-only observer makes this closure mutable in that build.
    #[allow(unused_mut)]
    let mut read = |predicate| -> Result<bool, ProbabilityDocumentError> {
        #[cfg(feature = "test-support")]
        observe(ProbabilityWitnessSemanticPhase::PredicateEntered);
        let readings =
            system.state_predicates(model, &[(predicate, binding)], &mut meter.ctx_mut());
        #[cfg(feature = "test-support")]
        if cancel.tripped().is_none() {
            observe(ProbabilityWitnessSemanticPhase::PredicateReturned);
        }
        poll_cancel(cancel)?;
        let readings = readings.map_err(|error| match error {
            fsl_eval::simulation::ExpansionFailure::Stopped(stop) => meter.stop_record_error(stop),
            error => ProbabilityDocumentError::Build(Box::new(
                crate::ExactProbBuildIssue::Expansion(error),
            )),
        })?;
        match readings.into_iter().next() {
            Some(PredicateReading::True) => Ok(true),
            Some(PredicateReading::False) => Ok(false),
            Some(PredicateReading::Refused(outcome)) => Err(ProbabilityDocumentError::Build(
                Box::new(crate::ExactProbBuildIssue::PredicateShared(outcome)),
            )),
            Some(PredicateReading::Undefined { cause, .. }) => {
                Err(ProbabilityDocumentError::UndefinedPredicate(cause))
            }
            _ => Err(ExactProbabilityGraphError::ExpansionRefused.into()),
        }
    };
    let (success, failure) = match target {
        ReachTarget::Until(from, target) => {
            let target = read(target)?;
            (target, !target && !read(from)?)
        }
        ReachTarget::Always(predicate) => {
            let predicate = read(predicate)?;
            (predicate && terminal, !predicate)
        }
        ReachTarget::Eventually(_) => return Err(ProbabilityDocumentError::Unsupported),
    };
    Ok((
        if success {
            Some(true)
        } else if failure || terminal {
            Some(false)
        } else {
            None
        },
        failure,
    ))
}
