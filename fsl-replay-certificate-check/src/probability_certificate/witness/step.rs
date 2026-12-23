// SPDX-License-Identifier: AGPL-3.0-or-later
//! Semantic step replay shared by finite path sets and undefined paths.
use super::*;
use ix_trace_rs::implements;

pub(super) fn same_model_state(
    left: &ProbabilityProductKey,
    right: &ProbabilityProductKey,
    limits: &ExactProbLimits,
    storage: &mut u64,
    cancel: &Cancel,
) -> Result<bool, ProbabilityWitnessError> {
    document::same_model_state_key(left, right, limits.document, cancel, storage)
        .map_err(bounded::document_error)
}

/// Full byte equality is a schema check here because `right` is a canonical
/// product key generated from the replayed model state. Account for both
/// retained encodings before comparing the untrusted selected key.
#[implements("FR-202-AC-5")]
pub(super) fn same_product_key(
    left: &ProbabilityProductKey,
    right: &ProbabilityProductKey,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    storage: &mut u64,
) -> Result<bool, ProbabilityWitnessError> {
    document::same_product_key(left, right, limits.document, cancel, storage)
        .map_err(bounded::document_error)
}

/// Preserve the entry point's established settlement of a semantic action refusal.
#[derive(Clone, Copy)]
pub(super) enum ActionRefusal {
    ExpansionRefused,
    UnsupportedDraw,
    /// Measure replay has independently checked the pending post-state policy.
    CheckedResidual,
    /// Timed replay has independently matched an operation against its tied
    /// due-episode member, whose schedule differs from the episode representative.
    TimedDueEpisode,
}
impl ActionRefusal {
    fn error(self) -> ExactProbabilityGraphError {
        match self {
            Self::ExpansionRefused => ExactProbabilityGraphError::ExpansionRefused,
            Self::UnsupportedDraw | Self::CheckedResidual | Self::TimedDueEpisode => {
                ExactProbabilityGraphError::UnsupportedDraw
            }
        }
    }
}

pub(super) fn scheduler<'a>(
    rows: &'a [(ProbabilityProductKey, ProductAction)],
    limits: &ExactProbLimits,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    cancel: &Cancel,
) -> Result<BTreeMap<&'a ProbabilityProductKey, &'a ProductAction>, ProbabilityWitnessError> {
    if rows.len() > limits.model.limits.max_states {
        return Err(ExactProbabilityGraphError::LimitReached.into());
    }
    let mut parsed = BTreeMap::new();
    let mut previous = None;
    for (key, action) in rows {
        bounded::visit(meter, cancel)?;
        if previous.is_some_and(|previous| previous >= key) {
            return Err(ProbabilityWitnessError::Refused);
        }
        previous = Some(key);
        bounded::retain(
            key.as_bytes().len().saturating_add(
                action
                    .to_bytes()
                    .map_err(|_| ProbabilityWitnessError::Refused)?
                    .len(),
            ),
            storage,
            limits,
        )?;
        parsed.insert(key, action);
    }
    Ok(parsed)
}

/// A model state's key bytes, `None` when the state has no key encoding; a
/// kernel stop is the error.
fn model_bytes(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<Vec<u8>>, ProbabilityWitnessError> {
    match system.state_key(
        state,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &meter.ctx(),
    ) {
        Ok((bytes, _)) => Ok(Some(bytes)),
        Err(fsl_eval::simulation::StateKeyError::Encoding(_)) => Ok(None),
        Err(fsl_eval::simulation::StateKeyError::Stopped(stop)) => {
            Err(meter.stop_record_error(stop).into())
        }
        Err(fsl_eval::simulation::StateKeyError::NotAStop(failure)) => {
            Err(crate::state_key_failure(failure).into())
        }
    }
}

#[implements("FR-202-AC-5")]
#[allow(clippy::too_many_arguments)]
pub(super) fn replay<T>(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    workload: Option<&Workload>,
    step: &ProbabilityWitnessStep,
    limits: &ExactProbLimits,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    edges: &mut usize,
    cancel: &Cancel,
    action_refusal: ActionRefusal,
    mut project: impl FnMut(
        &ModelSimState,
        &[(filament_exact::Identifier, SemanticValue)],
        &ProbabilityCheck<'_>,
        &mut u64,
    ) -> Result<Option<T>, ProbabilityWitnessError>,
) -> Result<(Rational, ModelSimState, T), ProbabilityWitnessError> {
    if step
        .resolved
        .as_ref()
        .is_some_and(|resolved| resolved != &step.post_key)
    {
        return Err(ProbabilityWitnessError::Refused);
    }
    if matches!(step.choice, ProductAction::TerminalStutter) {
        if step.action.is_some()
            || step.transition.is_some()
            || step.draw.is_some()
            || !step.elapsed.is_zero()
        {
            return Err(ProbabilityWitnessError::Refused);
        }
        let mut issue = None;
        let distributions =
            model_distributions(system, state, workload, cancel, meter, &mut |failure| {
                issue = Some(failure)
            })
            .map_err(|error| {
                issue.map_or(ProbabilityWitnessError::Graph(error), |issue| {
                    ProbabilityWitnessError::Build(Box::new(issue))
                })
            })?;
        if !distributions.is_empty()
            || model_bytes(system, state, meter)? != model_bytes(system, &step.post, meter)?
        {
            return Err(ProbabilityWitnessError::Refused);
        }
        let rewards = system
            .zero_rewards(&meter.ctx())
            .map_err(|stop| ProbabilityWitnessError::from(meter.stop_error(stop)))?;
        let Some(projected) = project(state, &rewards, meter, storage)? else {
            return Err(ProbabilityWitnessError::Refused);
        };
        *edges = edges
            .checked_add(1)
            .ok_or(ExactProbabilityGraphError::TooManyEdges)?;
        if *edges > limits.model.limits.max_transitions {
            return Err(ExactProbabilityGraphError::EdgeLimitReached.into());
        }
        let state = system
            .clone_state_within(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                meter.bounds(),
                meter.storage(),
            )
            .map_err(|error| ProbabilityWitnessError::from(meter.key_refusal(error)))?;
        return Ok((meter.integer(1)?, state, projected));
    }
    let ProductAction::Identity(schedule) = &step.choice else {
        return Err(ProbabilityWitnessError::Refused);
    };
    let (Some(action), Some(transition), Some(draw)) = (&step.action, &step.transition, &step.draw)
    else {
        return Err(ProbabilityWitnessError::Refused);
    };
    if !step.elapsed.is_zero()
        || (!matches!(action_refusal, ActionRefusal::TimedDueEpisode)
            && crate::Schedule::of(system, action).as_ref() != Ok(schedule))
    {
        return Err(ProbabilityWitnessError::Refused);
    }
    // A selected post-state key is enough to replay this step even when its
    // draw has sibling post-states. The single-successor distribution check
    // below is for graph certificates; this path re-expands the action and
    // matches the selected candidate against its complete product key.
    if !matches!(action_refusal, ActionRefusal::CheckedResidual) && step.resolved.is_none() {
        let mut issue = None;
        model_distributions(system, state, workload, cancel, meter, &mut |failure| {
            issue = Some(failure)
        })
        .map_err(|error| {
            issue.map_or(ProbabilityWitnessError::Graph(error), |issue| {
                ProbabilityWitnessError::Build(Box::new(issue))
            })
        })?;
    }
    let mut candidates = Vec::new();
    if let Some(workload) = workload {
        for candidate in system
            .weighted_steps(state, workload, &mut meter.ctx_mut())
            .map_err(|stop| cancelled_expansion(stop, cancel, meter))?
            .map_err(|_| ExactProbabilityGraphError::UnsupportedDraw)?
        {
            if candidate.identity.as_ref() == Some(action)
                && candidate.transition == TransitionId::Operation(transition.clone())
                && same_values(&candidate.random, draw)
            {
                candidates.push((candidate.probability, candidate.post, candidate.rewards));
            }
        }
    } else {
        for candidate in system
            .actions(state, &mut meter.ctx_mut())
            .map_err(|stop| cancelled_expansion(stop, cancel, meter))?
            .map_err(|_| action_refusal.error())?
        {
            if candidate.identity != *action {
                continue;
            }
            for candidate_draw in candidate.draws {
                if !same_values(&candidate_draw.random, draw) {
                    continue;
                }
                for (candidate_transition, post) in candidate_draw.successors {
                    if candidate_transition == *transition {
                        candidates.push((
                            meter.copy(&candidate_draw.probability)?,
                            post,
                            crate::probability_certificate::copy_rewards(
                                &candidate_draw.rewards,
                                meter,
                            )?,
                        ));
                    }
                }
            }
        }
    }
    let mut matched = None;
    for (probability, post, rewards) in candidates {
        bounded::visit(meter, cancel)?;
        if post.anchor() != step.post.anchor() || post.reached_by() != step.post.reached_by() {
            continue;
        }
        if let Some(projected) = project(&post, &rewards, meter, storage)? {
            if matched.is_some() {
                if step.resolved.is_none() {
                    return Err(ExactProbabilityGraphError::UnsupportedDraw.into());
                }
                continue;
            }
            matched = Some((probability, post, projected));
        }
    }
    let Some((probability, post, projected)) = matched else {
        return Err(ProbabilityWitnessError::Refused);
    };
    if meter.le(&probability, &meter.integer(0)?)? {
        return Err(ProbabilityWitnessError::Refused);
    }
    check_bits(&probability, limits.max_rational_bits)?;
    *edges = edges
        .checked_add(1)
        .ok_or(ExactProbabilityGraphError::TooManyEdges)?;
    if *edges > limits.model.limits.max_transitions {
        return Err(ExactProbabilityGraphError::EdgeLimitReached.into());
    }
    let action_bytes = system
        .scheduled_identity_key(action)
        .map_err(|stop| cancelled_expansion(stop, cancel, meter))?;
    let transition_bytes = system
        .transition_key(transition)
        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
    bounded::retain(
        action_bytes
            .len()
            .saturating_add(transition_bytes.len().saturating_mul(2))
            .saturating_add(std::mem::size_of::<ProbabilityWitnessStep>()),
        storage,
        limits,
    )?;
    Ok((probability, post, projected))
}
