// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent bounded product enumeration and checker-owned monitoring.

use super::bounded_monitor::{BoundedMonitor, Handle, MonitorError, Verdict};
use super::*;
use filament_checked::model::probabilistic::CheckedTemporalFormula;
use fsl_eval::automaton::{
    AutomatonStateKey, ContextActivation, ContextBinding, ContextBindingValue, ContextRoot,
    StateContext,
};
use fsl_eval::simulation::model::PredicateReading;
use ix_trace_rs::implements;

/// Derive FR-338's monitor context from the assembled claim and its actual
/// subject binding, retaining the real S3 parameter node and instance key.
#[implements("FR-1051-AC-25", "FR-338-AC-4")]
pub(crate) fn probabilistic_formula_monitor_context(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    binding: Option<&ObjectReference>,
) -> Result<StateContext, ExactProbabilityGraphError> {
    let profile = fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
        // The checker refuses a non-temporal profile (`not-temporal-profile`,
        // probabilistic/claim.rs), so a checked claim always has one.
        .ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
    let occurrence =
        super::claim_occurrence(system, claim).ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
    let binding = match (&claim.over(), binding) {
        (None, None) => Vec::new(),
        (Some(over), Some(reference)) => vec![ContextBinding {
            parameter: over
                .2
                .ok_or(ExactProbabilityGraphError::ClaimNotBound)?
                .clone(),
            value: ContextBindingValue::Instance(reference.object().as_str().to_owned()),
        }],
        _ => return Err(ExactProbabilityGraphError::UnsupportedBinding),
    };
    Ok(StateContext {
        root: ContextRoot::Clause(occurrence.clone()),
        profile,
        activation: ContextActivation::Origin,
        binding,
    })
}

/// A monitor refusal: its state budget is a limit, anything else a refused expansion.
fn monitor_failure(error: MonitorError) -> ExactProbabilityGraphError {
    match error {
        MonitorError::StateLimit { limit } => {
            ExactProbabilityGraphError::AutomatonStateLimit { limit }
        }
        _ => ExactProbabilityGraphError::ExpansionRefused,
    }
}

#[derive(Clone, Copy)]
enum Control {
    Running(Handle),
    Decided(bool),
}

impl Control {
    #[implements("FR-1051-AC-25")]
    fn read(monitor: &BoundedMonitor, state: Handle) -> Result<Self, ExactProbabilityGraphError> {
        match monitor.state(state).map_err(monitor_failure)? {
            Verdict::Open { .. } => Ok(Self::Running(state)),
            Verdict::Accept => Ok(Self::Decided(true)),
            Verdict::Reject => Ok(Self::Decided(false)),
        }
    }

    #[implements("FR-1051-AC-25", "FR-338-AC-4")]
    fn key(
        self,
        monitor: &BoundedMonitor,
    ) -> Result<AutomatonStateKey, ExactProbabilityGraphError> {
        match self {
            Self::Running(state) => monitor.key(state),
            Self::Decided(accepted) => monitor.decision_key(accepted),
        }
        .map_err(monitor_failure)
    }

    #[implements("FR-1051-AC-25")]
    fn rank(self, monitor: &BoundedMonitor) -> Result<u64, ExactProbabilityGraphError> {
        match self {
            Self::Running(state) => monitor.rank(state).map_err(monitor_failure),
            Self::Decided(_) => Ok(0),
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn enumerate(
    system: &ModelSystem<'_>,
    formula: &CheckedTemporalFormula,
    context: &StateContext,
    binding: Option<&ObjectReference>,
    workload: Option<&Workload>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
    meter: &ProbabilityCheck<'_>,
) -> Result<(CheckerGraph, BTreeMap<ProbabilityProductKey, u64>), ProbabilityDocumentError> {
    enumerate_controlled(
        system, formula, context, binding, workload, limits, cancel, failure, meter, None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn enumerate_with_budget(
    system: &ModelSystem<'_>,
    formula: &CheckedTemporalFormula,
    context: &StateContext,
    binding: Option<&ObjectReference>,
    workload: Option<&Workload>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<(CheckerGraph, BTreeMap<ProbabilityProductKey, u64>), ProbabilityDocumentError> {
    enumerate_controlled(
        system,
        formula,
        context,
        binding,
        workload,
        limits,
        cancel,
        failure,
        meter,
        Some(storage),
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-1051-AC-25", "FR-201-AC-13")]
fn enumerate_controlled(
    system: &ModelSystem<'_>,
    formula: &CheckedTemporalFormula,
    context: &StateContext,
    binding: Option<&ObjectReference>,
    workload: Option<&Workload>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    failure: &mut impl FnMut(crate::ExactProbBuildIssue),
    meter: &ProbabilityCheck<'_>,
    storage: Option<&mut u64>,
) -> Result<(CheckerGraph, BTreeMap<ProbabilityProductKey, u64>), ProbabilityDocumentError> {
    let budgeted = storage.is_some();
    let scope = storage.map(|storage| (meter, storage));
    let scope = std::cell::RefCell::new(scope);
    fn grow<T>(
        rows: &mut Vec<T>,
        reserve: &impl Fn(usize) -> Result<(), ProbabilityDocumentError>,
    ) -> Result<(), ProbabilityDocumentError> {
        if rows.len() == rows.capacity() {
            let capacity = rows.capacity().saturating_mul(2).max(4);
            reserve(
                capacity
                    .checked_mul(std::mem::size_of::<T>())
                    .ok_or(ProbabilityDocumentError::KeySizeOverflow)?,
            )?;
            rows.try_reserve_exact(capacity - rows.len())
                .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?;
        }
        Ok(())
    }
    let reserve = |bytes: usize| -> Result<(), ProbabilityDocumentError> {
        if let Some((meter, storage)) = scope.borrow_mut().as_mut() {
            let mut admission =
                ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
            crate::ProbabilityKeyAdmission::reserve(&mut admission, bytes)
                .map_err(|_| admission.denied())?;
        }
        Ok(())
    };
    poll_cancel(cancel)?;
    if limits.states == 0 {
        return Err(state_limit(0, 1));
    }
    let evaluator_formula = formula.formula();
    let mut monitor = BoundedMonitor::new(
        // The document ceiling counts product states, not internal NFA
        // states. Each newly queued product is checked against it below.
        evaluator_formula,
        context,
        u64::MAX,
    )
    .map_err(|_| ExactProbabilityGraphError::UnsupportedClaimForm)?;
    let predicate = formula
        .condition(monitor.atom().index())
        .ok_or(ExactProbabilityGraphError::UnsupportedClaimForm)?;
    let read = |state: &ModelSimState,
                failure: &mut dyn FnMut(crate::ExactProbBuildIssue)|
     -> Result<bool, ProbabilityDocumentError> {
        poll_cancel(cancel)?;
        let reading = system
            .state_predicates(state, &[(predicate, binding)], &mut meter.ctx_mut())
            .map_err(|stop| match stop {
                fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                    meter.stop_record_error(record)
                }
                stop @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
                | fsl_eval::simulation::ExpansionFailure::Fault(_)
                | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                    failure(crate::ExactProbBuildIssue::Expansion(stop));
                    ExactProbabilityGraphError::ExpansionRefused.into()
                }
            })?
            .into_iter()
            .next()
            .ok_or(ExactProbabilityGraphError::ExpansionRefused)?;
        match reading {
            PredicateReading::True => Ok(true),
            PredicateReading::False => Ok(false),
            PredicateReading::Refused(outcome) => {
                failure(crate::ExactProbBuildIssue::PredicateShared(outcome));
                Err(ExactProbabilityGraphError::ExpansionRefused.into())
            }
            PredicateReading::Undefined { cause, .. } => {
                if budgeted {
                    Err(ProbabilityDocumentError::UndefinedPredicate(cause))
                } else {
                    Err(ExactProbabilityGraphError::ExpansionRefused.into())
                }
            }
        }
    };
    let initial = system.try_initial(&mut meter.ctx_mut())?;
    let [first] = initial.as_slice() else {
        return Err(ExactProbabilityGraphError::UnsupportedInitial.into());
    };
    let first_control = monitor
        .start(read(first, failure)?)
        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
    let first_control = Control::read(&monitor, first_control)?;
    let key_of = |model: &ModelSimState, control: Control, monitor: &BoundedMonitor| {
        if let Some((meter, storage)) = scope.borrow_mut().as_mut() {
            let mut admission =
                ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
            let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
            let encoded = (|| {
                let bytes = system.state_key_bytes_with_budget(
                    model,
                    identity,
                    &admission.meter().ctx(),
                )?;
                let monitor = control.key(monitor).map_err(|_| {
                    fsl_eval::simulation::model::ModelKeyError::Unsupported(
                        "formula control identity",
                    )
                })?;
                formula_product_key_with_budget(
                    binding,
                    &bytes,
                    Some(&monitor),
                    identity,
                    &admission.meter().ctx(),
                )
            })();
            return encoded.map_err(|error| admission.refusal(error));
        }
        let (bytes, _) = system
            .state_key(
                model,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &meter.ctx(),
            )
            .map_err(state_key_error)?;
        model_product_key(
            binding,
            &bytes,
            Some(&control.key(monitor)?),
            ProbabilityDocumentIoLimits {
                bytes: limits.bytes,
                storage_bytes: limits.storage_bytes,
            },
            cancel,
        )
    };
    let root = key_of(first, first_control, &monitor)?;
    reserve(
        root.as_bytes()
            .len()
            .saturating_mul(3)
            .saturating_add(std::mem::size_of::<(
                ProbabilityProductKey,
                ModelSimState,
                Control,
            )>()),
    )?;
    let first = system
        .clone_state_within(
            first,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|error| meter.key_refusal(error))?;
    let mut queue = VecDeque::from([(root.clone(), first, first_control)]);
    let mut seen = BTreeSet::from([root.clone()]);
    let mut states = BTreeMap::new();
    let mut ranks = BTreeMap::new();
    let mut edge_count = 0usize;
    while let Some((key, model, control)) = queue.pop_front() {
        poll_cancel(cancel)?;
        reserve(
            key.as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<(ProbabilityProductKey, u64)>())
                .saturating_add(std::mem::size_of::<CheckerState>()),
        )?;
        ranks.insert(key.clone(), control.rank(&monitor)?);
        if let Control::Decided(accepted) = control {
            states.insert(
                key,
                CheckerState {
                    terminal: Some(accepted),
                    choices: Vec::new(),
                },
            );
            continue;
        }
        let Control::Running(running) = control else {
            return Err(ExactProbabilityGraphError::ExpansionRefused.into());
        };
        let distributions = if let Some((meter, storage)) = scope.borrow_mut().as_mut() {
            let mut admission =
                ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
            model_distributions_with_budget(
                system,
                &model,
                workload,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                cancel,
            )?
        } else {
            model_distributions(system, &model, workload, cancel, meter, failure)?
        };
        let mut choices = Vec::new();
        let mut successors = Vec::new();
        if distributions.is_empty() {
            let terminal = monitor
                .terminal(running)
                .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
            let closed = match terminal {
                Verdict::Accept => true,
                Verdict::Reject => false,
                Verdict::Open { .. } => {
                    return Err(ExactProbabilityGraphError::ExpansionRefused.into())
                }
            };
            successors.push(vec![(meter.integer(1)?, model, Control::Decided(closed))]);
        } else {
            for (_, distribution) in distributions {
                let mut next = Vec::new();
                for (probability, post) in distribution {
                    poll_cancel(cancel)?;
                    if probability.is_zero() {
                        continue;
                    }
                    let state = monitor
                        .step(running, read(&post, failure)?)
                        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
                    next.push((probability, post, Control::read(&monitor, state)?));
                }
                successors.push(next);
            }
        }
        for distribution in successors {
            let mut choice = Vec::new();
            for (probability, post, control) in distribution {
                poll_cancel(cancel)?;
                let target = key_of(&post, control, &monitor)?;
                edge_count = edge_count
                    .checked_add(1)
                    .ok_or(ExactProbabilityGraphError::TooManyEdges)?;
                if edge_count > limits.edges {
                    return Err(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::Edges,
                        bound: u64::try_from(limits.edges).unwrap_or(u64::MAX),
                        actual: u64::try_from(edge_count).unwrap_or(u64::MAX),
                    });
                }
                if !seen.contains(&target) {
                    if seen.len() >= limits.states {
                        return Err(state_limit(limits.states, seen.len().saturating_add(1)));
                    }
                    reserve(target.as_bytes().len().saturating_mul(2).saturating_add(
                        std::mem::size_of::<(ProbabilityProductKey, ModelSimState, Control)>(),
                    ))?;
                    seen.insert(target.clone());
                    queue.push_back((target.clone(), post, control));
                }
                if budgeted {
                    grow(&mut choice, &reserve)?;
                }
                choice.push(ProbabilityEdge {
                    target,
                    probability,
                });
            }
            if budgeted {
                grow(&mut choices, &reserve)?;
            }
            choices.push(choice);
        }
        states.insert(
            key,
            CheckerState {
                terminal: None,
                choices,
            },
        );
    }
    Ok((
        CheckerGraph {
            initial_states: vec![root.clone()],
            initial: root,
            states,
            scheduler_actions: Default::default(),
            actions_by_state: None,
        },
        ranks,
    ))
}

fn state_limit(bound: usize, actual: usize) -> ProbabilityDocumentError {
    ProbabilityDocumentError::Limit {
        limit: ProbabilityDocumentLimit::States,
        bound: u64::try_from(bound).unwrap_or(u64::MAX),
        actual: u64::try_from(actual).unwrap_or(u64::MAX),
    }
}
