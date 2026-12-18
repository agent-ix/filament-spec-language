// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-809 exact stochastic supports and adversarial successor scenarios.

use filament_exact::{Cancel, Integer, IntegerDecimalBudgetError, IntegerDecimalError, Rational};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{fund_plan_matrix, PolicyStateError};
use fsl_eval::simulation::model::{
    Action, ClauseOutcome, Draw, ModelKeyBudget, ModelKeyError, ModelSimState, ModelSystem,
    ScheduledIdentity, SharedClauseOutcome,
};
use fsl_eval::simulation::ExpansionStop;
use ix_trace_rs::implements;

use super::{PlanOutcome, PlanScenario};
use crate::plan_source::PlanOperations;

#[derive(Debug)]
pub(crate) enum DistributionKeyError {
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
    Capacity { requested: usize },
    Limit,
    Admission(PolicyStateError),
    Native(ModelKeyError),
}

impl From<ModelKeyError> for DistributionKeyError {
    fn from(original: ModelKeyError) -> Self {
        match original {
            ModelKeyError::Encoding(original) => Self::Encoding(original),
            other => Self::Native(other),
        }
    }
}

impl From<filament_exact::ReservationDenied> for DistributionKeyError {
    fn from(_: filament_exact::ReservationDenied) -> Self {
        Self::Native(ModelKeyError::Denied)
    }
}

impl From<filament_exact::IdentityCopyError<std::convert::Infallible>> for DistributionKeyError {
    fn from(original: filament_exact::IdentityCopyError<std::convert::Infallible>) -> Self {
        use filament_exact::IdentityCopyError;
        match original {
            IdentityCopyError::Capacity { requested } => Self::Capacity { requested },
            IdentityCopyError::Allocation { requested } => {
                Self::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested,
                })
            }
            IdentityCopyError::Policy(never) => match never {},
        }
    }
}

#[derive(Debug)]
pub(crate) enum AdvanceError<T> {
    Expansion(ExpansionStop),
    Invocation(fsl_eval::automaton::PolicyStateError),
    Preparation(fsl_eval::simulation::model::PendingPackageForm),
    RetainedNativeEvaluation(SharedClauseOutcome),
    RetainedFamilyIncomplete(T),
    Undecided,
    Key(DistributionKeyError),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ActionDerivationError;

/// Derive a grouped random action from one completed native candidate.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
pub(crate) fn derive_action(
    system: &ModelSystem<'_>,
    transition: &ModelTransition,
    receiver: &filament_exact::ObjectReference,
    arguments: &[filament_exact::Value],
    state: &ModelSimState,
) -> Result<Action, ActionDerivationError> {
    let mut positions = system
        .random_parameter_positions(transition.operation())
        .collect::<Vec<_>>();
    positions.sort_unstable();
    let mut probability = Rational::from_integer(filament_exact::Integer::one());
    let mut random = Vec::with_capacity(positions.len());
    let mut scheduled_arguments =
        Vec::with_capacity(arguments.len().saturating_sub(positions.len()));
    for (position, value) in arguments.iter().enumerate() {
        if positions.binary_search(&position).is_ok() {
            let Some(mass) =
                system.random_value_probability(transition.operation(), position, value)
            else {
                return Err(ActionDerivationError);
            };
            probability = probability.mul(&mass);
            random.push(value.clone());
        } else {
            scheduled_arguments.push(value.clone());
        }
    }
    let identity = ScheduledIdentity {
        operation: transition.operation().to_owned(),
        receiver: receiver.clone(),
        arguments: scheduled_arguments,
    };
    Ok(Action {
        identity,
        draws: vec![Draw {
            transition: transition.clone(),
            random,
            probability,
            successors: vec![(transition.clone(), state.clone())],
            rewards: Vec::new(),
        }],
    })
}

/// Merge one completed candidate into its scheduled action, keeping separate
/// random draws and grouping equal transition identities as successors.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
pub(crate) fn group_action(actions: &mut Vec<Action>, mut action: Action) {
    let Some(existing) = actions
        .iter_mut()
        .find(|candidate| candidate.identity == action.identity)
    else {
        actions.push(action);
        return;
    };
    for draw in action.draws.drain(..) {
        match existing
            .draws
            .iter_mut()
            .find(|candidate| candidate.transition == draw.transition)
        {
            Some(candidate) => candidate.successors.extend(draw.successors),
            None => existing.draws.push(draw),
        }
    }
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
pub(crate) fn actions_at<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    state: &ModelSimState,
    cancel: &filament_exact::Cancel,
) -> Result<Vec<Action>, AdvanceError<O::Retained>> {
    let operations = system
        .operations()
        .into_iter()
        .map(|(declaring, name, _)| (declaring, name.to_owned()))
        .collect::<Vec<_>>();
    actions_at_with_guards(system, ops, state, &operations, None, cancel)
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-262-AC-14", "FR-090-AC-27")]
#[implements("FR-1012-AC-19")]
pub(crate) fn actions_at_with_guards<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    state: &ModelSimState,
    operations: &[(filament_exact::EffectiveId, String)],
    guards: Option<&[(filament_exact::EffectiveId, String, String)]>,
    cancel: &filament_exact::Cancel,
) -> Result<Vec<Action>, AdvanceError<O::Retained>> {
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let mut actions: Vec<Action> = Vec::new();
    let mut undecided = false;
    let mut denied = None;
    let mut family_incomplete = None;
    let mut native_failure = None;
    let mut native_accounting = None;
    let mut visit = |event: Event<'_>| match event {
        Event::Begin(_) | Event::Disabled(_) => Control::Continue,
        Event::Completed {
            transition,
            receiver,
            arguments,
            state,
            ..
        } => match derive_action(system, transition, receiver, arguments, state) {
            Ok(action) => {
                group_action(&mut actions, action);
                Control::Continue
            }
            Err(ActionDerivationError) => {
                denied = Some(ExpansionStop {
                    cause: CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                    limit: None,
                    allocation_requested: None,
                });
                Control::Stop
            }
        },
        Event::Undetermined {
            transition,
            outcome,
            ..
        } => match &*outcome {
            ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
                undecided = true;
                let _ = transition;
                Control::Stop
            }
            ClauseOutcome::Incomplete(incomplete) => {
                native_accounting = Some(incomplete.clone());
                Control::Stop
            }
            ClauseOutcome::FamilyIncomplete(_) => {
                family_incomplete = Some(AdvanceError::RetainedFamilyIncomplete(
                    ops.retain_semantic_incomplete(outcome)
                        .expect("the original event was classified as semantic incomplete"),
                ));
                Control::Stop
            }
            ClauseOutcome::Allocation { .. }
            | ClauseOutcome::KernelRefused(_)
            | ClauseOutcome::FamilyRefused(_)
            | ClauseOutcome::NotBoolean
            | ClauseOutcome::Stopped(_) => {
                native_failure = Some(outcome);
                Control::Stop
            }
        },
    };
    let native = match guards {
        Some(guards) => {
            system.visit_timed_plan_candidates(state, operations, guards, Some(cancel), &mut visit)
        }
        None => system.visit_plan_candidates(state, operations, Some(cancel), &mut visit),
    };
    if let Some(original) = native_failure {
        return Err(AdvanceError::RetainedNativeEvaluation(original));
    }
    if let Some(original) = native_accounting {
        return Err(AdvanceError::Invocation(
            fsl_eval::automaton::PolicyStateError::Accounting(original),
        ));
    }
    if let Some(error) = family_incomplete {
        return Err(error);
    }
    if let Some(stop) = denied {
        return Err(AdvanceError::Expansion(stop));
    }
    native.map_err(|original| match original {
        fsl_eval::simulation::model::NativeCandidateError::Expansion(original) => {
            AdvanceError::Expansion(original)
        }
        fsl_eval::simulation::model::NativeCandidateError::Identity(original) => {
            AdvanceError::Invocation(original)
        }
        fsl_eval::simulation::model::NativeCandidateError::ContractAccounting(original) => {
            AdvanceError::Invocation(fsl_eval::automaton::PolicyStateError::Accounting(original))
        }
        fsl_eval::simulation::model::NativeCandidateError::Cancelled(original) => {
            AdvanceError::Invocation(fsl_eval::automaton::PolicyStateError::Cancelled(original))
        }
        fsl_eval::simulation::model::NativeCandidateError::Preparation(original) => {
            AdvanceError::Preparation(original)
        }
    })?;
    if undecided {
        return Err(AdvanceError::Undecided);
    }
    fsl_eval::automaton::retain_complete_plan_actions(system, actions)
        .map_err(AdvanceError::Invocation)
}

pub(crate) fn common_actions<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    scenarios: &[PlanScenario],
    cancel: &filament_exact::Cancel,
) -> Result<Vec<Action>, AdvanceError<O::Retained>> {
    let Some(first) = scenarios
        .first()
        .and_then(|scenario| scenario.outcomes.first())
    else {
        return Ok(Vec::new());
    };
    let actions = actions_at::<R, O>(system, ops, &first.state, cancel)?;
    let mut remaining = scenarios
        .iter()
        .flat_map(|scenario| scenario.outcomes.iter())
        .skip(1);
    let mut others = Vec::new();
    for outcome in &mut remaining {
        others.push(actions_at::<R, O>(system, ops, &outcome.state, cancel)?);
    }
    Ok(actions
        .into_iter()
        .filter(|action| {
            others.iter().all(|actions| {
                actions
                    .iter()
                    .any(|candidate| candidate.identity == action.identity)
            })
        })
        .collect())
}

/// Advance one scenario by a fixed scheduled identity. Each random draw
/// contributes exact mass; a draw's several post-states create adversarial
/// scenario alternatives with that same mass.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
pub(crate) fn advance_scenario<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    scenario: &PlanScenario,
    identity: &ScheduledIdentity,
    cancel: &filament_exact::Cancel,
) -> Result<Option<Vec<PlanScenario>>, AdvanceError<O::Retained>> {
    let mut partials = vec![PlanScenario {
        outcomes: Vec::new(),
    }];
    for prior in &scenario.outcomes {
        let actions = actions_at::<R, O>(system, ops, &prior.state, cancel)?;
        let Some(action) = actions
            .into_iter()
            .find(|action| action.identity == *identity)
        else {
            return Ok(None);
        };
        let draws = action.draws.iter().map(|draw| {
            (
                draw.probability.clone(),
                draw.successors
                    .iter()
                    .map(|(_, state)| state.clone())
                    .collect(),
            )
        });
        let Some(per_prior) = weighted_successors(&prior.probability, draws) else {
            return Ok(None);
        };
        let per_prior = per_prior
            .into_iter()
            .map(|outcomes| PlanScenario {
                outcomes: outcomes
                    .into_iter()
                    .map(|(state, probability)| PlanOutcome {
                        state,
                        probability,
                        monitors: prior.monitors.clone(),
                    })
                    .collect(),
            })
            .collect::<Vec<_>>();
        let mut combined = Vec::new();
        for partial in &partials {
            for support in &per_prior {
                let mut scenario = partial.clone();
                scenario.outcomes.extend(support.outcomes.iter().cloned());
                combined.push(scenario);
            }
        }
        partials = combined;
    }
    for scenario in &mut partials {
        canonicalize_scenario(system, scenario, None, cancel).map_err(AdvanceError::Key)?;
    }
    Ok(Some(partials))
}

/// Form one weighted support over mutually exclusive random draws. Multiple
/// successors for one draw produce adversarial alternatives with that same mass.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn weighted_successors<T: Clone>(
    prior_probability: &Rational,
    draws: impl IntoIterator<Item = (Rational, Vec<T>)>,
) -> Option<Vec<Vec<(T, Rational)>>> {
    let mut scenarios: Vec<Vec<(T, Rational)>> = vec![Vec::new()];
    for (draw_probability, successors) in draws {
        if successors.is_empty() {
            return None;
        }
        let probability = prior_probability.mul(&draw_probability);
        let mut extended = Vec::new();
        for scenario in &scenarios {
            for successor in &successors {
                let mut next = scenario.clone();
                next.push((successor.clone(), probability.clone()));
                extended.push(next);
            }
        }
        scenarios = extended;
    }
    Some(scenarios)
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn merge_equal_probability(
    previous_key: &[u8],
    next_key: &[u8],
    previous_monitors: &[Vec<u8>],
    next_monitors: &[Vec<u8>],
    previous: &mut Rational,
    next: &Rational,
    admission: &mut dyn ModelKeyBudget,
) -> Result<bool, DistributionKeyError> {
    if !compare_bytes(previous_key, next_key, admission)?.is_eq()
        || !compare_monitors(previous_monitors, next_monitors, admission)?.is_eq()
    {
        return Ok(false);
    }
    *previous = previous.add(next);
    Ok(true)
}

pub(crate) fn advance_scenarios<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    scenarios: &[PlanScenario],
    identity: &ScheduledIdentity,
    cancel: &filament_exact::Cancel,
) -> Result<Option<Vec<PlanScenario>>, AdvanceError<O::Retained>> {
    let mut reached = Vec::new();
    for scenario in scenarios {
        let Some(mut variants) = advance_scenario::<R, O>(system, ops, scenario, identity, cancel)?
        else {
            return Ok(None);
        };
        reached.append(&mut variants);
    }
    Ok(Some(reached))
}

#[implements("FR-259-AC-7")]
pub(crate) fn canonicalize_scenario(
    system: &ModelSystem<'_>,
    scenario: &mut PlanScenario,
    bound: Option<u64>,
    cancel: &Cancel,
) -> Result<(), DistributionKeyError> {
    fund_plan_matrix(system, |admission, _| {
        let mut keyed = Vec::new();
        for outcome in scenario.outcomes.drain(..) {
            let key = model_key(system, &outcome.state, bound, admission, cancel)?;
            admission.work(1)?;
            reserve(&mut keyed, 1, admission)?;
            keyed.push((key, outcome));
        }
        let compare = |left: &(Vec<u8>, PlanOutcome),
                       right: &(Vec<u8>, PlanOutcome),
                       admission: &mut dyn ModelKeyBudget| {
            let states = compare_bytes(&left.0, &right.0, admission)?;
            if !states.is_eq() {
                return Ok(states);
            }
            compare_monitors(&left.1.monitors, &right.1.monitors, admission)
        };
        sort(&mut keyed, &compare, admission)?;
        let mut previous_key = None::<Vec<u8>>;
        for (key, outcome) in keyed {
            if let (Some(previous_key), Some(previous)) =
                (&previous_key, scenario.outcomes.last_mut())
            {
                if merge_equal_probability(
                    previous_key,
                    &key,
                    &previous.monitors,
                    &outcome.monitors,
                    &mut previous.probability,
                    &outcome.probability,
                    admission,
                )? {
                    continue;
                }
            }
            admission.work(1)?;
            reserve(&mut scenario.outcomes, 1, admission)?;
            previous_key = Some(key);
            scenario.outcomes.push(outcome);
        }
        Ok(())
    })
    .map_err(DistributionKeyError::Admission)?
}

/// The canonical identity of the support and its adversarial alternatives.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-259-AC-7", "FR-1011-AC-2")]
pub(crate) fn key(
    system: &ModelSystem<'_>,
    scenarios: &[PlanScenario],
    bound: Option<u64>,
    cancel: &Cancel,
) -> Result<Vec<u8>, DistributionKeyError> {
    if let Some(cause) = cancel.tripped() {
        return Err(ModelKeyError::Cancelled(cause).into());
    }
    fund_plan_matrix(system, |admission, _| {
        support_key(system, scenarios, bound, admission, cancel)
    })
    .map_err(DistributionKeyError::Admission)?
}

/// Track bytes of the final framed identity separately from the item's work
/// and storage allowance used by the temporary sorted buffers.
struct KeyEnvelope {
    remaining: Option<u64>,
}

impl KeyEnvelope {
    fn take(&mut self, bytes: usize) -> Result<(), DistributionKeyError> {
        if let Some(remaining) = &mut self.remaining {
            let bytes = u64::try_from(bytes).map_err(|_| DistributionKeyError::Limit)?;
            *remaining = remaining
                .checked_sub(bytes)
                .ok_or(DistributionKeyError::Limit)?;
        }
        Ok(())
    }

    fn limit(&self) -> u64 {
        self.remaining.unwrap_or(u64::MAX)
    }
}

fn capacity() -> DistributionKeyError {
    DistributionKeyError::Capacity {
        requested: usize::MAX,
    }
}

fn reserve<T>(
    output: &mut Vec<T>,
    additional: usize,
    admission: &mut dyn ModelKeyBudget,
) -> Result<(), DistributionKeyError> {
    let needed = output.len().checked_add(additional).ok_or_else(capacity)?;
    let initialized = additional
        .checked_mul(std::mem::size_of::<T>())
        .ok_or_else(capacity)?;
    admission.initialize_key_storage(initialized)?;
    if needed > output.capacity() {
        let target = needed.max(output.capacity().saturating_mul(2));
        let layout = std::alloc::Layout::array::<T>(target).map_err(|_| capacity())?;
        admission.permit_key_allocation(layout.size())?;
        output
            .try_reserve_exact(target - output.len())
            .map_err(|_| {
                DistributionKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                        requested: layout.size(),
                    },
                )
            })?;
    }
    Ok(())
}

fn append(
    output: &mut Vec<u8>,
    parts: &[&[u8]],
    admission: &mut dyn ModelKeyBudget,
) -> Result<(), DistributionKeyError> {
    let length = parts.iter().try_fold(0_usize, |sum, part| {
        sum.checked_add(part.len()).ok_or_else(capacity)
    })?;
    let additional = length.checked_add(8).ok_or_else(capacity)?;
    let length = u64::try_from(length).map_err(|_| capacity())?;
    admission.work(u64::try_from(additional).map_err(|_| capacity())?)?;
    reserve(output, additional, admission)?;
    output.extend_from_slice(&length.to_be_bytes());
    for part in parts {
        output.extend_from_slice(part);
    }
    Ok(())
}

#[implements("FR-259-AC-7", "FR-1011-AC-2")]
fn support_key(
    system: &ModelSystem<'_>,
    scenarios: &[PlanScenario],
    bound: Option<u64>,
    admission: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, DistributionKeyError> {
    let mut envelope = KeyEnvelope { remaining: bound };
    let mut encoded_scenarios = Vec::new();
    for scenario in scenarios {
        envelope.take(8)?;
        admission.work(1)?;
        let mut encoded_outcomes = Vec::new();
        for outcome in &scenario.outcomes {
            // Both the outcome and state have their own length prefix.
            envelope.take(16)?;
            admission.work(1)?;
            let state = model_key(
                system,
                &outcome.state,
                envelope.remaining,
                admission,
                cancel,
            )?;
            envelope.take(state.len())?;
            // The rational keeps its canonical numerator/denominator spelling
            // in one frame. Each conversion uses the original key admission.
            envelope.take(9)?;
            let numerator = decimal(outcome.probability.numerator(), &mut envelope, admission)?;
            let denominator = decimal(outcome.probability.denominator(), &mut envelope, admission)?;
            let mut encoded = Vec::new();
            append(&mut encoded, &[&state], admission)?;
            append(
                &mut encoded,
                &[numerator.as_bytes(), b"/", denominator.as_bytes()],
                admission,
            )?;
            for monitor in &outcome.monitors {
                envelope.take(8)?;
                envelope.take(monitor.len())?;
                append(&mut encoded, &[monitor], admission)?;
            }
            reserve(&mut encoded_outcomes, 1, admission)?;
            encoded_outcomes.push(encoded);
        }
        sort(&mut encoded_outcomes, &compare_rows, admission)?;
        let mut encoded = Vec::new();
        for outcome in encoded_outcomes {
            append(&mut encoded, &[&outcome], admission)?;
        }
        reserve(&mut encoded_scenarios, 1, admission)?;
        encoded_scenarios.push(encoded);
    }
    sort(&mut encoded_scenarios, &compare_rows, admission)?;
    let mut encoded = Vec::new();
    for scenario in encoded_scenarios {
        append(&mut encoded, &[&scenario], admission)?;
    }
    Ok(encoded)
}

fn model_key(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    bound: Option<u64>,
    admission: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, DistributionKeyError> {
    let mut identity = system.identity_limits();
    let plan_bound = bound.is_some_and(|bound| bound <= identity.input_bytes);
    identity.input_bytes = identity.input_bytes.min(bound.unwrap_or(u64::MAX));
    system
        .state_key_bytes_with_budget(state, identity, admission, cancel)
        .map_err(|original| match original {
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(_))
                if plan_bound =>
            {
                DistributionKeyError::Limit
            }
            other => other.into(),
        })
}

fn decimal(
    value: &Integer,
    envelope: &mut KeyEnvelope,
    admission: &mut dyn ModelKeyBudget,
) -> Result<String, DistributionKeyError> {
    admission.integer(value)?;
    let limit = usize::try_from(envelope.limit()).unwrap_or(usize::MAX);
    let text = value
        .try_to_decimal_string_with_budget(limit, admission)
        .map_err(|error| match error {
            IntegerDecimalBudgetError::Denied => {
                DistributionKeyError::Native(ModelKeyError::Denied)
            }
            IntegerDecimalBudgetError::Decimal(IntegerDecimalError::ByteLimit { .. }) => {
                DistributionKeyError::Limit
            }
            IntegerDecimalBudgetError::Decimal(IntegerDecimalError::Allocation { requested }) => {
                DistributionKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                )
            }
            IntegerDecimalBudgetError::Decimal(IntegerDecimalError::OutputSizeOverflow) => {
                capacity()
            }
        })?;
    envelope.take(text.len())?;
    Ok(text)
}

// Heapsort admits comparisons and movements without allocating another row
// buffer. The logical schedule is independent of the library sort.
fn sort<T>(
    rows: &mut [T],
    compare: &impl Fn(
        &T,
        &T,
        &mut dyn ModelKeyBudget,
    ) -> Result<std::cmp::Ordering, DistributionKeyError>,
    admission: &mut dyn ModelKeyBudget,
) -> Result<(), DistributionKeyError> {
    for root in (0..rows.len() / 2).rev() {
        sift(rows, root, compare, admission)?;
    }
    for end in (1..rows.len()).rev() {
        admission.work(1)?;
        rows.swap(0, end);
        sift(&mut rows[..end], 0, compare, admission)?;
    }
    Ok(())
}

fn sift<T>(
    rows: &mut [T],
    mut root: usize,
    compare: &impl Fn(
        &T,
        &T,
        &mut dyn ModelKeyBudget,
    ) -> Result<std::cmp::Ordering, DistributionKeyError>,
    admission: &mut dyn ModelKeyBudget,
) -> Result<(), DistributionKeyError> {
    while root < rows.len() / 2 {
        let left = 2 * root + 1;
        let right = left + 1;
        let child = if right < rows.len() && compare(&rows[left], &rows[right], admission)?.is_lt()
        {
            right
        } else {
            left
        };
        if !compare(&rows[root], &rows[child], admission)?.is_lt() {
            break;
        }
        admission.work(1)?;
        rows.swap(root, child);
        root = child;
    }
    Ok(())
}

fn compare_rows<T: AsRef<[u8]>>(
    left: &T,
    right: &T,
    admission: &mut dyn ModelKeyBudget,
) -> Result<std::cmp::Ordering, DistributionKeyError> {
    compare_bytes(left.as_ref(), right.as_ref(), admission)
}

fn compare_bytes(
    left: &[u8],
    right: &[u8],
    admission: &mut dyn ModelKeyBudget,
) -> Result<std::cmp::Ordering, DistributionKeyError> {
    let bytes = left.len().min(right.len()).saturating_add(1);
    admission.work(u64::try_from(bytes).map_err(|_| capacity())?)?;
    Ok(left.cmp(right))
}

fn compare_monitors(
    left: &[Vec<u8>],
    right: &[Vec<u8>],
    admission: &mut dyn ModelKeyBudget,
) -> Result<std::cmp::Ordering, DistributionKeyError> {
    for (left, right) in left.iter().zip(right) {
        let order = compare_bytes(left, right, admission)?;
        if !order.is_eq() {
            return Ok(order);
        }
    }
    admission.work(1)?;
    Ok(left.len().cmp(&right.len()))
}

/// Construct the initial deterministic support.
pub(crate) fn initial(state: ModelSimState, monitors: Vec<Vec<u8>>) -> PlanScenario {
    PlanScenario {
        outcomes: vec![PlanOutcome {
            state,
            probability: Rational::from_integer(filament_exact::Integer::one()),
            monitors,
        }],
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{Integer, IntegerDecimalBudget, Rational, Reservation, ReservationDenied};
    use fsl_eval::simulation::model::ModelKeyBudget;
    use ix_trace_rs::trace;

    use super::{merge_equal_probability, weighted_successors};

    struct KeyAdmission {
        work: u64,
    }

    impl Reservation for KeyAdmission {
        fn reserve(&mut self, _: usize) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }

    impl IntegerDecimalBudget for KeyAdmission {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.work = self.work.checked_sub(units).ok_or(ReservationDenied)?;
            Ok(())
        }
    }

    impl ModelKeyBudget for KeyAdmission {
        fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }

    fn fraction(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator))
            .expect("the test fraction has a nonzero denominator")
    }

    #[test]
    #[trace("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn random_draws_remain_one_weighted_support() {
        let support = weighted_successors(
            &fraction(1, 1),
            [(fraction(1, 4), vec![false]), (fraction(3, 4), vec![true])],
        )
        .expect("both draws have successors");
        assert_eq!(support.len(), 1);
        assert_eq!(
            support[0],
            vec![(false, fraction(1, 4)), (true, fraction(3, 4))]
        );
        assert_eq!(
            support[0]
                .iter()
                .map(|(_, probability)| probability.clone())
                .fold(fraction(0, 1), |sum, probability| sum.add(&probability)),
            fraction(1, 1)
        );
    }

    #[test]
    #[trace("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn multiple_successors_of_a_draw_are_adversarial_alternatives() {
        let support =
            weighted_successors(&fraction(1, 1), [(fraction(1, 4), vec!["left", "right"])])
                .expect("the draw has successor alternatives");
        assert_eq!(
            support,
            vec![
                vec![("left", fraction(1, 4))],
                vec![("right", fraction(1, 4))],
            ]
        );
    }

    #[test]
    #[trace("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1011-AC-2")]
    fn equal_canonical_outcomes_merge_their_exact_mass() {
        let mut retained = fraction(1, 4);
        let mut admission = KeyAdmission { work: u64::MAX };
        assert!(merge_equal_probability(
            b"state",
            b"state",
            &[b"monitor".to_vec()],
            &[b"monitor".to_vec()],
            &mut retained,
            &fraction(3, 4),
            &mut admission,
        )
        .unwrap());
        assert_eq!(retained, fraction(1, 1));
        assert!(!merge_equal_probability(
            b"state",
            b"other",
            &[b"monitor".to_vec()],
            &[b"monitor".to_vec()],
            &mut retained,
            &fraction(1, 4),
            &mut admission,
        )
        .unwrap());
        assert_eq!(retained, fraction(1, 1));
        let mut unpaid = KeyAdmission { work: 0 };
        assert!(merge_equal_probability(
            b"state",
            b"state",
            &[b"monitor".to_vec()],
            &[b"monitor".to_vec()],
            &mut retained,
            &fraction(1, 4),
            &mut unpaid,
        )
        .is_err());
        assert_eq!(retained, fraction(1, 1));
    }
}
