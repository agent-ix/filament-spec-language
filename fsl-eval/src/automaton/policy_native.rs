// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native policy histories retained under the original scalar session.

use filament_exact::{
    Cancel, Charge, ChargePoint, Integer, IntegerDecimalBudget, LimitKind, Meter, Rational,
    Reservation, ReservationDenied,
};
use fsl_eval_kernel::policy_budget::Budget;

use ix_trace_rs::implements;

use super::PolicyStateError;
use crate::simulation::model::{ModelKeyBudget, ModelKeyError, ModelSimState, ModelSystem};

/// Grow policy or expression-frame storage on the original scalar session.
/// The shared primitive retains actual accounting, cancellation and physical
/// allocation errors for each independent plan owner.
///
/// # Errors
/// The original caller stop or native allocation failure.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub fn grow_policy_storage<T>(
    values: &mut Vec<T>,
    extra: usize,
    meter: &mut Meter,
) -> Result<(), PolicyStateError> {
    Budget::new(meter).growth(values, extra)
}

/// Copy an actual timed delay under the original plan session.
///
/// # Errors
/// The original accounting, cancellation or native copy refusal.
#[implements("FR-1012-AC-20", "FR-1012-AC-19")]
pub fn copy_policy_delay(
    system: &ModelSystem<'_>,
    delay: &Rational,
    meter: &mut Meter,
) -> Result<Rational, PolicyStateError> {
    let cancel = cancellation(system, meter);
    let budget = Budget::new(meter);
    native(&budget, |admission| {
        system.clone_rational_with_budget(delay, system.identity_limits(), admission, &cancel)
    })
}

/// Apply existing Exact numeric work and storage events to the current
/// policy's scalar allowance, preserving the first native refusal.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub(crate) fn policy_number<T>(
    system: &ModelSystem<'_>,
    calculate: impl FnOnce(&mut dyn FnMut(
        filament_exact::ValueFundingRequest,
    ) -> Result<(), PolicyStateError>) -> Result<T, filament_exact::ValueFundingError<PolicyStateError>>,
) -> Result<T, PolicyStateError> {
    let mut meter = system.evaluation_meter();
    let cancel = cancellation(system, &meter);
    let budget = Budget::new(&mut meter);
    calculate(&mut |event| stamp_funding(&budget, &cancel, event))
        .map_err(stamp_native_failure)
}

/// Keep a scheduled action only if the finite positive draw support is whole.
/// A native cursor may omit a disabled invocation entirely. Its missing mass
/// must make the action unavailable, even if other draws completed.
///
/// # Errors
/// The original allocation, work, numeric or cancellation refusal.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
pub fn retain_complete_plan_actions(
    system: &ModelSystem<'_>,
    mut actions: Vec<crate::simulation::model::Action>,
) -> Result<Vec<crate::simulation::model::Action>, PolicyStateError> {
    let one = Rational::from_integer(Integer::one());
    let mut retained = 0;
    for index in 0..actions.len() {
        let action = &mut actions[index];
        fund_plan_matrix(system, |admission, _| {
            admission.work(u64::try_from(action.draws.len()).unwrap_or(u64::MAX))
        })?.map_err(|_| PolicyStateError::Invalid)?;
        action.draws.retain(|draw| !draw.probability.is_zero());
        let whole = policy_number(system, |mut fund| {
            let mut total = Rational::from_integer(Integer::zero());
            for draw in &action.draws {
                if draw.successors.is_empty() {
                    return Ok(false);
                }
                total = total.add_with_funding(&draw.probability, &mut fund)?;
            }
            total.same_with_funding(&one, &mut fund)
        })?;
        if whole {
            actions.swap(index, retained);
            retained += 1;
        }
    }
    actions.truncate(retained);
    Ok(actions)
}

/// Copy an exact integer factor into its rational representation.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub(crate) fn copy_policy_integer(
    system: &ModelSystem<'_>,
    value: &Integer,
) -> Result<Rational, PolicyStateError> {
    let copied = fund_plan_matrix(system, |admission, _| {
        admission.integer(value)?;
        value.add_reserved(&Integer::zero(), admission)
    })?;
    copied.map(Rational::from_integer).map_err(|original| match original {
        filament_exact::IntegerReserveError::Denied => PolicyStateError::Invalid,
        filament_exact::IntegerReserveError::Allocation { requested } => {
            PolicyStateError::NativeCopy(filament_exact::IdentityCopyError::Allocation {
                requested,
            })
        }
    })
}

/// Read an integral matrix coordinate in the caller's physical time unit.
///
/// # Errors
/// The original scalar work or storage refusal.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub fn plan_clock_ratio(
    system: &ModelSystem<'_>,
    coordinate: &Integer,
    scale: &Integer,
) -> Result<Rational, PolicyStateError> {
    use filament_exact::{IntegerReserveError, RationalReserveError};
    let result = fund_plan_matrix(system, |admission, _| {
        admission.integer(coordinate).map_err(|_| IntegerReserveError::Denied)?;
        admission.integer(scale).map_err(|_| IntegerReserveError::Denied)?;
        Rational::new_reserved(coordinate, scale, admission)
    })?;
    result.map_err(|failure| match failure {
        RationalReserveError::Reserve(IntegerReserveError::Allocation { requested }) => {
            PolicyStateError::NativeCopy(filament_exact::IdentityCopyError::Allocation { requested })
        }
        RationalReserveError::Reserve(IntegerReserveError::Denied)
        | RationalReserveError::ZeroDenominator(_) => PolicyStateError::Invalid,
    })
}

/// Subtract exact time magnitudes on the original plan evaluation session.
///
/// # Errors
/// Original accounting, cancellation or native numeric storage failure.
pub fn subtract_policy_times(
    system: &ModelSystem<'_>,
    left: &Rational,
    right: &Rational,
) -> Result<Rational, PolicyStateError> {
    let mut meter = system.evaluation_meter();
    let cancel = cancellation(system, &meter);
    let budget = Budget::new(&mut meter);
    left.sub_with_funding(right, &mut |event| stamp_funding(&budget, &cancel, event))
        .map_err(stamp_native_failure)
}

/// Lend the original plan session to a producer or checker timestamp matrix.
/// The loan acquires the ledger only for each primitive admission.
///
/// # Errors
/// The original native denial is retained before the matrix's unwind result.
pub fn fund_plan_matrix<T, E>(
    system: &ModelSystem<'_>,
    apply: impl FnOnce(&mut dyn ModelKeyBudget, &Cancel) -> Result<T, E>,
) -> Result<Result<T, E>, PolicyStateError> {
    let stopped = std::cell::RefCell::new(None);
    let mut admission = SystemAdmission::new(system, &stopped)?;
    let cancel = {
        let meter = system.evaluation_meter();
        cancellation(system, &meter)
    };
    let result = apply(&mut admission, &cancel);
    if let Some(original) = stopped.take() {
        return Err(original);
    }
    Ok(result)
}

/// The exact integral coordinate of a rational comparison in the original
/// model/policy scale. Idle timestamps retain a common physical cut index.
///
/// # Errors
/// Original scalar admission or a comparison missing from the admitted scale.
pub fn plan_clock_bound(
    system: &ModelSystem<'_>,
    scale: &Integer,
    cut: usize,
    position: usize,
    start: usize,
    bound: &Rational,
) -> Result<(usize, usize, Integer), PolicyStateError> {
    let Some(denominator) = filament_exact::NonZeroInteger::try_from(bound.denominator()).ok()
    else {
        return Err(PolicyStateError::Invalid);
    };
    fund_plan_matrix(system, |admission, _| {
        admission.integer(scale)?;
        admission.integer(bound.numerator())?;
        admission.integer(bound.denominator())?;
        admission.work(1)
    })?
    .map_err(|_| PolicyStateError::Invalid)?;
    let (factor, remainder) = scale.div_rem_truncating(denominator);
    if !remainder.is_zero() {
        return Err(PolicyStateError::Invalid);
    }
    let tail_position = Integer::from(position.saturating_sub(cut) as u64);
    let tail_start = Integer::from(start.saturating_sub(cut) as u64);
    // The dense idle tail advances one native time unit at each position.
    let value = bound
        .numerator()
        .mul(&factor)
        .sub(&tail_position.sub(&tail_start).mul(scale));
    fund_plan_matrix(system, |admission, _| admission.integer(&value))?
        .map_err(|_| PolicyStateError::Invalid)?;
    Ok((position.min(cut), start.min(cut), value))
}

/// Read the original tick operation and exact period on the plan session.
/// Dense-time and non-tick operations retain their native zero increment.
///
/// # Errors
/// Original scalar/native accounting, cancellation or allocation failure.
#[implements("FR-1011-AC-2", "FR-1012-AC-19", "FSpec-FR-808-AC-1")]
pub fn policy_tick_duration(
    timed: &crate::simulation::model::TimedSystem<'_, '_>,
    operation: &str,
    meter: &mut Meter,
) -> Result<Rational, PolicyStateError> {
    let cancel = cancellation(timed.system(), meter);
    let budget = Budget::new(meter);
    native(&budget, |admission| {
        timed.tick_of_with_budget(
            operation,
            timed.system().identity_limits(),
            admission,
            &cancel,
        )
    })
}

/// Retain the original discrete history without copying shared populations.
///
/// # Errors
/// Original session accounting, cancellation or native copy refusal.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub fn copy_policy_trace(
    system: &ModelSystem<'_>,
    states: &[ModelSimState],
    meter: &mut Meter,
) -> Result<Vec<ModelSimState>, PolicyStateError> {
    let cancel = cancellation(system, meter);
    let budget = Budget::new(meter);
    let mut copied = Vec::new();
    budget.growth(&mut copied, states.len())?;
    for state in states {
        copied.push(native(&budget, |admission| {
            system.clone_state_with_budget(state, system.identity_limits(), admission, &cancel)
        })?);
    }
    Ok(copied)
}

/// Copy one original state for a history append, without a temporary vector.
///
/// # Errors
/// Original session accounting, cancellation or native copy refusal.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub fn append_policy_state(
    system: &ModelSystem<'_>,
    states: &mut Vec<ModelSimState>,
    state: &ModelSimState,
    meter: &mut Meter,
) -> Result<(), PolicyStateError> {
    let cancel = cancellation(system, meter);
    let budget = Budget::new(meter);
    budget.growth(states, 1)?;
    let state = native(&budget, |admission| {
        system.clone_state_with_budget(state, system.identity_limits(), admission, &cancel)
    })?;
    states.push(state);
    Ok(())
}

/// The original history index, keyed by policy, full state keys and actual stamps.
pub type PolicyTraceIndex = Vec<((usize, Vec<Vec<u8>>, Vec<Rational>), usize)>;

/// Retain an original history using its complete native state-key sequence.
/// Index growth, compared bytes, insertion movement and the returned monitor
/// are admitted before publishing a new history id. Existing ids remain stable.
///
/// # Errors
/// Original session accounting, cancellation, allocation or native key refusal.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub fn retain_policy_trace(
    system: &ModelSystem<'_>,
    policy: usize,
    prefix: Vec<ModelSimState>,
    stamps: Vec<Rational>,
    traces: &mut Vec<Vec<ModelSimState>>,
    index: &mut PolicyTraceIndex,
    meter: &mut Meter,
) -> Result<Vec<u8>, PolicyStateError> {
    if !stamps.is_empty() && stamps.len() != prefix.len() {
        return Err(PolicyStateError::Invalid);
    }
    let cancel = cancellation(system, meter);
    let budget = Budget::new(meter);
    let mut keys = Vec::new();
    budget.growth(&mut keys, prefix.len())?;
    for state in &prefix {
        keys.push(native(&budget, |admission| {
            system.state_key_bytes_with_budget(state, system.identity_limits(), admission, &cancel)
        })?);
    }
    let mut lower = 0;
    let mut upper = index.len();
    while lower < upper {
        let middle = lower + (upper - lower) / 2;
        let ((stored_policy, stored_keys, stored_stamps), id) = &index[middle];
        budget.work(1)?;
        let mut order = stored_policy.cmp(&policy);
        if order == std::cmp::Ordering::Equal {
            for (stored, key) in stored_keys.iter().zip(&keys) {
                order = budget.compare_bytes(stored, key)?;
                if order != std::cmp::Ordering::Equal {
                    break;
                }
            }
            if order == std::cmp::Ordering::Equal {
                budget.work(1)?;
                order = stored_keys.len().cmp(&keys.len());
            }
        }
        if order.is_eq() && !(stored_stamps.is_empty() && stamps.is_empty()) {
            order = compare_policy_stamps(&budget, &cancel, stored_stamps, &stamps)?;
        }
        match order {
            std::cmp::Ordering::Equal => return monitor_bytes(*id, &budget),
            std::cmp::Ordering::Less => lower = middle + 1,
            std::cmp::Ordering::Greater => upper = middle,
        }
    }
    let id = traces.len();
    let monitor = monitor_bytes(id, &budget)?;
    budget.growth(traces, 1)?;
    budget.growth(index, 1)?;
    budget.work(index.len() - lower)?;
    index.insert(lower, ((policy, keys, stamps), id));
    traces.push(prefix);
    Ok(monitor)
}

fn monitor_bytes(
    id: usize,
    budget: &Budget<'_, PolicyStateError>,
) -> Result<Vec<u8>, PolicyStateError> {
    let id = u64::try_from(id).map_err(|_| PolicyStateError::Invalid)?;
    let mut bytes = Vec::new();
    budget.copy(&mut bytes, &id.to_le_bytes())?;
    Ok(bytes)
}

/// Reuse an active native or scalar signal. With no active request signal,
/// the native copy API receives an inert token; no existing token is replaced.
fn cancellation(system: &ModelSystem<'_>, meter: &Meter) -> Cancel {
    system
        .plan_cancel_handle()
        .or_else(|| meter.cancel().cloned())
        .unwrap_or_default()
}

#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
fn native<T>(
    budget: &Budget<'_, PolicyStateError>,
    operation: impl FnOnce(&mut Admission<'_, '_>) -> Result<T, ModelKeyError>,
) -> Result<T, PolicyStateError> {
    let result = operation(&mut Admission(budget));
    match budget.take_stopped() {
        Some(original) => Err(original),
        None => result.map_err(PolicyStateError::NativeKey),
    }
}

/// This adapter lends the existing policy budget to original model operations;
/// the budget retains their first original failure across a native unwind.
struct Admission<'b, 'm>(&'b Budget<'m, PolicyStateError>);

impl Admission<'_, '_> {
    fn original(&self, failure: PolicyStateError) -> ReservationDenied {
        self.0.bridge(failure);
        ReservationDenied
    }
}

impl Reservation for Admission<'_, '_> {
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0
            .reserve(bytes)
            .map_err(|failure| self.original(failure))
    }
}

impl IntegerDecimalBudget for Admission<'_, '_> {
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.0
            .pay(Charge::new(ChargePoint::ModelCandidate).work(Integer::from(units)))
            .map_err(|failure| self.original(failure))
    }
}

impl ModelKeyBudget for Admission<'_, '_> {
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.0
            .pay(
                Charge::new(ChargePoint::ModelCandidate)
                    .size(LimitKind::IntegerBits, value.magnitude_bits()),
            )
            .map_err(|failure| self.original(failure))
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn owned_storage(&mut self, units: u128) -> Result<(), ModelKeyError> {
        let bytes = usize::try_from(units).map_err(|_| ModelKeyError::SizeOverflow)?;
        self.reserve(bytes).map_err(|_| ModelKeyError::Denied)
    }
}

#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
fn stamp_funding(
    budget: &Budget<'_, PolicyStateError>,
    cancel: &Cancel,
    request: filament_exact::ValueFundingRequest,
) -> Result<(), PolicyStateError> {
    cancel.poll();
    if let Some(cause) = cancel.tripped() {
        return Err(PolicyStateError::Cancelled(cause));
    }
    fsl_foundation::budget::admit_value_funding_request_using(
        request,
        &mut |units| {
            budget.pay(Charge::new(ChargePoint::ModelCandidate).work(Integer::from(units)))
        },
        &mut |_initialized| Ok(()),
        &mut |bytes| budget.reserve(bytes),
        &mut || PolicyStateError::Invalid,
    )
}

#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
fn stamp_native_failure(
    original: filament_exact::ValueFundingError<PolicyStateError>,
) -> PolicyStateError {
    match original {
        filament_exact::ValueFundingError::Policy(original) => original,
        filament_exact::ValueFundingError::Allocation { requested } => {
            PolicyStateError::NativeCopy(filament_exact::IdentityCopyError::Allocation {
                requested,
            })
        }
        filament_exact::ValueFundingError::Capacity { requested } => {
            PolicyStateError::NativeCopy(filament_exact::IdentityCopyError::Capacity { requested })
        }
    }
}

/// Append actual prepared elapsed time through the original numeric owner.
///
/// # Errors
/// Original accounting/cancellation or native capacity/allocation failure.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub fn append_policy_stamp(
    system: &ModelSystem<'_>,
    stamps: &mut Vec<Rational>,
    elapsed: &Rational,
    meter: &mut Meter,
) -> Result<(), PolicyStateError> {
    let cancel = cancellation(system, meter);
    let budget = Budget::new(meter);
    budget.growth(stamps, 1)?;
    let zero = Rational::from_integer(Integer::zero());
    let previous = stamps.last().unwrap_or(&zero);
    let next = previous
        .add_with_funding(elapsed, &mut |event| stamp_funding(&budget, &cancel, event))
        .map_err(stamp_native_failure)?;
    stamps.push(next);
    Ok(())
}

/// Reconstruct actual dense stamps after a plan region has fixed its path.
///
/// # Errors
/// Original accounting or native storage refusal.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub fn plan_stamps<'a>(
    system: &ModelSystem<'_>,
    delays: impl IntoIterator<Item = &'a Rational>,
) -> Result<Vec<Rational>, PolicyStateError> {
    let mut meter = system.evaluation_meter();
    let zero = Rational::from_integer(Integer::zero());
    let mut stamps = Vec::new();
    append_policy_stamp(system, &mut stamps, &zero, &mut meter)?;
    for delay in delays {
        append_policy_stamp(system, &mut stamps, delay, &mut meter)?;
    }
    Ok(stamps)
}

#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
fn compare_policy_stamps(
    budget: &Budget<'_, PolicyStateError>,
    cancel: &Cancel,
    left: &[Rational],
    right: &[Rational],
) -> Result<std::cmp::Ordering, PolicyStateError> {
    for (left, right) in left.iter().zip(right) {
        budget.work(1)?;
        let order = left
            .compare_with_funding(right, &mut |event| stamp_funding(budget, cancel, event))
            .map_err(stamp_native_failure)?;
        if !order.is_eq() {
            return Ok(order);
        }
    }
    budget.work(1)?;
    Ok(left.len().cmp(&right.len()))
}

/// Copy the exact timestamps belonging to an actual retained monitor id.
///
/// # Errors
/// Original session stop, native copy refusal or unknown monitor identity.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub fn copy_policy_stamps(
    system: &ModelSystem<'_>,
    policy: usize,
    monitor: &[u8],
    index: &PolicyTraceIndex,
    meter: &mut Meter,
) -> Result<Vec<Rational>, PolicyStateError> {
    let cancel = cancellation(system, meter);
    let budget = Budget::new(meter);
    budget.work(monitor.len())?;
    let bytes = <[u8; 8]>::try_from(monitor).map_err(|_| PolicyStateError::Invalid)?;
    let id = usize::try_from(u64::from_le_bytes(bytes)).map_err(|_| PolicyStateError::Invalid)?;
    for ((stored_policy, _, stamps), stored_id) in index {
        budget.work(1)?;
        if *stored_id != id {
            continue;
        }
        budget.work(1)?;
        if *stored_policy != policy {
            return Err(PolicyStateError::Invalid);
        }
        let mut copied = Vec::new();
        budget.growth(&mut copied, stamps.len())?;
        for stamp in stamps {
            copied.push(native(&budget, |admission| {
                system.clone_rational_with_budget(
                    stamp,
                    system.identity_limits(),
                    admission,
                    &cancel,
                )
            })?);
        }
        return Ok(copied);
    }
    Err(PolicyStateError::Invalid)
}

/// Compare complete native state identities on the original plan session.
///
/// # Errors
/// Original identity, accounting, allocation or cancellation condition.
#[implements("FR-1012-AC-19")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub fn policy_states_equal(
    system: &ModelSystem<'_>,
    left: &ModelSimState,
    right: &ModelSimState,
    meter: &mut Meter,
) -> Result<bool, PolicyStateError> {
    let cancel = cancellation(system, meter);
    let budget = Budget::new(meter);
    let left = native(&budget, |admission| {
        system.state_key_bytes_with_budget(left, system.identity_limits(), admission, &cancel)
    })?;
    let right = native(&budget, |admission| {
        system.state_key_bytes_with_budget(right, system.identity_limits(), admission, &cancel)
    })?;
    budget
        .compare_bytes(&left, &right)
        .map(|order| order.is_eq())
}

/// Original native timed initial states, with their first admission stop.
///
/// # Errors
/// Local funding failure remains separate from native initial construction.
#[implements("FR-1012-AC-19")]
pub fn policy_timed_initial(
    timed: &crate::simulation::model::TimedSystem<'_, '_>,
) -> Result<
    Result<Vec<crate::simulation::model::TimedState>, crate::simulation::ExpansionStop>,
    PolicyStateError,
> {
    let stopped = std::cell::RefCell::new(None);
    let mut admission = SystemAdmission::new(timed.system(), &stopped)?;
    let cancel = {
        let meter = timed.system().evaluation_meter();
        cancellation(timed.system(), &meter)
    };
    let result =
        timed.initial_with_budget(timed.system().identity_limits(), &mut admission, &cancel);
    if let Some(original) = stopped.borrow_mut().take() {
        return Err(original);
    }
    match result {
        Ok(states) => Ok(Ok(states)),
        Err(crate::simulation::model::ModelKeyExpansionError::Key(original)) => {
            Err(PolicyStateError::NativeKey(original))
        }
        Err(crate::simulation::model::ModelKeyExpansionError::Expansion(original)) => {
            Ok(Err(original))
        }
    }
}

/// Prove the original final state's native unbounded idle continuation.
/// Primitive admissions release the original meter before native predicates
/// evaluate on that same meter; no mutex guard spans native interpretation.
///
/// # Errors
/// Native predicate stops are distinct from the original caller's funding stop.
#[implements("FR-1012-AC-16", "FR-1012-AC-19")]
pub fn policy_plan_tail_diverges(
    timed: &crate::simulation::model::TimedSystem<'_, '_>,
    state: &crate::simulation::model::TimedState,
) -> Result<Result<bool, crate::simulation::model::TimedStop>, PolicyStateError> {
    let stopped = std::cell::RefCell::new(None);
    let mut admission = SystemAdmission::new(timed.system(), &stopped)?;
    let cancel = {
        let meter = timed.system().evaluation_meter();
        cancellation(timed.system(), &meter)
    };
    let result = timed.plan_tail_diverges_with_budget(
        state,
        timed.system().identity_limits(),
        &mut admission,
        &cancel,
    );
    if let Some(original) = stopped.borrow_mut().take() {
        return Err(original);
    }
    result.map_err(PolicyStateError::NativeKey)
}

/// Move original funded stamps into the same timed trace constructor.
/// A tail period is supplied only after native divergence has been proved.
///
/// # Errors
/// Native funding failure is distinct from original trace validation refusal.
#[implements("FR-1012-AC-19")]
pub fn policy_timed_trace(
    system: &ModelSystem<'_>,
    stamps: Vec<Rational>,
    tail_period: Option<Rational>,
    meter: &mut Meter,
) -> Result<Result<crate::temporal::TimedTrace, crate::temporal::TemporalRefusal>, PolicyStateError>
{
    let cancel = cancellation(system, meter);
    let budget = Budget::new(meter);
    let mut before = |event| stamp_funding(&budget, &cancel, event);
    let result = match tail_period {
        Some(period) => {
            let start = u64::try_from(stamps.len().saturating_sub(1))
                .map_err(|_| PolicyStateError::Invalid)?;
            crate::temporal::TimedTrace::lasso_with_funding(stamps, start, period, &mut before)
        }
        None => crate::temporal::TimedTrace::new_with_funding(stamps, &mut before),
    };
    result.map_err(stamp_native_failure)
}

/// A short loan of the existing model session, not a meter or allowance.
/// Native predicates independently borrow that same session between primitive
/// key admissions. Reuse Admission's mapping; typed-input preparation keeps
/// its separate original admission context and first-stop custody.
struct SystemAdmission<'s, 'a> {
    system: &'s ModelSystem<'a>,
    stopped: &'s std::cell::RefCell<Option<PolicyStateError>>,
}
impl<'s, 'a> SystemAdmission<'s, 'a> {
    #[implements("FR-1012-AC-19")]
    fn new(
        system: &'s ModelSystem<'a>,
        stopped: &'s std::cell::RefCell<Option<PolicyStateError>>,
    ) -> Result<Self, PolicyStateError> {
        if !system.shares_evaluation_meter() {
            return Err(PolicyStateError::Invalid);
        }
        Ok(Self { system, stopped })
    }
    #[implements("FR-1012-AC-19")]
    fn with_original<T, E>(
        &mut self,
        operation: impl FnOnce(&mut Admission<'_, '_>) -> Result<T, E>,
    ) -> Result<T, E> {
        let mut meter = self.system.evaluation_meter();
        let budget = Budget::new(&mut meter);
        let result = operation(&mut Admission(&budget));
        if let Some(original) = budget.take_stopped() {
            self.stopped.borrow_mut().get_or_insert(original);
        }
        result
    }
}
impl Reservation for SystemAdmission<'_, '_> {
    #[implements("FR-1012-AC-19")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        if self.stopped.borrow().is_some() {
            return Err(ReservationDenied);
        }
        self.with_original(|original| original.reserve(bytes))
    }
}
impl IntegerDecimalBudget for SystemAdmission<'_, '_> {
    #[implements("FR-1012-AC-19")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        if self.stopped.borrow().is_some() {
            return Err(ReservationDenied);
        }
        self.with_original(|original| original.work(units))
    }
}
impl ModelKeyBudget for SystemAdmission<'_, '_> {
    #[implements("FR-1012-AC-19")]
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        if self.stopped.borrow().is_some() {
            return Err(ReservationDenied);
        }
        self.with_original(|original| original.integer(value))
    }
    #[implements("FR-1012-AC-19")]
    fn owned_storage(&mut self, units: u128) -> Result<(), ModelKeyError> {
        if self.stopped.borrow().is_some() {
            return Err(ModelKeyError::Denied);
        }
        self.with_original(|original| original.owned_storage(units))
    }
}

/// The common denominator of native and policy clock comparisons and the
/// first whole dense-tail age beyond every original policy comparison.
///
/// # Errors
/// Original work, storage or scalar admission failure.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub fn plan_clock_grid<'policy, 'goal>(
    timed: &crate::simulation::model::TimedSystem<'_, '_>,
    policy: impl IntoIterator<Item = &'policy Rational>,
    extra: impl IntoIterator<Item = &'goal Rational>,
) -> Result<(Integer, usize), PolicyStateError> {
    let system = timed.system();
    let mut scale = Integer::one();
    let mut expiry = Integer::one();
    let mut include = |bound: &Rational, policy: bool| -> Result<(), PolicyStateError> {
        let denominator = bound.denominator();
        let common = scale.gcd(denominator);
        let divisor = filament_exact::NonZeroInteger::try_from(&common)
            .map_err(|_| PolicyStateError::Invalid)?;
        scale = scale.exact_div(divisor).mul(denominator);
        if policy {
            let divisor = filament_exact::NonZeroInteger::try_from(denominator)
                .map_err(|_| PolicyStateError::Invalid)?;
            let floor = bound.numerator().div_mod_floor(divisor).0;
            expiry = expiry.clone().max(floor.add(&Integer::one()));
        }
        fund_plan_matrix(system, |admission, _| {
            admission.work(1)?;
            admission.integer(&scale)?;
            admission.integer(&expiry)
        })?
        .map_err(|_| PolicyStateError::Invalid)
    };
    let mut parts = Vec::new();
    for guard in timed.model().guards() {
        grow_policy_storage(
            &mut parts,
            guard.parts().len(),
            &mut system.evaluation_meter(),
        )?;
        parts.extend(guard.parts());
    }
    while let Some(part) = parts.pop() {
        for constraint in part.clocks() {
            include(constraint.bound(), false)?;
        }
        for family in part.families() {
            grow_policy_storage(
                &mut parts,
                family.parts().len(),
                &mut system.evaluation_meter(),
            )?;
            parts.extend(family.parts());
        }
    }
    for invariant in timed.model().invariants() {
        for bound in invariant.bounds() {
            include(bound.bound(), false)?;
        }
    }
    for reset in timed.model().resets() {
        for assignment in reset.resets() {
            include(assignment.value(), false)?;
        }
    }
    for bound in policy {
        include(bound, true)?;
    }
    for bound in extra {
        include(bound, false)?;
    }
    let expiry = expiry
        .to_u64()
        .and_then(|value| usize::try_from(value).ok())
        .unwrap_or(usize::MAX);
    Ok((scale, expiry))
}

/// Original interval endpoints suffice for the common grid. Each block
/// compares their difference as well, which has a denominator dividing
/// their common denominator and is no larger than the upper endpoint.
/// Metadata can be read before any original atom, capture or guard.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub fn plan_clause_clock_bounds(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
) -> impl Iterator<Item = &Rational> {
    use filament_checked::model::temporal::{CheckedInterval, FormulaNode, TemporalProfile};

    clause.formula().nodes().iter()
        .filter(move |_| clause.profile() == TemporalProfile::Timed)
        .filter_map(|node| match node {
            FormulaNode::Unary { interval: Some(CheckedInterval::Timed(interval)), .. }
            | FormulaNode::Binary { interval: Some(CheckedInterval::Timed(interval)), .. } => Some(interval),
            _ => None,
        })
        .flat_map(|interval| std::iter::once(interval.lower()).chain(interval.upper()))
}
