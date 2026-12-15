// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native policy histories retained under the original scalar session.

use filament_exact::{
    Cancel, Charge, ChargePoint, Integer, IntegerDecimalBudget, LimitKind, Meter, Rational,
    Reservation, ReservationDenied,
};
use filament_semantic_value::identity_limits::IdentityLimits;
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
        system.clone_rational_with_budget(delay, IdentityLimits::default(), admission, &cancel)
    })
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
        timed.tick_of_with_budget(operation, IdentityLimits::default(), admission, &cancel)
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
            system.clone_state_with_budget(state, IdentityLimits::default(), admission, &cancel)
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
        system.clone_state_with_budget(state, IdentityLimits::default(), admission, &cancel)
    })?;
    states.push(state);
    Ok(())
}

/// The original history index, keyed by policy and complete state-key sequence.
pub type PolicyTraceIndex = Vec<((usize, Vec<Vec<u8>>), usize)>;

/// Retain an original history using its complete native state-key sequence.
/// Index growth, compared bytes, insertion movement and the returned monitor
/// are admitted before publishing a new history id. Existing ids remain stable.
///
/// # Errors
/// Original session accounting, cancellation, allocation or native key refusal.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub fn retain_policy_trace(
    system: &ModelSystem<'_>,
    policy: usize,
    prefix: Vec<ModelSimState>,
    traces: &mut Vec<Vec<ModelSimState>>,
    index: &mut PolicyTraceIndex,
    meter: &mut Meter,
) -> Result<Vec<u8>, PolicyStateError> {
    let cancel = cancellation(system, meter);
    let budget = Budget::new(meter);
    let mut keys = Vec::new();
    budget.growth(&mut keys, prefix.len())?;
    for state in &prefix {
        keys.push(native(&budget, |admission| {
            system.state_key_bytes_with_budget(state, IdentityLimits::default(), admission, &cancel)
        })?);
    }
    let mut lower = 0;
    let mut upper = index.len();
    while lower < upper {
        let middle = lower + (upper - lower) / 2;
        let ((stored_policy, stored_keys), id) = &index[middle];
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
    index.insert(lower, ((policy, keys), id));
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
