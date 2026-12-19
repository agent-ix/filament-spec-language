// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native policy histories retained under the route's execution context.
//!
//! Each operation admits its own growth and exact arithmetic against the
//! context's bounds and builder storage; none creates a context.

use std::cmp::Ordering;

use filament_exact::{
    divide, evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers,
    DivisionMember, DivisionProfile, Integer, IntegerArithmetic, IntegerDomain, OrderedOperands,
    OrderingOperator, Outcome, Rational, RationalArithmetic,
};
use fsl_eval_kernel::policy_budget::Budget;

use ix_trace_rs::implements;

use super::PolicyStateError;
use crate::context::EvalContext;
use crate::simulation::model::{ModelKeyError, ModelSimState, ModelSystem};
use crate::value::stop::{admit_occurrences, into_stop};

/// The policy ledger over the context's bounds and builder storage.
fn ledger<'c>(ctx: &'c EvalContext<'_>) -> Budget<'c, PolicyStateError> {
    Budget::new(ctx.bounds(), ctx.builder())
}

/// The completed value of a kernel operation, or its stop as the policy error.
fn complete<T>(outcome: Outcome<T>) -> Result<T, PolicyStateError> {
    into_stop(outcome).map_err(PolicyStateError::from)
}

fn rational_operation(
    ctx: &EvalContext<'_>,
    operation: RationalArithmetic<'_>,
) -> Result<Rational, PolicyStateError> {
    complete(evaluate_rational_arithmetic(
        operation,
        None,
        ctx.bounds(),
        ctx.builder(),
    ))
}

fn integer_operation(
    ctx: &EvalContext<'_>,
    operation: IntegerArithmetic<'_>,
) -> Result<Integer, PolicyStateError> {
    complete(evaluate_integer_arithmetic(
        operation,
        None,
        ctx.bounds(),
        ctx.builder(),
    ))
}

fn holds(
    ctx: &EvalContext<'_>,
    operator: OrderingOperator,
    left: &Rational,
    right: &Rational,
) -> Result<bool, PolicyStateError> {
    complete(order_numbers(
        operator,
        OrderedOperands::Rationals(left, right),
        ctx.bounds(),
        ctx.builder(),
    ))
}

/// The order of two exact rationals, through the kernel's bounded comparison.
fn rational_order(
    ctx: &EvalContext<'_>,
    left: &Rational,
    right: &Rational,
) -> Result<Ordering, PolicyStateError> {
    if holds(ctx, OrderingOperator::Less, left, right)? {
        Ok(Ordering::Less)
    } else if holds(ctx, OrderingOperator::Greater, left, right)? {
        Ok(Ordering::Greater)
    } else {
        Ok(Ordering::Equal)
    }
}

/// The rational `numerator / denominator`, reduced.
fn rational_of(
    ctx: &EvalContext<'_>,
    numerator: &Integer,
    denominator: &Integer,
) -> Result<Rational, PolicyStateError> {
    if denominator.is_zero() {
        return Err(PolicyStateError::Invalid);
    }
    Ok(Rational::from_parts(
        numerator,
        denominator,
        ctx.bounds(),
        ctx.builder(),
    )?)
}

fn rational_zero(ctx: &EvalContext<'_>) -> Result<Rational, PolicyStateError> {
    rational_of(ctx, &Integer::zero(), &Integer::one())
}

fn floor_member(
    ctx: &EvalContext<'_>,
    member: DivisionMember,
    dividend: &Integer,
    divisor: &Integer,
) -> Result<Integer, PolicyStateError> {
    complete(divide(
        DivisionProfile::Floor,
        member,
        dividend,
        divisor,
        &IntegerDomain::Mathematical,
        ctx.bounds(),
        ctx.builder(),
    ))
}

/// The greatest common divisor of two non-negative integers, by Euclid's
/// algorithm over the kernel's bounded division.
fn gcd(
    ctx: &EvalContext<'_>,
    left: &Integer,
    right: &Integer,
) -> Result<Integer, PolicyStateError> {
    let mut larger = left.checked_copy(ctx.bounds(), ctx.builder())?;
    let mut smaller = right.checked_copy(ctx.bounds(), ctx.builder())?;
    while !smaller.is_zero() {
        let remainder = floor_member(ctx, DivisionMember::Remainder, &larger, &smaller)?;
        larger = smaller;
        smaller = remainder;
    }
    Ok(larger)
}

/// Run a native model operation over the context's bounds and builder storage.
fn native<T>(
    ctx: &EvalContext<'_>,
    operation: impl FnOnce(
        &filament_exact::Bounds,
        &filament_exact::StorageBudget,
    ) -> Result<T, ModelKeyError>,
) -> Result<T, PolicyStateError> {
    operation(ctx.bounds(), ctx.builder()).map_err(PolicyStateError::NativeKey)
}

/// Grow policy or expression-frame storage under the context's builder owner.
///
/// # Errors
/// The kernel stop or native allocation failure.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub fn grow_policy_storage<T>(
    values: &mut Vec<T>,
    extra: usize,
    ctx: &EvalContext<'_>,
) -> Result<(), PolicyStateError> {
    ledger(ctx).growth(values, extra)
}

/// Copy an actual timed delay under the plan's execution context.
///
/// # Errors
/// The kernel stop or native copy refusal.
#[implements("FR-1012-AC-20", "FR-1012-AC-19")]
pub fn copy_policy_delay(
    delay: &Rational,
    ctx: &EvalContext<'_>,
) -> Result<Rational, PolicyStateError> {
    Ok(delay.checked_copy(ctx.bounds(), ctx.builder())?)
}

/// Keep a scheduled action only if the finite positive draw support is whole.
/// A native cursor may omit a disabled invocation entirely. Its missing mass
/// must make the action unavailable, even if other draws completed.
///
/// # Errors
/// The kernel stop, allocation, numeric or cancellation refusal.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
pub fn retain_complete_plan_actions(
    ctx: &EvalContext<'_>,
    mut actions: Vec<crate::simulation::model::Action>,
) -> Result<Vec<crate::simulation::model::Action>, PolicyStateError> {
    let one = rational_of(ctx, &Integer::one(), &Integer::one())?;
    let mut retained = 0;
    for index in 0..actions.len() {
        let action = &mut actions[index];
        admit_occurrences(ctx.bounds(), u64::try_from(action.draws.len())?)?;
        action.draws.retain(|draw| !draw.probability.is_zero());
        let mut whole = true;
        let mut total = rational_zero(ctx)?;
        for draw in &action.draws {
            if draw.successors.is_empty() {
                whole = false;
                break;
            }
            total = rational_operation(ctx, RationalArithmetic::Add(&total, &draw.probability))?;
        }
        if whole {
            whole = rational_order(ctx, &total, &one)?.is_eq();
        }
        if whole {
            actions.swap(index, retained);
            retained += 1;
        }
    }
    actions.truncate(retained);
    Ok(actions)
}

/// Copy an exact integer factor into its rational representation.
///
/// # Errors
/// The kernel stop or native copy stop.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub fn copy_policy_integer(
    ctx: &EvalContext<'_>,
    value: &Integer,
) -> Result<Rational, PolicyStateError> {
    rational_of(ctx, value, &Integer::one())
}

/// Read an integral matrix coordinate in the caller's physical time unit.
///
/// # Errors
/// The kernel value-limit or storage stop, or a zero scale.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub fn plan_clock_ratio(
    ctx: &EvalContext<'_>,
    coordinate: &Integer,
    scale: &Integer,
) -> Result<Rational, PolicyStateError> {
    rational_of(ctx, coordinate, scale)
}

/// Subtract exact time magnitudes under the plan's execution context.
///
/// # Errors
/// The kernel value-limit, cancellation or storage stop.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-1")]
pub(crate) fn subtract_policy_times(
    ctx: &EvalContext<'_>,
    left: &Rational,
    right: &Rational,
) -> Result<Rational, PolicyStateError> {
    rational_operation(ctx, RationalArithmetic::Subtract(left, right))
}

/// The exact integral coordinate of a rational comparison in the original
/// model/policy scale. Idle timestamps retain a common physical cut index.
///
/// # Errors
/// The kernel stop or a comparison missing from the admitted scale.
pub fn plan_clock_bound(
    ctx: &EvalContext<'_>,
    scale: &Integer,
    cut: usize,
    position: usize,
    start: usize,
    bound: &Rational,
) -> Result<(usize, usize, Integer), PolicyStateError> {
    let value = scaled_clock_integer(ctx, scale, bound)?;
    if position <= cut && start <= cut {
        return Ok((position.min(cut), start.min(cut), value));
    }
    let time = Integer::from(position.saturating_sub(cut) as u64);
    let origin = Integer::from(start.saturating_sub(cut) as u64);
    let difference = integer_operation(ctx, IntegerArithmetic::Subtract(&time, &origin))?;
    let adjustment = integer_operation(ctx, IntegerArithmetic::Multiply(&difference, scale))?;
    let value = integer_operation(ctx, IntegerArithmetic::Subtract(&value, &adjustment))?;
    Ok((position.min(cut), start.min(cut), value))
}

fn scaled_clock_integer(
    ctx: &EvalContext<'_>,
    scale: &Integer,
    bound: &Rational,
) -> Result<Integer, PolicyStateError> {
    ctx.bounds().poll()?;
    if bound.denominator().is_zero() {
        return Err(PolicyStateError::Invalid);
    }
    let remainder = floor_member(ctx, DivisionMember::Remainder, scale, bound.denominator())?;
    if !remainder.is_zero() {
        return Err(PolicyStateError::Invalid);
    }
    let factor = floor_member(ctx, DivisionMember::Quotient, scale, bound.denominator())?;
    integer_operation(ctx, IntegerArithmetic::Multiply(bound.numerator(), &factor))
}

/// Read the original tick operation and exact period under the plan's context.
/// Dense-time and non-tick operations retain their native zero increment.
///
/// # Errors
/// The kernel stop, cancellation or native allocation failure.
#[implements("FR-1011-AC-2", "FR-1012-AC-19", "FSpec-FR-808-AC-1")]
pub fn policy_tick_duration(
    timed: &crate::simulation::model::TimedSystem<'_, '_>,
    operation: &str,
    ctx: &EvalContext<'_>,
) -> Result<Rational, PolicyStateError> {
    native(ctx, |bounds, storage| {
        timed.tick_of_with_budget(operation, timed.system().identity_limits(), bounds, storage)
    })
}

/// Retain the original discrete history without copying shared populations.
///
/// # Errors
/// The kernel stop, cancellation or native copy refusal.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub fn copy_policy_trace(
    system: &ModelSystem<'_>,
    states: &[ModelSimState],
    ctx: &EvalContext<'_>,
) -> Result<Vec<ModelSimState>, PolicyStateError> {
    let budget = ledger(ctx);
    let mut copied = Vec::new();
    budget.growth(&mut copied, states.len())?;
    for state in states {
        copied.push(native(ctx, |bounds, storage| {
            system.clone_state_with_budget(state, system.identity_limits(), bounds, storage)
        })?);
    }
    Ok(copied)
}

/// Copy one original state for a history append, without a temporary vector.
///
/// # Errors
/// The kernel stop, cancellation or native copy refusal.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub fn append_policy_state(
    system: &ModelSystem<'_>,
    states: &mut Vec<ModelSimState>,
    state: &ModelSimState,
    ctx: &EvalContext<'_>,
) -> Result<(), PolicyStateError> {
    ledger(ctx).growth(states, 1)?;
    let state = native(ctx, |bounds, storage| {
        system.clone_state_with_budget(state, system.identity_limits(), bounds, storage)
    })?;
    states.push(state);
    Ok(())
}

/// The original history index, keyed by policy, native state keys and actual stamps.
pub type PolicyTraceIndex = Vec<((usize, Vec<Vec<u8>>, Vec<Rational>), usize)>;

/// Retain an original history using its complete native state-key sequence.
/// Index growth, compared bytes, insertion movement and the returned monitor
/// are admitted before publishing a new history id. Existing ids remain stable.
///
/// # Errors
/// The kernel stop, cancellation, allocation or native key refusal.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub fn retain_policy_trace(
    system: &ModelSystem<'_>,
    policy: usize,
    prefix: Vec<ModelSimState>,
    stamps: Vec<Rational>,
    traces: &mut Vec<Vec<ModelSimState>>,
    index: &mut PolicyTraceIndex,
    ctx: &EvalContext<'_>,
) -> Result<Vec<u8>, PolicyStateError> {
    if !stamps.is_empty() && stamps.len() != prefix.len() {
        return Err(PolicyStateError::Invalid);
    }
    let budget = ledger(ctx);
    let mut keys = Vec::new();
    budget.growth(&mut keys, prefix.len())?;
    for state in &prefix {
        keys.push(native(ctx, |bounds, storage| {
            system.state_key_bytes_with_budget(state, system.identity_limits(), bounds, storage)
        })?);
    }
    let mut lower = 0;
    let mut upper = index.len();
    while lower < upper {
        let middle = lower + (upper - lower) / 2;
        let ((stored_policy, stored_keys, stored_stamps), id) = &index[middle];
        budget.work(1)?;
        let mut order = stored_policy.cmp(&policy);
        if order == Ordering::Equal {
            for (stored, key) in stored_keys.iter().zip(&keys) {
                order = budget.compare_bytes(stored, key)?;
                if order != Ordering::Equal {
                    break;
                }
            }
            if order == Ordering::Equal {
                budget.work(1)?;
                order = stored_keys.len().cmp(&keys.len());
            }
        }
        if order.is_eq() && !(stored_stamps.is_empty() && stamps.is_empty()) {
            for (left, right) in stored_stamps.iter().zip(&stamps) {
                budget.work(1)?;
                order = rational_order(ctx, left, right)?;
                if !order.is_eq() {
                    break;
                }
            }
            if order.is_eq() {
                budget.work(1)?;
                order = stored_stamps.len().cmp(&stamps.len());
            }
        }
        match order {
            Ordering::Equal => return monitor_bytes(*id, &budget),
            Ordering::Less => lower = middle + 1,
            Ordering::Greater => upper = middle,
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
    let id = u64::try_from(id)?;
    let mut bytes = Vec::new();
    budget.copy(&mut bytes, &id.to_le_bytes())?;
    Ok(bytes)
}

/// Append an exact timestamp under the plan's execution context.
///
/// # Errors
/// The kernel stop, cancellation or storage failure.
pub fn append_policy_stamp(
    stamps: &mut Vec<Rational>,
    elapsed: &Rational,
    ctx: &EvalContext<'_>,
) -> Result<(), PolicyStateError> {
    ledger(ctx).growth(stamps, 1)?;
    let next = match stamps.last() {
        Some(previous) => rational_operation(ctx, RationalArithmetic::Add(previous, elapsed))?,
        None => rational_operation(ctx, RationalArithmetic::Add(&rational_zero(ctx)?, elapsed))?,
    };
    stamps.push(next);
    Ok(())
}

/// Reconstruct actual dense stamps after a plan region has fixed its path.
///
/// # Errors
/// The kernel stop or native storage refusal.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub fn plan_stamps<'a>(
    ctx: &EvalContext<'_>,
    delays: impl IntoIterator<Item = &'a Rational>,
) -> Result<Vec<Rational>, PolicyStateError> {
    let zero = rational_zero(ctx)?;
    let mut stamps = Vec::new();
    append_policy_stamp(&mut stamps, &zero, ctx)?;
    for delay in delays {
        append_policy_stamp(&mut stamps, delay, ctx)?;
    }
    Ok(stamps)
}

/// Copy the actual timestamps of a retained history under the plan's context.
///
/// # Errors
/// The kernel stop or an unknown history identity.
pub fn copy_policy_stamps(
    policy: usize,
    monitor: &[u8],
    index: &PolicyTraceIndex,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Rational>, PolicyStateError> {
    let budget = ledger(ctx);
    budget.work(monitor.len())?;
    let bytes = <[u8; 8]>::try_from(monitor).map_err(|_| PolicyStateError::Invalid)?;
    let id = usize::try_from(u64::from_le_bytes(bytes))?;
    for ((stored_policy, _, stamps), stored_id) in index {
        budget.work(1)?;
        if *stored_id != id {
            continue;
        }
        if *stored_policy != policy {
            return Err(PolicyStateError::Invalid);
        }
        let mut copied = Vec::new();
        budget.growth(&mut copied, stamps.len())?;
        for stamp in stamps {
            copied.push(copy_policy_delay(stamp, ctx)?);
        }
        return Ok(copied);
    }
    Err(PolicyStateError::Invalid)
}

/// Build an exact timed prefix or tick-stutter word under the plan's context.
///
/// # Errors
/// Trace validation or a kernel stop.
pub fn policy_tick_trace(
    stamps: &[Rational],
    tail_period: Option<Rational>,
    ctx: &EvalContext<'_>,
) -> Result<Result<crate::temporal::TimedTrace, crate::temporal::TemporalRefusal>, PolicyStateError>
{
    let budget = ledger(ctx);
    let mut owned = Vec::new();
    budget.growth(&mut owned, stamps.len())?;
    for stamp in stamps {
        owned.push(copy_policy_delay(stamp, ctx)?);
    }
    let result = match tail_period {
        Some(period) => {
            let start = u64::try_from(stamps.len().saturating_sub(1))?;
            crate::temporal::TimedTrace::lasso(owned, start, period, ctx.bounds(), ctx.builder())
        }
        None => crate::temporal::TimedTrace::new(owned, ctx.bounds(), ctx.builder()),
    };
    Ok(result?)
}

/// Read the original final state's idle admission under the plan's context.
///
/// # Errors
/// Original native predicate or kernel stop.
pub fn policy_plan_quiescence(
    timed: &crate::simulation::model::TimedSystem<'_, '_>,
    state: &ModelSimState,
    ctx: &EvalContext<'_>,
) -> Result<Result<bool, crate::simulation::model::TimedStop>, PolicyStateError> {
    native(ctx, |bounds, storage| {
        timed.is_quiescent_with_budget(state, timed.system().identity_limits(), bounds, storage)
    })
}

/// Compare complete native state identities under the plan's context.
///
/// # Errors
/// Original identity, kernel stop, allocation or cancellation condition.
#[implements("FR-1012-AC-19")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub fn policy_states_equal(
    system: &ModelSystem<'_>,
    left: &ModelSimState,
    right: &ModelSimState,
    ctx: &EvalContext<'_>,
) -> Result<bool, PolicyStateError> {
    let left = native(ctx, |bounds, storage| {
        system.state_key_bytes_with_budget(left, system.identity_limits(), bounds, storage)
    })?;
    let right = native(ctx, |bounds, storage| {
        system.state_key_bytes_with_budget(right, system.identity_limits(), bounds, storage)
    })?;
    ledger(ctx)
        .compare_bytes(&left, &right)
        .map(|order| order.is_eq())
}

/// Original native timed initial states, with their first expansion stop.
///
/// # Errors
/// A kernel stop remains separate from native initial construction.
#[implements("FR-1012-AC-19")]
pub fn policy_timed_initial(
    timed: &crate::simulation::model::TimedSystem<'_, '_>,
    ctx: &EvalContext<'_>,
) -> Result<
    Result<Vec<crate::simulation::model::TimedState>, crate::simulation::ExpansionStop>,
    PolicyStateError,
> {
    match timed.initial_with_budget(
        timed.system().identity_limits(),
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(states) => Ok(Ok(states)),
        Err(crate::simulation::model::ModelKeyExpansionError::Key(original)) => {
            Err(PolicyStateError::NativeKey(original))
        }
        Err(crate::simulation::model::ModelKeyExpansionError::Expansion(original)) => {
            Ok(Err(original))
        }
    }
}

/// The common exact denominator of native clocks and independent goal cuts.
///
/// # Errors
/// The kernel value-limit, storage or cancellation stop.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub fn plan_clock_scale<'goal>(
    timed: &crate::simulation::model::TimedSystem<'_, '_>,
    extra: impl IntoIterator<Item = &'goal Rational>,
    ctx: &EvalContext<'_>,
) -> Result<Integer, PolicyStateError> {
    let mut scale = Integer::one();
    let mut include = |bound: &Rational| -> Result<(), PolicyStateError> {
        scale = include_clock_denominator(ctx, &scale, bound.denominator())?;
        Ok(())
    };
    let mut parts = Vec::new();
    for guard in timed.model().guards() {
        grow_policy_storage(&mut parts, guard.parts().len(), ctx)?;
        parts.extend(guard.parts());
    }
    while let Some(part) = parts.pop() {
        for constraint in part.clocks() {
            include(constraint.bound())?;
        }
        for family in part.families() {
            grow_policy_storage(&mut parts, family.parts().len(), ctx)?;
            parts.extend(family.parts());
        }
    }
    for invariant in timed.model().invariants() {
        for bound in invariant.bounds() {
            include(bound.bound())?;
        }
    }
    for reset in timed.model().resets() {
        for assignment in reset.resets() {
            include(assignment.value())?;
        }
    }
    for bound in extra {
        include(bound)?;
    }
    Ok(scale)
}

fn include_clock_denominator(
    ctx: &EvalContext<'_>,
    scale: &Integer,
    denominator: &Integer,
) -> Result<Integer, PolicyStateError> {
    ctx.bounds().poll()?;
    let divisor = gcd(ctx, scale, denominator)?;
    if divisor.is_zero() {
        return Err(PolicyStateError::Invalid);
    }
    let reduced = floor_member(ctx, DivisionMember::Quotient, scale, &divisor)?;
    integer_operation(ctx, IntegerArithmetic::Multiply(&reduced, denominator))
}
