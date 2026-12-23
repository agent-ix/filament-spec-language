// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered, finite structural layers. The explicit stack holds only one
//! prefix, including zero-length rows and the current holder's cursor.
use super::super::{key_budget, walk::exhausted, ModelKeyError, ModelKeyExpansionError};
use super::*;
use crate::context::EvalContext;
use crate::simulation::ExpansionLimit;
use filament_exact::{Outcome, ValueType};
use fsl_foundation::diagnostic::EncodingRefusal;

/// Run `run` under the key policy the context's bounds and builder budget
/// fund. Cancellation keeps the cause the bounds observed.
#[implements("FR-230-AC-78")]
pub(in crate::simulation::model) fn funded<T>(
    ctx: &EvalContext<'_>,
    run: impl FnOnce(&dyn KeyPolicy) -> Result<T, ExpansionFailure>,
) -> Result<T, ExpansionFailure> {
    let result = {
        let scope = key_budget::KeyScope::new(Default::default(), ctx);
        scope.finish(run(&scope))
    };
    result.map_err(|error| match error {
        ModelKeyExpansionError::Expansion(stop) => stop,
        ModelKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested,
        })) => ExpansionFailure::allocation(requested),
        ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => {
            ExpansionFailure::Stopped(stop)
        }
        ModelKeyExpansionError::Key(_) => stop(BROKEN),
    })
}

struct Holder<'a> {
    population: &'a DeclarationKey,
    key: &'a str,
    field: &'a super::super::StateField,
    min: u64,
    max: Option<u64>,
    row: Option<filament_checked::model::timed::ClockCollectionShape>,
}

#[derive(Clone, Copy)]
struct Digit {
    holder: usize,
    // None selects a holder count, Some(n) selects the next of n rows.
    rows: Option<u64>,
    available: u64,
    value: u64,
    upper: u64,
}

#[implements("FR-230-AC-78")]
fn holders<'a>(
    system: &'a ModelSystem<'_>,
    state: &'a ModelSimState,
    policy: &dyn KeyPolicy,
) -> Result<Vec<Holder<'a>>, ExpansionFailure> {
    let mut holders = Vec::new();
    for (population, objects) in &state.state().populations {
        policy.poll()?;
        for (key, object) in objects.iter() {
            policy.poll()?;
            for (owner, field, min, max) in &system.clock_counts {
                policy.poll()?;
                if *owner != object.type_identity
                    || matches!(&*field.value_type, ValueType::Collection(ty) if ty.element()==&ValueType::Boolean)
                    || super::super::clock_size::selected_map(&system.clock_size_places, &field.key)
                {
                    continue;
                }
                let mut row = None;
                for shape in &system.nested_counts {
                    policy.poll()?;
                    if shape.owner == *owner && shape.field == field.key {
                        row = Some(shape.inner);
                        break;
                    }
                }
                reserve(Some(policy), &mut holders, 1)?;
                holders.push(Holder {
                    population,
                    key,
                    field,
                    min: *min,
                    max: *max,
                    row,
                });
            }
        }
    }
    key_budget::sort(policy, &mut holders, |a, b| {
        for (left, right) in [
            (&*a.population.package, &*b.population.package),
            (&*a.population.node, &*b.population.node),
            (a.key, b.key),
            (&*a.field.key.package, &*b.field.key.package),
            (&*a.field.key.node, &*b.field.key.node),
        ] {
            let ordering = policy.compare(left.as_bytes(), right.as_bytes())?;
            if !ordering.is_eq() {
                return Ok(ordering);
            }
        }
        Ok(std::cmp::Ordering::Equal)
    })?;
    Ok(holders)
}

#[implements("FR-230-AC-78")]
fn materialize(
    state: &ModelSimState,
    holders: &[Holder<'_>],
    digits: &[Digit],
    policy: &dyn KeyPolicy,
    ctx: &EvalContext<'_>,
    dimension: usize,
) -> Result<TimedState, ExpansionFailure> {
    let p = Some(policy);
    key_budget::admit_state_clone(state, p)?;
    let mut next = state.clone();
    let mut digits = digits.iter();
    for holder in holders {
        policy.poll()?;
        let count = digits.next().ok_or_else(|| stop(BROKEN))?.value;
        let value = if let ValueType::Collection(sequence) = &*holder.field.value_type {
            let mut lengths = Vec::new();
            reserve(
                p,
                &mut lengths,
                usize::try_from(count).map_err(|_| policy.fail(ModelKeyError::SizeOverflow))?,
            )?;
            for _ in 0..count {
                policy.poll()?;
                let n = Integer::from(digits.next().ok_or_else(|| stop(BROKEN))?.value);
                lengths.push(Value::Integer(n));
            }
            match filament_exact::form(sequence, lengths, ctx.bounds(), ctx.builder()) {
                Outcome::Completed(value) => value,
                Outcome::Stopped(stop) => return Err(ExpansionFailure::from_stop(stop)),
            }
        } else {
            let n = Integer::from(count);
            Value::Integer(n)
        };
        super::super::initial_domain::ranged::write_clock_field(
            &mut next,
            holder.population,
            holder.key,
            &holder.field.key,
            value,
            policy,
        )?;
    }
    visit(p)?;
    let numbers = Numbers::of(ctx);
    let clocks =
        ClockValuation::from_fn(dimension, ctx.bounds(), ctx.builder(), |_| numbers.zero())
            .map_err(ExpansionFailure::from)?;
    Ok(TimedState::new(next, clocks))
}

/// Walk the prefix tree left to right. A holder's first digit determines
/// how many following length digits to read before the next holder.
#[implements("FR-230-AC-78")]
fn layer<E>(
    holders: &[Holder<'_>],
    total: u64,
    policy: &dyn KeyPolicy,
    emit: &mut impl FnMut(&[Digit]) -> Result<Result<(), E>, ExpansionFailure>,
) -> Result<Result<(), E>, ExpansionFailure> {
    let mut stack: Vec<Digit> = Vec::new();
    let mut cursor: (usize, Option<u64>, u64) = (0, None, total);
    loop {
        policy.poll()?;
        let (index, rows, remaining) = cursor;
        if let Some(holder) = holders.get(index) {
            let (mut low, high) = if let Some(left) = rows {
                let row = holder.row.ok_or_else(|| stop(BROKEN))?;
                let min = row.min();
                let bound = row.max().unwrap_or(remaining);
                let free = (left - 1)
                    .checked_mul(min)
                    .and_then(|needed| remaining.checked_sub(needed));
                (min, free.map(|n| n.min(bound)))
            } else {
                let cost = u128::from(holder.row.map_or(0, |row| row.min())) + 1;
                let possible = (u128::from(remaining) / cost) as u64;
                (
                    holder.min,
                    Some(holder.max.unwrap_or(possible).min(possible)),
                )
            };
            if index + 1 == holders.len() && (rows == Some(1) || holder.row.is_none()) {
                low = low.max(remaining);
            }
            if let Some(upper) = high.filter(|upper| low <= *upper) {
                reserve(Some(policy), &mut stack, 1)?;
                let digit = Digit {
                    holder: index,
                    rows,
                    available: remaining,
                    value: low,
                    upper,
                };
                cursor = next(digit, holder);
                stack.push(digit);
                continue;
            }
        } else if remaining == 0 {
            if let Err(done) = emit(&stack)? {
                return Ok(Err(done));
            }
        }
        loop {
            policy.poll()?;
            let Some(last) = stack.last_mut() else {
                return Ok(Ok(()));
            };
            if last.value < last.upper {
                last.value += 1;
                cursor = next(*last, &holders[last.holder]);
                break;
            }
            stack.pop();
        }
    }
}

#[implements("FR-230-AC-78")]
fn next(at: Digit, holder: &Holder<'_>) -> (usize, Option<u64>, u64) {
    let left = match at.rows {
        Some(rows) => rows - 1,
        None if holder.row.is_some() => at.value,
        None => 0,
    };
    (
        at.holder + usize::from(left == 0),
        (left != 0).then_some(left),
        at.available - at.value,
    )
}

impl TimedSystem<'_, '_> {
    #[implements("FR-230-AC-78")]
    pub(super) fn selectors_at(
        &self,
        state: &ModelSimState,
        policy: Option<&dyn KeyPolicy>,
        ctx: &EvalContext<'_>,
    ) -> Result<super::super::domain::ClockSelectorMaxima, ExpansionFailure> {
        let mut selectors = self.clock_selectors.clone();
        if !self.has_nested_banks() {
            return Ok(selectors);
        }
        let mut fill = |policy: &dyn KeyPolicy| {
            for holder in &self.holders {
                policy.poll()?;
                if !holder.is_nested_bank() {
                    continue;
                }
                let clock = self
                    .model()
                    .clock(holder.clock)
                    .ok_or_else(|| stop(BROKEN))?;
                visit(Some(policy))?;
                let mut arity = 0usize;
                for _ in clock.slots() {
                    policy.poll()?;
                    arity = arity
                        .checked_add(1)
                        .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
                }
                let mut tuples = Vec::new();
                self.nested_slots(holder, state.state(), policy, |slots| {
                    if slots.len() != arity {
                        return Err(stop(BROKEN));
                    }
                    visit(Some(policy))?;
                    let mut tuple = Vec::new();
                    reserve(Some(policy), &mut tuple, slots.len())?;
                    for slot in slots {
                        policy.poll()?;
                        tuple.push(
                            u64::try_from(*slot)
                                .map_err(|_| policy.fail(ModelKeyError::SizeOverflow))?,
                        );
                    }
                    reserve(Some(policy), &mut tuples, 1)?;
                    tuples.push(tuple);
                    Ok(true)
                })?;
                let template = self
                    .model()
                    .place_nodes()
                    .get(holder.clock.index())
                    .ok_or_else(|| stop(BROKEN))?;
                reserve(Some(policy), &mut selectors.sparse, 1)?;
                selectors.sparse.push(super::super::domain::ClockTuples {
                    template: template.clone(),
                    populations: Arc::clone(&holder.populations),
                    key: text_copy(holder.object.object().as_str(), Some(policy))?,
                    tuples,
                });
            }
            Ok(())
        };
        match policy {
            Some(policy) => fill(policy)?,
            None => funded(ctx, fill)?,
        }
        Ok(selectors)
    }

    /// Visit in-bound initials in generation order, stopping immediately
    /// when the consumer returns an error.
    ///
    /// # Errors
    /// Returns the original admission stop or the first actual live excess.
    #[implements("FR-230-AC-78")]
    pub fn visit_initials<E>(
        &self,
        mut accept: impl FnMut(TimedState) -> Result<(), E>,
        ctx: &EvalContext<'_>,
    ) -> Result<Result<(), E>, TimedStop> {
        if self.free_delay || self.system.nested_counts.is_empty() {
            for state in self.initial(ctx)? {
                ctx.bounds()
                    .poll()
                    .map_err(|stop| TimedStop::Expansion(ExpansionFailure::from_stop(stop)))?;
                if let Err(done) = accept(state) {
                    return Ok(Err(done));
                }
            }
            return Ok(Ok(()));
        }
        let result = funded(ctx, |policy| {
            let mut emit = |state: TimedState, excess: bool| {
                if excess {
                    return Err(None);
                }
                accept(state).map_err(Some)
            };
            self.nested_initials(policy, ctx, &mut emit)
        })?;
        match result {
            Ok(()) => Ok(Ok(())),
            Err(Some(done)) => Ok(Err(done)),
            Err(None) => Err(TimedStop::MaxClocks {
                max_clocks: self.max_clocks.get(),
            }),
        }
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn collect_nested(
        &self,
        policy: Option<&dyn KeyPolicy>,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<TimedState>, ExpansionFailure> {
        let collect = |policy: &dyn KeyPolicy| {
            let mut result = Vec::new();
            let outcome = self.nested_initials(policy, ctx, &mut |state, excess| {
                if u64::try_from(result.len()).unwrap_or(u64::MAX)
                    >= self.system.limits.max_candidates
                {
                    return Err(Some(exhausted(
                        ExpansionLimit::MaxCandidates,
                        self.system.limits.max_candidates,
                        self.system.limits.max_candidates.saturating_add(1),
                    )));
                }
                if let Err(error) = reserve(Some(policy), &mut result, 1) {
                    return Err(Some(error));
                }
                result.push(state);
                if excess {
                    Err(None)
                } else {
                    Ok(())
                }
            })?;
            if let Err(Some(error)) = outcome {
                return Err(error);
            }
            Ok(result)
        };
        match policy {
            Some(policy) => collect(policy),
            None => funded(ctx, collect),
        }
    }

    #[implements("FR-230-AC-78")]
    fn nested_initials<E>(
        &self,
        policy: &dyn KeyPolicy,
        ctx: &EvalContext<'_>,
        emit: &mut impl FnMut(TimedState, bool) -> Result<(), E>,
    ) -> Result<Result<(), E>, ExpansionFailure> {
        let mut total = 0;
        loop {
            policy.poll()?;
            let mut later = None;
            let mut visit_base = |state: &ModelSimState| {
                policy.poll()?;
                let holders = holders(self.system, state, policy)?;
                let mut min = 0u128;
                let mut max = 0u128;
                for h in &holders {
                    policy.poll()?;
                    // A unique flat clock collection can have an impossible
                    // minimum. Its empty domain annihilates the whole product,
                    // even when another holder admits unboundedly many rows.
                    if h.max.is_some_and(|high| high < h.min) {
                        return Ok(Ok(()));
                    }
                    let lo = 1 + u128::from(h.row.map_or(0, |r| r.min()));
                    let hi = 1 + u128::from(h.row.map_or(0, |r| r.max().unwrap_or(u64::MAX)));
                    min = min.saturating_add(lo * u128::from(h.min));
                    max = max.saturating_add(hi * u128::from(h.max.unwrap_or(u64::MAX)));
                }
                if max > u128::from(total) {
                    let candidate = min.max(u128::from(total) + 1);
                    later = Some(later.map_or(candidate, |n: u128| n.min(candidate)));
                }
                if !(min..=max).contains(&u128::from(total)) {
                    return Ok(Ok(()));
                }
                layer(&holders, total, policy, &mut |digits| {
                    let initial =
                        materialize(state, &holders, digits, policy, ctx, self.places.len())?;
                    let excess =
                        self.count_live(initial.discrete(), policy, true)? > self.max_clocks.get();
                    Ok(emit(initial, excess))
                })
            };
            // For supplied snapshots with no independent choices, borrow
            // the base until admission for the actual materialized state.
            if self.system.initial_domain {
                // The no-snapshot data product has no staged count or bit
                // pulls. Its unbounded fields are refused by FR-120.
                let mut states = super::super::initial_domain::states(self.system);
                while let Some(state) = states.next_with(ctx) {
                    if let Err(done) = visit_base(&state?)? {
                        return Ok(Err(done));
                    }
                }
            } else if let Err(done) = super::super::initial_domain::ranged::visit_staged(
                self.system,
                policy,
                ctx,
                &mut visit_base,
            )? {
                return Ok(Err(done));
            }
            let Some(next) = later else {
                return Ok(Ok(()));
            };
            total = u64::try_from(next).map_err(|_| policy.fail(ModelKeyError::SizeOverflow))?;
        }
    }
}
