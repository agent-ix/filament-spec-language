// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned collection operations and iteration over native storage.

use filament_exact::ValueArc;
use fsl_eval::value::collections::{
    Absorbed, Finished, Flow, Iteration, Sequence, Shape, Spec, ValueCollectionHalt,
};
use std::cmp::Ordering;

use filament_checked::node::Visit;
use filament_exact::{
    compare_keys, evaluate_decimal, evaluate_integer_arithmetic, evaluate_rational_arithmetic,
    form, form_grouped, member_equal, CollectionKind, CollectionType,
    CollectionValue, Decimal, DecimalOperation, Integer, IntegerArithmetic, IntegerInterval,
    Rational, RationalArithmetic, Refusal, Undefined, Value, ValueType,
};
use filament_semantic_value::stop::{outcome_into_stop, Stop};
use fsl_foundation::exec::Exec;

use super::stop::poll;

/// A scalar result: the route's context is polled before it is returned.
///
/// # Errors
/// The context's stop.
pub(super) fn retain_scalar(value: Value, exec: &Exec<'_>) -> Result<Value, Stop> {
    poll(exec)?;
    Ok(value)
}

/// An accumulator result, polled as a scalar is.
///
/// # Errors
/// The context's stop.
pub(super) fn retain_accumulator(value: Value, exec: &Exec<'_>) -> Result<Value, Stop> {
    poll(exec)?;
    Ok(value)
}

/// `size(collection)`.
///
/// # Errors
/// The context's stop.
pub(super) fn size(collection: &CollectionValue, exec: &Exec<'_>) -> Result<Value, Stop> {
    retain_scalar(
        Value::Integer(Integer::from(collection.elements().len())),
        exec,
    )
}

/// `contains(collection, item)`: a bag compares its distinct members only.
///
/// # Errors
/// The kernel's stop.
pub(super) fn contains(
    item: &Value,
    collection: &CollectionValue,
    exec: &Exec<'_>,
) -> Result<Value, Stop> {
    let bag = collection.collection_type().kind() == CollectionKind::Bag;
    let mut found = false;
    let mut previous: Option<&Value> = None;
    for member in collection.elements() {
        let repeated = bag
            && previous
                .is_some_and(|previous| compare_keys(previous, member) == Some(Ordering::Equal));
        previous = Some(member);
        if repeated {
            continue;
        }
        if outcome_into_stop(member_equal(item, member, exec.bounds(), exec.storage().budget()))? {
            found = true;
            break;
        }
    }
    retain_scalar(Value::Boolean(found), exec)
}

/// `flatten(outer)` into the collection type `result_type`.
///
/// # Errors
/// The kernel's stop, or a fault for a result that is no collection type or
/// an element that is no collection.
pub(super) fn flatten(
    result_type: &ValueType,
    outer: &CollectionValue,
    exec: &Exec<'_>,
) -> Result<Value, ValueCollectionHalt> {
    let ValueType::Collection(result_type) = result_type else {
        return Err(ValueCollectionHalt::Fault(
            "flatten-collection-result-expected",
        ));
    };
    let mut produced = Vec::new();
    for inner in outer.elements() {
        poll(exec).map_err(ValueCollectionHalt::Stop)?;
        let Value::Collection(inner) = inner else {
            return Err(ValueCollectionHalt::Fault(
                "flatten-inner-collection-expected",
            ));
        };
        for element in inner.elements() {
            poll(exec).map_err(ValueCollectionHalt::Stop)?;
            produced.push(element.clone());
        }
    }
    outcome_into_stop(form(result_type, produced, exec.bounds(), exec.storage().budget())).map_err(ValueCollectionHalt::Stop)
}

/// The conversion of `source` to the collection type `target`: the value and,
/// when `keep` is set, the elements the conversion kept.
///
/// # Errors
/// The kernel's stop.
pub(super) fn convert(
    target: &CollectionType,
    source: &CollectionValue,
    keep: bool,
    exec: &Exec<'_>,
) -> Result<(Value, Option<Vec<Value>>), Stop> {
    let source_kind = source.collection_type().kind();
    let distinct = source_kind == CollectionKind::Bag && target.kind().is_unique();
    let mut produced: Vec<Value> = Vec::with_capacity(source.elements().len());
    for element in source.elements() {
        let repeated = distinct
            && produced
                .last()
                .is_some_and(|previous| compare_keys(previous, element) == Some(Ordering::Equal));
        if repeated {
            continue;
        }
        poll(exec)?;
        produced.push(element.clone());
    }
    // Only a traced run reads the kept elements again.
    let kept = keep.then(|| produced.clone());
    let value =
        if source_kind == CollectionKind::Sequence && target.kind() != CollectionKind::Sequence {
            outcome_into_stop(form(target, produced, exec.bounds(), exec.storage().budget()))?
        } else {
            outcome_into_stop(form_grouped(target, produced, exec.bounds(), exec.storage().budget()))?
        };
    Ok((value, kept))
}

/// The declared `Int` domain of a `sum`; `None` for `Integer`.
fn sum_domain(value_type: &ValueType) -> Option<&IntegerInterval> {
    match value_type {
        ValueType::Int(domain) => Some(domain),
        _ => None,
    }
}

/// Whether a `sum` over `value_type` is one of the exact numeric families
/// ([`sum_exact`] runs it).
#[must_use]
pub(super) fn is_exact_sum(value_type: &ValueType) -> bool {
    matches!(
        value_type,
        ValueType::Integer | ValueType::Int(_) | ValueType::Rational(_) | ValueType::Decimal(_)
    )
}

/// The empty sum of an exact numeric family: its additive zero (FR-145).
#[must_use]
pub(super) fn exact_zero(value_type: &ValueType) -> Option<Value> {
    Some(match value_type {
        ValueType::Integer | ValueType::Int(_) => Value::Integer(Integer::zero()),
        ValueType::Rational(_) => Value::Rational(Rational::from_integer(Integer::zero())),
        ValueType::Decimal(_) => Value::Decimal(Decimal::new(Integer::zero(), 0)),
        _ => return None,
    })
}

/// One step of an exact `sum<N>` (FR-145): the first summand seeds the
/// running total with no addition, and each later one is added by the family
/// of `N`. `None` when `value_type` is not an exact family. A seed or total
/// outside `N`'s domain is the `Undefined` outcome, never the family's
/// membership refusal; a rounded decimal sum also returns its loss.
#[must_use]
pub(super) fn sum_exact(
    value_type: &ValueType,
    total: Option<Value>,
    summand: Value,
    exec: &Exec<'_>,
) -> Option<Result<(Value, Option<filament_exact::DecimalLoss>), ValueCollectionHalt>> {
    if !is_exact_sum(value_type) {
        return None;
    }
    let out_of_domain = || ValueCollectionHalt::Stop(Stop::Undefined(Undefined::SumOutOfDomain));
    let Some(total) = total else {
        return Some(if value_type.admits(&summand) {
            Ok((summand, None))
        } else {
            Err(ValueCollectionHalt::SumSeedOutOfDomain)
        });
    };
    Some(match (value_type, total, summand) {
        (
            ValueType::Integer | ValueType::Int(_),
            Value::Integer(total),
            Value::Integer(summand),
        ) => match outcome_into_stop(evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&total, &summand),
            sum_domain(value_type),
            exec.bounds(),
            exec.storage().budget(),
        )) {
            Err(Stop::Refused(Refusal::IntegerOutOfDomain { .. })) => Err(out_of_domain()),
            Err(stop) => Err(ValueCollectionHalt::Stop(stop)),
            Ok(sum) => Ok((Value::Integer(sum), None)),
        },
        (ValueType::Rational(domain), Value::Rational(total), Value::Rational(summand)) => {
            match outcome_into_stop(evaluate_rational_arithmetic(
                RationalArithmetic::Add(&total, &summand),
                Some(domain),
                exec.bounds(),
                exec.storage().budget(),
            )) {
                Err(Stop::Refused(Refusal::RationalOutOfDomain { .. })) => Err(out_of_domain()),
                Err(stop) => Err(ValueCollectionHalt::Stop(stop)),
                Ok(sum) => Ok((Value::Rational(sum), None)),
            }
        }
        (ValueType::Decimal(target), Value::Decimal(total), Value::Decimal(summand)) => {
            match outcome_into_stop(evaluate_decimal(
                DecimalOperation::Add(&total, &summand),
                target,
                exec.bounds(),
                exec.storage().budget(),
            )) {
                Err(Stop::Refused(Refusal::DecimalOutOfDomain { .. })) => Err(out_of_domain()),
                Err(stop) => Err(ValueCollectionHalt::Stop(stop)),
                Ok(result) => Ok((
                    Value::Decimal(result.value().clone()),
                    result.loss().cloned(),
                )),
            }
        }
        _ => Err(ValueCollectionHalt::Fault("sum-accumulator-value-invalid")),
    })
}

pub(super) fn iteration_accumulator(state: &Iteration) -> Option<&Value> {
    state.accumulator.as_ref()
}

pub(super) fn iteration_start(
    spec: &Spec<'_>,
    source: ValueArc<CollectionValue>,
    identity: Option<Value>,
    reduce: bool,
    exec: &Exec<'_>,
) -> Result<Iteration, ValueCollectionHalt> {
    if spec.shape == Shape::Query(Visit::Only) {
        // FR-139: `only` evaluates the body for the sole element of
        // the source after filtering. Other cardinalities are undefined.
        let found = u64::try_from(source.elements().len()).unwrap_or(u64::MAX);
        if found != 1 {
            return Err(ValueCollectionHalt::OnlyNotOne { found });
        }
    }
    let mut iteration = Iteration {
        source,
        next: 0,
        awaiting: false,
        results: Vec::new(),
        sources: Vec::new(),
        accumulator: identity,
        count: Integer::zero(),
    };
    if reduce {
        let first =
            iteration
                .source
                .elements()
                .first()
                .cloned()
                .ok_or(ValueCollectionHalt::Stop(Stop::Undefined(
                    Undefined::EmptyReduction,
                )))?;
        poll(exec).map_err(ValueCollectionHalt::Stop)?;
        iteration.accumulator = Some(first);
        iteration.next = 1;
    }
    Ok(iteration)
}

pub(super) fn iteration_absorb<E: From<ValueCollectionHalt>>(
    state: &mut Iteration,
    spec: &Spec<'_>,
    result: Value,
    add: impl FnOnce(Option<Value>, Value) -> Result<Value, E>,
) -> Result<Absorbed, E> {
    state.awaiting = false;
    let element = state
        .next
        .checked_sub(1)
        .and_then(|index| state.source.elements().get(index))
        .cloned()
        .ok_or(ValueCollectionHalt::Fault(
            "iteration-source-position-invalid",
        ))?;
    match spec.shape {
        Shape::Query(visit) => match (visit, result) {
            (Visit::Map, value) => {
                state.results.push(value);
                state.sources.push(state.next - 1);
                Ok(Absorbed::Continue)
            }
            (Visit::Filter, Value::Boolean(kept)) => {
                if kept {
                    state.results.push(element);
                    state.sources.push(state.next - 1);
                }
                Ok(Absorbed::Continue)
            }
            (Visit::Forall, Value::Boolean(holds)) => Ok(if holds {
                Absorbed::Continue
            } else {
                Absorbed::Exit { found: false }
            }),
            (Visit::Exists, Value::Boolean(holds)) => Ok(if holds {
                Absorbed::Exit { found: true }
            } else {
                Absorbed::Continue
            }),
            (Visit::Sum, summand) => {
                // The host adds (its family may not be an exact one); the
                // new total is stored here, so it cannot be forgotten.
                let total = add(state.accumulator.take(), summand)?;
                state.accumulator = Some(total);
                Ok(Absorbed::Continue)
            }
            (Visit::Count, Value::Boolean(holds)) => {
                if holds {
                    state.count = state.count.add(&Integer::one());
                }
                Ok(Absorbed::Continue)
            }
            (Visit::Only, value) => {
                state.results.push(value);
                Ok(Absorbed::Continue)
            }
            _ => Err(ValueCollectionHalt::Fault("query-body-value-invalid").into()),
        },
        Shape::Fold => {
            state.accumulator = Some(result);
            Ok(Absorbed::Continue)
        }
    }
}

pub(super) fn iteration_next(
    state: &mut Iteration,
    spec: &Spec<'_>,
    exec: &Exec<'_>,
) -> Result<Flow, ValueCollectionHalt> {
    let Some(element) = state.source.elements().get(state.next).cloned() else {
        return Ok(Flow::Exhausted);
    };
    if !spec.only_over_filter {
        poll(exec).map_err(ValueCollectionHalt::Stop)?;
    }
    state.next = state.next.saturating_add(1);
    state.awaiting = true;
    Ok(Flow::Visit {
        element,
        position: state.next.saturating_sub(1),
    })
}

pub(super) fn iteration_finish(
    state: Iteration,
    spec: &Spec<'_>,
    keep: bool,
    exec: &Exec<'_>,
) -> Result<Finished, ValueCollectionHalt> {
    let plain = |value| Finished {
        value,
        produced: None,
    };
    match spec.shape {
        Shape::Query(visit) => Ok(match visit {
            Visit::Map | Visit::Filter => {
                let ValueType::Collection(result_type) = spec.value_type else {
                    return Err(ValueCollectionHalt::Fault(
                        "query-collection-result-expected",
                    ));
                };
                let produced = keep.then(|| (state.sources, state.results.clone()));
                let value = if visit == Visit::Map {
                    outcome_into_stop(form(result_type, state.results, exec.bounds(), exec.storage().budget()))
                        .map_err(ValueCollectionHalt::Stop)?
                } else {
                    outcome_into_stop(form_grouped(result_type, state.results, exec.bounds(), exec.storage().budget()))
                        .map_err(ValueCollectionHalt::Stop)?
                };
                Finished { value, produced }
            }
            Visit::Forall => plain(
                retain_scalar(Value::Boolean(true), exec).map_err(ValueCollectionHalt::Stop)?,
            ),
            Visit::Exists => plain(
                retain_scalar(Value::Boolean(false), exec).map_err(ValueCollectionHalt::Stop)?,
            ),
            Visit::Sum => {
                // Every non-empty total was decided as a running total;
                // only the empty sum's seed `0` is still undecided
                // (FR-145).
                let total = match state.accumulator {
                    None => {
                        let zero = exact_zero(spec.value_type)
                            .ok_or(ValueCollectionHalt::Fault("sum-family-invalid"))?;
                        if !spec.value_type.admits(&zero) {
                            return Err(ValueCollectionHalt::Stop(Stop::Undefined(
                                Undefined::SumOutOfDomain,
                            )));
                        }
                        zero
                    }
                    Some(total) => total,
                };
                plain(retain_scalar(total, exec).map_err(ValueCollectionHalt::Stop)?)
            }
            Visit::Only => plain(
                state
                    .results
                    .into_iter()
                    .next()
                    .ok_or(ValueCollectionHalt::Fault("only-element-missing"))?,
            ),
            Visit::Count => {
                if let ValueType::Int(domain) = spec.value_type {
                    if !domain.contains(&state.count) {
                        return Err(ValueCollectionHalt::Stop(Stop::Refused(
                            Refusal::IntegerOutOfDomain {
                                target: Box::new(domain.clone()),
                            },
                        )));
                    }
                }
                plain(
                    retain_scalar(Value::Integer(state.count), exec)
                        .map_err(ValueCollectionHalt::Stop)?,
                )
            }
        }),
        Shape::Fold => {
            let accumulator = state
                .accumulator
                .ok_or(ValueCollectionHalt::Fault("fold-accumulator-missing"))?;
            Ok(plain(
                retain_accumulator(accumulator, exec).map_err(ValueCollectionHalt::Stop)?,
            ))
        }
    }
}

pub(super) fn sequence_new(low: Integer, high: Integer) -> Sequence {
    Sequence {
        next: low,
        high,
        awaiting: false,
        results: Vec::new(),
    }
}

pub(super) fn sequence_step(
    state: &mut Sequence,
    result: Option<Value>,
    exec: &Exec<'_>,
) -> Result<Option<Integer>, Stop> {
    if state.awaiting {
        state.awaiting = false;
        if let Some(element) = result {
            state.results.push(element);
        }
    }
    if state.next > state.high {
        return Ok(None);
    }
    poll(exec)?;
    let bound = state.next.clone();
    state.next = state.next.add(&Integer::one());
    state.awaiting = true;
    Ok(Some(bound))
}

pub(super) fn sequence_finish(
    state: Sequence,
    value_type: &ValueType,
    exec: &Exec<'_>,
) -> Result<Value, ValueCollectionHalt> {
    let ValueType::Collection(result_type) = value_type else {
        return Err(ValueCollectionHalt::Fault("seq-collection-result-expected"));
    };
    outcome_into_stop(form(result_type, state.results, exec.bounds(), exec.storage().budget())).map_err(ValueCollectionHalt::Stop)
}
