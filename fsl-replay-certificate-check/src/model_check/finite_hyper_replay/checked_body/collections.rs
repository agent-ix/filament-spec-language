// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned collection operations and iteration over native storage.
//!
//! The same operations as the evaluator's shared collection module, run
//! over the checked body's own route: every element copy is a bounded copy,
//! every held occurrence is admitted first, and cancellation is observed
//! per element.

use ix_trace_rs::implements;
use std::cmp::Ordering;

use filament_checked::node::Visit;
use filament_eval::Exec;
use filament_exact::{
    compare_keys, evaluate_decimal, evaluate_integer_arithmetic, evaluate_rational_arithmetic,
    form, form_grouped, member_equal, CollectionKind, CollectionType, CollectionValue, Decimal,
    DecimalOperation, Integer, IntegerArithmetic, IntegerInterval, Rational, RationalArithmetic,
    Refusal, SemanticStop, Stop, Undefined, Value, ValueArc, ValueType,
};
use fsl_eval::value::collections::{
    Absorbed, Finished, Flow, Iteration, Sequence, Shape, Spec, ValueCollectionHalt,
};
use fsl_eval::value::stop::{admit_occurrences, into_stop, refused, undefined};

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
/// The kernel's stop.
pub(super) fn size(collection: &CollectionValue, exec: &Exec<'_>) -> Result<Value, Stop> {
    Ok(Value::Integer(
        Integer::from(collection.elements().len()).checked_copy(exec.bounds(), exec.builder())?,
    ))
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
    let (bounds, storage) = (exec.bounds(), exec.builder());
    let bag = collection.collection_type().kind() == CollectionKind::Bag;
    let mut found = false;
    let mut previous: Option<&Value> = None;
    for member in collection.elements() {
        bounds.poll()?;
        let repeated = match previous {
            Some(previous) if bag => {
                compare_keys(previous, member, bounds, storage)? == Some(Ordering::Equal)
            }
            Some(_) | None => false,
        };
        previous = Some(member);
        if repeated {
            continue;
        }
        if into_stop(member_equal(item, member, bounds, storage))? {
            found = true;
            break;
        }
    }
    Ok(Value::Boolean(found))
}

/// Copies of `values`, each admitted under the context's bounds and storage.
pub(super) fn copy_values(values: &[Value], exec: &Exec<'_>) -> Result<Vec<Value>, Stop> {
    admit_occurrences(
        exec.bounds(),
        u64::try_from(values.len()).unwrap_or(u64::MAX),
    )?;
    values
        .iter()
        .map(|value| value.checked_copy(exec.bounds(), exec.builder()))
        .collect()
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
    let mut total = 0_u64;
    for inner in outer.elements() {
        let Value::Collection(inner) = inner else {
            return Err(ValueCollectionHalt::Fault(
                "flatten-inner-collection-expected",
            ));
        };
        total = total.saturating_add(u64::try_from(inner.elements().len()).unwrap_or(u64::MAX));
        admit_occurrences(exec.bounds(), total)?;
        for element in inner.elements() {
            produced.push(element.checked_copy(exec.bounds(), exec.builder())?);
        }
    }
    Ok(into_stop(form(
        result_type,
        produced,
        exec.bounds(),
        exec.builder(),
    ))?)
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
    let (bounds, storage) = (exec.bounds(), exec.builder());
    let source_kind = source.collection_type().kind();
    let distinct = source_kind == CollectionKind::Bag && target.kind().is_unique();
    admit_occurrences(
        bounds,
        u64::try_from(source.elements().len()).unwrap_or(u64::MAX),
    )?;
    let mut produced: Vec<Value> = Vec::with_capacity(source.elements().len());
    for element in source.elements() {
        let repeated = match produced.last() {
            Some(previous) if distinct => {
                compare_keys(previous, element, bounds, storage)? == Some(Ordering::Equal)
            }
            Some(_) | None => false,
        };
        if repeated {
            continue;
        }
        produced.push(element.checked_copy(bounds, storage)?);
    }
    // Only a traced run reads the kept elements again.
    let kept = if keep {
        Some(copy_values(&produced, exec)?)
    } else {
        None
    };
    let value =
        if source_kind == CollectionKind::Sequence && target.kind() != CollectionKind::Sequence {
            into_stop(form(target, produced, bounds, storage))?
        } else {
            into_stop(form_grouped(target, produced, bounds, storage))?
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

/// The empty sum of an exact numeric family: its additive zero (FR-145), or
/// `None` when `value_type` is not an exact family.
///
/// # Errors
/// The kernel's stop.
pub(super) fn exact_zero(value_type: &ValueType, exec: &Exec<'_>) -> Result<Option<Value>, Stop> {
    let (bounds, storage) = (exec.bounds(), exec.builder());
    Ok(Some(match value_type {
        ValueType::Integer | ValueType::Int(_) => Value::Integer(Integer::zero()),
        ValueType::Rational(_) => Value::Rational(Rational::from_parts(
            &Integer::zero(),
            &Integer::one(),
            bounds,
            storage,
        )?),
        ValueType::Decimal(_) => Value::Decimal(Decimal::from_coefficient(
            Integer::zero(),
            0,
            bounds,
            storage,
        )?),
        _ => return Ok(None),
    }))
}

/// One step of an exact `sum<N>` (FR-145): the first summand seeds the
/// running total with no addition, and each later one is added by the family
/// of `N`. `None` when `value_type` is not an exact family. A seed or total
/// outside `N`'s domain is the `Undefined` outcome, never the family's
/// membership refusal.
///
/// A rounded decimal sum returns its loss record with the value, for the
/// caller to record.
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
    let (bounds, storage) = (exec.bounds(), exec.builder());
    let out_of_domain = || ValueCollectionHalt::Stop(undefined(Undefined::SumOutOfDomain));
    let Some(total) = total else {
        return Some(match value_type.admits(&summand, bounds, storage) {
            Ok(true) => Ok((summand, None)),
            Ok(false) => Err(ValueCollectionHalt::SumSeedOutOfDomain),
            Err(stop) => Err(stop.into()),
        });
    };
    Some(match (value_type, total, summand) {
        (
            ValueType::Integer | ValueType::Int(_),
            Value::Integer(total),
            Value::Integer(summand),
        ) => match into_stop(evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&total, &summand),
            sum_domain(value_type),
            bounds,
            storage,
        )) {
            Err(Stop::Semantic(SemanticStop::Refused(Refusal::IntegerOutOfDomain { .. }))) => {
                Err(out_of_domain())
            }
            Err(stop) => Err(stop.into()),
            Ok(sum) => Ok((Value::Integer(sum), None)),
        },
        (ValueType::Rational(domain), Value::Rational(total), Value::Rational(summand)) => {
            match into_stop(evaluate_rational_arithmetic(
                RationalArithmetic::Add(&total, &summand),
                Some(domain),
                bounds,
                storage,
            )) {
                Err(Stop::Semantic(SemanticStop::Refused(Refusal::RationalOutOfDomain {
                    ..
                }))) => Err(out_of_domain()),
                Err(stop) => Err(stop.into()),
                Ok(sum) => Ok((Value::Rational(sum), None)),
            }
        }
        (ValueType::Decimal(target), Value::Decimal(total), Value::Decimal(summand)) => {
            match into_stop(evaluate_decimal(
                DecimalOperation::Add(&total, &summand),
                target,
                bounds,
                storage,
            )) {
                Err(Stop::Semantic(SemanticStop::Refused(Refusal::DecimalOutOfDomain {
                    ..
                }))) => Err(out_of_domain()),
                Err(stop) => Err(stop.into()),
                Ok(result) => {
                    let (value, loss) = result.into_parts();
                    Ok((Value::Decimal(value), loss))
                }
            }
        }
        _ => Err(ValueCollectionHalt::Fault("sum-accumulator-value-invalid")),
    })
}

/// The running total or accumulator.
pub(super) fn iteration_accumulator(state: &Iteration) -> Option<&Value> {
    state.accumulator.as_ref()
}

/// Start `spec` over `source`: an `only` checks its source holds one
/// element, and a reduce takes the first element as its accumulator.
///
/// # Errors
/// [`ValueCollectionHalt::OnlyNotOne`], the undefined empty reduction, or
/// the kernel's stop.
#[implements("FR-139-AC-4")]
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
        count: 0,
    };
    if reduce {
        let Some(first) = iteration.source.elements().first() else {
            return Err(undefined(Undefined::EmptyReduction).into());
        };
        let first = first.checked_copy(exec.bounds(), exec.builder())?;
        iteration.accumulator = Some(first);
        iteration.next = 1;
    }
    Ok(iteration)
}

/// Absorb the result of the body on the element visited last.
///
/// # Errors
/// A fault for a result of the wrong kind.
pub(super) fn iteration_absorb<E: From<ValueCollectionHalt>>(
    state: &mut Iteration,
    spec: &Spec<'_>,
    result: Value,
    add: impl FnOnce(Option<Value>, Value) -> Result<Value, E>,
) -> Result<Absorbed, E> {
    state.awaiting = false;
    let position = state
        .next
        .checked_sub(1)
        .filter(|index| *index < state.source.elements().len())
        .ok_or(ValueCollectionHalt::Fault(
            "iteration-source-position-invalid",
        ))?;
    match spec.shape {
        Shape::Query(visit) => match (visit, result) {
            (Visit::Map, value) => {
                state.results.push(value);
                state.sources.push(position);
                Ok(Absorbed::Continue)
            }
            (Visit::Filter, Value::Boolean(kept)) => {
                if kept {
                    state.sources.push(position);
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
                    state.count = state.count.saturating_add(1);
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

/// The next element to visit, or that none is left. Cancellation is
/// observed before each element.
///
/// # Errors
/// The kernel's stop.
pub(super) fn iteration_next(
    state: &mut Iteration,
    exec: &Exec<'_>,
) -> Result<Flow, ValueCollectionHalt> {
    let Some(element) = state.source.elements().get(state.next) else {
        return Ok(Flow::Exhausted);
    };
    exec.bounds().poll()?;
    let element = element.checked_copy(exec.bounds(), exec.builder())?;
    state.next = state.next.saturating_add(1);
    state.awaiting = true;
    Ok(Flow::Visit {
        element,
        position: state.next.saturating_sub(1),
    })
}

/// The elements of the source at the kept `positions`, copied once.
fn kept_elements(state: &Iteration, exec: &Exec<'_>) -> Result<Vec<Value>, ValueCollectionHalt> {
    admit_occurrences(
        exec.bounds(),
        u64::try_from(state.sources.len()).unwrap_or(u64::MAX),
    )?;
    state
        .sources
        .iter()
        .map(|position| {
            state
                .source
                .elements()
                .get(*position)
                .ok_or(ValueCollectionHalt::Fault(
                    "iteration-source-position-invalid",
                ))?
                .checked_copy(exec.bounds(), exec.builder())
                .map_err(ValueCollectionHalt::from)
        })
        .collect()
}

/// The result of the iteration once every element is visited.
///
/// # Errors
/// The kernel's stop, or a fault for a node of the wrong type.
pub(super) fn iteration_finish(
    state: Iteration,
    spec: &Spec<'_>,
    keep: bool,
    exec: &Exec<'_>,
) -> Result<Finished, ValueCollectionHalt> {
    let (bounds, storage) = (exec.bounds(), exec.builder());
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
                let results = if visit == Visit::Map {
                    state.results
                } else {
                    kept_elements(&state, exec)?
                };
                let kept = if keep {
                    Some(copy_values(&results, exec)?)
                } else {
                    None
                };
                let value = if visit == Visit::Map {
                    into_stop(form(result_type, results, bounds, storage))?
                } else {
                    into_stop(form_grouped(result_type, results, bounds, storage))?
                };
                Finished {
                    value,
                    produced: kept.map(|kept| (state.sources, kept)),
                }
            }
            Visit::Forall => plain(Value::Boolean(true)),
            Visit::Exists => plain(Value::Boolean(false)),
            Visit::Sum => {
                // Every non-empty total was decided as a running total;
                // only the empty sum's seed `0` is still undecided
                // (FR-145).
                let total = match state.accumulator {
                    None => {
                        let zero = exact_zero(spec.value_type, exec)?
                            .ok_or(ValueCollectionHalt::Fault("sum-family-invalid"))?;
                        if !spec.value_type.admits(&zero, bounds, storage)? {
                            return Err(undefined(Undefined::SumOutOfDomain).into());
                        }
                        zero
                    }
                    Some(total) => total,
                };
                plain(total)
            }
            Visit::Only => plain(
                state
                    .results
                    .into_iter()
                    .next()
                    .ok_or(ValueCollectionHalt::Fault("only-element-missing"))?,
            ),
            Visit::Count => {
                let count =
                    Value::Integer(Integer::from(state.count).checked_copy(bounds, storage)?);
                if let ValueType::Int(domain) = spec.value_type {
                    if !spec.value_type.admits(&count, bounds, storage)? {
                        return Err(refused(Refusal::IntegerOutOfDomain {
                            target: filament_exact::StorageBox::admitted(
                                domain.checked_copy(bounds, storage)?,
                                bounds,
                                storage,
                            )?,
                        })
                        .into());
                    }
                }
                plain(count)
            }
        }),
        Shape::Fold => {
            let accumulator = state
                .accumulator
                .ok_or(ValueCollectionHalt::Fault("fold-accumulator-missing"))?;
            Ok(plain(accumulator))
        }
    }
}

/// A sequence over `low .. high`.
pub(super) fn sequence_new(low: Integer, high: Integer) -> Sequence {
    Sequence {
        next: low,
        high,
        awaiting: false,
        results: Vec::new(),
    }
}

/// Absorb the awaited result, if any, then yield the next integer to
/// bind, or `None` when the sequence is done (empty when `high < low`).
/// The results held, with the element about to be visited, are admitted
/// against the occurrence bound, which also observes cancellation.
///
/// # Errors
/// The kernel's stop.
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
    let (bounds, storage) = (exec.bounds(), exec.builder());
    admit_occurrences(
        bounds,
        u64::try_from(state.results.len())
            .unwrap_or(u64::MAX)
            .saturating_add(1),
    )?;
    let bound = state.next.checked_copy(bounds, storage)?;
    state.next = into_stop(evaluate_integer_arithmetic(
        IntegerArithmetic::Add(&state.next, &Integer::one()),
        None,
        bounds,
        storage,
    ))?;
    state.awaiting = true;
    Ok(Some(bound))
}

/// The collection of the results.
///
/// # Errors
/// The kernel's stop, or a fault for a node of the wrong type.
pub(super) fn sequence_finish(
    state: Sequence,
    value_type: &ValueType,
    exec: &Exec<'_>,
) -> Result<Value, ValueCollectionHalt> {
    let ValueType::Collection(result_type) = value_type else {
        return Err(ValueCollectionHalt::Fault("seq-collection-result-expected"));
    };
    Ok(into_stop(form(
        result_type,
        state.results,
        exec.bounds(),
        exec.builder(),
    ))?)
}
