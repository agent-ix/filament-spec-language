// SPDX-License-Identifier: AGPL-3.0-or-later
//! The collection operations the S6a evaluator and `fsl-jit` share: the
//! per-element charges, `size`, `contains`, `flatten`, the conversion between
//! collection kinds, the one-binder queries and folds, `seq`, and the exact
//! running sum.
//!
//! The evaluator drives the iteration from its explicit task stack and the
//! JIT from generated code, but both advance the same state with the same
//! functions, so the charges, the early exits and the stops come from one
//! body of code. A host decides only where each element is evaluated: it
//! calls [`Iteration::absorb`] with the previous body result and
//! [`Iteration::next`] for the next element, and binds the element itself.

use filament_checked::node::Visit;
use filament_exact::{
    compare_keys, evaluate_decimal, evaluate_integer_arithmetic, evaluate_rational_arithmetic,
    form, form_grouped, member_equal, Charge, ChargePoint, CollectionKind, CollectionType,
    CollectionValue, Decimal, DecimalOperation, Integer, IntegerArithmetic, IntegerInterval,
    LimitKind, Meter, Rational, RationalArithmetic, Refusal, Undefined, Value, ValueArc, ValueType,
};
use filament_semantic_value::incomplete::UnavailableObservation;
use filament_semantic_value::stop::{outcome_into_stop, Stop};
use ix_trace_rs::implements;
use std::cmp::Ordering;

/// Why a collection operation did not produce a value.
#[derive(Debug)]
pub enum Halt {
    /// The kernel's own stop.
    Stop(Stop),
    /// The first summand of a `sum` is outside the total type: an
    /// `Undefined(SumOutOfDomain)` the host locates at the summand's body.
    SumSeedOutOfDomain,
    /// An `only` whose source does not hold exactly one element (FR-139).
    OnlyNotOne {
        /// How many elements the source holds.
        found: u64,
    },
    /// FSpec FR-145 "Unavailable occurrences": the operation met a sequence
    /// occurrence the caller supplied as unavailable, so its result is
    /// incomplete at that index.
    Unavailable(UnavailableObservation),
    /// A broken invariant, by identifier.
    Fault(&'static str),
}

impl From<Stop> for Halt {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

/// A visit: one `collection.visit` work unit.
///
/// # Errors
/// The meter's denial.
pub fn charge_visit(meter: &mut Meter) -> Result<(), Stop> {
    Ok(meter.charge(Charge::new(ChargePoint::CollectionVisit))?)
}

/// One `collection.element` before a literal element.
///
/// # Errors
/// The meter's denial.
pub fn charge_element(meter: &mut Meter) -> Result<(), Stop> {
    Ok(meter.charge(Charge::new(ChargePoint::CollectionElement))?)
}

/// A scalar retain: `collection.result-retain` with one result unit.
///
/// # Errors
/// The meter's denial.
pub fn retain_scalar(value: Value, meter: &mut Meter) -> Result<Value, Stop> {
    meter.charge(Charge::new(ChargePoint::CollectionResultRetain).results(1))?;
    Ok(value)
}

/// An accumulator retain: `collection.result-retain` with `occ(result)` value
/// occurrences and result units.
///
/// # Errors
/// The meter's denial.
pub fn retain_accumulator(value: Value, meter: &mut Meter) -> Result<Value, Stop> {
    let occ = value.occ();
    meter.charge(
        Charge::new(ChargePoint::CollectionResultRetain)
            .exact_size(LimitKind::ValueOccurrences, occ.clone())
            .exact_results(occ),
    )?;
    Ok(value)
}

/// `size(collection)`.
///
/// # Errors
/// The meter's denial.
pub fn size(collection: &CollectionValue, meter: &mut Meter) -> Result<Value, Stop> {
    retain_scalar(
        Value::Integer(Integer::from(collection.elements().len())),
        meter,
    )
}

/// `contains(collection, item)`: a bag compares its distinct members only.
///
/// A member that is the unavailable occurrence is met in order, before any
/// comparison: the scan stops incomplete there unless an earlier member
/// matched (FSpec FR-145-AC-13).
///
/// # Errors
/// The kernel's stop, or [`Halt::Unavailable`].
#[implements("FSpec-FR-145-AC-13")]
pub fn contains(
    item: &Value,
    collection: &CollectionValue,
    meter: &mut Meter,
) -> Result<Value, Halt> {
    let bag = collection.collection_type().kind() == CollectionKind::Bag;
    let mut found = false;
    let mut previous: Option<&Value> = None;
    for (index, member) in collection.elements().iter().enumerate() {
        meet_unavailable(member, index)?;
        let repeated = bag
            && previous
                .is_some_and(|previous| compare_keys(previous, member) == Some(Ordering::Equal));
        previous = Some(member);
        if repeated {
            continue;
        }
        if outcome_into_stop(member_equal(item, member, meter))? {
            found = true;
            break;
        }
    }
    Ok(retain_scalar(Value::Boolean(found), meter)?)
}

/// The one place an unavailable occurrence is met: `element` at `index` is
/// the marker the caller supplied for an occurrence it could not observe, so
/// the operation is incomplete there (FSpec FR-145-AC-14).
///
/// # Errors
/// [`Halt::Unavailable`] when `element` is the marker.
#[implements("FSpec-FR-145-AC-14")]
pub fn meet_unavailable(element: &Value, index: usize) -> Result<(), Halt> {
    if matches!(element, Value::UnavailableSequenceOccurrence) {
        Err(Halt::Unavailable(UnavailableObservation::new(index)))
    } else {
        Ok(())
    }
}

/// Whether a sequence holds an unavailable occurrence at its top level.
#[must_use]
pub fn holds_unavailable(collection: &CollectionValue) -> bool {
    collection
        .elements()
        .iter()
        .any(|element| matches!(element, Value::UnavailableSequenceOccurrence))
}

/// Equality of two sequences, at least one holding an unavailable occurrence
/// (FSpec FR-144-AC-30): unequal counts are a completed `false`; otherwise the
/// pairs are met in order, and the first unavailable occurrence on either side
/// is incomplete unless an earlier pair already differs.
///
/// # Errors
/// The kernel's stop, or [`Halt::Unavailable`].
#[implements("FSpec-FR-144-AC-30")]
pub fn sequence_equality<F>(
    left: &CollectionValue,
    right: &CollectionValue,
    meter: &mut Meter,
    mut equal: F,
) -> Result<bool, Halt>
where
    F: FnMut(&Value, &Value, &mut Meter) -> Result<bool, Stop>,
{
    if left.elements().len() != right.elements().len() {
        return Ok(false);
    }
    for (index, (l, r)) in left.elements().iter().zip(right.elements()).enumerate() {
        meet_unavailable(l, index)?;
        meet_unavailable(r, index)?;
        if !equal(l, r, meter).map_err(Halt::Stop)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `flatten(outer)` into the collection type `result_type`.
///
/// # Errors
/// The kernel's stop, or a fault for a result that is no collection type or
/// an element that is no collection.
#[implements("FSpec-FR-145-AC-14")]
pub fn flatten(
    result_type: &ValueType,
    outer: &CollectionValue,
    meter: &mut Meter,
) -> Result<Value, Halt> {
    let ValueType::Collection(result_type) = result_type else {
        return Err(Halt::Fault("flatten-collection-result-expected"));
    };
    let mut produced = Vec::new();
    for (outer_index, inner) in outer.elements().iter().enumerate() {
        charge_visit(meter)?;
        meet_unavailable(inner, outer_index)?;
        let Value::Collection(inner) = inner else {
            return Err(Halt::Fault("flatten-inner-collection-expected"));
        };
        for (inner_index, element) in inner.elements().iter().enumerate() {
            charge_visit(meter)?;
            meet_unavailable(element, inner_index)?;
            produced.push(element.clone());
        }
    }
    Ok(outcome_into_stop(form(result_type, produced, meter))?)
}

/// The conversion of `source` to the collection type `target`: the value and,
/// when `keep` is set, the elements the conversion kept.
///
/// # Errors
/// The kernel's stop.
#[implements("FSpec-FR-145-AC-14")]
pub fn convert(
    target: &CollectionType,
    source: &CollectionValue,
    keep: bool,
    meter: &mut Meter,
) -> Result<(Value, Option<Vec<Value>>), Halt> {
    let source_kind = source.collection_type().kind();
    let distinct = source_kind == CollectionKind::Bag && target.kind().is_unique();
    let mut produced: Vec<Value> = Vec::with_capacity(source.elements().len());
    for (index, element) in source.elements().iter().enumerate() {
        let repeated = distinct
            && produced
                .last()
                .is_some_and(|previous| compare_keys(previous, element) == Some(Ordering::Equal));
        if repeated {
            continue;
        }
        charge_visit(meter)?;
        meet_unavailable(element, index)?;
        produced.push(element.clone());
    }
    // Only a traced run reads the kept elements again.
    let kept = keep.then(|| produced.clone());
    let value =
        if source_kind == CollectionKind::Sequence && target.kind() != CollectionKind::Sequence {
            outcome_into_stop(form(target, produced, meter))?
        } else {
            outcome_into_stop(form_grouped(target, produced, meter))?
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
pub fn is_exact_sum(value_type: &ValueType) -> bool {
    matches!(
        value_type,
        ValueType::Integer | ValueType::Int(_) | ValueType::Rational(_) | ValueType::Decimal(_)
    )
}

/// The empty sum of an exact numeric family: its additive zero (FR-145).
#[must_use]
pub fn exact_zero(value_type: &ValueType) -> Option<Value> {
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
pub fn sum_exact(
    value_type: &ValueType,
    total: Option<Value>,
    summand: Value,
    meter: &mut Meter,
) -> Option<Result<(Value, Option<filament_exact::DecimalLoss>), Halt>> {
    if !is_exact_sum(value_type) {
        return None;
    }
    let out_of_domain = || Halt::Stop(Stop::Undefined(Undefined::SumOutOfDomain));
    let Some(total) = total else {
        return Some(if value_type.admits(&summand) {
            Ok((summand, None))
        } else {
            Err(Halt::SumSeedOutOfDomain)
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
            meter,
        )) {
            Err(Stop::Refused(Refusal::IntegerOutOfDomain { .. })) => Err(out_of_domain()),
            Err(stop) => Err(stop.into()),
            Ok(sum) => Ok((Value::Integer(sum), None)),
        },
        (ValueType::Rational(domain), Value::Rational(total), Value::Rational(summand)) => {
            match outcome_into_stop(evaluate_rational_arithmetic(
                RationalArithmetic::Add(&total, &summand),
                Some(domain),
                meter,
            )) {
                Err(Stop::Refused(Refusal::RationalOutOfDomain { .. })) => Err(out_of_domain()),
                Err(stop) => Err(stop.into()),
                Ok(sum) => Ok((Value::Rational(sum), None)),
            }
        }
        (ValueType::Decimal(target), Value::Decimal(total), Value::Decimal(summand)) => {
            match outcome_into_stop(evaluate_decimal(
                DecimalOperation::Add(&total, &summand),
                target,
                meter,
            )) {
                Err(Stop::Refused(Refusal::DecimalOutOfDomain { .. })) => Err(out_of_domain()),
                Err(stop) => Err(stop.into()),
                Ok(result) => Ok((
                    Value::Decimal(result.value().clone()),
                    result.loss().cloned(),
                )),
            }
        }
        _ => Err(Halt::Fault("sum-accumulator-value-invalid")),
    })
}

/// The kind of one-binder iteration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Shape {
    /// A query: `map`, `filter`, `forall`, `exists`, `count`, `sum` or `only`.
    Query(Visit),
    /// A fold, or a reduce when it has no identity.
    Fold,
}

/// What an iteration is over, from the checked node.
#[derive(Clone, Copy, Debug)]
pub struct Spec<'t> {
    /// The query or fold.
    shape: Shape,
    /// The node's value type.
    value_type: &'t ValueType,
    /// An `only` over a `where` filter: the one object that passed the filter
    /// was already visited (FR-139), so no visit is charged.
    only_over_filter: bool,
}

impl<'t> Spec<'t> {
    /// The spec of an iteration of `shape` whose node has `value_type`.
    /// `source_is_filter` says the source operand is a `where` filter: an
    /// `only` over it already visited the one object that passed the filter
    /// (FR-139), so it charges no visit of its own.
    #[must_use]
    pub fn new(shape: Shape, value_type: &'t ValueType, source_is_filter: bool) -> Self {
        Self {
            shape,
            value_type,
            only_over_filter: shape == Shape::Query(Visit::Only) && source_is_filter,
        }
    }

    /// The query or fold.
    #[must_use]
    pub fn shape(&self) -> Shape {
        self.shape
    }

    /// The node's value type.
    #[must_use]
    pub fn value_type(&self) -> &'t ValueType {
        self.value_type
    }
}

/// The state of a one-binder iteration in progress.
#[derive(Debug)]
pub struct Iteration {
    /// The collection iterated.
    pub(crate) source: ValueArc<CollectionValue>,
    /// The position of the next element.
    pub(crate) next: usize,
    /// Whether an element's body result is awaited.
    pub(crate) awaiting: bool,
    /// The kept results (`map`, `filter`, `only`).
    pub(crate) results: Vec<Value>,
    /// For a `map` or `filter`, the source position of each of `results`.
    pub(crate) sources: Vec<usize>,
    /// The running total or accumulator.
    pub(crate) accumulator: Option<Value>,
    /// The count of admitted occurrences.
    pub(crate) count: Integer,
}

/// What an absorbed body result leaves to do.
#[derive(Debug)]
pub enum Absorbed {
    /// Go on to the next element, having absorbed the result.
    Continue,
    /// A `forall` or `exists` is decided: it stops with `found`.
    Exit {
        /// The decided value.
        found: bool,
    },
}

/// What follows the elements visited so far.
#[derive(Debug)]
pub enum Flow {
    /// Evaluate the body on this element.
    Visit {
        /// The element.
        element: Value,
        /// Its source position.
        position: usize,
    },
    /// Every element is visited: [`Iteration::finish`] gives the result.
    Exhausted,
}

/// A finished query or fold.
#[derive(Debug)]
pub struct Finished {
    /// The result.
    pub value: Value,
    /// For a `map` or `filter` finished with `keep` set, the source position
    /// and value of each result.
    pub produced: Option<(Vec<usize>, Vec<Value>)>,
}

impl Iteration {
    /// The running total or accumulator.
    #[must_use]
    pub fn accumulator(&self) -> Option<&Value> {
        self.accumulator.as_ref()
    }

    /// Start `spec` over `source`: an `only` checks its source holds one
    /// element, and a reduce takes the first element as its accumulator,
    /// charging its visit.
    ///
    /// # Errors
    /// [`Halt::OnlyNotOne`], the undefined empty reduction, or the meter's
    /// denial.
    #[implements("FSpec-FR-145-AC-15")]
    pub fn start(
        spec: &Spec<'_>,
        source: ValueArc<CollectionValue>,
        identity: Option<Value>,
        reduce: bool,
        meter: &mut Meter,
    ) -> Result<Self, Halt> {
        if spec.shape == Shape::Query(Visit::Only) {
            // FR-139: `only` evaluates the body for the sole element of
            // the source after filtering. Other cardinalities are undefined.
            let found = u64::try_from(source.elements().len()).unwrap_or(u64::MAX);
            if found != 1 {
                return Err(Halt::OnlyNotOne { found });
            }
        }
        let mut iteration = Self {
            source,
            next: 0,
            awaiting: false,
            results: Vec::new(),
            sources: Vec::new(),
            accumulator: identity,
            count: Integer::zero(),
        };
        if reduce {
            let first = iteration
                .source
                .elements()
                .first()
                .cloned()
                .ok_or(Stop::Undefined(Undefined::EmptyReduction))?;
            charge_visit(meter)?;
            meet_unavailable(&first, 0)?;
            iteration.accumulator = Some(first);
            iteration.next = 1;
        }
        Ok(iteration)
    }

    /// Absorb the result of the body on the element visited last.
    ///
    /// # Errors
    /// A fault for a result of the wrong kind.
    pub fn absorb<E: From<Halt>>(
        &mut self,
        spec: &Spec<'_>,
        result: Value,
        add: impl FnOnce(Option<Value>, Value) -> Result<Value, E>,
    ) -> Result<Absorbed, E> {
        self.awaiting = false;
        let element = self
            .next
            .checked_sub(1)
            .and_then(|index| self.source.elements().get(index))
            .cloned()
            .ok_or(Halt::Fault("iteration-source-position-invalid"))?;
        match spec.shape {
            Shape::Query(visit) => match (visit, result) {
                (Visit::Map, value) => {
                    self.results.push(value);
                    self.sources.push(self.next - 1);
                    Ok(Absorbed::Continue)
                }
                (Visit::Filter, Value::Boolean(kept)) => {
                    if kept {
                        self.results.push(element);
                        self.sources.push(self.next - 1);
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
                    let total = add(self.accumulator.take(), summand)?;
                    self.accumulator = Some(total);
                    Ok(Absorbed::Continue)
                }
                (Visit::Count, Value::Boolean(holds)) => {
                    if holds {
                        self.count = self.count.add(&Integer::one());
                    }
                    Ok(Absorbed::Continue)
                }
                (Visit::Only, value) => {
                    self.results.push(value);
                    Ok(Absorbed::Continue)
                }
                _ => Err(Halt::Fault("query-body-value-invalid").into()),
            },
            Shape::Fold => {
                self.accumulator = Some(result);
                Ok(Absorbed::Continue)
            }
        }
    }

    /// The next element to visit, having charged its visit, or that none is
    /// left.
    ///
    /// # Errors
    /// The meter's denial.
    #[implements("FSpec-FR-145-AC-15")]
    pub fn next(&mut self, spec: &Spec<'_>, meter: &mut Meter) -> Result<Flow, Halt> {
        let Some(element) = self.source.elements().get(self.next).cloned() else {
            return Ok(Flow::Exhausted);
        };
        if !spec.only_over_filter {
            charge_visit(meter)?;
        }
        // FSpec FR-145-AC-15: the unavailable occurrence's visit is charged
        // and nothing after it: no body and no retain.
        meet_unavailable(&element, self.next)?;
        self.next = self.next.saturating_add(1);
        self.awaiting = true;
        Ok(Flow::Visit {
            element,
            position: self.next.saturating_sub(1),
        })
    }

    /// The result of the iteration once every element is visited.
    ///
    /// # Errors
    /// The kernel's stop, or a fault for a node of the wrong type.
    pub fn finish(self, spec: &Spec<'_>, keep: bool, meter: &mut Meter) -> Result<Finished, Halt> {
        let plain = |value| Finished {
            value,
            produced: None,
        };
        match spec.shape {
            Shape::Query(visit) => Ok(match visit {
                Visit::Map | Visit::Filter => {
                    let ValueType::Collection(result_type) = spec.value_type else {
                        return Err(Halt::Fault("query-collection-result-expected"));
                    };
                    let produced = keep.then(|| (self.sources, self.results.clone()));
                    let value = if visit == Visit::Map {
                        outcome_into_stop(form(result_type, self.results, meter))?
                    } else {
                        outcome_into_stop(form_grouped(result_type, self.results, meter))?
                    };
                    Finished { value, produced }
                }
                Visit::Forall => plain(retain_scalar(Value::Boolean(true), meter)?),
                Visit::Exists => plain(retain_scalar(Value::Boolean(false), meter)?),
                Visit::Sum => {
                    // Every non-empty total was decided as a running total;
                    // only the empty sum's seed `0` is still undecided
                    // (FR-145).
                    let total = match self.accumulator {
                        None => {
                            let zero = exact_zero(spec.value_type)
                                .ok_or(Halt::Fault("sum-family-invalid"))?;
                            if !spec.value_type.admits(&zero) {
                                return Err(Stop::Undefined(Undefined::SumOutOfDomain).into());
                            }
                            zero
                        }
                        Some(total) => total,
                    };
                    plain(retain_scalar(total, meter)?)
                }
                Visit::Only => plain(
                    self.results
                        .into_iter()
                        .next()
                        .ok_or(Halt::Fault("only-element-missing"))?,
                ),
                Visit::Count => {
                    if let ValueType::Int(domain) = spec.value_type {
                        if !domain.contains(&self.count) {
                            return Err(Stop::Refused(Refusal::IntegerOutOfDomain {
                                target: Box::new(domain.clone()),
                            })
                            .into());
                        }
                    }
                    plain(retain_scalar(Value::Integer(self.count), meter)?)
                }
            }),
            Shape::Fold => {
                let accumulator = self
                    .accumulator
                    .ok_or(Halt::Fault("fold-accumulator-missing"))?;
                Ok(plain(retain_accumulator(accumulator, meter)?))
            }
        }
    }
}

/// A `seq(i in low .. high: e)` in progress (FR-139).
#[derive(Debug)]
pub(crate) struct Sequence {
    /// The integer the next element binds.
    pub(crate) next: Integer,
    /// The last integer.
    pub(crate) high: Integer,
    /// Whether an element's body result is awaited.
    pub(crate) awaiting: bool,
    /// The results so far.
    pub(crate) results: Vec<Value>,
}

impl Sequence {
    /// A sequence over `low .. high`.
    #[must_use]
    pub(crate) fn new(low: Integer, high: Integer) -> Self {
        Self {
            next: low,
            high,
            awaiting: false,
            results: Vec::new(),
        }
    }

    /// Absorb the awaited result, if any, then yield the next integer to
    /// bind, having charged its visit, or `None` when the sequence is done
    /// (empty when `high < low`).
    ///
    /// # Errors
    /// The meter's denial.
    pub(crate) fn step(
        &mut self,
        result: Option<Value>,
        meter: &mut Meter,
    ) -> Result<Option<Integer>, Stop> {
        if self.awaiting {
            self.awaiting = false;
            if let Some(element) = result {
                self.results.push(element);
            }
        }
        if self.next > self.high {
            return Ok(None);
        }
        charge_visit(meter)?;
        let bound = self.next.clone();
        self.next = self.next.add(&Integer::one());
        self.awaiting = true;
        Ok(Some(bound))
    }

    /// The collection of the results.
    ///
    /// # Errors
    /// The kernel's stop, or a fault for a node of the wrong type.
    pub(crate) fn finish(self, value_type: &ValueType, meter: &mut Meter) -> Result<Value, Halt> {
        let ValueType::Collection(result_type) = value_type else {
            return Err(Halt::Fault("seq-collection-result-expected"));
        };
        Ok(outcome_into_stop(form(result_type, self.results, meter))?)
    }
}
