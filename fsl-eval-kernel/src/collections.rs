// SPDX-License-Identifier: AGPL-3.0-or-later
//! The source-free collection operations shared by checked evaluation.
//!
//! The host evaluates and binds each requested element. It advances the same
//! state with [`Iteration::absorb`] and [`Iteration::next`], preserving visit
//! order, short-circuit results, and the kernel's typed stops.

use ix_trace_rs::implements;
use std::cmp::Ordering;

pub use filament_checked::node::Visit;
use filament_exact::{
    compare_keys, evaluate_decimal, evaluate_integer_arithmetic, evaluate_rational_arithmetic,
    form, form_grouped, member_equal, Bounds, CollectionKind, CollectionType, CollectionValue,
    Decimal, DecimalOperation, Integer, IntegerArithmetic, IntegerInterval, MapValue, Needed,
    PhysicalStop, Rational, RationalArithmetic, Refusal, SemanticStop, Stop, StorageBudget,
    Undefined, Value, ValueArc, ValueType,
};

use crate::value_stop::{admit_occurrences, into_stop, refused, undefined};

mod sum;
pub use sum::{is_scalar_sum, sum_step};

/// The original value bounds and builder owner for a collection operation.
pub trait Scope {
    /// The caller's value bounds and cancellation handle.
    fn bounds(&self) -> &Bounds;

    /// The caller's live storage budget for building values.
    fn builder(&self) -> &StorageBudget;
}

impl Scope for (&Bounds, &StorageBudget) {
    fn bounds(&self) -> &Bounds {
        self.0
    }

    fn builder(&self) -> &StorageBudget {
        self.1
    }
}

impl<S: Scope + ?Sized> Scope for &mut S {
    fn bounds(&self) -> &Bounds {
        (**self).bounds()
    }

    fn builder(&self) -> &StorageBudget {
        (**self).builder()
    }
}

/// Why a collection operation did not produce a value.
#[derive(Debug)]
pub enum ValueCollectionHalt {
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
    /// A broken invariant, by identifier.
    Fault(&'static str),
}

impl From<Stop> for ValueCollectionHalt {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

/// Form a collection literal from its evaluated, caller-typed occurrences.
///
/// # Errors
/// The original occurrence bound or Exact construction stop.
pub fn literal(
    collection_type: &CollectionType,
    occurrences: Vec<Value>,
    ctx: &impl Scope,
) -> Result<Value, Stop> {
    admit_occurrences(
        ctx.bounds(),
        u64::try_from(occurrences.len()).unwrap_or(u64::MAX),
    )?;
    into_stop(form(
        collection_type,
        occurrences,
        ctx.bounds(),
        ctx.builder(),
    ))
}

/// `size(collection)`.
///
/// # Errors
/// The kernel's stop.
pub fn size(collection: &CollectionValue, ctx: &impl Scope) -> Result<Value, Stop> {
    Ok(Value::Integer(
        Integer::from(collection.elements().len()).checked_copy(ctx.bounds(), ctx.builder())?,
    ))
}

/// The number of entries in an admitted map.
#[implements("FSpec-FR-144-AC-33")]
pub fn map_size(map: &MapValue) -> Integer {
    Integer::from(map.entries().len())
}

/// FSpec FR-144 canonical key order under the caller's bounds.
/// Float keys use their membership identity's IEEE total order.
///
/// # Errors
/// The kernel stop of the bounded key comparison.
pub fn compare_map_keys(
    left: &Value,
    right: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Ordering>, Stop> {
    match (left, right) {
        (Value::Float(left), Value::Float(right)) => {
            Ok(Some(left.total_order_key().cmp(&right.total_order_key())))
        }
        _ => compare_keys(left, right, bounds, storage),
    }
}

/// The value held by the first matching canonical map key.
///
/// # Errors
/// The kernel stop of a bounded key comparison.
#[implements("FSpec-FR-144-AC-33")]
pub fn map_entry<'m>(
    map: &'m MapValue,
    key: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<&'m Value>, Stop> {
    for (held, value) in map.entries() {
        if compare_map_keys(held, key, bounds, storage)? == Some(Ordering::Equal) {
            return Ok(Some(value));
        }
    }
    Ok(None)
}

/// `contains(map, key)` probes only the map's keys.
///
/// # Errors
/// The kernel's stop before lookup or during a bounded key comparison.
#[implements("FSpec-FR-144-AC-33")]
pub fn map_contains(
    map: &MapValue,
    key: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    bounds.poll()?;
    Ok(map_entry(map, key, bounds, storage)?.is_some())
}

/// `contains(collection, item)`: a bag compares its distinct members only.
///
/// # Errors
/// The kernel's stop.
pub fn contains(
    item: &Value,
    collection: &CollectionValue,
    ctx: &impl Scope,
) -> Result<Value, Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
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
fn copy_values(values: &[Value], ctx: &impl Scope) -> Result<Vec<Value>, Stop> {
    admit_occurrences(
        ctx.bounds(),
        u64::try_from(values.len()).unwrap_or(u64::MAX),
    )?;
    values
        .iter()
        .map(|value| value.checked_copy(ctx.bounds(), ctx.builder()))
        .collect()
}

/// `flatten(outer)` into the collection type `result_type`.
///
/// # Errors
/// The kernel's stop, or a fault for a result that is no collection type or
/// an element that is no collection.
pub fn flatten(
    result_type: &ValueType,
    outer: &CollectionValue,
    ctx: &impl Scope,
) -> Result<Value, ValueCollectionHalt> {
    let ValueType::Collection(result_type) = result_type else {
        return Err(ValueCollectionHalt::Fault(
            "flatten-collection-result-expected",
        ));
    };
    let mut produced = Vec::new();
    let mut scratch = ctx.builder().reserve(0)?;
    let mut total = 0_u64;
    for inner in outer.elements() {
        let Value::Collection(inner) = inner else {
            return Err(ValueCollectionHalt::Fault(
                "flatten-inner-collection-expected",
            ));
        };
        total = total.saturating_add(u64::try_from(inner.elements().len()).unwrap_or(u64::MAX));
        admit_occurrences(ctx.bounds(), total)?;
        let unavailable = || {
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            })
        };
        let required = usize::try_from(total).map_err(|_| unavailable())?;
        if required > produced.capacity() {
            let capacity = required.max(produced.capacity().saturating_mul(2));
            let requested = capacity
                .checked_mul(std::mem::size_of::<Value>())
                .ok_or_else(unavailable)?;
            let replacement = ctx
                .builder()
                .reserve(u64::try_from(requested).map_err(|_| unavailable())?)?;
            produced
                .try_reserve_exact(capacity - produced.len())
                .map_err(|_| {
                    Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: requested,
                    })
                })?;
            scratch = replacement;
        }
        for element in inner.elements() {
            produced.push(element.checked_copy(ctx.bounds(), ctx.builder())?);
        }
    }
    // Exact takes custody and charges this buffer's capacity in `form`.
    drop(scratch);
    Ok(into_stop(form(
        result_type,
        produced,
        ctx.bounds(),
        ctx.builder(),
    ))?)
}

/// The conversion of `source` to the collection type `target`: the value and,
/// when `keep` is set, the elements the conversion kept.
///
/// # Errors
/// The kernel's stop.
pub fn convert(
    target: &CollectionType,
    source: &CollectionValue,
    keep: bool,
    ctx: &impl Scope,
) -> Result<(Value, Option<Vec<Value>>), Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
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
        Some(copy_values(&produced, ctx)?)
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
pub fn is_exact_sum(value_type: &ValueType) -> bool {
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
pub fn exact_zero(value_type: &ValueType, ctx: &impl Scope) -> Result<Option<Value>, Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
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
pub fn sum_exact(
    value_type: &ValueType,
    total: Option<Value>,
    summand: Value,
    ctx: &impl Scope,
) -> Option<Result<(Value, Option<filament_exact::DecimalLoss>), ValueCollectionHalt>> {
    if !is_exact_sum(value_type) {
        return None;
    }
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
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
    pub shape: Shape,
    /// The node's value type.
    pub value_type: &'t ValueType,
}

impl<'t> Spec<'t> {
    /// The spec of an iteration of `shape` whose node has `value_type`.
    #[must_use]
    pub fn new(shape: Shape, value_type: &'t ValueType) -> Self {
        Self { shape, value_type }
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
    pub source: ValueArc<CollectionValue>,
    /// The position of the next element.
    pub next: usize,
    /// Whether an element's body result is awaited.
    pub awaiting: bool,
    /// The kept body results of a `map` and an `only`.
    pub results: Vec<Value>,
    /// For a `map` or `filter`, the source position of each kept result. A
    /// `filter` keeps the positions alone and copies its elements once, when
    /// the result is formed.
    pub sources: Vec<usize>,
    /// The running total or accumulator.
    pub accumulator: Option<Value>,
    /// The count of admitted occurrences.
    pub count: u64,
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
    /// The iteration reached an unavailable occurrence before evaluating its body.
    Unavailable {
        /// The zero-based position in the iterated collection.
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
    /// element, and a reduce takes the first element as its accumulator.
    ///
    /// # Errors
    /// [`ValueCollectionHalt::OnlyNotOne`], the undefined empty reduction, or
    /// the kernel's stop.
    #[implements("FR-139-AC-4")]
    pub fn start(
        spec: &Spec<'_>,
        source: ValueArc<CollectionValue>,
        identity: Option<Value>,
        reduce: bool,
        ctx: &impl Scope,
    ) -> Result<Self, ValueCollectionHalt> {
        if spec.shape == Shape::Query(Visit::Only) {
            // FR-139: `only` evaluates the body for the sole element of
            // the source after filtering. Other cardinalities are undefined.
            let found = u64::try_from(source.elements().len()).unwrap_or(u64::MAX);
            if found != 1 {
                return Err(ValueCollectionHalt::OnlyNotOne { found });
            }
        }
        let mut iteration = Self {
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
            // Report an unavailable seed through the same next occurrence
            // as every other reached marker.
            if !matches!(first, Value::UnavailableSequenceOccurrence) {
                let first = first.checked_copy(ctx.bounds(), ctx.builder())?;
                iteration.accumulator = Some(first);
                iteration.next = 1;
            }
        }
        Ok(iteration)
    }

    /// Absorb the result of the body on the element visited last.
    ///
    /// # Errors
    /// A fault for a result of the wrong kind.
    pub fn absorb<E: From<ValueCollectionHalt>>(
        &mut self,
        spec: &Spec<'_>,
        result: Value,
        add: impl FnOnce(Option<Value>, Value) -> Result<Value, E>,
    ) -> Result<Absorbed, E> {
        self.awaiting = false;
        let position = self
            .next
            .checked_sub(1)
            .filter(|index| *index < self.source.elements().len())
            .ok_or(ValueCollectionHalt::Fault(
                "iteration-source-position-invalid",
            ))?;
        match spec.shape {
            Shape::Query(visit) => match (visit, result) {
                (Visit::Map, value) => {
                    self.results.push(value);
                    self.sources.push(position);
                    Ok(Absorbed::Continue)
                }
                (Visit::Filter, Value::Boolean(kept)) => {
                    if kept {
                        self.sources.push(position);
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
                        self.count = self.count.saturating_add(1);
                    }
                    Ok(Absorbed::Continue)
                }
                (Visit::Only, value) => {
                    self.results.push(value);
                    Ok(Absorbed::Continue)
                }
                _ => Err(ValueCollectionHalt::Fault("query-body-value-invalid").into()),
            },
            Shape::Fold => {
                self.accumulator = Some(result);
                Ok(Absorbed::Continue)
            }
        }
    }

    /// The next element to visit, or that none is left. Cancellation is
    /// observed before each element.
    ///
    /// # Errors
    /// The kernel's stop.
    #[implements("FSpec-FR-145-AC-14")]
    pub fn next(&mut self, ctx: &impl Scope) -> Result<Flow, ValueCollectionHalt> {
        let Some(element) = self.source.elements().get(self.next) else {
            return Ok(Flow::Exhausted);
        };
        ctx.bounds().poll()?;
        if matches!(element, Value::UnavailableSequenceOccurrence) {
            return Ok(Flow::Unavailable {
                position: self.next,
            });
        }
        let element = element.checked_copy(ctx.bounds(), ctx.builder())?;
        self.next = self.next.saturating_add(1);
        self.awaiting = true;
        Ok(Flow::Visit {
            element,
            position: self.next.saturating_sub(1),
        })
    }

    /// The elements of the source at the kept `positions`, copied once.
    fn kept_elements(&self, ctx: &impl Scope) -> Result<Vec<Value>, ValueCollectionHalt> {
        admit_occurrences(
            ctx.bounds(),
            u64::try_from(self.sources.len()).unwrap_or(u64::MAX),
        )?;
        self.sources
            .iter()
            .map(|position| {
                self.source
                    .elements()
                    .get(*position)
                    .ok_or(ValueCollectionHalt::Fault(
                        "iteration-source-position-invalid",
                    ))?
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(ValueCollectionHalt::from)
            })
            .collect()
    }

    /// The result of the iteration once every element is visited.
    ///
    /// # Errors
    /// The kernel's stop, or a fault for a node of the wrong type.
    pub fn finish(
        self,
        spec: &Spec<'_>,
        keep: bool,
        ctx: &impl Scope,
    ) -> Result<Finished, ValueCollectionHalt> {
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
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
                        self.results
                    } else {
                        Self::kept_elements(&self, ctx)?
                    };
                    let kept = if keep {
                        Some(copy_values(&results, ctx)?)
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
                        produced: kept.map(|kept| (self.sources, kept)),
                    }
                }
                Visit::Forall => plain(Value::Boolean(true)),
                Visit::Exists => plain(Value::Boolean(false)),
                Visit::Sum => {
                    // Every non-empty total was decided as a running total;
                    // only the empty sum's seed `0` is still undecided
                    // (FR-145).
                    let total = match self.accumulator {
                        None => {
                            let zero = sum::zero(spec.value_type, ctx)?;
                            if !sum::admits(spec.value_type, &zero, ctx)? {
                                return Err(undefined(Undefined::SumOutOfDomain).into());
                            }
                            zero
                        }
                        Some(total) => total,
                    };
                    plain(total)
                }
                Visit::Only => plain(
                    self.results
                        .into_iter()
                        .next()
                        .ok_or(ValueCollectionHalt::Fault("only-element-missing"))?,
                ),
                Visit::Count => {
                    let count =
                        Value::Integer(Integer::from(self.count).checked_copy(bounds, storage)?);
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
                let accumulator = self
                    .accumulator
                    .ok_or(ValueCollectionHalt::Fault("fold-accumulator-missing"))?;
                Ok(plain(accumulator))
            }
        }
    }
}
