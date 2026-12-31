// SPDX-License-Identifier: AGPL-3.0-or-later
//! The heap-stack domain walks of [`Domain::of_with_clock_references`],
//! [`Domain::len_with_cache`] and [`Domain::nth_with_cache`] (and the
//! [`Space`] walks they drive) against the recursive bodies they replaced.
//! The recursion is the oracle; its leaves (a text domain, a size-ordered
//! integer) and every value construction are the kernel's, under bounds
//! wide enough that no fixture stops.

use ix_trace_rs::trace;

use filament_exact::CardinalityBound;

use super::roomy::{self, composite, copy, interval, run};
use super::values::Values;
use super::*;

/// Whether two generated values are one value under the kernel member
/// equality: a value's `Debug` names only its kind.
fn same_member(left: Option<&Value>, right: Option<&Value>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => matches!(
            filament_exact::member_equal(
                left,
                right,
                &super::values::tests::roomy_bounds(filament_exact::Cancel::new()),
            ),
            filament_exact::Outcome::Completed(true)
        ),
        (left, right) => left.is_none() && right.is_none(),
    }
}

/// `index` as mixed-radix digits over `radices`, the first most
/// significant; `None` when `index` is out of range or a radix is zero.
fn product_digits(
    mut index: u128,
    radices: impl DoubleEndedIterator<Item = u128>,
) -> Option<Vec<u128>> {
    let mut digits = Vec::new();
    for radix in radices.rev() {
        digits.push(index.checked_rem(radix)?);
        index = index.checked_div(radix)?;
    }
    if index != 0 {
        return None;
    }
    digits.reverse();
    Some(digits)
}

/// `base` to the `exponent`, saturating.
fn power(base: u128, exponent: u64) -> u128 {
    (0..exponent).fold(1u128, |product, _| product.saturating_mul(base))
}

/// The recursive body this module's walk replaced, kept as its oracle.
fn space_of_recursive(
    value_type: &ValueType,
    objects: &[ObjectReference],
    clock_references: &[ClockPlaceReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    visiting: &mut Vec<NodeKey>,
    ctx: &EvalContext<'_>,
) -> Option<Space> {
    match value_type {
        ValueType::Enum(shape) => {
            let mut values = Values::new(ctx);
            Some(Space::Enum(
                shape
                    .variants()
                    .enumerate()
                    .map(|(rank, variant)| values.enum_value(variant, u32::try_from(rank).ok()?))
                    .collect::<Option<Vec<Value>>>()?,
            ))
        }
        ValueType::Composite(declaration) => {
            if visiting.contains(declaration) {
                return None;
            }
            let members: Vec<(bool, &ValueType)> = match composite(types, declaration)
                .map(CompositeDeclaration::shape)?
            {
                CompositeShape::Record(fields) => fields
                    .iter()
                    .map(|field| (field.presence() == Presence::Optional, field.value_type()))
                    .collect(),
                CompositeShape::Tuple(positions) => {
                    positions.iter().map(|position| (false, position)).collect()
                }
                CompositeShape::Union(declared) => {
                    visiting.push(declaration.clone());
                    // FR-120: cases in ascending UTF-8 bytes of their
                    // names.
                    let mut declared: Vec<_> = declared.iter().collect();
                    declared.sort_by(|left, right| {
                        left.identifier()
                            .as_bytes()
                            .cmp(right.identifier().as_bytes())
                    });
                    let spaces = declared
                        .into_iter()
                        .map(|member| {
                            let verified = Values::new(ctx).union_member_copy(member.member()?)?;
                            let positions = member
                                .positions()
                                .iter()
                                .map(|position| {
                                    space_of_recursive(
                                        position,
                                        objects,
                                        clock_references,
                                        types,
                                        orders,
                                        visiting,
                                        ctx,
                                    )
                                })
                                .collect::<Option<Vec<_>>>()?;
                            Some((verified, positions))
                        })
                        .collect::<Option<Vec<_>>>();
                    visiting.pop();
                    return spaces.map(Space::Union);
                }
            };
            visiting.push(declaration.clone());
            let fields = members
                .into_iter()
                .map(|(optional, member)| {
                    space_of_recursive(
                        member,
                        objects,
                        clock_references,
                        types,
                        orders,
                        visiting,
                        ctx,
                    )
                    .map(|space| (optional, space))
                })
                .collect::<Option<Vec<_>>>()?;
            visiting.pop();
            let order = orders
                .get(declaration)
                .filter(|order| order.len() == fields.len())
                .cloned()
                .unwrap_or_else(|| (0..fields.len()).collect());
            Some(Space::Composite {
                declaration: declaration.clone(),
                fields,
                order,
                selectors: None,
            })
        }
        other => domain_of_recursive(other, objects, clock_references, types, orders, ctx)
            .map(Space::Plain),
    }
}

/// The recursive body this module's walk replaced, kept as its oracle.
fn space_len_recursive(space: &Space, ctx: &EvalContext<'_>) -> u128 {
    match space {
        Space::Plain(domain) => domain_len_recursive(domain, &mut TextCache::default(), ctx),
        Space::Enum(values) => values.len() as u128,
        Space::Union(members) => members.iter().fold(0u128, |total, (_, positions)| {
            total.saturating_add(positions.iter().fold(1u128, |product, space| {
                product.saturating_mul(space_len_recursive(space, ctx))
            }))
        }),
        Space::Composite { fields, .. } => fields.iter().fold(1u128, |total, (optional, space)| {
            total.saturating_mul(
                space_len_recursive(space, ctx).saturating_add(u128::from(*optional)),
            )
        }),
    }
}

/// The value at `index`; `None` past the end.
fn space_nth_recursive(space: &Space, index: u128, ctx: &EvalContext<'_>) -> Option<Value> {
    match space {
        Space::Plain(domain) => domain_nth_recursive(domain, index, &mut TextCache::default(), ctx),
        Space::Enum(values) => {
            Values::new(ctx).copied_value(values.get(usize::try_from(index).ok()?)?)
        }
        Space::Union(members) => {
            let mut remaining = index;
            for (member, positions) in members {
                let count = positions.iter().fold(1u128, |product, space| {
                    product.saturating_mul(space_len_recursive(space, ctx))
                });
                if remaining >= count {
                    remaining -= count;
                    continue;
                }
                let digits = product_digits(
                    remaining,
                    positions
                        .iter()
                        .map(|space| space_len_recursive(space, ctx)),
                )?;
                let payload = positions
                    .iter()
                    .zip(digits)
                    .map(|(space, digit)| space_nth_recursive(space, digit, ctx))
                    .collect::<Option<Vec<_>>>()?;
                return Values::new(ctx).union_value(member, payload);
            }
            None
        }
        Space::Composite {
            declaration,
            fields,
            order,
            ..
        } => {
            if index >= space_len_recursive(space, ctx) {
                return None;
            }
            let mut remaining = index;
            let mut slots: Vec<Option<FieldValue>> = (0..fields.len()).map(|_| None).collect();
            for slot in order.iter().rev() {
                let (optional, space) = fields.get(*slot)?;
                let radix = space_len_recursive(space, ctx).saturating_add(u128::from(*optional));
                let digit = remaining.checked_rem(radix)?;
                remaining = remaining.checked_div(radix)?;
                *slots.get_mut(*slot)? = Some(match (optional, digit.checked_sub(1)) {
                    (true, None) => FieldValue::Absent,
                    (true, Some(inner)) => {
                        FieldValue::Present(space_nth_recursive(space, inner, ctx)?)
                    }
                    (false, _) => FieldValue::Present(space_nth_recursive(space, digit, ctx)?),
                });
            }
            let slots = slots.into_iter().collect::<Option<Vec<_>>>()?;
            Values::new(ctx).composite_value(declaration, slots)
        }
    }
}

/// The recursive body this module's walk replaced, kept as its oracle.
fn domain_of_recursive(
    value_type: &ValueType,
    objects: &[ObjectReference],
    clock_references: &[ClockPlaceReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    ctx: &EvalContext<'_>,
) -> Option<Domain> {
    match value_type {
        ValueType::Boolean => Some(Domain::Boolean),
        ValueType::Text(text_type) => Some(Domain::Text(*text_type)),
        ValueType::Int(interval) => {
            let mut values = Values::new(ctx);
            let span = values.integer_sub(interval.upper(), interval.lower())?;
            let span = values.integer_add(&span, &Integer::one())?;
            let lower = values.integer_copy(interval.lower())?;
            Some(Domain::Int {
                lower,
                len: span.to_u64().map_or(u128::MAX, u128::from),
            })
        }
        ValueType::Option(payload) => Some(Domain::Option {
            payload_type: Arc::new(copy(payload)),
            inner: Box::new(domain_of_recursive(
                payload,
                objects,
                clock_references,
                types,
                orders,
                ctx,
            )?),
        }),
        // FR-120 "Applications" (STD-508): an enum, a record or tuple
        // whose components all have a finite domain, the first declared
        // most significant, and a model-variant union whose payload
        // positions all have one; a clock component is a place, not a
        // component of the checked value.
        ValueType::Enum(_) | ValueType::Composite(_) => space_of_recursive(
            value_type,
            objects,
            clock_references,
            types,
            orders,
            &mut Vec::new(),
            ctx,
        )
        .map(|space| Domain::Space(Box::new(space))),
        // FR-106 "Clock-reference domains": use the exact candidates the
        // model system admitted and derived, never ordinary object values.
        ValueType::Reference(target)
            if fsl_semantics::model::clock_reference::is_clock_type(target) =>
        {
            Some(Domain::Reference(
                clock_references
                    .iter()
                    .map(roomy::clock_reference_as_object)
                    .collect::<Option<Vec<_>>>()?,
            ))
        }
        ValueType::ClockReference => {
            let mut values = Values::new(ctx);
            Some(Domain::ClockReference(
                clock_references
                    .iter()
                    .map(|reference| values.clock_copy(reference))
                    .collect::<Option<Vec<_>>>()?,
            ))
        }
        ValueType::Reference(target) => {
            let mut values = Values::new(ctx);
            let mut admitted = Vec::new();
            for object in objects {
                if values.conforms(types, object.object_type(), target)? {
                    admitted.push(roomy::copy_reference(object));
                }
            }
            Some(Domain::Reference(admitted))
        }
        // FR-120-AC-26: a sequence, set or bag with a declared maximum
        // over a finite element, an ordered set by its arrangements.
        ValueType::Collection(collection) => {
            let bound = collection.bound()?;
            let element = Box::new(domain_of_recursive(
                collection.element(),
                objects,
                clock_references,
                types,
                orders,
                ctx,
            )?);
            let kind = collection.kind();
            let collection = Box::new(Values::new(ctx).copied_collection(collection)?);
            let (min, max) = (bound.minimum(), bound.maximum());
            match kind {
                CollectionKind::Sequence => Some(Domain::Sequence {
                    collection,
                    element,
                    min,
                    max,
                }),
                CollectionKind::Set | CollectionKind::Bag => Some(Domain::Combinations {
                    repeat: kind == CollectionKind::Bag,
                    collection,
                    element,
                    min,
                    max,
                }),
                CollectionKind::OrderedSet => Some(Domain::Arrangements {
                    collection,
                    element,
                    min,
                    max,
                }),
            }
        }
        _ => None,
    }
}

/// The recursive body this module's walk replaced, kept as its oracle. A
/// text leaf is counted by the kernel's own text walk.
fn domain_len_recursive(domain: &Domain, cache: &mut TextCache, ctx: &EvalContext<'_>) -> u128 {
    match domain {
        Domain::Attributed { inner, .. } => domain_len_recursive(inner, cache, ctx),
        Domain::Boolean => 2,
        Domain::SizeInteger { bits } => (1_u128 << (u32::from(*bits) + 1)) - 1,
        Domain::Int { len, .. } => *len,
        Domain::Option { inner, .. } => domain_len_recursive(inner, cache, ctx).saturating_add(1),
        Domain::Reference(objects) => objects.len() as u128,
        Domain::ClockReference(references) => references.len() as u128,
        Domain::Listed(values) => values.len() as u128,
        Domain::Binary64 | Domain::Map { .. } => {
            unreachable!("the recursive oracle has no lowered action mode")
        }
        Domain::CarriedQuantity(_) => unreachable!("the recursive oracle has no tester mode"),
        Domain::Space(space) => space_len_recursive(space, ctx),
        Domain::Sequence {
            element, min, max, ..
        } => {
            let base = domain_len_recursive(element, cache, ctx);
            (*min..=*max).fold(0u128, |total, length| {
                total.saturating_add(power(base, length))
            })
        }
        Domain::Combinations {
            element,
            min,
            max,
            repeat,
            ..
        } => {
            let base = domain_len_recursive(element, cache, ctx);
            (*min..=*max).fold(0u128, |total, count| {
                total.saturating_add(combinations(base, u128::from(count), *repeat))
            })
        }
        Domain::Arrangements {
            element, min, max, ..
        } => {
            let base = domain_len_recursive(element, cache, ctx);
            (*min..=*max).fold(0u128, |total, length| {
                total.saturating_add(arrangements(base, u128::from(length)))
            })
        }
        Domain::Text(text_type) => Domain::Text(*text_type)
            .len_with_cache(cache, ctx)
            .unwrap_or(u128::MAX),
    }
}

/// The value at `index`; `None` past the end. A text or size-ordered
/// integer leaf is unranked by the kernel's own leaf walk.
fn domain_nth_recursive(
    domain: &Domain,
    index: u128,
    cache: &mut TextCache,
    ctx: &EvalContext<'_>,
) -> Option<Value> {
    match domain {
        Domain::Attributed { inner, .. } => domain_nth_recursive(inner, index, cache, ctx),
        Domain::Boolean => match index {
            0 => Some(Value::Boolean(false)),
            1 => Some(Value::Boolean(true)),
            _ => None,
        },
        Domain::SizeInteger { bits } => Domain::SizeInteger { bits: *bits }
            .nth_with_cache(index, cache, ctx)
            .ok()?,
        Domain::Int { lower, len } => {
            if index >= *len {
                return None;
            }
            let mut values = Values::new(ctx);
            let offset = values.index_integer(index)?;
            Some(Value::Integer(values.integer_add(lower, &offset)?))
        }
        Domain::Option {
            payload_type,
            inner,
        } => {
            let payload = match index.checked_sub(1) {
                None => None,
                Some(payload) => Some(domain_nth_recursive(inner, payload, cache, ctx)?),
            };
            Values::new(ctx).option_value(payload_type, payload)
        }
        Domain::Reference(objects) => objects
            .get(usize::try_from(index).ok()?)
            .map(|object| Value::Reference(roomy::copy_reference(object))),
        Domain::ClockReference(references) => {
            let reference = references.get(usize::try_from(index).ok()?)?;
            Values::new(ctx)
                .clock_copy(reference)
                .map(Value::ClockReference)
        }
        Domain::Listed(values) => {
            Values::new(ctx).copied_value(values.get(usize::try_from(index).ok()?)?)
        }
        Domain::Binary64 | Domain::Map { .. } => {
            unreachable!("the recursive oracle has no lowered action mode")
        }
        Domain::CarriedQuantity(_) => unreachable!("the recursive oracle has no tester mode"),
        Domain::Space(space) => space_nth_recursive(space, index, ctx),
        Domain::Sequence {
            collection,
            element,
            min,
            max,
        } => {
            let base = domain_len_recursive(element, cache, ctx);
            let mut remaining = index;
            for length in *min..=*max {
                let count = power(base, length);
                if remaining < count {
                    let mut digits = Vec::new();
                    for _ in 0..length {
                        digits.push(remaining % base);
                        remaining /= base;
                    }
                    digits.reverse();
                    let elements = digits
                        .into_iter()
                        .map(|digit| domain_nth_recursive(element, digit, cache, ctx))
                        .collect::<Option<Vec<Value>>>()?;
                    return Values::new(ctx).collection_value(collection, elements);
                }
                remaining -= count;
            }
            None
        }
        Domain::Combinations {
            collection,
            element,
            min,
            max,
            repeat,
        } => {
            let base = domain_len_recursive(element, cache, ctx);
            let mut remaining = index;
            for count in *min..=*max {
                let count = u128::from(count);
                let total = combinations(base, count, *repeat);
                if remaining >= total {
                    remaining -= total;
                    continue;
                }
                // Unrank the ascending index combination: each position
                // takes the least index whose completions cover
                // `remaining`.
                let mut indices = Vec::new();
                let mut least = 0u128;
                for position in 0..count {
                    let left = count - position - 1;
                    let mut candidate = least;
                    loop {
                        if candidate >= base {
                            return None;
                        }
                        let after = if *repeat { candidate } else { candidate + 1 };
                        let completions = combinations(base - after, left, *repeat);
                        if remaining < completions {
                            break;
                        }
                        remaining -= completions;
                        candidate += 1;
                    }
                    indices.push(candidate);
                    least = if *repeat { candidate } else { candidate + 1 };
                }
                let elements = indices
                    .into_iter()
                    .map(|digit| domain_nth_recursive(element, digit, cache, ctx))
                    .collect::<Option<Vec<Value>>>()?;
                return Values::new(ctx).collection_value(collection, elements);
            }
            None
        }
        Domain::Arrangements {
            collection,
            element,
            min,
            max,
        } => {
            let base = domain_len_recursive(element, cache, ctx);
            let mut remaining = index;
            for length in *min..=*max {
                let length = u128::from(length);
                let total = arrangements(base, length);
                if remaining >= total {
                    remaining -= total;
                    continue;
                }
                // Each position takes the least unused element whose
                // completions cover `remaining`.
                let mut used: Vec<u128> = Vec::new();
                let mut elements = Vec::new();
                for position in 0..length {
                    let block = arrangements(base - position - 1, length - position - 1);
                    // The `rank`-th unused index, counting past the
                    // used ones (kept ascending).
                    let mut digit = remaining / block;
                    remaining %= block;
                    for taken in &used {
                        if *taken <= digit {
                            digit += 1;
                        }
                    }
                    used.push(digit);
                    used.sort_unstable();
                    elements.push(domain_nth_recursive(element, digit, cache, ctx)?);
                }
                return Values::new(ctx).collection_value(collection, elements);
            }
            None
        }
        Domain::Text(text_type) => Domain::Text(*text_type)
            .nth_with_cache(index, cache, ctx)
            .ok()?,
    }
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
    }
}

fn int(lower: i64, upper: i64) -> ValueType {
    ValueType::Int(interval(Integer::from(lower), Integer::from(upper)))
}

fn option(payload: ValueType) -> ValueType {
    run(|ctx| ValueType::option(payload, ctx.bounds(), ctx.builder()).expect("roomy bounds"))
}

fn collection(
    kind: CollectionKind,
    element: ValueType,
    bound: Option<CardinalityBound>,
) -> ValueType {
    run(|ctx| {
        ValueType::collection(
            CollectionType::new(kind, element, bound),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("roomy bounds")
    })
}

fn key(index: u8) -> NodeKey {
    crate::test_ids::node_key([40, index])
}

/// Records with a required and an optional field, a tuple over one of
/// them, a record holding the tuple and an optional record, and one with a
/// field of no finite domain; none holds itself.
fn environment() -> TypeEnvironment {
    use filament_semantic_value::declaration::FieldDeclaration;
    let declarations = [
        CompositeDeclaration::new(
            key(0),
            "R0",
            CompositeShape::Record(vec![
                FieldDeclaration::new("a", ValueType::Boolean, Presence::Required),
                FieldDeclaration::new("b", int(0, 2), Presence::Optional),
            ]),
        ),
        CompositeDeclaration::new(
            key(1),
            "T1",
            CompositeShape::Tuple(vec![ValueType::Boolean, ValueType::Composite(key(0))]),
        ),
        CompositeDeclaration::new(
            key(2),
            "R2",
            CompositeShape::Record(vec![
                FieldDeclaration::new("p", ValueType::Composite(key(1)), Presence::Required),
                FieldDeclaration::new(
                    "q",
                    option(ValueType::Composite(key(0))),
                    Presence::Optional,
                ),
            ]),
        ),
        CompositeDeclaration::new(
            key(3),
            "R3",
            CompositeShape::Record(vec![FieldDeclaration::new(
                "n",
                ValueType::Integer,
                Presence::Required,
            )]),
        ),
    ];
    roomy::environment(declarations, []).expect("the declarations admit")
}

/// A random type over small scalars, the declared composites, an
/// undeclared one, options, references and bounded collections of every
/// kind, at most `depth` levels deep.
fn random_type(rng: &mut Rng, depth: usize) -> ValueType {
    let choice = if depth == 0 {
        rng.below(6)
    } else {
        rng.below(9)
    };
    match choice {
        0 => ValueType::Boolean,
        1 => int(0, i64::try_from(rng.below(3)).expect("small")),
        2 => ValueType::Composite(key(u8::try_from(rng.below(5)).expect("small"))),
        3 => ValueType::Reference(crate::test_ids::effective_id(b"Thing")),
        4 if rng.below(4) == 0 => ValueType::Integer,
        4 | 5 => ValueType::Boolean,
        6 => option(random_type(rng, depth - 1)),
        _ => {
            let kind = [
                CollectionKind::Sequence,
                CollectionKind::Set,
                CollectionKind::Bag,
                CollectionKind::OrderedSet,
            ][rng.below(4)];
            let maximum = u64::try_from(rng.below(3)).expect("small");
            let bound = (rng.below(6) != 0)
                .then(|| CardinalityBound::new(0, maximum).expect("a nonempty bound"));
            collection(kind, random_type(rng, depth - 1), bound)
        }
    }
}

/// Building, counting and unranking a domain on the heap stack equal the
/// recursive bodies on random types: the same `None` for a type with no
/// finite domain, the same count, and the same value at each of the first
/// 200 indices, the last one and the one past the end; a record field
/// order other than the declared one is honoured the same way.
#[trace("FR-356-AC-11", "FR-752-AC-9", "TC-902")]
#[test]
fn domain_walks_match_the_recursive_bodies() {
    let types = environment();
    let objects: Vec<ObjectReference> = Vec::new();
    let mut orders = RecordOrders::new();
    orders.insert(key(0), vec![1, 0]);
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let (mut built, mut absent, mut values) = (0, 0, 0);
    for round in 0..3000 {
        let depth = 1 + rng.below(4);
        let value_type = random_type(&mut rng, depth);
        let orders = if round % 2 == 0 {
            &orders
        } else {
            &RecordOrders::new()
        };
        run(|ctx| {
            let walked =
                Domain::of_with_clock_references(&value_type, &objects, &[], &types, orders, ctx)
                    .expect("roomy bounds");
            let expected = domain_of_recursive(&value_type, &objects, &[], &types, orders, ctx);
            let (walked, expected) = match (walked, expected) {
                (Some(walked), Some(expected)) => (walked, expected),
                (None, None) => {
                    absent += 1;
                    return;
                }
                (walked, expected) => panic!(
                    "{value_type:?}: walk {} against recursion {}",
                    walked.is_some(),
                    expected.is_some()
                ),
            };
            built += 1;
            let mut cache = TextCache::default();
            let len = walked
                .len_with_cache(&mut cache, ctx)
                .expect("roomy bounds");
            assert_eq!(
                len,
                domain_len_recursive(&expected, &mut cache, ctx),
                "{value_type:?}"
            );
            let probes = (0..len.min(200)).chain([len.saturating_sub(1), len]);
            for index in probes {
                let value = walked
                    .nth_with_cache(index, &mut cache, ctx)
                    .expect("roomy bounds");
                let oracle = domain_nth_recursive(&expected, index, &mut cache, ctx);
                assert!(
                    same_member(value.as_ref(), oracle.as_ref()),
                    "{value_type:?} at {index}"
                );
                values += usize::from(value.is_some());
            }
        });
    }
    assert!(built > 1000, "the generator builds domains: {built}");
    assert!(
        absent > 200,
        "the generator exercises absent domains: {absent}"
    );
    assert!(values > 10_000, "the generator unranks values: {values}");
}
