// SPDX-License-Identifier: AGPL-3.0-or-later
//! The heap-stack domain walks of [`Domain::of_with_clock_references`],
//! [`Domain::len_with_cache`] and [`Domain::nth_with_cache`] (and the
//! [`Space`] walks they drive) against the recursive bodies they replaced.

use ix_trace_rs::trace;

use super::*;

/// The recursive body this module's walk replaced, kept as its oracle.
/// The recursive body this module's walk replaced, kept as its oracle.
fn space_of_recursive(
    value_type: &ValueType,
    objects: &[ObjectReference],
    clock_references: &[ClockPlaceReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    visiting: &mut Vec<NodeKey>,
) -> Option<Space> {
    match value_type {
        ValueType::Enum(shape) => Some(Space::Enum(
            shape
                .variants()
                .enumerate()
                .map(|(rank, variant)| {
                    u32::try_from(rank)
                        .ok()
                        .map(|rank| Value::Enum(EnumMember::new(variant.clone(), rank)))
                })
                .collect::<Option<Vec<Value>>>()?,
        )),
        ValueType::Composite(declaration) => {
            if visiting.contains(declaration) {
                return None;
            }
            let members: Vec<(bool, &ValueType)> = match types
                .composite(declaration.clone())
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
                            let verified = member.member()?.clone();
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
                    space_of_recursive(member, objects, clock_references, types, orders, visiting)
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
        other => {
            domain_of_recursive(other, objects, clock_references, types, orders).map(Space::Plain)
        }
    }
}

/// The recursive body this module's walk replaced, kept as its oracle.
fn space_len_recursive(space: &Space) -> u128 {
    match space {
        Space::Plain(domain) => domain_len_recursive(domain, &mut TextCache::default()),
        Space::Enum(values) => values.len() as u128,
        Space::Union(members) => members.iter().fold(0u128, |total, (_, positions)| {
            total.saturating_add(positions.iter().fold(1u128, |product, space| {
                product.saturating_mul(space_len_recursive(space))
            }))
        }),
        Space::Composite { fields, .. } => fields.iter().fold(1u128, |total, (optional, space)| {
            total.saturating_mul(space_len_recursive(space).saturating_add(u128::from(*optional)))
        }),
    }
}

/// The value at `index`; `None` past the end.
fn space_nth_recursive(space: &Space, index: u128) -> Option<Value> {
    match space {
        Space::Plain(domain) => domain_nth_recursive(domain, index, &mut TextCache::default()),
        Space::Enum(values) => values.get(usize::try_from(index).ok()?).cloned(),
        Space::Union(members) => {
            let mut remaining = index;
            for (member, positions) in members {
                let count = positions.iter().fold(1u128, |product, space| {
                    product.saturating_mul(space_len_recursive(space))
                });
                if remaining >= count {
                    remaining -= count;
                    continue;
                }
                let digits = product_digits(remaining, positions.iter().map(space_len_recursive))?;
                let payload = positions
                    .iter()
                    .zip(digits)
                    .map(|(space, digit)| space_nth_recursive(space, digit))
                    .collect::<Option<Vec<_>>>()?;
                return Some(UnionValue::from_admitted(member.clone(), payload));
            }
            None
        }
        Space::Composite {
            declaration,
            fields,
            order,
            ..
        } => {
            if index >= space_len_recursive(space) {
                return None;
            }
            let mut remaining = index;
            let mut slots: Vec<Option<FieldValue>> = vec![None; fields.len()];
            for slot in order.iter().rev() {
                let (optional, space) = fields.get(*slot)?;
                let radix = space_len_recursive(space).saturating_add(u128::from(*optional));
                let digit = remaining.checked_rem(radix)?;
                remaining = remaining.checked_div(radix)?;
                *slots.get_mut(*slot)? = Some(match (optional, digit.checked_sub(1)) {
                    (true, None) => FieldValue::Absent,
                    (true, Some(inner)) => FieldValue::Present(space_nth_recursive(space, inner)?),
                    (false, _) => FieldValue::Present(space_nth_recursive(space, digit)?),
                });
            }
            let slots = slots.into_iter().collect::<Option<Vec<_>>>()?;
            Some(from_admitted_slots(
                declaration.clone(),
                slots.into_boxed_slice(),
            ))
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
) -> Option<Domain> {
    match value_type {
        ValueType::Boolean => Some(Domain::Boolean),
        ValueType::Text(text_type) => Some(Domain::Text {
            declared: *text_type,
            enumeration: *text_type,
        }),
        ValueType::Int(interval) => {
            let span = interval.upper().sub(interval.lower()).add(&Integer::one());
            Some(Domain::Int {
                first: interval.lower().clone(),
                len: span.to_u64().map_or(u128::MAX, u128::from),
                descending: false,
            })
        }
        ValueType::Option(payload) => Some(Domain::Option {
            payload_type: payload.clone(),
            inner: Box::new(domain_of_recursive(
                payload,
                objects,
                clock_references,
                types,
                orders,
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
                    .map(clock_reference_as_object)
                    .collect::<Option<Vec<_>>>()?,
            ))
        }
        ValueType::ClockReference => Some(Domain::ClockReference(clock_references.to_vec())),
        ValueType::Reference(target) => Some(Domain::Reference(
            objects
                .iter()
                .filter(|object| types.conforms(object.object_type().clone(), target.clone()))
                .cloned()
                .collect(),
        )),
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
            )?);
            let (collection, min, max) = ((**collection).clone(), bound.minimum(), bound.maximum());
            match collection.kind() {
                CollectionKind::Sequence => Some(Domain::Sequence {
                    collection,
                    element,
                    min,
                    max,
                }),
                CollectionKind::Set | CollectionKind::Bag => Some(Domain::Combinations {
                    repeat: collection.kind() == CollectionKind::Bag,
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

/// The recursive body this module's walk replaced, kept as its oracle.
fn domain_len_recursive(domain: &Domain, cache: &mut TextCache) -> u128 {
    match domain {
        Domain::Attributed { inner, .. } => domain_len_recursive(inner, cache),
        Domain::Boolean => 2,
        Domain::SizeInteger { bits } => (1_u128 << (u32::from(*bits) + 1)) - 1,
        Domain::Int { len, .. } => *len,
        Domain::Option { inner, .. } => domain_len_recursive(inner, cache).saturating_add(1),
        Domain::Reference(objects) => objects.len() as u128,
        Domain::ClockReference(references) => references.len() as u128,
        Domain::Listed(values) => values.len() as u128,
        Domain::CarriedQuantity(_) => unreachable!("the recursive oracle has no tester mode"),
        Domain::Space(space) => space_len_recursive(space),
        Domain::Sequence {
            element, min, max, ..
        } => {
            let base = domain_len_recursive(element, cache);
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
            let base = domain_len_recursive(element, cache);
            (*min..=*max).fold(0u128, |total, count| {
                total.saturating_add(combinations(base, u128::from(count), *repeat))
            })
        }
        Domain::Arrangements {
            element, min, max, ..
        } => {
            let base = domain_len_recursive(element, cache);
            (*min..=*max).fold(0u128, |total, length| {
                total.saturating_add(arrangements(base, u128::from(length)))
            })
        }
        Domain::Text { enumeration, .. } => text_domain_count(enumeration, cache)
            .and_then(|count| count.to_string().parse::<u128>().ok())
            .unwrap_or(u128::MAX),
    }
}

fn domain_nth_recursive(domain: &Domain, index: u128, cache: &mut TextCache) -> Option<Value> {
    match domain {
        Domain::Attributed { inner, .. } => domain_nth_recursive(inner, index, cache),
        Domain::Boolean => match index {
            0 => Some(Value::Boolean(false)),
            1 => Some(Value::Boolean(true)),
            _ => None,
        },
        Domain::SizeInteger { bits } => size_integer_nth(*bits, index),
        Domain::Int {
            first,
            len,
            descending,
        } => {
            if index >= *len {
                return None;
            }
            let offset = Integer::from(u64::try_from(index).ok()?);
            let value = if *descending {
                first.sub(&offset)
            } else {
                first.add(&offset)
            };
            Some(Value::Integer(value))
        }
        Domain::Option {
            payload_type,
            inner,
        } => match index.checked_sub(1) {
            None => Some(OptionValue::none(payload_type.as_ref().clone())),
            Some(payload) => Some(OptionValue::from_admitted(
                payload_type.as_ref().clone(),
                Some(domain_nth_recursive(inner, payload, cache)?),
            )),
        },
        Domain::Reference(objects) => objects
            .get(usize::try_from(index).ok()?)
            .cloned()
            .map(Value::Reference),
        Domain::ClockReference(references) => references
            .get(usize::try_from(index).ok()?)
            .cloned()
            .map(Value::ClockReference),
        Domain::Listed(values) => values.get(usize::try_from(index).ok()?).cloned(),
        Domain::CarriedQuantity(_) => unreachable!("the recursive oracle has no tester mode"),
        Domain::Space(space) => space_nth_recursive(space, index),
        Domain::Sequence {
            collection,
            element,
            min,
            max,
        } => {
            let base = domain_len_recursive(element, cache);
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
                        .map(|digit| domain_nth_recursive(element, digit, cache))
                        .collect::<Option<Vec<Value>>>()?;
                    return Some(from_admitted(collection.clone(), elements));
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
            let base = domain_len_recursive(element, cache);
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
                    .map(|digit| domain_nth_recursive(element, digit, cache))
                    .collect::<Option<Vec<Value>>>()?;
                return Some(from_admitted(collection.clone(), elements));
            }
            None
        }
        Domain::Arrangements {
            collection,
            element,
            min,
            max,
        } => {
            let base = domain_len_recursive(element, cache);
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
                    elements.push(domain_nth_recursive(element, digit, cache)?);
                }
                return Some(from_admitted(collection.clone(), elements));
            }
            None
        }
        Domain::Text {
            declared,
            enumeration,
        } => {
            let index = Integer::from_str(&index.to_string()).ok()?;
            text_unrank(enumeration, &index, cache)
                .and_then(|text| admitted_text_value(declared, &text))
        }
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
    ValueType::Int(
        filament_exact::IntegerInterval::new(Integer::from(lower), Integer::from(upper))
            .expect("nonempty"),
    )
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
                    ValueType::option(ValueType::Composite(key(0))),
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
    TypeEnvironment::new(declarations, []).expect("the declarations admit")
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
        6 => ValueType::option(random_type(rng, depth - 1)),
        _ => {
            let kind = [
                CollectionKind::Sequence,
                CollectionKind::Set,
                CollectionKind::Bag,
                CollectionKind::OrderedSet,
            ][rng.below(4)];
            let maximum = u64::try_from(rng.below(3)).expect("small");
            let bound = (rng.below(6) != 0).then(|| {
                filament_exact::CardinalityBound::new(0, maximum).expect("a nonempty bound")
            });
            ValueType::collection(CollectionType::new(
                kind,
                random_type(rng, depth - 1),
                bound,
            ))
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
        let walked = Domain::of_with_clock_references(&value_type, &objects, &[], &types, orders);
        let expected = domain_of_recursive(&value_type, &objects, &[], &types, orders);
        let (walked, expected) = match (walked, expected) {
            (Some(walked), Some(expected)) => (walked, expected),
            (None, None) => {
                absent += 1;
                continue;
            }
            (walked, expected) => panic!(
                "{value_type:?}: walk {} against recursion {}",
                walked.is_some(),
                expected.is_some()
            ),
        };
        built += 1;
        let mut cache = TextCache::default();
        let len = walked.len_with_cache(&mut cache);
        assert_eq!(
            len,
            domain_len_recursive(&expected, &mut cache),
            "{value_type:?}"
        );
        let probes = (0..len.min(200)).chain([len.saturating_sub(1), len]);
        for index in probes {
            let value = walked.nth_with_cache(index, &mut cache);
            let oracle = domain_nth_recursive(&expected, index, &mut cache);
            assert_eq!(
                format!("{value:?}"),
                format!("{oracle:?}"),
                "{value_type:?} at {index}"
            );
            values += usize::from(value.is_some());
        }
    }
    assert!(built > 1000, "the generator builds domains: {built}");
    assert!(
        absent > 200,
        "the generator exercises absent domains: {absent}"
    );
    assert!(values > 10_000, "the generator unranks values: {values}");
}
