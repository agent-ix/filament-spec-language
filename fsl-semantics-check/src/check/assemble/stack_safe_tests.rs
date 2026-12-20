// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356 Behavior 5 / AC-8 / AC-9 / AC-11 (QSL-3864): `clock_place_type` and
//! `model_value_type` walk a package type graph without native recursion per
//! level. Each site keeps its old recursive body here as the oracle.

use super::*;
use crate::check::stage_exec::StageExec;
use crate::model::domain_package::{OptionTypeRecord, ScalarTypeRecord, SequenceTypeRecord};
use crate::small_stack::on_small_stack;
use ix_trace_rs::trace;

fn key(name: &str) -> DeclarationKey {
    DeclarationKey {
        package: "p".to_owned(),
        node: format!("ix://p/{name}"),
    }
}

fn single() -> Multiplicity {
    Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    }
}

fn list() -> Multiplicity {
    Multiplicity {
        lower: 0,
        upper: None,
        ordered: true,
        unique: false,
    }
}

/// The old recursive `clock_place_type`.
fn clock_place_type_recursive(
    value_type: &ValueTypeRef,
    records: &BTreeMap<&DeclarationKey, &DomainPackageRecord>,
) -> bool {
    match unaliased(value_type, |key| records.get(key).copied()) {
        Some((ValueTypeRef::Clock, _)) => true,
        Some((ValueTypeRef::Package(key), 0)) => match records.get(key) {
            Some(DomainPackageRecord::SequenceType(sequence)) => {
                clock_place_type_recursive(&sequence.items, records)
            }
            Some(DomainPackageRecord::MapType(map)) => {
                clock_place_type_recursive(&map.values, records)
            }
            _ => false,
        },
        _ => false,
    }
}

/// The old recursive `model_value_type`.
#[allow(clippy::too_many_arguments)]
fn model_value_type_recursive(
    value_type: &ValueTypeRef,
    multiplicity: Multiplicity,
    records: &BTreeMap<&DeclarationKey, &DomainPackageRecord>,
    identities: &BTreeMap<DeclarationKey, EffectiveId>,
    meaning_handles: &BTreeMap<DeclarationKey, NodeKey>,
    variant_shapes: &BTreeMap<&DeclarationKey, EnumShape>,
    units: &BTreeMap<String, filament_exact::UnitId>,
    exact: Exact<'_>,
) -> Result<ValueType, Unmapped> {
    // A package sequence type is the sequence of its items (FSpec FR-154),
    // a chain of them nested sequences, and a package alias the type it
    // aliases; one that returns to a type it passed is broken.
    let (items, sequences) =
        unaliased(value_type, |key| records.get(key).copied()).ok_or(Unmapped::Broken)?;
    if !std::ptr::eq(items, value_type) {
        let single = Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        };
        let mut element = model_value_type_recursive(
            items,
            single,
            records,
            identities,
            meaning_handles,
            variant_shapes,
            units,
            exact,
        )?;
        for _ in 0..sequences {
            element = ValueType::collection(
                CollectionType::new(CollectionKind::Sequence, element, None),
                exact.bounds(),
                exact.storage(),
            )?;
        }
        return with_multiplicity(element, multiplicity, exact);
    }
    let element = match value_type {
        ValueTypeRef::Clock => return Err(Unmapped::Unsupported),
        ValueTypeRef::Resolved(value_type) => {
            return with_multiplicity(
                value_type.checked_copy(exact.bounds(), exact.storage())?,
                multiplicity,
                exact,
            );
        }
        ValueTypeRef::Native(native) => match native {
            NativeValueType::Boolean => ValueType::Boolean,
            NativeValueType::Integer => ValueType::Integer,
            NativeValueType::Uuid => ValueType::Uuid,
            NativeValueType::Timestamp => ValueType::Timestamp,
            NativeValueType::Duration => ValueType::Quantity(
                units
                    .get("s")
                    .ok_or_else(|| Unmapped::QuantityName("s".to_owned()))?
                    .clone(),
            ),
            NativeValueType::Bytes => ValueType::Bytes,
            NativeValueType::JsonObject => ValueType::JsonObject,
            NativeValueType::Float32 => {
                ValueType::Float(FloatType::new(IeeeWidth::Binary32, RoundingMode::Exact))
            }
            NativeValueType::Float64 => {
                ValueType::Float(FloatType::new(IeeeWidth::Binary64, RoundingMode::Exact))
            }
            // FR-056 admits these native names at the domain-package boundary,
            // but the current checked-model value algebra has no corresponding
            // element types. Preserve them in intake; do not coerce either to
            // text or an integer during assembly.
            NativeValueType::String => ValueType::String,
            // Bare, these have no checked type: the member is admitted and
            // refused where used (FR-056-AC-43).
            NativeValueType::Rational | NativeValueType::Decimal | NativeValueType::Text => {
                return Err(Unmapped::Untyped(String::new()));
            }
        },
        ValueTypeRef::Unit(name) => ValueType::Quantity(
            units
                .get(name)
                .ok_or_else(|| Unmapped::QuantityName(name.clone()))?
                .clone(),
        ),
        ValueTypeRef::Package(key) => match records.get(key) {
            Some(DomainPackageRecord::ObjectType(_)) => {
                ValueType::Reference(identities.get(key).ok_or(Unmapped::Broken)?.clone())
            }
            Some(
                DomainPackageRecord::RecordValueType(_)
                | DomainPackageRecord::TupleValueType(_)
                | DomainPackageRecord::EventType(_),
            ) => ValueType::Composite(meaning_handles.get(key).ok_or(Unmapped::Broken)?.clone()),
            Some(DomainPackageRecord::ScalarType(scalar)) => match &scalar.domain {
                ScalarValueDomain::Integer { lower, upper } => {
                    let (lower, upper) = (Integer::from(*lower), Integer::from(*upper));
                    if exact.less(&upper, &lower)? {
                        return Err(Unmapped::Unsupported);
                    }
                    ValueType::Int(IntegerInterval::construct(
                        lower,
                        upper,
                        exact.bounds(),
                        exact.storage(),
                    )?)
                }
                ScalarValueDomain::Text(text) => ValueType::Text(*text),
                ScalarValueDomain::UncheckedText { .. } => {
                    return Err(Unmapped::Untyped(String::new()));
                }
                ScalarValueDomain::Decimal(decimal) => {
                    ValueType::Decimal(decimal.checked_copy(exact.bounds(), exact.storage())?)
                }
                ScalarValueDomain::Rational {
                    domain: Some(domain),
                    unit: None,
                } => ValueType::Rational(domain.checked_copy(exact.bounds(), exact.storage())?),
                ScalarValueDomain::Rational {
                    domain: Some(domain),
                    unit: Some(name),
                } => {
                    let unit = units
                        .get(name)
                        .ok_or_else(|| Unmapped::QuantityName(name.clone()))?
                        .clone();
                    ValueType::carried_quantity(
                        CarriedQuantityType::new(
                            unit,
                            QuantityCarrier::Rational(
                                domain.checked_copy(exact.bounds(), exact.storage())?,
                            ),
                        ),
                        exact.bounds(),
                        exact.storage(),
                    )?
                }
                // FR-505-AC-6: a Rational value type with no constraints
                // has no checked type, as a bare native Rational has none.
                ScalarValueDomain::Rational { domain: None, .. } => {
                    return Err(Unmapped::Untyped(String::new()));
                }
                ScalarValueDomain::Native(native) => model_value_type_recursive(
                    &ValueTypeRef::Native(*native),
                    single(),
                    records,
                    identities,
                    meaning_handles,
                    variant_shapes,
                    units,
                    exact,
                )?,
            },
            Some(DomainPackageRecord::OptionType(option)) => {
                let (inner, sequences) = unaliased(&option.inner, |key| records.get(key).copied())
                    .ok_or(Unmapped::Unsupported)?;
                // Option cannot directly wrap another option or a clock
                // place, including through aliases. A sequence boundary is
                // a real value type boundary, so Sequence<Option<T>> remains
                // valid as the payload of a different option.
                if sequences == 0
                    && (matches!(inner, ValueTypeRef::Clock)
                        || matches!(inner, ValueTypeRef::Package(key)
                            if matches!(records.get(key), Some(DomainPackageRecord::OptionType(_)))))
                {
                    return Err(Unmapped::Unsupported);
                }
                let payload = model_value_type_recursive(
                    &option.inner,
                    Multiplicity {
                        lower: 1,
                        upper: Some(1),
                        ordered: false,
                        unique: true,
                    },
                    records,
                    identities,
                    meaning_handles,
                    variant_shapes,
                    units,
                    exact,
                )?;
                ValueType::option(payload, exact.bounds(), exact.storage())?
            }
            Some(DomainPackageRecord::MapType(map)) => {
                // A package map type declares its key type, value type and
                // entry-count bound (FSpec FR-154 "Map types").
                let element = |value_type: &ValueTypeRef| {
                    model_value_type_recursive(
                        value_type,
                        Multiplicity {
                            lower: 1,
                            upper: Some(1),
                            ordered: false,
                            unique: true,
                        },
                        records,
                        identities,
                        meaning_handles,
                        variant_shapes,
                        units,
                        exact,
                    )
                };
                // A native `Text` key (no bounds, no profile) is keyed by its
                // exact Unicode scalar sequence as a `String` key is (FSpec
                // FR-154 "Map types", FR-144): it is the key type only, a
                // member typed bare `Text` still has no type. Float keys are
                // still rejected by `MapType`'s canonical key rules.
                let mut named = &map.keys;
                let mut native_key = None;
                for _ in 0..=records.len() {
                    match named {
                        ValueTypeRef::Native(native) => {
                            native_key = Some(*native);
                            break;
                        }
                        ValueTypeRef::Package(alias) => match records.get(alias) {
                            Some(DomainPackageRecord::AliasType(alias)) => named = &alias.target,
                            Some(DomainPackageRecord::ScalarType(scalar)) => {
                                if let ScalarValueDomain::Native(native) = &scalar.domain {
                                    native_key = Some(*native);
                                }
                                break;
                            }
                            _ => break,
                        },
                        _ => break,
                    }
                }
                let key_type = if matches!(native_key, Some(NativeValueType::Text)) {
                    ValueType::String
                } else if matches!(
                    native_key,
                    Some(NativeValueType::Float32 | NativeValueType::Float64)
                ) {
                    return Err(Unmapped::Unsupported);
                } else {
                    element(&map.keys)?
                };
                let bound = match map.upper {
                    Some(upper) => Some(
                        filament_exact::CardinalityBound::new(map.lower, upper)
                            .map_err(|_| Unmapped::Broken)?,
                    ),
                    None => None,
                };
                let map = filament_exact::MapType::new(key_type, element(&map.values)?, bound)
                    .map_err(|_| Unmapped::Unsupported)?;
                ValueType::map(map, exact.bounds(), exact.storage())?
            }
            // FR-360 item 3: a payload-free variant type is its enum type,
            // never a `Reference`. Payload-bearing variants use their union
            // composite handle instead.
            Some(DomainPackageRecord::Enum(_)) => match variant_shapes.get(key) {
                Some(shape) => ValueType::Enum(shape.clone()),
                None => ValueType::Composite(
                    meaning_handles
                        .get(key)
                        .ok_or(Unmapped::Unsupported)?
                        .clone(),
                ),
            },
            Some(_) => return Err(Unmapped::Unsupported),
            None => return Err(Unmapped::Broken),
        },
    };
    with_multiplicity(element, multiplicity, exact)
}

/// Every shape of package type graph up to two constructors deep over a set
/// of leaves that map, refuse or have no type: options, aliases, sequences
/// and maps with a good or an out-of-order bound, whose keys are each leaf.
fn universe() -> (Vec<DomainPackageRecord>, Vec<ValueTypeRef>) {
    let bound_native = key("bound-native");
    let leaves = vec![
        ValueTypeRef::Native(NativeValueType::Boolean),
        ValueTypeRef::Native(NativeValueType::Integer),
        ValueTypeRef::Native(NativeValueType::Text),
        ValueTypeRef::Native(NativeValueType::Float32),
        ValueTypeRef::Native(NativeValueType::Rational),
        ValueTypeRef::Clock,
        ValueTypeRef::Unit("nm".to_owned()),
        ValueTypeRef::Package(key("missing")),
        ValueTypeRef::Package(bound_native.clone()),
    ];
    let mut records = vec![DomainPackageRecord::ScalarType(ScalarTypeRecord {
        key: bound_native,
        domain: ScalarValueDomain::Native(NativeValueType::Boolean),
    })];
    let mut all = leaves.clone();
    for _ in 0..2 {
        let first_new_record = records.len();
        let below = all.clone();
        for inner in &below {
            let at = records.len();
            records.push(DomainPackageRecord::OptionType(OptionTypeRecord {
                key: key(&format!("n{at}")),
                inner: inner.clone(),
            }));
            records.push(DomainPackageRecord::AliasType(AliasTypeRecord {
                key: key(&format!("n{}", at + 1)),
                target: inner.clone(),
            }));
            records.push(DomainPackageRecord::SequenceType(SequenceTypeRecord {
                key: key(&format!("n{}", at + 2)),
                items: inner.clone(),
            }));
            for (lower, upper) in [(0, Some(3)), (5, Some(2)), (0, None)] {
                for keys in &leaves {
                    let at = records.len();
                    records.push(DomainPackageRecord::MapType(MapTypeRecord {
                        key: key(&format!("n{at}")),
                        keys: keys.clone(),
                        values: inner.clone(),
                        lower,
                        upper,
                    }));
                }
            }
        }
        all.extend(
            records
                .iter()
                .skip(first_new_record)
                .map(|record| ValueTypeRef::Package(record.key().clone())),
        );
    }
    (records, all)
}

/// The new `clock_place_type` equals the old recursive body on every type of
/// the universe, a chain of map values ending at a clock or not.
#[trace("TC-902", "FR-356-AC-11")]
#[test]
fn stack_safe_clock_place_type_matches_recursive() {
    let (records, all) = universe();
    let by_key: BTreeMap<&DeclarationKey, &DomainPackageRecord> = records
        .iter()
        .map(|record| (record.key(), record))
        .collect();
    let mut places = 0;
    for value_type in &all {
        let new = clock_place_type(value_type, &by_key);
        assert_eq!(
            new,
            clock_place_type_recursive(value_type, &by_key),
            "{value_type:?}"
        );
        places += usize::from(new);
    }
    assert!(
        places > 1 && places < all.len(),
        "{places} of {}",
        all.len()
    );
}

/// A chain of 100,000 map types ends at a clock: found on 512 KiB.
#[trace("TC-902", "FR-356-AC-11")]
#[test]
fn stack_safe_clock_place_type_deep() {
    on_small_stack(|| {
        const DEPTH: usize = 100_000;
        let mut records = Vec::with_capacity(DEPTH);
        let mut below = ValueTypeRef::Clock;
        for at in 0..DEPTH {
            let at_key = key(&format!("m{at}"));
            records.push(DomainPackageRecord::MapType(MapTypeRecord {
                key: at_key.clone(),
                keys: ValueTypeRef::Native(NativeValueType::Text),
                values: below,
                lower: 0,
                upper: None,
            }));
            below = ValueTypeRef::Package(at_key);
        }
        let by_key: BTreeMap<&DeclarationKey, &DomainPackageRecord> = records
            .iter()
            .map(|record| (record.key(), record))
            .collect();
        assert!(clock_place_type(&below, &by_key));
    });
}

/// The new `model_value_type` equals the old recursive body on every type of
/// the universe under a single and an unbounded sequence multiplicity: the
/// same type or the same refusal, so a bad map key still wins over a bad
/// bound and a bad bound over a bad value.
#[trace("TC-902", "FR-356-AC-11", "FR-056-AC-63")]
#[test]
fn stack_safe_model_value_type_matches_recursive() {
    let exec = StageExec::roomy();
    let exact = Exact::new(exec.bounds(), exec.storage());
    let (records, all) = universe();
    let by_key: BTreeMap<&DeclarationKey, &DomainPackageRecord> = records
        .iter()
        .map(|record| (record.key(), record))
        .collect();
    let (identities, handles, variants, units) = (
        BTreeMap::new(),
        BTreeMap::new(),
        BTreeMap::new(),
        BTreeMap::new(),
    );
    let mut outcomes = BTreeSet::new();
    for value_type in &all {
        for multiplicity in [single(), list()] {
            let new = format!(
                "{:?}",
                model_value_type(
                    value_type,
                    multiplicity,
                    &by_key,
                    &identities,
                    &handles,
                    &variants,
                    &units,
                    exact,
                )
            );
            let old = format!(
                "{:?}",
                model_value_type_recursive(
                    value_type,
                    multiplicity,
                    &by_key,
                    &identities,
                    &handles,
                    &variants,
                    &units,
                    exact,
                )
            );
            assert_eq!(new, old, "{value_type:?} {multiplicity:?}");
            outcomes.insert(
                new.chars()
                    .take(if new.starts_with("Ok") { 2 } else { 12 })
                    .collect::<String>(),
            );
        }
    }
    // Both an `Ok` and each kind of refusal occur, so the order is exercised.
    assert!(outcomes.len() >= 4, "{outcomes:?}");
    error_order_matches_recursive();
}

/// A map whose key, bound and value each refuse refuses at the key, then the
/// bound, then the value, as the nested calls did.
fn error_order_matches_recursive() {
    let exec = StageExec::roomy();
    let exact = Exact::new(exec.bounds(), exec.storage());
    let missing = ValueTypeRef::Package(key("missing"));
    let bad_key = ValueTypeRef::Native(NativeValueType::Rational);
    let clock = ValueTypeRef::Clock;
    let float = ValueTypeRef::Native(NativeValueType::Float32);
    // key refusal, bound refusal, value refusal, in each combination.
    let mut records = Vec::new();
    let cases = [
        (&bad_key, (5, Some(2)), &clock),
        (&missing, (5, Some(2)), &clock),
        (&float, (5, Some(2)), &missing),
        (
            &ValueTypeRef::Native(NativeValueType::Boolean),
            (5, Some(2)),
            &clock,
        ),
        (
            &ValueTypeRef::Native(NativeValueType::Boolean),
            (0, Some(2)),
            &clock,
        ),
        (
            &ValueTypeRef::Native(NativeValueType::Text),
            (5, Some(2)),
            &clock,
        ),
    ];
    for (at, (keys, (lower, upper), values)) in cases.iter().enumerate() {
        records.push(DomainPackageRecord::MapType(MapTypeRecord {
            key: key(&format!("m{at}")),
            keys: (*keys).clone(),
            values: (*values).clone(),
            lower: *lower,
            upper: *upper,
        }));
        // The same map as the payload of an option.
        records.push(DomainPackageRecord::OptionType(OptionTypeRecord {
            key: key(&format!("o{at}")),
            inner: ValueTypeRef::Package(key(&format!("m{at}"))),
        }));
    }
    let by_key: BTreeMap<&DeclarationKey, &DomainPackageRecord> = records
        .iter()
        .map(|record| (record.key(), record))
        .collect();
    let none: BTreeMap<DeclarationKey, EffectiveId> = BTreeMap::new();
    let handles: BTreeMap<DeclarationKey, NodeKey> = BTreeMap::new();
    let units = BTreeMap::new();
    let mut seen = Vec::new();
    for record in &records {
        let value_type = ValueTypeRef::Package(record.key().clone());
        let new = format!(
            "{:?}",
            model_value_type(
                &value_type,
                single(),
                &by_key,
                &none,
                &handles,
                &BTreeMap::new(),
                &units,
                exact,
            )
        );
        let old = format!(
            "{:?}",
            model_value_type_recursive(
                &value_type,
                single(),
                &by_key,
                &none,
                &handles,
                &BTreeMap::new(),
                &units,
                exact,
            )
        );
        assert_eq!(new, old, "{}", record.key().node);
        seen.push(new);
    }
    // The first refusal is a different one in these cases.
    assert!(seen.contains(&"Err(Untyped(\"\"))".to_owned()), "{seen:?}");
    assert!(seen.contains(&"Err(Broken)".to_owned()), "{seen:?}");
    assert!(seen.contains(&"Err(Unsupported)".to_owned()), "{seen:?}");
}

/// A chain of 100,000 options and maps alternating, down to an integer, maps
/// on 512 KiB.
#[trace("TC-902", "FR-356-AC-11")]
#[test]
fn stack_safe_model_value_type_deep() {
    on_small_stack(|| {
        const DEPTH: usize = 100_000;
        let exec = StageExec::roomy();
        let exact = Exact::new(exec.bounds(), exec.storage());
        let mut records = Vec::with_capacity(DEPTH);
        let mut below = ValueTypeRef::Native(NativeValueType::Integer);
        for at in 0..DEPTH {
            let at_key = key(&format!("d{at}"));
            records.push(if at % 2 == 0 {
                DomainPackageRecord::OptionType(OptionTypeRecord {
                    key: at_key.clone(),
                    inner: below,
                })
            } else {
                DomainPackageRecord::MapType(MapTypeRecord {
                    key: at_key.clone(),
                    keys: ValueTypeRef::Native(NativeValueType::Text),
                    values: below,
                    lower: 0,
                    upper: None,
                })
            });
            below = ValueTypeRef::Package(at_key);
        }
        let by_key: BTreeMap<&DeclarationKey, &DomainPackageRecord> = records
            .iter()
            .map(|record| (record.key(), record))
            .collect();
        let none: BTreeMap<DeclarationKey, EffectiveId> = BTreeMap::new();
        let handles: BTreeMap<DeclarationKey, NodeKey> = BTreeMap::new();
        let mapped = model_value_type(
            &below,
            single(),
            &by_key,
            &none,
            &handles,
            &BTreeMap::new(),
            &BTreeMap::new(),
            exact,
        )
        .expect("the chain has a type");
        // The spine runs from the outermost map down through each option's
        // payload and each map's values to the integer leaf.
        let mut spine = 1_usize;
        let mut at = &mapped;
        loop {
            at = match at {
                ValueType::Option(option) => option.payload(),
                ValueType::Map(map) => map.values(),
                _ => break,
            };
            spine += 1;
        }
        assert_eq!(spine, DEPTH + 1);
        assert_eq!(at, &ValueType::Integer);
    });
}
