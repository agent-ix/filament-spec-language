// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
#[cfg(all(test, not(feature = "test-heavy")))]
mod shared_state_tests {
    use super::{ModelState, StateObject};
    use filament_checked::key::DeclarationKey;
    use filament_exact::{Integer, Value};
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    fn declaration(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "test/shared-state".to_owned(),
            node: node.to_owned(),
        }
    }

    #[test]
    #[trace("FR-120-AC-11")]
    fn writing_one_object_preserves_parent_siblings_and_unchanged_storage() {
        let first_population = declaration("first");
        let second_population = declaration("second");
        let field = declaration("Object/value");
        let object = |value: i64| {
            Arc::new(StateObject {
                type_identity: declaration("Object"),
                fields: BTreeMap::from([(field.clone(), Value::Integer(Integer::from(value)))]),
            })
        };
        let parent = ModelState {
            populations: BTreeMap::from([
                (
                    first_population.clone(),
                    Arc::new(BTreeMap::from([
                        (Arc::<str>::from("a"), object(0)),
                        (Arc::<str>::from("b"), object(1)),
                    ])),
                ),
                (
                    second_population.clone(),
                    Arc::new(BTreeMap::from([(Arc::<str>::from("c"), object(2))])),
                ),
            ]),
            extents: Vec::new(),
        };
        let mut first = parent.clone();
        let mut sibling = parent.clone();
        first
            .object_mut(&first_population, "a")
            .expect("a exists")
            .fields
            .insert(field.clone(), Value::Integer(Integer::from(3_i64)));
        sibling
            .object_mut(&first_population, "a")
            .expect("a exists")
            .fields
            .insert(field.clone(), Value::Integer(Integer::from(4_i64)));
        let value =
            |state: &ModelState| match &state.populations[&first_population]["a"].fields[&field] {
                Value::Integer(value) => value.clone(),
                other => panic!("integer field: {other:?}"),
            };
        assert_eq!(value(&parent), Integer::from(0_i64));
        assert_eq!(value(&first), Integer::from(3_i64));
        assert_eq!(value(&sibling), Integer::from(4_i64));
        for child in [&first, &sibling] {
            assert!(Arc::ptr_eq(
                &parent.populations[&second_population],
                &child.populations[&second_population]
            ));
            assert!(!Arc::ptr_eq(
                &parent.populations[&first_population],
                &child.populations[&first_population]
            ));
            assert!(Arc::ptr_eq(
                &parent.populations[&first_population]["b"],
                &child.populations[&first_population]["b"]
            ));
            let (parent_key, _) = parent.populations[&first_population]
                .get_key_value("a")
                .expect("parent a");
            let (child_key, _) = child.populations[&first_population]
                .get_key_value("a")
                .expect("child a");
            assert!(Arc::ptr_eq(parent_key, child_key));
        }
        assert!(!Arc::ptr_eq(
            &first.populations[&first_population]["a"],
            &sibling.populations[&first_population]["a"]
        ));
        let before = sibling.populations[&first_population].len();
        assert!(sibling.object_mut(&first_population, "absent").is_none());
        assert_eq!(sibling.populations[&first_population].len(), before);
    }
}
#[cfg(test)]
mod stack_safe_tests {
    use super::*;
    use crate::model::domain_package::{
        AliasTypeRecord, MapTypeRecord, Multiplicity, OptionTypeRecord, RecordValueTypeRecord,
        ValueBoundRecord,
    };
    use crate::small_stack::on_small_stack;
    use filament_exact::{Integer, Presence, Quantity, Rational, UnitId};
    use ix_trace_rs::trace;

    fn declared(label: &str) -> DeclarationKey {
        DeclarationKey::fixture(label)
    }

    // ---- violation_at -------------------------------------------------

    /// The old recursive body of [`violation_at`].
    fn violation_at_recursive(
        bound: &MemberBound,
        value: &Value,
        rest: &[String],
        types: &TypeEnvironment,
    ) -> Option<Vec<PathStep>> {
        let below = |step: PathStep, path: Option<Vec<PathStep>>| {
            path.map(|mut path| {
                path.insert(0, step);
                path
            })
        };
        match value {
            Value::Collection(collection) => {
                collection
                    .elements()
                    .iter()
                    .enumerate()
                    .find_map(|(index, element)| {
                        below(
                            PathStep::Index(index),
                            violation_at_recursive(bound, element, rest, types),
                        )
                    })
            }
            Value::Option(option) => below(
                PathStep::OptionValue,
                violation_at_recursive(bound, option.payload()?, rest, types),
            ),
            Value::Map(map) => map
                .entries()
                .iter()
                .enumerate()
                .find_map(|(index, (_, held))| {
                    below(
                        PathStep::Index(index),
                        violation_at_recursive(bound, held, rest, types),
                    )
                }),
            Value::Composite(composite) => {
                let (name, rest) = rest.split_first()?;
                let (slot, step) = match types.composite(composite.declaration().clone())?.shape() {
                    CompositeShape::Record(fields) => (
                        fields.iter().position(|field| field.name() == name)?,
                        PathStep::Field(name.clone()),
                    ),
                    CompositeShape::Tuple(_) => {
                        let slot = name.parse().ok()?;
                        (slot, PathStep::Index(slot))
                    }
                    CompositeShape::Union(_) => return None,
                };
                let filament_exact::FieldValue::Present(inner) = composite.slots().get(slot)?
                else {
                    return None;
                };
                below(step, violation_at_recursive(bound, inner, rest, types))
            }
            value => (rest.is_empty() && !bound.admits(value)).then(Vec::new),
        }
    }

    fn upper_bound() -> MemberBound {
        MemberBound {
            member: declared("member"),
            path: Vec::new(),
            constraint: declared("constraint"),
            upper: true,
            bound: Rational::from_integer(Integer::from(5_i64)),
        }
    }

    fn quantity(magnitude: i64) -> Value {
        Value::Quantity(Quantity::new(
            Rational::from_integer(Integer::from(magnitude)),
            UnitId::declared(
                filament_exact::NodeKey::new(
                    "fixture".to_owned(),
                    vec![filament_exact::PathSegment::Text("unit".to_owned())],
                    0,
                )
                .expect("a fixture key"),
            ),
        ))
    }

    fn option_of(value: Value) -> Value {
        filament_exact::OptionValue::from_admitted(ValueType::Boolean, Some(value))
    }

    fn sequence_of(elements: Vec<Value>) -> Value {
        let (bounds, storage) = fsl_semantics_value::test_context::context();
        filament_exact::form_collection(
            &filament_exact::CollectionType::new(
                filament_exact::CollectionKind::Sequence,
                ValueType::Boolean,
                None,
            ),
            elements,
            &bounds,
            &storage,
        )
        .completed()
        .expect("a test sequence")
    }

    /// A map of `false` to `first` and `true` to `second`.
    fn map_of(first: Value, second: Value) -> Value {
        filament_exact::from_admitted_map(
            filament_exact::MapType::new(ValueType::Boolean, ValueType::Boolean, None)
                .expect("a Boolean key does not nest"),
            vec![
                (Value::Boolean(false), first),
                (Value::Boolean(true), second),
            ],
        )
        .expect("the keys are distinct Booleans")
    }

    /// Every value of nesting up to `depth`: quantities within and over the
    /// bound, an absent and a present option, and sequences of up to three
    /// elements.
    fn values(depth: usize) -> Vec<Value> {
        let mut found = vec![
            quantity(1),
            quantity(9),
            Value::Boolean(true),
            filament_exact::OptionValue::from_admitted(ValueType::Boolean, None),
        ];
        if depth == 0 {
            return found;
        }
        let inner = values(depth - 1);
        for first in &inner {
            found.push(option_of(first.clone()));
            found.push(sequence_of(vec![first.clone()]));
            for second in &inner {
                found.push(map_of(first.clone(), second.clone()));
                found.push(sequence_of(vec![first.clone(), second.clone()]));
                for third in inner.iter().take(5) {
                    found.push(sequence_of(vec![
                        first.clone(),
                        second.clone(),
                        third.clone(),
                    ]));
                }
            }
        }
        found
    }

    /// FR-356-AC-11: the walk of `violation_at` returns the first violation
    /// and its path as the recursive body did, on every value of nesting two
    /// (several violations where the second must not win, options with no
    /// payload, a path left to walk below a quantity).
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_violation_at_matches_recursive() {
        let (bound, types) = (upper_bound(), TypeEnvironment::default());
        let (mut hits, mut misses) = (0_usize, 0_usize);
        for value in values(2) {
            for rest in [vec![], vec!["field".to_owned()]] {
                let walked = violation_at(&bound, &value, &rest, &types);
                assert_eq!(
                    walked,
                    violation_at_recursive(&bound, &value, &rest, &types)
                );
                if walked.is_some() {
                    hits += 1;
                } else {
                    misses += 1;
                }
            }
        }
        assert!(hits > 1_000 && misses > 1_000, "{hits} {misses}");

        // The Composite arm: a record `R` (fields `a`, `b`), a tuple `T`
        // (two positions) and a composite `X` its environment does not
        // declare, over slots absent, null or holding a quantity, a nested
        // composite or an option of one, read along paths that name fields,
        // positions, nothing, or what is not there.
        let node = |label: &str| {
            filament_exact::NodeKey::new(
                "fixture".to_owned(),
                vec![filament_exact::PathSegment::Text(label.to_owned())],
                0,
            )
            .expect("a fixture key")
        };
        let field = |name: &str| {
            filament_semantic_value::declaration::FieldDeclaration::new(
                name,
                ValueType::Boolean,
                Presence::Required,
            )
        };
        let types = TypeEnvironment::new(
            [
                filament_semantic_value::declaration::CompositeDeclaration::new(
                    node("R"),
                    "R",
                    CompositeShape::Record(vec![field("a"), field("b")]),
                ),
                filament_semantic_value::declaration::CompositeDeclaration::new(
                    node("T"),
                    "T",
                    CompositeShape::Tuple(vec![ValueType::Boolean, ValueType::Boolean]),
                ),
                filament_semantic_value::declaration::CompositeDeclaration::new(
                    node("U"),
                    "U",
                    CompositeShape::Union(vec![
                        filament_semantic_value::declaration::UnionMemberDeclaration::resolved(
                            filament_exact::Identifier::new("m").expect("an identifier"),
                            vec![ValueType::Boolean],
                        ),
                    ]),
                ),
            ],
            [],
        )
        .expect("the environment admits");
        let composite = |label: &str, first: filament_exact::FieldValue, second| {
            filament_exact::from_admitted_slots(node(label), vec![first, second].into_boxed_slice())
        };
        let present = filament_exact::FieldValue::Present;
        let below = vec![
            quantity(1),
            quantity(9),
            composite("R", present(quantity(9)), present(quantity(1))),
            option_of(composite("T", present(quantity(1)), present(quantity(9)))),
        ];
        let slots: Vec<filament_exact::FieldValue> = [
            filament_exact::FieldValue::Absent,
            filament_exact::FieldValue::Null,
        ]
        .into_iter()
        .chain(below.into_iter().map(present))
        .collect();
        let paths: [&[&str]; 8] = [
            &[],
            &["a"],
            &["b"],
            &["0"],
            &["1"],
            &["a", "b"],
            &["0", "a"],
            &["c"],
        ];
        let (mut composite_hits, mut composite_misses) = (0_usize, 0_usize);
        for label in ["R", "T", "U", "X"] {
            for first in &slots {
                for second in &slots {
                    let value = composite(label, first.clone(), second.clone());
                    for rest in paths {
                        let rest: Vec<String> =
                            rest.iter().map(|name| (*name).to_owned()).collect();
                        let walked = violation_at(&bound, &value, &rest, &types);
                        assert_eq!(
                            walked,
                            violation_at_recursive(&bound, &value, &rest, &types),
                            "{label} {rest:?}"
                        );
                        if walked.is_some() {
                            composite_hits += 1;
                        } else {
                            composite_misses += 1;
                        }
                    }
                }
            }
        }
        assert!(
            composite_hits > 20 && composite_misses > 100,
            "{composite_hits} {composite_misses}"
        );
        // A union composite reads as no violation, below any path, in the
        // old body and in the walk alike: its payload is never entered.
        let union = composite("U", present(quantity(9)), present(quantity(9)));
        for rest in [vec![], vec!["m".to_owned()], vec!["0".to_owned()]] {
            assert_eq!(violation_at(&bound, &union, &rest, &types), None);
            assert_eq!(violation_at_recursive(&bound, &union, &rest, &types), None);
        }
        // A map reports the position of the entry (entries ascend by key).
        let map = map_of(quantity(1), quantity(9));
        assert_eq!(
            violation_at(&bound, &map, &[], &types),
            Some(vec![PathStep::Index(1)])
        );
    }

    /// FR-356-AC-11: the violation at the bottom of an option and sequence
    /// nesting 100,000 levels deep is found on a 512 KiB stack, with its
    /// whole path (the path is built once, at the hit).
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_violation_at_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let mut value = quantity(9);
            for level in 0..DEPTH {
                value = if level % 2 == 0 {
                    option_of(value)
                } else {
                    sequence_of(vec![value])
                };
            }
            let path = violation_at(&upper_bound(), &value, &[], &TypeEnvironment::default())
                .expect("the quantity violates the bound");
            assert_eq!(path.len(), DEPTH);
            assert_eq!(path[0], PathStep::Index(0));
            assert_eq!(path[DEPTH - 1], PathStep::OptionValue);
        });
    }

    // ---- Walk::member -------------------------------------------------

    /// The old recursive body of [`Walk::member`].
    fn member_recursive<'r>(
        walk: &Walk<'r>,
        member: &DeclarationKey,
        value_type: &ValueTypeRef,
        path: &mut Vec<String>,
        bounds: &mut Vec<MemberBound>,
    ) {
        let mut aliases = Vec::new();
        let mut value_type = value_type;
        let mut steps = 0_usize;
        while let ValueTypeRef::Package(key) = value_type {
            steps += 1;
            if steps > walk.records.len() {
                return;
            }
            let Some((&key, &record)) = walk.by_key.get_key_value(key) else {
                return;
            };
            value_type = match record {
                DomainPackageRecord::AliasType(alias) => {
                    aliases.push(key);
                    &alias.target
                }
                DomainPackageRecord::SequenceType(sequence) => &sequence.items,
                DomainPackageRecord::OptionType(option) => &option.inner,
                DomainPackageRecord::MapType(map) => &map.values,
                DomainPackageRecord::RecordValueType(_) | DomainPackageRecord::EventType(_)
                    if walk.into_records && path.len() < walk.records.len() =>
                {
                    for (name, field) in walk.record_fields(key) {
                        path.push(name.to_owned());
                        member_recursive(walk, member, &field.value_type, path, bounds);
                        path.pop();
                    }
                    return;
                }
                _ => return,
            };
        }
        let ValueTypeRef::Unit(unit) = value_type else {
            return;
        };
        for record in walk.records {
            let DomainPackageRecord::ValueBound(bound) = record else {
                continue;
            };
            let applies = match &bound.alias {
                Some(alias) => aliases.contains(&alias),
                None => bound.target == ValueTypeRef::Unit(unit.clone()),
            };
            if applies {
                bounds.push(MemberBound {
                    member: member.clone(),
                    path: path.clone(),
                    constraint: bound.key.clone(),
                    upper: bound.upper,
                    bound: bound.value.clone(),
                });
            }
        }
    }

    fn one() -> Multiplicity {
        Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        }
    }

    fn field(
        owner: &DeclarationKey,
        index: usize,
        value_type: ValueTypeRef,
    ) -> DomainPackageRecord {
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: declared(&format!("{}/f{index}", owner.node)),
            owner: owner.clone(),
            value_type,
            multiplicity: one(),
            presence: Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: index,
        })
    }

    fn record(key: &DeclarationKey) -> DomainPackageRecord {
        DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
            key: key.clone(),
            identity_fields: Vec::new(),
            supertypes: Vec::new(),
        })
    }

    fn bounds_on_unit(alias: Option<DeclarationKey>) -> DomainPackageRecord {
        DomainPackageRecord::ValueBound(ValueBoundRecord {
            key: declared(if alias.is_some() {
                "bound/alias"
            } else {
                "bound/unit"
            }),
            owner: declared("owner"),
            alias,
            target: ValueTypeRef::Unit("u".to_owned()),
            upper: true,
            value: Rational::from_integer(Integer::from(5_i64)),
        })
    }

    /// The records one choice (0..16) declares for `key`, over the targets
    /// `A`, `B`, `C` and the unit: an alias, an option, a map, or a record
    /// with one field or with two fields (the second a unit).
    fn declare(
        key: &DeclarationKey,
        choice: usize,
        targets: &[ValueTypeRef],
    ) -> Vec<DomainPackageRecord> {
        let target = targets[choice % 4].clone();
        match choice / 4 {
            0 => vec![DomainPackageRecord::AliasType(AliasTypeRecord {
                key: key.clone(),
                target,
            })],
            1 => vec![DomainPackageRecord::OptionType(OptionTypeRecord {
                key: key.clone(),
                inner: target,
            })],
            2 => vec![DomainPackageRecord::MapType(MapTypeRecord {
                key: key.clone(),
                keys: ValueTypeRef::Unit("k".to_owned()),
                values: target,
                lower: 0,
                upper: None,
            })],
            _ => vec![
                record(key),
                field(key, 0, target),
                field(key, 1, ValueTypeRef::Unit("u".to_owned())),
            ],
        }
    }

    /// FR-356-AC-11: the walk of `Walk::member` collects the bounds the
    /// recursive body collected, in the same order, and leaves `path` as it
    /// found it, over every package of three types (each an alias, an
    /// option, a map or a record, over any of the three and the unit,
    /// cycles included), from each type and the unit, with and without
    /// reaching into records.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_state_member_matches_recursive() {
        let keys = [declared("A"), declared("B"), declared("C")];
        let targets: Vec<ValueTypeRef> = keys
            .iter()
            .map(|key| ValueTypeRef::Package(key.clone()))
            .chain([ValueTypeRef::Unit("u".to_owned())])
            .collect();
        let (mut with_bounds, mut without) = (0_usize, 0_usize);
        for code in 0..16_usize.pow(3) {
            let mut records = vec![bounds_on_unit(None), bounds_on_unit(Some(keys[0].clone()))];
            for (index, key) in keys.iter().enumerate() {
                records.extend(declare(key, (code >> (4 * index)) & 15, &targets));
            }
            for into_records in [true, false] {
                let walk = Walk::new(&records, into_records);
                for start in &targets {
                    let (mut walked_path, mut recursed_path) =
                        (vec!["root".to_owned()], vec!["root".to_owned()]);
                    let (mut walked, mut recursed) = (Vec::new(), Vec::new());
                    walk.member(&declared("m"), start, &mut walked_path, &mut walked);
                    member_recursive(
                        &walk,
                        &declared("m"),
                        start,
                        &mut recursed_path,
                        &mut recursed,
                    );
                    assert_eq!(walked, recursed, "{code} {into_records} {start:?}");
                    assert_eq!(walked_path, recursed_path);
                    if walked.is_empty() {
                        without += 1;
                    } else {
                        with_bounds += 1;
                    }
                }
            }
        }
        assert!(
            with_bounds > 1_000 && without > 1_000,
            "{with_bounds} {without}"
        );
    }

    /// FR-356-AC-11: a record chain 100,000 types deep (each holding the
    /// next in a field, the last a unit) is read to its unit on a 512 KiB
    /// stack, with the bound at the full path.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_state_member_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let keys: Vec<DeclarationKey> =
                (0..=DEPTH).map(|i| declared(&format!("R{i}"))).collect();
            let mut records = vec![bounds_on_unit(None)];
            for (index, key) in keys.iter().enumerate() {
                records.push(record(key));
                let held = if index == DEPTH {
                    ValueTypeRef::Unit("u".to_owned())
                } else {
                    ValueTypeRef::Package(keys[index + 1].clone())
                };
                records.push(field(key, 0, held));
            }
            let walk = Walk::new(&records, true);
            let (mut path, mut bounds) = (Vec::new(), Vec::new());
            walk.member(
                &declared("m"),
                &ValueTypeRef::Package(keys[0].clone()),
                &mut path,
                &mut bounds,
            );
            assert!(path.is_empty());
            assert_eq!(bounds.len(), 1);
            assert_eq!(bounds[0].path.len(), DEPTH + 1);
        });
    }
}
