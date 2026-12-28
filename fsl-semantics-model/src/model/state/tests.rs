// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
#[cfg(all(test, not(feature = "test-heavy")))]
mod shared_state_tests {
    use super::{ModelState, StateObject};
    use filament_checked::key::DeclarationKey;
    use filament_exact::{Integer, StorageBox, Value};
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    fn boxed(value: i64) -> StorageBox<Value> {
        let (bounds, storage) = fsl_semantics_value::test_context::context();
        StorageBox::admitted(Value::Integer(Integer::from(value)), &bounds, &storage)
            .expect("a fixture value")
    }

    fn declaration(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "test/shared-state".to_owned(),
            node: node.to_owned(),
        }
    }

    #[test]
    #[trace("FR-120-AC-29", "FR-1070-AC-1")]
    fn projected_observation_preserves_the_first_producer_stop() {
        use crate::model::observation::{AdmissionFailure, DocumentRef};
        use filament_exact::{PhysicalStop, Stop};
        use filament_semantic_value::declaration::TypeEnvironment;

        let (bounds, storage) = fsl_semantics_value::test_context::context();
        let model = super::super::StateModel::from_views(
            [],
            TypeEnvironment::default(),
            Default::default(),
        );
        let document = DocumentRef {
            authority: "test".into(),
            identity: "native-observation".into(),
        };
        let result = model.observation_projected(document, &bounds, &storage, |_| {
            Err(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: 37,
            })
            .into())
        });
        assert!(matches!(
            result,
            Err(AdmissionFailure::Stopped(Stop::Physical(
                PhysicalStop::Allocation {
                    requested_bytes: 37
                }
            )))
        ));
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
                fields: BTreeMap::from([(field.clone(), boxed(value))]),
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
            .insert(field.clone(), boxed(3));
        sibling
            .object_mut(&first_population, "a")
            .expect("a exists")
            .fields
            .insert(field.clone(), boxed(4));
        let value =
            |state: &ModelState| match &*state.populations[&first_population]["a"].fields[&field] {
                Value::Integer(value) => value.to_u64().expect("a small integer"),
                other => panic!("integer field: {other:?}"),
            };
        assert_eq!(value(&parent), 0);
        assert_eq!(value(&first), 3);
        assert_eq!(value(&sibling), 4);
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
    use filament_exact::{Integer, Presence, Quantity, Rational, StorageBox, UnitId};
    use ix_trace_rs::trace;

    /// The test bounds with a builder owner large enough for the 100,000-level
    /// values the deep cases build.
    fn context() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
        let (bounds, _) = fsl_semantics_value::test_context::context();
        (
            bounds,
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 30),
        )
    }

    fn declared(label: &str) -> DeclarationKey {
        DeclarationKey::fixture(label)
    }

    fn rational(value: i64) -> Rational {
        let (bounds, storage) = context();
        Rational::from_parts(
            &Integer::from(value),
            &Integer::from(1_i64),
            &bounds,
            &storage,
        )
        .expect("a fixture rational")
    }

    // ---- violation_at -------------------------------------------------

    /// The old recursive body of [`violation_at`].
    fn violation_at_recursive(
        bound: &MemberBound,
        value: &Value,
        rest: &[String],
    ) -> Option<Vec<PathStep>> {
        let (bounds, storage) = context();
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
                            violation_at_recursive(bound, element, rest),
                        )
                    })
            }
            Value::Option(option) => below(
                PathStep::OptionValue,
                violation_at_recursive(bound, option.payload()?, rest),
            ),
            Value::Map(map) => map
                .entries()
                .iter()
                .enumerate()
                .find_map(|(index, (_, held))| {
                    below(
                        PathStep::Index(index),
                        violation_at_recursive(bound, held, rest),
                    )
                }),
            value => (rest.is_empty() && !bound.admits(value, &bounds, &storage).expect("a bound"))
                .then(Vec::new),
        }
    }

    fn upper_bound() -> MemberBound {
        let (bounds, storage) = context();
        MemberBound {
            member: declared("member"),
            path: Vec::new(),
            constraint: declared("constraint"),
            upper: true,
            bound: StorageBox::admitted(rational(5), &bounds, &storage).expect("a bound"),
        }
    }

    fn quantity(magnitude: i64) -> Value {
        Value::Quantity(Quantity::new(
            rational(magnitude),
            UnitId::Declared(fsl_semantics_value::test_context::simple_key(
                "fixture", "unit",
            )),
        ))
    }

    fn option_of(value: Value) -> Value {
        let (bounds, storage) = context();
        match filament_exact::OptionValue::construct_admitted(
            ValueType::Boolean,
            Some(value),
            &bounds,
            &storage,
        ) {
            filament_exact::Outcome::Completed(value) => value,
            filament_exact::Outcome::Stopped(stop) => panic!("a test option: {stop:?}"),
        }
    }

    fn absent_option() -> Value {
        let (bounds, storage) = context();
        filament_exact::OptionValue::construct_admitted(ValueType::Boolean, None, &bounds, &storage)
            .completed()
            .expect("a test option")
    }

    /// The type every element of a test collection has: an option, since an
    /// option holds any payload the walk is to meet.
    fn element_type() -> ValueType {
        let (bounds, storage) = context();
        ValueType::option(ValueType::Boolean, &bounds, &storage).expect("an option type")
    }

    /// A sequence of the options of `elements`.
    fn sequence_of(elements: Vec<Value>) -> Value {
        let (bounds, storage) = context();
        let elements = elements.into_iter().map(option_of).collect();
        filament_exact::form_collection(
            &filament_exact::CollectionType::new(
                filament_exact::CollectionKind::Sequence,
                element_type(),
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
        let (bounds, storage) = context();
        filament_exact::from_admitted_map(
            filament_exact::MapType::new(ValueType::Boolean, element_type(), None)
                .expect("a Boolean key does not nest"),
            vec![
                (Value::Boolean(false), option_of(first)),
                (Value::Boolean(true), option_of(second)),
            ],
            &bounds,
            &storage,
        )
        .expect("the keys are distinct Booleans")
    }

    /// A value to build afresh each time it is used: kernel values are not
    /// `Clone`, so the enumeration holds their shapes.
    #[derive(Clone, Debug)]
    enum Shape {
        Quantity(i64),
        True,
        Absent,
        Option(Box<Shape>),
        Sequence(Vec<Shape>),
        Map(Box<Shape>, Box<Shape>),
    }

    impl Shape {
        fn build(&self) -> Value {
            match self {
                Self::Quantity(magnitude) => quantity(*magnitude),
                Self::True => Value::Boolean(true),
                Self::Absent => absent_option(),
                Self::Option(inner) => option_of(inner.build()),
                Self::Sequence(items) => sequence_of(items.iter().map(Self::build).collect()),
                Self::Map(first, second) => map_of(first.build(), second.build()),
            }
        }
    }

    /// Every shape of nesting up to `depth`: quantities within and over the
    /// bound, an absent and a present option, and sequences of up to three
    /// elements.
    fn shapes(depth: usize) -> Vec<Shape> {
        let mut found = vec![
            Shape::Quantity(1),
            Shape::Quantity(9),
            Shape::True,
            Shape::Absent,
        ];
        if depth == 0 {
            return found;
        }
        let inner = shapes(depth - 1);
        for first in &inner {
            found.push(Shape::Option(Box::new(first.clone())));
            found.push(Shape::Sequence(vec![first.clone()]));
            for second in &inner {
                found.push(Shape::Map(
                    Box::new(first.clone()),
                    Box::new(second.clone()),
                ));
                found.push(Shape::Sequence(vec![first.clone(), second.clone()]));
                for third in inner.iter().take(5) {
                    found.push(Shape::Sequence(vec![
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
    /// payload, a path left to walk below a quantity). Composite values have
    /// no public slot constructor in the bounded kernel, so the walk's
    /// Composite arm is not enumerated here.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_violation_at_matches_recursive() {
        let (bounds, storage) = context();
        let (bound, types) = (upper_bound(), TypeEnvironment::default());
        let (mut hits, mut misses) = (0_usize, 0_usize);
        for shape in shapes(2) {
            let value = shape.build();
            for rest in [vec![], vec!["field".to_owned()]] {
                let walked = violation_at(&bound, &value, &rest, &types, &bounds, &storage)
                    .expect("the walk completes");
                assert_eq!(walked, violation_at_recursive(&bound, &value, &rest));
                if walked.is_some() {
                    hits += 1;
                } else {
                    misses += 1;
                }
            }
        }
        assert!(hits > 1_000 && misses > 1_000, "{hits} {misses}");

        // A map reports the position of the entry (entries ascend by key).
        let map = map_of(quantity(1), quantity(9));
        assert_eq!(
            violation_at(&bound, &map, &[], &types, &bounds, &storage).expect("the walk completes"),
            Some(vec![PathStep::Index(1), PathStep::OptionValue])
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
            let (bounds, storage) = context();
            let mut value = quantity(9);
            for level in 0..DEPTH {
                value = if level % 2 == 0 {
                    option_of(value)
                } else {
                    sequence_of(vec![value])
                };
            }
            let path = violation_at(
                &upper_bound(),
                &value,
                &[],
                &TypeEnvironment::default(),
                &bounds,
                &storage,
            )
            .expect("the walk completes")
            .expect("the quantity violates the bound");
            // Each sequence level also holds its element in an option.
            assert_eq!(path.len(), DEPTH + DEPTH / 2);
            assert_eq!(path[0], PathStep::Index(0));
            assert_eq!(path[path.len() - 1], PathStep::OptionValue);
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
        let (bounds, storage) = context();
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
            value: StorageBox::admitted(rational(5), &bounds, &storage).expect("a bound"),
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
