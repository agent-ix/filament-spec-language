// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use filament_exact::{Origin, Rational, StorageClass, ValueLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// Bounds and a storage owner generous enough for every test input.
pub(super) fn limits() -> (Bounds, StorageBudget) {
    let values = ValueLimits {
        integer_bits: 1 << 16,
        decimal_digits: 1 << 16,
        scale_expansion: 1 << 16,
        text_input_bytes: 1 << 20,
        text_scalars: 1 << 20,
        normalized_scalars: 1 << 20,
        unit_edges: 1 << 16,
        value_occurrences: 1 << 24,
    };
    (
        Bounds::new(values, filament_exact::Cancel::new()),
        StorageBudget::new(StorageClass::Workspace, 1 << 30),
    )
}

/// Constructors for the Exact values the tests build, under the test bounds.
#[derive(Clone, Copy)]
pub(super) struct Kit<'b> {
    pub(super) bounds: &'b Bounds,
    pub(super) storage: &'b StorageBudget,
}

impl<'b> Kit<'b> {
    pub(super) fn of(bounds: &'b Bounds, storage: &'b StorageBudget) -> Self {
        Self { bounds, storage }
    }

    pub(super) fn keys(&self) -> OriginalKeys<'_> {
        OriginalKeys {
            bounds: self.bounds,
            storage: self.storage,
        }
    }

    pub(super) fn node_key(
        &self,
        package: &str,
        path: Vec<filament_exact::PathSegment>,
        ordinal: u64,
    ) -> NodeKey {
        fsl_semantics::check::structural_node_key(package, path, ordinal, self.bounds, self.storage)
            .unwrap()
    }

    fn origin(&self, role: &str, ordinal: u64) -> Origin {
        crate::exact::origin(role, ordinal, self.bounds, self.storage).unwrap()
    }

    fn location(&self, node: NodeKey, origin: Origin) -> Location {
        Location::construct(node, origin, self.bounds, self.storage).unwrap()
    }

    fn integer_interval(&self, lower: i64, upper: i64) -> IntegerInterval {
        IntegerInterval::construct(
            Integer::from(lower),
            Integer::from(upper),
            self.bounds,
            self.storage,
        )
        .unwrap()
    }

    fn rational_domain(
        &self,
        numerator: IntegerInterval,
        denominator: IntegerInterval,
    ) -> RationalDomain {
        RationalDomain::construct(numerator, denominator, self.bounds, self.storage).unwrap()
    }

    fn rational(&self, numerator: i64, denominator: i64) -> Rational {
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            self.bounds,
            self.storage,
        )
        .unwrap()
    }

    fn decimal(
        &self,
        lower: i64,
        upper: i64,
        min_scale: u64,
        max_scale: u64,
        rounding: RoundingMode,
    ) -> DecimalType {
        DecimalType::from_bounds(
            Integer::from(lower),
            Integer::from(upper),
            min_scale,
            max_scale,
            rounding,
            self.bounds,
            self.storage,
        )
        .unwrap()
        .unwrap()
    }

    fn compound(&self, terms: Vec<(NodeKey, Integer)>) -> UnitId {
        UnitId::from_compound_terms(terms, self.bounds, self.storage).unwrap()
    }

    fn variant(&self, owner: NodeKey, case: &str) -> VariantId {
        VariantId::construct(owner, case.to_owned(), self.bounds, self.storage).unwrap()
    }

    fn enum_shape(&self, ordered: bool, variants: Vec<VariantId>) -> EnumShape {
        EnumShape::construct(ordered, variants, self.bounds, self.storage).unwrap()
    }

    fn original(&self, package: &str, node: &str) -> OriginalDeclarationKey {
        crate::exact::original_key(package, node, self.bounds, self.storage).unwrap()
    }

    fn effective(
        &self,
        owner: Option<&EffectiveId>,
        original: OriginalDeclarationKey,
    ) -> EffectiveId {
        crate::exact::effective_id(owner, original, self.bounds, self.storage).unwrap()
    }

    pub(super) fn option(&self, payload: ValueType) -> ValueType {
        ValueType::option(payload, self.bounds, self.storage).unwrap()
    }

    pub(super) fn collection(&self, collection: CollectionType) -> ValueType {
        ValueType::collection(collection, self.bounds, self.storage).unwrap()
    }

    pub(super) fn map(&self, map: MapType) -> ValueType {
        ValueType::map(map, self.bounds, self.storage).unwrap()
    }

    fn carried(&self, carried: CarriedQuantityType) -> ValueType {
        ValueType::carried_quantity(carried, self.bounds, self.storage).unwrap()
    }

    fn bounded(&self, unit: UnitId, min: Option<Quantity>, max: Option<Quantity>) -> ValueType {
        let bounded =
            BoundedQuantityType::construct(unit, min, max, self.bounds, self.storage).unwrap();
        ValueType::bounded_quantity(bounded, self.bounds, self.storage).unwrap()
    }

    fn copy(&self, value: &ValueType) -> ValueType {
        value.checked_copy(self.bounds, self.storage).unwrap()
    }
}

fn id(name: &str) -> CheckedNodeId {
    serde_json::from_value(json!({ "package": "p", "path": [name], "ordinal": 0 })).unwrap()
}

/// Joins over the nodes `E` (an equality application), `U` and `V`.
fn joins<'b>(
    bounds: &'b Bounds,
    storage: &'b StorageBudget,
) -> (Joins<'b>, BTreeMap<&'static str, NodeKey>) {
    let ids = ["E", "U", "V"].map(id);
    let graph = crate::wire_id::WireGraph::new(ids.iter(), bounds, storage).unwrap();
    let mut joins = Joins {
        ids: BTreeMap::new(),
        keys: BTreeMap::new(),
        equality: BTreeSet::from([id("E")]),
        bounds,
        storage,
    };
    let mut named = BTreeMap::new();
    for (name, node) in [("E", id("E")), ("U", id("U")), ("V", id("V"))] {
        let key = graph.key(&node, bounds, storage).unwrap();
        joins.ids.insert(key.clone(), node.clone());
        joins.keys.insert(node, key.clone());
        named.insert(name, key);
    }
    (joins, named)
}

fn entry() -> CheckedSourceMapEntry {
    serde_json::from_value(json!({
        "node_id": { "package": "p", "path": ["E"], "ordinal": 0 },
        "role": "expression", "ordinal": 0,
        "regions": [{ "source": { "authority": "a", "identity": "s" }, "start": 4, "end": 9 }]
    }))
    .unwrap()
}

fn occurrence() -> CheckedOccurrence {
    serde_json::from_value(json!({ "role": "expression", "ordinal": 0 })).unwrap()
}

fn fact_row(
    keys: &BTreeMap<&str, NodeKey>,
    value_type: Option<ValueType>,
    fact: EqualityFactWitness,
) -> SelectedEqualityFactRow {
    SelectedEqualityFactRow {
        application: keys["E"].clone(),
        checked_application: id("E"),
        occurrence: occurrence(),
        source_map_entry: entry(),
        structural_key: keys["E"].clone(),
        structural_node: id("E"),
        owner: Some(CheckedNodeOwner::Source {
            authority: "a".into(),
            identity: "s".into(),
        }),
        value_type: value_type.map(Arc::new),
        fact,
    }
}

fn vector_rows(kit: Kit<'_>, keys: &BTreeMap<&str, NodeKey>) -> ReadEqualityRows {
    ReadEqualityRows {
        package: "p".to_owned(),
        applications: vec![SelectedEqualityApplicationRow::new(
            id("E"),
            occurrence(),
            entry(),
            keys["E"].clone(),
            kit.location(keys["E"].clone(), kit.origin("expression", 0)),
        )],
        facts: vec![fact_row(
            keys,
            Some(ValueType::String),
            EqualityFactWitness::OperandType {
                position: 0,
                role: EqualityOperandTypeRole::Source,
            },
        )],
        source_units: vec![SelectedSourceUnitRow::new(
            id("U"),
            "a",
            "s",
            vec!["U".into()],
            UnitId::Declared(keys["U"].clone()),
        )],
    }
}

/// The vector FR-531 "The equality file" states, read from the spec.
fn vector() -> Vec<u8> {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../spec/functional");
    let path = std::fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .find(|path| {
            path.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("FR-531-"))
        })
        .unwrap();
    let text = std::fs::read_to_string(path).unwrap();
    let start = text
        .find("```\n{\n  \"format\": \"filament.checked-handoff.equality/1\"")
        .unwrap()
        + 4;
    let end = start + text[start..].find("\n```").unwrap() + 1;
    text.as_bytes()[start..end].to_vec()
}

/// FR-531-AC-17: the encoding of the vector's rows equals its bytes and
/// reading them returns the rows.
#[trace("FR-531-AC-17", "TC-1331")]
#[test]
fn the_vector_rows_encode_to_the_vector_bytes_and_read_back() {
    let (bounds, storage) = limits();
    let kit = Kit::of(&bounds, &storage);
    let (joins, keys) = joins(&bounds, &storage);
    let rows = vector_rows(kit, &keys);
    let bytes = rows.encode(&joins).unwrap();
    assert_eq!(
        String::from_utf8(bytes.clone()).unwrap(),
        String::from_utf8(vector()).unwrap()
    );
    assert_eq!(ReadEqualityRows::decode(&bytes, "p", &joins).unwrap(), rows);
}

/// FSpec FR-181's equality type form retains the ClockReference scalar.
#[test]
fn a_clock_place_reference_type_roundtrips() {
    let (bounds, storage) = limits();
    let kit = Kit::of(&bounds, &storage);
    let keys = kit.keys();
    let encoded = value_type(&keys, &ValueType::ClockReference)
        .expect("clock-place reference has an equality-file form");
    assert_eq!(encoded, object(vec![("kind", text("clock_reference"))]));
    assert_eq!(
        value_type_from(&keys, &encoded).expect("typed value type reads back"),
        ValueType::ClockReference
    );
}

fn every_value_type(kit: Kit<'_>, keys: &BTreeMap<&str, NodeKey>) -> Vec<ValueType> {
    let int = |lo: i64, hi: i64| kit.integer_interval(lo, hi);
    let unit = kit.compound(vec![(keys["U"].clone(), Integer::from(-2_i64))]);
    let element = kit.option(ValueType::String);
    vec![
        ValueType::Boolean,
        ValueType::Integer,
        ValueType::String,
        ValueType::Uuid,
        ValueType::Timestamp,
        ValueType::ClockReference,
        ValueType::Int(int(-5, 7)),
        ValueType::Rational(kit.rational_domain(int(-3, 3), int(1, 9))),
        ValueType::Decimal(kit.decimal(0, 99, 1, 4, RoundingMode::NearestEven)),
        ValueType::Float(FloatType::new(
            IeeeWidth::Binary32,
            RoundingMode::TowardZero,
        )),
        ValueType::Quantity(unit),
        ValueType::Quantity(UnitId::Declared(keys["U"].clone())),
        ValueType::Text(TextType::new(1, 8, TextProfile::Nfkc).unwrap()),
        ValueType::Enum(kit.enum_shape(
            true,
            vec![
                kit.variant(keys["V"].clone(), "on"),
                kit.variant(keys["V"].clone(), "off"),
            ],
        )),
        kit.copy(&element),
        ValueType::Composite(keys["V"].clone()),
        kit.collection(CollectionType::new(
            CollectionKind::Bag,
            element,
            CardinalityBound::new(1, 4).ok(),
        )),
        kit.collection(CollectionType::new(
            CollectionKind::Set,
            ValueType::Integer,
            None,
        )),
        ValueType::Reference(kit.effective(
            Some(&kit.effective(None, kit.original("m", "root"))),
            kit.original("m", "member"),
        )),
        ValueType::Population(Some(3)),
        ValueType::Population(None),
    ]
}

#[trace("TC-1331", "FR-531-AC-19")]
#[test]
fn original_value_types_round_trip_without_a_graph_key_substitution() {
    let (bounds, storage) = limits();
    let kit = Kit::of(&bounds, &storage);
    let (_, mut keys) = joins(&bounds, &storage);
    keys.insert(
        "U",
        kit.node_key(
            "original-owner",
            vec![filament_exact::PathSegment::Text("unit".into())],
            17,
        ),
    );
    keys.insert(
        "V",
        kit.node_key(
            "original-owner",
            vec![filament_exact::PathSegment::Text("record".into())],
            23,
        ),
    );
    let unit = UnitId::Declared(keys["U"].clone());
    let mut types = every_value_type(kit, &keys);
    types.extend([
        kit.carried(CarriedQuantityType::new(
            unit.clone(),
            QuantityCarrier::Decimal(kit.decimal(0, 20, 0, 2, RoundingMode::Exact)),
        )),
        kit.bounded(
            unit.clone(),
            Some(Quantity::new(kit.rational(0, 1), unit.clone())),
            Some(Quantity::new(kit.rational(5, 1), unit)),
        ),
        kit.map(
            MapType::new(
                ValueType::String,
                ValueType::Composite(keys["V"].clone()),
                Some(CardinalityBound::new(0, 2).unwrap()),
            )
            .unwrap(),
        ),
    ]);
    for wanted in types {
        let wire =
            OriginalValueType::of(&wanted, &bounds, &storage).expect("the Exact type encodes");
        let bytes = serde_json::to_vec(&wire).unwrap();
        let read: OriginalValueType = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(read.value(&bounds, &storage).unwrap(), wanted);
        assert_eq!(serde_json::to_vec(&read).unwrap(), bytes);
    }
    let wire = serde_json::to_value(
        OriginalValueType::of(&ValueType::Composite(keys["V"].clone()), &bounds, &storage).unwrap(),
    )
    .unwrap();
    assert_eq!(
        wire["node"],
        fsl_foundation::node_wire::node_key_to_json(&keys["V"], &bounds, &storage).unwrap()
    );
    let mut bad = wire;
    bad["node"]["extra"] = json!(true);
    let decoded: OriginalValueType = serde_json::from_value(bad).unwrap();
    assert!(decoded.value(&bounds, &storage).is_err());
    let bad: OriginalValueType = serde_json::from_value(json!({"kind":"carried_quantity", "unit":{"kind":"declared", "node": fsl_foundation::node_wire::node_key_to_json(&keys["U"], &bounds, &storage).unwrap()}, "carrier":{"kind":"decimal","lower":"0","upper":"5","min_scale":"not-a-number","max_scale":4294967295_u64,"rounding":"exact"}})).unwrap();
    assert!(
        bad.value(&bounds, &storage).is_err(),
        "a malformed scale must not clamp to an accepted type"
    );
}

#[trace("TC-1331", "FR-531-AC-19", "FR-531-AC-20")]
#[test]
fn original_identity_nesting_has_the_same_finite_write_and_read_boundary() {
    let (bounds, storage) = limits();
    let kit = Kit::of(&bounds, &storage);
    let mut key = kit.node_key(
        "original",
        vec![filament_exact::PathSegment::Text("leaf".into())],
        0,
    );
    for ordinal in 1..32 {
        key = kit.node_key(
            "original",
            vec![filament_exact::PathSegment::Node(key)],
            ordinal as u64,
        );
    }
    let encoded =
        OriginalNodeKey::of(&key, &bounds, &storage).expect("the documented nesting bound encodes");
    assert_eq!(encoded.key(&bounds, &storage).unwrap(), key);
    let value =
        OriginalValueType::of(&ValueType::Composite(key.clone()), &bounds, &storage).unwrap();
    assert_eq!(
        value.value(&bounds, &storage).unwrap(),
        ValueType::Composite(key.clone())
    );
    let over = kit.node_key("original", vec![filament_exact::PathSegment::Node(key)], 0);
    assert!(OriginalNodeKey::of(&over, &bounds, &storage).is_err());
    assert!(OriginalValueType::of(&ValueType::Composite(over.clone()), &bounds, &storage).is_err());
    let text = fsl_foundation::node_wire::node_key_to_text(&over, &bounds, &storage).unwrap();
    let parsed: OriginalNodeKey = serde_json::from_str(&text).unwrap();
    assert!(parsed.key(&bounds, &storage).is_err());
}

/// FR-531-AC-17: a row of every fact tag, every value-type tag, every
/// owner kind and a compound unit id writes then reads back equal, and a
/// second write is byte-identical.
#[trace("FR-531-AC-17", "TC-1331")]
#[test]
fn every_fact_tag_value_type_owner_and_compound_unit_round_trips() {
    use EqualityFactWitness as F;
    let (bounds, storage) = limits();
    let kit = Kit::of(&bounds, &storage);
    let (joins, keys) = joins(&bounds, &storage);
    let unit = kit.compound(vec![
        (keys["U"].clone(), Integer::from(2_i64)),
        (keys["V"].clone(), Integer::from(-1_i64)),
    ]);
    let rational = |n: &str| CheckedRational {
        numerator: n.into(),
        denominator: "3".into(),
    };
    let facts = vec![
        F::OperandType {
            position: 1,
            role: EqualityOperandTypeRole::ConversionTarget,
        },
        F::Unit {
            unit_id: unit.clone(),
            quantity_type: id("V"),
            operand_position: 0,
            role: EqualityUnitRole::Source,
        },
        F::DimensionDeclaration {
            unit_id: unit.clone(),
            operand_position: 0,
            role: EqualityDimensionRole::CompoundBase,
            ordinal: 2,
        },
        F::DimensionTerm {
            unit_id: unit.clone(),
            operand_position: 0,
            ordinal: 0,
            base: keys["U"].clone(),
            base_node: id("U"),
            exponent: "-2".into(),
        },
        F::ConversionEdge {
            unit_id: unit,
            operand_position: 1,
            ordinal: 0,
            target: keys["V"].clone(),
            target_node: id("V"),
            scale: rational("-5"),
            offset: rational("0"),
        },
        F::TextPlanType {
            position: 0,
            role: EqualityOperandTypeRole::Source,
        },
        F::EnumMember {
            source_declaration: keys["U"].clone(),
            source_declaration_node: id("U"),
            declaration: keys["V"].clone(),
            declaration_node: id("V"),
            member: keys["V"].clone(),
            member_node: id("V"),
            case: "on".into(),
            ordinal: 1,
            ordered: true,
        },
    ];
    let mut rows = vector_rows(kit, &keys);
    rows.facts = every_value_type(kit, &keys)
        .into_iter()
        .map(Some)
        .chain([None])
        .zip(facts.clone().into_iter().cycle())
        .map(|(ty, fact)| fact_row(&keys, ty, fact))
        .chain(facts.into_iter().map(|fact| fact_row(&keys, None, fact)))
        .collect();
    for (index, owner) in [
        None,
        Some(CheckedNodeOwner::ModelRoot {
            identity: "m".into(),
        }),
        Some(CheckedNodeOwner::Model {
            identity: "m".into(),
            node: "n".into(),
        }),
    ]
    .into_iter()
    .enumerate()
    {
        rows.facts[index].owner = owner;
    }
    let bytes = rows.encode(&joins).unwrap();
    assert_eq!(ReadEqualityRows::decode(&bytes, "p", &joins).unwrap(), rows);
    assert_eq!(rows.encode(&joins).unwrap(), bytes);
}

/// FR-531-AC-17: non-canonical rationals and a compound source unit are
/// `Malformed`.
#[trace("FR-531-AC-17", "TC-1331")]
#[test]
fn non_canonical_rationals_and_a_compound_source_unit_are_malformed() {
    use EqualityFactWitness as F;
    let (bounds, storage) = limits();
    let kit = Kit::of(&bounds, &storage);
    let (joins, keys) = joins(&bounds, &storage);
    let edge = |scale: CheckedRational| {
        let mut rows = vector_rows(kit, &keys);
        rows.facts = vec![fact_row(
            &keys,
            None,
            F::ConversionEdge {
                unit_id: UnitId::Declared(keys["U"].clone()),
                operand_position: 0,
                ordinal: 0,
                target: keys["V"].clone(),
                target_node: id("V"),
                scale,
                offset: CheckedRational {
                    numerator: "0".into(),
                    denominator: "1".into(),
                },
            },
        )];
        rows.encode(&joins)
    };
    let good = CheckedRational {
        numerator: "1".into(),
        denominator: "2".into(),
    };
    let good_bytes = edge(good).unwrap();
    assert!(ReadEqualityRows::decode(&good_bytes, "p", &joins).is_ok());
    for (numerator, denominator) in [
        ("+1", "2"),
        ("01", "2"),
        ("-0", "2"),
        ("1", "0"),
        ("1", "-2"),
    ] {
        // The writer refuses what the reader refuses (FND-005) ...
        assert!(
            matches!(
                edge(CheckedRational {
                    numerator: numerator.into(),
                    denominator: denominator.into(),
                }),
                Err(EqualityFileRefusal::Malformed { .. })
            ),
            "write {numerator}/{denominator}"
        );
        // ... and the reader refuses the spelling in a file.
        let text = String::from_utf8(good_bytes.clone())
            .unwrap()
            .replacen(
                "\"numerator\": \"1\"",
                &format!("\"numerator\": \"{numerator}\""),
                1,
            )
            .replacen(
                "\"denominator\": \"2\"",
                &format!("\"denominator\": \"{denominator}\""),
                1,
            );
        assert!(
            matches!(
                ReadEqualityRows::decode(text.as_bytes(), "p", &joins),
                Err(EqualityFileRefusal::Malformed { .. })
            ),
            "read {numerator}/{denominator}"
        );
    }
    let mut compound = vector_rows(kit, &keys);
    compound.source_units[0].unit_id =
        kit.compound(vec![(keys["U"].clone(), Integer::from(1_i64))]);
    assert!(matches!(
        compound.encode(&joins),
        Err(EqualityFileRefusal::Malformed { .. })
    ));
    let mut text: Value = serde_json::from_slice(&vector()).unwrap();
    text["source_units"][0]["unit_id"] = json!({ "kind": "compound", "terms": [] });
    let bytes = serde_json::to_vec(&text).unwrap();
    assert!(matches!(
        ReadEqualityRows::decode(&bytes, "p", &joins),
        Err(EqualityFileRefusal::Malformed { .. })
    ));
}

/// FR-517-AC-22: a row that names a node the package does not hold is
/// refused by the writer's encoding, writing nothing.
#[trace("FR-517-AC-22", "TC-1312")]
#[test]
fn a_row_naming_a_node_the_package_does_not_hold_is_not_encoded() {
    let (bounds, storage) = limits();
    let kit = Kit::of(&bounds, &storage);
    let (joins, keys) = joins(&bounds, &storage);
    let mut rows = vector_rows(kit, &keys);
    let (partial, _) = {
        let mut partial = Joins {
            ids: joins.ids.clone(),
            keys: joins.keys.clone(),
            equality: joins.equality.clone(),
            bounds: joins.bounds,

            storage: joins.storage,
        };
        partial.ids.remove(&keys["U"]);
        (partial, ())
    };
    rows.source_units[0].unit_id = UnitId::Declared(keys["U"].clone());
    assert!(matches!(
        rows.encode(&partial),
        Err(EqualityFileRefusal::Malformed { .. })
    ));
}

/// FR-531-AC-18: the carried-quantity, bounded-quantity and map value
/// types round trip, the example's subtree equals the spec's JSON with its
/// members in order, and a bound in another unit or an unknown carrier tag
/// is `Malformed`.
#[trace("FR-531-AC-18", "TC-1331")]
#[test]
fn quantity_and_map_value_types_encode_as_the_spec_states() {
    let (bounds, storage) = limits();
    let kit = Kit::of(&bounds, &storage);
    let (joins, keys) = joins(&bounds, &storage);
    let unit = UnitId::Declared(keys["U"].clone());
    let quantity = |n: i64, u: &UnitId| Quantity::new(kit.rational(n, 1), u.clone());
    let bounded =
        |min: Option<Quantity>, max: Option<Quantity>| kit.bounded(unit.clone(), min, max);
    let int = |lo: i64, hi: i64| kit.integer_interval(lo, hi);
    let carried = |carrier| kit.carried(CarriedQuantityType::new(unit.clone(), carrier));
    let example = kit.map(
        MapType::new(
            ValueType::String,
            bounded(None, Some(quantity(5, &unit))),
            CardinalityBound::new(0, 4).ok(),
        )
        .unwrap(),
    );
    let types = vec![
        carried(QuantityCarrier::Decimal(kit.decimal(
            0,
            9,
            0,
            2,
            RoundingMode::TowardZero,
        ))),
        carried(QuantityCarrier::Integer {
            domain: int(-3, 3),
            rounding: RoundingMode::NearestAway,
        }),
        carried(QuantityCarrier::Rational(
            kit.rational_domain(int(-1, 1), int(1, 4)),
        )),
        bounded(Some(quantity(-2, &unit)), Some(quantity(5, &unit))),
        bounded(None, None),
        kit.map(MapType::new(ValueType::String, ValueType::String, None).unwrap()),
        kit.map(MapType::new(ValueType::Integer, ValueType::String, None).unwrap()),
        kit.copy(&example),
    ];
    let mut rows = vector_rows(kit, &keys);
    rows.facts = types
        .into_iter()
        .map(|ty| {
            fact_row(
                &keys,
                Some(ty),
                EqualityFactWitness::OperandType {
                    position: 0,
                    role: EqualityOperandTypeRole::Source,
                },
            )
        })
        .collect();
    let bytes = rows.encode(&joins).unwrap();
    assert_eq!(ReadEqualityRows::decode(&bytes, "p", &joins).unwrap(), rows);
    assert_eq!(rows.encode(&joins).unwrap(), bytes);
    let expected: Json = serde_json::from_str(
            r#"{ "kind": "map", "key": { "kind": "string" }, "values": { "kind": "bounded_quantity", "unit": {
              "kind": "declared", "node": { "package": "p", "path": ["U"], "ordinal": 0 } },
              "min": null, "max": { "magnitude": { "numerator": "5", "denominator": "1" },
              "unit": { "kind": "declared", "node": { "package": "p", "path": ["U"], "ordinal": 0 } } } },
              "bound": { "minimum": 0, "maximum": 4 } }"#,
        )
        .unwrap();
    assert_eq!(value_type(&joins, &example).unwrap(), expected);
    // FR-531-AC-18: two maps that differ only by key type name different
    // keys, and a key that nests another type is refused on read.
    let by_key = |key| {
        let map = MapType::new(key, ValueType::Boolean, None).unwrap();
        value_type(&joins, &kit.map(map)).unwrap()
    };
    assert_ne!(by_key(ValueType::String), by_key(ValueType::Integer));
    let nested: Json = serde_json::from_str(
        r#"{ "kind": "map", "key": { "kind": "option", "element": { "kind": "boolean" } },
              "values": { "kind": "boolean" }, "bound": null }"#,
    )
    .unwrap();
    assert!(matches!(
        value_type_from(&joins, &nested),
        Err(Bad::Malformed(_))
    ));
    // A bound in another unit, and a carrier tagged other than the three.
    let text = String::from_utf8(bytes).unwrap();
    let wrong: Json = serde_json::from_str(
            r#"{ "kind": "bounded_quantity", "unit": { "kind": "declared",
              "node": { "package": "p", "path": ["U"], "ordinal": 0 } }, "min": null,
              "max": { "magnitude": { "numerator": "5", "denominator": "1" },
              "unit": { "kind": "declared", "node": { "package": "p", "path": ["V"], "ordinal": 0 } } } }"#,
        )
        .unwrap();
    assert!(matches!(
        value_type_from(&joins, &wrong),
        Err(Bad::Malformed(_))
    ));
    let float = text.replace("\"kind\": \"integer\"", "\"kind\": \"float\"");
    assert_ne!(float, text);
    assert!(matches!(
        ReadEqualityRows::decode(float.as_bytes(), "p", &joins),
        Err(EqualityFileRefusal::Malformed { .. })
    ));
}

/// The bytes allocated to read an identity of `links` declarations.
fn bytes_to_read_effective(links: usize) -> u64 {
    let (bounds, storage) = limits();
    let (joins, _) = joins(&bounds, &storage);
    let link = |level| {
        object(vec![
            ("package", text("p")),
            ("node", text(format!("n{level:06}"))),
        ])
    };
    let json = object(vec![("chain", Json::Array((0..links).map(link).collect()))]);
    let mut read = None;
    let measured = allocation_counter::measure(|| read = effective_from(&joins, &json).ok());
    assert_eq!(read.expect("the chain reads").owner_chain().len(), links);
    measured.bytes_total
}

#[trace("NFR-011-AC-4")]
#[test]
fn reading_an_effective_identity_allocates_in_proportion_to_its_length() {
    let _ = allocation_counter::measure(|| {});
    let (short, long) = (bytes_to_read_effective(256), bytes_to_read_effective(1024));
    assert!(long < 6 * short, "{short} bytes became {long}");
}
