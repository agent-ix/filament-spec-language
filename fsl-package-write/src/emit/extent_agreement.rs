// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-440 (ADR-014 §4 "IR's predicate", FR-097-AC-6): FSL's extent
//! classification and IR's `requires-bound` agree over the v2 wire FSL
//! emits.
//!
//! Each fixture record is checked, emitted, read by IR's own v2 reader at
//! the pinned revision (`filament-contract-model`, this crate's `Cargo.toml`) and lowered by IR with `require_bounds` set. FSL classifies
//! the same record type with `family::classify_extent`. IR must report
//! `RequiresBound` exactly when FSL's extent is `Unbounded`, and IR's first
//! unbounded node must be the form FSL named: a collection with no bound, or
//! an `Integer` with no range.
//!
//! IR's `requires-bound` is position-sensitive: a `bounded_domain` over the
//! shared `integer` scalar node does not bound an unranged `Integer` field
//! beside it (`Mixed{n: Integer, k: Int[0, 9]}`), and the `integer` node a
//! bounded collection's `collection_bounds` literals are typed at is not a
//! position (`Flags{xs: Sequence<Boolean>[0, 3]}`). A type in a recursion
//! group requires a bound, so the recursive `RangedTree`, which ADR-014 §4
//! classifies as unbounded by depth, agrees too.
//!
//! A quantity record (`Measure{len: metre}`) is emitted with the `metre`
//! unit and `Length` dimension nodes lowering builds (FR-094), and IR reads
//! and lowers it. FSL classifies it unbounded and unboundable (ADR-014 §4);
//! `tc_440_quantity_extent_agrees_with_ir_requires_bound` asserts that IR's
//! `requires-bound` agrees.
//!
//! **Operation-application records** (FR-097-AC-6). FSL's requirement
//! record is the authority for an operation-application claim's extent.
//! IR's predicate on the application node agrees with it for each record
//! whose roots are all reachable from the node through its operands. A
//! record rooted through a `let`'s bound value, or read only by a guard, is
//! outside that agreement: only its own extent is asserted.

use filament_contract_model::{
    read_checked_package, CheckedNodeId, CheckedNodeTag, CheckedPackageDispatchResult,
    CheckedPackageEvidence, CheckedPackageReadLimits, CheckedPackageV2, CompleteLoweringProfileV2,
    CompleteLoweringRecordV2,
};
use filament_semantic_value::checking::CheckMode;
use serde_json::{json, Value};

use filament_exact::{
    CardinalityBound, CollectionKind, CollectionType, Integer, IntegerInterval, NodeKey,
    PathSegment, Presence, ValueType,
};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
};
use fsl_foundation::bound::DomainKind;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::family::{classify_extent, ClaimExtent};
use ix_trace_rs::trace;

use super::tests::source_metre_units;
use super::tests::{nodes, source, whole_unit, wire};
use super::{emit, CheckedPackage, Emission, OmittedNode};

const LIMIT: u64 = 1_000;

fn int_0_9() -> ValueType {
    let (bounds, storage) = crate::emit::tests::execution();
    ValueType::Int(
        IntegerInterval::construct(
            Integer::from(0_i64),
            Integer::from(9_i64),
            &bounds,
            &storage,
        )
        .expect("ordered endpoints"),
    )
}

fn sequence(element: ValueType, bound: Option<(u64, u64)>) -> ValueType {
    let (bounds, storage) = crate::emit::tests::execution();
    ValueType::collection(
        CollectionType::new(
            CollectionKind::Sequence,
            element,
            bound.map(|(minimum, maximum)| CardinalityBound::new(minimum, maximum).unwrap()),
        ),
        &bounds,
        &storage,
    )
    .expect("the generous fixture allowance admits")
}

fn key(fill: u8) -> NodeKey {
    crate::emit::tests::node_key("pkg", vec![PathSegment::Text(format!("R{fill}"))], 0)
}

fn record(fill: u8, name: &str, fields: Vec<(&str, ValueType)>) -> CompositeDeclaration {
    CompositeDeclaration::new(
        key(fill),
        name,
        CompositeShape::Record(
            fields
                .into_iter()
                .map(|(field, value_type)| {
                    FieldDeclaration::new(field, value_type, Presence::Required)
                })
                .collect(),
        ),
    )
}

/// The fixture records, each with its environment key.
pub(super) fn records() -> Vec<CompositeDeclaration> {
    vec![
        // §10 scenario 2: a collection with no bound.
        record(1, "Bag", vec![("xs", sequence(int_0_9(), None))]),
        // An `Integer` with no range (ADR-014 §9, C-22).
        record(2, "Counter", vec![("n", ValueType::Integer)]),
        // Every position bounded.
        record(
            3,
            "Box",
            vec![("xs", sequence(int_0_9(), Some((0, 3)))), ("k", int_0_9())],
        ),
        // Unbounded through a record it names.
        record(4, "Outer", vec![("bag", ValueType::Composite(key(1)))]),
        // Bounded through a record it names.
        record(5, "Holder", vec![("b", ValueType::Composite(key(3)))]),
        // A bounded collection of unranged integers.
        record(
            6,
            "Ints",
            vec![("xs", sequence(ValueType::Integer, Some((0, 3))))],
        ),
        // A bounded collection of booleans: its bound literals' `integer`
        // node is not a position.
        record(
            7,
            "Flags",
            vec![("xs", sequence(ValueType::Boolean, Some((0, 3))))],
        ),
        // Recursive (FSpec FR-143). The `Int[0, 9]` field covers
        // the bound literals' `integer` node, so only the recursion differs.
        record(
            8,
            "RangedTree",
            vec![
                ("kids", sequence(ValueType::Composite(key(8)), Some((0, 3)))),
                ("k", int_0_9()),
            ],
        ),
        // An unranged integer beside a ranged one.
        record(
            9,
            "Mixed",
            vec![("n", ValueType::Integer), ("k", int_0_9())],
        ),
    ]
}

/// The checked, emitted package holding [`records`], read back by IR's own
/// v2 reader.
fn emitted() -> (TypeEnvironment, Value, Box<CheckedPackageV2>) {
    let types = crate::emit::tests::type_environment(records(), []);
    let (wire, admitted, omitted) = emit_and_read({
        let (bounds, storage) = crate::emit::tests::execution();
        types
            .checked_copy(&bounds, &storage)
            .expect("the types copy")
    });
    assert_eq!(omitted, []);
    (types, wire, admitted)
}

/// Check and emit a package declaring `types`, and read it with IR's v2
/// reader: the wire, IR's package and the emitter's omissions.
fn emit_and_read(types: TypeEnvironment) -> (Value, Box<CheckedPackageV2>, Vec<OmittedNode>) {
    let package = package_declaring(types);
    let emission = emit(
        &package,
        &crate::EmitRequest::new(crate::EmitLimits::fixture()).regions(&whole_unit),
    )
    .expect("the package emits");
    let (wire, admitted) = read_emission(&emission);
    (wire, admitted, emission.omitted().to_vec())
}

/// The checked, linked package declaring `types`.
pub(super) fn package_declaring(types: TypeEnvironment) -> CheckedPackage {
    let mut declarations = PackageDeclarations::new(
        source(),
        "pkg",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = types;
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the fixture records check"),
    )
}

/// IR's v2 reading of `emission`, with its wire.
fn read_emission(emission: &Emission) -> (Value, Box<CheckedPackageV2>) {
    let wire = wire(emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    let result = read_checked_package(
        emission.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
    );
    let CheckedPackageDispatchResult::AdmittedV2(admitted) = result else {
        panic!("IR admits the emitted package: {result:?}");
    };
    (wire, admitted)
}

/// The written node declaring `name`, as IR's node id and FSL's node key.
fn declared(wire: &Value, name: &str) -> (CheckedNodeId, NodeKey) {
    let node = nodes(wire)
        .iter()
        .find(|node| node["declaration"]["qualified_name"] == json!([name]))
        .unwrap_or_else(|| panic!("{name} is written"));
    (wire_id(&node["node_id"]), wire_key(wire, &node["node_id"]))
}

/// The wire id `id` as IR's node id.
fn wire_id(id: &Value) -> CheckedNodeId {
    serde_json::from_str(&id.to_string()).expect("a wire node id")
}

/// The structural key of `id`, a wire id `wire` holds.
fn wire_key(wire: &Value, id: &Value) -> NodeKey {
    let (bounds, storage) = crate::emit::tests::execution();
    crate::wire_id::WireGraph::of_package_value(wire, &bounds, &storage)
        .unwrap()
        .key_of_value(id, &bounds, &storage)
        .expect("a structural node id")
}

/// The written node with id `id`.
fn node_by_id<'w>(wire: &'w Value, id: &CheckedNodeId) -> &'w Value {
    let wanted = serde_json::to_value(id).expect("a node id serialises");
    nodes(wire)
        .iter()
        .find(|node| node["node_id"] == wanted)
        .unwrap_or_else(|| panic!("{id:?} is written"))
}

/// The structural wire form of `key`.
fn node_ref(key: &NodeKey) -> Value {
    let (bounds, storage) = crate::emit::tests::execution();
    fsl_foundation::node_wire::node_key_to_json(key, &bounds, &storage)
        .expect("a structural node id")
}

/// IR's lowering of `id` with every family supported and bounds required.
fn ir_lowering(package: &CheckedPackageV2, id: &CheckedNodeId) -> CompleteLoweringRecordV2 {
    let profile = CompleteLoweringProfileV2 {
        reference: filament_contract_model::LoweringProfileRef {
            authority: "test".into(),
            identity: "fsl-extent-agreement".into(),
        },
        required_source_selections: Vec::new(),
        supported_tags: CheckedNodeTag::ALL.iter().copied().collect(),
        require_bounds: true,
    };
    let (bounds, storage) = crate::emit::tests::execution();
    package
        .lower(std::slice::from_ref(id), &profile, &bounds, &storage)
        .expect("the fixture lowers under generous bounds")
        .records
        .remove(0)
}

/// Where IR's first unbounded node must lie for it to agree with the domain
/// FSL names.
#[derive(Clone, Copy)]
enum FirstUnbounded {
    /// A node of this `semantic_form`, the form FSL names as the domain.
    Form(&'static str),
    /// Any member of the recursion group of the node FSL names
    /// `Recursive`. IR reports the reachable group member with the lowest
    /// node id, which depends on digest order, so only membership is
    /// asserted.
    InRecursionGroup,
}

/// TC-440 (ADR-014 §4; §10 scenarios 2 and 3): over the comparable
/// fixtures, IR's `requires-bound` fires exactly when FSL's extent is
/// unbounded, and IR's first unbounded node is a form FSL named as a domain
/// or, for a recursive type, a member of the recursion group FSL named.
#[trace("TC-440", "FR-097-AC-6")]
#[test]
fn tc_440_fsl_extent_agrees_with_ir_requires_bound() {
    use FirstUnbounded::{Form, InRecursionGroup};
    let expectations = [
        ("Bag", Some((Form("sequence"), DomainKind::Collection))),
        ("Counter", Some((Form("integer"), DomainKind::Integer))),
        ("Box", None),
        ("Outer", Some((Form("sequence"), DomainKind::Collection))),
        ("Holder", None),
        ("Ints", Some((Form("integer"), DomainKind::Integer))),
        ("Flags", None),
        (
            "RangedTree",
            Some((InRecursionGroup, DomainKind::Recursive)),
        ),
        ("Mixed", Some((Form("integer"), DomainKind::Integer))),
    ];
    for (name, expected) in expectations {
        let (extent, lowering, wire) = both_sides(name);
        match (expected, &extent, &lowering) {
            (None, ClaimExtent::Bounded, CompleteLoweringRecordV2::Lowered { .. }) => {}
            (
                Some((first, kind)),
                ClaimExtent::Unbounded(domains),
                CompleteLoweringRecordV2::RequiresBound { unbounded_type, .. },
            ) => {
                let named = domains
                    .iter()
                    .find(|(_, domain)| *domain == kind)
                    .map(|(key, _)| match key {
                        filament_semantic_value::bound::DomainKey::Node { node, .. } => {
                            node.clone()
                        }
                        other => panic!("{name}: a {kind:?} domain is a node key: {other:?}"),
                    })
                    .unwrap_or_else(|| panic!("{name}: FSL names a {kind:?} domain: {domains:?}"));
                let ir_node = node_by_id(&wire, unbounded_type);
                match first {
                    Form(form) => assert_eq!(
                        ir_node["semantic_form"], form,
                        "{name}: IR's first unbounded node is the {form} FSL named"
                    ),
                    InRecursionGroup => {
                        let group = &wire_node(&wire, &named)["recursion_group"];
                        assert!(
                            group.is_string(),
                            "{name}: FSL's Recursive root is in a recursion group"
                        );
                        assert_eq!(
                            &ir_node["recursion_group"], group,
                            "{name}: IR's first unbounded node is in the recursion group FSL named"
                        );
                    }
                }
            }
            _ => panic!("{name}: FSL {extent:?} disagrees with IR {lowering:?}"),
        }
    }
}

/// The written node whose wire id is `node`.
fn wire_node<'w>(wire: &'w Value, node: &NodeKey) -> &'w Value {
    let (bounds, storage) = crate::emit::tests::execution();
    let wanted = crate::wire_id::WireGraph::of_package_value(wire, &bounds, &storage)
        .unwrap()
        .wire_value(node)
        .unwrap_or_else(|_| panic!("{node:?} is written"));
    nodes(wire)
        .iter()
        .find(|written| written["node_id"] == wanted)
        .unwrap_or_else(|| panic!("{node:?} is written"))
}

/// FSL's extent of the record declared `name`, and IR's lowering of it.
fn both_sides(name: &str) -> (ClaimExtent, CompleteLoweringRecordV2, Value) {
    let (bounds, storage) = crate::emit::tests::execution();
    let (types, wire, package) = emitted();
    let (ir_id, wire_id) = declared(&wire, name);
    let declaration = records()
        .into_iter()
        .find(|declaration| declaration.name() == name)
        .unwrap();
    let checked_type = ValueType::Composite(declaration.key());
    let extent = classify_extent(
        &[(wire_id, &checked_type)],
        &types,
        LIMIT,
        &bounds,
        &storage,
    )
    .unwrap();
    (extent, ir_lowering(&package, &ir_id), wire)
}

/// `Measure{len: metre}`, whose `metre` unit the fixture unit's own source
/// declares, checked, emitted and read by IR's v2 reader: the environment,
/// the wire, IR's package and `Measure`'s ids.
fn emitted_measure() -> (
    TypeEnvironment,
    CompositeDeclaration,
    Value,
    Box<CheckedPackageV2>,
    filament_exact::UnitId,
) {
    let (units, metre) = source_metre_units();
    let measure = record(
        10,
        "Measure",
        vec![("len", ValueType::Quantity(metre.clone()))],
    );
    let types = crate::emit::tests::type_environment(
        [{
            let (bounds, storage) = crate::emit::tests::execution();
            measure
                .checked_copy(&bounds, &storage)
                .expect("the declaration copies")
        }],
        [],
    )
    .with_units(units);
    let (wire, package, omitted) = emit_and_read({
        let (bounds, storage) = crate::emit::tests::execution();
        types
            .checked_copy(&bounds, &storage)
            .expect("the types copy")
    });
    assert!(omitted.is_empty(), "{omitted:?}");
    (types, measure, wire, package, metre)
}

/// TC-440 (FR-097-AC-6, FR-094 "Quantity type nodes"): a record with a
/// quantity field reaches IR. Lowering builds the `metre` unit node and its
/// `Length` dimension node, so the emission omits nothing: it writes
/// `Measure`, the unit node with its `filament.unit-node/v1` preimage, typed
/// by and depending on the dimension node, and IR's v2 reader admits the
/// package and lowers `Measure`.
#[trace("TC-440", "FR-097-AC-6")]
#[test]
fn tc_440_a_quantity_record_is_emitted_and_reaches_ir() {
    let (_, _, wire, package, metre) = emitted_measure();
    let filament_exact::UnitId::Declared(metre_key) = metre else {
        panic!("the fixture unit is declared");
    };
    let unit = wire_node(&wire, &metre_key);
    assert_eq!(unit["node_tag"], json!("scalar_type"));
    assert_eq!(unit["semantic_form"], json!("unit"));
    let dimension = &unit["semantic_type"];
    assert_eq!(unit["dependencies"], json!([dimension]));
    let length = nodes(&wire)
        .iter()
        .find(|node| node["node_id"] == *dimension)
        .expect("the Length dimension node is written");
    assert_eq!(length["semantic_form"], json!("dimension"));
    let (ir_id, _) = declared(&wire, "Measure");
    let lowering = ir_lowering(&package, &ir_id);
    assert!(
        matches!(
            lowering,
            CompleteLoweringRecordV2::Lowered { .. }
                | CompleteLoweringRecordV2::RequiresBound { .. }
        ),
        "{lowering:?}"
    );
}

/// A source-declared unit graph past roots over base dimensions: the base
/// dimensions `Length` and `Time`, the derived dimension `Velocity = Length
/// / Time`, the root units `metre`, `second` and `mps` (of `Velocity`), and
/// `km = 1000 × metre`, a non-root unit. Each node is owned by the fixture
/// unit's own source. Returns the table and the keys by name.
fn velocity_units() -> (
    filament_semantic_value::quantity::UnitTable,
    std::collections::BTreeMap<&'static str, NodeKey>,
) {
    let (bounds, storage) = crate::emit::tests::execution();
    use fsl_semantics::value::{
        admit_unit_graph, DimensionPreimage, NodeOwner, OwnerSelection, UnitPreimage,
    };
    let owner = json!({"kind": "source", "authority": "a", "identity": "u", "package_name": "pkg"});
    let mut keys = std::collections::BTreeMap::new();
    let dimension = |name: &str, terms: Value| {
        let preimage = DimensionPreimage::from_json(
            json!({
                "version": "filament.dimension-node/v1",
                "owner": owner,
                "qualified_declaration": [name],
                "terms": terms,
            }),
            &bounds,
            &storage,
        )
        .expect("a dimension");
        let key = preimage
            .key(&bounds, &storage)
            .expect("a dimension declaration key");
        (preimage, key)
    };
    let length = dimension("Length", json!([]));
    let time = dimension("Time", json!([]));
    let mut velocity_terms = vec![(length.1.clone(), "1"), (time.1.clone(), "-1")];
    velocity_terms.sort();
    let velocity = dimension(
        "Velocity",
        Value::Array(
            velocity_terms
                .into_iter()
                .map(|(key, exponent)| {
                    json!({"dimension_node_id": node_ref(&key), "exponent": exponent})
                })
                .collect(),
        ),
    );
    let unit = |name: &str, dimension: NodeKey, target: Option<NodeKey>, scale: &str| {
        let preimage = UnitPreimage::from_json(
            json!({
                "version": "filament.unit-node/v1",
                "owner": owner,
                "qualified_declaration": [name],
                "dimension_node_id": node_ref(&dimension),
                "target_unit_node_id": target.as_ref().map(node_ref),
                "scale": {"numerator": scale, "denominator": "1"},
                "offset": {"numerator": "0", "denominator": "1"},
            }),
            &bounds,
            &storage,
        )
        .expect("a unit");
        let key = preimage
            .key(&bounds, &storage)
            .expect("a unit declaration key");
        (preimage, key)
    };
    let metre = unit("metre", length.1.clone(), None, "1");
    let km = unit("km", length.1.clone(), Some(metre.1.clone()), "1000");
    let second = unit("second", time.1.clone(), None, "1");
    let mps = unit("mps", velocity.1.clone(), None, "1");
    for (name, key) in [
        ("Length", length.1.clone()),
        ("Time", time.1.clone()),
        ("Velocity", velocity.1.clone()),
        ("metre", metre.1.clone()),
        ("km", km.1.clone()),
        ("second", second.1.clone()),
        ("mps", mps.1.clone()),
    ] {
        keys.insert(name, key);
    }
    let selection: NodeOwner = serde_json::from_value(owner.clone()).expect("an owner");
    let graph = admit_unit_graph(
        [length, time, velocity],
        [metre, km, second, mps],
        &OwnerSelection::new([selection]),
        &bounds,
        &storage,
    )
    .expect("the unit graph admits");
    (
        filament_semantic_value::quantity::UnitTable::declared(&graph, &bounds, &storage)
            .expect("the generous fixture allowance admits"),
        keys,
    )
}

/// FR-094-AC-8 (TC-419 step 5): `Trip{d: km, v: mps}`, over a non-root
/// unit and a unit of a derived dimension, is emitted with nothing omitted.
/// Lowering's walk follows `km`'s target to `metre` and `Velocity`'s terms
/// to `Length` and `Time`; the emitter lists those as the nodes'
/// dependencies and writes each node's own preimage; IR's v2 reader admits
/// the package (the emit-and-read path TC-440 uses) and lowers `Trip`.
#[trace("FR-094-AC-8", "TC-419")]
#[test]
fn a_non_root_unit_and_a_derived_dimension_are_emitted_and_read_by_ir() {
    let (units, keys) = velocity_units();
    let quantity =
        |name: &str| ValueType::Quantity(filament_exact::UnitId::Declared(keys[name].clone()));
    let trip = record(
        12,
        "Trip",
        vec![("d", quantity("km")), ("v", quantity("mps"))],
    );
    let types = crate::emit::tests::type_environment([trip], []).with_units(units);
    let (wire, package, omitted) = emit_and_read(types);
    assert!(omitted.is_empty(), "{omitted:?}");
    let node = |name: &str| wire_node(&wire, &keys[name]).clone();
    let ids = |names: &[&str]| {
        let mut ids: Vec<NodeKey> = names.iter().map(|name| keys[name].clone()).collect();
        ids.sort();
        Value::Array(ids.iter().map(node_ref).collect())
    };
    let km = node("km");
    assert_eq!(km["semantic_form"], json!("unit"));
    assert_eq!(km["dependencies"], ids(&["Length", "metre"]));
    assert_eq!(node("metre")["dependencies"], ids(&["Length"]));
    let velocity = node("Velocity");
    assert_eq!(velocity["semantic_form"], json!("dimension"));
    assert_eq!(velocity["dependencies"], ids(&["Length", "Time"]));
    assert_eq!(node("mps")["semantic_type"], node_ref(&keys["Velocity"]));
    for base in ["Length", "Time"] {
        assert_eq!(node(base)["dependencies"], json!([]));
    }
    let (ir_id, _) = declared(&wire, "Trip");
    let lowering = ir_lowering(&package, &ir_id);
    assert!(
        matches!(
            lowering,
            CompleteLoweringRecordV2::Lowered { .. }
                | CompleteLoweringRecordV2::RequiresBound { .. }
        ),
        "{lowering:?}"
    );
}

/// TC-440: agreement over the quantity record `Measure{len: metre}`. Its
/// magnitude is an unbounded `Rational`, so FSL classifies it unbounded and
/// unboundable (ADR-014 §4), and IR must require a bound for it.
#[trace("TC-440", "FR-097-AC-6")]
#[test]
fn tc_440_quantity_extent_agrees_with_ir_requires_bound() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (types, measure, wire, package, metre) = emitted_measure();
    let (ir_id, wire_id) = declared(&wire, "Measure");
    let checked_type = ValueType::Composite(measure.key());
    let extent = classify_extent(
        &[(wire_id, &checked_type)],
        &types,
        LIMIT,
        &bounds,
        &storage,
    )
    .unwrap();
    let lowering = ir_lowering(&package, &ir_id);
    if let Some(disagreement) =
        disagreement("Measure", Some(DomainKind::Quantity), &extent, &lowering)
    {
        panic!("{disagreement}");
    }
    let CompleteLoweringRecordV2::RequiresBound { unbounded_type, .. } = lowering else {
        panic!("the bare unit position requires a bound: {lowering:?}");
    };
    let filament_exact::UnitId::Declared(metre_key) = metre else {
        panic!("the fixture metre is a declared unit");
    };
    assert_eq!(
        node_by_id(&wire, &unbounded_type),
        wire_node(&wire, &metre_key),
        "RequiresBound names the bare unit's exact structural id"
    );
}

/// A compound unit is also an unbounded magnitude position. IR's refusal
/// must name the `compound_unit` node itself, not one of its root units.
#[trace("TC-440", "FR-097-AC-6")]
#[test]
fn tc_440_compound_quantity_requires_a_bound_at_its_structural_id() {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_semantic_value::quantity::{QuantityUnit, UnitTable};
    use fsl_semantics::value::{
        admit_unit_graph, DimensionPreimage, NodeOwner, OwnerSelection, UnitPreimage,
    };

    let owner = json!({"kind":"source","authority":"a","identity":"u","package_name":"pkg"});
    let dimension = DimensionPreimage::from_json(
        json!({
            "version": "filament.dimension-node/v1",
            "owner": owner,
            "qualified_declaration": ["Example", "Length"],
            "terms": [],
        }),
        &bounds,
        &storage,
    )
    .expect("a base dimension");
    let dimension_key = dimension
        .key(&bounds, &storage)
        .expect("the dimension has a structural key");
    let metre = UnitPreimage::from_json(
        json!({
            "version": "filament.unit-node/v1",
            "owner": owner,
            "qualified_declaration": ["Example", "metre"],
            "dimension_node_id": node_ref(&dimension_key),
            "target_unit_node_id": null,
            "scale": {"numerator": "1", "denominator": "1"},
            "offset": {"numerator": "0", "denominator": "1"},
        }),
        &bounds,
        &storage,
    )
    .expect("a root unit");
    let metre_key = metre
        .key(&bounds, &storage)
        .expect("the unit has a structural key");
    let selection: NodeOwner = serde_json::from_value(owner).expect("an owner");
    let graph = admit_unit_graph(
        [(dimension, dimension_key)],
        [(metre, metre_key.clone())],
        &OwnerSelection::new([selection]),
        &bounds,
        &storage,
    )
    .expect("the unit graph admits");
    let formed = graph
        .compound_unit(&[(metre_key, Integer::from(2_i64))], &bounds, &storage)
        .expect("a compound unit over the admitted root");
    let mut units = UnitTable::declared(&graph, &bounds, &storage)
        .expect("the generous fixture allowance admits");
    let compound = units
        .insert(QuantityUnit::Compound(formed), &bounds, &storage)
        .expect("the generous fixture allowance admits")
        .expect("the compound unit has a structural id");
    let area = record(11, "Area", vec![("value", ValueType::Quantity(compound))]);
    let types = crate::emit::tests::type_environment([area], []).with_units(units);
    let (wire, package, omitted) = emit_and_read(types);
    assert!(omitted.is_empty(), "{omitted:?}");
    let (ir_id, _) = declared(&wire, "Area");
    let lowering = ir_lowering(&package, &ir_id);
    let CompleteLoweringRecordV2::RequiresBound { unbounded_type, .. } = lowering else {
        panic!("the bare compound unit position requires a bound: {lowering:?}");
    };
    let compound_nodes: Vec<_> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "compound_unit")
        .collect();
    assert_eq!(compound_nodes.len(), 1, "the fixture has one compound unit");
    assert_eq!(
        serde_json::to_value(&unbounded_type).expect("the refusal id serializes"),
        compound_nodes[0]["node_id"],
        "RequiresBound names the compound unit's exact structural id"
    );
}

/// Whether FSL's `extent` and IR's `lowering` of `name` agree, given FSL's
/// `expected` domain kind (`None` for bounded); the disagreement if not.
fn disagreement(
    name: &str,
    expected: Option<DomainKind>,
    extent: &ClaimExtent,
    lowering: &CompleteLoweringRecordV2,
) -> Option<String> {
    match (expected, extent, lowering) {
        (None, ClaimExtent::Bounded, CompleteLoweringRecordV2::Lowered { .. }) => None,
        (
            Some(kind),
            ClaimExtent::Unbounded(domains),
            CompleteLoweringRecordV2::RequiresBound { .. },
        ) if domains.iter().any(|(_, domain)| domain == kind) => None,
        _ => Some(format!("{name}: FSL {extent:?}; IR {lowering:?}")),
    }
}

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n";

/// `declarations` checked from source text through S1 to S4, emitted at
/// its form spans and read back by IR's v2 reader.
fn emit_text(declarations: &str) -> (CheckedPackage, Value, Box<CheckedPackageV2>) {
    let (bounds, storage) = crate::emit::tests::execution();
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}\n");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let package = CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "pkg".to_owned(),
            unit,
            Vec::new(),
            Vec::new(),
            &bounds,
            &storage,
        )
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{declarations}: {refusals:?}")),
    );
    let emission = emit(
        &package,
        &crate::EmitRequest::new(crate::EmitLimits::fixture()),
    )
    .expect("the package emits");
    let (wire, admitted) = read_emission(&emission);
    (package, wire, admitted)
}

/// The written node whose id is `node`, as IR's node id.
fn written(wire: &Value, node: &NodeKey) -> CheckedNodeId {
    wire_id(&wire_node(wire, node)["node_id"])
}

/// Each requirement record of `package` whose application applies
/// `operation`, in key order: its node and its extent.
fn requirement_records(package: &CheckedPackage, operation: &str) -> Vec<(NodeKey, ClaimExtent)> {
    let graph = package.checker_record();
    graph
        .requirements()
        .iter()
        .filter(|(key, _)| {
            let node = graph
                .semantic_graph()
                .node(key.node().clone())
                .expect("the record's node is lowered");
            matches!(
                node.body(),
                fsl_semantics::check::BodyTerm::Application(
                    fsl_semantics::check::ApplicationTerm { operation: applied, .. }
                ) if applied.identity() == operation
            )
        })
        .map(|(key, record)| (key.node().clone(), record.requirements().extent().clone()))
        .collect()
}

/// `function`'s parameter at `index`, as the unbounded `Integer` domain of
/// an extent rooted there.
fn integer_at(package: &CheckedPackage, function: &str, index: usize) -> ClaimExtent {
    let graph = package.checker_record();
    let parameter = graph
        .semantic_graph()
        .node(graph.function_identity(function).expect("declared"))
        .and_then(|node| node.function_parameters())
        .expect("a function node")[index]
        .clone();
    ClaimExtent::from_domains(std::collections::BTreeMap::from([(
        filament_semantic_value::bound::DomainKey::Node {
            node: parameter,
            path: Vec::new(),
        },
        DomainKind::Integer,
    )]))
}

/// `(x + 1) + n`'s two `+` records, checked and emitted: the inner and the
/// outer application's node and extent, and IR's lowering of each node.
fn inner_and_outer() -> [(ClaimExtent, CompleteLoweringRecordV2); 2] {
    let (package, wire, admitted) =
        emit_text("function f using v(x: Int[0, 9], n: Integer): Integer pure { (x + 1) + n }");
    let outer = integer_at(&package, "f", 1);
    let mut found: Vec<(ClaimExtent, CompleteLoweringRecordV2)> =
        requirement_records(&package, "filament.op.integer.add")
            .into_iter()
            .map(|(node, extent)| {
                let lowering = ir_lowering(&admitted, &written(&wire, &node));
                (extent, lowering)
            })
            .collect();
    // The inner `+` first: its extent is the bounded one.
    found.sort_by_key(|(extent, _)| *extent != ClaimExtent::Bounded);
    let [inner, outer_found] = <[_; 2]>::try_from(found).expect("two `+` records");
    assert_eq!(inner.0, ClaimExtent::Bounded);
    assert_eq!(outer_found.0, outer, "the outer `+` is unbounded at `n`");
    [inner, outer_found]
}

/// TC-440 step 4 (FR-097-AC-6): over `(x + 1) + n`, the inner `+` record
/// is `Bounded` and IR lowers its node; the outer `+` record is
/// `Unbounded` at `n`. RR-7's `*` (rooted through `t`'s bound value) and
/// `k`'s `+` (rooted at `n` through its guard) are outside the agreement;
/// their records' extents are asserted, `Bounded` and `Unbounded` at `n`.
#[trace("TC-440", "FR-097-AC-6")]
#[test]
fn tc_440_operation_application_records_agree_with_ir_per_node() {
    let [(_, inner), _] = inner_and_outer();
    assert!(
        matches!(inner, CompleteLoweringRecordV2::Lowered { .. }),
        "IR lowers the bounded inner `+`: {inner:?}"
    );

    let (package, _, _) =
        emit_text("function lt using v(x: Int[0, 9]): Integer pure { let t = x + 1 in t * 2 }");
    let multiply: Vec<ClaimExtent> = requirement_records(&package, "filament.op.integer.mul")
        .into_iter()
        .map(|(_, extent)| extent)
        .collect();
    assert_eq!(multiply, [ClaimExtent::Bounded]);

    // contract-ir reader defect A (QSL-2776 chain): the else branch holds a
    // scalar operation (`x * 2`, not `0`) until the reader accepts a branch
    // frame no record cites.
    let (package, _, _) = emit_text(
        "function k using v(x: Int[0, 9], n: Integer): Integer pure { if n = 0 then x + 1 else x * 2 }",
    );
    let add: Vec<ClaimExtent> = requirement_records(&package, "filament.op.integer.add")
        .into_iter()
        .map(|(_, extent)| extent)
        .collect();
    assert_eq!(add, [integer_at(&package, "k", 1)]);
}

/// TC-440 step 4 (FR-097-AC-6): IR requires a bound for the outer `+` of
/// `(x + 1) + n`, whose record is `Unbounded` at `n`. `x: Int[0, 9]`'s
/// `bounded_domain` over the shared `integer` node does not bound `n`'s
/// position.
#[trace("TC-440", "FR-097-AC-6")]
#[test]
fn tc_440_an_unbounded_application_record_requires_a_bound_in_ir() {
    let [_, (_, outer)] = inner_and_outer();
    assert!(
        matches!(outer, CompleteLoweringRecordV2::RequiresBound { .. }),
        "IR requires a bound for the unbounded outer `+`: {outer:?}"
    );
}

#[trace("TC-413", "FR-092-AC-30")]
#[test]
fn bounded_quantity_emission_round_trips_with_exact_bounds_and_dependencies() {
    use filament_exact::{BoundedQuantityType, Quantity, Rational, UnitId};
    let (units, keys) = velocity_units();
    let unit = UnitId::Declared(keys["metre"].clone());
    let (bounds, storage) = crate::emit::tests::execution();
    let endpoint = |value| {
        let magnitude = Rational::from_parts(
            &Integer::from(value),
            &Integer::from(1_i64),
            &bounds,
            &storage,
        )
        .expect("an integral endpoint");
        Quantity::new(magnitude, unit.clone())
    };
    let bounded = ValueType::BoundedQuantity(
        filament_exact::StorageBox::admitted(
            BoundedQuantityType::construct(
                unit.clone(),
                Some(endpoint(0_i64)),
                Some(endpoint(20_i64)),
                &bounds,
                &storage,
            )
            .expect("nominal bounds"),
            &bounds,
            &storage,
        )
        .expect("the bounded type is retained"),
    );
    let types = crate::emit::tests::type_environment(
        [record(40, "Bounded", vec![("distance", bounded)])],
        [],
    )
    .with_units(units);
    let (wire, _, omitted) = emit_and_read(types);
    assert!(
        omitted.is_empty(),
        "the complete bounded declaration must emit"
    );
    let node = nodes(&wire)
        .iter()
        .find(|node| node["semantic_form"] == "bounded_quantity")
        .expect("bounded quantity wire node");
    let members = node["body"]["members"].as_array().expect("bindings");
    assert_eq!(
        members
            .iter()
            .map(|member| member["name"].as_str().expect("name"))
            .collect::<Vec<_>>(),
        ["unit", "min", "max"]
    );
    assert_eq!(members[1]["value"]["value"], json!("0"));
    assert_eq!(members[2]["value"]["value"], json!("20"));
    assert_eq!(node["semantic_type"], node["node_id"]);
    let mut dependencies = vec![
        members[0]["value"]["target"].clone(),
        members[1]["value"]["type"].clone(),
    ];
    dependencies.sort_by_key(wire_id);
    assert_eq!(node["dependencies"], json!(dependencies));
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"]
        .as_array()
        .expect("features")
    {
        evidence.support_feature(feature.as_str().expect("feature word"));
    }
    for (min, max, update_identity, suffix) in [
        ("2/4", "1", true, "/body/members/1/value"),
        ("8", "7", true, ""),
        ("0", "19", false, ""),
    ] {
        let mut bad = wire.clone();
        let bad_node = bad["semantic_graph"]["nodes"]
            .as_array_mut()
            .expect("graph")
            .iter_mut()
            .find(|node| node["semantic_form"] == "bounded_quantity")
            .expect("bounded node");
        bad_node["body"]["members"][1]["value"]["value"] = json!(min);
        bad_node["body"]["members"][2]["value"]["value"] = json!(max);
        if update_identity {
            let old = bad_node["node_id"].clone();
            let mut new = old.clone();
            new["path"][5] = json!(min);
            new["path"][8] = json!(max);
            replace_bounded_identity(&mut bad, &old, &new);
        }
        let graph = bad["semantic_graph"]["nodes"]
            .as_array_mut()
            .expect("graph");
        graph.sort_by_key(|node| wire_id(&node["node_id"]));
        let position = graph
            .iter()
            .position(|node| node["semantic_form"] == "bounded_quantity")
            .expect("bounded node");
        let expected_path = format!("/semantic_graph/nodes/{position}{suffix}");
        let bytes = crate::emit::tests::wire_bytes(&bad).expect("wire JSON");
        let CheckedPackageDispatchResult::Refused(refusal) =
            read_checked_package(&bytes, CheckedPackageReadLimits::bounded(), &evidence)
        else {
            panic!("noncanonical, reversed or path-disagreeing endpoint must refuse");
        };
        assert_eq!(
            refusal.code,
            filament_contract_model::CheckedPackageRefusalCode::InvalidPackage
        );
        assert_eq!(
            refusal.cause,
            Some(filament_contract_model::CheckedPackageRefusalCause::InvalidDerivedShape)
        );
        assert_eq!(
            refusal
                .loci
                .first()
                .and_then(|locus| locus.path.as_ref())
                .map(|path| path.as_str()),
            Some(expected_path.as_str())
        );
    }
}

/// Re-key the entire fixture, including nested identities and every reference.
fn replace_bounded_identity(value: &mut Value, old: &Value, new: &Value) {
    if value == old {
        *value = new.clone();
        return;
    }
    match value {
        Value::Array(values) => values
            .iter_mut()
            .for_each(|value| replace_bounded_identity(value, old, new)),
        Value::Object(members) => members
            .values_mut()
            .for_each(|value| replace_bounded_identity(value, old, new)),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
    }
}
