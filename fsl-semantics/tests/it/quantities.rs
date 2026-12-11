// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-187 dimensions, units, compound units and quantities over the real
//! `value` boundary.
//!
//! The dimension/unit node fixtures, their invalid mutations, the
//! compound-unit fixtures and U01–U23 are self-authored preimages, checked
//! for admission against the real `value` boundary.

use filament_checked::model::type_node::ScalarShape;
use filament_exact::NodeKey;
use filament_exact::{
    ChargePoint, Incomplete, InjectedDenial, Integer, IntegerInterval, LimitKind, Meter, Outcome,
    RationalDomain, Refusal, ScalarLimits, Undefined,
};
use filament_exact::{
    ComparisonOperator, Decimal, DecimalType, IllTyped, IllTypedCause, Quantity, Rational,
    RoundingMode, UnitDomain, UnitId,
};
use filament_semantic_value::quantity::{
    compare_quantity, convert_quantity, ConvertedValue, QuantityOperation, QuantityRefusal,
    QuantityTarget, QuantityUnit, UnitQuantity, UnitTable,
};
use filament_semantic_value::semantic_node::{InvalidSemanticGraph, SemanticGraphCause};
use filament_semantic_value::unit::{
    CompoundUnitCause, Dimension, InvalidCompoundUnit, NotAUnitKey, UnitGraph,
};
use fsl_semantics::check::to_kernel_value_type;
use fsl_semantics::value::{
    admit_unit_graph, CompoundUnitPreimage, DimensionPreimage, NodeOwner, NominalRefusal,
    OwnerSelection, OwnerSubject, UnitPreimage,
};
use ix_trace_rs::trace;
use num_bigint::{BigInt, BigUint};
use num_traits::Pow;
use serde_json::{json, Value};
use std::num::NonZeroU64;

const UNLIMITED: ScalarLimits = ScalarLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
    work_units: u64::MAX,
    result_units: u64::MAX,
    projection_bytes: u64::MAX,
};

use crate::admitted_charge_points as admitted_points;

/// The structural key of a dimension preimage.
fn dimension_key(preimage: &Value) -> NodeKey {
    DimensionPreimage::from_json(preimage.clone())
        .unwrap()
        .key()
        .unwrap()
}

fn check_quantity_scale_source(
    functions: &str,
) -> Result<fsl_semantics::check::SourceCheckedGraph, Vec<fsl_semantics::check::SemanticCheckRefusal>>
{
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_semantics::check::PackageDeclarations;

    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         dimension Time;\n\
         unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         {functions}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "quantity-scale"),
        "quantity-scale.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the quantity scaling unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the quantity scaling unit");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "quantity-scale-test".to_owned(),
        unit,
        fsl_semantics::model::intake::SelectedModels::default(),
        Vec::new(),
    )
    .expect("the quantity scaling unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
}

/// FSpec FR-142-AC-41 (TC-1324): exact numeric scalar multiplication keeps
/// the written quantity unit for integer literals, bounded integers, decimal
/// literals, and either source operand order.
#[trace("FSpec-FR-142-AC-41", "FSpec-TC-1324")]
#[test]
fn u12_quantity_times_integer_keeps_the_unit() {
    let checked = check_quantity_scale_source(
        "function integer using v(d: Quantity<ms>): Quantity<ms> pure { d * 2 }\n\
         function bounded_factor using v(d: Quantity<ms>, k: Int[0, 9]): Quantity<ms> pure { d * k }\n\
         function rational_factor using v(d: Quantity<ms>): Quantity<ms> pure { d * rational(1, 2) }\n\
         function reversed using v(d: Quantity<ms>): Quantity<ms> pure { 2 * d }\n",
    );
    assert!(
        checked.is_ok(),
        "exact scalar scaling should check: {checked:?}"
    );
}

/// FSpec FR-142-AC-41 (TC-1324): exact decimal multiplication preserves the
/// author's quantity unit and remains admissible at the declared result type.
#[trace("FSpec-FR-142-AC-41", "FSpec-TC-1324")]
#[test]
fn u12_quantity_times_decimal_keeps_the_unit() {
    let checked = check_quantity_scale_source(
        "function decimal_factor using v(d: Quantity<ms>): Quantity<ms> pure { d * decimal(15, 1) }\n",
    );
    assert!(checked.is_ok(), "decimal scaling should check: {checked:?}");
}

/// FSpec FR-142-AC-42 (TC-1324): a nonnumeric factor keeps a typed refusal.
#[trace("FSpec-FR-142-AC-42", "FSpec-TC-1324")]
#[test]
fn quantity_times_text_refuses() {
    let refusals = check_quantity_scale_source(
        "function text_factor using v(d: Quantity<ms>): Quantity<ms> pure { d * \"two\" }\n",
    )
    .expect_err("text is not an exact quantity scale factor");
    assert!(matches!(
        refusals.first().map(|refusal| refusal.cause.as_ref()),
        Some(fsl_semantics::check::CheckCause::OperandTypeMismatch { .. })
    ));
}

/// The structural key of a unit preimage.
fn unit_key(preimage: &Value) -> NodeKey {
    UnitPreimage::from_json(preimage.clone())
        .unwrap()
        .key()
        .unwrap()
}

// ---- graph fixtures --------------------------------------------------------

fn owner_json(identity: &str) -> Value {
    json!({"kind": "definition", "authority": "agent-ix", "identity": identity, "package_name": "example"})
}

fn example_owner(identity: &str) -> NodeOwner {
    NodeOwner::Definition(OwnerSubject {
        authority: "agent-ix".into(),
        identity: identity.into(),
        package_name: "example".into(),
    })
}

fn owners() -> OwnerSelection {
    OwnerSelection::new([example_owner("example-model"), example_owner("other-model")])
}

fn node_id(key: NodeKey) -> Value {
    fsl_foundation::node_wire::node_key_to_json(&key).unwrap()
}

fn base_dimension(identity: &str, name: &str) -> Value {
    json!({
        "version": "filament.dimension-node/v1",
        "owner": owner_json(identity),
        "qualified_declaration": ["Example", name],
        "terms": [],
    })
}

fn rational_json((numerator, denominator): (&str, &str)) -> Value {
    json!({"numerator": numerator, "denominator": denominator})
}

fn unit_json(
    name: &str,
    dimension: NodeKey,
    target: Option<NodeKey>,
    scale: (&str, &str),
    offset: (&str, &str),
) -> Value {
    json!({
        "version": "filament.unit-node/v1",
        "owner": owner_json("example-model"),
        "qualified_declaration": ["Example", name],
        "dimension_node_id": node_id(dimension),
        "target_unit_node_id": target.map_or(Value::Null, node_id),
        "scale": rational_json(scale),
        "offset": rational_json(offset),
    })
}

fn root_json(name: &str, dimension: NodeKey) -> Value {
    unit_json(name, dimension, None, ("1", "1"), ("0", "1"))
}

/// A graph input: preimages paired with their honestly recomputed keys.
#[derive(Clone, Default)]
struct Nodes {
    dimensions: Vec<(Value, NodeKey)>,
    units: Vec<(Value, NodeKey)>,
}

impl Nodes {
    fn dimension(&mut self, preimage: Value) -> NodeKey {
        let key = dimension_key(&preimage);
        self.dimensions.push((preimage, key.clone()));
        key
    }

    fn unit(&mut self, preimage: Value) -> NodeKey {
        let key = unit_key(&preimage);
        self.units.push((preimage, key.clone()));
        key
    }

    fn admit(&self) -> Result<UnitGraph, InvalidSemanticGraph> {
        let dimensions: Result<Vec<_>, _> = self
            .dimensions
            .iter()
            .map(|(preimage, key)| {
                Ok((DimensionPreimage::from_json(preimage.clone())?, key.clone()))
            })
            .collect();
        let units: Result<Vec<_>, _> = self
            .units
            .iter()
            .map(|(preimage, key)| Ok((UnitPreimage::from_json(preimage.clone())?, key.clone())))
            .collect();
        admit_unit_graph(dimensions?, units?, &owners()).map_err(|refusal| match refusal {
            NominalRefusal::Graph(invalid) => invalid,
            other @ (NominalRefusal::Limit(_) | NominalRefusal::Allocation { .. }) => {
                panic!("a fixture preimage encodes: {other:?}")
            }
        })
    }
}

/// The TC-187 fixture: `L`, `T`, `Theta`; `m`, `s`, `K`, `cm`, `in`, `degC`,
/// `degF`.
struct Fixture {
    nodes: Nodes,
    graph: UnitGraph,
    units: UnitTable,
    length: NodeKey,
    time: NodeKey,
    m: NodeKey,
    s: NodeKey,
    kelvin: NodeKey,
    cm: NodeKey,
    inch: NodeKey,
    deg_c: NodeKey,
    deg_f: NodeKey,
}

fn fixture() -> Fixture {
    let mut nodes = Nodes::default();
    let length = nodes.dimension(base_dimension("example-model", "Length"));
    let time = nodes.dimension(base_dimension("example-model", "Time"));
    let theta = nodes.dimension(base_dimension("example-model", "Temperature"));
    let m = nodes.unit(root_json("metre", length.clone()));
    let s = nodes.unit(root_json("second", time.clone()));
    let kelvin = nodes.unit(root_json("kelvin", theta.clone()));
    let cm = nodes.unit(unit_json(
        "centimetre",
        length.clone(),
        Some(m.clone()),
        ("1", "100"),
        ("0", "1"),
    ));
    let inch = nodes.unit(unit_json(
        "inch",
        length.clone(),
        Some(m.clone()),
        ("127", "5000"),
        ("0", "1"),
    ));
    let deg_c = nodes.unit(unit_json(
        "degree_Celsius",
        theta.clone(),
        Some(kelvin.clone()),
        ("1", "1"),
        ("5463", "20"),
    ));
    let deg_f = nodes.unit(unit_json(
        "degree_Fahrenheit",
        theta,
        Some(kelvin.clone()),
        ("5", "9"),
        ("45967", "180"),
    ));
    let graph = nodes.admit().unwrap();
    Fixture {
        nodes,
        units: UnitTable::declared(&graph),
        graph,
        length,
        time,
        m,
        s,
        kelvin,
        cm,
        inch,
        deg_c,
        deg_f,
    }
}

impl Fixture {
    fn unit(&self, key: NodeKey) -> QuantityUnit {
        QuantityUnit::Declared(Box::new(self.graph.unit(key).unwrap().clone()))
    }

    fn quantity(&self, value: Rational, key: NodeKey) -> Quantity {
        Quantity::new(value, self.graph.declared_unit_id(key).unwrap())
    }

    /// `quantity` read against this fixture's declared units.
    fn at<'a>(&'a self, quantity: &'a Quantity) -> UnitQuantity<'a> {
        self.units.resolve(quantity).expect("a declared unit")
    }
}

fn int(value: i64) -> Integer {
    Integer::from(value)
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    Rational::new(int(numerator), int(denominator)).unwrap()
}

fn whole(value: i64) -> Rational {
    Rational::from_integer(int(value))
}

fn evaluated(operation: QuantityOperation<'_>, meter: &mut Meter) -> Outcome<Quantity> {
    evaluate_quantity(operation, meter).expect("well-typed operation")
}

/// `filament_semantic_value::quantity::evaluate_quantity`, whose units here are
/// all small enough to have an id: its only refusal is ill-typed.
fn evaluate_quantity(
    operation: QuantityOperation<'_>,
    meter: &mut Meter,
) -> Result<Outcome<Quantity>, IllTyped> {
    filament_semantic_value::quantity::evaluate_quantity(operation, meter).map_err(|refusal| {
        match refusal {
            QuantityRefusal::IllTyped(ill_typed) => ill_typed,
            QuantityRefusal::Identity(identity) => panic!("a fixture unit has an id: {identity}"),
        }
    })
}

fn typed<T>(cause: IllTypedCause) -> Result<T, IllTyped> {
    Err(IllTyped { cause })
}

fn exact(outcome: Outcome<Quantity>) -> Quantity {
    match outcome {
        Outcome::Completed(quantity) => quantity,
        other => panic!("expected a completed quantity, got {other:?}"),
    }
}

fn converted(
    source: UnitQuantity<'_>,
    unit: &QuantityUnit,
    target: &QuantityTarget,
    meter: &mut Meter,
) -> Outcome<ConvertedValue> {
    match convert_quantity(source, unit, target, meter).expect("well-typed conversion") {
        Outcome::Completed(conversion) => Outcome::Completed(conversion.value().clone()),
        Outcome::Undefined(reason) => Outcome::Undefined(reason),
        Outcome::Refused(reason) => Outcome::Refused(reason),
        Outcome::Incomplete(record) => Outcome::Incomplete(record),
    }
}

fn unlimited() -> Meter {
    Meter::new(UNLIMITED)
}

fn compound(terms: &[(NodeKey, &str)]) -> CompoundUnitPreimage {
    let terms: Vec<Value> = terms
        .iter()
        .map(|(key, exponent)| json!({"unit_node_id": node_id(key.clone()), "exponent": exponent}))
        .collect();
    CompoundUnitPreimage::from_json(
        json!({"version": "filament.value.compound-unit/v1", "terms": terms}),
    )
    .unwrap()
}

fn compound_unit(fixture: &Fixture, terms: &[(NodeKey, &str)]) -> QuantityUnit {
    QuantityUnit::Compound(
        fixture
            .graph
            .compound_unit(compound(terms).terms())
            .unwrap(),
    )
}

// ---- node identity fixtures ---------------------------------------------------

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-5")]
#[test]
fn dimension_and_unit_node_preimages_admit() {
    let mut nodes = Nodes::default();
    let length = nodes.dimension(base_dimension("example-model", "Length"));
    let time = nodes.dimension(base_dimension("example-model", "Time"));
    let theta = nodes.dimension(base_dimension("example-model", "Temperature"));
    let velocity_preimage =
        derived_dimension("Velocity", &[(time.clone(), "-1"), (length.clone(), "1")]);
    let velocity = nodes.dimension(velocity_preimage.clone());
    let metre_preimage = root_json("metre", length.clone());
    let metre = nodes.unit(metre_preimage.clone());
    let kelvin_preimage = root_json("kelvin", theta.clone());
    let kelvin = nodes.unit(kelvin_preimage.clone());
    let cm_preimage = unit_json(
        "centimetre",
        length.clone(),
        Some(metre.clone()),
        ("1", "100"),
        ("0", "1"),
    );
    let cm = nodes.unit(cm_preimage.clone());
    let mm_preimage = unit_json(
        "millimetre",
        length.clone(),
        Some(cm.clone()),
        ("1", "10"),
        ("0", "1"),
    );
    let mm = nodes.unit(mm_preimage.clone());
    let huge_scale: Integer = "340282366920938463463374607431768211457".parse().unwrap();
    let huge_preimage = unit_json(
        "huge_exact_scale",
        length.clone(),
        Some(metre.clone()),
        (&huge_scale.to_string(), "1"),
        ("0", "1"),
    );
    let huge = nodes.unit(huge_preimage.clone());
    let celsius_preimage = unit_json(
        "degree_Celsius",
        theta,
        Some(kelvin.clone()),
        ("1", "1"),
        ("5463", "20"),
    );
    let celsius = nodes.unit(celsius_preimage.clone());

    let graph = nodes.admit().unwrap();
    let velocity_node = graph.dimension(velocity).unwrap();
    let terms: Vec<_> = velocity_node
        .exponents()
        .map(|(base, exponent)| (base, exponent.clone()))
        .collect();
    assert_eq!(terms, [(length, int(1)), (time, int(-1))]);

    let mm_node = graph.unit(mm).unwrap();
    assert_eq!(mm_node.root(), metre);
    assert_eq!(mm_node.path().len(), 2);
    assert_eq!(mm_node.canonical().scale(), &ratio(1, 1000));
    assert!(!mm_node.is_affine());
    let huge_node = graph.unit(huge).unwrap();
    assert_eq!(
        huge_node.canonical().scale(),
        &Rational::from_integer(huge_scale)
    );
    let celsius_node = graph.unit(celsius).unwrap();
    assert!(celsius_node.is_affine());
    assert_eq!(celsius_node.root(), kelvin);
    assert_eq!(celsius_node.canonical().offset(), &ratio(5463, 20));
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-5")]
#[test]
fn dimension_and_unit_semantic_mutations_refuse_by_their_named_cause() {
    let mut base = Nodes::default();
    let length = base.dimension(base_dimension("example-model", "Length"));
    let time = base.dimension(base_dimension("example-model", "Time"));
    let metre = base.unit(root_json("metre", length.clone()));

    let mut zero_exponent = base.clone();
    zero_exponent.dimension(derived_dimension("ZeroTerm", &[(length.clone(), "0")]));
    assert_eq!(
        zero_exponent.admit().unwrap_err().cause,
        SemanticGraphCause::ZeroExponent
    );

    let mut duplicate_term = base.clone();
    duplicate_term.dimension(derived_dimension(
        "DupTerm",
        &[(length.clone(), "1"), (length.clone(), "2")],
    ));
    assert_eq!(
        duplicate_term.admit().unwrap_err().cause,
        SemanticGraphCause::DuplicateTerm
    );

    // `derived_dimension` sorts its own terms, so an unsorted preimage is
    // built directly: the higher key must come first.
    let (first, second) = if length < time {
        (time, length.clone())
    } else {
        (length.clone(), time)
    };
    let mut unsorted_terms = base.clone();
    unsorted_terms.dimension(json!({
        "version": "filament.dimension-node/v1",
        "owner": owner_json("example-model"),
        "qualified_declaration": ["Example", "Unsorted"],
        "terms": [
            {"dimension_node_id": node_id(first), "exponent": "1"},
            {"dimension_node_id": node_id(second), "exponent": "1"},
        ],
    }));
    assert_eq!(
        unsorted_terms.admit().unwrap_err().cause,
        SemanticGraphCause::UnsortedTerms
    );

    // A root unit (no target) whose scale is not the identity.
    let mut nonidentity_root = base.clone();
    nonidentity_root.unit(unit_json(
        "bad_root",
        length.clone(),
        None,
        ("2", "1"),
        ("0", "1"),
    ));
    assert_eq!(
        nonidentity_root.admit().unwrap_err().cause,
        SemanticGraphCause::NonIdentityRoot
    );

    // A scale rational not in lowest terms.
    let mut unreduced = base.clone();
    unreduced.unit(unit_json(
        "unreduced",
        length,
        Some(metre),
        ("2", "4"),
        ("0", "1"),
    ));
    assert_eq!(
        unreduced.admit().unwrap_err().cause,
        SemanticGraphCause::UnreducedRational
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-5")]
#[test]
fn stale_keys_and_foreign_owners_refuse_admission() {
    let base = fixture();
    let mut stale = base.nodes.clone();
    stale.units[3].0["qualified_declaration"] = json!(["Example", "renamed"]);
    assert_eq!(
        stale.admit().unwrap_err().cause,
        SemanticGraphCause::StaleKey
    );
    let mut stale = base.nodes.clone();
    stale.dimensions[0].0["qualified_declaration"] = json!(["Example", "Distance"]);
    assert_eq!(
        stale.admit().unwrap_err().cause,
        SemanticGraphCause::StaleKey
    );
    let mut foreign = base.nodes.clone();
    foreign.units[0].0["owner"]["identity"] = json!("absent-model");
    assert_eq!(
        foreign.admit().unwrap_err().cause,
        SemanticGraphCause::OwnerNotSelected
    );
    let mut repeated = base.nodes.clone();
    repeated.units.push(repeated.units[0].clone());
    assert_eq!(
        repeated.admit().unwrap_err().cause,
        SemanticGraphCause::DuplicateNode
    );
    // A derived dimension over an unknown or derived term.
    let mut derived = base.nodes.clone();
    let velocity = json!({
        "version": "filament.dimension-node/v1",
        "owner": owner_json("example-model"),
        "qualified_declaration": ["Example", "Velocity"],
        "terms": [{"dimension_node_id": node_id(base.length), "exponent": "1"}],
    });
    let velocity_key = derived.dimension(velocity);
    let mut nested = derived.clone();
    nested.dimension(json!({
        "version": "filament.dimension-node/v1",
        "owner": owner_json("example-model"),
        "qualified_declaration": ["Example", "Nested"],
        "terms": [{"dimension_node_id": node_id(velocity_key.clone()), "exponent": "1"}],
    }));
    assert!(derived.admit().is_ok());
    assert_eq!(
        nested.admit().unwrap_err().cause,
        SemanticGraphCause::NonBaseDimensionTerm
    );
    let mut unknown = base.nodes.clone();
    unknown.units.push((
        root_json("orphan", velocity_key.clone()),
        unit_key(&root_json("orphan", velocity_key)),
    ));
    assert_eq!(
        unknown.admit().unwrap_err().cause,
        SemanticGraphCause::UnknownDimension
    );
    // A derived dimension whose term names a dimension that is not admitted:
    // the term's wire id resolves to no admitted key.
    let never_admitted = dimension_key(&base_dimension("example-model", "Absent"));
    let mut unknown_term = base.nodes.clone();
    unknown_term.dimension(json!({
        "version": "filament.dimension-node/v1",
        "owner": owner_json("example-model"),
        "qualified_declaration": ["Example", "Dangling"],
        "terms": [{"dimension_node_id": node_id(never_admitted), "exponent": "1"}],
    }));
    assert_eq!(
        unknown_term.admit().unwrap_err().cause,
        SemanticGraphCause::UnknownDimension
    );
}

/// The v2 dimension preimage keeps an empty derived map distinct from a base
/// dimension, while v1 retains its empty-means-base interpretation.
#[trace("FSpec-TC-187")]
#[test]
fn dimension_node_v2_admits_an_empty_derived_dimension() {
    let mut nodes = Nodes::default();
    let length = nodes.dimension(base_dimension("example-model", "Length"));
    let length_unit = nodes.unit(root_json("metre", length));
    let derived = nodes.dimension(json!({
        "version": "filament.dimension-node/v2",
        "owner": owner_json("example-model"),
        "qualified_declaration": ["Example", "Dimensionless"],
        "base": false,
        "terms": [],
    }));
    let dimensionless_unit = nodes.unit(root_json("one", derived));

    let graph = nodes.admit().expect("v1 base and v2 derived nodes admit");
    assert!(!graph
        .unit(length_unit)
        .unwrap()
        .dimension()
        .is_dimensionless());
    assert!(graph
        .unit(dimensionless_unit)
        .unwrap()
        .dimension()
        .is_dimensionless());
}

#[trace("FSpec-TC-187")]
#[test]
fn dimension_node_versioned_base_field_is_canonical() {
    let mut legacy_with_base = base_dimension("example-model", "Length");
    legacy_with_base["base"] = Value::Null;
    assert_eq!(
        DimensionPreimage::from_json(legacy_with_base)
            .unwrap_err()
            .cause,
        SemanticGraphCause::NonCanonicalPreimage
    );

    let mut v2_without_base = base_dimension("example-model", "Length");
    v2_without_base["version"] = json!("filament.dimension-node/v2");
    assert_eq!(
        DimensionPreimage::from_json(v2_without_base)
            .unwrap_err()
            .cause,
        SemanticGraphCause::NonCanonicalPreimage
    );
}

// ---- compound-unit fixtures ---------------------------------------------------

/// A compound-unit preimage over `terms`, sorted by key as the canonical form
/// requires, kept as raw JSON.
fn compound_preimage(terms: &[(NodeKey, &str)]) -> Value {
    let mut terms = terms.to_vec();
    terms.sort_by(|(a, _), (b, _)| a.cmp(b));
    let terms: Vec<Value> = terms
        .iter()
        .map(|(key, exponent)| json!({"unit_node_id": node_id(key.clone()), "exponent": exponent}))
        .collect();
    json!({"version": "filament.value.compound-unit/v1", "terms": terms})
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-6")]
#[test]
fn compound_unit_preimages_identify_by_terms_and_mutations_refuse() {
    let mut nodes = Nodes::default();
    let length = nodes.dimension(base_dimension("example-model", "Length"));
    let time = nodes.dimension(base_dimension("example-model", "Time"));
    let metre = nodes.unit(root_json("metre", length.clone()));
    let second = nodes.unit(root_json("second", time));
    let cm = nodes.unit(unit_json(
        "centimetre",
        length,
        Some(metre.clone()),
        ("1", "100"),
        ("0", "1"),
    ));
    let graph = nodes.admit().unwrap();

    let dimensionless_preimage = compound_preimage(&[]);
    let per_time_preimage = compound_preimage(&[(metre.clone(), "1"), (second.clone(), "-1")]);
    for (preimage, is_dimensionless) in [
        (dimensionless_preimage.clone(), true),
        (per_time_preimage.clone(), false),
    ] {
        let parsed = CompoundUnitPreimage::from_json(preimage).unwrap();
        let unit = graph.compound_unit(parsed.terms()).unwrap();
        assert_eq!(parsed.id(), unit.id().ok());
        assert_eq!(unit.id().unwrap().domain(), UnitDomain::Compound);
        assert_eq!(unit.dimension().is_dimensionless(), is_dimensionless);
    }
    assert_eq!(
        graph.compound_unit(compound(&[(metre.clone(), "0")]).terms()),
        Err(InvalidCompoundUnit {
            cause: CompoundUnitCause::ZeroExponent
        })
    );
    assert_eq!(
        graph.compound_unit(compound(&[(metre.clone(), "1"), (metre.clone(), "1")]).terms()),
        Err(InvalidCompoundUnit {
            cause: CompoundUnitCause::DuplicateTerm
        })
    );
    // Deliberately out of ascending-key order.
    let (first, second_term) = if metre < second {
        (second, metre)
    } else {
        (metre, second)
    };
    assert_eq!(
        graph.compound_unit(compound(&[(first, "1"), (second_term, "1")]).terms()),
        Err(InvalidCompoundUnit {
            cause: CompoundUnitCause::UnsortedTerms
        })
    );

    // A term must name an admitted canonical root unit.
    assert_eq!(
        graph.compound_unit(compound(&[(cm, "1")]).terms()),
        Err(InvalidCompoundUnit {
            cause: CompoundUnitCause::NotRootUnit
        })
    );
    // A term whose unit id resolves to no admitted unit.
    let not_in_graph = NodeKey::new(
        "example",
        vec![filament_exact::PathSegment::Text("absent".into())],
        0,
    )
    .unwrap();
    assert_eq!(
        graph.compound_unit(compound(&[(not_in_graph, "1")]).terms()),
        Err(InvalidCompoundUnit {
            cause: CompoundUnitCause::NotRootUnit
        })
    );

    let noncanonical =
        json!({"version": "filament.value.compound-unit/v1", "terms": [], "extra": 1});
    assert_eq!(
        CompoundUnitPreimage::from_json(noncanonical),
        Err(InvalidCompoundUnit {
            cause: CompoundUnitCause::NonCanonicalPreimage
        })
    );
}

/// `patch` (RFC 6902 `replace` and `move` over objects and arrays) applied to
/// `base`.
fn patched(base: &Value, patch: &Value) -> Value {
    let mut document = base.clone();
    for operation in patch.as_array().expect("a patch is an array") {
        let path = operation["path"].as_str().expect("a path");
        match operation["op"].as_str().expect("an op") {
            "replace" => {
                *document
                    .pointer_mut(path)
                    .expect("the replaced path exists") = operation["value"].clone();
            }
            "move" => {
                let from = operation["from"].as_str().expect("a source path");
                let (from_parent, from_index) = from.rsplit_once('/').expect("a pointer");
                let moved = document
                    .pointer_mut(from_parent)
                    .and_then(Value::as_array_mut)
                    .expect("the source parent is an array")
                    .remove(from_index.parse().expect("an array index"));
                let (parent, index) = path.rsplit_once('/').expect("a pointer");
                document
                    .pointer_mut(parent)
                    .and_then(Value::as_array_mut)
                    .expect("the target parent is an array")
                    .insert(index.parse().expect("an array index"), moved);
            }
            other => panic!("the vectors use only replace and move, not {other}"),
        }
    }
    document
}

/// FR-142-AC-8: the published `filament.value.compound-unit/v1` vectors are
/// schema-valid and each authored noncanonical mutation, including a `-0`
/// exponent, is refused by exactly the check it names (`schema`: the
/// preimage reader; `semantic`: the unit graph's term check). The vectors
/// come from the pinned FSpec package.
#[trace("FSpec-TC-233", "FSpec-FR-142-AC-8")]
#[test]
fn published_compound_unit_vectors_admit_and_each_mutation_is_refused_by_its_named_check() {
    let vectors: Value = crate::published_fspec::json(
        "proposals/filament-v1/definitions/value-compound-unit-vectors.json",
    );
    let graph = Nodes::default().admit().unwrap();

    let admitted = vectors["vectors"].as_array().expect("vectors");
    assert!(!admitted.is_empty());
    for vector in admitted {
        let preimage = CompoundUnitPreimage::from_json(vector["identity"].clone())
            .unwrap_or_else(|refusal| panic!("{}: {refusal:?}", vector["name"]));
        assert!(preimage.id().is_some(), "{}", vector["name"]);
    }

    let mutations = vectors["invalid_mutations"].as_array().expect("mutations");
    let mut named = std::collections::BTreeSet::new();
    for mutation in mutations {
        let name = mutation["name"].as_str().expect("a name");
        let base = admitted
            .iter()
            .find(|vector| vector["name"] == mutation["base"])
            .unwrap_or_else(|| panic!("{name}: the base vector exists"));
        let mutated = patched(&base["identity"], &mutation["patch"]);
        match mutation["refused_by"].as_str().expect("refused_by") {
            "schema" => assert_eq!(
                CompoundUnitPreimage::from_json(mutated),
                Err(InvalidCompoundUnit {
                    cause: CompoundUnitCause::NonCanonicalPreimage
                }),
                "{name}"
            ),
            "semantic" => {
                let preimage = CompoundUnitPreimage::from_json(mutated)
                    .unwrap_or_else(|refusal| panic!("{name} is schema-valid: {refusal:?}"));
                let cause = graph.compound_unit(preimage.terms()).expect_err(name).cause;
                let expected = match name {
                    "zero-exponent" => CompoundUnitCause::ZeroExponent,
                    "duplicate-term" => CompoundUnitCause::DuplicateTerm,
                    "unsorted-terms" => CompoundUnitCause::UnsortedTerms,
                    other => panic!("an unnamed semantic mutation {other}"),
                };
                assert_eq!(cause, expected, "{name}");
            }
            other => panic!("{name}: an unknown refuser {other}"),
        }
        named.insert(name.to_owned());
    }
    assert!(named.contains("negative-zero-exponent"), "{named:?}");
}

// ---- TC-411: the two-domain UnitId ---------------------------------------------

/// TC-411: a declared unit's `UnitId` is its node key under the
/// `filament.checked-semantic-node/v1` label (C-30, here through the admitted
/// graph), a compound unit's is its `filament.value.compound-unit/v1` digest,
/// the two never compare equal, `km` is not collapsed onto its root `m`, and
/// C-30 refuses a node key that names no unit.
#[trace("FR-088-AC-12", "TC-411")]
#[test]
fn tc_411_unit_ids_are_declared_node_keys_or_compound_digests() {
    let mut nodes = Nodes::default();
    let length = nodes.dimension(base_dimension("example-model", "Length"));
    let m = nodes.unit(root_json("m", length.clone()));
    let km = nodes.unit(unit_json(
        "km",
        length.clone(),
        Some(m.clone()),
        ("1000", "1"),
        ("0", "1"),
    ));
    let graph = nodes.admit().unwrap();

    let metre = graph.declared_unit_id(m.clone()).unwrap();
    let kilometre = graph.declared_unit_id(km).unwrap();
    let compound_metre = graph
        .compound_unit(compound(&[(m.clone(), "1")]).terms())
        .unwrap()
        .id()
        .unwrap();
    for (a, b) in [
        (metre.clone(), kilometre.clone()),
        (metre.clone(), compound_metre.clone()),
        (kilometre, compound_metre.clone()),
    ] {
        assert_ne!(a, b);
    }
    assert_eq!(metre.domain(), UnitDomain::Declared);
    assert_eq!(metre.declared_key(), Some(&m));
    assert_eq!(compound_metre.domain(), UnitDomain::Compound);
    // `m` and `m^1` share a root and a dimension, and still differ as units.
    let table = UnitTable::declared(&graph);
    assert_eq!(
        table.get(metre.clone()).unwrap().dimension(),
        graph
            .compound_unit(compound(&[(m.clone(), "1")]).terms())
            .unwrap()
            .dimension()
    );
    // C-26 carries the id into the kernel type unchanged.
    assert_eq!(
        to_kernel_value_type(&filament_checked::construct::checked_type_node_scalar(
            m,
            ScalarShape::Quantity(metre.clone()),
        )),
        filament_exact::ValueType::Quantity(metre)
    );
    // C-30 admits only a unit's node key.
    assert_eq!(
        graph.declared_unit_id(length.clone()),
        Err(NotAUnitKey {
            key: length.clone()
        })
    );
    assert!(table.get(UnitId::declared(length)).is_none());
}

// ---- U01–U13 -----------------------------------------------------------------

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-1", "FSpec-FR-142-AC-5")]
#[test]
fn u01_exact_conversion_then_arithmetic() {
    let f = fixture();
    let source = f.quantity(whole(250), f.cm.clone());
    let mut meter = unlimited();
    let Outcome::Completed(conversion) = convert_quantity(
        f.at(&source),
        &f.unit(f.m.clone()),
        &QuantityTarget::Exact,
        &mut meter,
    )
    .expect("well-typed conversion") else {
        panic!("conversion did not complete");
    };
    assert_eq!(conversion.source(), &source);
    assert_eq!(conversion.canonical(), &ratio(5, 2));
    assert_eq!(conversion.value(), &ConvertedValue::Exact(ratio(5, 2)));
    assert_eq!(conversion.unit(), &f.unit(f.m.clone()));
    let sum = exact(evaluated(
        QuantityOperation::Add(
            f.at(&f.quantity(ratio(5, 2), f.m.clone())),
            f.at(&f.quantity(whole(1), f.m.clone())),
        ),
        &mut unlimited(),
    ));
    assert_eq!(sum.magnitude(), &ratio(7, 2));
    assert_eq!(*sum.unit(), f.unit(f.m.clone()).id().unwrap());
    let dimension: Vec<_> = f
        .at(&sum)
        .unit()
        .dimension()
        .exponents()
        .map(|(key, exponent)| (key, exponent.clone()))
        .collect();
    assert_eq!(dimension, [(f.length.clone(), int(1))]);
    // Conversion never occurs implicitly.
    assert_eq!(
        evaluate_quantity(
            QuantityOperation::Add(f.at(&source), f.at(&f.quantity(whole(1), f.m.clone()))),
            &mut unlimited()
        ),
        typed(IllTypedCause::DistinctUnits)
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-4")]
#[test]
fn u02_dimension_maps_normalize() {
    let f = fixture();
    let length = f.graph.dimension(f.length).unwrap();
    let time = f.graph.dimension(f.time).unwrap();
    assert_eq!(&length.multiply(time).divide(time), length);
    let squared = length.multiply(length);
    assert_eq!(&squared.divide(length), length);
    assert_eq!(length.power(&int(0)), Dimension::dimensionless());
    assert!(length.power(&int(0)).is_dimensionless());
    assert_eq!(length.divide(length).exponents().count(), 0);
    assert_eq!(length.multiply(time).exponents().count(), 2);
}

/// FSpec FR-142-AC-2 and AC-4 (TC-187 U02): equal normalized base maps do
/// not make two distinct declared dimension identities directly convertible.
#[trace("FSpec-TC-187", "FSpec-FR-142-AC-2", "FSpec-FR-142-AC-4")]
#[test]
fn a_normalized_derived_dimension_keeps_its_declared_conversion_boundary() {
    let checked = check_quantity_scale_source(
        "dimension Length; dimension Derived = Length * Time / Time;\n\
         unit m : Length = rational(1, 1);\n\
         unit derived : Derived = rational(1, 1);\n\
         function convert_direct using v(q: Quantity<derived>): Quantity<m> pure { convert<Quantity<m>>(q) }",
    );
    let Err(refusals) = checked else {
        panic!("direct conversion across distinct dimension nodes must refuse");
    };
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert!(
        matches!(
            refusals[0].cause.as_ref(),
            fsl_semantics::check::CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch)
        ),
        "{refusals:?}"
    );

    let fixture = fixture();
    let length = fixture.graph.dimension(fixture.length).unwrap();
    let time = fixture.graph.dimension(fixture.time).unwrap();
    let derived = length.multiply(time).divide(time);
    assert_eq!(
        derived.exponents().collect::<Vec<_>>(),
        length.exponents().collect::<Vec<_>>(),
        "the standard vector's (L*T)/T normalized map equals L"
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-2")]
#[test]
fn u03_incompatible_dimensions_refuse_before_arithmetic() {
    let f = fixture();
    let (metre, second) = (
        f.quantity(whole(1), f.m.clone()),
        f.quantity(whole(1), f.s.clone()),
    );
    for operation in [
        QuantityOperation::Add(f.at(&metre), f.at(&second)),
        QuantityOperation::Subtract(f.at(&metre), f.at(&second)),
    ] {
        let mut meter = unlimited();
        assert_eq!(
            evaluate_quantity(operation, &mut meter),
            typed(IllTypedCause::IncompatibleDimensions)
        );
        assert!(admitted_points(&meter).as_slice().is_empty());
    }
    assert_eq!(
        convert_quantity(
            f.at(&metre),
            &f.unit(f.s.clone()),
            &QuantityTarget::Exact,
            &mut unlimited()
        ),
        typed(IllTypedCause::IncompatibleDimensions)
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-5")]
#[test]
fn u04_affine_conversions_compose_through_the_root() {
    let f = fixture();
    for (value, unit) in [(whole(0), f.deg_c.clone()), (whole(32), f.deg_f.clone())] {
        let Outcome::Completed(conversion) = convert_quantity(
            f.at(&f.quantity(value, unit)),
            &f.unit(f.kelvin.clone()),
            &QuantityTarget::Exact,
            &mut unlimited(),
        )
        .expect("well-typed conversion") else {
            panic!("conversion did not complete");
        };
        assert_eq!(conversion.canonical(), &ratio(5463, 20));
        assert_eq!(conversion.value(), &ConvertedValue::Exact(ratio(5463, 20)));
    }
    // Back through the inverse target mapping.
    assert_eq!(
        converted(
            f.at(&f.quantity(whole(0), f.deg_c.clone())),
            &f.unit(f.deg_f.clone()),
            &QuantityTarget::Exact,
            &mut unlimited()
        ),
        Outcome::Completed(ConvertedValue::Exact(whole(32)))
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-2", "FSpec-FR-142-AC-5")]
#[test]
fn u05_affine_arithmetic_refuses() {
    let f = fixture();
    let two = int(2);
    for affine in [f.deg_c.clone(), f.deg_f.clone()] {
        let point = f.quantity(whole(1), affine.clone());
        let kelvin = f.quantity(whole(1), f.kelvin.clone());
        let metre = f.quantity(whole(1), f.m.clone());
        for operation in [
            QuantityOperation::Add(f.at(&point), f.at(&point)),
            QuantityOperation::Subtract(f.at(&point), f.at(&point)),
            QuantityOperation::Add(f.at(&kelvin), f.at(&point)),
            QuantityOperation::Multiply(f.at(&point), f.at(&metre)),
            QuantityOperation::Multiply(f.at(&metre), f.at(&point)),
            QuantityOperation::Divide(f.at(&point), f.at(&point)),
            QuantityOperation::Power(f.at(&point), &two),
        ] {
            let mut meter = unlimited();
            assert_eq!(
                evaluate_quantity(operation, &mut meter),
                typed(IllTypedCause::AffineUnitArithmetic),
                "{operation:?}"
            );
            assert!(admitted_points(&meter).as_slice().is_empty());
        }
    }
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-5")]
#[test]
fn u06_zero_scale_refuses_admission() {
    let f = fixture();
    let mut nodes = f.nodes.clone();
    nodes.unit(unit_json(
        "nothing",
        f.length,
        Some(f.m),
        ("0", "1"),
        ("0", "1"),
    ));
    assert_eq!(
        nodes.admit(),
        Err(InvalidSemanticGraph {
            cause: SemanticGraphCause::ZeroScale
        })
    );
}

fn decimal_type(lower: i64, upper: i64, scale: u64, mode: RoundingMode) -> QuantityTarget {
    QuantityTarget::Decimal(DecimalType::new(int(lower), int(upper), scale, scale, mode).unwrap())
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-3")]
#[test]
fn u07_lossy_decimal_conversion_reports_or_refuses() {
    let f = fixture();
    let inch = f.quantity(whole(1), f.inch.clone());
    let mut meter = unlimited();
    assert!(matches!(
        converted(
            f.at(&inch),
            &f.unit(f.m.clone()),
            &decimal_type(-1000, 1000, 2, RoundingMode::Exact),
            &mut meter
        ),
        Outcome::Refused(Refusal::InexactDecimal { .. })
    ));
    assert_eq!(meter.consumed(LimitKind::ResultUnits), 0);
    let Outcome::Completed(conversion) = convert_quantity(
        f.at(&inch),
        &f.unit(f.m.clone()),
        &decimal_type(-1000, 1000, 2, RoundingMode::NearestEven),
        &mut unlimited(),
    )
    .expect("well-typed conversion") else {
        panic!("conversion did not complete");
    };
    assert_eq!(conversion.canonical(), &ratio(127, 5000));
    let ConvertedValue::Decimal(result) = conversion.value() else {
        panic!("expected a decimal");
    };
    assert_eq!(result.value().representation().coefficient(), &int(3));
    assert_eq!(result.value().representation().scale(), 2);
    let loss = result.loss().unwrap();
    assert_eq!(
        (loss.exact_numerator().clone(), loss.exact_denominator()),
        (int(127), int(5000))
    );
    assert_eq!(
        (
            loss.rounded_coefficient(),
            loss.rounded_scale(),
            loss.mode()
        ),
        (&int(3), 2, RoundingMode::NearestEven)
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-3")]
#[test]
fn u08_target_domain_endpoints_admit_and_one_over_refuses() {
    let f = fixture();
    let target = decimal_type(-2, 2, 0, RoundingMode::Exact);
    for value in [-2, 2] {
        assert_eq!(value_of_decimal(&f, value, &target), value);
    }
    for value in [-3, 3] {
        let mut meter = unlimited();
        assert!(matches!(
            converted(
                f.at(&f.quantity(whole(value), f.m.clone())),
                &f.unit(f.m.clone()),
                &target,
                &mut meter
            ),
            Outcome::Refused(Refusal::DecimalOutOfDomain { .. })
        ));
        assert_eq!(meter.consumed(LimitKind::ResultUnits), 0);
        assert!(!admitted_points(&meter).contains(&ChargePoint::UnitResultRetain));
    }
}

fn value_of(value: &Decimal) -> i64 {
    value
        .representation()
        .coefficient()
        .to_string()
        .parse()
        .unwrap()
}

fn value_of_decimal(f: &Fixture, value: i64, target: &QuantityTarget) -> i64 {
    match converted(
        f.at(&f.quantity(whole(value), f.m.clone())),
        &f.unit(f.m.clone()),
        target,
        &mut unlimited(),
    ) {
        Outcome::Completed(ConvertedValue::Decimal(result)) => value_of(result.value()),
        other => panic!("expected a decimal, got {other:?}"),
    }
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-2")]
#[test]
fn u09_u09b_identity_is_the_node_key_not_the_shape() {
    let f = fixture();
    let mut nodes = f.nodes.clone();
    let other_length = nodes.dimension(base_dimension("other-model", "OtherLength"));
    let other_metre = nodes.unit(root_json("other_metre", other_length.clone()));
    let alias = nodes.unit(unit_json(
        "metre_alias",
        f.length.clone(),
        Some(f.m.clone()),
        ("1", "1"),
        ("0", "1"),
    ));
    let graph = nodes.admit().unwrap();
    assert_ne!(other_length, f.length);
    let units = UnitTable::declared(&graph);
    let at = |quantity| units.resolve(quantity).expect("a declared unit");
    let declared = |key| QuantityUnit::Declared(Box::new(graph.unit(key).unwrap().clone()));
    let metre = Quantity::new(whole(1), declared(f.m.clone()).id().unwrap());
    let other = Quantity::new(whole(1), declared(other_metre).id().unwrap());
    assert_eq!(
        evaluate_quantity(
            QuantityOperation::Add(at(&metre), at(&other)),
            &mut unlimited()
        ),
        typed(IllTypedCause::IncompatibleDimensions)
    );
    assert_eq!(
        convert_quantity(
            at(&other),
            &declared(f.m.clone()),
            &QuantityTarget::Exact,
            &mut unlimited()
        ),
        typed(IllTypedCause::IncompatibleDimensions)
    );

    let aliased = Quantity::new(whole(7), declared(alias.clone()).id().unwrap());
    assert_eq!(
        converted(
            at(&aliased),
            &declared(f.m.clone()),
            &QuantityTarget::Exact,
            &mut unlimited()
        ),
        Outcome::Completed(ConvertedValue::Exact(whole(7)))
    );
    assert_ne!(declared(alias), declared(f.m));
    assert_eq!(
        evaluate_quantity(
            QuantityOperation::Add(at(&aliased), at(&metre)),
            &mut unlimited()
        ),
        typed(IllTypedCause::DistinctUnits)
    );
}

const U10: ScalarLimits = ScalarLimits {
    integer_bits: 8,
    decimal_digits: 0,
    scale_expansion: 0,
    text_input_bytes: 0,
    text_scalars: 0,
    normalized_scalars: 0,
    unit_edges: 1,
    value_occurrences: 1,
    work_units: 6,
    result_units: 1,
    projection_bytes: 1,
};

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-7")]
#[test]
fn u10_exact_bound_accounting_and_named_denials() {
    let f = fixture();
    let source = f.quantity(whole(100), f.cm.clone());
    let run = |meter: &mut Meter| {
        converted(
            f.at(&source),
            &f.unit(f.m.clone()),
            &QuantityTarget::Exact,
            meter,
        )
    };
    let mut meter = Meter::new(U10);
    assert_eq!(
        run(&mut meter),
        Outcome::Completed(ConvertedValue::Exact(whole(1)))
    );
    let charges = [
        ChargePoint::UnitIdentityRead,
        ChargePoint::UnitEdge,
        ChargePoint::UnitRationalArithmetic,
        ChargePoint::UnitRationalArithmetic,
        ChargePoint::UnitTargetDomain,
        ChargePoint::UnitResultRetain,
    ];
    assert_eq!(admitted_points(&meter).as_slice(), charges);
    let consumed: Vec<_> = LimitKind::ALL.map(|kind| meter.consumed(kind)).to_vec();
    // `max(bits(100) + bits(1), bits(1) + bits(100)) = 8` at the multiply event.
    assert_eq!(consumed, [8, 0, 0, 0, 0, 0, 1, 1, 6, 1, 0]);

    assert_eq!(
        run(&mut Meter::new(ScalarLimits {
            work_units: 5,
            ..U10
        })),
        Outcome::Incomplete(Incomplete {
            limit_kind: LimitKind::WorkUnits,
            limit: 5,
            consumed: 5,
            next_charge: int(1),
            charge_point: ChargePoint::UnitResultRetain,
        })
    );
    for (limit_kind, limit, next, point) in [
        (LimitKind::IntegerBits, 6, 7, ChargePoint::UnitIdentityRead),
        (LimitKind::UnitEdges, 0, 1, ChargePoint::UnitEdge),
        (
            LimitKind::ValueOccurrences,
            0,
            1,
            ChargePoint::UnitIdentityRead,
        ),
        (LimitKind::ResultUnits, 0, 1, ChargePoint::UnitResultRetain),
    ] {
        let mut limits = U10;
        match limit_kind {
            LimitKind::IntegerBits => limits.integer_bits = limit,
            LimitKind::UnitEdges => limits.unit_edges = limit,
            LimitKind::ValueOccurrences => limits.value_occurrences = limit,
            _ => limits.result_units = limit,
        }
        assert_eq!(
            run(&mut Meter::new(limits)),
            Outcome::Incomplete(Incomplete {
                limit_kind,
                limit,
                consumed: 0,
                next_charge: int(next),
                charge_point: point,
            })
        );
    }

    let mut occurrences: Vec<(ChargePoint, u64)> = Vec::new();
    for (work, point) in (0_u64..).zip(charges) {
        let occurrence = match occurrences.iter_mut().find(|(seen, _)| *seen == point) {
            Some((_, count)) => {
                *count += 1;
                *count
            }
            None => {
                occurrences.push((point, 1));
                1
            }
        };
        let mut denied = Meter::new(U10).with_injected_denial(InjectedDenial {
            point,
            occurrence: NonZeroU64::new(occurrence).expect("nonzero occurrence"),
        });
        assert_eq!(
            run(&mut denied),
            Outcome::Incomplete(Incomplete {
                limit_kind: LimitKind::WorkUnits,
                limit: work,
                consumed: work,
                next_charge: int(1),
                charge_point: point,
            })
        );
        assert_eq!(denied.consumed(LimitKind::ResultUnits), 0);
    }
    // An independently metered sibling is unaffected.
    assert_eq!(
        run(&mut Meter::new(U10)),
        Outcome::Completed(ConvertedValue::Exact(whole(1)))
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-5")]
#[test]
fn u11_invalid_topologies_refuse_admission() {
    let f = fixture();
    let refuses = |nodes: &Nodes, cause| {
        assert_eq!(nodes.admit(), Err(InvalidSemanticGraph { cause }));
    };

    let mut two_roots = f.nodes.clone();
    two_roots.unit(root_json("second_metre", f.length.clone()));
    refuses(&two_roots, SemanticGraphCause::DuplicateRoot);

    // `L` without its root: `cm` and `in` target a unit that is absent.
    let mut unknown = f.nodes.clone();
    unknown.units.retain(|(_, key)| *key != f.m);
    refuses(&unknown, SemanticGraphCause::UnknownTarget);

    // A target cycle with no root.
    let cycle = |root: bool| {
        let mut nodes = f.nodes.clone();
        nodes
            .units
            .retain(|(_, key)| ![f.cm.clone(), f.inch.clone()].contains(key));
        if !root {
            nodes.units.retain(|(_, key)| *key != f.m);
        }
        let first_key = unit_key(&root_json("loop_a", f.length.clone()));
        let second_key = unit_key(&root_json("loop_b", f.length.clone()));
        nodes.unit(unit_json(
            "loop_a",
            f.length.clone(),
            Some(second_key),
            ("2", "1"),
            ("0", "1"),
        ));
        nodes.unit(unit_json(
            "loop_b",
            f.length.clone(),
            Some(first_key),
            ("3", "1"),
            ("0", "1"),
        ));
        nodes
    };
    refuses(&cycle(false), SemanticGraphCause::MissingRoot);
    refuses(&cycle(true), SemanticGraphCause::TargetCycle);

    let mut cross = f.nodes.clone();
    cross.unit(unit_json(
        "minute_length",
        f.length.clone(),
        Some(f.s.clone()),
        ("60", "1"),
        ("0", "1"),
    ));
    refuses(&cross, SemanticGraphCause::CrossDimensionTarget);
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-6", "FSpec-FR-142-AC-4")]
#[test]
fn u12_multiplication_division_and_power_use_compound_units() {
    let f = fixture();
    let q = |value, key| f.quantity(whole(value), key);
    let (two_m, three_s, six_m, two_s, five_m) = (
        q(2, f.m.clone()),
        q(3, f.s.clone()),
        q(6, f.m.clone()),
        q(2, f.s.clone()),
        q(5, f.m.clone()),
    );
    let two = int(2);
    let cases = [
        (
            QuantityOperation::Multiply(f.at(&two_m), f.at(&three_s)),
            6,
            compound_unit(&f, &[(f.m.clone(), "1"), (f.s.clone(), "1")]),
        ),
        (
            QuantityOperation::Divide(f.at(&six_m), f.at(&two_s)),
            3,
            compound_unit(&f, &[(f.m.clone(), "1"), (f.s.clone(), "-1")]),
        ),
        (
            QuantityOperation::Power(f.at(&two_m), &two),
            4,
            compound_unit(&f, &[(f.m.clone(), "2")]),
        ),
        (
            QuantityOperation::Divide(f.at(&five_m), f.at(&five_m)),
            1,
            compound_unit(&f, &[]),
        ),
    ];
    for (operation, value, unit) in cases {
        let result = exact(evaluated(operation, &mut unlimited()));
        assert_eq!(result.magnitude(), &whole(value), "{operation:?}");
        assert_eq!(*result.unit(), unit.id().unwrap(), "{operation:?}");
    }
    // The evaluator's own compound-unit identity is the compound identity of
    // the same terms.
    let per_second = exact(evaluated(
        QuantityOperation::Divide(f.at(&six_m), f.at(&two_s)),
        &mut unlimited(),
    ))
    .unit()
    .clone();
    assert_eq!(per_second.domain(), UnitDomain::Compound);
    assert_eq!(
        Some(per_second.clone()),
        CompoundUnitPreimage::from_json(compound_preimage(&[
            (f.m.clone(), "1"),
            (f.s.clone(), "-1")
        ]))
        .unwrap()
        .id()
    );
    let dimensionless = exact(evaluated(
        QuantityOperation::Divide(f.at(&five_m), f.at(&five_m)),
        &mut unlimited(),
    ))
    .unit()
    .clone();
    assert_eq!(dimensionless.domain(), UnitDomain::Compound);
    assert_eq!(
        Some(dimensionless.clone()),
        CompoundUnitPreimage::from_json(compound_preimage(&[]))
            .unwrap()
            .id()
    );
    assert!(compound_unit(&f, &[]).dimension().is_dimensionless());

    // A non-root operand converts to its root first: `150 cm * 2 s = 3 m*s`.
    let mut meter = unlimited();
    let product = exact(evaluated(
        QuantityOperation::Multiply(f.at(&f.quantity(whole(150), f.cm.clone())), f.at(&two_s)),
        &mut meter,
    ));
    assert_eq!(product.magnitude(), &whole(3));
    let metre_second = compound_unit(&f, &[(f.m.clone(), "1"), (f.s.clone(), "1")]);
    assert_eq!(*product.unit(), metre_second.id().unwrap());
    assert_eq!(meter.consumed(LimitKind::UnitEdges), 1);
    // A compound operand reads its unit from a table that holds it.
    let mut units = f.units.clone();
    units.insert(metre_second).unwrap();
    let metre = compound_unit(&f, &[(f.m.clone(), "1")]);
    units.insert(metre.clone()).unwrap();
    // Multiplication and division are inverse on normalized units.
    let back = exact(evaluated(
        QuantityOperation::Divide(units.resolve(&product).unwrap(), f.at(&two_s)),
        &mut unlimited(),
    ));
    assert_eq!(back.magnitude(), &ratio(3, 2));
    assert_eq!(*back.unit(), metre.id().unwrap());
    assert_eq!(metre.dimension(), f.unit(f.m.clone()).dimension());
    assert_eq!(
        converted(
            units.resolve(&back).unwrap(),
            &f.unit(f.cm.clone()),
            &QuantityTarget::Exact,
            &mut unlimited()
        ),
        Outcome::Completed(ConvertedValue::Exact(whole(150)))
    );
    // Division by a zero quantity is undefined.
    assert_eq!(
        evaluated(
            QuantityOperation::Divide(f.at(&two_m), f.at(&q(0, f.s.clone()))),
            &mut unlimited()
        ),
        Outcome::Undefined(Undefined::DivisionByZero)
    );
    assert_eq!(
        evaluated(
            QuantityOperation::Power(f.at(&q(0, f.m.clone())), &int(-1)),
            &mut unlimited()
        ),
        Outcome::Undefined(Undefined::DivisionByZero)
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-7")]
#[test]
fn u13_huge_power_is_incomplete_before_computing() {
    let f = fixture();
    let limits = ScalarLimits {
        integer_bits: 64,
        decimal_digits: 0,
        scale_expansion: 0,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 1,
        work_units: 5,
        result_units: 1,
        projection_bytes: 1,
    };
    let exponent: Integer = "18446744073709551616".parse().unwrap();
    // `abs(n) × maxparts(2) = 2^64 × 2`.
    let next: Integer = "36893488147419103232".parse().unwrap();
    assert_eq!(
        evaluated(
            QuantityOperation::Power(f.at(&f.quantity(whole(2), f.m.clone())), &exponent),
            &mut Meter::new(limits)
        ),
        Outcome::Incomplete(Incomplete {
            limit_kind: LimitKind::IntegerBits,
            limit: 64,
            consumed: 2,
            next_charge: next,
            charge_point: ChargePoint::UnitRationalArithmetic,
        })
    );
}

// ---- conversion sizing, nominal dimensions, power and comparison ------------

fn wide_decimal(scale: u64, mode: RoundingMode) -> QuantityTarget {
    let bound: Integer = format!("1{}", "0".repeat(200)).parse().unwrap();
    let lower: Integer = format!("-{bound}").parse().unwrap();
    QuantityTarget::Decimal(DecimalType::new(lower, bound, scale, scale, mode).unwrap())
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-3", "FSpec-FR-142-AC-7")]
#[test]
fn huge_target_scale_is_decided_before_materializing_the_coefficient() {
    let f = fixture();
    let scale = u64::from(u32::MAX);
    let limits = ScalarLimits {
        integer_bits: 64,
        ..UNLIMITED
    };
    let third = f.quantity(ratio(1, 3), f.m.clone());
    let quarter = f.quantity(ratio(-1, 4), f.m.clone());
    for (source, mode) in [
        (&third, RoundingMode::TowardZero),
        (&third, RoundingMode::NearestEven),
        (&quarter, RoundingMode::Exact),
    ] {
        let mut meter = Meter::new(limits);
        let Outcome::Incomplete(record) = converted(
            f.at(source),
            &f.unit(f.m.clone()),
            &wide_decimal(scale, mode),
            &mut meter,
        ) else {
            panic!("expected incomplete for {mode:?}");
        };
        assert_eq!(record.charge_point, ChargePoint::UnitTargetDomain);
        assert_eq!(record.limit_kind, LimitKind::IntegerBits);
        assert_eq!(record.limit, 64);
        // `v × 10^T` has more than `3 × T` bits.
        assert!(record.next_charge > Integer::from(3 * scale));
        assert_eq!(meter.consumed(LimitKind::ResultUnits), 0);
    }
    let mut meter = Meter::new(limits);
    assert!(matches!(
        converted(
            f.at(&third),
            &f.unit(f.m.clone()),
            &wide_decimal(scale, RoundingMode::Exact),
            &mut meter
        ),
        Outcome::Refused(Refusal::InexactDecimal { .. })
    ));
    assert!(!admitted_points(&meter).contains(&ChargePoint::UnitTargetDomain));
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-3", "FSpec-FR-142-AC-7")]
#[test]
fn rounded_target_sizes_bound_the_materialized_coefficient() {
    let f = fixture();
    let fractions = [
        (1, 3),
        (2, 3),
        (-7, 9),
        (99, 7),
        (-1, 7),
        (12_345, 11),
        (1, 6),
        (-5, 12),
        (999_999, 1_000_001),
        (1_000_001, 999_999),
        (1, 1_048_575),
        (-3, 1_024),
    ];
    for (numerator, denominator) in fractions {
        let source = f.quantity(ratio(numerator, denominator), f.m.clone());
        let input_bits = source.magnitude().max_part_bits();
        let magnitude = BigInt::from(numerator).magnitude().clone();
        let numerator_digits = u64::try_from(magnitude.to_string().len()).unwrap();
        for scale in 0..64_u64 {
            // `sbits(a,T)` and `sdigits(a,T)` of the reduced numerator `a`.
            let bits = if scale == 0 {
                magnitude.bits()
            } else {
                magnitude.bits()
                    + BigUint::from(10_u8)
                        .pow(u32::try_from(scale).unwrap())
                        .bits()
            };
            let digits = numerator_digits + scale;
            for mode in RoundingMode::ALL.into_iter().skip(1) {
                let target = wide_decimal(scale, mode);
                let run = |meter: &mut Meter| {
                    converted(f.at(&source), &f.unit(f.m.clone()), &target, meter)
                };
                let Outcome::Completed(ConvertedValue::Decimal(result)) = run(&mut unlimited())
                else {
                    panic!("{numerator}/{denominator} at {scale} {mode:?} did not complete");
                };
                let coefficient = result.value().representation().coefficient();
                let context = format!("{numerator}/{denominator} at {scale} {mode:?}");
                assert!(coefficient.magnitude_bits() <= bits, "{context}");
                assert!(coefficient.decimal_digits() <= digits, "{context}");
                if bits > input_bits {
                    assert_eq!(
                        run(&mut Meter::new(ScalarLimits {
                            integer_bits: bits - 1,
                            ..UNLIMITED
                        })),
                        Outcome::Incomplete(Incomplete {
                            limit_kind: LimitKind::IntegerBits,
                            limit: bits - 1,
                            consumed: input_bits,
                            next_charge: Integer::from(bits),
                            charge_point: ChargePoint::UnitTargetDomain,
                        }),
                        "{context}"
                    );
                }
                assert_eq!(
                    run(&mut Meter::new(ScalarLimits {
                        decimal_digits: digits - 1,
                        ..UNLIMITED
                    })),
                    Outcome::Incomplete(Incomplete {
                        limit_kind: LimitKind::DecimalDigits,
                        limit: digits - 1,
                        consumed: 0,
                        next_charge: Integer::from(digits),
                        charge_point: ChargePoint::UnitTargetDomain,
                    }),
                    "{context}"
                );
                let mut exact_bound = Meter::new(ScalarLimits {
                    integer_bits: bits.max(input_bits),
                    decimal_digits: digits,
                    ..UNLIMITED
                });
                assert!(
                    matches!(run(&mut exact_bound), Outcome::Completed(_)),
                    "{context}"
                );
            }
        }
    }
}

fn derived_dimension(name: &str, terms: &[(NodeKey, &str)]) -> Value {
    let mut terms = terms.to_vec();
    terms.sort_by(|(a, _), (b, _)| a.cmp(b));
    let terms: Vec<Value> = terms
        .iter()
        .map(|(key, exponent)| json!({"dimension_node_id": node_id(key.clone()), "exponent": exponent}))
        .collect();
    json!({
        "version": "filament.dimension-node/v1",
        "owner": owner_json("example-model"),
        "qualified_declaration": ["Example", name],
        "terms": terms,
    })
}

/// `L(i,d,e,o,w,r)` from TC-187.
fn limits(
    integer_bits: u64,
    decimal_digits: u64,
    unit_edges: u64,
    value_occurrences: u64,
    work_units: u64,
    result_units: u64,
) -> Meter {
    Meter::new(ScalarLimits {
        integer_bits,
        decimal_digits,
        scale_expansion: 0,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges,
        value_occurrences,
        work_units,
        result_units,
        projection_bytes: u64::MAX,
    })
}

fn work_denied(limit: u64, point: ChargePoint) -> Incomplete {
    Incomplete {
        limit_kind: LimitKind::WorkUnits,
        limit,
        consumed: limit,
        next_charge: int(1),
        charge_point: point,
    }
}

/// The TC-187 fixture extended with `M`/`kg`, `Torque`/`N_m`, `Energy`/`J`,
/// `Area`/`m2`, `u1`, `u2`, `u3`, `rev` and `cm2`.
struct Extended {
    base: Fixture,
    graph: UnitGraph,
    units: UnitTable,
    kg: NodeKey,
    n_m: NodeKey,
    joule: NodeKey,
    m2: NodeKey,
    u1: NodeKey,
    u2: NodeKey,
    u3: NodeKey,
    rev: NodeKey,
    cm2: NodeKey,
}

impl Extended {
    fn unit(&self, key: NodeKey) -> QuantityUnit {
        QuantityUnit::Declared(Box::new(self.graph.unit(key).unwrap().clone()))
    }

    fn quantity(&self, value: Rational, key: NodeKey) -> Quantity {
        Quantity::new(value, self.graph.declared_unit_id(key).unwrap())
    }

    /// `quantity` read against this fixture's declared units.
    fn at<'a>(&'a self, quantity: &'a Quantity) -> UnitQuantity<'a> {
        self.units.resolve(quantity).expect("a declared unit")
    }
}

fn extended() -> Extended {
    let base = fixture();
    let mut nodes = base.nodes.clone();
    let mass = nodes.dimension(base_dimension("example-model", "Mass"));
    let kg = nodes.unit(root_json("kilogram", mass.clone()));
    let work_terms = [
        (base.length.clone(), "2"),
        (mass, "1"),
        (base.time.clone(), "-2"),
    ];
    let torque = nodes.dimension(derived_dimension("Torque", &work_terms));
    let energy = nodes.dimension(derived_dimension("Energy", &work_terms));
    let area = nodes.dimension(derived_dimension("Area", &[(base.length.clone(), "2")]));
    let n_m = nodes.unit(root_json("newton_metre", torque.clone()));
    let joule = nodes.unit(root_json("joule", energy.clone()));
    let m2 = nodes.unit(root_json("square_metre", area.clone()));
    let theta = base
        .graph
        .unit(base.kelvin.clone())
        .unwrap()
        .dimension_node();
    let u1 = nodes.unit(unit_json(
        "u1",
        theta.clone(),
        Some(base.kelvin.clone()),
        ("1", "1"),
        ("10", "1"),
    ));
    let u2 = nodes.unit(unit_json(
        "u2",
        theta.clone(),
        Some(u1.clone()),
        ("1", "1"),
        ("-10", "1"),
    ));
    let u3 = nodes.unit(unit_json(
        "u3",
        theta,
        Some(base.deg_c.clone()),
        ("1", "1"),
        ("0", "1"),
    ));
    let rev = nodes.unit(unit_json(
        "rev",
        base.length.clone(),
        Some(base.m.clone()),
        ("-1", "1"),
        ("0", "1"),
    ));
    let cm2 = nodes.unit(unit_json(
        "cm2",
        area,
        Some(m2.clone()),
        ("1", "10000"),
        ("0", "1"),
    ));
    let graph = nodes.admit().unwrap();
    assert_eq!(graph.dimension(torque), graph.dimension(energy));
    Extended {
        base,
        units: UnitTable::declared(&graph),
        graph,
        kg,
        n_m,
        joule,
        m2,
        u1,
        u2,
        u3,
        rev,
        cm2,
    }
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-2", "FSpec-FR-142-AC-7")]
#[test]
fn u14_static_refusals_precede_every_charge() {
    let f = fixture();
    let q = |value, key| f.quantity(whole(value), key);
    let (metre, second, centimetre) = (q(1, f.m.clone()), q(1, f.s.clone()), q(1, f.cm.clone()));
    let (celsius, zero_celsius) = (q(1, f.deg_c.clone()), q(0, f.deg_c.clone()));
    // The static order among the causes is informative; this evaluator checks
    // incompatible dimensions, then affine arithmetic, then distinct units.
    let cases = [
        (
            QuantityOperation::Add(f.at(&metre), f.at(&second)),
            IllTypedCause::IncompatibleDimensions,
        ),
        (
            QuantityOperation::Add(f.at(&celsius), f.at(&second)),
            IllTypedCause::IncompatibleDimensions,
        ),
        (
            QuantityOperation::Add(f.at(&celsius), f.at(&celsius)),
            IllTypedCause::AffineUnitArithmetic,
        ),
        // Refused statically as affine, never reaching the zero divisor.
        (
            QuantityOperation::Divide(f.at(&celsius), f.at(&zero_celsius)),
            IllTypedCause::AffineUnitArithmetic,
        ),
        (
            QuantityOperation::Add(f.at(&centimetre), f.at(&metre)),
            IllTypedCause::DistinctUnits,
        ),
    ];
    for (operation, cause) in cases {
        let mut meter = limits(0, 0, 0, 0, 0, 0);
        assert_eq!(
            evaluate_quantity(operation, &mut meter),
            typed(cause),
            "{operation:?}"
        );
        assert!(admitted_points(&meter).as_slice().is_empty());
    }
    let mut meter = limits(0, 0, 0, 0, 0, 0);
    assert_eq!(
        compare_quantity(
            ComparisonOperator::Equal,
            f.at(&metre),
            f.at(&centimetre),
            &mut meter
        ),
        typed(IllTypedCause::DistinctUnits)
    );
    assert_eq!(
        compare_quantity(
            ComparisonOperator::Less,
            f.at(&metre),
            f.at(&second),
            &mut meter
        ),
        typed(IllTypedCause::IncompatibleDimensions)
    );
    assert!(admitted_points(&meter).as_slice().is_empty());
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-5", "FSpec-FR-142-AC-7")]
#[test]
fn u15_every_edge_is_charged_before_the_first_rational_event() {
    let f = fixture();
    let inch = f.quantity(whole(1), f.inch.clone());
    let run = |meter: &mut Meter| {
        converted(
            f.at(&inch),
            &f.unit(f.cm.clone()),
            &QuantityTarget::Exact,
            meter,
        )
    };
    let mut meter = limits(15, 0, 2, 1, 9, 1);
    assert_eq!(
        run(&mut meter),
        Outcome::Completed(ConvertedValue::Exact(ratio(127, 50)))
    );
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitEdge,
            ChargePoint::UnitEdge,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitTargetDomain,
            ChargePoint::UnitResultRetain,
        ]
    );
    // Event amounts 14, 15, 15 and 14: the offset add to `127/5000` is
    // `max(bits(127) + bits(1), bits(0) + bits(5000)) + 1 = 15`.
    assert_eq!(meter.consumed(LimitKind::IntegerBits), 15);
    assert_eq!(
        run(&mut limits(14, 0, 2, 1, 9, 1)),
        Outcome::Incomplete(Incomplete {
            limit_kind: LimitKind::IntegerBits,
            limit: 14,
            consumed: 14,
            next_charge: int(15),
            charge_point: ChargePoint::UnitRationalArithmetic,
        })
    );
    assert_eq!(
        run(&mut limits(7, 0, 1, 1, 9, 1)),
        Outcome::Incomplete(Incomplete {
            limit_kind: LimitKind::UnitEdges,
            limit: 1,
            consumed: 1,
            next_charge: int(2),
            charge_point: ChargePoint::UnitEdge,
        })
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-3", "FSpec-FR-142-AC-7")]
#[test]
fn u16_strict_rounding_refuses_before_the_target_domain() {
    let f = fixture();
    let inch = f.quantity(whole(1), f.inch.clone());
    let mut meter = limits(15, 5, 1, 1, 6, 1);
    assert!(matches!(
        converted(
            f.at(&inch),
            &f.unit(f.m.clone()),
            &decimal_type(-1000, 1000, 2, RoundingMode::Exact),
            &mut meter
        ),
        Outcome::Refused(Refusal::InexactDecimal { .. })
    ));
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 4);
    assert!(!admitted_points(&meter).contains(&ChargePoint::UnitTargetDomain));
    assert!(matches!(
        converted(
            f.at(&inch),
            &f.unit(f.m.clone()),
            &decimal_type(-1000, 1000, 2, RoundingMode::Exact),
            &mut limits(15, 5, 1, 1, 4, 1)
        ),
        Outcome::Refused(Refusal::InexactDecimal { .. })
    ));
    let nearest = decimal_type(-1000, 1000, 2, RoundingMode::NearestEven);
    let mut meter = limits(15, 5, 1, 1, 6, 1);
    let Outcome::Completed(ConvertedValue::Decimal(result)) =
        converted(f.at(&inch), &f.unit(f.m.clone()), &nearest, &mut meter)
    else {
        panic!("nearest-even did not complete");
    };
    assert_eq!(value_of(result.value()), 3);
    // `unit.target-domain`: `sbits(127,2) = 14`, `sdigits(127,2) = 5`.
    assert_eq!(meter.consumed(LimitKind::DecimalDigits), 5);

    assert_eq!(
        converted(
            f.at(&inch),
            &f.unit(f.m.clone()),
            &nearest,
            &mut limits(15, 5, 1, 1, 4, 1)
        ),
        Outcome::Incomplete(work_denied(4, ChargePoint::UnitTargetDomain))
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-3", "FSpec-FR-142-AC-7")]
#[test]
fn u17_membership_refuses_after_the_target_domain() {
    let f = fixture();
    let three = f.quantity(whole(3), f.m.clone());
    let target = decimal_type(-2, 2, 0, RoundingMode::Exact);
    let mut meter = limits(2, 1, 0, 1, 2, 0);
    assert!(matches!(
        converted(f.at(&three), &f.unit(f.m.clone()), &target, &mut meter),
        Outcome::Refused(Refusal::DecimalOutOfDomain { .. })
    ));
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [ChargePoint::UnitIdentityRead, ChargePoint::UnitTargetDomain]
    );
    assert_eq!(
        converted(
            f.at(&three),
            &f.unit(f.m.clone()),
            &target,
            &mut limits(2, 1, 0, 1, 1, 0)
        ),
        Outcome::Incomplete(work_denied(1, ChargePoint::UnitTargetDomain))
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-3", "FSpec-FR-142-AC-7")]
#[test]
fn u18_huge_target_scale_is_sized_analytically() {
    let f = fixture();
    let target = QuantityTarget::Decimal(
        DecimalType::new(int(0), int(1), 0, u64::from(u32::MAX), RoundingMode::Exact).unwrap(),
    );
    assert_eq!(
        converted(
            f.at(&f.quantity(whole(1), f.m.clone())),
            &f.unit(f.m.clone()),
            &target,
            &mut limits(u64::MAX, 64, 0, 1, 2, 1)
        ),
        Outcome::Incomplete(Incomplete {
            limit_kind: LimitKind::DecimalDigits,
            limit: 64,
            consumed: 0,
            next_charge: Integer::from(4_294_967_296_u64),
            charge_point: ChargePoint::UnitTargetDomain,
        })
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-1", "FSpec-FR-142-AC-7")]
#[test]
fn u19_rational_target_charges_one_work_unit_and_no_size() {
    let f = fixture();
    let (two, three) = (
        f.quantity(whole(2), f.m.clone()),
        f.quantity(whole(3), f.m.clone()),
    );
    let operation = QuantityOperation::Add(f.at(&two), f.at(&three));
    let mut meter = limits(4, 0, 0, 2, 5, 1);
    assert_eq!(
        evaluated(operation, &mut meter),
        Outcome::Completed(f.quantity(whole(5), f.m.clone()))
    );
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitTargetDomain,
            ChargePoint::UnitResultRetain,
        ]
    );
    assert_eq!(
        evaluated(operation, &mut limits(4, 0, 0, 2, 4, 1)),
        Outcome::Incomplete(work_denied(4, ChargePoint::UnitResultRetain))
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-2", "FSpec-FR-142-AC-5")]
#[test]
fn u20_affinity_is_the_composed_offset() {
    let x = extended();
    let q = |value, key| x.quantity(whole(value), key);
    let mut meter = limits(0, 0, 0, 0, 0, 0);
    assert_eq!(
        evaluate_quantity(
            QuantityOperation::Add(x.at(&q(1, x.u1.clone())), x.at(&q(2, x.u1.clone()))),
            &mut meter
        ),
        typed(IllTypedCause::AffineUnitArithmetic)
    );
    assert_eq!(
        evaluate_quantity(
            QuantityOperation::Multiply(x.at(&q(1, x.u3.clone())), x.at(&q(1, x.base.m.clone()))),
            &mut meter
        ),
        typed(IllTypedCause::AffineUnitArithmetic)
    );
    assert!(admitted_points(&meter).as_slice().is_empty());
    let mut meter = limits(4, 0, 0, 2, 5, 1);
    assert_eq!(
        evaluated(
            QuantityOperation::Add(x.at(&q(1, x.u2.clone())), x.at(&q(2, x.u2.clone()))),
            &mut meter
        ),
        Outcome::Completed(q(3, x.u2.clone()))
    );
    assert!(!admitted_points(&meter)
        .as_slice()
        .contains(&ChargePoint::UnitEdge));
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-6", "FSpec-FR-142-AC-7")]
#[test]
fn u21_zero_base_power_is_one_at_zero_and_undefined_below() {
    let f = fixture();
    let zero = f.quantity(whole(0), f.m.clone());
    let mut meter = limits(1, 0, 0, 1, 4, 1);
    let result = exact(evaluated(
        QuantityOperation::Power(f.at(&zero), &int(0)),
        &mut meter,
    ));
    assert_eq!(result.magnitude(), &whole(1));
    assert_eq!(*result.unit(), compound_unit(&f, &[]).id().unwrap());
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitTargetDomain,
            ChargePoint::UnitResultRetain,
        ]
    );
    let negative = int(-1);
    let mut meter = limits(1, 0, 0, 1, 1, 0);
    assert_eq!(
        evaluated(QuantityOperation::Power(f.at(&zero), &negative), &mut meter),
        Outcome::Undefined(Undefined::DivisionByZero)
    );
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [ChargePoint::UnitIdentityRead]
    );
    assert_eq!(
        evaluated(
            QuantityOperation::Power(f.at(&zero), &negative),
            &mut limits(1, 0, 0, 1, 0, 0)
        ),
        Outcome::Incomplete(work_denied(0, ChargePoint::UnitIdentityRead))
    );
}

#[trace(
    "FSpec-TC-187",
    "FSpec-FR-142-AC-2",
    "FSpec-FR-142-AC-4",
    "FSpec-FR-142-AC-10"
)]
#[test]
fn u22_declared_conversion_requires_one_dimension_node() {
    let x = extended();
    let one_n_m = x.quantity(whole(1), x.n_m.clone());
    let mut meter = limits(0, 0, 0, 0, 0, 0);
    assert_eq!(
        convert_quantity(
            x.at(&one_n_m),
            &x.unit(x.joule.clone()),
            &QuantityTarget::Exact,
            &mut meter
        ),
        typed(IllTypedCause::IncompatibleDimensions)
    );
    assert!(admitted_points(&meter).as_slice().is_empty());
    assert_eq!(
        evaluate_quantity(
            QuantityOperation::Add(x.at(&one_n_m), x.at(&x.quantity(whole(1), x.joule.clone()))),
            &mut unlimited()
        ),
        // The nominal rule guards only direct conversion; addition compares
        // base-dimension maps, then requires the identical unit.
        typed(IllTypedCause::DistinctUnits)
    );
    let square = exact(evaluated(
        QuantityOperation::Power(x.at(&x.quantity(whole(2), x.base.m.clone())), &int(2)),
        &mut unlimited(),
    ));
    // A compound operand reads its unit from a table that holds it.
    let mut units = x.units.clone();
    units
        .insert(QuantityUnit::Compound(
            x.graph
                .compound_unit(compound(&[(x.base.m.clone(), "2")]).terms())
                .unwrap(),
        ))
        .unwrap();
    let mut meter = limits(3, 0, 0, 1, 3, 1);
    assert_eq!(
        converted(
            units.resolve(&square).unwrap(),
            &x.unit(x.m2.clone()),
            &QuantityTarget::Exact,
            &mut meter
        ),
        Outcome::Completed(ConvertedValue::Exact(whole(4)))
    );
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitTargetDomain,
            ChargePoint::UnitResultRetain,
        ]
    );
    let to_cm2 = |meter: &mut Meter| {
        converted(
            units.resolve(&square).unwrap(),
            &x.unit(x.cm2.clone()),
            &QuantityTarget::Exact,
            meter,
        )
    };
    let mut meter = limits(17, 0, 1, 1, 6, 1);
    assert_eq!(
        to_cm2(&mut meter),
        Outcome::Completed(ConvertedValue::Exact(whole(40_000)))
    );
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitEdge,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitTargetDomain,
            ChargePoint::UnitResultRetain,
        ]
    );
    assert_eq!(
        // The divide event's `bits(4) + bits(10000) = 17` after the subtract
        // event's 5.
        to_cm2(&mut limits(16, 0, 1, 1, 6, 1)),
        Outcome::Incomplete(Incomplete {
            limit_kind: LimitKind::IntegerBits,
            limit: 16,
            consumed: 5,
            next_charge: int(17),
            charge_point: ChargePoint::UnitRationalArithmetic,
        })
    );
    // Nominal identity guards only direct declared-to-declared conversion: a
    // pivot through the coherent compound unit is admitted.
    let mut terms = [
        (x.base.m.clone(), "2"),
        (x.kg.clone(), "1"),
        (x.base.s.clone(), "-2"),
    ];
    terms.sort_by(|(a, _), (b, _)| a.cmp(b));
    let compound = QuantityUnit::Compound(x.graph.compound_unit(compound(&terms).terms()).unwrap());
    let Outcome::Completed(ConvertedValue::Exact(pivot)) = converted(
        x.at(&x.quantity(whole(5), x.n_m.clone())),
        &compound,
        &QuantityTarget::Exact,
        &mut unlimited(),
    ) else {
        panic!("declared to compound did not complete");
    };
    assert_eq!(pivot, whole(5));
    let pivot = Quantity::new(pivot, compound.id().unwrap());
    units.insert(compound).unwrap();
    assert_eq!(
        converted(
            units.resolve(&pivot).unwrap(),
            &x.unit(x.joule.clone()),
            &QuantityTarget::Exact,
            &mut unlimited()
        ),
        Outcome::Completed(ConvertedValue::Exact(whole(5)))
    );
}

#[trace(
    "FSpec-TC-187",
    "FSpec-FR-142-AC-5",
    "FSpec-FR-142-AC-7",
    "FSpec-FR-142-AC-9"
)]
#[test]
fn u23_comparison_uses_root_values_of_the_identical_unit() {
    let x = extended();
    let q = |value, key| x.quantity(whole(value), key);
    let (one, two) = (q(1, x.base.deg_c.clone()), q(2, x.base.deg_c.clone()));
    let mut meter = limits(15, 0, 2, 2, 9, 1);
    assert_eq!(
        compare_quantity(ComparisonOperator::Less, x.at(&one), x.at(&two), &mut meter),
        Ok(Outcome::Completed(true))
    );
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitEdge,
            ChargePoint::UnitEdge,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitResultRetain,
        ]
    );
    assert_eq!(
        compare_quantity(
            ComparisonOperator::Less,
            x.at(&one),
            x.at(&two),
            &mut limits(15, 0, 2, 2, 8, 1)
        ),
        Ok(Outcome::Incomplete(work_denied(
            8,
            ChargePoint::UnitResultRetain
        )))
    );
    let (one_rev, two_rev) = (q(1, x.rev.clone()), q(2, x.rev.clone()));
    assert_eq!(
        compare_quantity(
            ComparisonOperator::Less,
            x.at(&one_rev),
            x.at(&two_rev),
            &mut unlimited()
        ),
        Ok(Outcome::Completed(false))
    );
    for (operator, expected) in ComparisonOperator::ALL
        .into_iter()
        .zip([false, true, false, false, true, true])
    {
        assert_eq!(
            compare_quantity(operator, x.at(&one_rev), x.at(&two_rev), &mut unlimited()),
            Ok(Outcome::Completed(expected)),
            "{operator:?}"
        );
    }
    assert_eq!(
        compare_quantity(
            ComparisonOperator::Equal,
            x.at(&one),
            x.at(&one),
            &mut unlimited()
        ),
        Ok(Outcome::Completed(true))
    );
    let (zero_c, thirty_two_f) = (q(0, x.base.deg_c.clone()), q(32, x.base.deg_f.clone()));
    let mut meter = limits(0, 0, 0, 0, 0, 0);
    for operator in [ComparisonOperator::Less, ComparisonOperator::Equal] {
        assert_eq!(
            compare_quantity(operator, x.at(&zero_c), x.at(&thirty_two_f), &mut meter),
            typed(IllTypedCause::DistinctUnits)
        );
    }
    assert!(admitted_points(&meter).as_slice().is_empty());
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-1", "FSpec-FR-142-AC-7")]
#[test]
fn u24_identical_unit_addition_traverses_no_edge() {
    let f = fixture();
    let mut meter = limits(4, 0, 0, 2, 5, 1);
    assert_eq!(
        evaluated(
            QuantityOperation::Add(
                f.at(&f.quantity(whole(1), f.cm.clone())),
                f.at(&f.quantity(whole(2), f.cm.clone()))
            ),
            &mut meter
        ),
        Outcome::Completed(f.quantity(whole(3), f.cm.clone()))
    );
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitTargetDomain,
            ChargePoint::UnitResultRetain,
        ]
    );
}

#[trace(
    "FSpec-TC-187",
    "FSpec-FR-142-AC-2",
    "FSpec-FR-142-AC-4",
    "FSpec-FR-142-AC-10"
)]
#[test]
fn u25_compound_pivot_between_nominal_dimensions() {
    let x = extended();
    let mut terms = [
        (x.base.m.clone(), "2"),
        (x.kg.clone(), "1"),
        (x.base.s.clone(), "-2"),
    ];
    terms.sort_by(|(a, _), (b, _)| a.cmp(b));
    let compound = QuantityUnit::Compound(x.graph.compound_unit(compound(&terms).terms()).unwrap());
    let no_edge = [
        ChargePoint::UnitIdentityRead,
        ChargePoint::UnitTargetDomain,
        ChargePoint::UnitResultRetain,
    ];
    let mut meter = limits(1, 0, 0, 1, 3, 1);
    let Outcome::Completed(ConvertedValue::Exact(pivot)) = converted(
        x.at(&x.quantity(whole(1), x.n_m.clone())),
        &compound,
        &QuantityTarget::Exact,
        &mut meter,
    ) else {
        panic!("N_m to the compound unit did not complete");
    };
    assert_eq!(admitted_points(&meter).as_slice(), no_edge);
    let pivot = Quantity::new(pivot, compound.id().unwrap());
    let mut units = x.units.clone();
    units.insert(compound).unwrap();
    let mut meter = limits(1, 0, 0, 1, 3, 1);
    assert_eq!(
        converted(
            units.resolve(&pivot).unwrap(),
            &x.unit(x.joule.clone()),
            &QuantityTarget::Exact,
            &mut meter
        ),
        Outcome::Completed(ConvertedValue::Exact(whole(1)))
    );
    assert_eq!(admitted_points(&meter).as_slice(), no_edge);
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-5", "FSpec-FR-142-AC-7")]
#[test]
fn u26_conversion_has_no_common_ancestor_shortcut() {
    let x = extended();
    let one = x.quantity(whole(1), x.u2.clone());
    let run = |meter: &mut Meter| {
        converted(
            x.at(&one),
            &x.unit(x.u1.clone()),
            &QuantityTarget::Exact,
            meter,
        )
    };
    let mut meter = limits(6, 0, 3, 1, 12, 1);
    assert_eq!(
        run(&mut meter),
        Outcome::Completed(ConvertedValue::Exact(whole(-9)))
    );
    let mut expected = vec![ChargePoint::UnitIdentityRead];
    expected.extend([ChargePoint::UnitEdge; 3]);
    expected.extend([ChargePoint::UnitRationalArithmetic; 6]);
    expected.extend([ChargePoint::UnitTargetDomain, ChargePoint::UnitResultRetain]);
    assert_eq!(admitted_points(&meter).as_slice(), expected);
    assert_eq!(
        run(&mut limits(6, 0, 2, 1, 12, 1)),
        Outcome::Incomplete(Incomplete {
            limit_kind: LimitKind::UnitEdges,
            limit: 2,
            consumed: 2,
            next_charge: int(3),
            charge_point: ChargePoint::UnitEdge,
        })
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-6", "FSpec-FR-142-AC-7")]
#[test]
fn u27_zero_divisor_is_undefined_after_the_reads() {
    let f = fixture();
    let (one, zero) = (
        f.quantity(whole(1), f.cm.clone()),
        f.quantity(whole(0), f.cm.clone()),
    );
    let operation = QuantityOperation::Divide(f.at(&one), f.at(&zero));
    let mut meter = limits(1, 0, 0, 2, 2, 0);
    assert_eq!(
        evaluated(operation, &mut meter),
        Outcome::Undefined(Undefined::DivisionByZero)
    );
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [ChargePoint::UnitIdentityRead, ChargePoint::UnitIdentityRead]
    );
    assert_eq!(
        evaluated(operation, &mut limits(1, 0, 0, 2, 1, 0)),
        Outcome::Incomplete(work_denied(1, ChargePoint::UnitIdentityRead))
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-5", "FSpec-FR-142-AC-7")]
#[test]
fn u28_multiplication_charges_left_then_right_then_the_product() {
    let f = fixture();
    let (cm, inch) = (
        f.quantity(whole(1), f.cm.clone()),
        f.quantity(whole(1), f.inch.clone()),
    );
    let operation = QuantityOperation::Multiply(f.at(&cm), f.at(&inch));
    let mut meter = limits(20, 0, 2, 2, 11, 1);
    let product = exact(evaluated(operation, &mut meter));
    assert_eq!(product.magnitude(), &ratio(127, 500_000));
    assert_eq!(
        *product.unit(),
        compound_unit(&f, &[(f.m.clone(), "2")]).id().unwrap()
    );
    let mut expected = vec![ChargePoint::UnitIdentityRead; 2];
    expected.extend([ChargePoint::UnitEdge; 2]);
    expected.extend([ChargePoint::UnitRationalArithmetic; 5]);
    expected.extend([ChargePoint::UnitTargetDomain, ChargePoint::UnitResultRetain]);
    assert_eq!(admitted_points(&meter).as_slice(), expected);
    let bits_denied = |limit: u64, consumed: u64| {
        Outcome::Incomplete(Incomplete {
            limit_kind: LimitKind::IntegerBits,
            limit,
            consumed,
            next_charge: Integer::from(limit + 1),
            charge_point: ChargePoint::UnitRationalArithmetic,
        })
    };
    assert_eq!(
        evaluated(operation, &mut limits(13, 0, 2, 2, 11, 1)),
        bits_denied(13, 9)
    );
    assert_eq!(
        evaluated(operation, &mut limits(19, 0, 2, 2, 11, 1)),
        bits_denied(19, 15)
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-3", "FSpec-FR-142-AC-7")]
#[test]
fn u29_integer_target_charges_integer_bits_only() {
    let f = fixture();
    let inch = f.quantity(whole(1), f.inch.clone());
    let run = |source: &Quantity, rounding, meter: &mut Meter| {
        converted(
            f.at(source),
            &f.unit(f.m.clone()),
            &integer_target(-2, 2, rounding),
            meter,
        )
    };
    let mut meter = limits(15, 0, 1, 1, 4, 1);
    assert!(matches!(
        run(&inch, RoundingMode::Exact, &mut meter),
        Outcome::Refused(Refusal::InexactDecimal { .. })
    ));
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitEdge,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitRationalArithmetic,
        ]
    );
    assert_eq!(
        run(
            &inch,
            RoundingMode::NearestEven,
            &mut limits(15, 0, 1, 1, 4, 1)
        ),
        Outcome::Incomplete(work_denied(4, ChargePoint::UnitTargetDomain))
    );
    let Outcome::Completed(ConvertedValue::Integer { value, .. }) = run(
        &inch,
        RoundingMode::NearestEven,
        &mut limits(15, 0, 1, 1, 6, 1),
    ) else {
        panic!("nearest-even did not complete");
    };
    assert_eq!(value.value(), &int(0));
    let three = f.quantity(whole(3), f.m.clone());
    let mut meter = limits(2, 0, 0, 1, 2, 0);
    assert!(matches!(
        run(&three, RoundingMode::Exact, &mut meter),
        Outcome::Refused(Refusal::IntegerOutOfDomain { target })
            if *target == IntegerInterval::spanning(int(-2), int(2))
    ));
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [ChargePoint::UnitIdentityRead, ChargePoint::UnitTargetDomain]
    );
    assert_eq!(
        run(&three, RoundingMode::Exact, &mut limits(2, 0, 0, 1, 1, 0)),
        Outcome::Incomplete(work_denied(1, ChargePoint::UnitTargetDomain))
    );
}

/// A carried `Decimal[lower, upper; smin, smax; mode]` conversion target.
fn carried_decimal(
    lower: i64,
    upper: i64,
    scales: (u64, u64),
    mode: RoundingMode,
) -> QuantityTarget {
    QuantityTarget::Carried(filament_exact::QuantityCarrier::Decimal(
        DecimalType::new(int(lower), int(upper), scales.0, scales.1, mode).unwrap(),
    ))
}

/// A carried `Int[lower, upper; mode]` conversion target.
fn carried_integer(lower: i64, upper: i64, rounding: RoundingMode) -> QuantityTarget {
    QuantityTarget::Carried(filament_exact::QuantityCarrier::Integer {
        domain: IntegerInterval::new(int(lower), int(upper)).unwrap(),
        rounding,
    })
}

/// A carried `Rational[n1, n2; d1, d2]` conversion target.
fn carried_rational(numerator: (i64, i64), denominator: (i64, i64)) -> QuantityTarget {
    QuantityTarget::Carried(filament_exact::QuantityCarrier::Rational(
        RationalDomain::new(
            IntegerInterval::new(int(numerator.0), int(numerator.1)).unwrap(),
            IntegerInterval::new(int(denominator.0), int(denominator.1)).unwrap(),
        )
        .unwrap(),
    ))
}

fn is_inexact_conversion(outcome: &Outcome<ConvertedValue>) -> bool {
    matches!(outcome, Outcome::Refused(Refusal::InexactConversion { .. }))
}

/// FR-497-AC-8 (TC-1287): exact carried-rational conversion checks the
/// rational carrier after `unit.target-domain`, preserves its typed refusal,
/// and converts a value back to the source centimetre unit.
#[trace("FR-497-AC-8", "TC-1287", "FSpec-FR-142-AC-31")]
#[test]
fn carried_rational_conversion_enforces_its_domain_after_target_charge() {
    let f = fixture();
    let metre = f.unit(f.m.clone());
    let carrier = carried_rational((-3, 7), (1, 12));

    for (value, unit, expected) in [
        (ratio(25, 1), f.cm.clone(), ratio(1, 4)),
        (ratio(-3, 1), f.m.clone(), ratio(-3, 1)),
    ] {
        let source = f.quantity(value, unit);
        assert_eq!(
            converted(f.at(&source), &metre, &carrier, &mut unlimited()),
            Outcome::Completed(ConvertedValue::Exact(expected)),
        );
    }

    for (value, unit) in [
        (ratio(1, 1), f.inch.clone()),
        (ratio(8, 1), f.m.clone()),
        (ratio(-4, 1), f.m.clone()),
    ] {
        let source = f.quantity(value, unit);
        let mut meter = unlimited();
        let outcome = converted(f.at(&source), &metre, &carrier, &mut meter);
        let Outcome::Refused(Refusal::RationalOutOfDomain { target }) = outcome else {
            panic!("the rational carrier refuses without inexact-conversion: {outcome:?}");
        };
        assert_eq!(
            target.as_ref(),
            &RationalDomain::new(
                IntegerInterval::new(int(-3), int(7)).unwrap(),
                IntegerInterval::new(int(1), int(12)).unwrap(),
            )
            .unwrap(),
        );
        let points = admitted_points(&meter);
        assert_eq!(points.last(), Some(&ChargePoint::UnitTargetDomain));
        assert!(!points.contains(&ChargePoint::UnitResultRetain));
        assert_eq!(meter.consumed(LimitKind::ResultUnits), 0);
    }

    let eight = f.quantity(whole(8), f.m.clone());
    assert_eq!(
        converted(
            f.at(&eight),
            &metre,
            &carrier,
            &mut limits(u64::MAX, u64::MAX, 0, 1, 1, 0),
        ),
        Outcome::Incomplete(work_denied(1, ChargePoint::UnitTargetDomain)),
    );

    let quarter_metre = f.quantity(ratio(1, 4), f.m.clone());
    assert_eq!(
        converted(
            f.at(&quarter_metre),
            &f.unit(f.cm.clone()),
            &QuantityTarget::Exact,
            &mut unlimited(),
        ),
        Outcome::Completed(ConvertedValue::Exact(whole(25))),
    );
}

/// FR-497-AC-4 (U07, U16, U29; `CQ-E01`, `CQ-E02`, `CQ-E07`, `CQ-E08`,
/// `CQ-E12`, `CQ-E13`, `CQ-E20`): an off-grid value into an exact carrier
/// refuses `inexact_conversion` with the carrier as `expected`, after one
/// read, one edge and two rational events and before `unit.target-domain`,
/// and stays a refusal under work limits six and four; on-grid values convert.
#[trace(
    "FR-497-AC-4",
    "TC-1287",
    "FSpec-TC-187",
    "FSpec-FR-142-AC-28",
    "FSpec-FR-142-AC-29"
)]
#[test]
fn an_off_grid_value_into_an_exact_carrier_refuses_before_the_target_domain() {
    let f = fixture();
    let inch = f.quantity(whole(1), f.inch.clone());
    let metre = f.unit(f.m.clone());
    let decimal = carried_decimal(-100, 100, (2, 2), RoundingMode::Exact);
    let integer = carried_integer(-2, 2, RoundingMode::Exact);
    let below_smax = carried_decimal(-100, 100, (0, 2), RoundingMode::Exact);

    for (label, target) in [
        ("Decimal[-100, 100; 2, 2]", &decimal),
        ("Int[-2, 2]", &integer),
        ("Decimal[-100, 100; 0, 2]", &below_smax),
    ] {
        for work in [6, 4] {
            let mut meter = limits(15, 5, 1, 1, work, 1);
            let outcome = converted(f.at(&inch), &metre, target, &mut meter);
            assert!(
                is_inexact_conversion(&outcome),
                "{label} under work {work}: {outcome:?}"
            );
            assert_eq!(
                admitted_points(&meter).as_slice(),
                [
                    ChargePoint::UnitIdentityRead,
                    ChargePoint::UnitEdge,
                    ChargePoint::UnitRationalArithmetic,
                    ChargePoint::UnitRationalArithmetic,
                ],
                "{label} under work {work}: refused before unit.target-domain"
            );
            assert_eq!(
                meter.consumed(LimitKind::ResultUnits),
                0,
                "{label}: no value"
            );
        }
    }

    let mut meter = unlimited();
    let Outcome::Refused(Refusal::InexactConversion { target }) =
        converted(f.at(&inch), &metre, &decimal, &mut meter)
    else {
        panic!("1 in into an exact Decimal carrier refuses");
    };
    let filament_exact::InexactTarget::Decimal(expected) = target else {
        panic!("the expected type is the Decimal carrier: {target:?}");
    };
    assert_eq!(
        (expected.lower(), expected.upper()),
        (&int(-100), &int(100))
    );
    let Outcome::Refused(Refusal::InexactConversion { target }) =
        converted(f.at(&inch), &metre, &integer, &mut unlimited())
    else {
        panic!("1 in into an exact Int carrier refuses");
    };
    assert!(matches!(
        target,
        filament_exact::InexactTarget::Integer(interval)
            if *interval == IntegerInterval::spanning(int(-2), int(2))
    ));

    let centimetres = f.quantity(whole(25), f.cm.clone());
    let Outcome::Completed(ConvertedValue::Decimal(result)) =
        converted(f.at(&centimetres), &metre, &decimal, &mut unlimited())
    else {
        panic!("25 cm into an exact Decimal carrier converts");
    };
    assert_eq!(result.value().representation().coefficient(), &int(25));
    assert_eq!(result.value().representation().scale(), 2);
    assert!(result.loss().is_none(), "an on-grid value has no loss");

    let two = f.quantity(whole(2), f.m.clone());
    assert_eq!(
        converted(f.at(&two), &metre, &integer, &mut unlimited()),
        Outcome::Completed(ConvertedValue::Integer {
            value: IntegerInterval::new(int(-2), int(2))
                .unwrap()
                .admit(int(2))
                .unwrap(),
            loss: None,
        })
    );
}

/// FR-497-AC-5 (U08, U17, U18, U29; FSpec FR-142-AC-29): an on-grid value
/// outside the carrier's bounds refuses by membership after
/// `unit.target-domain` and before `unit.result-retain`; a denied
/// `unit.target-domain` charge is `incomplete` there; an inexact value that is
/// also out of bounds refuses `inexact_conversion`.
#[trace("FR-497-AC-5", "TC-1287", "FSpec-TC-187", "FSpec-FR-142-AC-29")]
#[test]
fn carrier_bounds_are_checked_after_the_target_domain_charge() {
    let f = fixture();
    let metre = f.unit(f.m.clone());
    let target = carried_decimal(-2, 2, (0, 0), RoundingMode::Exact);
    for value in [-2, 2] {
        let source = f.quantity(whole(value), f.m.clone());
        let mut meter = unlimited();
        let Outcome::Completed(ConvertedValue::Decimal(result)) =
            converted(f.at(&source), &metre, &target, &mut meter)
        else {
            panic!("{value} m is inside the carrier");
        };
        assert_eq!(value_of(result.value()), value);
        assert_eq!(
            admitted_points(&meter).as_slice().last(),
            Some(&ChargePoint::UnitResultRetain)
        );
    }
    for value in [-3, 3] {
        let source = f.quantity(whole(value), f.m.clone());
        let mut meter = unlimited();
        assert!(
            matches!(
                converted(f.at(&source), &metre, &target, &mut meter),
                Outcome::Refused(Refusal::DecimalOutOfDomain { .. })
            ),
            "{value} m refuses by membership"
        );
        assert_eq!(
            admitted_points(&meter).as_slice(),
            [ChargePoint::UnitIdentityRead, ChargePoint::UnitTargetDomain],
            "{value} m: after unit.target-domain, before unit.result-retain"
        );
        assert_eq!(meter.consumed(LimitKind::ResultUnits), 0);
    }

    let three = f.quantity(whole(3), f.m.clone());
    assert!(matches!(
        converted(f.at(&three), &metre, &target, &mut limits(2, 1, 0, 1, 2, 0)),
        Outcome::Refused(Refusal::DecimalOutOfDomain { .. })
    ));
    assert_eq!(
        converted(f.at(&three), &metre, &target, &mut limits(2, 1, 0, 1, 1, 0)),
        Outcome::Incomplete(work_denied(1, ChargePoint::UnitTargetDomain))
    );

    let huge_scale = carried_decimal(0, 1, (0, u64::from(u32::MAX)), RoundingMode::Exact);
    let one = f.quantity(whole(1), f.m.clone());
    let mut meter = limits(u64::MAX, 64, 0, 1, 2, 1);
    assert_eq!(
        converted(f.at(&one), &metre, &huge_scale, &mut meter),
        Outcome::Incomplete(Incomplete {
            limit_kind: LimitKind::DecimalDigits,
            limit: 64,
            consumed: 0,
            next_charge: Integer::from(4_294_967_296_u64),
            charge_point: ChargePoint::UnitTargetDomain,
        })
    );
    assert_eq!(
        meter.consumed(LimitKind::DecimalDigits),
        0,
        "the retained coefficient is never materialized"
    );

    let integer = carried_integer(-2, 2, RoundingMode::Exact);
    let mut meter = unlimited();
    assert!(matches!(
        converted(f.at(&three), &metre, &integer, &mut meter),
        Outcome::Refused(Refusal::IntegerOutOfDomain { target })
            if *target == IntegerInterval::spanning(int(-2), int(2))
    ));
    assert!(!admitted_points(&meter).contains(&ChargePoint::UnitResultRetain));

    // 3 m plus one inch is off the integer grid and above the bound: the
    // inexactness refusal comes first, and stays a refusal under a work limit
    // that would deny the later `unit.target-domain` charge.
    let inexact_outside = f.quantity(ratio(15127, 5000), f.m.clone());
    for work in [u64::MAX, 1] {
        let outcome = converted(
            f.at(&inexact_outside),
            &metre,
            &integer,
            &mut limits(u64::MAX, u64::MAX, 0, 1, work, 1),
        );
        assert!(
            is_inexact_conversion(&outcome),
            "inexact and outside under work {work}: {outcome:?}"
        );
    }
}

/// FR-497-AC-6 (U44; `CQ-E17` to `CQ-E19`): a `nearest-even` carrier rounds
/// with a `DecimalLoss` record before the bounds check, and the U07, U16 and
/// U29 `nearest-even` outcomes are those of the uncarried targets.
#[trace("FR-497-AC-6", "TC-1287", "FSpec-TC-187", "FSpec-FR-142-AC-30")]
#[test]
fn a_rounding_carrier_rounds_before_its_bounds_with_a_loss_record() {
    let f = fixture();
    let metre = f.unit(f.m.clone());
    let inch = f.quantity(whole(1), f.inch.clone());

    let carried = carried_decimal(-1000, 1000, (2, 2), RoundingMode::NearestEven);
    let uncarried = decimal_type(-1000, 1000, 2, RoundingMode::NearestEven);
    let mut carried_meter = limits(15, 5, 1, 1, 6, 1);
    let mut uncarried_meter = limits(15, 5, 1, 1, 6, 1);
    let carried_outcome = converted(f.at(&inch), &metre, &carried, &mut carried_meter);
    assert_eq!(
        carried_outcome,
        converted(f.at(&inch), &metre, &uncarried, &mut uncarried_meter),
        "U07/U16: the carried nearest-even outcome is the uncarried one"
    );
    assert_eq!(
        admitted_points(&carried_meter),
        admitted_points(&uncarried_meter)
    );
    let Outcome::Completed(ConvertedValue::Decimal(result)) = carried_outcome else {
        panic!("nearest-even completes");
    };
    assert_eq!(value_of(result.value()), 3);
    let loss = result.loss().expect("the rounding is recorded");
    assert_eq!(loss.mode(), RoundingMode::NearestEven);
    assert_eq!(
        converted(
            f.at(&inch),
            &metre,
            &carried,
            &mut limits(15, 5, 1, 1, 4, 1)
        ),
        Outcome::Incomplete(work_denied(4, ChargePoint::UnitTargetDomain)),
        "U16: rounding then a denied unit.target-domain"
    );

    let carried_int = carried_integer(-2, 2, RoundingMode::NearestEven);
    let Outcome::Completed(ConvertedValue::Integer { value, loss }) = converted(
        f.at(&inch),
        &metre,
        &carried_int,
        &mut limits(15, 0, 1, 1, 6, 1),
    ) else {
        panic!("U29 nearest-even completes");
    };
    assert_eq!(value.value(), &int(0));
    assert!(loss.is_some(), "U29: the scale-zero rounding is recorded");

    // Rounding precedes the bounds check: 2.4 m rounds into Int[-2, 2] and
    // 2.6 m rounds to 3, outside it.
    let inside = f.quantity(ratio(12, 5), f.m.clone());
    assert!(matches!(
        converted(f.at(&inside), &metre, &carried_int, &mut unlimited()),
        Outcome::Completed(ConvertedValue::Integer { loss: Some(_), .. })
    ));
    let outside = f.quantity(ratio(13, 5), f.m.clone());
    assert!(matches!(
        converted(f.at(&outside), &metre, &carried_int, &mut unlimited()),
        Outcome::Refused(Refusal::IntegerOutOfDomain { .. })
    ));
}

fn integer_target(lower: i64, upper: i64, rounding: RoundingMode) -> QuantityTarget {
    QuantityTarget::Integer {
        domain: IntegerInterval::new(int(lower), int(upper)).unwrap(),
        rounding,
    }
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-3", "FSpec-FR-142-AC-7")]
#[test]
fn integer_target_places_at_scale_zero_then_admits_the_integer_domain() {
    let f = fixture();
    let centimetres = f.quantity(whole(250), f.cm.clone());
    let run = |target: &QuantityTarget, meter: &mut Meter| {
        converted(f.at(&centimetres), &f.unit(f.m.clone()), target, meter)
    };
    let mut meter = unlimited();
    // FR-096: an integer target's refusal names the declared `Int[-10, 10]`,
    // not the scale-zero placement type.
    let Outcome::Refused(Refusal::InexactDecimal { target }) =
        run(&integer_target(-10, 10, RoundingMode::Exact), &mut meter)
    else {
        panic!("strict exact refuses 2.5 m at an integer target");
    };
    assert!(matches!(
        target,
        filament_exact::InexactTarget::Integer(interval)
            if *interval == IntegerInterval::spanning(Integer::from(-10_i64), Integer::from(10_i64))
    ));
    assert!(!admitted_points(&meter).contains(&ChargePoint::UnitTargetDomain));

    let mut meter = unlimited();
    let Outcome::Completed(ConvertedValue::Integer { value, loss }) = run(
        &integer_target(-10, 10, RoundingMode::NearestEven),
        &mut meter,
    ) else {
        panic!("integer conversion did not complete");
    };
    assert_eq!(value.value(), &int(2));
    let loss = loss.unwrap();
    assert_eq!(
        (loss.exact_numerator().clone(), loss.exact_denominator()),
        (int(5), int(2))
    );
    assert_eq!(
        (loss.rounded_coefficient(), loss.rounded_scale()),
        (&int(2), 0)
    );
    assert_eq!(
        admitted_points(&meter).as_slice(),
        [
            ChargePoint::UnitIdentityRead,
            ChargePoint::UnitEdge,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitRationalArithmetic,
            ChargePoint::UnitTargetDomain,
            ChargePoint::UnitResultRetain,
        ]
    );
    assert_eq!(meter.consumed(LimitKind::DecimalDigits), 0);

    let exact_three = f.quantity(whole(300), f.cm.clone());
    let mut meter = unlimited();
    assert!(matches!(
        converted(
            f.at(&exact_three),
            &f.unit(f.m.clone()),
            &integer_target(-2, 2, RoundingMode::Exact),
            &mut meter
        ),
        Outcome::Refused(Refusal::IntegerOutOfDomain { target })
            if *target == IntegerInterval::spanning(int(-2), int(2))
    ));
    assert_eq!(
        admitted_points(&meter).as_slice().last(),
        Some(&ChargePoint::UnitTargetDomain)
    );
    assert_eq!(
        converted(
            f.at(&exact_three),
            &f.unit(f.m.clone()),
            &integer_target(-3, 3, RoundingMode::Exact),
            &mut unlimited()
        ),
        Outcome::Completed(ConvertedValue::Integer {
            value: IntegerInterval::new(int(-3), int(3))
                .unwrap()
                .admit(int(3))
                .unwrap(),
            loss: None,
        })
    );
}

// ---- generated graphs --------------------------------------------------------

/// A deterministic SplitMix64 stream.
struct Stream(u64);

impl Stream {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn signed(&mut self, magnitude: u64) -> i64 {
        i64::try_from(self.below(2 * magnitude + 1)).unwrap() - i64::try_from(magnitude).unwrap()
    }
}

/// An independent oracle fraction `(numerator, denominator)` in `i128`.
type Fraction = (i128, i128);

fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 {
        a.abs()
    } else {
        gcd(b, a % b)
    }
}

fn reduce(numerator: i128, denominator: i128) -> Fraction {
    let sign = if denominator < 0 { -1 } else { 1 };
    let divisor = gcd(numerator, denominator).max(1);
    (sign * numerator / divisor, sign * denominator / divisor)
}

fn as_rational((numerator, denominator): Fraction) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator)).unwrap()
}

#[trace(
    "FSpec-TC-187",
    "FSpec-FR-142-AC-1",
    "FSpec-FR-142-AC-5",
    "FSpec-FR-142-AC-7"
)]
#[test]
fn generated_unit_graphs_match_the_affine_oracle_and_every_denial() {
    let mut stream = Stream(187);
    for graph_index in 0..24 {
        let mut nodes = Nodes::default();
        let length = nodes.dimension(base_dimension("example-model", "Length"));
        let root = nodes.unit(root_json("root", length.clone()));
        // Each generated unit: key, target index, scale, offset, composed map.
        let mut maps: Vec<(NodeKey, Fraction, Fraction)> = vec![(root.clone(), (1, 1), (0, 1))];
        let count = 1 + stream.below(5);
        for index in 0..count {
            let target = usize::try_from(stream.below(u64::try_from(maps.len()).unwrap())).unwrap();
            let scale = reduce(
                i128::from(stream.signed(6)).max(1) * if stream.below(2) == 0 { 1 } else { -1 },
                i128::from(1 + stream.below(6)),
            );
            let offset = if graph_index % 3 == 0 {
                reduce(
                    i128::from(stream.signed(9)),
                    i128::from(1 + stream.below(4)),
                )
            } else {
                (0, 1)
            };
            let spell = |(n, d): Fraction| (n.to_string(), d.to_string());
            let (scale_text, offset_text) = (spell(scale), spell(offset));
            let (target_key, target_scale, target_offset) = maps[target].clone();
            let key = nodes.unit(unit_json(
                &format!("u{index}"),
                length.clone(),
                Some(target_key),
                (&scale_text.0, &scale_text.1),
                (&offset_text.0, &offset_text.1),
            ));
            // canonical(target(v)) = ts * (s*v + o) + to
            let composed_scale = reduce(target_scale.0 * scale.0, target_scale.1 * scale.1);
            let shifted = reduce(target_scale.0 * offset.0, target_scale.1 * offset.1);
            let composed_offset = reduce(
                shifted.0 * target_offset.1 + target_offset.0 * shifted.1,
                shifted.1 * target_offset.1,
            );
            maps.push((key, composed_scale, composed_offset));
        }
        let graph = nodes.admit().unwrap();
        for (key, scale, offset) in &maps {
            let unit = graph.unit(key.clone()).unwrap();
            assert_eq!(unit.canonical().scale(), &as_rational(*scale));
            assert_eq!(unit.canonical().offset(), &as_rational(*offset));
            assert_eq!(unit.root(), root);
            assert_eq!(unit.is_affine(), offset.0 != 0);
        }
        let units = UnitTable::declared(&graph);
        let declared = |key| QuantityUnit::Declared(Box::new(graph.unit(key).unwrap().clone()));
        for (source, source_scale, source_offset) in &maps {
            for (target, target_scale, target_offset) in &maps {
                let value = reduce(
                    i128::from(stream.signed(20)),
                    i128::from(1 + stream.below(3)),
                );
                // (s*v + o - to) / ts
                let canonical = reduce(
                    source_scale.0 * value.0 * source_offset.1
                        + source_offset.0 * source_scale.1 * value.1,
                    source_scale.1 * value.1 * source_offset.1,
                );
                let lifted = reduce(
                    canonical.0 * target_offset.1 - target_offset.0 * canonical.1,
                    canonical.1 * target_offset.1,
                );
                let expected = reduce(lifted.0 * target_scale.1, lifted.1 * target_scale.0);
                let quantity =
                    Quantity::new(as_rational(value), declared(source.clone()).id().unwrap());
                let at = |quantity| units.resolve(quantity).expect("a declared unit");
                let mut meter = unlimited();
                let Outcome::Completed(conversion) = convert_quantity(
                    at(&quantity),
                    &declared(target.clone()),
                    &QuantityTarget::Exact,
                    &mut meter,
                )
                .expect("well-typed conversion") else {
                    panic!("generated conversion did not complete");
                };
                assert_eq!(conversion.canonical(), &as_rational(canonical));
                assert_eq!(
                    conversion.value(),
                    &ConvertedValue::Exact(as_rational(expected))
                );
                let edges = graph.unit(source.clone()).unwrap().path().len()
                    + graph.unit(target.clone()).unwrap().path().len();
                assert_eq!(
                    meter.consumed(LimitKind::UnitEdges),
                    u64::try_from(edges).unwrap()
                );
                assert_eq!(
                    meter.consumed(LimitKind::WorkUnits),
                    u64::try_from(3 + 3 * edges).unwrap()
                );

                // Every admitted charge denies atomically with the exact record.
                let admitted = admitted_points(&meter).as_slice().to_vec();
                let mut seen: Vec<ChargePoint> = Vec::new();
                for (work, point) in (0_u64..).zip(&admitted) {
                    seen.push(*point);
                    let occurrence =
                        u64::try_from(seen.iter().filter(|p| *p == point).count()).unwrap();
                    let mut denied = unlimited().with_injected_denial(InjectedDenial {
                        point: *point,
                        occurrence: NonZeroU64::new(occurrence).expect("nonzero occurrence"),
                    });
                    assert_eq!(
                        converted(
                            at(&quantity),
                            &declared(target.clone()),
                            &QuantityTarget::Exact,
                            &mut denied
                        ),
                        Outcome::Incomplete(Incomplete {
                            limit_kind: LimitKind::WorkUnits,
                            limit: work,
                            consumed: work,
                            next_charge: int(1),
                            charge_point: *point,
                        })
                    );
                    assert_eq!(denied.consumed(LimitKind::ResultUnits), 0);
                }

                // Arithmetic in the source unit.
                let other = Quantity::new(whole(3), declared(source.clone()).id().unwrap());
                let sum = evaluate_quantity(
                    QuantityOperation::Add(at(&quantity), at(&other)),
                    &mut unlimited(),
                );
                if source_offset.0 != 0 {
                    assert_eq!(sum, typed(IllTypedCause::AffineUnitArithmetic));
                    continue;
                }
                let sum = exact(sum.expect("well-typed operation"));
                assert_eq!(
                    sum.magnitude(),
                    &as_rational(reduce(value.0 + 3 * value.1, value.1))
                );
                let product = exact(evaluated(
                    QuantityOperation::Multiply(at(&quantity), at(&other)),
                    &mut unlimited(),
                ));
                // Both operands convert to the root: canonical(v)*canonical(3).
                let three = reduce(3 * source_scale.0, source_scale.1);
                assert_eq!(
                    product.magnitude(),
                    &as_rational(reduce(canonical.0 * three.0, canonical.1 * three.1))
                );
                assert_eq!(
                    *product.unit(),
                    graph
                        .compound_unit(compound(&[(root.clone(), "2")]).terms())
                        .unwrap()
                        .id()
                        .unwrap()
                );
            }
        }

        // Independent topology mutations of the generated graph.
        let mut two_roots = nodes.clone();
        two_roots.unit(root_json("extra_root", length.clone()));
        assert_eq!(
            two_roots.admit().unwrap_err().cause,
            SemanticGraphCause::DuplicateRoot
        );
        let mut rootless = nodes.clone();
        rootless.units.retain(|(_, key)| *key != root);
        assert_eq!(
            rootless.admit().unwrap_err().cause,
            SemanticGraphCause::UnknownTarget
        );
        let mut zero = nodes.clone();
        zero.units[1].0["scale"] = json!({"numerator": "0", "denominator": "1"});
        assert_eq!(
            zero.admit().unwrap_err().cause,
            SemanticGraphCause::ZeroScale
        );
    }
}
