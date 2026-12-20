// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded nominal quantities retain their exact magnitude interval.
use super::*;
use filament_exact::{BoundedQuantityType, PathSegment, PathSegmentView, Quantity, Rational};
use filament_semantic_value::checking::CheckMode;

fn rational(numerator: i64, denominator: i64) -> Rational {
    exact()
        .ratio(&Integer::from(numerator), &Integer::from(denominator))
        .expect("nonzero denominator")
}

/// A copy of `unit` built through the public constructors.
fn unit_copy(unit: &UnitId) -> UnitId {
    match (unit.declared_key(), unit.compound_terms()) {
        (Some(key), _) => UnitId::Declared(key.clone()),
        (None, Some(terms)) => UnitId::from_compound_terms(
            terms
                .iter()
                .map(|(key, exponent)| {
                    (
                        key.clone(),
                        exponent
                            .checked_copy(bounds(), storage())
                            .expect("within the fixture limits"),
                    )
                })
                .collect(),
            bounds(),
            storage(),
        )
        .expect("within the fixture limits"),
        (None, None) => unreachable!("a unit is declared or compound"),
    }
}

fn bounded(unit: UnitId, min: Option<Rational>, max: Option<Rational>) -> ValueType {
    let endpoint = |value: Rational| Quantity::new(value, unit_copy(&unit));
    ValueType::bounded_quantity(
        BoundedQuantityType::construct(
            unit_copy(&unit),
            min.map(endpoint),
            max.map(endpoint),
            bounds(),
            storage(),
        )
        .expect("bounds use the declared unit"),
        bounds(),
        storage(),
    )
    .expect("within the fixture limits")
}

/// The owned path segments of `key`.
fn path_of(key: &NodeKey) -> Vec<PathSegment> {
    key.view()
        .path()
        .map(|segment| match segment {
            PathSegmentView::Text(text) => PathSegment::Text(text.to_owned()),
            PathSegmentView::Node(nested) => PathSegment::Node(
                crate::check::lowering::owned_key(nested, exact())
                    .expect("within the fixture limits"),
            ),
        })
        .collect()
}

#[trace("TC-413", "FR-092-AC-30")]
#[test]
fn bounded_quantity_identity_retains_both_exact_endpoints_and_unit() {
    let centimetre = UnitPreimage::new(
        owner(),
        vec!["Example".into(), "centimetre".into()],
        node_key(LENGTH),
        Some(node_key(METRE)),
        (&rational(1, 100), &rational(0, 1)),
        bounds(),
        storage(),
    )
    .expect("centimetre targets metre in Length");
    let centimetre_key = centimetre
        .key(bounds(), storage())
        .expect("nominal centimetre identity");
    let graph = admit_unit_graph(
        [
            (dimension("Length"), node_key(LENGTH)),
            (dimension("Time"), node_key(TIME)),
        ],
        [
            (unit("metre", LENGTH), node_key(METRE)),
            (unit("second", TIME), node_key(SECOND)),
            (centimetre, centimetre_key.clone()),
        ],
        &OwnerSelection::new([owner()]),
        bounds(),
        storage(),
    )
    .expect("the shared-dimension unit graph admits");
    let units =
        UnitTable::declared(&graph, bounds(), storage()).expect("within the fixture limits");
    let centimetre = UnitId::Declared(centimetre_key.clone());
    let metre = UnitId::Declared(node_key(METRE));
    assert!(units
        .get(unit_copy(&metre))
        .expect("metre")
        .has_dimension_of(units.get(unit_copy(&centimetre)).expect("centimetre")));
    let value_type = |unit, lo, hi| bounded(unit, Some(lo), Some(hi));
    let types = [
        value_type(unit_copy(&metre), rational(-3, 2), rational(7, 4)),
        value_type(unit_copy(&metre), rational(-6, 4), rational(14, 8)),
        value_type(unit_copy(&metre), rational(-1, 2), rational(7, 4)),
        value_type(metre, rational(-3, 2), rational(8, 4)),
        value_type(
            UnitId::Declared(node_key(SECOND)),
            rational(-3, 2),
            rational(7, 4),
        ),
        value_type(
            UnitId::Declared(node_key(METRE)),
            rational(0, 1),
            rational(20, 1),
        ),
        value_type(centimetre, rational(-3, 2), rational(7, 4)),
    ];
    let (keys, graph) = lower(&[], units, |lowering| {
        types.each_ref().map(|ty| {
            lowering
                .type_node(ty, &generated_location())
                .expect("bounded quantity lowers")
        })
    });
    assert_eq!(
        keys[0], keys[1],
        "equivalent reduced endpoints share identity"
    );
    for key in &keys[2..] {
        assert_ne!(&keys[0], key);
    }
    let node = graph.node(keys[0].clone()).expect("bounded node");
    assert_eq!(node.node_tag(), NodeTag::ScalarType);
    assert_eq!(node.semantic_form(), "bounded_quantity");
    assert!(node.semantic_type().is_none(), "self typed");
    assert!(node.owner().is_none() && node.declaration().is_none() && node.recursion().is_none());
    let rational = graph
        .nodes()
        .find(|node| node.semantic_form() == "rational")
        .expect("rational scalar")
        .key();
    let as_ref = |key| node_ref(&NodeRef::Admitted(key));
    let expected = json!({"term": "aggregate", "members": [
        {"term": "binding", "name": "unit", "value": {"term": "reference", "target": as_ref(node_key(METRE))}},
        {"term": "binding", "name": "min", "value": {"term": "literal", "type": as_ref(rational.clone()), "value_kind": "rational", "value": "-3/2"}},
        {"term": "binding", "name": "max", "value": {"term": "literal", "type": as_ref(rational.clone()), "value_kind": "rational", "value": "7/4"}}
    ]});
    assert_eq!(preimage(node)["body"], expected);
    assert_eq!(
        path_of(&keys[0]),
        vec![
            PathSegment::Text("scalar_type".into()),
            PathSegment::Text("bounded_quantity".into()),
            PathSegment::Node(node_key(METRE)),
            PathSegment::Text("min".into()),
            PathSegment::Node(rational.clone()),
            PathSegment::Text("-3/2".into()),
            PathSegment::Text("max".into()),
            PathSegment::Node(rational),
            PathSegment::Text("7/4".into()),
        ]
    );
    let integer_path = path_of(&keys[5]);
    assert_eq!(
        integer_path[4], integer_path[7],
        "both exact bounds retain their rational type"
    );
    assert_eq!(integer_path[5], PathSegment::Text("0".into()));
    assert_eq!(integer_path[8], PathSegment::Text("20".into()));
    let mut centimetre_path = path_of(&keys[6]);
    assert_eq!(centimetre_path[2], PathSegment::Node(centimetre_key));
    centimetre_path[2] = PathSegment::Node(node_key(METRE));
    assert_eq!(
        centimetre_path,
        path_of(&keys[0]),
        "only the nominal unit changes between same-dimension bounded types"
    );
}

#[trace("TC-413", "FR-092-AC-30")]
#[test]
fn bounded_quantity_missing_reversed_or_compound_endpoints_are_refused() {
    let metre = UnitId::Declared(node_key(METRE));
    let types = [
        bounded(unit_copy(&metre), None, Some(rational(2, 1))),
        bounded(unit_copy(&metre), Some(rational(0, 1)), None),
        bounded(metre, Some(rational(2, 1)), Some(rational(0, 1))),
        bounded(
            UnitId::from_compound_terms(vec![], bounds(), storage())
                .expect("within the fixture limits"),
            Some(rational(0, 1)),
            Some(rational(2, 1)),
        ),
    ];
    let (_, graph) = lower(&[], units(), |lowering| {
        for ty in &types {
            let refusal = lowering
                .type_node(ty, &generated_location())
                .expect_err("unsupported bounded form");
            assert!(matches!(
                refusal.cause.as_ref(),
                CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch)
            ));
        }
    });
    assert!(!graph
        .nodes()
        .any(|node| node.semantic_form() == "bounded_quantity"));
}

#[trace("TC-413", "FR-093-AC-61")]
#[test]
fn bounded_quantity_add_and_less_than_preserve_operand_types() {
    let ty = bounded(
        UnitId::Declared(node_key(METRE)),
        Some(rational(0, 1)),
        Some(rational(2, 1)),
    );
    let package = check_declarations(PackageDeclarations {
        types: TypeEnvironment::default().with_units(units()),
        aliases: vec![
            ("Bounded".into(), copied(&ty)),
            ("Alias".into(), ty),
            ("Length".into(), quantity(METRE)),
        ],
        functions: vec![
            function(
                "add",
                &[("a", named("Bounded")), ("b", named("Alias"))],
                named("Length"),
                Expression::binary(BinaryOperator::Add, name("a"), name("b")),
            ),
            function(
                "lt",
                &[("a", named("Bounded")), ("b", named("Bounded"))],
                builtin(BuiltinType::Boolean),
                Expression::binary(BinaryOperator::Less, name("a"), name("b")),
            ),
        ],
        ..PackageDeclarations::new(
            fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
    });
    let graph = package.semantic_graph();
    let adds = applications(graph, "filament.op.quantity.add");
    assert_eq!(adds.len(), 1);
    assert_eq!(
        preimage(adds[0])["body"]["result_type"],
        node_ref(&NodeRef::Admitted(node_key(METRE)))
    );
    assert_eq!(applications(graph, "filament.op.quantity.lt").len(), 1);
    let bounded_key = graph
        .nodes()
        .find(|node| node.semantic_form() == "bounded_quantity")
        .expect("bounded operand")
        .key();
    assert_eq!(parameter(graph, "a", 0).semantic_type(), Some(bounded_key));
}

#[trace("TC-413", "FR-093-AC-61")]
#[test]
fn bounded_quantity_ordering_keeps_dimension_and_unit_refusals() {
    let length = bounded(
        UnitId::Declared(node_key(METRE)),
        Some(rational(0, 1)),
        Some(rational(2, 1)),
    );
    let declarations = PackageDeclarations {
        types: TypeEnvironment::default().with_units(units()),
        aliases: vec![
            ("Bounded".into(), length),
            ("Time".into(), quantity(SECOND)),
        ],
        functions: vec![function(
            "incompatible",
            &[("a", named("Bounded")), ("b", named("Time"))],
            builtin(BuiltinType::Boolean),
            Expression::binary(BinaryOperator::Less, name("a"), name("b")),
        )],
        ..PackageDeclarations::new(
            fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
    };
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("distinct dimensions refuse");
    assert!(
        refusals.iter().any(|refusal| {
            matches!(
                refusal.cause.as_ref(),
                CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch)
            )
        }),
        "existing dimensional refusal: {refusals:?}"
    );
}

/// FR-093 "Negation" (FR-093-AC-49, TC-1285): a bounded quantity is no
/// operand of the unary `-`; it refuses `ill_typed`/`operator-ineligible`.
#[trace("FR-093-AC-49", "TC-1285")]
#[test]
fn bounded_quantity_negation_is_operator_ineligible() {
    let length = bounded(
        UnitId::Declared(node_key(METRE)),
        Some(rational(0, 1)),
        Some(rational(2, 1)),
    );
    let declarations = PackageDeclarations {
        types: TypeEnvironment::default().with_units(units()),
        aliases: vec![
            ("Bounded".into(), length),
            ("Length".into(), quantity(METRE)),
        ],
        functions: vec![function(
            "negated",
            &[("a", named("Bounded"))],
            named("Length"),
            Expression::negate(name("a")),
        )],
        ..PackageDeclarations::new(
            fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
    };
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("a bounded operand refuses");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert!(matches!(
        refusals[0].cause.as_ref(),
        CheckCause::IllTyped(filament_exact::IllTypedCause::OperatorIneligible)
    ));
}
