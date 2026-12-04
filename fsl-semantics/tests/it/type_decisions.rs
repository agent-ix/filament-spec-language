// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-680: indexing, tuple position reads, source maps, the general `Some`
//! constructor, quantity scaling and the equality-sum refusal (FSpec FR-142,
//! FR-143, FR-144, FR-146, FR-149).

#[cfg(feature = "test-support")]
use filament_checked::key::DeclarationKey;
#[cfg(feature = "test-support")]
use filament_checked::model::domain_package::DomainPackageRef;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_forms::build_unit;
#[cfg(feature = "test-support")]
use fsl_foundation::Span;
use fsl_foundation::{Code, SourceIdentity};
use fsl_semantics::check::{
    ApplicationTerm, AssemblyRefusal, BodyTerm, GroupMember, LeafTerm, MemberTerm, NodeTag,
    PackageDeclarations, SemanticCheckRefusal,
};
#[cfg(feature = "test-support")]
use fsl_semantics::model::accounting::ModelNormalizationLimits;
#[cfg(feature = "test-support")]
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, NativeValueType, TuplePositionRecord, TupleValueTypeRecord,
    ValueTypeRef,
};
#[cfg(feature = "test-support")]
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::value::Member;
use fsl_semantics::CheckedGraph;
use ix_trace_rs::trace;

const UNITS: &str =
    "dimension T;\nunit s : T = rational(1, 1);\nunit ms : T = rational(1, 1000) * s;\n";

fn unit_text(declarations: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         {declarations}\n"
    )
}

/// S1 and S2 must accept the unit; S3 assembly may refuse it.
fn assemble(declarations: &str) -> Result<PackageDeclarations, AssemblyRefusal> {
    let text = unit_text(declarations);
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("test", "type-decisions"),
        "type-decisions.native",
        text.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
    )
}

/// S1 to S3 under `CheckMode::Linked`; S1 and S2 must accept the unit.
fn check(declarations: &str) -> Result<CheckedGraph, Vec<SemanticCheckRefusal>> {
    assemble(declarations)
        .unwrap_or_else(|refusal| panic!("assembly succeeds: {refusal:?}"))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
}

#[cfg(feature = "test-support")]
fn check_selected(
    declarations: &str,
    selected: SelectedModels,
) -> Result<CheckedGraph, Vec<SemanticCheckRefusal>> {
    let text = unit_text(declarations);
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("test", "type-decisions"),
        "type-decisions.native",
        text.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        selected,
        Vec::new(),
    )
    .unwrap_or_else(|refusal| panic!("assembly succeeds: {refusal:?}"))
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
}

fn assert_checks(declarations: &str) {
    if let Err(refusals) = check(declarations) {
        panic!("{declarations} checks: {refusals:?}");
    }
}

/// The one assembly error of `declarations`, with its code and cause: a type
/// written in a signature is refused when the assembler resolves it.
fn assert_assembly_refused(declarations: &str, code: Code, cause: &str) {
    let Err(refusal) = assemble(declarations) else {
        panic!("{declarations} assembles but should be refused");
    };
    let [error] = refusal.errors.as_slice() else {
        panic!("one typed assembly error: {refusal:?}");
    };
    assert_eq!(error.cause.code(), code, "{error:?}");
    let catalog = error.cause.catalog_code().to_string();
    assert!(catalog.contains(cause), "{catalog} names {cause}");
}

/// The one refusal of `declarations`, with its code and cause.
fn assert_refused(declarations: &str, code: Code, cause: &str) -> SemanticCheckRefusal {
    let refusals = check(declarations).expect_err("the unit is refused");
    let [refusal] = refusals.as_slice() else {
        panic!("one typed refusal: {refusals:?}");
    };
    assert_eq!(refusal.cause.code(), code, "{refusal:?}");
    assert_eq!(refusal.cause.cause(), Some(cause), "{refusal:?}");
    refusal.clone()
}

#[trace("TC-1820", "FR-680-AC-1", "FSpec-FR-144-AC-31")]
#[test]
fn an_index_of_a_sequence_or_ordered_set_reads_the_element_type() {
    assert_checks("function f using v(s: Sequence<Integer>[1, 3]): Integer pure { s[0] }");
    assert_checks(
        "record R { xs: Sequence<Integer>[1, 2]; }\n\
         function g using v(r: R): Integer pure { r.xs[0] }",
    );
    assert_checks(
        "function h using v(o: OrderedSet<Integer>[0, 3]): Integer pure \
         { if size(o) >= 2 then o[1] else 0 }",
    );
}

#[trace("TC-1820", "FR-680-AC-1", "FSpec-FR-144-AC-32")]
#[test]
fn an_unproved_or_ineligible_index_is_refused() {
    assert_refused(
        "function f using v(s: Sequence<Integer>[0, 3]): Integer pure { s[0] }",
        Code::UndefinedExpression,
        "unproved-presence",
    );
    assert_refused(
        "function f using v(t: Set<Integer>[0, 3]): Integer pure { t[0] }",
        Code::IllTyped,
        "operator-ineligible",
    );
    assert_refused(
        "function f using v(n: Integer): Integer pure { n[0] }",
        Code::IllTyped,
        "operator-ineligible",
    );
    assert_refused(
        "function f using v(s: Sequence<Integer>[1, 3]): Integer pure { s[true] }",
        Code::IllTyped,
        "type-mismatch",
    );
}

#[trace("TC-1821", "FR-680-AC-2", "FSpec-FR-143-AC-22")]
#[test]
fn a_tuple_position_is_read_with_a_literal_index() {
    assert_checks(
        "tuple Pair(Boolean, Integer);\n\
         function f using v(p: Pair): Boolean pure { p[0] }\n\
         function g using v(p: Pair): Integer pure { p[1] }",
    );
    assert_refused(
        "tuple Pair(Boolean, Integer);\n\
         function f using v(p: Pair): Integer pure { p[2] }",
        Code::IllTyped,
        "operator-ineligible",
    );
    assert_refused(
        "tuple Pair(Boolean, Integer);\n\
         function f using v(p: Pair, i: Int[0, 1]): Integer pure { p[i] }",
        Code::IllTyped,
        "operator-ineligible",
    );
}

#[trace("TC-1821", "FR-680-AC-2", "FSpec-FR-143-AC-22")]
#[test]
fn tuple_position_index_checks_static_type_constraints() {
    assert_refused(
        "tuple Pair(Boolean, Integer);\n\
         function f using v(p: Pair): Integer pure { p[2] }",
        Code::IllTyped,
        "operator-ineligible",
    );
    assert_refused(
        "tuple Pair(Boolean, Integer);\n\
         function f using v(p: Pair, i: Int[0, 1]): Integer pure { p[i] }",
        Code::IllTyped,
        "operator-ineligible",
    );
    assert_refused(
        "function f using v(n: Integer): Integer pure { n[0] }",
        Code::IllTyped,
        "operator-ineligible",
    );
}

#[trace("TC-1821", "FR-680-AC-2", "FSpec-FR-143-AC-22")]
#[test]
fn a_dotted_tuple_position_is_a_syntax_error() {
    let text = unit_text(
        "tuple Pair(Boolean, Integer);\n\
         function f using v(p: Pair): Boolean pure { p.0 }",
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("test", "type-decisions"),
        "type-decisions.native",
        text.as_bytes(),
        fsl_cst::Limits::default(),
    );
    let admissible = parsed.as_ref().is_ok_and(|parsed| parsed.is_admissible());
    assert!(!admissible, "p.0 is invalid_syntax at S1");
}

#[trace("TC-1822", "FR-680-AC-3", "FSpec-FR-144-AC-33")]
#[test]
fn a_source_map_type_checks_with_its_guarded_read() {
    assert_checks(
        "function f using v(m: Map<Int[0, 3], Integer>[0, 4], k: Int[0, 3]): Integer pure \
         { if contains(m, k) then m[k] else 0 }",
    );
    assert_refused(
        "function f using v(m: Map<Int[0, 3], Integer>[0, 4], k: Int[0, 3]): Integer pure { m[k] }",
        Code::UndefinedExpression,
        "unproved-presence",
    );
    assert_assembly_refused(
        "record Cfg { a: Boolean; }\n\
         function f using v(m: Map<Cfg, Integer>): Boolean pure { true }",
        Code::IllTyped,
        "operator-ineligible",
    );
}

#[trace("TC-1823", "FR-680-AC-4", "FSpec-FR-143-AC-21", "FSpec-FR-375-AC-17")]
#[test]
fn some_takes_the_expected_bounded_element_type() {
    assert_checks("function f using v(): Option<Int[0, 9]> pure { Some(3) }");
    assert_checks("function g using v(y: Option<Int[0, 9]>): Boolean pure { Some(3) = y }");
    // Either operand order, the inequality, and a nested option take the
    // bounded element type of the other operand (FSpec FR-143-AC-21).
    assert_checks("function g using v(y: Option<Int[0, 9]>): Boolean pure { y = Some(3) }");
    assert_checks("function g using v(y: Option<Int[0, 9]>): Boolean pure { y != Some(3) }");
    assert_refused(
        "function g using v(y: Option<Int[0, 9]>): Boolean pure { y != Some(30) }",
        Code::IllTyped,
        "type-mismatch",
    );
    assert_checks(
        "function g using v(z: Option<Option<Int[0, 9]>>): Boolean pure { Some(Some(3)) = z }",
    );
    assert_checks(
        "function g using v(z: Option<Option<Int[0, 9]>>): Boolean pure { z = Some(Some(3)) }",
    );
    assert_refused(
        "function g using v(y: Option<Int[0, 9]>): Boolean pure { y = Some(30) }",
        Code::IllTyped,
        "type-mismatch",
    );
    assert_refused(
        "function g using v(z: Option<Option<Int[0, 9]>>): Boolean pure { Some(Some(30)) = z }",
        Code::IllTyped,
        "type-mismatch",
    );
    assert_refused(
        "function f using v(): Option<Int[0, 9]> pure { Some(30) }",
        Code::IllTyped,
        "type-mismatch",
    );
}

#[trace(
    "TC-1824",
    "FR-680-AC-5",
    "FSpec-FR-142-AC-41",
    "FSpec-TC-1326",
    "FSpec-FR-322-AC-451"
)]
#[test]
fn a_quantity_scaled_by_a_number_keeps_its_unit() {
    let graph = check(&format!(
        "{UNITS}function f using v(d: Quantity<ms>): Quantity<ms> pure {{ d * 2 }}\n\
         function g using v(d: Quantity<ms>): Quantity<ms> pure {{ 2 * d }}\n\
         function h using v(d: Quantity<ms>): Quantity<ms> pure {{ d / 2 }}\n\
         function guarded using v(d: Quantity<ms>, k: Int[0, 9]): Quantity<ms> pure {{ if k > 0 then d / k else d }}\n\
         function rational_factor using v(d: Quantity<ms>): Quantity<ms> pure {{ d / rational(1, 2) }}\n\
         function decimal_factor using v(d: Quantity<ms>): Quantity<ms> pure {{ d / decimal(15, 1) }}"
    ))
    .unwrap_or_else(|refusals| panic!("the scalings check: {refusals:?}"));
    for identity in [
        "filament.op.quantity.scale",
        "filament.op.quantity.scale_div",
    ] {
        let applications: Vec<_> = graph
            .semantic_graph()
            .nodes()
            .filter_map(|node| match node.body() {
                BodyTerm::Application(application)
                    if application.operation.identity() == identity =>
                {
                    Some(application)
                }
                _ => None,
            })
            .collect();
        assert!(!applications.is_empty(), "{identity} is lowered");
        for application in applications {
            let [MemberTerm::Leaf(LeafTerm::Reference { target }), _] =
                application.arguments.as_slice()
            else {
                panic!("scaling lowers quantity then factor: {application:?}");
            };
            let quantity = graph
                .semantic_graph()
                .node(
                    target
                        .admitted()
                        .expect("admitted quantity reference")
                        .clone(),
                )
                .expect("quantity operand exists");
            assert_eq!(
                quantity.semantic_type().as_ref(),
                application.result_type.admitted(),
                "scaling keeps the quantity operand's unit type"
            );
        }
    }
}

#[trace("TC-1824", "FR-680-AC-5", "FSpec-FR-142-AC-42")]
#[test]
fn an_unproved_or_ineligible_scaling_is_refused() {
    for zero in ["0", "rational(0, 1)", "decimal(0, 1)"] {
        assert_refused(
            &format!(
                "{UNITS}function f using v(d: Quantity<ms>): Quantity<ms> pure {{ d / {zero} }}"
            ),
            Code::UndefinedExpression,
            "unproved-nonzero",
        );
    }
    assert_refused(
        &format!(
            "{UNITS}function f using v(d: Quantity<ms>, k: Int[0, 9]): Quantity<ms> pure {{ d / k }}"
        ),
        Code::UndefinedExpression,
        "unproved-nonzero",
    );
    assert_refused(
        &format!("{UNITS}function f using v(d: Quantity<ms>): Boolean pure {{ 2 / d = d }}"),
        Code::IllTyped,
        "type-mismatch",
    );
}

#[trace("TC-1825", "FR-680-AC-6", "FSpec-FR-149-AC-29")]
#[test]
fn an_equality_sum_refusal_names_its_proved_range_expected_type_and_peer() {
    let refusal = assert_refused(
        "function f using v(a: Int[0, 10], b: Int[0, 10], c: Int[0, 10]): Boolean pure { c = a + b }",
        Code::UndefinedExpression,
        "unproved-range",
    );
    let rendered = format!("{refusal:?}");
    assert!(rendered.contains("[0, 20]"), "{rendered}");
    assert!(rendered.contains("Int[0, 10]"), "{rendered}");
    assert!(rendered.contains("peer operand c"), "{rendered}");
    assert_checks(
        "function guarded using v(a: Int[0, 10], b: Int[0, 10], c: Int[0, 10]): Boolean pure \
         { if a <= 1 and b <= 2 then c = a + b else true }",
    );
    assert_checks(
        "function g using v(a: Int[0, 10], b: Int[0, 10], c: Int[0, 10]): Boolean pure \
         { convert<Integer>(c) = a + b }",
    );
}

const MAP_SIGNATURE: &str = "m: Map<Int[0, 3], Integer>[0, 4], k: Int[0, 3]";

#[trace("TC-1822", "FR-680-AC-3", "FSpec-FR-144-AC-33", "FSpec-FR-149-AC-28")]
#[test]
fn maps_of_one_type_compare_and_other_maps_do_not() {
    assert_checks(
        "function f using v(a: Map<Int[0, 3], Integer>[0, 4], b: Map<Int[0, 3], Integer>[0, 4]): \
         Boolean pure { a = b }",
    );
    assert_checks(
        "function f using v(a: Map<Int[0, 3], Integer>[0, 4], b: Map<Int[0, 3], Integer>[0, 4]): \
         Boolean pure { a != b }",
    );
    for second in [
        "Map<Int[0, 3], Integer>",
        "Map<Int[0, 4], Integer>[0, 4]",
        "Map<Int[0, 3], Boolean>[0, 4]",
    ] {
        assert_refused(
            &format!(
                "function f using v(a: Map<Int[0, 3], Integer>[0, 4], b: {second}): Boolean pure \
                 {{ a = b }}"
            ),
            Code::IllTyped,
            "type-mismatch",
        );
    }
}

#[trace("TC-1822", "FR-680-AC-3", "FSpec-FR-144-AC-33")]
#[test]
fn a_map_key_that_is_not_a_scalar_key_is_refused() {
    for key in [
        "Option<Integer>",
        "Sequence<Integer>",
        "Map<Integer, Integer>",
    ] {
        assert_assembly_refused(
            &format!("function f using v(m: Map<{key}, Integer>): Boolean pure {{ true }}"),
            Code::IllTyped,
            "operator-ineligible",
        );
    }
}

#[trace("TC-1822", "FR-680-AC-3", "FSpec-FR-144-AC-33")]
#[test]
fn a_map_key_and_value_are_checked_against_the_map_type() {
    assert_refused(
        &format!("function f using v({MAP_SIGNATURE}): Integer pure {{ if contains(m, true) then 1 else 0 }}"),
        Code::IllTyped,
        "type-mismatch",
    );
    assert_refused(
        &format!("function f using v({MAP_SIGNATURE}): Integer pure {{ m[true] }}"),
        Code::IllTyped,
        "type-mismatch",
    );
    assert_refused(
        &format!(
            "function f using v({MAP_SIGNATURE}): Boolean pure \
             {{ if contains(m, k) then m[k] else false }}"
        ),
        Code::IllTyped,
        "type-mismatch",
    );
    assert_refused(
        &format!("function f using v({MAP_SIGNATURE}): Boolean pure {{ size(m) }}"),
        Code::IllTyped,
        "type-mismatch",
    );
    assert_checks(&format!(
        "function f using v({MAP_SIGNATURE}): Integer pure {{ size(m) }}"
    ));
}

/// FR-322-AC-659 / TC-2091: a source map literal lowers as a value node whose
/// `map_value` body keeps each key and value paired in source order.
#[trace("FSpec-FR-322-AC-659", "FSpec-TC-2091")]
#[test]
fn a_source_map_literal_lowers_to_a_map_value_node() {
    let graph = check("function f using v(): Map<Integer, Integer> pure { map[1 -> 2, 3 -> 4] }")
        .unwrap_or_else(|refusals| panic!("the map literal checks: {refusals:?}"));
    let maps: Vec<_> = graph
        .semantic_graph()
        .nodes()
        .filter(|node| node.semantic_form() == "map_value")
        .collect();
    let [map_value] = maps.as_slice() else {
        panic!("one map_value node: {maps:?}");
    };
    assert_eq!(map_value.node_tag(), NodeTag::Value);
    let map_type = map_value
        .semantic_type()
        .expect("the map value names its semantic map type");
    assert_eq!(
        graph
            .semantic_graph()
            .node(map_type)
            .expect("the map type node")
            .semantic_form(),
        "map"
    );
    let BodyTerm::Aggregate(body) = map_value.body() else {
        panic!("map_value has an aggregate body: {:?}", map_value.body());
    };
    assert_eq!(body.members.len(), 2, "one group per source map entry");
    for member in &body.members {
        let MemberTerm::Group(pair) = member else {
            panic!("each map entry is a key/value group: {member:?}");
        };
        assert_eq!(pair.members.len(), 2, "each entry keeps key then value");
        for (member, expected_name) in pair.members.iter().zip(["key", "value"]) {
            let GroupMember::Binding(binding) = member else {
                panic!("each map entry has a named key/value binding: {member:?}");
            };
            assert_eq!(binding.name, expected_name);
            let LeafTerm::Reference { target } = &binding.value else {
                panic!("each {expected_name} binding references its value node: {binding:?}");
            };
            assert_eq!(
                graph
                    .semantic_graph()
                    .node(
                        target
                            .admitted()
                            .expect("admitted literal reference")
                            .clone()
                    )
                    .expect("the literal value node")
                    .node_tag(),
                NodeTag::Value
            );
        }
    }
}

/// FR-680-AC-7 (TC-2973): a checked tuple position read names its tuple by
/// the tuple type's node key, the key its operand's `Composite` type carries,
/// never by a domain-package `{package, node}` declaration key.
#[trace("TC-2973", "FR-680-AC-7")]
#[test]
fn a_tuple_position_read_names_its_tuple_by_node_key() {
    let graph = check(
        "tuple Pair(Boolean, Integer);\n\
         function g using v(p: Pair): Integer pure { p[1] }",
    )
    .unwrap_or_else(|refusals| panic!("the read checks: {refusals:?}"));
    assert_tuple_projection_names_operand_type(&graph);
}

/// The emitted package member and the operand's checked `Composite(key)`
/// name exactly the same tuple type node.
fn assert_tuple_projection_names_operand_type(graph: &CheckedGraph) {
    let projections: Vec<&ApplicationTerm> = graph
        .semantic_graph()
        .nodes()
        .filter_map(|node| match node.body() {
            BodyTerm::Application(application)
                if application.operation.identity() == "filament.op.tuple.project" =>
            {
                Some(application)
            }
            _ => None,
        })
        .collect();
    let [projection] = projections.as_slice() else {
        panic!("one tuple projection application: {projections:?}");
    };
    let Some(Member::Position {
        declaration,
        position,
    }) = projection.operation.member()
    else {
        panic!("tuple projection emits its position package member: {projection:?}");
    };
    assert_eq!(*position, 1);
    let [MemberTerm::Leaf(LeafTerm::Reference { target })] = projection.arguments.as_slice() else {
        panic!("tuple projection has one operand reference: {projection:?}");
    };
    let operand = graph
        .semantic_graph()
        .node(
            target
                .admitted()
                .expect("the operand reference is admitted")
                .clone(),
        )
        .expect("the operand node is in the semantic graph");
    assert_eq!(
        operand.semantic_type().as_ref(),
        Some(declaration),
        "the emitted tuple-position member names the operand's Composite(key)"
    );
}

#[trace("TC-2973", "FR-680-AC-7")]
#[test]
#[cfg(feature = "test-support")]
fn a_selected_model_tuple_position_read_names_its_tuple_node_key() {
    let tuple = DeclarationKey::fixture("ix://test/orders/Pair");
    let package = DomainPackage::new(
        DomainPackageRef::fixture("selected tuple"),
        vec![
            DomainPackageRecord::TupleValueType(TupleValueTypeRecord { key: tuple.clone() }),
            DomainPackageRecord::TuplePosition(TuplePositionRecord {
                key: DeclarationKey::fixture("ix://test/orders/Pair/p0"),
                owner: tuple.clone(),
                ordinal: 0,
                value_type: ValueTypeRef::Native(NativeValueType::Boolean),
            }),
            DomainPackageRecord::TuplePosition(TuplePositionRecord {
                key: DeclarationKey::fixture("ix://test/orders/Pair/p1"),
                owner: tuple,
                ordinal: 1,
                value_type: ValueTypeRef::Native(NativeValueType::Integer),
            }),
        ],
    );
    let selected = SelectedModels::fixture(
        "M",
        Span { start: 0, end: 1 },
        package,
        ModelNormalizationLimits::UNLIMITED,
    )
    .expect("the selected tuple model admits");
    let graph = check_selected(
        "model M = \"test/orders\";\n\
         function g using v(p: M::Pair): Integer pure { p[1] }",
        selected,
    )
    .unwrap_or_else(|refusals| panic!("the selected model tuple read checks: {refusals:?}"));

    assert_tuple_projection_names_operand_type(&graph);
}
