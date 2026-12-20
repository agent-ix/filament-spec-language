// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-505 (TC-1300) through the spine: a bounded Rational value type is
//! admitted by model intake, assembled, and checked in clauses. Every test
//! enters through `admit_unit` -> `assemble` -> `check`; assertions compare
//! typed codes, causes and member paths, never rendered text.

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{AggregateTerm, BindingValue, BodyTerm, LeafTerm, MemberTerm, Owner};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::model_operations::{
    admit_and_assemble_with_body, config_version_document, empty_frame, operation, wire_field,
    wire_type, PACKAGE_IDENTITY,
};
use fsl_foundation::IntakeLimits;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, ScalarValueDomain, ValueTypeRef,
};
use fsl_semantics::model::intake::{admit, meaning, read_domain_package};
use fsl_semantics::model::normalize::{
    normalize_with_meter, ModelRefusal, ModelRefusalCause, NormalizeOutcome,
};

fn identity(path: &str) -> String {
    format!("ix://{PACKAGE_IDENTITY}/{path}")
}

fn constraint(ratio: &str, keyword: &str, value: i64) -> Value {
    json!({
        "identity": format!("{ratio}/constraints/{keyword}"),
        "keyword": keyword,
        "operands": {"value": value},
        "appliesTo": ratio,
        "diagnosticCode": format!("rational.{keyword}"),
        "origin": {"generated": {
            "generatorIdentity": ratio,
            "generatorVersion": "1.0.0",
            "inputIdentities": [ratio],
        }},
    })
}

/// `Ratio` as TC-1300's R0 states it: `Rational[-3, 7; 1, 12]`.
fn ratio_constraints(ratio: &str) -> Vec<Value> {
    vec![
        constraint(ratio, "maxDenominator", 12),
        constraint(ratio, "minNumerator", -3),
        constraint(ratio, "minDenominator", 1),
        constraint(ratio, "maxNumerator", 7),
    ]
}

fn rational_type(name: &str, constraints: Vec<Value>, unit: Option<&str>) -> Value {
    let mut extra = json!({"scalar": "rational", "constraints": constraints});
    if let Some(unit) = unit {
        extra["unit"] = json!(unit);
    }
    wire_type(&identity(name), "value_type", extra)
}

/// R0: `ConfigVersion` plus the types `types` and the fields `fields`
/// (`(name, typeRef)`), each required with multiplicity one.
fn document(types: Vec<Value>, extra_constructs: Vec<Value>, fields: &[(&str, &str)]) -> Vec<u8> {
    let base = config_version_document(
        operation("unused", json!([]), None, empty_frame()),
        extra_constructs,
        types,
        json!([]),
    );
    let mut value: Value = serde_json::from_slice(&base).expect("fixture JSON");
    for (name, type_ref) in fields {
        let field = wire_field(
            &identity(&format!("ConfigVersion/{name}")),
            name,
            type_ref,
            "required",
            1,
        );
        let owner = value["types"]
            .as_array_mut()
            .expect("types")
            .iter_mut()
            .find(|ty| ty["identity"] == identity("ConfigVersion"))
            .expect("ConfigVersion");
        owner["fields"].as_array_mut().expect("fields").push(field);
    }
    serde_json::to_vec(&value).expect("fixture encoding")
}

fn assemble(
    document: &[u8],
    body: &str,
) -> Result<SourceCheckedGraph, Vec<(Code, Option<String>)>> {
    let declarations = match admit_and_assemble_with_body(document, body) {
        Ok(declarations) => declarations,
        Err(refusal) => {
            return Err(refusal
                .errors()
                .iter()
                .map(|error| {
                    (
                        error.cause.code(),
                        Some(error.cause.catalog_code().cause().to_owned()),
                    )
                })
                .collect());
        }
    };
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .map_err(|refusals| {
            refusals
                .iter()
                .map(|refusal| {
                    (
                        refusal.cause.code(),
                        refusal.cause.cause().map(str::to_owned),
                    )
                })
                .collect()
        })
}

// ---- FR-505-AC-10: tuple positions and variant payloads (package_read) ----

const MODULE: &str = "test/ratio-positions";

fn generated(node: &str) -> Value {
    json!({"generated": {
        "generatorIdentity": identity(node),
        "generatorVersion": "1.0.0",
        "inputIdentities": [identity(node)],
    }})
}

fn sourced(line: u64) -> Value {
    json!({"source": {
        "sourceIdentity": identity("spec"),
        "path": "spec.fspec",
        "startLine": line,
        "startColumn": 3,
    }})
}

fn construct(name: &str, meaning: &str, shape: &str, members: Value) -> Value {
    json!({
        "kind": {"module": MODULE, "name": name},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": shape, "members": members, "meaning": meaning},
    })
}

fn definition(name: &str, kind: &str, members: Value) -> Value {
    let mut definition = json!({
        "identity": identity(name), "displayName": name,
        "kind": {"module": MODULE, "name": kind},
        "roles": [], "origin": generated(name),
        "constraints": [], "extensions": [], "unknownPolicy": "reject",
    });
    definition
        .as_object_mut()
        .expect("definition is an object")
        .extend(members.as_object().expect("members are an object").clone());
    definition
}

/// TC-1300 row 24: `Ratio` (bounded, or with empty `constraints`), the tuple
/// type `P` whose position `p0` is typed `Ratio`, and the variant type `V`
/// whose case `c` has `Ratio` as its `payloadType`.
fn positions_document(bounded: bool, via_alias: bool) -> Value {
    let ratio = identity("Ratio");
    // The position and the payload name `Ratio` itself, or an alias of it.
    let named = if via_alias {
        identity("RatioAlias")
    } else {
        ratio.clone()
    };
    let constraints = if bounded {
        ratio_constraints(&ratio)
    } else {
        Vec::new()
    };
    let ratio_type = definition(
        "Ratio",
        "value_type",
        json!({"scalar": "rational", "constraints": constraints}),
    );
    let tuple = definition(
        "P",
        "tuple_type",
        json!({"positions": [{
            "identity": identity("P/p0"),
            "typeRef": named,
            "origin": sourced(5),
        }]}),
    );
    let variant = definition(
        "V",
        "variant_type",
        json!({"variants": [{
            "identity": identity("variant/V-c"),
            "name": "c",
            "origin": sourced(7),
            "payloadType": named,
        }]}),
    );
    let mut types = vec![ratio_type, tuple, variant];
    if via_alias {
        let mut alias = definition("RatioAlias", "unused", json!({"target": ratio}));
        alias["kind"] = json!("alias");
        types.push(alias);
    }
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": identity("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE_IDENTITY, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "constructs": [
            construct("value_type", meaning::VALUE_TYPE, "record", json!({})),
            construct("tuple_type", meaning::TUPLE_VALUE_TYPE, "tuple", json!({"positions": "required"})),
            construct("variant_type", meaning::VARIANT_TYPE, "enumeration", json!({"variants": "required"})),
        ],
        "types": types,
        "occurrences": [], "extensions": [],
    })
}

fn positions_with_unbounded_field() -> Value {
    let mut document = positions_document(false, false);
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(wire_type(
            &identity("ConfigVersion"),
            "object_type",
            json!({
                "identityFields": [identity("ConfigVersion/id")],
                "fields": [wire_field(
                    &identity("ConfigVersion/id"),
                    "id",
                    "ix://filament/native/Boolean",
                    "required",
                    1,
                )],
                "operations": [],
                "relationships": [],
                "supertypes": [],
            }),
        ));
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(json!({
            "kind": {"module": PACKAGE_IDENTITY, "name": "object_type"},
            "moduleVersion": "1.0.0",
            "construct": {
                "identity": "none",
                "shape": "record",
                "members": {"identityFields": "required", "fields": "optional"},
                "meaning": meaning::OBJECT_TYPE,
            },
        }));
    let field = wire_field(
        &identity("ConfigVersion/ratio"),
        "ratio",
        &identity("Ratio"),
        "required",
        1,
    );
    let owner = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == identity("ConfigVersion"))
        .expect("ConfigVersion");
    owner["fields"]
        .as_array_mut()
        .expect("ConfigVersion fields")
        .push(field);
    document
}

fn read_positions(document: &Value) -> Result<DomainPackage, Vec<ModelRefusal>> {
    let bytes = serde_json::to_vec(document).expect("authored document serializes");
    let packages = crate::package_input([bytes.as_slice()]).unwrap();
    let (selection, admitted) =
        admit(PACKAGE_IDENTITY, &packages, IntakeLimits::default()).expect("byte admission");
    crate::kernel::read_domain_package(selection, &admitted)
}

fn key(node: &str) -> filament_checked::key::DeclarationKey {
    filament_checked::key::DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: identity(node),
    }
}

/// TC-1300 row 24 (FR-505-AC-10, record level): a tuple position and a
/// variant case payload typed by a bounded `Ratio` admit, and both name the
/// one `Ratio` declaration whose domain is `Rational[-3, 7; 1, 12]`. The
/// checked type and the `rational_range` node of the two are not asserted
/// here, so the test is not tagged with the criterion.
#[trace("FR-505-AC-11", "TC-1300")]
#[test]
fn a_bounded_ratio_admits_as_a_tuple_position_and_a_variant_payload() {
    let package = read_positions(&positions_document(true, false)).expect("the package reads");
    let ratio = package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::ScalarType(scalar) if scalar.key == key("Ratio") => Some(scalar),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(ratio.len(), 1, "one original declaration for Ratio");
    let ScalarValueDomain::Rational {
        domain: Some(domain),
        unit: None,
    } = &ratio[0].domain
    else {
        panic!("Ratio is a bounded Rational: {:?}", ratio[0].domain);
    };
    assert_eq!(
        (
            crate::kernel::integer_text(domain.numerator().lower()),
            crate::kernel::integer_text(domain.numerator().upper()),
            crate::kernel::integer_text(domain.denominator().lower()),
            crate::kernel::integer_text(domain.denominator().upper()),
        ),
        (
            "-3".to_owned(),
            "7".to_owned(),
            "1".to_owned(),
            "12".to_owned()
        )
    );
    let named = ValueTypeRef::Package(key("Ratio"));
    assert!(package.records.iter().any(|record| matches!(
        record,
        DomainPackageRecord::TuplePosition(position)
            if position.key == key("P/p0") && position.value_type == named
    )));
    assert!(package.records.iter().any(|record| matches!(
        record,
        DomainPackageRecord::Variant(variant)
            if variant.key == key("variant/V-c") && variant.payload_type.as_ref() == Some(&named)
    )));
}

/// TC-1300 row 25 (FR-505-AC-10, refusal half): with `Ratio`'s `constraints`
/// empty, a tuple position and a variant payload that name `Ratio` or an
/// alias of it refuse: the position is `invalid_model_binding`/
/// `malformed-declaration` at its `typeRef`, and the payload is
/// `unsupported_construct`/`declaration-form` at `Variant.payloadType`. An
/// unbounded field remains admitted as the package `Ratio` reference without
/// a bounded checked type.
#[trace("FR-505-AC-10", "TC-1300")]
#[test]
fn an_unbounded_ratio_refuses_as_a_tuple_position_and_a_variant_payload() {
    for via_alias in [false, true] {
        let document = if via_alias {
            positions_document(false, true)
        } else {
            positions_with_unbounded_field()
        };
        let package = read_positions(&document).expect("the package reads");
        if !via_alias {
            assert!(
                package.records.iter().any(|record| matches!(
                    record,
                    DomainPackageRecord::FieldMember(field)
                        if field.key == key("ConfigVersion/ratio")
                            && field.value_type == ValueTypeRef::Package(key("Ratio"))
                )),
                "the unbounded Ratio field is retained without adding a checked type"
            );
            assert!(package.records.iter().any(|record| matches!(
                record,
                DomainPackageRecord::ScalarType(scalar)
                    if scalar.key == key("Ratio")
                        && scalar.domain == (ScalarValueDomain::Rational { domain: None, unit: None })
            )), "the field's exact declared carrier is unbounded Rational");
        }
        assert!(
            package.records.iter().all(|record| !matches!(
                record,
                DomainPackageRecord::TuplePosition(_) | DomainPackageRecord::Variant(_)
            )),
            "alias {via_alias}: neither the position nor the payload is admitted"
        );
        let (outcome, _) = crate::kernel::normalize_with_meter(&package, ModelNormalizationLimits::default());
        let NormalizeOutcome::Refused(refusals) = outcome else {
            panic!("alias {via_alias}: the reader's refusals surface: {outcome:?}");
        };
        let refusals: Vec<ModelRefusal> = refusals.iter().cloned().collect();
        assert_eq!(refusals.len(), 2, "alias {via_alias}: {refusals:#?}");
        let position = refusals
            .iter()
            .find(|refusal| refusal.code == Code::InvalidModelBinding)
            .expect("the tuple position refuses malformed-declaration");
        assert_eq!(
            position.cause.catalog_code().cause(),
            "malformed-declaration"
        );
        assert!(
            matches!(&position.cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == &identity("P/p0")
                    && member.to_string() == "TypeDefinition.positions[0].typeRef"),
            "alias {via_alias}: {position:#?}"
        );
        let payload = refusals
            .iter()
            .find(|refusal| refusal.code == Code::UnsupportedConstruct)
            .expect("the variant payload refuses declaration-form");
        assert_eq!(payload.cause.catalog_code().cause(), "declaration-form");
        assert!(
            matches!(&payload.cause, ModelRefusalCause::UnsupportedDeclarationForm { node, member, .. }
                if node == &identity("variant/V-c") && member.to_string() == "Variant.payloadType"),
            "alias {via_alias}: {payload:#?}"
        );
    }
}

fn source_refusals(declarations: &str) -> Result<(), Vec<(Code, Option<String>)>> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n{declarations}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "rational-types"),
        "rational-types.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = match crate::kernel::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        fsl_semantics::model::intake::SelectedModels::default(),
        Vec::new(),
    ) {
        Ok(declarations) => declarations,
        Err(refusal) => {
            return Err(refusal
                .errors()
                .iter()
                .map(|error| {
                    (
                        error.cause.code(),
                        Some(error.cause.catalog_code().cause().to_owned()),
                    )
                })
                .collect());
        }
    };
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .map(|_| ())
        .map_err(|refusals| {
            refusals
                .iter()
                .map(|refusal| {
                    (
                        refusal.cause.code(),
                        refusal.cause.cause().map(str::to_owned),
                    )
                })
                .collect()
        })
}

/// FR-700-AC-1: the interval rule derives `[1, 81; 1, 81]` for `a * a`
/// when `a` has rational bounds `[1, 9; 1, 9]`.
#[trace("FR-700-AC-1", "TC-1906")]
#[test]
fn squaring_a_rational_checks_in_the_derived_range() {
    let declarations = "function square using v(a: Rational[1, 9; 1, 9]): \
        Rational[1, 81; 1, 81] pure { a * a }";
    assert!(matches!(source_refusals(declarations), Ok(())));
}

/// FR-700-AC-2: the same product refuses when the required numerator bound
/// excludes one endpoint of the derived interval.
#[trace("FR-700-AC-2", "TC-1906")]
#[test]
fn a_rational_product_refuses_when_its_derived_range_does_not_fit() {
    let declarations = "function square using v(a: Rational[1, 9; 1, 9]): \
        Rational[1, 80; 1, 81] pure { a * a }";
    assert_eq!(
        source_refusals(declarations),
        Err(vec![(
            Code::UndefinedExpression,
            Some("unproved-range".to_owned()),
        )])
    );
}

/// Dividing a positive bounded rational by one, or taking its reciprocal,
/// preserves these bounds; neither upper bound can be narrowed. A direct
/// expression fails its range proof; an inferred binding has a wider type.
#[trace("FSpec-FR-146-AC-9")]
#[test]
fn positive_rational_division_by_one_keeps_its_derived_bounds() {
    for (body, code, cause) in [
        (
            "a / rational(1, 1)",
            Code::UndefinedExpression,
            "unproved-range",
        ),
        (
            "let quotient = a / rational(1, 1) in quotient",
            Code::IllTyped,
            "type-mismatch",
        ),
        (
            "rational(2, 2) / a",
            Code::UndefinedExpression,
            "unproved-range",
        ),
        (
            "let quotient = rational(2, 2) / a in quotient",
            Code::IllTyped,
            "type-mismatch",
        ),
    ] {
        let declarations = format!(
            "profile law = \"filament.value.integer-division.euclidean/v1\";\n\
             type R = Rational[1, 9; 1, 9];\n\
             function divide using v(a: R): R pure {{ {body} }}"
        );
        assert!(matches!(source_refusals(&declarations), Ok(())), "{body}");

        for result in ["Rational[1, 8; 1, 9]", "Rational[1, 9; 1, 8]"] {
            let declarations = format!(
                "profile law = \"filament.value.integer-division.euclidean/v1\";\n\
                 function divide using v(a: Rational[1, 9; 1, 9]): {result} pure {{ {body} }}"
            );
            assert_eq!(
                source_refusals(&declarations),
                Err(vec![(code, Some(cause.to_owned()))]),
                "the normalized quotient {body} does not fit {result}"
            );
        }
    }
}

/// FR-505-AC-9 (TC-1300 row 20): a source `Rational[..]` whose numerator
/// bounds are inverted or whose denominator may be zero, as a function
/// parameter type and as the carrier of `Quantity<m, ..>`, refuses
/// `ill_typed` once at the type; the consistent bounds check.
#[trace("FR-505-AC-9", "TC-1300")]
#[test]
fn inconsistent_source_rational_bounds_refuse_ill_typed_at_the_type() {
    const UNITS: &str = "dimension Length;\nunit m : Length = rational(1, 1);\n";
    for (carrier, refuses) in [
        ("Rational[-3, 7; 1, 12]", false),
        ("Rational[8, 7; 1, 12]", true),
        ("Rational[0, 7; 0, 12]", true),
    ] {
        for (prefix, parameter) in [
            ("", carrier.to_owned()),
            (UNITS, format!("Quantity<m, {carrier}>")),
        ] {
            let outcome = source_refusals(&format!(
                "{prefix}function f using v(a: {parameter}): Boolean pure {{ true }}"
            ));
            if refuses {
                let found = outcome.expect_err(&parameter);
                assert_eq!(found.len(), 1, "{parameter}: {found:?}");
                assert_eq!(found[0].0, Code::IllTyped, "{parameter}");
            } else {
                assert!(matches!(outcome, Ok(())), "{parameter}");
            }
        }
    }
}

/// The package's `Length` dimension with the units `m` and `cm`.
fn with_length_units(document: &[u8]) -> Vec<u8> {
    let mut value: Value = serde_json::from_slice(document).expect("fixture JSON");
    let origin = value["types"][0]["origin"].clone();
    value["dimensions"] = json!([{
        "identity": identity("dimension/Length"), "name": "Length",
        "base": true, "terms": [], "origin": origin
    }]);
    value["units"] = json!([
        {"identity": identity("unit/m"), "name": "m",
         "dimension": identity("dimension/Length"), "scale": "1", "offset": "0",
         "origin": origin},
        {"identity": identity("unit/cm"), "name": "cm",
         "dimension": identity("dimension/Length"), "target": identity("unit/m"),
         "scale": "1/100", "offset": "0", "origin": origin}
    ]);
    serde_json::to_vec(&value).expect("fixture encoding")
}

fn references_in_node(node: &fsl_semantics::check::SemanticNode) -> Vec<filament_exact::NodeKey> {
    fn leaf_target(leaf: &LeafTerm) -> Option<filament_exact::NodeKey> {
        match leaf {
            LeafTerm::Reference { target } => target.admitted().cloned(),
            _ => None,
        }
    }
    let BodyTerm::Aggregate(AggregateTerm { members, .. }) = node.body() else {
        return Vec::new();
    };
    members
        .iter()
        .filter_map(|member| match member {
            MemberTerm::Binding(binding) => match &binding.value {
                BindingValue::Leaf(leaf) => leaf_target(leaf),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

fn assert_rational_carrier_uses_unit(
    graph: &SourceCheckedGraph,
    unit: &fsl_semantics::check::SemanticNode,
) {
    let carriers: Vec<_> = graph
        .semantic_graph()
        .nodes()
        .filter(|node| {
            node.semantic_form() == "carried_quantity"
                && references_in_node(node).contains(&unit.key())
        })
        .collect();
    assert_eq!(
        carriers.len(),
        1,
        "Ratio's carried quantity names the selected m unit node {:#?}; actual carriers: {:#?}",
        unit.key(),
        graph
            .semantic_graph()
            .nodes()
            .filter(|node| node.semantic_form() == "carried_quantity")
            .collect::<Vec<_>>()
    );
}

fn with_ratio_parameter(body: &str) -> String {
    format!("{body}\nfunction keepRatio using v(x: Config::Ratio): Config::Ratio pure {{ x }}\n")
}

/// FR-505-AC-9 (TC-1300 row 19): over a unit-bearing `Ratio` whose unit `m` is
/// declared in the type's own model document, which also declares an object
/// type, two fields `a` and `b` of `Ratio`: the invariants
/// `self.a = self.b`, `self.a < self.b` and `self.a + self.b = self.a` each
/// refuse `ill_typed`/`type-mismatch`, while
/// `convert<Quantity<Config::m>>(self.a) = convert<Quantity<Config::m>>(self.b)` and the same
/// with `<` check. `m` is the document's unit.
#[trace("FR-505-AC-9", "TC-1300")]
#[test]
fn unit_bearing_rational_members_compare_only_through_convert() {
    let ratio = identity("Ratio");
    let document = with_length_units(&document(
        vec![rational_type(
            "Ratio",
            ratio_constraints(&ratio),
            Some("ix://filament/unit/m"),
        )],
        Vec::new(),
        &[("a", &ratio), ("b", &ratio)],
    ));
    for clause in [
        "self.a = self.b",
        "self.a < self.b",
        "self.a + self.b = self.a",
    ] {
        let body =
            format!("invariant I using v on Config::ConfigVersion at current {{ {clause} }}\n");
        assert_eq!(
            assemble(&document, &body).map(|_| ()),
            Err(vec![(Code::IllTyped, Some("type-mismatch".to_owned()))]),
            "{clause}"
        );
    }
    for clause in [
        "convert<Quantity<Config::m>>(self.a) = convert<Quantity<Config::m>>(self.b)",
        "convert<Quantity<Config::m>>(self.a) < convert<Quantity<Config::m>>(self.b)",
        "convert<Quantity<Config::m>>(self.a) = 1 Config::m",
        "convert<Quantity<Config::cm>>(self.a) = 100 Config::cm",
    ] {
        let body =
            format!("invariant I using v on Config::ConfigVersion at current {{ {clause} }}\n");
        assert!(
            matches!(assemble(&document, &body).map(|_| ()), Ok(())),
            "{clause}"
        );
    }
}

/// FR-505-AC-9 (TC-1300 row 19), wrong-unit controls: the converted sides must
/// agree on the unit, so a different unit, a different dimension or a bare
/// carried member refuses `ill_typed`/`type-mismatch`.
#[trace("TC-1300")]
#[test]
fn unit_bearing_rational_comparisons_refuse_a_wrong_unit() {
    let ratio = identity("Ratio");
    let document = with_length_units(&document(
        vec![rational_type(
            "Ratio",
            ratio_constraints(&ratio),
            Some("ix://filament/unit/m"),
        )],
        Vec::new(),
        &[("a", &ratio), ("b", &ratio)],
    ));
    for clause in [
        "convert<Quantity<Config::m>>(self.a) = convert<Quantity<Config::cm>>(self.b)",
        "convert<Quantity<Config::m>>(self.a) = 1 Config::cm",
        "convert<Quantity<Config::m>>(self.a) = self.b",
    ] {
        let body =
            format!("invariant I using v on Config::ConfigVersion at current {{ {clause} }}\n");
        assert_eq!(
            assemble(&document, &body).map(|_| ()),
            Err(vec![(Code::IllTyped, Some("type-mismatch".to_owned()))]),
            "{clause}"
        );
    }
}

/// FR-505-AC-9 (TC-1300 row 19): over the same document, the bare
/// `convert<Quantity<m>>(self.a) = convert<Quantity<m>>(self.b)` names a unit
/// the compiling unit does not declare, so it refuses `missing_declaration`/
/// `missing-name` with `UnresolvedUnitName` naming the document's package,
/// while `Config::m` names the document's unit.
#[trace("FR-505-AC-9", "TC-1300")]
#[test]
fn a_bare_unit_name_never_reaches_the_document_unit() {
    use fsl_semantics::check::AssemblyCause;
    let ratio = identity("Ratio");
    let document = with_length_units(&document(
        vec![rational_type(
            "Ratio",
            ratio_constraints(&ratio),
            Some("ix://filament/unit/m"),
        )],
        Vec::new(),
        &[("a", &ratio), ("b", &ratio)],
    ));
    let body = "invariant I using v on Config::ConfigVersion at current { \
        convert<Quantity<m>>(self.a) = convert<Quantity<m>>(self.b) }\n";
    let expected = AssemblyCause::UnresolvedUnitName {
        name: "m".to_owned(),
        packages: vec![PACKAGE_IDENTITY.to_owned()],
    };
    let refusal = admit_and_assemble_with_body(&document, body)
        .map(|_| ())
        .expect_err("the bare unit name refuses at assembly");
    let causes: Vec<_> = refusal.errors().iter().map(|error| &error.cause).collect();
    assert_eq!(causes, vec![&expected, &expected]);
    assert_eq!(expected.code(), Code::MissingDeclaration);
    assert_eq!(expected.catalog_code().cause(), "missing-name");
    let first = refusal.errors()[0].span;
    let (text, _) = crate::model_operations::config_unit_with_profiles(&document, "", body);
    assert_eq!(&text[first.start..first.end], "m");
    assert_eq!(
        first.start,
        text.find("Quantity<m>").unwrap() + "Quantity<".len()
    );
}

/// TC-1300: the model unit resolves without a source `m`; a source Length `m`
/// becomes the carrier's exact `SourceOwner`; and a source Time `m` also wins
/// name resolution, so converting the Ratio member to the model Length `cm`
/// refuses `ill_typed`/`type-mismatch`.
#[trace("TC-1300")]
#[test]
fn rational_unit_references_resolve_to_the_literal_owner() {
    let ratio = identity("Ratio");
    let document = with_length_units(&document(
        vec![rational_type(
            "Ratio",
            ratio_constraints(&ratio),
            Some("ix://filament/unit/m"),
        )],
        Vec::new(),
        &[("a", &ratio), ("b", &ratio)],
    ));
    let clause = "invariant I using v on Config::ConfigVersion at current { \
        convert<Quantity<Config::cm>>(self.a) = 100 Config::cm }\n";

    let model_body = with_ratio_parameter(clause);
    let model_graph = assemble(&document, &model_body).expect("the model's m conversion checks");
    let model_m = model_graph
        .semantic_graph()
        .nodes()
        .find(|node| {
            node.semantic_form() == "unit"
                && matches!(node.owner(), Some(Owner::Model(owner)) if owner.node() == identity("unit/m"))
        })
        .expect("the model document's m unit node is present");
    assert_rational_carrier_uses_unit(&model_graph, model_m);

    let source_length = "dimension Length;\nunit m : Length = rational(1, 1);\n\
        invariant I using v on Config::ConfigVersion at current { true }\n";
    let source_length_body = with_ratio_parameter(source_length);
    let source_length_graph = assemble(&document, &source_length_body)
        .expect("a same-name source Length m is admitted and its Ratio type resolves");
    let source_m = source_length_graph
        .semantic_graph()
        .nodes()
        .find(|node| {
            node.semantic_form() == "unit"
                && node
                    .declaration()
                    .is_some_and(|name| name.len() == 1 && name[0].as_str() == "m")
                && matches!(node.owner(), Some(Owner::Source(_)))
        })
        .expect("the compiling unit's m is source-owned");
    assert_rational_carrier_uses_unit(&source_length_graph, source_m);

    let shadowed = format!("dimension Time;\nunit m : Time = rational(1, 1);\n{clause}");
    let shadowed_declarations = admit_and_assemble_with_body(&document, &shadowed)
        .expect("the source Time unit assembles before the conversion is checked");
    let shadowed_refusals = shadowed_declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the Time-owned m cannot convert to the model Length cm");
    assert_eq!(shadowed_refusals.len(), 1);
    assert_eq!(shadowed_refusals[0].cause.code(), Code::IllTyped);
    assert_eq!(
        shadowed_refusals[0].cause.cause(),
        Some("type-mismatch"),
        "the conversion refuses with its typed mismatch cause"
    );
    assert_eq!(
        shadowed_refusals[0].location.origin,
        filament_semantic_value::location::ExpressionOwner::StateClause {
            clause: "I".to_owned(),
            index: 0,
        },
        "the refusal belongs to the authored invariant"
    );
    assert_eq!(
        shadowed_refusals[0].location.path(),
        vec![0],
        "the mismatch is located at the left-hand conversion, not the whole invariant"
    );
    let source_time = "dimension Time;\nunit m : Time = rational(1, 1);\n\
        invariant I using v on Config::ConfigVersion at current { true }\n";
    let source_time_body = with_ratio_parameter(source_time);
    let source_time_graph = assemble(&document, &source_time_body)
        .expect("the package with a source Time m admits and checks without conversion");
    let time_m = source_time_graph
        .semantic_graph()
        .nodes()
        .find(|node| {
            node.semantic_form() == "unit"
                && node
                    .declaration()
                    .is_some_and(|name| name.len() == 1 && name[0].as_str() == "m")
                && matches!(node.owner(), Some(Owner::Source(_)))
        })
        .expect("the compiling unit's Time m is source-owned");
    assert_rational_carrier_uses_unit(&source_time_graph, time_m);
}

/// The unit selecting `packages` with the source `body` after a source `Time`,
/// assembled and then checked: the assembly causes, else the check causes.
#[cfg(feature = "test-support")]
fn unit_name_causes(
    packages: &[(&str, &str, Vec<u8>)],
    body: &str,
) -> Result<
    (),
    (
        Vec<fsl_semantics::check::AssemblyCause>,
        Vec<fsl_semantics::check::CheckCause>,
    ),
> {
    use crate::timed_declarations::assemble_selected_as;
    let assembled = assemble_selected_as(("test", "fr-505-two-units"), packages, body)
        .1
        .map_err(|refusal| {
            (
                refusal
                    .errors()
                    .iter()
                    .map(|error| error.cause.clone())
                    .collect::<Vec<_>>(),
                Vec::new(),
            )
        })?;
    assembled
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .map(|_| ())
        .map_err(|refusals| {
            (
                Vec::new(),
                refusals.into_iter().map(|refusal| *refusal.cause).collect(),
            )
        })
}

/// FR-505-AC-12 (TC-1300 row 28, FR-091-AC-21): two selected models that each
/// declare a unit `x` leave the bare name `x` unresolved: it refuses
/// `missing_declaration`/`missing-name` once through `UnresolvedUnitName`
/// naming both packages in selection order, and no package is picked. `A::x`
/// and `B::x` resolve. With `acme/b` declaring `y`, the cause names `acme/a`
/// alone, and a name no package declares names none.
#[cfg(feature = "test-support")]
#[trace("FR-505-AC-12", "TC-1300", "FR-091-AC-21")]
#[test]
fn a_bare_unit_name_declared_by_two_models_is_refused() {
    use fsl_semantics::check::AssemblyCause;
    let package = |alias, identity, unit| {
        (
            alias,
            identity,
            crate::timed_declarations::time_package(identity, false, &[(unit, None, "1")]),
        )
    };
    let both = [package("A", "acme/a", "x"), package("B", "acme/b", "x")];
    let one = [package("A", "acme/a", "x"), package("B", "acme/b", "y")];
    let refusal = |packages: &[(&str, &str, Vec<u8>)], unit: &str| {
        unit_name_causes(
            packages,
            &format!("function f using v(d: Quantity<{unit}>): Boolean pure {{ d = d }}"),
        )
    };
    let assert_unresolved =
        |result: Result<(), (Vec<AssemblyCause>, Vec<fsl_semantics::check::CheckCause>)>,
         expected_name: &str,
         expected_packages: &[&str]| {
            let (assembly, checking) = result.expect_err("the bare name is unresolved");
            assert!(
                checking.is_empty(),
                "the refusal belongs to assembly: {checking:?}"
            );
            let [AssemblyCause::UnresolvedUnitName { name, packages }] = assembly.as_slice() else {
                panic!("exactly one unresolved-unit-name refusal: {assembly:?}");
            };
            assert_eq!(name, expected_name);
            assert_eq!(packages, expected_packages);
        };
    assert_unresolved(refusal(&both, "x"), "x", &["acme/a", "acme/b"]);
    for unit in ["A::x", "B::x"] {
        assert!(matches!(refusal(&both, unit), Ok(())), "{unit}");
    }
    // The cause follows the order the `model` declarations select the
    // packages in, not alias or identity order.
    let reversed = [package("B", "acme/b", "x"), package("A", "acme/a", "x")];
    assert_unresolved(refusal(&reversed, "x"), "x", &["acme/b", "acme/a"]);
    assert_unresolved(refusal(&one, "x"), "x", &["acme/a"]);
    assert_unresolved(refusal(&one, "nosuch"), "nosuch", &[]);
    assert_unresolved(refusal(&one, "y"), "y", &["acme/b"]);
    let cause = AssemblyCause::UnresolvedUnitName {
        name: "x".to_owned(),
        packages: vec!["acme/a".to_owned()],
    };
    assert_eq!(cause.code(), Code::MissingDeclaration);
    assert_eq!(cause.catalog_code().cause(), "missing-name");
}

/// FR-505-AC-12 (TC-1300 row 28): the quantity literal `1 x` and the target of
/// `convert<Quantity<x>>(1 A::x)` refuse the same way at `x`, the literal as the
/// check phase's `UnresolvedUnitName` and the target as the assembler's; the qualified spellings check.
#[cfg(feature = "test-support")]
#[trace("FR-505-AC-12", "TC-1300")]
#[test]
fn a_bare_unit_name_in_a_literal_or_a_convert_target_is_refused() {
    use fsl_semantics::check::CheckCause;
    let package = |alias, identity| {
        (
            alias,
            identity,
            crate::timed_declarations::time_package(identity, false, &[("x", None, "1")]),
        )
    };
    let both = [package("A", "acme/a"), package("B", "acme/b")];
    let names = vec!["acme/a".to_owned(), "acme/b".to_owned()];
    let (assembly, checking) = unit_name_causes(
        &both,
        "function f using v(d: Quantity<A::x>): Boolean pure { d = 1 x }",
    )
    .expect_err("the literal's bare unit name is unresolved");
    assert!(
        assembly.is_empty(),
        "the literal reaches checking: {assembly:?}"
    );
    let [CheckCause::UnresolvedUnitName { name, packages }] = checking.as_slice() else {
        panic!("exactly one unresolved-unit-name check refusal: {checking:?}");
    };
    assert_eq!(name, "x");
    assert_eq!(packages, &names);
    let (assembly, checking) = unit_name_causes(
        &both,
        "function f using v(d: Quantity<A::x>): Boolean pure { convert<Quantity<x>>(1 A::x) = d }",
    )
    .expect_err("the conversion target's bare unit name is unresolved");
    assert!(
        checking.is_empty(),
        "the target is refused at assembly: {checking:?}"
    );
    let [fsl_semantics::check::AssemblyCause::UnresolvedUnitName { name, packages }] =
        assembly.as_slice()
    else {
        panic!("exactly one unresolved-unit-name assembly refusal: {assembly:?}");
    };
    assert_eq!(name, "x");
    assert_eq!(packages, &names);
    for body in [
        "function f using v(d: Quantity<A::x>): Boolean pure { d = 1 A::x }",
        "function f using v(d: Quantity<A::x>): Boolean pure { convert<Quantity<A::x>>(1 A::x) = d }",
    ] {
        assert!(matches!(unit_name_causes(&both, body), Ok(())) ,"{body}");
    }
}

/// FR-505-AC-12 (TC-1300 row 28): a unit the compiling unit declares takes the
/// bare name, whatever its dimension, with no refusal; and a value type of
/// `acme/a` over `ix://filament/unit/x`, beside `acme/b`'s `x`, types its members
/// over `acme/a`'s own `x`.
#[cfg(feature = "test-support")]
#[trace("FR-505-AC-12", "TC-1300")]
#[test]
fn a_source_unit_takes_the_bare_name_and_a_document_keeps_its_own() {
    let package = |alias, identity| {
        (
            alias,
            identity,
            crate::timed_declarations::time_package(identity, false, &[("x", None, "1")]),
        )
    };
    let both = [package("A", "acme/a"), package("B", "acme/b")];
    let source = "dimension L;\nunit x : L = rational(1, 1);\n\
        function f using v(d: Quantity<x>): Boolean pure { d = 1 x }";
    assert!(matches!(unit_name_causes(&both, source), Ok(())));

    let mut a = serde_json::from_slice::<Value>(&crate::timed_declarations::time_package(
        "acme/a",
        false,
        &[("x", None, "1")],
    ))
    .expect("fixture JSON");
    let seconds: Value = serde_json::from_str(
        &serde_json::to_string(&wire_type(
            "ix://acme/a/Seconds",
            "value_type",
            json!({"scalar": "rational", "unit": "ix://filament/unit/x"}),
        ))
        .expect("fixture encoding")
        .replace("example/config-version", "acme/a"),
    )
    .expect("fixture JSON");
    a["types"].as_array_mut().expect("types").push(seconds);
    let selected = [
        (
            "A",
            "acme/a",
            serde_json::to_vec(&a).expect("fixture encoding"),
        ),
        package("B", "acme/b"),
    ];
    assert!(matches!(
        unit_name_causes(
            &selected,
            "function g using v(d: Quantity<A::x>): Boolean pure { d = d }"
        ),
        Ok(())
    ));
}
