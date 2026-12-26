// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-360 / TC-1008: evaluation of a variant value over the FR-360 domain
//! package checked and linked from source.
//!
//! Equality is by case and never a checked-invariant fault (items 6 and 7),
//! it reaches a variant value inside a record, an `Option`, a `Sequence`, a
//! `Set` and a tuple position, and the canonical order of the cases of a `Set`
//! is the ascending UTF-8 bytes of their names. Every assertion compares typed
//! values and outcomes, never message text.

use filament_eval::FamilyOutcome;
use filament_exact::{
    CollectionKind, CollectionType, FieldValue, IllTypedCause, Integer, Outcome, Value, ValueType,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_forms::{BinaryOperator, Expression};
use fsl_package::CheckedPackage;
use fsl_semantics::check::CheckCause;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::support::kernel::{self, bounds, built, same_value, storage};
use crate::support::route;

#[path = "../../../fsl-semantics/tests/support/variant_fields.rs"]
mod fixture;

/// The FR-360 package linked as model `alias`, in a unit that declares only
/// a function naming no variant type.
fn package_as(alias: &str) -> CheckedPackage {
    package_over(&fixture::document(), alias)
}

/// `document` linked as model `alias`, in a unit that declares only a
/// function naming no variant type.
fn package_over(document: &serde_json::Value, alias: &str) -> CheckedPackage {
    package_functions(
        document,
        alias,
        "function keep using v(): Boolean pure { true }",
    )
}

fn package_functions(document: &serde_json::Value, alias: &str, functions: &str) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let bytes = serde_json::to_vec(document).expect("the fixture serializes");
    let packages =
        fsl_model_intake::package_input([bytes.as_slice()], &bounds(), &storage()).unwrap();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model {alias} = {package:?};\n\
         {functions}\n",
        package = fixture::PACKAGE,
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "variant-fields"),
        "variant-fields.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the source unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the source unit");
    let selected = kernel::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("I1 admits the fixture package");
    let declarations = kernel::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        selected,
        Vec::new(),
    )
    .expect("assembly succeeds");
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}")),
    )
}

fn package() -> CheckedPackage {
    package_as("Config")
}

/// Selected model enums evaluate actual values from source and the bytes-only
/// carrier, preserving aliases and canonical ranks.
#[trace(
    "FR-531-AC-8",
    "FR-531-AC-42",
    "FR-360-AC-8",
    "FSpec-TC-940",
    "FSpec-FR-141-AC-7"
)]
#[test]
fn selected_model_enum_values_match_source_and_bare_evaluation() {
    use fsl_foundation::QualifiedName;
    use fsl_package::{BarePackage, BareSupply, ReadIdentityRows};
    use fsl_semantics::library::LibraryName;
    let document = fixture::with_types(vec![fixture::variant_type(
        "Unused",
        &["Gold Plus", "Café", "2x"],
    )]);
    let document_bytes = serde_json::to_vec(&document).unwrap();
    let models =
        fsl_model_intake::package_input([document_bytes.as_slice()], &bounds(), &storage())
            .unwrap();
    let mut first = std::collections::BTreeMap::new();
    for alias in ["M", "Renamed"] {
        let functions = format!("function pick using v(): {alias}::Tier pure {{ {alias}::Tier::Gold }}\nfunction same using v(): Boolean pure {{ pick() = {alias}::Tier::Gold }}\nfunction other using v(): Boolean pure {{ pick() = {alias}::Tier::Standard }}\nfunction different using v(): Boolean pure {{ pick() != {alias}::Tier::Standard }}\nfunction not_same using v(): Boolean pure {{ pick() != {alias}::Tier::Gold }}\nfunction pass using v(t: {alias}::Tier): {alias}::Tier pure {{ t }}\nfunction forwarded using v(): {alias}::Tier pure {{ pass({alias}::Tier::Standard) }}");
        let package = package_functions(&document, alias, &functions);
        let emission = fsl_package::emit(
            &package,
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
        )
        .expect("selected enums emit");
        let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
            .execution_resources(&filament_exact::Cancel::new());
        let read = fsl_package::read_evaluation_emission(
            &package,
            &emission,
            LibraryName::new("fixture").unwrap(),
            &models,
            fsl_package::V2ReadLimits::fixture(),
            fsl_package::EmitLimits::fixture(),
            fsl_package::SourceWitnessSupplier::new(&emission),
        )
        .expect("source route admits the same package");
        let identities = fsl_package::identity_rows(
            &emission,
            read.admitted(),
            &witness_bounds,
            &witness_storage,
        )
        .unwrap();
        let identity_bytes = identities
            .to_bytes(read.admitted(), &bounds(), &storage())
            .unwrap();
        let identities = ReadIdentityRows::read(
            &identity_bytes,
            read.admitted(),
            &witness_bounds,
            &witness_storage,
        )
        .unwrap();
        let equality = fsl_package::equality_witness(
            &emission,
            read.admitted(),
            &witness_bounds,
            &witness_storage,
        )
        .unwrap();
        let equality_bytes = equality
            .to_bytes(read.admitted(), &bounds(), &storage())
            .unwrap();
        let equality = fsl_package::ReadEqualityRows::read(
            &equality_bytes,
            read.admitted(),
            &bounds(),
            &storage(),
        )
        .unwrap();
        let bare = BarePackage::new(read.admitted())
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &witness_bounds,
                &witness_storage,
            )
            .unwrap();
        for (name, expected) in [
            ("pick", None),
            ("forwarded", None),
            ("same", Some(true)),
            ("other", Some(false)),
            ("different", Some(true)),
            ("not_same", Some(false)),
        ] {
            let function = QualifiedName::unqualified(name, &bounds(), &storage()).unwrap();
            let call = |route: &dyn CheckedPackageEvaluation| {
                route::with_ctx(|ctx| {
                    route.call(&function, vec![], &ObjectEnvironment::default(), ctx)
                })
                .expect("enum function evaluates")
            };
            let source = call(&package);
            let bytes = call(&bare);
            let FamilyOutcome::Evaluated(Outcome::Completed(source_value)) = source.outcome else {
                panic!("source value")
            };
            let FamilyOutcome::Evaluated(Outcome::Completed(bare_value)) = bytes.outcome else {
                panic!("bare value: {bytes:?}")
            };
            if let Some(expected) = expected {
                let (Value::Boolean(source), Value::Boolean(bytes)) = (&source_value, &bare_value)
                else {
                    panic!("{alias}::{name} returns Boolean on both routes");
                };
                assert_eq!(source, &expected);
                assert_eq!(bytes, source);
            } else {
                let (Value::Enum(source), Value::Enum(member)) = (&source_value, &bare_value)
                else {
                    panic!("{alias}::{name} returns an enum on both routes")
                };
                assert_eq!(source, member);
                let (case, rank) = if name == "pick" {
                    ("Gold", 0)
                } else {
                    ("Standard", 1)
                };
                assert_eq!(member.variant().case(), case);
                assert_eq!(member.rank(), rank);
                if let Some(previous) = first.get(name) {
                    assert_eq!(previous, member, "alias-independent opaque identity");
                }
                first.insert(name, member.clone());
            }
        }
    }
}

fn variant_type(package: &CheckedPackage, alias: &str, name: &str) -> ValueType {
    let wanted = format!("{alias}::{name}");
    ValueType::Enum(
        package
            .checker_record()
            .scope()
            .variant_types()
            .iter()
            .find(|declared| declared.name() == wanted)
            .unwrap_or_else(|| panic!("{wanted} is declared"))
            .shape(),
    )
}

fn name(spelling: &str) -> Expression {
    Expression::name(spelling.to_owned())
}

fn case(spelling: &str) -> Expression {
    name(&format!("Config::{spelling}"))
}

fn equal(left: Expression, right: Expression) -> Expression {
    Expression::binary(BinaryOperator::Equal, left, right)
}

fn unequal(left: Expression, right: Expression) -> Expression {
    Expression::binary(BinaryOperator::NotEqual, left, right)
}

/// The value `expression` evaluates to over `parameters` bound to
/// `arguments`.
fn evaluate(
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    arguments: Vec<Value>,
    expression: &Expression,
) -> Value {
    evaluate_as(package, parameters, arguments, expression, None)
}

/// [`evaluate`] with the type the expression is expected to have, which a
/// collection literal needs for its element type.
fn evaluate_as(
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    arguments: Vec<Value>,
    expression: &Expression,
    expected: Option<&ValueType>,
) -> Value {
    let checked = package
        .checker_record()
        .check_expression(
            parameters
                .iter()
                .map(|(name, value_type)| ((*name).to_owned(), copy_type(value_type)))
                .collect(),
            expression,
            expected,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .unwrap_or_else(|refusal| panic!("the expression checks: {refusal:?}"));
    let evaluation = route::with_ctx(|ctx| {
        package.evaluate(&checked, arguments, &ObjectEnvironment::default(), ctx)
    })
    .unwrap_or_else(|failure| panic!("the expression runs: {failure:?}"));
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => value,
        other => panic!("a completed value, not {other:?}"),
    }
}

fn holds(package: &CheckedPackage, expression: &Expression) -> bool {
    match evaluate(package, &[], Vec::new(), expression) {
        Value::Boolean(value) => value,
        other => panic!("a Boolean, not {other:?}"),
    }
}

/// A copy of `value` under the roomy fixture limits.
fn copy(value: &Value) -> Value {
    built(value.checked_copy(&bounds(), &storage()))
}

/// A copy of `value_type` under the roomy fixture limits.
fn copy_type(value_type: &ValueType) -> ValueType {
    built(value_type.checked_copy(&bounds(), &storage()))
}

fn settings(package: &CheckedPackage, tier: Value, size: i64) -> Value {
    settings_in(package, "Config", tier, size)
}

fn settings_in(package: &CheckedPackage, alias: &str, tier: Value, size: i64) -> Value {
    let types = package.checked().scope().types();
    let wanted = format!("{alias}::Settings");
    let declaration = types
        .composites()
        .find(|declared| declared.name() == wanted)
        .expect("Settings is declared")
        .key();
    types
        .record(
            declaration,
            vec![
                ("tier", FieldValue::Present(tier)),
                (
                    "size",
                    FieldValue::Present(Value::Integer(Integer::from(size))),
                ),
            ],
            &bounds(),
            &storage(),
        )
        .unwrap_or_else(|refusal| panic!("Settings constructs: {refusal:?}"))
}

fn elements(value: &Value) -> Vec<Value> {
    match value {
        Value::Collection(collection) => collection.elements().iter().map(copy).collect(),
        other => panic!("a collection, not {other:?}"),
    }
}

/// FR-360-AC-6: `==` over a variant type is true for one case and false for
/// two, `!=` is its negation, in either operand order, and the result is a
/// Boolean rather than a checked-invariant fault.
#[trace("FR-360-AC-6", "TC-1008")]
#[test]
fn equality_over_a_variant_type_is_by_case_in_either_order() {
    let package = package();
    for (left, right, expected) in [
        ("Tier::Gold", "Tier::Gold", true),
        ("Tier::Standard", "Tier::Standard", true),
        ("Tier::Gold", "Tier::Standard", false),
        ("Tier::Standard", "Tier::Gold", false),
    ] {
        assert_eq!(
            holds(&package, &equal(case(left), case(right))),
            expected,
            "{left} == {right}"
        );
        assert_eq!(
            holds(&package, &unequal(case(left), case(right))),
            !expected,
            "{left} != {right}"
        );
    }
}

/// FR-360-AC-6: a case of another variant type with the same name never
/// compares: the comparison refuses at check and never evaluates.
#[trace("FR-360-AC-6", "TC-1008", "FSpec-FR-141-AC-7")]
#[test]
fn a_cross_type_equality_refuses_at_check_and_never_evaluates() {
    let package = package();
    let refusal = package
        .checker_record()
        .check_expression(
            Vec::new(),
            &equal(case("Level::Gold"), case("Tier::Gold")),
            None,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .map(|_| ())
        .expect_err("two different variant types do not compare");
    assert!(matches!(
        &*refusal.cause,
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    ));
}

/// TC-940 step 4: changing one selected model variant's case changes only
/// that member key; the declaration and its unchanged members keep identity.
#[trace("FSpec-TC-940", "FSpec-FR-141-AC-7")]
#[test]
fn changing_a_model_variant_case_changes_only_its_member_identity() {
    fn declaration<'a>(
        package: &'a CheckedPackage,
        name: &str,
    ) -> &'a fsl_semantics::check::VariantTypeDeclaration {
        package
            .checker_record()
            .scope()
            .variant_types()
            .iter()
            .find(|variant| variant.name() == format!("Config::{name}"))
            .expect("the model variant is selected")
    }

    let original_document = fixture::document();
    let original_package = package_over(&original_document, "Config");
    let original_tier = declaration(&original_package, "Tier");
    let original_gold = original_tier
        .cases()
        .iter()
        .find(|case| case.name() == "Gold")
        .expect("Tier declares Gold");
    let original_standard = original_tier
        .cases()
        .iter()
        .find(|case| case.name() == "Standard")
        .expect("Tier declares Standard");
    let original_level = declaration(&original_package, "Level");

    let mut changed_document = original_document;
    let tier = changed_document["types"]
        .as_array_mut()
        .expect("model types are an array")
        .iter_mut()
        .find(|declaration| declaration["displayName"] == "Tier")
        .expect("Tier is a model declaration");
    *tier = fixture::variant_type("Tier", &["Gold", "Basic"]);
    let changed_package = package_over(&changed_document, "Config");
    let changed_tier = declaration(&changed_package, "Tier");
    let changed_gold = changed_tier
        .cases()
        .iter()
        .find(|case| case.name() == "Gold")
        .expect("Tier retains Gold");
    let changed_basic = changed_tier
        .cases()
        .iter()
        .find(|case| case.name() == "Basic")
        .expect("Tier now declares Basic");
    let changed_level = declaration(&changed_package, "Level");

    assert_eq!(original_tier.node(), changed_tier.node());
    assert_eq!(original_gold.variant(), changed_gold.variant());
    assert_ne!(original_standard.variant(), changed_basic.variant());
    assert!(changed_tier
        .cases()
        .iter()
        .all(|case| case.name() != "Standard"));
    assert_eq!(original_level.node(), changed_level.node());
    assert_eq!(
        original_level
            .cases()
            .iter()
            .find(|case| case.name() == "Gold")
            .expect("Level declares Gold")
            .variant(),
        changed_level
            .cases()
            .iter()
            .find(|case| case.name() == "Gold")
            .expect("Level retains Gold")
            .variant()
    );
}

/// FR-360-AC-6: a case read from a field equals the same case written as a
/// literal, and differs from another.
#[trace("FR-360-AC-6", "TC-1008")]
#[test]
fn a_case_read_from_a_field_equals_the_literal() {
    let package = package();
    let tier = variant_type(&package, "Config", "Tier");
    let standard = evaluate(&package, &[], Vec::new(), &case("Tier::Standard"));
    let value = settings(&package, standard, 1);
    let parameters = [(
        "s",
        ValueType::Composite(
            package
                .checked()
                .scope()
                .types()
                .composites()
                .find(|declared| declared.name() == "Config::Settings")
                .unwrap()
                .key(),
        ),
    )];
    for (literal, expected) in [("Tier::Standard", true), ("Tier::Gold", false)] {
        let read = Expression::field(name("s"), "tier");
        let found = evaluate(
            &package,
            &parameters,
            vec![copy(&value)],
            &equal(read, case(literal)),
        );
        assert!(
            matches!(found, Value::Boolean(value) if value == expected),
            "s.tier == {literal}"
        );
    }
    assert!(matches!(tier, ValueType::Enum(_)));
}

/// FR-360-AC-7: two `Settings` records are equal exactly when their `tier` is
/// the same case and their other fields are equal.
#[trace("FR-360-AC-7", "TC-1008")]
#[test]
fn records_compare_their_variant_fields_by_case() {
    let package = package();
    let gold = evaluate(&package, &[], Vec::new(), &case("Tier::Gold"));
    let standard = evaluate(&package, &[], Vec::new(), &case("Tier::Standard"));
    let settings_type = ValueType::Composite(
        package
            .checked()
            .scope()
            .types()
            .composites()
            .find(|declared| declared.name() == "Config::Settings")
            .unwrap()
            .key(),
    );
    let parameters = [("a", copy_type(&settings_type)), ("b", settings_type)];
    for (left, right, expected) in [
        (
            settings(&package, copy(&gold), 1),
            settings(&package, copy(&gold), 1),
            true,
        ),
        (
            settings(&package, copy(&gold), 1),
            settings(&package, copy(&standard), 1),
            false,
        ),
        (
            settings(&package, copy(&gold), 1),
            settings(&package, copy(&gold), 2),
            false,
        ),
    ] {
        let found = evaluate(
            &package,
            &parameters,
            vec![left, right],
            &equal(name("a"), name("b")),
        );
        assert!(matches!(found, Value::Boolean(value) if value == expected));
    }
}

/// FR-360-AC-7: a `Set<Tier>` built from `Gold, Gold, Standard` has two
/// elements and one built from `Standard, Gold` has the same two, each in the
/// order `Gold`, `Standard` (ascending UTF-8 bytes of the case names).
#[trace("FR-360-AC-7", "TC-1008")]
#[test]
fn a_set_of_cases_holds_each_case_once_in_case_name_byte_order() {
    let package = package();
    let gold = evaluate(&package, &[], Vec::new(), &case("Tier::Gold"));
    let standard = evaluate(&package, &[], Vec::new(), &case("Tier::Standard"));
    let set_type = kernel::collection_type(
        CollectionKind::Set,
        variant_type(&package, "Config", "Tier"),
        None,
    );
    let set = |cases: &[&str]| {
        evaluate_as(
            &package,
            &[],
            Vec::new(),
            &Expression::collection(
                CollectionKind::Set,
                cases.iter().map(|spelling| case(spelling)).collect(),
            ),
            Some(&set_type),
        )
    };
    let duplicated = set(&["Tier::Gold", "Tier::Gold", "Tier::Standard"]);
    let reversed = set(&["Tier::Standard", "Tier::Gold"]);
    for value in [&duplicated, &reversed] {
        let members = elements(value);
        assert_eq!(members.len(), 2);
        assert!(same_value(&members[0], &gold));
        assert!(same_value(&members[1], &standard));
    }
    assert!(same_value(&duplicated, &reversed));
}

/// FR-360-AC-7: a `Set<Grade>` over cases declared `Standard`, `Gold`,
/// `Bronze` orders `Bronze`, `Gold`, `Standard`, whatever order it is
/// written in, and the reverse order fails.
#[trace("FR-360-AC-7", "TC-1008")]
#[test]
fn a_set_orders_cases_by_name_bytes_not_declaration_order() {
    let package = package();
    let cases = ["Bronze", "Gold", "Standard"];
    let values: Vec<Value> = cases
        .iter()
        .map(|spelling| {
            evaluate(
                &package,
                &[],
                Vec::new(),
                &case(&format!("Grade::{spelling}")),
            )
        })
        .collect();
    let set_type = kernel::collection_type(
        CollectionKind::Set,
        variant_type(&package, "Config", "Grade"),
        None,
    );
    let set = evaluate_as(
        &package,
        &[],
        Vec::new(),
        &Expression::collection(
            CollectionKind::Set,
            ["Standard", "Gold", "Bronze"]
                .iter()
                .map(|spelling| case(&format!("Grade::{spelling}")))
                .collect(),
        ),
        Some(&set_type),
    );
    let members = elements(&set);
    assert_eq!(members.len(), 3);
    for (member, expected) in members.iter().zip(&values) {
        assert!(same_value(member, expected));
    }
    let reversed: Vec<&Value> = values.iter().rev().collect();
    assert!(members
        .iter()
        .zip(reversed)
        .any(|(member, other)| !same_value(member, other)));
}

/// A collection of `kind` over `tier` holding `cases`, formed by the kernel.
fn formed(kind: CollectionKind, tier: &ValueType, cases: &[&Value]) -> Value {
    let collection_type = CollectionType::new(kind, copy_type(tier), None);
    filament_exact::form_collection(
        &collection_type,
        cases.iter().map(|value| copy(value)).collect(),
        &bounds(),
        &storage(),
    )
    .completed()
    .unwrap()
}

/// `left = right` over two parameters of type `value_type`.
fn equals(package: &CheckedPackage, value_type: &ValueType, left: Value, right: Value) -> bool {
    let parameters = [("a", copy_type(value_type)), ("b", copy_type(value_type))];
    match evaluate(
        package,
        &parameters,
        vec![left, right],
        &equal(name("a"), name("b")),
    ) {
        Value::Boolean(value) => value,
        other => panic!("a Boolean, not {other:?}"),
    }
}

/// FR-360-AC-7: two `Sequence<Tier>` compare their cases in supply order.
#[trace("FR-360-AC-7", "TC-1008")]
#[test]
fn a_sequence_of_cases_compares_by_case_in_supply_order() {
    let package = package();
    let tier = variant_type(&package, "Config", "Tier");
    let gold = evaluate(&package, &[], Vec::new(), &case("Tier::Gold"));
    let standard = evaluate(&package, &[], Vec::new(), &case("Tier::Standard"));
    let kind = CollectionKind::Sequence;
    let sequence_type = kernel::collection_type(kind, copy_type(&tier), None);
    for (left, right, expected) in [
        (&[&gold, &standard], &[&gold, &standard], true),
        (&[&gold, &standard], &[&standard, &gold], false),
    ] {
        assert_eq!(
            equals(
                &package,
                &sequence_type,
                formed(kind, &tier, left),
                formed(kind, &tier, right)
            ),
            expected
        );
    }
}

/// FR-360-AC-7: two `Set<Tier>` are equal exactly when they hold the same
/// cases, whatever order they were built in.
#[trace("FR-360-AC-7", "TC-1008")]
#[test]
fn a_set_of_cases_compares_by_case_whatever_its_build_order() {
    let package = package();
    let tier = variant_type(&package, "Config", "Tier");
    let gold = evaluate(&package, &[], Vec::new(), &case("Tier::Gold"));
    let standard = evaluate(&package, &[], Vec::new(), &case("Tier::Standard"));
    let kind = CollectionKind::Set;
    let set_type = kernel::collection_type(kind, copy_type(&tier), None);
    for (left, right, expected) in [
        (&[&gold, &standard][..], &[&standard, &gold][..], true),
        (&[&gold, &gold, &standard], &[&gold, &standard], true),
        (&[&gold, &standard], &[&gold], false),
        (&[&gold], &[&standard], false),
    ] {
        assert_eq!(
            equals(
                &package,
                &set_type,
                formed(kind, &tier, left),
                formed(kind, &tier, right)
            ),
            expected
        );
    }
}

/// FR-360-AC-7: two `Option<Tier>` are equal exactly when both are `none` or
/// both hold the same case.
#[trace("FR-360-AC-7", "TC-1008")]
#[test]
fn an_option_of_a_case_compares_by_case() {
    let package = package();
    let tier = variant_type(&package, "Config", "Tier");
    let gold = evaluate(&package, &[], Vec::new(), &case("Tier::Gold"));
    let standard = evaluate(&package, &[], Vec::new(), &case("Tier::Standard"));
    let option_type = kernel::option_type(copy_type(&tier));
    let held = |value: Option<&Value>| {
        filament_exact::OptionValue::construct(
            copy_type(&tier),
            value.map(copy),
            &bounds(),
            &storage(),
        )
        .completed()
        .expect("an option of a case builds")
    };
    for (left, right, expected) in [
        (None, None, true),
        (None, Some(&gold), false),
        (Some(&gold), None, false),
        (Some(&gold), Some(&gold), true),
        (Some(&gold), Some(&standard), false),
    ] {
        assert_eq!(
            equals(&package, &option_type, held(left), held(right)),
            expected
        );
    }
}

/// FR-360-AC-6 over cases that are not source identifiers: `=` holds exactly
/// for the same exact name and `!=` is its negation, in either operand order,
/// whatever the case is spelled (`2x`, `Café`, `Gold Plus`).
#[trace("FR-360-AC-6", "TC-1008", "FSpec-TC-942", "FSpec-FR-141-AC-8")]
#[test]
fn equality_over_non_identifier_cases_is_by_the_exact_name() {
    const CASES: [&str; 4] = ["Gold", "Gold Plus", "2x", "Café"];
    let package = package_over(
        &fixture::with_types(vec![fixture::variant_type("Odd", &CASES)]),
        "Config",
    );
    let odd = variant_type(&package, "Config", "Odd");
    let declared = package
        .checker_record()
        .scope()
        .variant_types()
        .iter()
        .find(|declared| declared.name() == "Config::Odd")
        .expect("Odd is declared");
    let values: Vec<Value> = CASES
        .iter()
        .map(|name| {
            let rank = declared
                .cases()
                .iter()
                .position(|case| case.name() == *name)
                .expect("the case is declared");
            Value::Enum(kernel::enum_member(
                declared.cases()[rank].variant(),
                u32::try_from(rank).unwrap(),
            ))
        })
        .collect();
    let parameters = [("a", copy_type(&odd)), ("b", odd)];
    for (left, a) in values.iter().enumerate() {
        for (right, b) in values.iter().enumerate() {
            let arguments = || vec![copy(a), copy(b)];
            let equals = evaluate(
                &package,
                &parameters,
                arguments(),
                &equal(name("a"), name("b")),
            );
            let differs = evaluate(
                &package,
                &parameters,
                arguments(),
                &unequal(name("a"), name("b")),
            );
            assert!(
                matches!(equals, Value::Boolean(held) if held == (left == right)),
                "{left} = {right}"
            );
            assert!(
                matches!(differs, Value::Boolean(held) if held == (left != right)),
                "{left} != {right}"
            );
        }
    }
}

/// TC-942 steps 1 to 3: non-identifier model case names keep distinct member
/// identities and the set key order is ascending UTF-8 byte order.
#[trace("FSpec-TC-942", "FSpec-FR-141-AC-8")]
#[test]
fn non_identifier_variant_set_uses_utf8_case_order() {
    const CASES: [&str; 4] = ["Gold", "Gold Plus", "2x", "Café"];
    let package = package_over(
        &fixture::with_types(vec![fixture::variant_type("Odd", &CASES)]),
        "Config",
    );
    let odd = variant_type(&package, "Config", "Odd");
    let declaration = package
        .checker_record()
        .scope()
        .variant_types()
        .iter()
        .find(|declared| declared.name() == "Config::Odd")
        .expect("Odd is declared");
    let value = |name: &str| {
        let case = declaration
            .cases()
            .iter()
            .find(|case| case.name() == name)
            .expect("case is declared");
        Value::Enum(kernel::enum_member(
            case.variant(),
            u32::try_from(
                declaration
                    .cases()
                    .iter()
                    .position(|candidate| candidate.name() == name)
                    .expect("case has a canonical rank"),
            )
            .expect("the fixture rank fits"),
        ))
    };
    let values: Vec<_> = CASES.iter().map(|name| value(name)).collect();
    for left in 0..values.len() {
        for right in left + 1..values.len() {
            assert!(!same_value(&values[left], &values[right]));
        }
    }
    let set = formed(
        CollectionKind::Set,
        &odd,
        &values.iter().collect::<Vec<_>>(),
    );
    let actual = elements(&set);
    let expected = ["2x", "Café", "Gold", "Gold Plus"]
        .into_iter()
        .map(value)
        .collect::<Vec<_>>();
    assert_eq!(actual.len(), expected.len());
    for (member, expected) in actual.iter().zip(expected.iter()) {
        assert!(same_value(member, expected));
    }
}

/// A document whose variant type `Shape` holds payload cases (`Circle` over
/// `Integer`, `Square` over the record `Settings`) beside the nullary
/// `Empty`.
fn payload_union_document() -> serde_json::Value {
    let mut shape = fixture::variant_type("Shape", &["Circle", "Empty", "Square"]);
    let payloads = [
        ("Circle", "ix://filament/native/Integer".to_owned()),
        ("Square", fixture::id("Settings")),
    ];
    for (name, payload) in payloads {
        let case = shape["variants"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|case| case["name"] == name)
            .unwrap();
        case["payloadType"] = serde_json::json!(payload);
    }
    let mut phase = fixture::variant_type("Phase", &["Armed", "Idle"]);
    phase["variants"][0]["payloadType"] = serde_json::json!("ix://filament/native/Clock");
    fixture::with_types(vec![shape, phase])
}

/// Payload-bearing selected model unions evaluate the same values from the
/// source package and from the bytes-only carrier.
#[trace("FR-531-AC-8", "FR-360-AC-8")]
#[test]
fn selected_model_union_values_match_source_and_bare_evaluation() {
    use fsl_foundation::QualifiedName;
    use fsl_package::{BarePackage, BareSupply, ReadIdentityRows};
    use fsl_semantics::library::LibraryName;
    let document = payload_union_document();
    let document_bytes = serde_json::to_vec(&document).unwrap();
    let models =
        fsl_model_intake::package_input([document_bytes.as_slice()], &bounds(), &storage())
            .unwrap();
    let functions = "function circle using v(): M::Shape pure { M::Shape::Circle(3) }\n\
        function empty using v(): M::Shape pure { M::Shape::Empty }\n\
        function pass using v(s: M::Shape): M::Shape pure { s }\n\
        function forwarded using v(): M::Shape pure { pass(M::Shape::Circle(4)) }\n\
        function same using v(): Boolean pure { circle() = M::Shape::Circle(3) }\n\
        function other using v(): Boolean pure { circle() = M::Shape::Circle(4) }\n\
        function differs using v(): Boolean pure { circle() = empty() }\n\
        function square using v(s: M::Settings): M::Shape pure { M::Shape::Square(s) }\n\
        function idle using v(): M::Phase pure { M::Phase::Idle }\n\
        function pass_phase using v(p: M::Phase): M::Phase pure { p }\n";
    let package = package_functions(&document, "M", functions);
    let emission = fsl_package::emit(
        &package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("selected unions emit");
    let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let read = fsl_package::read_evaluation_emission(
        &package,
        &emission,
        LibraryName::new("fixture").unwrap(),
        &models,
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("source route admits the same package");
    let identities = fsl_package::identity_rows(
        &emission,
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .unwrap();
    let identity_bytes = identities
        .to_bytes(read.admitted(), &bounds(), &storage())
        .unwrap();
    let identities = ReadIdentityRows::read(
        &identity_bytes,
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .unwrap();
    // Native metadata, not the canonical value, tells a Clock payload from a
    // nullary case: both hold no Exact data, but only `Armed` is a Clock.
    {
        use fsl_package::SelectedModelUnionPayload as Payload;
        let admitted_rows = identities
            .selected(read.admitted(), &witness_bounds, &witness_storage)
            .expect("the union join admits");
        let phase = emission
            .selected_model_union_rows()
            .iter()
            .find(|row| row.cases.iter().any(|case| case.name.as_ref() == "Armed"))
            .expect("the Phase row is emitted");
        let joined = admitted_rows
            .model_union_row(&phase.structural_node)
            .expect("the Phase row survives the join");
        assert_eq!(joined, phase);
        assert_eq!(
            identities.model_unions().len(),
            emission.selected_model_union_rows().len()
        );
        let [armed, idle] = joined.cases.as_slice() else {
            panic!("Phase has two cases")
        };
        assert_eq!((armed.name.as_ref(), armed.rank), ("Armed", 0));
        assert!(
            matches!(&armed.payload, Payload::Clock { payload_type } if payload_type.as_ref() == "ix://filament/native/Clock")
        );
        assert_eq!((idle.name.as_ref(), idle.rank), ("Idle", 1));
        assert!(matches!(idle.payload, Payload::None));
    }
    let equality = fsl_package::equality_witness(
        &emission,
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .unwrap();
    let equality_bytes = equality
        .to_bytes(read.admitted(), &bounds(), &storage())
        .unwrap();
    let equality = fsl_package::ReadEqualityRows::read(
        &equality_bytes,
        read.admitted(),
        &bounds(),
        &storage(),
    )
    .unwrap();
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &witness_bounds,
            &witness_storage,
        )
        .unwrap();
    let tier = evaluate(&package, &[], Vec::new(), &name("M::Tier::Gold"));
    let square_argument = settings_in(&package, "M", tier, 2);
    let armed = phase_case(&package, "Armed");
    for (name, arguments, expected) in [
        ("circle", vec![], None),
        ("empty", vec![], None),
        ("forwarded", vec![], None),
        ("same", vec![], Some(true)),
        ("other", vec![], Some(false)),
        ("differs", vec![], Some(false)),
        ("square", vec![square_argument], None),
        ("idle", vec![], None),
        ("pass_phase", vec![copy(&armed)], None),
    ] {
        let function = QualifiedName::unqualified(name, &bounds(), &storage()).unwrap();
        let call = |route: &dyn CheckedPackageEvaluation| {
            route::with_ctx(|ctx| {
                route.call(
                    &function,
                    arguments.iter().map(copy).collect(),
                    &ObjectEnvironment::default(),
                    ctx,
                )
            })
            .expect("union function evaluates")
        };
        let source = call(&package);
        let bytes = call(&bare);
        let FamilyOutcome::Evaluated(Outcome::Completed(source_value)) = source.outcome else {
            panic!("{name}: source value")
        };
        let FamilyOutcome::Evaluated(Outcome::Completed(bare_value)) = bytes.outcome else {
            panic!("{name}: bare value: {bytes:?}")
        };
        if name == "pass_phase" {
            let Value::Union(armed) = &armed else {
                unreachable!()
            };
            for value in [&source_value, &bare_value] {
                let Value::Union(result) = value else {
                    panic!("a union result")
                };
                assert_eq!(result.member(), armed.member(), "the active Armed member");
                assert!(result.payload().is_empty(), "a Clock holds no Exact data");
            }
        }
        match expected {
            Some(expected) => {
                assert!(
                    matches!(source_value, Value::Boolean(held) if held == expected),
                    "{name}"
                );
                assert!(same_value(&bare_value, &source_value), "{name}");
            }
            None => {
                let (Value::Union(source), Value::Union(bare)) = (&source_value, &bare_value)
                else {
                    panic!("{name} returns a union on both routes")
                };
                assert_eq!(source.member(), bare.member(), "{name}");
                assert_eq!(source.payload().len(), bare.payload().len(), "{name}");
                for (left, right) in source.payload().iter().zip(bare.payload()) {
                    assert!(same_value(left, right), "{name}");
                }
            }
        }
    }
}

/// The active case `case` of the checked `M::Phase` union. A Clock payload is
/// timed-state data, not an Exact payload, so the active `Armed` case holds no
/// data position; the Clock is recorded by the selected union row instead.
fn phase_case(package: &CheckedPackage, case: &str) -> Value {
    use filament_semantic_value::declaration::CompositeShape;
    let types = package.checked().scope().types();
    let declaration = types
        .composites()
        .find(|declared| declared.name() == "M::Phase")
        .expect("Phase is declared");
    let CompositeShape::Union(members) = declaration.shape() else {
        panic!("Phase is a union");
    };
    let member = members
        .iter()
        .find(|member| member.identifier() == case)
        .expect("the case is declared");
    filament_exact::evaluate_union(
        member.positions(),
        member.member().expect("a sealed case").clone(),
        Vec::new(),
        &bounds(),
        &storage(),
    )
    .completed()
    .expect("a Clock case holds no data payload")
}
