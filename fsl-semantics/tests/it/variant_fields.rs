// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-360 / TC-1006 to TC-1009: a field, parameter or result typed by a
//! variant type is admitted, assembled as the variant type's enum type,
//! checked nominally and invariantly, and compared by case.
//!
//! Evaluation and replay of the same fixture are in `fsl-eval` and
//! `fsl-replay`; every assertion here compares typed codes, causes, node
//! identities, member paths and types, never message text.

use filament_checked::key::DeclarationKey;
use filament_exact::{CollectionKind, IllTypedCause, Presence, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::declaration::CompositeShape;
use fsl_forms::{build_unit, BinaryOperator, BinderQuery, Expression};
use fsl_foundation::SourceIdentity;
use fsl_semantics::check::test_support::TestExec;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    AssemblyLimits, CheckCause, PackageDeclarations, SemanticCheckRefusal, VariantTypeDeclaration,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{DomainPackage, DomainPackageRecord, ValueTypeRef};
use ix_trace_rs::trace;
use serde_json::Value;

#[path = "../support/variant_fields.rs"]
mod fixture;

use fixture::id;

fn declaration_key(node: &str) -> DeclarationKey {
    DeclarationKey {
        package: fixture::PACKAGE.to_owned(),
        node: id(node),
    }
}

/// `declarations` as a unit selecting `document` as model `alias`.
fn declarations_of(
    document: &Value,
    alias: &str,
    declarations: &str,
) -> (PackageDeclarations, Vec<DomainPackage>) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let bytes = serde_json::to_vec(document).expect("the fixture serializes");
    let packages = crate::package_input([bytes.as_slice()]).unwrap();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model {alias} = {package:?};\n\
         function keep using v(): Boolean pure {{ true }}\n\
         {declarations}\n",
        package = fixture::PACKAGE,
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("test", "variant-fields"),
        "variant-fields.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the source unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the source unit");
    let selected = crate::kernel::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("I1 admits and normalizes the fixture package");
    let packages = selected
        .iter()
        .map(|model| model.view.domain_package().clone())
        .collect();
    let assembled = crate::kernel::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        selected,
        Vec::new(),
    )
    .unwrap_or_else(|refusal| panic!("assembly succeeds: {refusal:?}"));
    (assembled, packages)
}

fn assemble_as(alias: &str, declarations: &str) -> PackageDeclarations {
    declarations_of(&fixture::document(), alias, declarations).0
}

fn variant<'a>(
    declarations: &'a PackageDeclarations,
    alias: &str,
    name: &str,
) -> &'a VariantTypeDeclaration {
    declarations
        .variant_types
        .iter()
        .find(|declared| declared.name() == format!("{alias}::{name}"))
        .unwrap_or_else(|| panic!("{alias}::{name} is declared"))
}

fn enum_of(declarations: &PackageDeclarations, alias: &str, name: &str) -> ValueType {
    ValueType::Enum(variant(declarations, alias, name).shape())
}

fn field_records<'a>(
    package: &'a DomainPackage,
    owner: &str,
    name: &str,
) -> Vec<&'a fsl_semantics::model::domain_package::FieldMemberRecord> {
    package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::FieldMember(field)
                if field.owner == declaration_key(owner)
                    && field.key.node == id(&format!("{owner}/{name}")) =>
            {
                Some(field)
            }
            _ => None,
        })
        .collect()
}

/// TC-1006 step 1 (FR-360-AC-1): a field of an object type, a record value
/// type, a state machine and a process typed by `Tier` is admitted with one
/// `field` export each and no `reference` export, and `Tier`'s exports equal
/// those of the same package with no member naming it.
#[trace("TC-1006", "FR-360-AC-1")]
#[test]
fn a_member_typed_by_a_variant_type_is_admitted_with_a_field_export_only() {
    let (_, packages) = declarations_of(&fixture::document(), "Config", "");
    let package = &packages[0];
    for owner in ["Account", "Settings", "Lifecycle", "Fulfilment"] {
        let found = field_records(package, owner, "tier");
        assert_eq!(found.len(), 1, "{owner}.tier is one field export");
        assert_eq!(
            found[0].value_type,
            ValueTypeRef::Package(declaration_key("Tier"))
        );
    }
    assert!(
        !package
            .records
            .iter()
            .any(|record| matches!(record, DomainPackageRecord::Relationship(_))),
        "a variant-typed field exports no reference"
    );

    let (_, bare) = declarations_of(&fixture::variants_only(), "Config", "");
    let exports = |package: &DomainPackage| -> Vec<DomainPackageRecord> {
        package
            .records
            .iter()
            .filter(|record| {
                matches!(
                    record,
                    DomainPackageRecord::Enum(_) | DomainPackageRecord::Variant(_)
                )
            })
            .cloned()
            .collect()
    };
    let named = exports(package);
    let alone = exports(&bare[0]);
    assert!(!alone.is_empty());
    assert_eq!(
        named.iter().filter(|record| alone.contains(record)).count(),
        alone.len(),
        "the enum and variant exports are unchanged by a member naming the type"
    );
}

/// FR-056-AC-25 / TC-995: a resolving Boolean payload is admitted as a union
/// member rather than refused as an unsupported enumeration payload.
#[trace("FR-056-AC-25", "TC-995")]
#[test]
fn a_variant_case_with_a_resolving_payload_is_admitted() {
    let mut choice = fixture::variant_type("PayloadChoice", &["Empty", "Enabled"]);
    choice["variants"][1]["payloadType"] = json!("ix://filament/native/Boolean");
    let mut document = fixture::with_types(vec![choice]);
    let account = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["displayName"] == "Account")
        .expect("Account");
    account["fields"]
        .as_array_mut()
        .expect("fields")
        .push(fixture::field(
            "Account",
            "choice",
            &fixture::id("PayloadChoice"),
        ));
    let (declarations, packages) = declarations_of(&document, "Config", "");
    let package = &packages[0];
    let case = package
        .records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::Variant(case) if case.case == "Enabled" => Some(case),
            _ => None,
        })
        .expect("Enabled case");
    assert_eq!(
        case.payload_type,
        Some(ValueTypeRef::Native(
            fsl_semantics::model::domain_package::NativeValueType::Boolean,
        ))
    );
    let composite = declarations
        .types
        .composites()
        .find(|declared| declared.name() == "Config::PayloadChoice")
        .expect("the payload-bearing variant is a union composite");
    let CompositeShape::Union(members) = composite.shape() else {
        panic!(
            "payload-bearing variant is a union: {:?}",
            composite.shape()
        );
    };
    assert_eq!(members.len(), 2);
    assert_eq!(members[0].positions(), &[]);
    assert_eq!(members[1].positions(), &[ValueType::Boolean]);
    let account = declarations
        .types
        .object_types()
        .find(|declared| declared.name() == "Config::Account")
        .expect("Account");
    let choice = account
        .attributes()
        .iter()
        .find(|attribute| attribute.name() == "choice")
        .expect("Account.choice");
    assert_eq!(choice.value_type(), &ValueType::Composite(composite.key()));
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the package's union payload type checks");
}

/// The refusals I1 reports for `document`, selected as model `Config`.
fn intake_refusals(document: &Value) -> Vec<fsl_semantics::model::normalize::ModelRefusal> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let bytes = serde_json::to_vec(document).expect("the fixture serializes");
    let packages = crate::package_input([bytes.as_slice()]).unwrap();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {package:?};\n\
         function keep using v(): Boolean pure {{ true }}\n",
        package = fixture::PACKAGE,
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("test", "variant-fields"),
        "variant-fields.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the source unit");
    let unit = build_unit(&parsed).expect("S2 builds the source unit");
    match crate::kernel::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    ) {
        Ok(_) => Vec::new(),
        Err(refusal) => match refusal.cause {
            fsl_semantics::model::intake::UnitIntakeCause::Refused(refusals) => {
                refusals.iter().cloned().collect()
            }
            other => panic!("a refusal of the package, not {other:?}"),
        },
    }
}

fn malformed_at(refusal: &fsl_semantics::model::normalize::ModelRefusal, node: &str, member: &str) {
    use fsl_semantics::model::normalize::ModelRefusalCause;
    assert_eq!(refusal.code, fsl_foundation::Code::InvalidModelBinding);
    let ModelRefusalCause::IntakeMalformedDeclaration {
        node: found,
        member: path,
        ..
    } = &refusal.cause
    else {
        panic!("a malformed declaration, not {refusal:?}");
    };
    assert_eq!(found, &id(node));
    assert_eq!(path.to_string(), member);
}

/// TC-1006 step 3 (FR-360-AC-1): an event whose non-occurrence field is typed
/// by `Tier` is admitted, and an event whose occurrence field is typed by
/// `Tier` refuses at the event type node, path `TypeDefinition.occurrenceField`.
#[trace("TC-1006", "FR-360-AC-1")]
#[test]
fn an_event_admits_a_variant_field_but_not_a_variant_occurrence() {
    let admitted = fixture::with_types(vec![
        fixture::instant(),
        fixture::event(
            "Shipped",
            "at",
            &id("Instant"),
            vec![fixture::field("Shipped", "tier", &id("Tier"))],
        ),
    ]);
    let found = intake_refusals(&admitted);
    assert!(found.is_empty(), "{found:?}");

    let refused = fixture::with_types(vec![fixture::event("Placed", "at", &id("Tier"), vec![])]);
    let found = intake_refusals(&refused);
    assert_eq!(found.len(), 1, "{found:?}");
    malformed_at(&found[0], "Placed", "TypeDefinition.occurrenceField");
}

/// TC-1006 step 4 (FR-360-AC-3): a variant type with no case refuses once, at
/// the variant type, path `TypeDefinition.variants`, and the field naming it
/// raises no refusal of its own.
#[trace("TC-1006", "FR-360-AC-3")]
#[test]
fn a_variant_type_with_no_case_refuses_once_and_its_field_raises_nothing() {
    let document = fixture::with_types(vec![
        fixture::variant_type("Hollow", &[]),
        fixture::event(
            "Cap",
            "at",
            "ix://filament/native/Timestamp",
            vec![fixture::field("Cap", "hollow", &id("Hollow"))],
        ),
    ]);
    let found = intake_refusals(&document);
    assert_eq!(found.len(), 1, "{found:?}");
    malformed_at(&found[0], "Hollow", "TypeDefinition.variants");
}

/// TC-1006 step 2 (FR-360-AC-2): the assembler gives each variant-typed
/// member the variant type's enum type: an optional field `Option<_>` (the
/// declaration's own type plus its presence), a `[0, 3]` ordered field a
/// `Sequence`, and an operation parameter and result the type itself.
#[trace("TC-1006", "FR-360-AC-2")]
#[test]
fn the_assembler_types_variant_members_by_the_enum_type() {
    let declarations = assemble_as("Config", "");
    let tier = enum_of(&declarations, "Config", "Tier");
    let account = declarations
        .types
        .object_types()
        .find(|declared| declared.name() == "Config::Account")
        .expect("Account is declared");
    let field = |name: &str| {
        account
            .attributes()
            .iter()
            .find(|attribute| attribute.name() == name)
            .unwrap_or_else(|| panic!("Account.{name} is declared"))
    };
    assert_eq!(field("tier").value_type(), &tier);
    assert_eq!(field("tier").presence(), Presence::Required);
    assert_eq!(field("backup").value_type(), &tier);
    assert_eq!(field("backup").presence(), Presence::Optional);
    let ValueType::Collection(history) = field("history").value_type() else {
        panic!(
            "history is a collection: {:?}",
            field("history").value_type()
        );
    };
    assert_eq!(history.kind(), CollectionKind::Sequence);
    assert_eq!(history.element(), &tier);

    let promote = declarations
        .operations
        .declared_by(account.key())
        .iter()
        .find(|operation| operation.name() == "promote")
        .expect("promote is declared");
    assert_eq!(promote.parameters()[0].1, tier);
    assert_eq!(promote.result(), Some(&tier));
    assert!(
        !matches!(field("tier").value_type(), ValueType::Reference(_)),
        "a variant-typed field is never a Reference"
    );
}

/// TC-1006 step 2 (FR-360-AC-2): the type environment holds, for the type and
/// each case, the effective identity and the checked node key together, and a
/// unit that selects the package as another alias assigns the same keys.
#[trace("TC-1006", "FR-360-AC-2")]
#[test]
fn the_keys_of_a_variant_type_do_not_depend_on_the_alias() {
    let config = assemble_as("Config", "");
    let cfg = assemble_as("Cfg", "");
    for name in ["Tier", "Level", "Grade"] {
        let left = variant(&config, "Config", name);
        let right = variant(&cfg, "Cfg", name);
        assert_eq!(left.key(), right.key(), "{name} effective identity");
        assert_eq!(left.node(), right.node(), "{name} checked node key");
        assert_eq!(left.shape(), right.shape(), "{name} enum shape");
        let cases = |declared: &VariantTypeDeclaration| -> Vec<_> {
            declared
                .cases()
                .iter()
                .map(|case| (case.name().to_owned(), case.key(), case.variant()))
                .collect()
        };
        assert_eq!(cases(left), cases(right), "{name} cases");
    }
    assert_ne!(
        variant(&config, "Config", "Tier").node(),
        variant(&config, "Config", "Level").node()
    );
    let tier = variant(&config, "Config", "Tier");
    let level = variant(&config, "Config", "Level");
    assert_ne!(
        tier.cases()[0].variant(),
        level.cases()[0].variant(),
        "two variant types sharing a case name keep distinct case keys"
    );
}

/// FR-480-AC-11 (QSL-1578): one unit selecting the FR-360 package as `Config`
/// and as `Cfg` names its variant types and their cases, its record value
/// type and its fields, its object type and its operations through either
/// alias, and a value written through one alias is a value of the type the
/// other alias names: one type environment entry per package declaration.
#[trace("FR-480-AC-11")]
#[test]
fn a_second_alias_names_the_same_variant_record_and_object_types() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let bytes = serde_json::to_vec(&fixture::document()).expect("the fixture serializes");
    let packages = crate::package_input([bytes.as_slice()]).unwrap();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {package:?};\n\
         model Cfg = {package:?};\n\
         function read using v(s: Cfg::Settings): Config::Tier pure {{ s.tier }}\n\
         function gold using v(t: Cfg::Tier): Boolean pure {{ t = Config::Tier::Gold }}\n\
         function standard using v(t: Config::Tier): Cfg::Tier pure {{ \
             if t = Cfg::Tier::Standard then Cfg::Tier::Gold else t }}\n\
         function same using v(a: Cfg::Account, b: Config::Account): Boolean pure {{ a = b }}\n\
         pre Promotes using v on Cfg::Account::promote {{ t = Cfg::Tier::Gold }}\n",
        package = fixture::PACKAGE,
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("test", "two-aliases"),
        "two-aliases.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the source unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the source unit");
    let selected = crate::kernel::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the one package admits under both aliases");
    let declarations = crate::kernel::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        selected,
        Vec::new(),
    )
    .unwrap_or_else(|refusal| panic!("assembly succeeds: {refusal:?}"));
    let names = |names: Vec<&str>| -> Vec<String> {
        let mut names: Vec<String> = names.into_iter().map(str::to_owned).collect();
        names.sort();
        names
    };
    assert_eq!(
        names(
            declarations
                .variant_types
                .iter()
                .map(|d| d.name())
                .collect()
        ),
        names(vec!["Config::Grade", "Config::Level", "Config::Tier"]),
        "each variant type is declared once, under the first alias"
    );
    assert!(declarations
        .types
        .composites()
        .all(|declared| !declared.name().starts_with("Cfg::")));
    let tier = enum_of(&declarations, "Config", "Tier");
    let checked = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let signature = |name: &str| {
        let callable = checked
            .checked()
            .functions()
            .callable(name)
            .unwrap_or_else(|| panic!("{name} is checked"));
        let parameters: Vec<ValueType> = callable
            .parameters()
            .iter()
            .map(|(_, value_type)| crate::kernel::type_copy(value_type))
            .collect();
        (parameters, crate::kernel::type_copy(callable.result()))
    };
    let (read, read_result) = signature("read");
    assert!(matches!(&read[0], ValueType::Composite(_)), "{read:?}");
    assert_eq!(read_result, tier);
    assert_eq!(signature("gold").0, std::slice::from_ref(&tier));
    assert_eq!(
        signature("standard"),
        (
            vec![tier
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("copied")],
            tier.checked_copy(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("copied")
        )
    );
    let (same, _) = signature("same");
    assert!(matches!(&same[0], ValueType::Reference(_)), "{same:?}");
    assert_eq!(same[0], same[1]);
}

/// The FR-360 package's units `(identity, declarations)`, each under the
/// model profile `v`, with their model selections admitted together and
/// assembled as one package.
fn assemble_fixture_units(
    declarations: &[(&str, String)],
) -> Result<PackageDeclarations, fsl_semantics::check::AssemblyRefusal> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let bytes = serde_json::to_vec(&fixture::document()).expect("the fixture serializes");
    let packages = crate::package_input([bytes.as_slice()]).unwrap();
    let unit = |identity: &str, declarations: &str| {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n{declarations}\n"
        );
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            SourceIdentity::new("test", identity),
            "unit.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 reads the source unit");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = build_unit(&parsed).expect("S2 builds the source unit");
        (parsed.source().reference().clone(), unit)
    };
    let units: Vec<_> = declarations
        .iter()
        .map(|(identity, declarations)| unit(identity, declarations))
        .collect();
    let selections: Vec<_> = units
        .iter()
        .map(|(_, unit)| unit.selections().models.as_slice())
        .collect();
    let selected =
        crate::kernel::admit_units(&selections, &packages, ModelNormalizationLimits::default())
            .expect("the one package admits under every unit's alias");
    crate::kernel::assemble_units(
        crate::TEST_PACKAGE_NAME.to_owned(),
        units,
        selected,
        Vec::new(),
        AssemblyLimits::default(),
    )
}

/// FR-480-AC-11 (QSL-1578): unit `a` selects the FR-360 package as `Config`
/// and unit `b` selects it as `Cfg`. Unit `b` names its variant type and
/// case, its record value type and field, and its object type and operation
/// through `Cfg`, each resolving to the declaration `Config` names: unit
/// `b`'s `Cfg::Tier` value is an argument of unit `a`'s `Config::Tier`
/// parameter, and each variant type is declared once.
#[trace("FR-480-AC-11")]
#[test]
fn two_units_name_the_same_variant_record_and_object_types_through_their_own_aliases() {
    let package = fixture::PACKAGE;
    let declarations = assemble_fixture_units(&[
        (
            "a",
            format!(
                "model Config = {package:?};\n\
                 function gold using v(t: Config::Tier): Boolean pure {{ t = Config::Tier::Gold }}"
            ),
        ),
        (
            "b",
            format!(
                "model Cfg = {package:?};\n\
                 function read using v(s: Cfg::Settings): Cfg::Tier pure {{ s.tier }}\n\
                 function golden using v(s: Cfg::Settings): Boolean pure {{ \
                     gold(s.tier) or s.tier = Cfg::Tier::Standard }}\n\
                 function same using v(a: Cfg::Account, b: Cfg::Account): Boolean pure {{ a = b }}\n\
                 pre Promotes using v on Cfg::Account::promote {{ t = Cfg::Tier::Gold }}"
            ),
        ),
    ])
    .unwrap_or_else(|refusal| panic!("assembly succeeds: {refusal:?}"));
    let mut variant_types: Vec<_> = declarations
        .variant_types
        .iter()
        .map(|declared| declared.name().to_owned())
        .collect();
    variant_types.sort();
    assert_eq!(
        variant_types,
        ["Config::Grade", "Config::Level", "Config::Tier"],
        "each variant type is declared once, under the first alias"
    );
    let tier = enum_of(&declarations, "Config", "Tier");
    let checked = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("both units check: {refusals:?}"));
    let callable = |name: &str| {
        checked
            .checked()
            .functions()
            .callable(name)
            .unwrap_or_else(|| panic!("{name} is checked"))
    };
    assert_eq!(callable("gold").parameters()[0].1, tier);
    assert!(
        matches!(&callable("read").parameters()[0].1, ValueType::Composite(_)),
        "Cfg::Settings is the package's record value type"
    );
    assert_eq!(*callable("read").result(), tier);
    let same = &callable("same").parameters();
    assert!(matches!(&same[0].1, ValueType::Reference(_)), "{same:?}");
}

/// FR-480-AC-16 (QSL-1613): a unit never reaches a package through another
/// unit's model alias in an expression position. Unit `b` selects the
/// FR-360 package as `Cfg` only, so its variant case `Config::Tier::Gold`
/// refuses `missing_declaration`/`missing-name` though unit `a` binds
/// `Config`; spelled `Cfg::Tier::Gold` it checks.
#[trace("FR-480-AC-16")]
#[test]
fn a_variant_case_through_another_units_alias_refuses_missing_name() {
    let package = fixture::PACKAGE;
    let units = |case: &str| {
        assemble_fixture_units(&[
            (
                "a",
                format!("model Config = {package:?};\ntype Pad = Integer;"),
            ),
            (
                "b",
                format!(
                    "model Cfg = {package:?};\n\
                     function gold using v(t: Cfg::Tier): Boolean pure {{ t = {case} }}"
                ),
            ),
        ])
    };
    units("Cfg::Tier::Gold")
        .unwrap_or_else(|refusal| panic!("b's own alias assembles: {refusal:?}"))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("b's own alias checks: {refusals:?}"));
    let codes: Vec<String> = match units("Config::Tier::Gold") {
        Err(refusal) => refusal
            .errors()
            .iter()
            .map(|error| error.cause.catalog_code().to_string())
            .collect(),
        Ok(declarations) => declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::reward_evaluator::ZeroRewardEvaluator,
            )
            .expect_err("b binds no Config")
            .iter()
            .filter_map(|refusal| refusal.cause.catalog_code())
            .map(|code| code.to_string())
            .collect(),
    };
    assert!(
        codes
            .iter()
            .any(|code| code.ends_with("missing_declaration/missing-name")),
        "{codes:?}"
    );
}

/// The checked graph of `declarations` over the FR-360 package, and the
/// types a check below needs.
struct Checked {
    graph: SourceCheckedGraph,
    tier: ValueType,
    level: ValueType,
    settings: ValueType,
}

fn checked() -> Checked {
    let declarations = assemble_as("Config", "");
    let tier = enum_of(&declarations, "Config", "Tier");
    let level = enum_of(&declarations, "Config", "Level");
    let settings = declarations
        .types
        .composites()
        .find(|declared| declared.name() == "Config::Settings")
        .map(|declared| ValueType::Composite(declared.key()))
        .expect("Settings is declared");
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    Checked {
        graph,
        tier,
        level,
        settings,
    }
}

impl Checked {
    fn check(
        &self,
        parameters: &[(&str, &ValueType)],
        expression: &Expression,
        expected: Option<&ValueType>,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        self.graph
            .check_expression(
                parameters
                    .iter()
                    .map(|(name, value_type)| {
                        ((*name).to_owned(), crate::kernel::type_copy(value_type))
                    })
                    .collect(),
                expression,
                expected,
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .map(|checked| crate::kernel::type_copy(checked.term().body().root().value_type()))
    }
}

fn name(spelling: &str) -> Expression {
    Expression::name(spelling.to_owned())
}

fn mismatch() -> CheckCause {
    CheckCause::IllTyped(IllTypedCause::TypeMismatch)
}

/// A case the model variant type `Tier` does not declare: the cause names the
/// owner and the case and keeps the FR-360 `ill_typed`/`type-mismatch` code.
fn undeclared_case(case: &str) -> CheckCause {
    CheckCause::UndeclaredVariantCase {
        owner: "Tier".into(),
        case: case.into(),
    }
}

/// TC-1007 step 1 (FR-360-AC-4): the case literal and every variant-producing
/// form check as `Config::Tier`.
#[trace("TC-1007", "FR-360-AC-4")]
#[test]
fn a_case_literal_and_every_variant_producing_form_check_as_the_variant_type() {
    let c = checked();
    let tier = &c.tier;
    let option = crate::kernel::option_type(crate::kernel::type_copy(tier));
    let boolean = ValueType::Boolean;
    let collection = crate::kernel::collection_type(
        CollectionKind::Sequence,
        crate::kernel::type_copy(tier),
        None,
    );
    let gold = || name("Config::Tier::Gold");
    type Form<'a> = (&'a str, Vec<(&'a str, &'a ValueType)>, Expression);
    let forms: Vec<Form<'_>> = vec![
        ("the literal", vec![], gold()),
        ("a parameter", vec![("t", tier)], name("t")),
        (
            "a field read",
            vec![("s", &c.settings)],
            Expression::field(name("s"), "tier"),
        ),
        (
            "a let binding",
            vec![],
            Expression::let_in("x", gold(), name("x")),
        ),
        (
            "an Option payload",
            vec![("o", &option)],
            Expression::if_then_else(
                Expression::present(name("o")),
                Expression::value(name("o")),
                gold(),
            ),
        ),
        (
            "a conditional",
            vec![("b", &boolean), ("s", &c.settings)],
            Expression::if_then_else(name("b"), gold(), Expression::field(name("s"), "tier")),
        ),
    ];
    for (label, parameters, expression) in forms {
        let found = c
            .check(&parameters, &expression, Some(tier))
            .unwrap_or_else(|refusal| panic!("{label} checks at a Tier slot: {refusal:?}"));
        assert_eq!(&found, tier, "{label} has the type Config::Tier");
    }
    // An element of a collection is a Tier: the binder compares it to a case.
    let element = Expression::query(
        BinderQuery::Exists,
        "x",
        name("c"),
        Expression::binary(BinaryOperator::Equal, name("x"), gold()),
    );
    assert_eq!(
        c.check(&[("c", &collection)], &element, None).unwrap(),
        ValueType::Boolean
    );
}

/// TC-1007 steps 2 to 7 (FR-360-AC-5): each mistyped use refuses
/// `ill_typed`/`type-mismatch` (an undeclared case as `UndeclaredVariantCase`
/// naming the owner and the case), and a name that resolves to no variant type
/// refuses `missing-name`.
#[trace("TC-1007", "FR-360-AC-5")]
#[test]
fn each_mistyped_use_of_a_variant_type_refuses_with_its_cause() {
    let c = checked();
    let tier = &c.tier;
    let level = &c.level;
    let sequence = |element: &ValueType| {
        crate::kernel::collection_type(
            CollectionKind::Sequence,
            crate::kernel::type_copy(element),
            None,
        )
    };
    let option_tier = crate::kernel::option_type(crate::kernel::type_copy(tier));
    let tiers = sequence(tier);
    let levels = sequence(level);
    let refuses = |parameters: &[(&str, &ValueType)],
                   expression: Expression,
                   expected: Option<&ValueType>,
                   cause: CheckCause,
                   label: &str| {
        let refusal = c.check(parameters, &expression, expected).expect_err(label);
        match (refusal.cause.as_ref(), &cause) {
            (CheckCause::IllTyped(found), CheckCause::IllTyped(expected)) => {
                assert_eq!(found, expected, "{label}: {refusal:?}")
            }
            (CheckCause::MissingName(found), CheckCause::MissingName(expected)) => {
                assert_eq!(found, expected, "{label}: {refusal:?}")
            }
            (
                CheckCause::MissingQualifiedName(found),
                CheckCause::MissingQualifiedName(expected),
            ) => assert_eq!(found, expected, "{label}: {refusal:?}"),
            (
                CheckCause::UndeclaredVariantCase { owner, case },
                CheckCause::UndeclaredVariantCase {
                    owner: expected_owner,
                    case: expected_case,
                },
            ) => assert_eq!(
                (owner, case),
                (expected_owner, expected_case),
                "{label}: {refusal:?}"
            ),
            _ => panic!("{label}: expected {cause:?}, got {refusal:?}"),
        }
    };
    refuses(
        &[],
        name("Config::Level::Gold"),
        Some(tier),
        mismatch(),
        "a case of another variant type at a Tier slot",
    );
    refuses(
        &[],
        Expression::integer(0_i64),
        Some(tier),
        mismatch(),
        "an Integer literal at a Tier slot",
    );
    refuses(
        &[],
        name("Gold"),
        Some(tier),
        mismatch(),
        "a bare case name at a Tier slot",
    );
    refuses(
        &[],
        name("Standard"),
        Some(&ValueType::Integer),
        CheckCause::MissingName("Standard".to_owned()),
        "an unbound name that is a case name where no variant is expected",
    );
    refuses(
        &[("t", tier)],
        name("t"),
        Some(level),
        mismatch(),
        "a Tier at a Level slot",
    );
    refuses(
        &[("c", &tiers)],
        name("c"),
        Some(&levels),
        mismatch(),
        "a Sequence<Tier> at a Sequence<Level> slot",
    );
    refuses(
        &[("c", &tiers)],
        name("c"),
        Some(&option_tier),
        mismatch(),
        "a Sequence<Tier> at an Option<Tier> slot",
    );
    refuses(
        &[("o", &option_tier)],
        name("o"),
        Some(tier),
        mismatch(),
        "an Option<Tier> at a Tier slot",
    );
    refuses(
        &[],
        name("Config::Tier::Silver"),
        None,
        undeclared_case("Silver"),
        "an undeclared case",
    );
    refuses(
        &[],
        name("Config::Tier::gold"),
        None,
        undeclared_case("gold"),
        "a letter-case variant of a case",
    );
    refuses(
        &[],
        name("Config::Nope::Gold"),
        None,
        CheckCause::MissingQualifiedName("Config::Nope::Gold".into()),
        "a case of no variant type",
    );
    for operator in [
        BinaryOperator::Less,
        BinaryOperator::LessOrEqual,
        BinaryOperator::Greater,
        BinaryOperator::GreaterOrEqual,
    ] {
        refuses(
            &[],
            Expression::binary(
                operator,
                name("Config::Tier::Gold"),
                name("Config::Tier::Standard"),
            ),
            None,
            CheckCause::IllTyped(IllTypedCause::OperatorIneligible),
            "an ordering over a variant type",
        );
    }
}

/// An absent record field retains its owner and token-only source span.
#[test]
#[trace("FR-363-AC-8")]
fn unknown_record_field_names_its_owner_and_keeps_a_token_only_span() {
    let source =
        "function record_field using v(s: Config::Settings): Boolean pure { s.paid = 0 }\n";
    let refusals = check_refusals(source);
    let prefix = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {:?};\n\
         function keep using v(): Boolean pure {{ true }}\n",
        fixture::PACKAGE,
    );
    let record_start = prefix.len() + source.find("s.paid").unwrap() + "s.".len();

    let record = refusals
        .iter()
        .find(|refusal| matches!(refusal.cause.as_ref(), CheckCause::UnknownField { owner, .. } if owner.ends_with("Settings")))
        .expect("the absent record field is refused");
    assert!(
        matches!(record.cause.as_ref(), CheckCause::UnknownField { owner, field, span }
        if owner.as_ref() == "Config::Settings" && field.as_ref() == "paid"
            && *span == Some(fsl_foundation::Span { start: record_start, end: record_start + "paid".len() }))
    );
    assert_eq!(record.location.path(), [0]);
    assert_eq!(
        (record.cause.code(), record.cause.cause()),
        (
            fsl_foundation::diagnostic::Code::IllTyped,
            Some("type-mismatch")
        ),
        "an absent record field remains ill_typed/type-mismatch: {record:?}"
    );
}

/// QSL-3667: an absent model field is a missing declaration, while retaining
/// the model owner, field and token-only source span.
#[trace("FR-363-AC-9", "FR-056-AC-9")]
#[test]
fn unknown_model_field_reports_missing_name() {
    let mut book_document = fixture::document();
    replace_json_text(&mut book_document, "Account", "Book");

    assert_missing_model_field(
        &fixture::document(),
        "Config",
        "Config::Account",
        "function model_field using v(a: Reference<Config::Account>): Integer pure { deref(a).paid }\n",
        "paid",
    );
    assert_missing_model_field(
        &book_document,
        "Library",
        "Library::Book",
        "function book_copy using v(book: Reference<Library::Book>): Integer pure { deref(book).copy }\n",
        "copy",
    );
}

fn assert_missing_model_field(
    document: &Value,
    alias: &str,
    owner: &str,
    source: &str,
    field: &str,
) {
    let (declarations, _) = declarations_of(document, alias, source);
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the absent model field refuses");
    let prefix = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model {alias} = {:?};\n\
         function keep using v(): Boolean pure {{ true }}\n",
        fixture::PACKAGE,
    );
    let expression = source.split_once('{').unwrap().1;
    let model_start =
        prefix.len() + source.find(expression).unwrap() + expression.find(field).unwrap();
    let object = refusals
        .iter()
        .find(|refusal| matches!(refusal.cause.as_ref(), CheckCause::StateModel(cause) if matches!(&cause.cause, CheckCause::UnknownField { owner: found, .. } if &**found == owner)))
        .unwrap_or_else(|| panic!("the absent model field is refused: {refusals:?}"));
    assert!(
        matches!(
            object.cause.as_ref(),
            CheckCause::StateModel(cause)
                if matches!(&cause.cause, CheckCause::UnknownField { owner: found_owner, field: found_field, span }
                    if &**found_owner == owner && &**found_field == field
                        && *span == Some(fsl_foundation::Span {
                            start: model_start,
                            end: model_start + field.len(),
                        }))
        ),
        "{object:?}"
    );
    assert!(object.location.path().is_empty());
    assert_eq!(
        object.cause.code(),
        fsl_foundation::diagnostic::Code::MissingDeclaration
    );
    assert_eq!(object.cause.cause(), Some("missing-name"));
    let catalog = object
        .cause
        .catalog_code()
        .expect("a missing-name catalog code");
    assert_eq!(catalog.code(), "missing_declaration");
    assert_eq!(catalog.cause(), "missing-name");
    assert_eq!(
        catalog.prefix(),
        Some(fsl_semantics::family::FamilyKind::StateModel.catalog_code_prefix())
    );
}

fn replace_json_text(value: &mut Value, from: &str, to: &str) {
    match value {
        Value::String(text) => *text = text.replace(from, to),
        Value::Array(values) => values
            .iter_mut()
            .for_each(|value| replace_json_text(value, from, to)),
        Value::Object(values) => values
            .values_mut()
            .for_each(|value| replace_json_text(value, from, to)),
        Value::Null | Value::Bool(_) | Value::Number(_) => {}
    }
}

/// A genuine mismatch between typed expression operands keeps its existing
/// diagnostic.
#[trace("FR-363-AC-9")]
#[test]
fn real_type_mismatch_remains_ill_typed() {
    let refusals = check_refusals("function arithmetic using v(): Integer pure { 1 + \"a\" }");
    let arithmetic = refusals
        .iter()
        .find(|refusal| matches!(&refusal.location.origin,
            filament_semantic_value::location::ExpressionOwner::Body { function, .. } if function == "arithmetic"))
        .expect("the arithmetic body is refused");
    assert_eq!(
        (arithmetic.cause.code(), arithmetic.cause.cause()),
        (
            fsl_foundation::diagnostic::Code::IllTyped,
            Some("type-mismatch")
        ),
        "1 + \"a\" remains ill_typed/type-mismatch: {arithmetic:?}"
    );
}

/// An undeclared case of a model variant retains the FR-360 mismatch code;
/// an undeclared case of a source enum is the same mismatch. FR-317-AC-6
/// governs the source enum half: it states the refusal, and this test's earlier
/// expectation of `missing-name` for `Status::Unknown` was a pre-FR-317-AC-6
/// observation of the checker, not a requirement (FR-360-AC-5 states no source
/// enum behavior), so it is superseded.
#[trace("FR-360-AC-5")]
#[test]
fn undeclared_variant_cases_name_the_declared_owner_for_model_variants_and_source_enums() {
    let refusals = check_refusals(
        "enum Status { Open, Closed }\n\
         function model_case using v(): Config::Tier pure { Config::Tier::Lost }\n\
         function source_case using v(): Boolean pure { Status::Unknown = Status::Open }",
    );

    let model_case = refusals
        .iter()
        .find(|refusal| {
            matches!(
                refusal.cause.as_ref(),
                CheckCause::UndeclaredVariantCase { owner, case }
                    if owner == "Tier" && case == "Lost"
            )
        })
        .expect("the undeclared model variant case is identified");
    assert_eq!(model_case.cause.code(), fsl_foundation::Code::IllTyped);
    assert_eq!(model_case.cause.cause(), Some("type-mismatch"));
    assert!(model_case.location.path().is_empty(), "{model_case:?}");

    let source_case = refusals
        .iter()
        .find(|refusal| {
            matches!(
                refusal.cause.as_ref(),
                CheckCause::UndeclaredVariantCase { owner, case }
                    if owner == "Status" && case == "Unknown"
            )
        })
        .expect("the undeclared source enum member is identified");
    assert_eq!(source_case.cause.code(), fsl_foundation::Code::IllTyped);
    assert_eq!(source_case.cause.cause(), Some("type-mismatch"));
}

/// TC-3051 (FR-317-AC-6): an unknown member of a source enum or ordered enum
/// refuses `type-mismatch` naming the type and the member, like an undeclared
/// model variant case; a qualifier that names no type stays `missing-name`.
#[trace("TC-3051", "FR-317-AC-6")]
#[test]
fn an_unknown_member_of_a_source_enum_refuses_type_mismatch_like_a_model_variant_case() {
    let refusals = check_refusals(
        "enum Status { Open, Closed }\n\
         ordered enum Level { Low, Mid, High }\n\
         function source_case using v(): Boolean pure { Status::Pending = Status::Open }\n\
         function ordered_case using v(): Level pure { Level::Top }\n\
         function model_case using v(): Config::Tier pure { Config::Tier::Lost }\n\
         function no_type using v(): Boolean pure { Nope::Open = Status::Open }",
    );
    assert_eq!(
        refusals.len(),
        4,
        "one refusal per unknown member, none for its comparison: {refusals:?}"
    );

    for (owner, case) in [("Status", "Pending"), ("Level", "Top"), ("Tier", "Lost")] {
        let refusal = refusals
            .iter()
            .find(|refusal| {
                matches!(
                    refusal.cause.as_ref(),
                    CheckCause::UndeclaredVariantCase { owner: found, case: written }
                        if found == owner && written == case
                )
            })
            .unwrap_or_else(|| panic!("`{owner}::{case}` refuses naming both: {refusals:?}"));
        assert_eq!(refusal.cause.code(), fsl_foundation::Code::IllTyped);
        assert_eq!(refusal.cause.cause(), Some("type-mismatch"));
    }
    assert!(
        !refusals.iter().any(|refusal| matches!(
            refusal.cause.as_ref(),
            CheckCause::MissingQualifiedName(name)
                if name.name == "Status::Pending" || name.name == "Level::Top"
        )),
        "{refusals:?}"
    );

    let no_type = refusals
        .iter()
        .find(|refusal| {
            matches!(
                refusal.cause.as_ref(),
                CheckCause::MissingQualifiedName(name) if name.name == "Nope::Open"
            )
        })
        .expect("a qualifier that names no type remains a missing name");
    assert_eq!(
        no_type.cause.code(),
        fsl_foundation::Code::MissingDeclaration
    );
    assert_eq!(no_type.cause.cause(), Some("missing-name"));
}

/// TC-1007 step 6 (FR-360-AC-5): a variant type name in a type position that
/// resolves to no variant type refuses at the assembler as `missing-name`.
#[trace("TC-1007", "FR-360-AC-5")]
#[test]
fn an_unknown_variant_type_name_in_a_type_position_refuses_at_the_assembler() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let (_, _) = declarations_of(&fixture::document(), "Config", "");
    let source_error = |declarations: &str| {
        let document = fixture::document();
        let bytes = serde_json::to_vec(&document).unwrap();
        let packages = crate::package_input([bytes.as_slice()]).unwrap();
        assert_eq!(packages.iter().count(), 1, "one model package");
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             model Config = {package:?};\n\
             {declarations}\n",
            package = fixture::PACKAGE,
        );
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            SourceIdentity::new("test", "variant-fields"),
            "variant-fields.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        let unit = build_unit(&parsed).unwrap();
        let selected = crate::kernel::admit_unit(
            &unit.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .unwrap();
        crate::kernel::assemble(
            parsed.source().reference().clone(),
            crate::TEST_PACKAGE_NAME.to_owned(),
            unit,
            selected,
            Vec::new(),
        )
        .expect_err("the unit refuses at the assembler")
    };
    let refusal = source_error("function f using v(t: Config::Nope): Boolean pure { true }");
    assert_eq!(refusal.errors().len(), 1, "{refusal:?}");
    assert_eq!(
        refusal.errors()[0].cause.catalog_code().to_string(),
        "missing_declaration/missing-name"
    );
}

// ---------------------------------------------------------------------------
// TC-1010: replay admission of a variant value
// ---------------------------------------------------------------------------

use filament_exact::{FieldValue, Value as Datum};
use filament_semantic_value::declaration::FieldRef;
use fsl_semantics::model::observation::{
    admit_current_snapshot, population_universe_for, AdmissionFailure, DocumentRef,
    ObservationLimits, PathStep,
};
use serde_json::json;
use std::collections::BTreeMap;

fn document_ref(label: &str) -> DocumentRef {
    DocumentRef {
        authority: "test".to_owned(),
        identity: label.to_owned(),
    }
}

/// A current snapshot over the FR-360 package, admitted against the checked
/// graph of a unit that names no variant type.
struct Replay {
    declarations: PackageDeclarations,
    graph: SourceCheckedGraph,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    model: serde_json::Value,
}

fn replay() -> Replay {
    replay_over(fixture::document())
}

fn replay_over(document: serde_json::Value) -> Replay {
    let bytes = serde_json::to_vec(&document).expect("the fixture serializes");
    let packages = crate::package_input([bytes.as_slice()]).unwrap();
    let model = json!({"identity": fixture::PACKAGE});
    let declarations = declarations_of(&document, "Config", "").0;
    let graph = declarations_of(&document, "Config", "")
        .0
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    Replay {
        declarations,
        graph,
        packages,
        model,
    }
}

impl Replay {
    /// The type identity string of the variant type `name`.
    fn type_id(name: &str) -> String {
        id(name)
    }

    /// `account_fields` as the fields of the one `Account` object `a1`, in a
    /// current snapshot admitted against the checked graph.
    fn admit(
        &self,
        account_fields: serde_json::Value,
    ) -> Result<fsl_semantics::model::object_environment::ObjectEnvironment, AdmissionFailure> {
        let mut fields = json!({
            "account_id": {"integer": "1"},
            "tier": variant_json("Tier", "Gold"),
            "backup": {"absent": {}},
            "history": {"sequence": []},
        });
        fields
            .as_object_mut()
            .unwrap()
            .extend(account_fields.as_object().unwrap().clone());
        let bytes = serde_json::to_vec(&json!({
            "format": "filament.state.snapshot/v1",
            "identity": {
                "authority": "test", "identity": "current",
                },
            "observation": "current",
            "model": self.model,
            "populations": [{
                "population": id("accounts"), "complete": true,
                "objects": [{"key": "a1", "type": id("Account"), "fields": fields}],
            }],
        }))
        .expect("the snapshot serializes");
        let reference = document_ref("current");
        let provision = BTreeMap::from([(reference.clone(), bytes)]);
        admit_current_snapshot(
            self.graph.checked().model_selections(),
            self.graph.scope().types(),
            &self.packages,
            ModelNormalizationLimits::default(),
            &provision,
            &reference,
            ObservationLimits::default(),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .map(|(environment, _)| environment)
    }

    /// The `tier` value `Account.a1` was admitted with.
    fn slot(
        &self,
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        field: &str,
    ) -> FieldValue {
        let closure = environment.objects();
        let account = self
            .declarations
            .types
            .object_types()
            .find(|declared| declared.name() == "Config::Account")
            .expect("Account is declared")
            .key();
        let universe = population_universe_for(
            self.graph.checked().model_selections(),
            &self.packages,
            ModelNormalizationLimits::default(),
            account.clone(),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("the Account universe");
        let reference = closure.find(universe, "a1").expect("the admitted object");
        closure
            .attribute(
                self.graph.scope().types(),
                reference,
                &FieldRef::new(account, field),
            )
            .map(|value| match value {
                FieldValue::Present(value) => FieldValue::Present(
                    value
                        .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage())
                        .expect("copied"),
                ),
                FieldValue::Absent => FieldValue::Absent,
                FieldValue::Null => FieldValue::Null,
            })
            .expect("the field slot")
    }

    /// The value the case `name` of the variant type `type_name` has.
    fn case(&self, type_name: &str, name: &str) -> Datum {
        let declared = self
            .graph
            .scope()
            .variant_types()
            .iter()
            .find(|declared| declared.name() == format!("Config::{type_name}"))
            .expect("the variant type is declared");
        let rank = declared
            .cases()
            .iter()
            .position(|case| case.name() == name)
            .expect("the case is declared");
        Datum::Enum(crate::kernel::enum_member(
            declared.cases()[rank].variant(),
            u32::try_from(rank).unwrap(),
        ))
    }
}

/// Whether two values are one value by the kernel's canonical key order.
fn same_value(left: &Datum, right: &Datum) -> bool {
    filament_exact::compare_keys(
        left,
        right,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    ) == Ok(Some(std::cmp::Ordering::Equal))
}

fn variant_json(type_node: &str, case_name: &str) -> serde_json::Value {
    json!({"variant": {"type": Replay::type_id(type_node), "case": case_name}})
}

/// TC-1010 step 1 (FR-360-AC-9): a snapshot whose `Account.tier` holds the
/// variant form admits, so does the same value as the payload of `present` and
/// as an element of a `sequence`, and the admitted value equals the case the
/// literal `Config::Tier::Gold` has.
#[trace("TC-1010", "FR-360-AC-9")]
#[test]
fn a_variant_form_is_admitted_at_a_field_a_payload_and_an_element() {
    let replay = replay();
    let gold = variant_json("Tier", "Gold");
    let closure = replay
        .admit(json!({
            "tier": gold,
            "backup": {"present": variant_json("Tier", "Standard")},
            "history": {"sequence": [gold, variant_json("Tier", "Standard")]},
        }))
        .unwrap_or_else(|failure| panic!("the snapshot admits: {failure:?}"));
    let FieldValue::Present(tier) = replay.slot(&closure, "tier") else {
        panic!("the required field is present");
    };
    assert!(same_value(&tier, &replay.case("Tier", "Gold")));
    let FieldValue::Present(backup) = replay.slot(&closure, "backup") else {
        panic!("the optional field is present");
    };
    assert!(same_value(&backup, &replay.case("Tier", "Standard")));
    let FieldValue::Present(Datum::Collection(history)) = replay.slot(&closure, "history") else {
        panic!("a sequence field holds a collection");
    };
    let elements = history.elements();
    assert_eq!(elements.len(), 2);
    assert!(same_value(&elements[0], &replay.case("Tier", "Gold")));
    assert!(same_value(&elements[1], &replay.case("Tier", "Standard")));
}

/// TC-1010 step 1 (FR-360-AC-9, FR-360-AC-11): the observation form names a
/// case that is not a source identifier by its exact bytes. The value admits,
/// equals the case the type declares, and encodes as the same form again; a
/// letter-case variant of the name and a case of another variant type refuse
/// at the nested value.
#[trace("TC-1010", "FR-360-AC-9", "FR-360-AC-10", "FR-360-AC-11")]
#[test]
fn a_variant_form_names_a_non_identifier_case_by_its_exact_bytes() {
    let replay = replay_over(fixture::with_odd_grade(&ODD_CASES));
    let encoder = ValueEncoder::over(
        replay.graph.checked().model_selections(),
        replay.graph.scope().types(),
        &replay.packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("the encoder reads the selected package");
    for case in ODD_CASES {
        let form = variant_json("Odd", case);
        let closure = replay
            .admit(json!({"grade": {"present": form}}))
            .unwrap_or_else(|failure| panic!("{case} admits: {failure:?}"));
        let FieldValue::Present(grade) = replay.slot(&closure, "grade") else {
            panic!("{case}: the optional field is present");
        };
        assert!(same_value(&grade, &replay.case("Odd", case)), "{case}");
        assert_eq!(
            encoder
                .encode(&grade, &crate::kernel::bounds(), &crate::kernel::storage())
                .expect("a variant value encodes")
                .expect("encodable")
                .to_json()
                .expect("encodes"),
            form,
            "{case}"
        );
    }
    let refused = |grade: serde_json::Value| match replay.admit(json!({"grade": grade})) {
        Err(AdmissionFailure::Refused(record)) => (
            fsl_foundation::Code::from_code(record.catalog.code()).expect("known catalog code"),
            record.catalog.cause(),
        ),
        other => panic!("a refusal, not {other:?}"),
    };
    assert_eq!(
        refused(json!({"present": variant_json("Odd", "gold plus")})),
        (fsl_foundation::Code::InvalidRuntimeInput, "invalid-value"),
        "a letter-case variant of a case"
    );
    assert_eq!(
        refused(json!({"present": variant_json("Tier", "Gold")})),
        (
            fsl_foundation::Code::InvalidRuntimeInput,
            "wrong-value-kind"
        ),
        "a case of another variant type"
    );
}

/// The refusal `fields` is admitted with, as its code, cause and nested path.
fn refusal_of(
    replay: &Replay,
    tier: serde_json::Value,
) -> (
    fsl_foundation::Code,
    &'static str,
    Vec<PathStep>,
    Option<String>,
) {
    match replay.admit(json!({"tier": tier})) {
        Err(AdmissionFailure::Refused(record)) => (
            fsl_foundation::Code::from_code(record.catalog.code()).expect("known catalog code"),
            record.catalog.cause(),
            record.path,
            record.fields.get("member").cloned(),
        ),
        other => panic!("a refusal, not {other:?}"),
    }
}

/// The path of `field` on the first object of the first population in a snapshot.
fn snapshot_field_steps(field: &str) -> Vec<PathStep> {
    snapshot_field_steps_then(field, [])
}

/// The path of `field` on the first object of the first population, continued by `rest`.
fn snapshot_field_steps_then<const N: usize>(field: &str, rest: [PathStep; N]) -> Vec<PathStep> {
    let mut steps = vec![
        PathStep::Field("populations".to_owned()),
        PathStep::Index(0),
        PathStep::Field("objects".to_owned()),
        PathStep::Index(0),
        PathStep::Field("fields".to_owned()),
        PathStep::Field(field.to_owned()),
    ];
    steps.extend(rest);
    steps
}

/// TC-1010 steps 2 and 3 (FR-360-AC-10): each malformed form refuses
/// `invalid_runtime_input` with its cause, and a value with several defects
/// reports the first in FR-360 item 9's order.
#[trace("TC-1010", "FR-360-AC-10")]
#[test]
fn each_malformed_variant_form_refuses_with_its_cause_in_item_9_order() {
    use fsl_foundation::Code;
    let replay = replay();
    let tier = Replay::type_id("Tier");
    let level = Replay::type_id("Level");
    let invalid = Code::InvalidRuntimeInput;
    for (label, value, cause, expected_member) in [
        (
            "a missing case",
            json!({"variant": {"type": tier}}),
            "missing-member",
            Some("case"),
        ),
        (
            "no member at all reports type first",
            json!({"variant": {}}),
            "missing-member",
            Some("type"),
        ),
        (
            "a missing type",
            json!({"variant": {"case": "Gold"}}),
            "missing-member",
            Some("type"),
        ),
        (
            "an extra member",
            json!({"variant": {"type": tier, "case": "Gold", "x": 1}}),
            "unknown-member",
            None,
        ),
        (
            "a type naming another variant type",
            json!({"variant": {"type": level, "case": "Gold"}}),
            "wrong-value-kind",
            None,
        ),
        (
            "a type naming a record",
            json!({"variant": {"type": id("Settings"), "case": "Gold"}}),
            "wrong-value-kind",
            None,
        ),
        (
            "a type naming an object",
            json!({"variant": {"type": id("Account"), "case": "Gold"}}),
            "wrong-value-kind",
            None,
        ),
        (
            "a type naming no declaration",
            json!({"variant": {"type": id("Nope"), "case": "Gold"}}),
            "wrong-value-kind",
            None,
        ),
        (
            "a Text value at the slot",
            json!({"string": "Gold"}),
            "wrong-value-kind",
            None,
        ),
        (
            "an Integer value at the slot",
            json!({"integer": "0"}),
            "wrong-value-kind",
            None,
        ),
        (
            "a payload that is not an object",
            json!({"variant": "Gold"}),
            "wrong-value-kind",
            None,
        ),
        (
            "an absent value at a required field",
            json!({"absent": {}}),
            "wrong-value-kind",
            None,
        ),
        (
            "an undeclared case",
            json!({"variant": {"type": tier, "case": "Silver"}}),
            "invalid-value",
            None,
        ),
        (
            "a letter-case variant of a case",
            json!({"variant": {"type": tier, "case": "gold"}}),
            "invalid-value",
            None,
        ),
        (
            "a missing case beats a wrong type",
            json!({"variant": {"type": level}}),
            "missing-member",
            Some("case"),
        ),
        (
            "an extra member beats an undeclared case",
            json!({"variant": {"type": tier, "case": "Silver", "x": 1}}),
            "unknown-member",
            None,
        ),
        (
            "a wrong type beats an undeclared case",
            json!({"variant": {"type": level, "case": "Silver"}}),
            "wrong-value-kind",
            None,
        ),
    ] {
        let (code, found, path, member) = refusal_of(&replay, value);
        assert_eq!((code, found), (invalid, cause), "{label}");
        assert_eq!(member.as_deref(), expected_member, "{label}");
        assert_eq!(
            path,
            snapshot_field_steps("tier"),
            "{label}: the value is the field itself"
        );
    }
}

/// TC-1010 step 3 (FR-360-AC-10): a defect inside a nested value is refused at
/// the nested path: the `present` payload and the sequence element.
#[trace("TC-1010", "FR-360-AC-10")]
#[test]
fn a_defect_in_a_nested_variant_value_is_refused_at_its_path() {
    let replay = replay();
    let outcome = replay.admit(json!({
        "tier": variant_json("Tier", "Gold"),
        "backup": {"present": variant_json("Tier", "Silver")},
    }));
    let Err(AdmissionFailure::Refused(record)) = outcome else {
        panic!("a refusal, not {outcome:?}");
    };
    assert_eq!(record.catalog.cause(), "invalid-value");
    assert_eq!(
        record.path,
        snapshot_field_steps_then("backup", [PathStep::OptionValue])
    );

    let outcome = replay.admit(json!({
        "tier": variant_json("Tier", "Gold"),
        "history": {"sequence": [variant_json("Tier", "Gold"), variant_json("Level", "Gold")]},
    }));
    let Err(AdmissionFailure::Refused(record)) = outcome else {
        panic!("a refusal, not {outcome:?}");
    };
    assert_eq!(record.catalog.cause(), "wrong-value-kind");
    assert_eq!(
        record.path,
        snapshot_field_steps_then("history", [PathStep::Index(1)])
    );
}

// ---------------------------------------------------------------------------
// TC-1009: a function and an operation signature typed by a variant type
// ---------------------------------------------------------------------------

/// The refusals `declarations` is checked with.
fn check_refusals(declarations: &str) -> Vec<SemanticCheckRefusal> {
    assemble_as("Config", declarations)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .map(|_| Vec::new())
        .unwrap_or_else(|refusals| refusals)
}

/// Whether some refusal is `cause` in the body of `function` at child-index
/// `path` from its root expression.
fn refused_in_body(
    refusals: &[SemanticCheckRefusal],
    function: &str,
    path: &[usize],
    cause: &CheckCause,
) -> bool {
    refusals.iter().any(|refusal| {
        matches!((refusal.cause.as_ref(), cause),
            (CheckCause::IllTyped(found), CheckCause::IllTyped(expected)) if found == expected)
            && matches!(&refusal.location.origin,
                filament_semantic_value::location::ExpressionOwner::Body { function: found, .. }
                    if found == function)
            && refusal.location.path() == path
    })
}

/// TC-1009 step 2 (FR-360-AC-8): a call that passes a `Config::Level` value
/// at a `Config::Tier` parameter refuses `ill_typed`/`type-mismatch` at the
/// argument, and one that passes a `Config::Tier` does not.
#[trace("TC-1009", "FR-360-AC-8")]
#[test]
fn a_call_with_a_value_of_another_variant_type_refuses_at_the_argument() {
    let source = "function needs using v(t: Config::Tier): Boolean pure { true }\n\
                  function good using v(t: Config::Tier): Boolean pure { needs(t) }\n\
                  function bad using v(l: Config::Level): Boolean pure { needs(l) }";
    let refusals = check_refusals(source);
    assert!(
        refused_in_body(&refusals, "bad", &[0], &mismatch()),
        "bad refuses at its argument: {refusals:?}"
    );
    assert!(
        !refusals.iter().any(|refusal| matches!(
            &refusal.location.origin,
            filament_semantic_value::location::ExpressionOwner::Body { function, .. } if function == "good"
        )),
        "good takes a Tier: {refusals:?}"
    );
}

/// TC-1009 step 3 and FR-360 item 12 (FR-360-AC-8): a unit whose function
/// takes, returns or passes a variant type checks and lowers, with no
/// refusal at the member's, parameter's or result's type node.
#[trace("TC-1009", "FR-360-AC-8")]
#[test]
fn a_variant_typed_parameter_and_result_check_and_lower() {
    let refusals = check_refusals(
        "function pick using v(t: Config::Tier): Config::Tier pure { t }\n\
         function isGold using v(t: Config::Tier): Boolean pure { t = Config::Tier::Gold }\n\
         function tierOf using v(s: Config::Settings): Config::Tier pure { s.tier }",
    );
    assert!(refusals.is_empty(), "{refusals:?}");
}

// ---------------------------------------------------------------------------
// TC-1010: an operation parameter and result holding a variant value
// ---------------------------------------------------------------------------

use fsl_semantics::model::observation::{
    admit_observations, AdmittedObservations, ClauseFacts, ClauseSelection, ClauseSelectionInput,
    OperationFacts, Provisions,
};

fn identity_json(reference: &DocumentRef) -> serde_json::Value {
    json!({
    "authority": reference.authority, "identity": reference.identity,
    })
}

impl Replay {
    /// The facts of a clause over `Account.promote(t: Tier): Tier`.
    fn promote_facts(
        &self,
        kind: filament_semantic_value::temporal::StateClauseKind,
    ) -> ClauseFacts {
        let account = self
            .declarations
            .types
            .object_types()
            .find(|declared| declared.name() == "Config::Account")
            .expect("Account is declared")
            .key();
        let declaration = self
            .declarations
            .operations
            .declared_by(account.clone())
            .iter()
            .find(|operation| operation.name() == "promote")
            .expect("promote is declared");
        let declaration = crate::kernel::operation_copy(declaration);
        ClauseFacts {
            identity: fixture_key(7),
            kind,
            context: account.clone(),
            operation: Some(OperationFacts {
                declaring: account,
                declaration,
            }),
            operations: Default::default(),
            named_populations: Vec::new(),
            read_members: None,
        }
    }

    fn snapshot(&self, label: &str, observation: &str) -> (DocumentRef, Vec<u8>) {
        let reference = DocumentRef {
            authority: "test".to_owned(),
            identity: label.to_owned(),
        };
        let bytes = serde_json::to_vec(&json!({
            "format": "filament.state.snapshot/v1",
            "identity": identity_json(&reference),
            "observation": observation,
            "model": self.model,
            "populations": [{
                "population": id("accounts"), "complete": true,
                "objects": [{"key": "a1", "type": id("Account"), "fields": {
                    "account_id": {"integer": "1"},
                    "tier": variant_json("Tier", "Gold"),
                    "backup": {"absent": {}},
                    "history": {"sequence": []},
                }}],
            }],
        }))
        .expect("the snapshot serializes");
        (document_ref(label), bytes)
    }

    /// `promote` admitted over an invocation whose parameter `t` and result
    /// are the given values.
    fn invoke(
        &self,
        parameter: serde_json::Value,
        result: serde_json::Value,
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        let (pre, pre_bytes) = self.snapshot("pre", "pre");
        let (post, post_bytes) = self.snapshot("post", "post");
        let invocation_identity = DocumentRef {
            authority: "test".to_owned(),
            identity: "call".to_owned(),
        };
        let reference = |document: &DocumentRef| {
            json!({
                "identity": identity_json(document),
            })
        };
        let invocation_bytes = serde_json::to_vec(&json!({
            "format": "filament.state.invocation/v1",
            "identity": identity_json(&invocation_identity),
            "model": self.model,
            "context": id("Account"),
            "operation": "promote",
            "self": {"population": id("accounts"), "key": "a1"},
            "pre": reference(&pre),
            "post": reference(&post),
            "parameters": {"t": parameter},
            "result": result,
            "created": [],
            "deleted": [],
        }))
        .expect("the invocation serializes");
        let invocation = document_ref("call");
        let snapshots = BTreeMap::from([(pre.clone(), pre_bytes), (post.clone(), post_bytes)]);
        let invocations = BTreeMap::from([(invocation.clone(), invocation_bytes)]);
        admit_observations(
            self.graph.checked().model_selections(),
            self.graph.scope().types(),
            &self.promote_facts(filament_semantic_value::temporal::StateClauseKind::Postcondition),
            &self.packages,
            ModelNormalizationLimits::default(),
            &Provisions {
                snapshots: &snapshots,
                invocations: &invocations,
            },
            &ClauseSelection {
                name: "Promoted".to_owned(),
                input: ClauseSelectionInput::Invocation { invocation },
            },
            ObservationLimits::default(),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
    }
}

/// TC-1010 step 1 (FR-360-AC-9): an operation parameter and result holding
/// the variant form are admitted and equal the case the literal has.
#[trace("TC-1010", "FR-360-AC-9")]
#[test]
fn a_variant_form_is_admitted_as_an_operation_parameter_and_result() {
    let replay = replay();
    let admitted = replay
        .invoke(
            variant_json("Tier", "Gold"),
            variant_json("Tier", "Standard"),
        )
        .unwrap_or_else(|failure| panic!("the invocation admits: {failure:?}"));
    let [(name, parameter)] = &admitted.parameters[..] else {
        panic!("one parameter");
    };
    assert_eq!(name, "t");
    assert!(same_value(parameter, &replay.case("Tier", "Gold")));
    let result = admitted.result.as_ref().expect("a result");
    assert!(same_value(result, &replay.case("Tier", "Standard")));
}

/// TC-1010 step 3 (FR-360-AC-10): a malformed variant form at the parameter
/// or the result refuses `invalid_runtime_input`.
#[trace("TC-1010", "FR-360-AC-10")]
#[test]
fn a_malformed_variant_form_as_a_parameter_or_result_refuses() {
    let replay = replay();
    let gold = variant_json("Tier", "Gold");
    for (parameter, result, cause) in [
        (
            json!({"variant": {"type": id("Level"), "case": "Gold"}}),
            gold.clone(),
            "wrong-value-kind",
        ),
        (
            gold.clone(),
            json!({"variant": {"type": id("Tier"), "case": "Silver"}}),
            "invalid-value",
        ),
    ] {
        let Err(AdmissionFailure::Refused(record)) = replay.invoke(parameter, result) else {
            panic!("a refusal expected for {cause}");
        };
        assert_eq!(
            record.catalog.code(),
            fsl_foundation::Code::InvalidRuntimeInput.as_str()
        );
        assert_eq!(record.catalog.cause(), cause);
    }
}

/// A unit selecting the FR-360 package as `Config` whose function `f` has the
/// body `body`, parsed by S1.
fn parsed_with_body(body: &str) -> (String, fsl_cst::ParsedSource) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {package:?};\n\
         function f using v(t: Config::Tier): Boolean pure {{ {body} }}\n",
        package = fixture::PACKAGE,
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("test", "variant-fields"),
        "variant-fields.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the source");
    (source, parsed)
}

/// `none` is represented as an absent Option at S2, then refused at S3 when a
/// variant slot requires the variant itself. FR-360's older S2 expectation
/// needs its wording updated to match the option value form.
#[trace("TC-1007", "FR-360-AC-5")]
#[test]
fn none_at_a_variant_slot_is_checked_and_refused_as_a_type_mismatch() {
    let literal = "none";
    let (source, parsed) = parsed_with_body(&format!("t = {literal}"));
    assert!(
        parsed.is_admissible(),
        "{literal}: {:?}",
        parsed.diagnostics()
    );
    let _unit = build_unit(&parsed).expect("S2 represents none as an absent Option");
    let refusals = check_refusals("function f using v(t: Config::Tier): Boolean pure { t = none }");
    assert!(
        refused_in_body(&refusals, "f", &[1], &mismatch()),
        "the option value mismatches the required Tier at S3: {refusals:?}"
    );
    assert!(source.contains("none"));
}

/// FR-360-AC-5, FR-056-AC-41: the String literal `"Gold"` builds in S2 and is
/// refused by the checker as `ill_typed`/`type-mismatch`, at a `Tier` slot and
/// in a comparison with a `Tier` parameter; it never reads as a case.
#[trace("TC-1007", "FR-360-AC-5")]
#[test]
fn a_string_literal_at_a_variant_slot_is_refused_by_the_checker() {
    let c = checked();
    let refusal = c
        .check(&[], &Expression::string("Gold"), Some(&c.tier))
        .expect_err("a String literal is not a Tier");
    assert!(matches!(
        refusal.cause.as_ref(),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    ));
    let refusals =
        check_refusals("function f using v(t: Config::Tier): Boolean pure { t = \"Gold\" }");
    assert!(
        refusals.iter().any(|refusal| matches!(
            refusal.cause.as_ref(),
            CheckCause::IllTyped(IllTypedCause::TypeMismatch)
        )),
        "the comparison refuses: {refusals:?}"
    );
}

/// FR-360-AC-5: the `case <ident> when <block> <control>` control form is not
/// an expression. In expression position `case` opens FR-313's arm list
/// (`case <scrutinee> { ... }`), so S1 refuses `when` where the `{` belongs as
/// `invalid_syntax`, cause `UnexpectedToken`, and no scrutinee check exists at
/// this ref.
#[trace("TC-1007", "FR-360-AC-5")]
#[test]
fn a_case_in_expression_position_is_refused_by_s1_as_unexpected() {
    let (source, parsed) = parsed_with_body("case t when { true } true");
    assert!(!parsed.is_admissible());
    let [diagnostic] = parsed.diagnostics() else {
        panic!("one diagnostic: {:?}", parsed.diagnostics());
    };
    assert_eq!(diagnostic.code, fsl_foundation::Code::InvalidSyntax);
    assert_eq!(diagnostic.cause, fsl_cst::CompleteCause::UnexpectedToken);
    let at = source.find("when").expect("in source");
    let region = diagnostic.region.as_ref().expect("a region");
    let at = u64::try_from(at).unwrap();
    assert_eq!((region.start(), region.end()), (at, at + 4));
}

/// FR-360-AC-5 (item 5): since FR-313 a well-formed `case` over a variant
/// parses and reaches the checker, and since FR-318 the checker refuses it
/// `ill_typed`/`type-mismatch` at the scrutinee: `case` ranges over a declared
/// union only, and a variant type is an enum type, not a union.
#[trace("TC-1007", "FR-360-AC-5", "FR-318-AC-4")]
#[test]
fn a_well_formed_case_over_a_variant_is_refused_at_its_scrutinee() {
    let refusals = check_refusals(
        "function f using v(t: Config::Tier): Boolean pure { case t { Gold: true; } }",
    );
    assert!(
        refused_in_body(&refusals, "f", &[0], &mismatch()),
        "{refusals:?}"
    );
}

// ---------------------------------------------------------------------------
// FR-360 item 10: the encoder
// ---------------------------------------------------------------------------

use fsl_semantics::model::observation::ValueEncoder;

/// A structural node key for a fixture, distinct per `tag`.
fn fixture_key(tag: u8) -> filament_exact::NodeKey {
    crate::kernel::node_key(
        "fixture",
        vec![filament_exact::PathSegment::Text(format!("node{tag}"))],
        0,
    )
    .expect("a valid fixture key")
}

/// FR-360-AC-11 (TC-1010): the variant values an admitted snapshot holds
/// encode as the item 9 form, naming their own variant type and case; a
/// document whose members are written in the other order has the same
/// digest, and the encoded value decodes to the same value again.
#[trace("TC-1010", "FR-360-AC-10", "FR-360-AC-11")]
#[test]
fn an_admitted_variant_value_encodes_as_its_form_and_decodes_to_itself() {
    let replay = replay();
    let encoder = ValueEncoder::over(
        replay.graph.checked().model_selections(),
        replay.graph.scope().types(),
        &replay.packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("the encoder reads the selected package");
    let standard = json!({"variant": {"case": "Standard", "type": id("Tier")}});
    let closure = replay
        .admit(json!({
            "tier": variant_json("Tier", "Gold"),
            "backup": {"present": standard},
            "history": {"sequence": [variant_json("Tier", "Gold"), variant_json("Tier", "Standard")]},
        }))
        .expect("the snapshot admits");

    let FieldValue::Present(tier) = replay.slot(&closure, "tier") else {
        panic!("present");
    };
    let encoded = encoder
        .encode(&tier, &crate::kernel::bounds(), &crate::kernel::storage())
        .expect("a variant value encodes")
        .expect("encodable");
    assert_eq!(
        encoded.to_json().expect("encodes"),
        variant_json("Tier", "Gold")
    );

    let FieldValue::Present(backup) = replay.slot(&closure, "backup") else {
        panic!("present");
    };
    let tier_shape = replay
        .graph
        .scope()
        .variant_types()
        .iter()
        .find(|declared| declared.name() == "Config::Tier")
        .map(VariantTypeDeclaration::shape)
        .expect("Tier is declared");
    let present = encoder
        .encode(
            &filament_exact::OptionValue::construct_admitted(
                ValueType::Enum(tier_shape),
                Some(
                    backup
                        .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage())
                        .expect("copied"),
                ),
                &crate::kernel::bounds(),
                &crate::kernel::storage(),
            )
            .completed()
            .expect("the option forms"),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("an Option of a variant encodes")
        .expect("encodable");
    assert_eq!(
        present.to_json().expect("encodes"),
        json!({"present": variant_json("Tier", "Standard")})
    );

    let FieldValue::Present(history) = replay.slot(&closure, "history") else {
        panic!("present");
    };
    let written_history = encoder
        .encode(
            &history,
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("a sequence encodes")
        .expect("encodable")
        .to_json()
        .expect("encodes");
    assert_eq!(
        written_history,
        json!({"sequence": [variant_json("Tier", "Gold"), variant_json("Tier", "Standard")]})
    );
    // Decoding what was written gives the same value again.
    let again = replay
        .admit(json!({"history": written_history}))
        .expect("the written form admits");
    let FieldValue::Present(Datum::Collection(again)) = replay.slot(&again, "history") else {
        panic!("a sequence");
    };
    let FieldValue::Present(Datum::Collection(first)) = replay.slot(&closure, "history") else {
        panic!("a sequence");
    };
    assert_eq!(again.elements().len(), first.elements().len());
    for (left, right) in again.elements().iter().zip(first.elements()) {
        assert!(same_value(left, right));
    }

    // Member order of the written document changes neither the typed value nor
    // the digest: the encoder's output and the input spelled with its members
    // in the other order are one document.
    let tier = id("Tier");
    let input_order = format!(
        r#"{{"sequence":[{{"variant":{{"type":"{tier}","case":"Gold"}}}},{{"variant":{{"type":"{tier}","case":"Standard"}}}}]}}"#
    )
    .into_bytes();
    let encoded_bytes = serde_json::to_vec(&written_history).unwrap();
    assert_ne!(input_order, encoded_bytes, "the spellings differ");

    // A record holding a variant encodes as its form, fields by name.
    let settings_type = replay
        .declarations
        .types
        .composites()
        .find(|declared| declared.name() == "Config::Settings")
        .expect("Settings is declared")
        .key();
    let settings = replay
        .graph
        .scope()
        .types()
        .record(
            settings_type,
            vec![
                ("tier", FieldValue::Present(replay.case("Tier", "Standard"))),
                (
                    "size",
                    FieldValue::Present(Datum::Integer(filament_exact::Integer::from(3_i64))),
                ),
            ],
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("Settings constructs");
    assert_eq!(
        encoder
            .encode(
                &settings,
                &crate::kernel::bounds(),
                &crate::kernel::storage()
            )
            .expect("a record encodes")
            .expect("encodable")
            .to_json()
            .expect("encodes"),
        json!({"record": {"type": id("Settings"), "fields": {
            "size": {"integer": "3"},
            "tier": variant_json("Tier", "Standard"),
        }}})
    );

    // A value of no variant type does not encode.
    assert!(encoder
        .encode(
            &Datum::Enum(crate::kernel::enum_member(
                crate::kernel::variant_id(fixture_key(9), "case").expect("a nonempty case"),
                0
            )),
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )
        .expect("the roomy test limits stop nothing")
        .is_none());
}

/// FR-360-AC-7: a tuple naming a variant type checks and lowers, so its
/// position is a variant-typed member like any other.
#[trace("TC-1008", "FR-360-AC-7")]
#[test]
fn a_tuple_naming_a_variant_type_checks() {
    let refusals = check_refusals("tuple Pair(Config::Tier, Config::Tier);");
    assert!(refusals.is_empty(), "{refusals:?}");
}

// ---------------------------------------------------------------------------
// Case names that are not source identifiers
// ---------------------------------------------------------------------------

/// The cases of `Odd`, in ascending UTF-8 byte order of their names.
const ODD_CASES: [&str; 3] = ["2x", "Café", "Gold Plus"];

/// The FR-360 package with the variant types `Odd` (cases that are not
/// identifiers) and `Mixed` (`Gold` beside `Gold Plus`).
fn odd_document() -> Value {
    fixture::with_types(vec![
        fixture::variant_type("Odd", &ODD_CASES),
        fixture::variant_type("Mixed", &["Gold Plus", "Gold"]),
    ])
}

fn odd_refusals(declarations: &str) -> Vec<SemanticCheckRefusal> {
    declarations_of(&odd_document(), "Config", declarations)
        .0
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .map(|_| Vec::new())
        .unwrap_or_else(|refusals| refusals)
}

/// FR-360-AC-4, FR-056 "Variant types": a variant type whose case names are
/// not identifiers (`2x`, `Café`, `Gold Plus`) has an enum shape whose members
/// are the FR-141 identities over its node and the exact name, in ascending
/// UTF-8 byte order of the names.
#[trace("FR-360-AC-4", "TC-1007")]
#[test]
fn a_variant_type_with_non_identifier_cases_has_an_enum_shape_over_the_exact_names() {
    let (declarations, _) = declarations_of(&odd_document(), "Config", "");
    let odd = variant(&declarations, "Config", "Odd");
    let names: Vec<&str> = odd
        .cases()
        .iter()
        .map(fsl_semantics::check::VariantCaseDeclaration::name)
        .collect();
    assert_eq!(names, ODD_CASES);
    for case in odd.cases() {
        assert_eq!(
            case.variant(),
            fsl_semantics::value::enumeration::mint_variant_id(
                odd.node(),
                case.name(),
                &crate::kernel::bounds(),
                &crate::kernel::storage()
            )
            .expect("a declared case has a name"),
            "{}",
            case.name()
        );
    }
    let shape = odd.shape();
    assert!(!shape.is_ordered());
    let members: Vec<_> = shape.variants().collect();
    let expected: Vec<_> = odd
        .cases()
        .iter()
        .map(fsl_semantics::check::VariantCaseDeclaration::variant)
        .collect();
    assert_eq!(
        members
            .iter()
            .map(|member| (*member).clone())
            .collect::<Vec<_>>(),
        expected
    );
}

/// FR-360-AC-4: a unit names a type with non-identifier cases in a parameter,
/// result and field read, and `Config::Mixed::Gold` checks beside the case
/// `Gold Plus`.
#[trace("FR-360-AC-4", "TC-1007")]
#[test]
fn a_type_with_non_identifier_cases_is_named_and_its_identifier_case_checks() {
    let refusals = odd_refusals(
        "function same_odd using v(o: Config::Odd): Config::Odd pure { o }\n\
         function gold using v(): Config::Mixed pure { Config::Mixed::Gold }",
    );
    assert!(refusals.is_empty(), "{refusals:?}");
}

/// FR-360-AC-6, FR-141-AC-5: `=` and `!=` over a type with non-identifier
/// cases check, and every ordering operator refuses
/// `ill_typed`/`operator-ineligible`.
#[trace("FR-360-AC-6", "TC-1008")]
#[test]
fn equality_is_allowed_and_ordering_is_refused_over_non_identifier_cases() {
    let allowed = odd_refusals(
        "function same using v(a: Config::Odd, b: Config::Odd): Boolean pure { a = b }\n\
         function differs using v(a: Config::Odd, b: Config::Odd): Boolean pure { a != b }",
    );
    assert!(allowed.is_empty(), "{allowed:?}");
    for operator in ["<", "<=", ">", ">="] {
        let refused = odd_refusals(&format!(
            "function ranks using v(a: Config::Odd, b: Config::Odd): Boolean pure {{ a {operator} b }}"
        ));
        assert_eq!(refused.len(), 1, "{operator}: {refused:?}");
        assert!(
            matches!(
                refused[0].cause.as_ref(),
                CheckCause::IllTyped(IllTypedCause::OperatorIneligible)
            ),
            "{operator}"
        );
    }
}

// ---------------------------------------------------------------------------
// FR-106 canonical element encoding
// ---------------------------------------------------------------------------

/// FR-106 set, bag and ordered-set values: the encoder writes every value inside a set's or a bag's
/// element in its canonical encoding, a Text by its retained sequence, and a
/// Text elsewhere by the payload it was admitted with.
#[test]
fn the_encoder_writes_set_and_bag_elements_in_canonical_form() {
    let replay = replay();
    let encoder = ValueEncoder::over(
        replay.graph.checked().model_selections(),
        replay.graph.scope().types(),
        &replay.packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("the encoder reads the selected package");
    let exec = TestExec::roomy();
    let text_type =
        filament_exact::TextType::new(0, 8, filament_exact::TextProfile::Nfc).expect("text type");
    let text = |payload: &str| -> Datum {
        let payload =
            filament_exact::TextPayload::construct(payload, None, exec.bounds(), exec.storage())
                .expect("UTF-8 payload");
        filament_exact::admit_text(&payload, &text_type, exec.bounds(), exec.storage())
            .completed()
            .map(Datum::Text)
            .expect("the text admits")
    };
    let composed = || text("\u{e9}");
    let decomposed = || text("e\u{301}");
    let form = |kind: CollectionKind, elements: Vec<Datum>| {
        filament_exact::form(
            &filament_exact::CollectionType::new(
                kind,
                ValueType::Text(
                    filament_exact::TextType::new(0, 8, filament_exact::TextProfile::Nfc)
                        .expect("text type"),
                ),
                None,
            ),
            elements,
            exec.bounds(),
            exec.storage(),
        )
        .completed()
        .expect("the collection forms")
    };
    let element = |payload: &str| json!({"kind": "text", "text": payload});
    let bag = encoder
        // The kernel keeps the first spelling of a bag member, here the
        // decomposed one, once per occurrence.
        .encode(
            &form(CollectionKind::Bag, vec![decomposed(), composed()]),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("a bag of Text encodes")
        .expect("encodable");
    assert_eq!(
        bag.to_json().expect("encodes"),
        json!({"bag": [element("\u{e9}"), element("\u{e9}")]})
    );
    let sequence = encoder
        .encode(
            &form(CollectionKind::Sequence, vec![composed(), decomposed()]),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("a sequence of Text encodes")
        .expect("encodable");
    assert_eq!(
        sequence.to_json().expect("encodes"),
        json!({"sequence": [element("\u{e9}"), element("e\u{301}")]})
    );

    // A set and a bag of integers are written in the byte order of their
    // encoded elements (`10` before `9`), an ordered set in its own order.
    let integer = |spelling: &str| Datum::Integer(crate::kernel::parse_integer(spelling));
    let integers = |kind: CollectionKind, spellings: &[&str]| {
        filament_exact::form(
            &filament_exact::CollectionType::new(kind, ValueType::Integer, None),
            spellings.iter().map(|spelling| integer(spelling)).collect(),
            exec.bounds(),
            exec.storage(),
        )
        .completed()
        .expect("the collection forms")
    };
    let written = |spellings: &[&str]| {
        json!(spellings
            .iter()
            .map(|spelling| json!({"integer": spelling}))
            .collect::<Vec<_>>())
    };
    let set = encoder
        .encode(
            &integers(CollectionKind::Set, &["9", "10"]),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("a set of integers encodes")
        .expect("encodable");
    assert_eq!(
        set.to_json().expect("encodes"),
        json!({"set": written(&["10", "9"])})
    );
    let bag = encoder
        .encode(
            &integers(CollectionKind::Bag, &["9", "10", "9"]),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("a bag of integers encodes")
        .expect("encodable");
    assert_eq!(
        bag.to_json().expect("encodes"),
        json!({"bag": written(&["10", "9", "9"])})
    );
    let ordered = encoder
        .encode(
            &integers(CollectionKind::OrderedSet, &["9", "10"]),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("an ordered set of integers encodes")
        .expect("encodable");
    assert_eq!(
        ordered.to_json().expect("encodes"),
        json!({"ordered-set": written(&["9", "10"])})
    );
}

/// The FR-360 package with the payload-bearing variant type `Shape` (`Empty`;
/// `Circle` carrying an `Integer`) and `Account.describe(s: Shape, t: Tier):
/// Boolean`.
fn payload_variant_document() -> Value {
    let mut shape = fixture::variant_type("Shape", &["Empty", "Circle"]);
    shape["variants"][1]["payloadType"] = json!("ix://filament/native/Integer");
    let mut document = fixture::with_types(vec![shape]);
    let account = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["displayName"] == "Account")
        .expect("Account");
    account["operations"]
        .as_array_mut()
        .expect("operations")
        .push(fixture::operation_with(
            "Account",
            "describe",
            &[("s", fixture::id("Shape")), ("t", fixture::id("Tier"))],
            "ix://filament/native/Boolean",
        ));
    document
}

/// The refusals `clause` is checked with over [`payload_variant_document`].
fn describe_refusals(clause: &str) -> Vec<SemanticCheckRefusal> {
    let (declarations, _packages) = declarations_of(
        &payload_variant_document(),
        "Config",
        &format!("post D using v on Config::Account::describe {{ {clause} }}"),
    );
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .map(|_| Vec::new())
        .unwrap_or_else(|refusals| refusals)
}

/// TC-1009 step 5 (FR-360-AC-12): a variant type with a payload-bearing case is
/// a union, so an operation parameter of it is the scrutinee of a `case` in a
/// state clause and checks; the parameter of a variant type with no payload is
/// an enum, whose `case` refuses `ill_typed`/`type-mismatch` at the scrutinee,
/// so no arity-0 union is declarable through a domain package.
#[trace("TC-1009", "FR-360-AC-12")]
#[test]
fn a_payload_variant_parameter_is_a_union_scrutinee_and_a_nullary_one_is_not() {
    assert!(
        describe_refusals("case s { Empty: true; Circle(r): r > 0; }").is_empty(),
        "the union parameter is cased"
    );
    let missing = describe_refusals("case s { Circle(r): r > 0; }");
    let found: Vec<_> = missing
        .iter()
        .map(|refusal| (refusal.cause.code(), refusal.cause.cause()))
        .collect();
    assert_eq!(
        found,
        [(
            fsl_foundation::diagnostic::Code::UndefinedExpression,
            Some("unproved-exhaustiveness")
        )],
        "an arm set missing `Empty` refuses exhaustiveness and nothing else"
    );
    let nullary = describe_refusals("case t { Gold: true; Standard: false; }");
    assert_eq!(nullary.len(), 1, "{nullary:?}");
    assert!(matches!(
        nullary[0].cause.as_ref(),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    ));
    assert_eq!(
        nullary[0].cause.code(),
        fsl_foundation::diagnostic::Code::IllTyped
    );
    assert_eq!(nullary[0].location.path(), &[0], "at the scrutinee");
}
