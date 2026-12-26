// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-360-AC-11 (TC-1010): a replay argument holding a variant value is
//! decoded by the checked node key of its variant type and the case name,
//! admitted at a slot of exactly that type, and encoded again as the enum
//! shape of FR-070 with the same type and case. Two units that select the
//! package under different aliases assign equal keys of both kinds.

use filament_exact::{EnumMember, Value, ValueType};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_package::CheckedPackage;
use ix_trace_rs::trace;

use super::{default_run, refused_parameter, WitnessValue};
use crate::execute::argument::convert_arguments;

#[path = "../../../../fsl-semantics/tests/support/variant_fields.rs"]
mod fixture;

/// The FR-360 package linked as model `alias`.
fn package_as(alias: &str) -> CheckedPackage {
    package_over(&fixture::document(), alias)
}

/// `document` linked as model `alias`.
fn package_over(document: &serde_json::Value, alias: &str) -> CheckedPackage {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let bytes = serde_json::to_vec(document).expect("the fixture serializes");
    let packages =
        fsl_model_intake::package_input([bytes.as_slice()], &bounds, exec.storage().budget())
            .unwrap();
    assert_eq!(packages.iter().count(), 1, "one model package");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model {alias} = {package:?};\n\
         function keep using v(): Boolean pure {{ true }}\n",
        package = fixture::PACKAGE,
    );
    let parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser_context,
        fsl_foundation::SourceIdentity::new("test", "variant-fields"),
        "variant-fields.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the source unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the source unit");
    let selected = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        exec.storage().budget(),
    )
    .expect("I1 admits the fixture package");
    let declarations = fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        selected,
        Vec::new(),
        &bounds,
        exec.storage().budget(),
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

fn declared<'a>(
    package: &'a CheckedPackage,
    alias: &str,
    name: &str,
) -> &'a fsl_semantics::check::VariantTypeDeclaration {
    let wanted = format!("{alias}::{name}");
    package
        .checker_record()
        .scope()
        .variant_types()
        .iter()
        .find(|declared| declared.name() == wanted)
        .unwrap_or_else(|| panic!("{wanted} is declared"))
}

fn witness(declaration: &fsl_semantics::check::VariantTypeDeclaration, case: &str) -> WitnessValue {
    WitnessValue::Enum {
        declaration: declaration.node().clone(),
        member: case.to_owned(),
    }
}

/// The one argument `value` converted at the parameter type `declared`.
fn converted(
    package: &CheckedPackage,
    value: WitnessValue,
    slot: ValueType,
) -> Result<Value, usize> {
    match convert_arguments(
        package,
        &[slot],
        &[value],
        &mut default_run(),
        &crate::execute::argument::ReferenceModel::unselected(),
    ) {
        Ok(mut converted) => Ok(converted.values.remove(0)),
        Err(stopped) => Err(refused_parameter(&stopped)
            .unwrap_or_else(|| panic!("a wrong-value-kind refusal, not {stopped:?}"))),
    }
}

/// Whether two values are one value by the kernel's canonical key order.
fn same_value(left: &Value, right: &Value) -> bool {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    filament_exact::compare_keys(left, right, &bounds, exec.storage().budget())
        .is_ok_and(|order| order == Some(std::cmp::Ordering::Equal))
}

fn slot_of(declaration: &fsl_semantics::check::VariantTypeDeclaration) -> ValueType {
    ValueType::Enum(declaration.shape())
}

fn member_of(declaration: &fsl_semantics::check::VariantTypeDeclaration, case: &str) -> Value {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let rank = declaration
        .cases()
        .iter()
        .position(|candidate| candidate.name() == case)
        .expect("the case is declared");
    Value::Enum(
        EnumMember::construct(
            declaration.cases()[rank].variant(),
            u32::try_from(rank).unwrap(),
            &bounds,
            exec.storage().budget(),
        )
        .unwrap(),
    )
}

/// A witness enum value naming the variant type's checked node and a declared
/// case is admitted at a slot of that type and equals the case the unit's
/// literal has; another variant type's node, an undeclared case and a
/// letter-case variant of a case refuse `WrongValueKind` naming the
/// parameter.
#[trace("FR-360-AC-11", "TC-1010")]
#[test]
fn a_witness_enum_is_admitted_by_its_type_node_and_case_name() {
    let package = package_as("Config");
    let tier = declared(&package, "Config", "Tier");
    let level = declared(&package, "Config", "Level");
    for case in ["Gold", "Standard"] {
        let admitted = converted(&package, witness(tier, case), slot_of(tier))
            .unwrap_or_else(|parameter| panic!("{case} refused at parameter {parameter}"));
        assert!(same_value(&admitted, &member_of(tier, case)), "{case}");
    }
    assert_eq!(
        converted(&package, witness(level, "Gold"), slot_of(tier)).err(),
        Some(0),
        "another variant type's node"
    );
    assert_eq!(
        converted(&package, witness(tier, "Silver"), slot_of(tier)).err(),
        Some(0),
        "an undeclared case"
    );
    assert_eq!(
        converted(&package, witness(tier, "gold"), slot_of(tier)).err(),
        Some(0),
        "a letter-case variant of a case"
    );
}

/// Two units that select the package as `Config` and as `Cfg` assign equal
/// keys of both kinds, and a case admitted in one equals the same case
/// admitted in the other.
#[trace("FR-360-AC-11", "TC-1010")]
#[test]
fn a_case_admitted_under_two_aliases_is_one_value() {
    let config = package_as("Config");
    let cfg = package_as("Cfg");
    let in_config = declared(&config, "Config", "Tier");
    let in_cfg = declared(&cfg, "Cfg", "Tier");
    assert_eq!(in_config.key(), in_cfg.key());
    assert_eq!(in_config.node(), in_cfg.node());
    let left = converted(&config, witness(in_config, "Gold"), slot_of(in_config)).unwrap();
    let right = converted(&cfg, witness(in_cfg, "Gold"), slot_of(in_cfg)).unwrap();
    assert!(same_value(&left, &right));
}

/// A witness enum value naming a case that is not a source identifier is
/// admitted by the exact case name at a slot of its variant type, and equals
/// the case the type declares; a letter-case variant of the name refuses.
#[trace("FR-360-AC-11", "TC-1010")]
#[test]
fn a_witness_enum_names_a_non_identifier_case_by_its_exact_name() {
    const CASES: [&str; 3] = ["2x", "Café", "Gold Plus"];
    let package = package_over(
        &fixture::with_types(vec![fixture::variant_type("Odd", &CASES)]),
        "Config",
    );
    let odd = declared(&package, "Config", "Odd");
    for case in CASES {
        let admitted = converted(&package, witness(odd, case), slot_of(odd))
            .unwrap_or_else(|parameter| panic!("{case} refused at parameter {parameter}"));
        assert!(same_value(&admitted, &member_of(odd, case)), "{case}");
    }
    assert_eq!(
        converted(&package, witness(odd, "gold plus"), slot_of(odd)).err(),
        Some(0),
        "a letter-case variant of a case"
    );
}
