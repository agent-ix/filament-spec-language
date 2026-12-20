// SPDX-License-Identifier: AGPL-3.0-or-later
//! Quantity literals evaluated from source text with their own-unit
//! magnitude (FR-093-AC-33, TC-483).

use filament_checked::model::domain_package::DomainPackageRef;
use filament_eval::{CallFailure, Evaluation, FamilyOutcome};
use filament_exact::{Integer, Outcome, Rational, SemanticStop, Stop, Value};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::loss::ValueLoss;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::check::{CheckCause, SemanticCheckRefusal};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{
    DomainPackage, PackageDimensionRecord, PackageUnitRecord,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::support::kernel::{self, bounds, built, storage};
use crate::support::route;

#[path = "../support/quantity_limits.rs"]
mod limits;
pub(super) use limits::UNLIMITED;

/// The unqualified function name `name`.
pub(super) fn qualified(name: &str) -> QualifiedName {
    QualifiedName::unqualified(name, &bounds(), &storage()).expect("an identifier")
}

/// Call `name` with `arguments` under a fresh test route.
pub(super) fn call_with(
    package: &CheckedPackage,
    name: &str,
    arguments: Vec<Value>,
) -> Result<Evaluation, CallFailure> {
    route::with_ctx(|ctx| {
        package.call(
            &qualified(name),
            arguments,
            &ObjectEnvironment::default(),
            ctx,
        )
    })
}

/// The exact rational `numerator / denominator`.
pub(super) fn ratio(numerator: i64, denominator: i64) -> Rational {
    built(kernel::rational(
        Integer::from(numerator),
        Integer::from(denominator),
    ))
}

/// The `numerator/denominator` spelling of `value`.
pub(super) fn spelled(value: &Rational) -> String {
    kernel::rational_text(value)
}

/// The kernel refusal an evaluation stopped with.
pub(super) fn refused(outcome: &FamilyOutcome<Value>) -> Option<&filament_exact::Refusal> {
    match outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            refusal,
        )))) => Some(refusal),
        _ => None,
    }
}

const FUNCTIONS: &str = "\
    dimension Time;\n\
    unit s : Time = rational(1, 1);\n\
    unit ms : Time = rational(1, 1000) * s;\n\
    dimension Length;\n\
    unit m : Length = rational(1, 1);\n\
    unit inch : Length = rational(127, 5000) * m;\n\
    record Carried { amount: Quantity<m, Int[-2, 2]>; }\n\
    function total using v(): Boolean pure { 3 ms + 2 ms = 5 ms }\n\
    function scaled_integer using v(): Boolean pure { 3 ms * 2 = 6 ms }\n\
    function scaled_rational using v(): Boolean pure { 3 ms * rational(1, 2) = rational(3, 2) ms }\n\
    function scaled_decimal using v(): Boolean pure { 3 ms * decimal(15, 1) = rational(9, 2) ms }\n\
    function scaled_reversed using v(): Boolean pure { 2 * 3 ms = 6 ms }\n\
    function lower using v(): Boolean pure { rational(1, 2) ms < 1 ms }\n\
    function fraction using v(): Boolean pure { 0.5 ms = rational(2, 4) ms }\n\
    function other using v(): Boolean pure { 3 ms = 4 ms }\n\
    function negative using v(): Boolean pure { rational(-3, 1) ms < 0 ms }\n\
    function converted using v(): Boolean pure { convert<Quantity<s>>(1000 ms) = 1 s }\n\
    function carried_integer using v(): Quantity<m, Int[-2, 2]> pure { convert<Quantity<m, Int[-2, 2]>>(2 m) }\n\
    function carried_rounded using v(): Quantity<m, Decimal[-100, 100; 2, 2; nearest-even]> pure { convert<Quantity<m, Decimal[-100, 100; 2, 2; nearest-even]>>(1 inch) }\n\
    function carried_exact_failure using v(): Quantity<m, Int[-2, 2]> pure { convert<Quantity<m, Int[-2, 2]>>(1 inch) }\n\
    function carried_decimal_exact_failure using v(): Quantity<m, Decimal[-100, 100; 2, 2; exact]> pure { convert<Quantity<m, Decimal[-100, 100; 2, 2; exact]>>(1 inch) }\n\
    function carried_integer_outside using v(): Quantity<m, Int[-2, 2]> pure { convert<Quantity<m, Int[-2, 2]>>(3 m) }\n\
    function carried_inexact_outside using v(): Quantity<m, Int[-2, 2]> pure { convert<Quantity<m, Int[-2, 2]>>(3 m + convert<Quantity<m>>(1 inch)) }\n\
    function carried_decimal_outside using v(): Quantity<m, Decimal[-2, 2; 0, 0; exact]> pure { convert<Quantity<m, Decimal[-2, 2; 0, 0; exact]>>(3 m) }\n\
    function carried_back using v(): Quantity<m> pure { convert<Quantity<m>>(convert<Quantity<m, Int[-2, 2]>>(2 m)) }\n\
    function carried_decimal_exact using v(): Quantity<m, Decimal[-100, 100; 2, 2; exact]> pure { convert<Quantity<m, Decimal[-100, 100; 2, 2; exact]>>(0.03 m) }\n\
    function carried_carried_rounded using v(): Quantity<m, Decimal[-100, 100; 1, 1; nearest-even]> pure { convert<Quantity<m, Decimal[-100, 100; 1, 1; nearest-even]>>(carried_decimal_exact()) }\n\
    function carried_two using v(): Quantity<m, Int[-2, 2]> pure { convert<Quantity<m, Int[-2, 2]>>(2 m) }\n\
    function carried_one using v(): Quantity<m, Int[-2, 2]> pure { convert<Quantity<m, Int[-2, 2]>>(1 m) }\n\
    function carried_record_equal using v(): Boolean pure { Carried{ amount: carried_two() } = Carried{ amount: carried_two() } }\n\
    function carried_record_unequal using v(): Boolean pure { Carried{ amount: carried_two() } = Carried{ amount: carried_one() } }\n\
    function carried_sequence using v(): Sequence<Quantity<m, Int[-2, 2]>>[1, 1] pure { sequence[carried_two()] }\n\
    function carried_sequence_one using v(): Sequence<Quantity<m, Int[-2, 2]>>[1, 1] pure { sequence[carried_one()] }\n\
    function carried_collection_equal using v(): Boolean pure { carried_sequence() = carried_sequence() }\n\
    function carried_collection_unequal using v(): Boolean pure { carried_sequence() = carried_sequence_one() }\n";

fn package() -> CheckedPackage {
    package_with(FUNCTIONS).expect("the quantity unit checks")
}

pub(super) fn package_with(functions: &str) -> Result<CheckedPackage, Vec<SemanticCheckRefusal>> {
    package_with_aliases(functions, |_| {})
}

fn package_with_aliases(
    functions: &str,
    configure: impl FnOnce(&mut PackageDeclarations),
) -> Result<CheckedPackage, Vec<SemanticCheckRefusal>> {
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n{functions}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let mut declarations = kernel::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
    )
    .expect("the assembler builds the declarations");
    configure(&mut declarations);
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .map(CheckedPackage::link)
}

pub(super) fn truth(package: &CheckedPackage, name: &str) -> bool {
    let evaluation = call_with(package, name, vec![])
        .unwrap_or_else(|error| panic!("the {name} call runs: {error:?}"));
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(truth))) => truth,
        other => panic!("a completed Boolean, not {other:?}"),
    }
}

/// FR-093-AC-33: a quantity literal evaluates to its magnitude in its own
/// unit; equal magnitudes in one unit are equal, and a conversion into
/// another unit rescales it.
#[trace("FR-093-AC-33", "TC-483")]
#[test]
fn a_quantity_literal_evaluates_with_its_own_unit_magnitude() {
    let package = package();
    assert!(truth(&package, "total"));
    assert!(truth(&package, "lower"));
    assert!(truth(&package, "fraction"));
    assert!(!truth(&package, "other"));
    assert!(truth(&package, "negative"));
    assert!(truth(&package, "converted"));
}

/// FSpec FR-142-AC-41 (TC-1324): multiplying a quantity by an exact scalar
/// preserves the declared unit and computes the exact magnitude in either
/// source operand order.
#[trace("FSpec-FR-142-AC-41", "FSpec-TC-1324")]
#[test]
fn exact_scalar_multiplication_keeps_the_quantity_unit() {
    let package = package();
    assert!(truth(&package, "scaled_integer"));
    assert!(truth(&package, "scaled_rational"));
    assert!(truth(&package, "scaled_decimal"));
    assert!(truth(&package, "scaled_reversed"));
}

/// Exact division keeps the written unit, proves guarded divisors and
/// charges the three quantity scaling operations in order.
#[trace("TC-1824", "FR-680-AC-5", "FSpec-FR-142-AC-41", "FSpec-TC-1324")]
#[test]
fn exact_scalar_division_keeps_the_quantity_unit() {
    let package = package_with(
        "dimension Time; unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         function original using v(): Quantity<ms> pure { 3 ms }\n\
         function quotient using v(): Quantity<ms> pure { 3 ms / 2 }\n\
         function rational_factor using v(): Quantity<ms> pure { 3 ms / rational(1, 2) }\n\
         function decimal_factor using v(): Quantity<ms> pure { 3 ms / decimal(15, 1) }\n\
         function guarded using v(d: Quantity<ms>, k: Int[0, 9]): Quantity<ms> pure { if k > 0 then d / k else d }\n\
         function positive using v(): Quantity<ms> pure { guarded(3 ms, 4) }\n\
         function zero_branch using v(): Quantity<ms> pure { guarded(3 ms, 0) }",
    ).expect("exact scaling functions check");
    let invoke = |name: &str| {
        call_with(&package, name, vec![])
            .expect("the quantity call runs")
            .outcome
    };
    let FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(original))) =
        invoke("original")
    else {
        panic!("the source quantity completes");
    };
    for (name, numerator, denominator) in [
        ("quotient", 3_i64, 2_i64),
        ("rational_factor", 6, 1),
        ("decimal_factor", 2, 1),
        ("positive", 3, 4),
        ("zero_branch", 3, 1),
    ] {
        let FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(result))) = invoke(name)
        else {
            panic!("{name} returns a quantity");
        };
        assert_eq!(result.unit(), original.unit(), "{name} keeps ms");
        assert_eq!(result.magnitude(), &ratio(numerator, denominator), "{name}");
    }
    // A cancelled route stops the division with the observed cause.
    let cancelled = route::cancelled(filament_exact::CancelCause::Requested);
    let mut ctx = route::root(&cancelled);
    let stopped = package
        .call(
            &qualified("quotient"),
            vec![],
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .map(|evaluation| evaluation.outcome);
    assert!(
        matches!(
            &stopped,
            Ok(FamilyOutcome::Evaluated(Outcome::Stopped(
                Stop::Cancelled {
                    cause: filament_exact::CancelCause::Requested
                }
            )))
        ),
        "a cancelled route stops the division: {stopped:?}"
    );
}

/// FR-091-AC-72: the checked package-unit conversion is evaluated with the
/// specified argument, `2 tick`, and returns `true`.
#[trace("FSpec-FR-142-AC-18", "FSpec-FR-142-AC-19")]
#[test]
fn a_package_typed_unit_conversion_evaluates_true_for_two_ticks() {
    let rate = filament_checked::key::DeclarationKey::fixture("dimension/Rate");
    let us = filament_checked::key::DeclarationKey::fixture("unit/us");
    let mut model = DomainPackage::new(DomainPackageRef::fixture("rpc"), vec![]);
    model.dimensions.push(PackageDimensionRecord {
        key: rate.clone(),
        name: "Rate".to_owned(),
        base: true,
        terms: vec![],
    });
    model.units.push(PackageUnitRecord {
        key: us,
        name: "us".to_owned(),
        dimension: rate,
        target: None,
        scale: "1".to_owned(),
        offset: "0".to_owned(),
    });
    let selected = SelectedModels::fixture(
        "M",
        fsl_foundation::Span { start: 0, end: 1 },
        model,
        ModelNormalizationLimits::UNLIMITED,
        &bounds(),
        &storage(),
    )
    .expect("the package model admits");
    let text = "language \"ix:native\" edition \"1-draft\";\n\
                profile v = \"filament.value.complete/v1\";\n\
                model M = \"test/orders\";\n\
                unit tick : M::Rate = rational(1, 2) * M::us;\n\
                unit tock : M::Rate = rational(3, 1) * tick;\n\
                function k1 using v(d: Quantity<tick>): Boolean pure { \
                    convert<Quantity<M::us>>(d) = 1 M::us }\n\
                function k1_at_two_ticks using v(): Boolean pure { k1(2 tick) }\n\
                function k1_at_three_ticks using v(): Boolean pure { k1(3 tick) }\n\
                function chained using v(): Boolean pure { \
                    convert<Quantity<M::us>>(1 tock) = rational(3, 2) M::us }";
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "fr-091-ac-72"),
        "fr-091-ac-72.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = kernel::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        selected,
        Vec::new(),
    )
    .expect("the package-unit declarations assemble");
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("k1 and its call check"),
    );
    assert!(truth(&package, "k1_at_two_ticks"));
    assert!(!truth(&package, "k1_at_three_ticks"));
    assert!(truth(&package, "chained"));
    // The emit path carries the model-owned unit nodes.
    fsl_package::emit(
        &package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the package with package-owned units emits");
}

/// FR-497-AC-4 (TC-1287): a source-checked carried conversion returns its
/// exact value with the target carrier admitted as the function result.
#[trace("FR-497-AC-4", "TC-1287", "FSpec-TC-187", "FSpec-FR-142-AC-28")]
#[test]
fn a_carried_quantity_conversion_returns_a_carried_value() {
    let package = package();
    let evaluation = package
        .call(
            &qualified("carried_integer"),
            vec![],
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .expect("the checked function call runs");
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(quantity))) => {
            assert_eq!(spelled(quantity.magnitude()), "2/1");
        }
        other => panic!("a carried Int conversion, not {other:?}"),
    }
}

/// FR-497-AC-4/5/7 (TC-1287): rounding, exact refusals, carrier bounds and
/// conversion back to an uncarried quantity retain their checked behavior.
#[trace(
    "FR-497-AC-4",
    "FR-497-AC-5",
    "FR-497-AC-7",
    "TC-1287",
    "FSpec-TC-187",
    "FSpec-FR-142-AC-28",
    "FSpec-FR-142-AC-29"
)]
#[test]
fn carried_quantity_rounding_refusal_and_back_conversion() {
    let package = package();
    let call = |name: &str| {
        package
            .call(
                &qualified(name),
                vec![],
                &ObjectEnvironment::default(),
                &mut route::root(&route::bounds()),
            )
            .unwrap_or_else(|error| panic!("the {name} function call runs: {error:?}"))
    };
    let exact_failure = call("carried_exact_failure");
    assert!(exact_failure.losses.is_empty());
    assert!(
        exact_failure.location.is_some(),
        "the refusal has a source locus"
    );
    match exact_failure.outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            filament_exact::Refusal::InexactConversion {
                target: filament_exact::InexactTarget::Integer(target),
            },
        )))) => {
            assert_eq!(kernel::integer_text(target.lower()), "-2");
            assert_eq!(kernel::integer_text(target.upper()), "2");
        }
        other => panic!("an exact carried conversion refusal, not {other:?}"),
    }
    let decimal_exact_failure = call("carried_decimal_exact_failure");
    assert!(decimal_exact_failure.losses.is_empty());
    assert!(
        decimal_exact_failure.location.is_some(),
        "the refusal has a source locus"
    );
    match decimal_exact_failure.outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            filament_exact::Refusal::InexactConversion {
                target: filament_exact::InexactTarget::Decimal(target),
            },
        )))) => {
            assert_eq!(kernel::integer_text(target.lower()), "-100");
            assert_eq!(kernel::integer_text(target.upper()), "100");
        }
        other => panic!("an exact carried Decimal conversion refusal, not {other:?}"),
    }
    match call("carried_integer_outside").outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            filament_exact::Refusal::IntegerOutOfDomain { target },
        )))) => {
            assert_eq!(kernel::integer_text(target.lower()), "-2");
            assert_eq!(kernel::integer_text(target.upper()), "2");
        }
        other => panic!("an out-of-domain carried Int refusal, not {other:?}"),
    }
    match call("carried_inexact_outside").outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            filament_exact::Refusal::InexactConversion {
                target: filament_exact::InexactTarget::Integer(target),
            },
        )))) => {
            assert_eq!(kernel::integer_text(target.lower()), "-2");
            assert_eq!(kernel::integer_text(target.upper()), "2");
        }
        other => panic!("inexactness precedes out-of-domain refusal, got {other:?}"),
    }
    match call("carried_decimal_outside").outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            filament_exact::Refusal::DecimalOutOfDomain { target },
        )))) => {
            assert_eq!(kernel::integer_text(target.lower()), "-2");
            assert_eq!(kernel::integer_text(target.upper()), "2");
        }
        other => panic!("an out-of-domain carried Decimal refusal, not {other:?}"),
    }
    match call("carried_back").outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(quantity))) => {
            assert_eq!(spelled(quantity.magnitude()), "2/1");
        }
        other => panic!("a carried-to-Quantity conversion, not {other:?}"),
    }
    let carried_to_carried = call("carried_carried_rounded");
    assert_eq!(carried_to_carried.losses.len(), 1);
    assert!(matches!(
        carried_to_carried.losses[0].loss,
        ValueLoss::Decimal(_)
    ));
    match carried_to_carried.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(quantity))) => {
            assert_eq!(spelled(quantity.magnitude()), "0/1");
        }
        other => panic!("a rounded carried-to-carried conversion, not {other:?}"),
    }
    let rounded = call("carried_rounded");
    assert_eq!(rounded.losses.len(), 1, "the carrier rounding is retained");
    assert!(matches!(rounded.losses[0].loss, ValueLoss::Decimal(_)));
    match rounded.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(quantity))) => {
            assert_eq!(spelled(quantity.magnitude()), "3/100");
        }
        other => panic!("a rounded carried Decimal conversion, not {other:?}"),
    }
}

/// FR-497-AC-6 (TC-1287): records and collections retain equality when their
/// fields or elements have the same carried quantity type.
#[trace("FR-497-AC-6", "TC-1287", "FSpec-TC-187", "FSpec-FR-142-AC-30")]
#[test]
fn records_and_collections_compare_same_typed_carried_quantities() {
    let package = package();
    assert!(truth(&package, "carried_record_equal"));
    assert!(!truth(&package, "carried_record_unequal"));
    assert!(truth(&package, "carried_collection_equal"));
    assert!(!truth(&package, "carried_collection_unequal"));
}

/// FR-497-AC-2 (TC-1287): a carried value refuses as an arithmetic,
/// negation, equality or ordering operand, and a conversion to an unlike
/// dimension refuses during checking before an evaluator or meter exists.
#[trace("FR-497-AC-2", "TC-1287", "FSpec-TC-187", "FSpec-FR-142-AC-27")]
#[test]
fn a_carried_quantity_is_not_an_arithmetic_operand() {
    use filament_exact::{
        CarriedQuantityType, Integer, QuantityCarrier, RoundingMode, UnitId, ValueType,
    };
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_forms::BinaryOperator;

    let source = format!(
        "{FUNCTIONS}\
         function illegal_add using v(a: Quantity<m, Int[-2, 2]>): Quantity<m, Int[-2, 2]> pure {{ a + a }}\n\
         function illegal_subtract using v(a: Quantity<m, Int[-2, 2]>): Quantity<m, Int[-2, 2]> pure {{ a - a }}\n\
         function illegal_negate using v(a: Quantity<m, Int[-2, 2]>): Quantity<m, Int[-2, 2]> pure {{ -a }}\n\
         function illegal_multiply using v(a: Quantity<m, Int[-2, 2]>): Quantity<m, Int[-2, 2]> pure {{ a * a }}\n\
         function illegal_divide using v(a: Quantity<m, Int[-2, 2]>): Quantity<m, Int[-2, 2]> pure {{ a / a }}\n\
         function illegal_equal using v(a: Quantity<m, Int[-2, 2]>): Boolean pure {{ a = a }}\n\
         function illegal_order using v(a: Quantity<m, Int[-2, 2]>): Boolean pure {{ a < a }}\n\
         function illegal_dimension using v(): Quantity<m, Int[-2, 2]> pure {{ convert<Quantity<m, Int[-2, 2]>>(1 ms) }}\n"
    );
    let mut regions = None;
    let mut carried_type = None;
    let mut function_indices = Vec::new();
    let refusals = package_with_aliases(&source, |declarations| {
        regions = Some(declarations.regions());
        function_indices = declarations
            .functions
            .iter()
            .enumerate()
            .map(|(index, function)| (function.name.clone(), index))
            .collect();
        let units = declarations.types.units();
        let metre = units
            .ids()
            .find(|id| match id {
                UnitId::Declared(key) => units
                    .nominal_node(key)
                    .is_some_and(|node| node.declaration.qualified_declaration == ["m"]),
                UnitId::Compound(_) => false,
            })
            .expect("the source declares m");
        carried_type = Some(built(ValueType::carried_quantity(
            CarriedQuantityType::new(
                metre,
                QuantityCarrier::Integer {
                    domain: built(kernel::interval(
                        Integer::from(-2_i64),
                        Integer::from(2_i64),
                    )),
                    rounding: RoundingMode::Exact,
                },
            ),
            &bounds(),
            &storage(),
        )));
    })
    .expect_err("carried arithmetic refuses during checking");
    let regions = regions.expect("the assembled source has regions");
    let carried_type = carried_type.expect("the specified carried quantity type");
    let prohibited = [
        ("illegal_add", "a + a", Some(BinaryOperator::Add)),
        ("illegal_subtract", "a - a", Some(BinaryOperator::Subtract)),
        ("illegal_negate", "-a", None),
        ("illegal_multiply", "a * a", Some(BinaryOperator::Multiply)),
        ("illegal_divide", "a / a", Some(BinaryOperator::Divide)),
        ("illegal_equal", "a = a", None),
        ("illegal_order", "a < a", None),
        (
            "illegal_dimension",
            "convert<Quantity<m, Int[-2, 2]>>(1 ms)",
            None,
        ),
    ];
    for (function, expression, operator) in prohibited {
        let matching: Vec<_> = refusals
            .iter()
            .filter(|refusal| {
                matches!(
                    &refusal.location.origin,
                    filament_semantic_value::location::ExpressionOwner::Body { function: found, .. }
                        if found == function
                )
            })
            .collect();
        assert_eq!(
            matching.len(),
            1,
            "{function} has exactly one expression refusal: {refusals:?}"
        );
        let refusal = matching[0];
        assert_eq!(refusal.cause.code(), fsl_foundation::Code::IllTyped);
        assert_eq!(
            refusal.cause.catalog_code(),
            Some(CatalogCode::new("ill_typed", "type-mismatch")),
            "{function}: the specified refusal code and cause"
        );
        if let Some(expected) = operator {
            let CheckCause::OperandTypeMismatch {
                operator,
                left_type,
                right_type,
            } = &*refusal.cause
            else {
                panic!("{function} retains its binary operands: {refusal:?}");
            };
            assert_eq!(*operator, expected, "{function}: the source operator");
            assert_eq!(**left_type, carried_type, "{function}: the left type");
            assert_eq!(**right_type, carried_type, "{function}: the right type");
        } else {
            assert!(matches!(
                refusal.cause.as_ref(),
                CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch)
            ));
        }
        let (_, expected_index) = function_indices
            .iter()
            .find(|(name, _)| name == function)
            .expect("the named source function");
        assert!(matches!(
            &refusal.location.origin,
            filament_semantic_value::location::ExpressionOwner::Body { function: found, index }
                if found == function && index == expected_index
        ));
        assert!(
            refusal.location.path().is_empty(),
            "{function} is refused at its root expression: {refusal:?}"
        );
        let region = regions
            .refusal_region(refusal)
            .expect("the refusal is located");
        let full_source = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{source}"
        );
        let start = usize::try_from(region.start()).expect("the start fits the source");
        let end = usize::try_from(region.end()).expect("the end fits the source");
        assert_eq!(
            &full_source[start..end],
            expression,
            "{function}: exact span"
        );
    }
    // The checker returns no package for any prohibited expression, so there
    // is no evaluator to call and no runtime meter can be charged.
    assert_eq!(
        refusals.len(),
        prohibited.len(),
        "every invalid operation has one refusal and no extra diagnostics: {refusals:?}"
    );
}

/// A nested carried division names the whole failing expression, including
/// when only one operand is carried, rather than the slash or enclosing `if`.
#[trace("FR-497-AC-2", "TC-1287", "FSpec-FR-142-AC-27")]
#[test]
fn nested_carried_quantity_division_refusals_cover_the_expression() {
    use filament_exact::ValueType;
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_forms::BinaryOperator;

    for (left, right) in [
        ("Quantity<m, Int[-2, 2]>", "Quantity<m, Int[-2, 2]>"),
        ("Quantity<m, Int[-2, 2]>", "Integer"),
        ("Integer", "Quantity<m, Int[-2, 2]>"),
    ] {
        let source = format!(
            "dimension Length;\n\
             unit m : Length = rational(1, 1);\n\
             function nested using v(numerator: {left}, denominator: {right}): {left} pure {{\n\
                 if true then numerator / denominator else numerator\n\
             }}\n"
        );
        let mut regions = None;
        let refusals = package_with_aliases(&source, |declarations| {
            regions = Some(declarations.regions());
        })
        .expect_err("a carried operand refuses before a package or evaluator exists");
        let [refusal] = refusals.as_slice() else {
            panic!("one nested division refusal: {refusals:?}");
        };
        assert_eq!(
            refusal.cause.catalog_code(),
            Some(CatalogCode::new("ill_typed", "type-mismatch"))
        );
        let CheckCause::OperandTypeMismatch {
            operator,
            left_type,
            right_type,
        } = refusal.cause.as_ref()
        else {
            panic!("the division retains its operand types: {refusal:?}");
        };
        assert_eq!(*operator, BinaryOperator::Divide);
        assert_eq!(
            matches!(left_type.as_ref(), ValueType::CarriedQuantity(_)),
            left.starts_with("Quantity")
        );
        assert_eq!(
            matches!(right_type.as_ref(), ValueType::CarriedQuantity(_)),
            right.starts_with("Quantity")
        );
        assert!(matches!(
            &refusal.location.origin,
            filament_semantic_value::location::ExpressionOwner::Body { function, index: 0 }
                if function == "nested"
        ));
        assert_eq!(refusal.location.path(), &[1]);
        let region = regions
            .expect("the source has regions")
            .refusal_region(refusal)
            .expect("the nested refusal has a source region");
        let full_source = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{source}"
        );
        let start = usize::try_from(region.start()).expect("the start fits the source");
        let end = usize::try_from(region.end()).expect("the end fits the source");
        assert_eq!(&full_source[start..end], "numerator / denominator");
    }
}

/// FR-497-AC-6 (TC-1287): a carried quantity is not an element of a sum whose
/// total is not that very carried type. A `sum` of carried elements into an
/// `Integer` refuses during checking as a type mismatch, with no package to
/// evaluate, while the same elements converted back to `Quantity<m>` check.
#[trace("FR-497-AC-6", "TC-1287", "FSpec-TC-187", "FSpec-FR-142-AC-30")]
#[test]
fn a_carried_quantity_is_not_a_summand() {
    let source = format!(
        "{FUNCTIONS}\
         type Total = Integer;\n\
         function illegal_sum using v(xs: Sequence<Quantity<m, Int[-2, 2]>>[0, 4]): Integer pure {{ sum<Total>(x in xs: x) }}\n"
    );
    let refusals = package_with(&source).expect_err("a carried summand refuses during checking");
    let in_sum: Vec<_> = refusals
        .iter()
        .filter(|refusal| {
            matches!(
                &refusal.location.origin,
                filament_semantic_value::location::ExpressionOwner::Body { function, .. }
                    if function == "illegal_sum"
            )
        })
        .collect();
    assert_eq!(
        in_sum.len(),
        refusals.len(),
        "only the sum refuses: {refusals:?}"
    );
    assert!(
        in_sum.iter().any(|refusal| matches!(
            refusal.cause.as_ref(),
            CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch)
        )),
        "the carried summand is a type mismatch: {refusals:?}"
    );

    let converted_back = format!(
        "{FUNCTIONS}\
         function back using v(xs: Sequence<Quantity<m, Int[-2, 2]>>[0, 4]): Sequence<Quantity<m>>[0, 4] pure {{ map(x in xs: convert<Quantity<m>>(x)) }}\n"
    );
    package_with(&converted_back).expect("a carried element converted back checks");
}

/// FR-497-AC-2 (TC-1287): exponentiation spelling is refused by the source
/// reader, so a carried quantity can never reach an evaluator as `a ** 2`.
#[trace("FR-497-AC-2", "TC-1287", "FSpec-TC-187", "FSpec-FR-142-AC-27")]
#[test]
fn a_carried_quantity_exponent_expression_is_not_admitted() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         {FUNCTIONS}\
         function illegal_power using v(a: Quantity<m, Int[-2, 2]>): Quantity<m, Int[-2, 2]> pure {{ a ** 2 }}\n"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(!parsed.is_admissible(), "the unsupported exponent refuses");
}

// The typed declaration API supplies bounds; this fixture does not claim a
// source syntax for the bounded type. Its nominal units are source-assembled.
fn bounded_package() -> (
    CheckedPackage,
    filament_exact::UnitId,
    filament_exact::UnitId,
) {
    use filament_exact::{BoundedQuantityType, PathSegmentView, Quantity, ValueType};
    use fsl_forms::{BinaryOperator, BuiltinType, Expression, FunctionDeclaration, TypeForm};
    let mut held_units = None;
    let package = package_with_aliases(
        "dimension Length; unit m : Length = rational(1, 1); \
         unit cm : Length = rational(1, 100) * m;",
        |declarations| {
            let unit_table = built(filament_semantic_value::quantity::UnitTable::declared(
                &declarations.units,
                &bounds(),
                &storage(),
            ));
            let unit_named = |name: String| {
                unit_table
                    .ids()
                    .find(|id| {
                        id.declared_key().is_some_and(|key| {
                            matches!(
                                key.view().path().last(),
                                Some(PathSegmentView::Text(last)) if last == name
                            )
                        })
                    })
                    .expect("source unit")
            };
            let unit = unit_named("m".to_owned());
            let centimetre = unit_named("cm".to_owned());
            held_units = Some((unit.clone(), centimetre.clone()));
            let endpoint = |magnitude| Quantity::new(ratio(magnitude, 1), unit.clone());
            declarations.aliases.push((
                "Bounded".into(),
                built(ValueType::bounded_quantity(
                    built(BoundedQuantityType::construct(
                        unit.clone(),
                        Some(endpoint(0_i64)),
                        Some(endpoint(2_i64)),
                        &bounds(),
                        &storage(),
                    )),
                    &bounds(),
                    &storage(),
                )),
            ));
            declarations.aliases.push((
                "Narrow".into(),
                built(ValueType::bounded_quantity(
                    built(BoundedQuantityType::construct(
                        unit.clone(),
                        Some(endpoint(0_i64)),
                        Some(endpoint(1_i64)),
                        &bounds(),
                        &storage(),
                    )),
                    &bounds(),
                    &storage(),
                )),
            ));
            declarations.aliases.extend([
                ("Length".into(), ValueType::Quantity(unit)),
                ("Centimetres".into(), ValueType::Quantity(centimetre)),
            ]);
            let span = fsl_foundation::Span { start: 0, end: 0 };
            let named = |name| TypeForm::name(name, span);
            let function = |name, parameters, result, body| {
                FunctionDeclaration::new(name, parameters, result, None, body)
            };
            declarations.functions = vec![
                function(
                    "add_bound",
                    vec![
                        ("a".into(), named("Bounded")),
                        ("b".into(), named("Bounded")),
                    ],
                    named("Length"),
                    Expression::binary(
                        BinaryOperator::Add,
                        Expression::name("a"),
                        Expression::name("b"),
                    ),
                ),
                function(
                    "less",
                    vec![
                        ("a".into(), named("Bounded")),
                        ("b".into(), named("Centimetres")),
                    ],
                    TypeForm::builtin(BuiltinType::Boolean, span),
                    Expression::binary(
                        BinaryOperator::Less,
                        Expression::name("a"),
                        Expression::convert(named("Length"), Expression::name("b")),
                    ),
                ),
                function(
                    "to_bounded",
                    vec![("a".into(), named("Centimetres"))],
                    named("Bounded"),
                    Expression::convert(named("Bounded"), Expression::name("a")),
                ),
                function(
                    "to_narrow",
                    vec![("a".into(), named("Bounded"))],
                    named("Narrow"),
                    Expression::convert(named("Narrow"), Expression::name("a")),
                ),
                function(
                    "to_cm",
                    vec![("a".into(), named("Bounded"))],
                    named("Centimetres"),
                    Expression::convert(named("Centimetres"), Expression::name("a")),
                ),
            ];
        },
    )
    .expect("typed bounded quantity functions check");
    let (metre, centimetre) = held_units.expect("assembled units retained");
    (package, metre, centimetre)
}

#[trace("TC-413", "FR-093-AC-61")]
#[test]
fn conversion_to_a_bounded_result_checks_both_inclusive_endpoints() {
    use filament_exact::{Quantity, Refusal};
    use filament_semantic_value::catalog::{CatalogCode, Category};
    let (package, metre, centimetre) = bounded_package();
    let call = |centimetres: i64| {
        package
            .call(
                &qualified("to_bounded"),
                vec![Value::Quantity(Quantity::new(
                    ratio(centimetres, 1),
                    centimetre.clone(),
                ))],
                &ObjectEnvironment::default(),
                &mut route::root(&route::bounds()),
            )
            .expect("bounded conversion runs")
    };
    for (centimetres, metres) in [(0_i64, "0/1"), (150, "3/2"), (200, "2/1")] {
        match call(centimetres).outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(value))) => {
                assert_eq!(spelled(value.magnitude()), metres);
                assert_eq!(value.unit(), &metre);
            }
            other => panic!("{centimetres} cm is inside [0, 2] m, got {other:?}"),
        }
    }
    for centimetres in [201_i64, -1] {
        let evaluation = call(centimetres);
        let location = evaluation
            .location
            .clone()
            .expect("the refusal carries its locus");
        let FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            refusal,
        )))) = &evaluation.outcome
        else {
            panic!(
                "{centimetres} cm is outside [0, 2] m, got {:?}",
                evaluation.outcome
            );
        };
        let Refusal::BoundedQuantityOutOfDomain { target } = refusal else {
            panic!("expected the bounded quantity refusal, got {refusal:?}");
        };
        assert_eq!(spelled(target.min()), "0/1");
        assert_eq!(spelled(target.max()), "2/1");
        assert_eq!(target.unit(), &metre);
        let record = fsl_eval::value::refusal_record(
            &evaluation,
            |at| package.checker_record().region(at),
            &fsl_foundation::diagnostic::Spelling::new(&bounds(), &storage()),
        )
        .expect("the record renders")
        .expect("bounded quantity refusal has a record");
        assert_eq!(
            record.code(),
            CatalogCode::new("rational_out_of_domain", "outside-domain")
        );
        assert_eq!(record.category(), Category::Refusal);
        // The conversion to the bounded result type is the body's root
        // expression, and that node is the refusal's locus.
        assert_eq!(location.depth(), 0, "refused at {location:?}");
        assert_eq!(&evaluation.location, &Some(location));
    }
}

#[trace("TC-413", "FR-093-AC-61")]
#[test]
fn conversion_between_two_bounded_types_checks_the_target_interval() {
    use filament_exact::{Quantity, Refusal};
    let (package, metre, _) = bounded_package();
    let call = |half_metres: i64| {
        package
            .call(
                &qualified("to_narrow"),
                vec![Value::Quantity(Quantity::new(
                    ratio(half_metres, 2_i64),
                    metre.clone(),
                ))],
                &ObjectEnvironment::default(),
                &mut route::root(&route::bounds()),
            )
            .expect("bounded to bounded conversion runs")
            .outcome
    };
    match call(2) {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(value))) => {
            assert_eq!(spelled(value.magnitude()), "1/1");
            assert_eq!(value.unit(), &metre);
        }
        other => panic!("1 m is inside [0, 1] m, got {other:?}"),
    }
    match call(3) {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::BoundedQuantityOutOfDomain { target },
        )))) => {
            assert_eq!(spelled(target.max()), "1/1");
        }
        other => panic!("3/2 m is outside [0, 1] m, got {other:?}"),
    }
}

#[trace("TC-413", "FR-093-AC-61")]
#[test]
fn conversion_into_a_bounded_type_from_another_dimension_is_a_type_mismatch() {
    use filament_exact::{BoundedQuantityType, PathSegmentView, Quantity, ValueType};
    let refusals = package_with_aliases(
        "dimension Length; dimension Time; unit m : Length = rational(1, 1); \
         unit s : Time = rational(1, 1);",
        |declarations| {
            use fsl_forms::{Expression, FunctionDeclaration, TypeForm};
            let unit_table = built(filament_semantic_value::quantity::UnitTable::declared(
                &declarations.units,
                &bounds(),
                &storage(),
            ));
            let unit_named = |name: &str| {
                unit_table
                    .ids()
                    .find(|id| {
                        id.declared_key().is_some_and(|key| {
                            matches!(
                                key.view().path().last(),
                                Some(PathSegmentView::Text(last)) if last == name
                            )
                        })
                    })
                    .expect("source unit")
            };
            let metre = unit_named("m");
            let endpoint = |magnitude| Quantity::new(ratio(magnitude, 1), metre.clone());
            declarations.aliases.push((
                "Bounded".into(),
                built(ValueType::bounded_quantity(
                    built(BoundedQuantityType::construct(
                        metre.clone(),
                        Some(endpoint(0_i64)),
                        Some(endpoint(2_i64)),
                        &bounds(),
                        &storage(),
                    )),
                    &bounds(),
                    &storage(),
                )),
            ));
            declarations
                .aliases
                .push(("Seconds".into(), ValueType::Quantity(unit_named("s"))));
            let span = fsl_foundation::Span { start: 0, end: 0 };
            declarations.functions = vec![FunctionDeclaration::new(
                "from_seconds",
                vec![("a".into(), TypeForm::name("Seconds", span))],
                TypeForm::name("Bounded", span),
                None,
                Expression::convert(TypeForm::name("Bounded", span), Expression::name("a")),
            )];
        },
    )
    .expect_err("a time quantity does not convert into a length bound");
    assert!(
        refusals.iter().any(|refusal| matches!(
            refusal.cause.as_ref(),
            CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch)
        )),
        "refused as a type mismatch: {refusals:?}"
    );
}

#[trace("TC-413", "FR-093-AC-61")]
#[test]
fn bounded_quantities_evaluate_add_comparison_and_conversion_from_their_interval() {
    use filament_exact::Quantity;
    let (package, metre, centimetre) = bounded_package();
    let quantity = |numerator, denominator, unit| {
        Value::Quantity(Quantity::new(ratio(numerator, denominator), unit))
    };
    let less = package
        .call(
            &qualified("less"),
            vec![
                quantity(1_i64, 1_i64, metre.clone()),
                quantity(150_i64, 1_i64, centimetre.clone()),
            ],
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .expect("bounded comparison runs");
    assert!(
        matches!(
            less.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
        ),
        "bounded comparison: {:?}",
        less.outcome
    );
    for (name, arguments, expected, expected_unit) in [
        (
            "add_bound",
            vec![
                quantity(1_i64, 1_i64, metre.clone()),
                quantity(2_i64, 1_i64, metre.clone()),
            ],
            "3/1",
            metre.clone(),
        ),
        (
            "to_cm",
            vec![quantity(3_i64, 2_i64, metre)],
            "150/1",
            centimetre,
        ),
    ] {
        let evaluation = package
            .call(
                &qualified(name),
                arguments,
                &ObjectEnvironment::default(),
                &mut route::root(&route::bounds()),
            )
            .expect("bounded quantity call runs");
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(value))) => {
                assert_eq!(spelled(value.magnitude()), expected);
                assert_eq!(value.unit(), &expected_unit);
            }
            other => panic!("completed exact quantity, got {other:?}"),
        }
    }
}
