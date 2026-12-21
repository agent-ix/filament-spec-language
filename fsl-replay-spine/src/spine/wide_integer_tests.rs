// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-091-AC-36 to AC-38 (TC-909): integer bounds and literals up to i128
//! check, the directly negated 2^127 folds to the one literal `i128::MIN`,
//! and every other integer outside i128 refuses `IntegerOutsideI128`. Each
//! case compiles real source through the spine.

use filament_exact::{Integer, IntegerInterval, ValueType};
use fsl_foundation::SourceIdentity;
use fsl_semantics::check::{
    AssemblyCause, CheckCause, I128Limit, IntegerOutsideI128, IntegerSite, TypeFormFault,
};
use ix_trace_rs::trace;

use super::{
    compose, CompileRefusal, ComposeFailure, ComposedUnit,
    DependencyInput, SpineLimits, SpineStage,
};

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
                      profile v = \"filament.value.complete/v1\";\n";

const TWO_POW_127: &str = "170141183460469231731687303715884105728";
const I128_MIN: &str = "-170141183460469231731687303715884105728";
/// `function u using v(x: <parameter>): Boolean pure { <body> }`.
fn unit(parameter: &str, body: &str) -> String {
    format!("{HEADER}function u using v(x: {parameter}): Boolean pure {{ {body} }}\n")
}

fn compile(source: &str) -> Result<ComposedUnit, ComposeFailure> {
    compose(
        SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .map_err(|failure| match failure {
        ComposeFailure::Compile(refusal) => refusal,
        other => panic!("composition stopped before an integer compile refusal: {other:?}"),
    })
}

fn int(lower: impl Into<Integer>, upper: impl Into<Integer>) -> ValueType {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    ValueType::Int(
        IntegerInterval::construct(
            lower.into(),
            upper.into(),
            exec.bounds(),
            exec.storage().budget(),
        )
        .expect("a nonempty interval"),
    )
}

/// The type of `u`'s parameter `x` in `compiled`.
/// The text `refusal`'s region covers in `source`.
fn covered<'a>(source: &'a str, refusal: &CompileRefusal) -> &'a str {
    let region = refusal.region().expect("the refusal is located");
    let start = usize::try_from(region.start()).unwrap();
    let end = usize::try_from(region.end()).unwrap();
    &source[start..end]
}

/// The one assembler error of `refusal`: its cause and the text it covers.
fn assembly_error<'a>(source: &'a str, refusal: &CompileRefusal) -> (AssemblyCause, &'a str) {
    let CompileRefusal::Assembly { refusal, .. } = refusal else {
        panic!("not an assembler refusal: {refusal}");
    };
    let [pair] = refusal.pairs().as_slice() else {
        panic!("not one assembler error: {:?}", refusal.pairs());
    };
    let error = pair.first();
    let start = error.span.start;
    let end = error.span.end;
    (error.cause.clone(), &source[start..end])
}

/// FR-091-AC-36 (TC-909 steps 1 and 2): bounds across the whole i128 range
/// resolve to `ValueType::Int` with exactly the written bounds.
#[trace("FR-091-AC-36", "TC-909")]
#[test]
fn bounds_up_to_i128_resolve_exactly() {
    let cases = [
        (
            "Int[0, 18446744073709551615]",
            "x >= 0",
            int(0_i64, u64::MAX),
        ),
        (
            "Int[0, 9223372036854775808]",
            "x >= 0",
            int(0_i64, 9_223_372_036_854_775_808_u64),
        ),
        (
            "Int[0, 18446744073709551616]",
            "x >= 0",
            int(0_i64, 18_446_744_073_709_551_616_i128),
        ),
        (
            "Int[-170141183460469231731687303715884105728, 170141183460469231731687303715884105727]",
            "x <= 170141183460469231731687303715884105727",
            int(i128::MIN, i128::MAX),
        ),
    ];
    for (parameter, body, expected) in cases {
        let compiled = compile(&unit(parameter, body))
            .unwrap_or_else(|failure| std::panic::panic_any(failure));
        let actual = &compiled
            .package
            .checked()
            .functions()
            .callable("u")
            .expect("`u` is declared")
            .parameters()[0]
            .1;
        assert_eq!(actual, &expected, "{parameter}");
    }
}

/// FR-091-AC-37 (TC-909 step 3): a bound one past either i128 limit refuses
/// `IntegerOutsideI128` at the type form, `ill_typed`/`type-mismatch`.
#[trace("FR-091-AC-37", "TC-909")]
#[test]
fn a_bound_outside_i128_refuses_at_its_type_form() -> Result<(), ComposeFailure> {
    let cases = [
        (
            format!("Int[0, {TWO_POW_127}]"),
            IntegerSite::Upper,
            TWO_POW_127.to_owned(),
            I128Limit::Max,
        ),
        (
            "Int[-170141183460469231731687303715884105729, 0]".to_owned(),
            IntegerSite::Lower,
            "-170141183460469231731687303715884105729".to_owned(),
            I128Limit::Min,
        ),
    ];
    for (parameter, site, value, limit) in cases {
        let source = unit(&parameter, "x >= 0");
        let refusal = match compile(&source) {
            Err(ComposeFailure::Compile(refusal)) => refusal,
            Err(failure) => return Err(failure),
            Ok(_) => panic!("the bound is outside i128"),
        };
        let (cause, covered) = assembly_error(&source, &refusal);
        assert_eq!(
            cause,
            AssemblyCause::IllFormedBounds(TypeFormFault::IntegerOutsideI128(IntegerOutsideI128 {
                site,
                value,
                limit,
            }))
        );
        assert_eq!(covered, parameter);
        assert_eq!(refusal.stage(), SpineStage::Assembly);
        let catalog = match &refusal.as_ref() {
            CompileRefusal::Assembly { refusal } => refusal.pairs()[0].first().cause.catalog_code(),
            _ => unreachable!("asserted above"),
        };
        assert_eq!(catalog.to_string(), "ill_typed/type-mismatch");
    }
    Ok(())
}

/// FR-091-AC-38 (TC-909 step 6): every other integer outside i128 refuses
/// `IntegerOutsideI128` at the literal's span, site `literal`, the value as
/// written, limit `i128::MAX`, `ill_typed`/`type-mismatch`.
#[trace("FR-091-AC-38", "TC-909")]
#[test]
fn a_literal_outside_i128_refuses_at_the_literal() -> Result<(), ComposeFailure> {
    let parameter = format!("Int[{I128_MIN}, 0]");
    let cases = [
        (format!("x < {TWO_POW_127}"), TWO_POW_127),
        (format!("x >= -({TWO_POW_127})"), TWO_POW_127),
        (format!("x >= - ({TWO_POW_127})"), TWO_POW_127),
        (
            "x >= -170141183460469231731687303715884105729".to_owned(),
            "170141183460469231731687303715884105729",
        ),
    ];
    for (body, literal) in cases {
        let source = unit(&parameter, &body);
        let refusal = match compile(&source) {
            Err(ComposeFailure::Compile(refusal)) => refusal,
            Err(failure) => return Err(failure),
            Ok(_) => panic!("the literal is outside i128"),
        };
        let CompileRefusal::Check { refusals } = refusal.as_ref() else {
            panic!("{body}: not a check refusal: {refusal}");
        };
        let [only] = refusals.as_slice() else {
            panic!("{body}: not one refusal: {refusals:?}");
        };
        let CheckCause::IntegerOutsideI128(actual) = only.cause.as_ref() else {
            panic!(
                "{body}: expected the literal range cause, got {:?}",
                only.cause
            );
        };
        assert_eq!(actual.site, IntegerSite::Literal, "{body}");
        assert_eq!(actual.value, literal, "{body}");
        assert_eq!(actual.limit, I128Limit::Max, "{body}");
        assert_eq!(covered(&source, &refusal), literal, "{body}");
        assert_eq!(refusal.code().as_str(), "ill_typed");
        assert_eq!(refusal.cause(), Some("type-mismatch"));
    }
    Ok(())
}
