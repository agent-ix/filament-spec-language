// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker lends its original unit binding and execution limits to Exact.

use crate::certificate::exact_ops::Route;
use filament_exact::{convert_numeric_text, NumericTextLoss, Stop, Value, ValueType};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::loss::ValueLoss;
use filament_semantic_value::quantity::UnitScope;
use ix_trace_rs::implements;

/// Check an admitted text conversion under the checker's original route.
#[implements(
    "FSpec-FR-478-AC-1",
    "FSpec-FR-478-AC-5",
    "FSpec-FR-478-AC-11",
    "FSpec-FR-478-AC-13"
)]
pub(super) fn convert(
    types: &TypeEnvironment,
    units: &UnitScope<'_>,
    target: &ValueType,
    source: &Value,
    exec: &(impl Route + ?Sized),
) -> Result<(Value, Option<ValueLoss>), Stop> {
    let unit_name = match target {
        ValueType::Quantity(unit) if units.get(unit.clone()).is_some() => unit
            .declared_key()
            .and_then(|key| types.units().nominal_node(key))
            .and_then(|node| node.declaration.qualified_declaration.last())
            .map(String::as_str),
        _ => None,
    };
    let (value, loss) =
        convert_numeric_text(source, target, unit_name, exec.bounds(), exec.storage())?;
    let loss = loss.map(|loss| match loss {
        NumericTextLoss::Decimal(loss) => ValueLoss::Decimal(loss),
        NumericTextLoss::IeeeFlags(flags) => ValueLoss::IeeeFlags(flags),
    });
    Ok((value, loss))
}
#[cfg(test)]
mod tests {
    use filament_exact::{
        Cancel, CancelCause, DecimalType, FloatType, IeeeFlag, IeeeFlags, IeeeWidth, Integer,
        IntegerInterval, Rational, RationalDomain, RoundingMode, SemanticStop, Undefined,
        ValueLimits,
    };
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    use super::*;
    use crate::exec_fixture::LIMITS;

    fn run(
        text: &str,
        target: &ValueType,
        exec: &(impl Route + ?Sized),
    ) -> Result<(Value, Option<ValueLoss>), Stop> {
        let types = TypeEnvironment::default();
        let source = Value::string(text, exec.bounds(), exec.storage())?;
        convert(
            &types,
            &UnitScope::new(types.units()),
            target,
            &source,
            exec,
        )
    }

    fn integer(text: &str) -> Option<Integer> {
        let fixture = FixtureContext::new();
        match run(text, &ValueType::Integer, &fixture.exec()) {
            Ok((Value::Integer(value), None)) => Some(value),
            Err(Stop::Semantic(SemanticStop::Undefined(Undefined::MalformedNumber { .. }))) => None,
            result => panic!("unexpected checked integer result {result:?}"),
        }
    }

    fn rational(text: &str, exec: &(impl Route + ?Sized)) -> Rational {
        let interval = |lower: i64, upper: i64| {
            IntegerInterval::construct(lower.into(), upper.into(), exec.bounds(), exec.storage())
                .unwrap()
        };
        let domain = RationalDomain::construct(
            interval(-10_000, 10_000),
            interval(1, 10_000),
            exec.bounds(),
            exec.storage(),
        )
        .unwrap();
        let (Value::Rational(value), None) = run(text, &ValueType::Rational(domain), exec).unwrap()
        else {
            panic!("expected a checked rational without loss");
        };
        value
    }

    #[trace("FSpec-FR-478-AC-1", "FSpec-FR-478-AC-2", "FSpec-FR-478-AC-7")]
    #[test]
    fn grammar_keeps_exact_large_integers_and_reduces_rationals() {
        let large = "170141183460469231731687303715884105728";
        assert_eq!(integer(large), Some(fixture_integer(large)));
        for text in [
            "", "+5", "05", "-0", " 5", "5 ", "1,000", "1e3", "1.0", "2/1", "٣", "５",
        ] {
            assert_eq!(integer(text), None, "{text}");
        }
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let decimal = ValueType::Decimal(
            DecimalType::from_bounds(
                fixture_integer_value(-1000),
                fixture_integer_value(1000),
                0,
                2,
                RoundingMode::Exact,
                exec.bounds(),
                fixture.storage(),
            )
            .unwrap()
            .unwrap(),
        );
        for (text, index) in [
            (".5", 0),
            ("5.", 2),
            ("-0.00", 5),
            ("1.2.3", 3),
            ("1,5", 1),
            ("1e3", 1),
            ("3/4", 1),
        ] {
            assert!(
                matches!(
                    run(text, &decimal, &exec),
                    Err(Stop::Semantic(SemanticStop::Undefined(Undefined::MalformedNumber { scalar_index })))
                        if scalar_index == index
                ),
                "{text}"
            );
        }
        assert_eq!(rational("2/4", &exec), fixture_rational(1, 2));
        assert_eq!(rational("0.5", &exec), rational("2/4", &exec));
    }

    #[trace("FSpec-FR-478-AC-8", "FSpec-FR-478-AC-9")]
    #[test]
    fn ieee_vectors_cover_width_direction_signed_zero_and_extremes() {
        use filament_exact::IeeeFlag::{Inexact, Overflow, Underflow};
        use filament_exact::RoundingMode::{NearestEven, TowardPositive, TowardZero};
        use IeeeWidth::{Binary32, Binary64};
        let cases: &[(&str, IeeeWidth, RoundingMode, u64, &[IeeeFlag])] = &[
            (
                "0.1",
                Binary64,
                NearestEven,
                0x3fb9_9999_9999_999a,
                &[Inexact],
            ),
            ("0.25", Binary64, NearestEven, 0x3fd0_0000_0000_0000, &[]),
            ("2.5e-1", Binary64, NearestEven, 0x3fd0_0000_0000_0000, &[]),
            ("-0", Binary64, NearestEven, 0x8000_0000_0000_0000, &[]),
            (
                "1e309",
                Binary64,
                NearestEven,
                0x7ff0_0000_0000_0000,
                &[Overflow, Inexact],
            ),
            ("1e-400", Binary64, NearestEven, 0, &[Underflow, Inexact]),
            ("inf", Binary64, NearestEven, 0x7ff0_0000_0000_0000, &[]),
            ("-inf", Binary64, NearestEven, 0xfff0_0000_0000_0000, &[]),
            ("nan", Binary64, NearestEven, 0x7ff8_0000_0000_0000, &[]),
            (
                "0.1",
                Binary64,
                TowardZero,
                0x3fb9_9999_9999_9999,
                &[Inexact],
            ),
            (
                "1e309",
                Binary64,
                TowardZero,
                0x7fef_ffff_ffff_ffff,
                &[Overflow, Inexact],
            ),
            ("1e-400", Binary64, TowardPositive, 1, &[Underflow, Inexact]),
            ("0.1", Binary32, NearestEven, 0x3dcc_cccd, &[Inexact]),
            ("0.1", Binary32, TowardZero, 0x3dcc_cccc, &[Inexact]),
        ];
        for &(text, width, mode, expected, flags) in cases {
            let target = ValueType::Float(FloatType::new(width, mode));
            let fixture = FixtureContext::new();
            let (Value::Float(value), loss) =
                run(text, &target, &fixture.exec()).expect("the declared text conversion fits")
            else {
                panic!("expected IEEE value");
            };
            assert_eq!(value.bits(), expected, "{text}/{width:?}/{mode:?}");
            let expected_flags: IeeeFlags = flags.iter().copied().collect();
            assert_eq!(
                loss,
                (!expected_flags.is_empty()).then_some(ValueLoss::IeeeFlags(expected_flags))
            );
        }
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let target = ValueType::Float(FloatType::new(
            IeeeWidth::Binary64,
            RoundingMode::NearestEven,
        ));
        for text in [
            "1E3", "1e+3", "1e03", "1e-0", ".5", "5.", "1e", "Infinity", "NaN", "-nan", "+inf",
            "0x1p3",
        ] {
            assert!(
                matches!(
                    run(text, &target, &exec),
                    Err(Stop::Semantic(SemanticStop::Undefined(
                        Undefined::MalformedNumber { .. }
                    )))
                ),
                "{text}"
            );
        }
    }

    #[trace("FSpec-FR-478-AC-8", "FSpec-FR-478-AC-9")]
    #[test]
    fn ieee_ties_and_tininess_use_the_unbounded_rounded_exponent() {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let halfway = "1.000000059604644775390625";
        for (mode, expected) in [
            (RoundingMode::NearestEven, 0x3f80_0000),
            (RoundingMode::NearestAway, 0x3f80_0001),
            (RoundingMode::TowardZero, 0x3f80_0000),
            (RoundingMode::TowardPositive, 0x3f80_0001),
            (RoundingMode::TowardNegative, 0x3f80_0000),
        ] {
            let target = ValueType::Float(FloatType::new(IeeeWidth::Binary32, mode));
            let (Value::Float(value), Some(ValueLoss::IeeeFlags(flags))) =
                run(halfway, &target, &exec).expect("rounding")
            else {
                panic!("inexact IEEE result");
            };
            assert_eq!(value.bits(), expected);
            assert_eq!(flags, [IeeeFlag::Inexact].into_iter().collect());
        }
        // The exact decimal spelling of (2^26 - 3) / 2^152.
        let almost_normal = concat!(
            "0.0000000000000000000000000000000000000117549429827359509578809637758238",
            "6304446810633762264701139410265388356613587561572131789944251067936420",
            "440673828125",
        );
        let target = ValueType::Float(FloatType::new(
            IeeeWidth::Binary32,
            RoundingMode::NearestEven,
        ));
        let (Value::Float(value), Some(ValueLoss::IeeeFlags(flags))) =
            run(almost_normal, &target, &exec).expect("subnormal rounding")
        else {
            panic!("inexact IEEE result");
        };
        assert_eq!(value.bits(), 0x0080_0000);
        assert_eq!(
            flags,
            [IeeeFlag::Underflow, IeeeFlag::Inexact]
                .into_iter()
                .collect()
        );
    }

    #[trace("FSpec-FR-478-AC-6")]
    #[test]
    fn decimal_rounding_keeps_native_loss() {
        let fixture = FixtureContext::new();
        let target = |mode| {
            ValueType::Decimal(
                DecimalType::from_bounds(
                    Integer::zero(),
                    fixture_integer_value(1000),
                    0,
                    2,
                    mode,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("decimal bounds")
                .expect("decimal target"),
            )
        };
        let exec = fixture.exec();
        let (Value::Decimal(value), Some(ValueLoss::Decimal(loss))) =
            run("1.555", &target(RoundingMode::NearestEven), &exec).expect("rounded")
        else {
            panic!("decimal and native loss");
        };
        assert_eq!(
            value.representation().coefficient(),
            &fixture_integer_value(156)
        );
        assert_eq!(value.representation().scale(), 2);
        assert_eq!(
            loss.exact(exec.bounds(), fixture.storage())
                .expect("exact loss"),
            rational("1.555", &exec)
        );
        assert_eq!(loss.rounded_coefficient(), &fixture_integer_value(156));
        assert!(matches!(
            run("1.555", &target(RoundingMode::Exact), &exec),
            Err(Stop::Semantic(SemanticStop::Refused(_)))
        ));
        assert!(run("1.500", &target(RoundingMode::Exact), &exec).is_ok());
    }

    #[trace("FR-898-AC-6", "FSpec-FR-478-AC-5", "FSpec-FR-478-AC-9")]
    #[test]
    fn a_value_limit_or_a_cancel_stops_the_conversion_without_a_verdict() {
        let target = ValueType::Float(FloatType::new(
            IeeeWidth::Binary64,
            RoundingMode::NearestEven,
        ));
        let cancel = Cancel::new();
        let fixture = FixtureContext::new().with_cancel(cancel.clone());
        let exec = fixture.exec();
        let source = Value::string("0.1", exec.bounds(), fixture.storage()).unwrap();
        let types = TypeEnvironment::default();
        let units = UnitScope::new(types.units());
        let evaluate = |route: &dyn Route| convert(&types, &units, &target, &source, route);
        assert!(evaluate(&exec).is_ok());
        let narrow = FixtureContext::new().with_limits(ValueLimits {
            text_input_bytes: 2,
            ..LIMITS
        });
        assert!(matches!(
            evaluate(&narrow.exec()),
            Err(Stop::ValueLimit {
                limit: filament_exact::LimitKind::TextInputBytes,
                ..
            })
        ));
        cancel.cancel(CancelCause::Requested);
        assert_eq!(
            evaluate(&exec).unwrap_err(),
            Stop::Cancelled {
                cause: CancelCause::Requested
            }
        );
        assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
    }
}
