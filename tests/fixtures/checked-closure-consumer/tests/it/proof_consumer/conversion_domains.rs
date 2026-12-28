// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored numeric domains reach the same checked proof Program.

use super::*;
use filament_exact::{IeeeFlag, IeeeValue, Rational, Refusal, RoundingMode, SemanticStop};
use fsl_proof_ir::law::ScalarObservation;
use fsl_proof_ir::term::Cause;

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn authored_rational_narrowing_keeps_its_original_domain_and_refusal() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function narrow using v(input: Rational[-20,20;1,20]): Rational[0,10;1,10] pure {
    convert<Rational[0,10;1,10]>(input)
}
"#;
    let package = compile_typed_value_fixture(source, CheckMode::Kernel, None, &bounds, &storage);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
        let target = goal.program().site(goal.site()).unwrap().read().domain();
        let ValueType::Rational(domain) = target else {
            panic!("the original goal must retain its authored rational bounds");
        };
        for (numerator, denominator, completed) in [
            (-6_i64, -4_i64, true),
            (11, 1, false),
            (1, 11, false),
            (-1, 1, false),
        ] {
            let value = || {
                Rational::from_parts(&numerator.into(), &denominator.into(), &bounds, &storage)
                    .unwrap()
            };
            let result = goal
                .evaluate(|_, _| Eval::Val(Value::Rational(value()), ()))
                .unwrap();
            if completed {
                assert!(
                    matches!(result, Eval::Val(GoalValue::Defined(Value::Rational(result)), ()) if result == value())
                );
            } else {
                assert!(matches!(result,
                    Eval::Refused(site, Cause::Semantic(_, SemanticStop::Refused(Refusal::RationalOutOfDomain { target })))
                    if site == goal.site() && &*target == domain
                ));
            }
        }
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn authored_float_rounding_preserves_exact_to_ieee_flags() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function rounded using v(input: Integer): Float32[toward-zero] pure {
    convert<Float32[toward-zero]>(input)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
        let target = goal.program().site(goal.site()).unwrap().read().domain();
        assert!(
            matches!(target, ValueType::Float(ty) if ty.rounding() == RoundingMode::TowardZero)
        );
        let mut events = Vec::new();
        let result = goal
            .evaluate_observing(
                |_, _| Eval::Val(Value::Integer(Integer::from(16_777_217_i64)), ()),
                |site, observation| {
                    events.push((site, observation));
                    Ok(())
                },
            )
            .unwrap();
        assert!(
            matches!(result, Eval::Val(GoalValue::Defined(Value::Float(value)), ()) if value == IeeeValue::binary32(0x4b80_0000))
        );
        let [(site, ScalarObservation::IeeeFlags(flags))] = events.as_slice() else {
            panic!("the inexact conversion must report the reached original flag");
        };
        assert_eq!(*site, goal.site());
        assert_eq!(flags.iter().collect::<Vec<_>>(), [IeeeFlag::Inexact]);
    });
}
