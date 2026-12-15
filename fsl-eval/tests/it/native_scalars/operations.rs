// SPDX-License-Identifier: AGPL-3.0-or-later
//! Discriminating scalar results and accounting on the actual emitted bytes.

use super::*;
use filament_exact::{Decimal, IeeeValue, Rational};

pub(super) fn both(
    source: &CheckedPackage,
    bare: &fsl_package::BarePackage<'_>,
    name: &str,
    arguments: Vec<Value>,
    expected: impl Fn(&Value) -> bool,
) {
    let call = |package: &dyn CheckedPackageEvaluation| {
        let mut meter = Meter::new(UNLIMITED);
        let evaluation = package
            .call(
                &QualifiedName::unqualified(name).expect("identifier"),
                arguments.clone(),
                &ObjectEnvironment::default(),
                &mut meter,
            )
            .unwrap_or_else(|err| panic!("{name} failed: {err:?}"));
        let FamilyOutcome::Evaluated(Outcome::Completed(value)) = &evaluation.outcome else {
            panic!("{name} did not complete: {:?}", evaluation.outcome);
        };
        assert!(expected(value), "{name} returned {value:?}");
        assert!(evaluation.location.is_none());
        assert_eq!(evaluation.frame_depth, 0);
        assert!(!meter.charge_log_truncated());
        (evaluation.losses, meter.admitted_charges().to_vec())
    };
    assert_eq!(call(source), call(bare), "{name}");
}

fn rational(n: i64, d: i64) -> Rational {
    Rational::new(Integer::from(n), Integer::from(d)).expect("positive denominator")
}

fn magnitude(n: i64) -> impl Fn(&Value) -> bool {
    move |value| matches!(value, Value::Quantity(q) if q.magnitude() == &rational(n,1))
}

fn decimal(coefficient: i64) -> impl Fn(&Value) -> bool {
    move |value| {
        matches!(value, Value::Decimal(d)
        if d.representation().coefficient() == &Integer::from(coefficient)
        && d.representation().scale() == 1)
    }
}

#[trace("TC-3311", "FR-940-AC-86", "FR-390-AC-11", "FR-390-AC-15")]
#[test]
fn scalar_parsing_preserves_profile_target_and_rounding() {
    let mut functions = String::from(
        "dimension Length;
         unit m : Length = rational(1,1);
         function length using v(a: Text[0,8;nfc]): Int[0,8] pure { size(a) }\n",
    );
    for (prefix, ty) in [("txt", "Text[0,8;nfc]"), ("str", "String")] {
        for (name, target) in [
            ("integer", "Integer"),
            ("rational", "Rational[0,9;1,9]"),
            ("decimal", "Decimal[-100,100;0,1;nearest-even]"),
            ("single", "Float32[nearest-even]"),
            ("double", "Float64[nearest-even]"),
            ("quantity", "Quantity<m>"),
        ] {
            use std::fmt::Write;
            writeln!(functions,"function {prefix}_{name} using v(a: {ty}): {target} pure {{ convert<{target}>(a) }}").unwrap();
        }
    }
    with_routes(&functions, |source, bare| {
        both(
            source,
            bare,
            "length",
            vec![nfc_text("e\u{301}木")],
            |v| matches!(v,Value::Integer(n) if n == &Integer::from(2_i64)),
        );
        for (prefix, input) in [("txt", nfc_text as fn(&str) -> Value), ("str", string)] {
            both(
                source,
                bare,
                &format!("{prefix}_integer"),
                vec![input("-7")],
                |v| matches!(v,Value::Integer(n) if n == &Integer::from(-7_i64)),
            );
            both(
                source,
                bare,
                &format!("{prefix}_rational"),
                vec![input("6/8")],
                |v| matches!(v, Value::Rational(q) if q == &rational(3,4)),
            );
            both(
                source,
                bare,
                &format!("{prefix}_decimal"),
                vec![input("1.35")],
                decimal(14),
            );
            both(
                source,
                bare,
                &format!("{prefix}_single"),
                vec![input("0.1")],
                |v| matches!(v,Value::Float(f) if *f == IeeeValue::binary32(0x3dcc_cccd)),
            );
            both(
                source,
                bare,
                &format!("{prefix}_double"),
                vec![input("0.1")],
                |v| matches!(v,Value::Float(f) if *f == IeeeValue::binary64(0x3fb9_9999_9999_999a)),
            );
            both(
                source,
                bare,
                &format!("{prefix}_quantity"),
                vec![input("3 m")],
                magnitude(3),
            );
        }
    });
}

#[trace("TC-3311", "FR-940-AC-86", "FR-390-AC-11", "FR-390-AC-15")]
#[test]
fn scalar_narrowing_and_quantity_operations_preserve_direction() {
    with_routes(
        "dimension Length;
         unit m : Length = rational(1,1);
         type D = Decimal[-1000,1000;0,2;exact];
         type E = Decimal[-1000,1000;0,1;nearest-even];
         function rounded using v(a: D): E pure { convert<E>(a) }
         function narrowed using v(): Rational[0,10;1,10] pure {
             let a: Rational[-20,20;1,20] = rational(-6,-4)
             in convert<Rational[0,10;1,10]>(a)
         }
         function negative using v(): Quantity<m> pure { -(6 m) }
         function scaled using v(): Quantity<m> pure { (6 m) * rational(3,2) }
         function divided using v(): Quantity<m> pure { (6 m) / rational(3,2) }",
        |source, bare| {
            both(
                source,
                bare,
                "rounded",
                vec![Value::Decimal(Decimal::new(Integer::from(-135_i64), 2))],
                decimal(-14),
            );
            both(
                source,
                bare,
                "narrowed",
                vec![],
                |v| matches!(v, Value::Rational(q) if q == &rational(3, 2)),
            );
            for (name, n) in [("negative", -6), ("scaled", 9), ("divided", 4)] {
                both(source, bare, name, vec![], magnitude(n));
            }
        },
    );
}

#[trace("TC-3311", "FR-940-AC-86", "FR-390-AC-11", "FR-390-AC-15")]
#[test]
fn scalar_fma_rounds_once_at_each_width_and_converts_to_rational() {
    with_routes(
        "type F = Float32[nearest-even];
         type G = Float64[nearest-even];
         function single using v(a: F,b: F,c: F): F pure { filament::value::ieee::fma(a,b,c) }
         function double using v(a: G,b: G,c: G): G pure { filament::value::ieee::fma(a,b,c) }
         function fraction using v(a: G): Rational[0,9;1,9] pure { convert<Rational[0,9;1,9]>(a) }",
        |source, bare| {
            // (1 + epsilon)(1 - epsilon) - 1 = -epsilon^2. A separately
            // rounded multiply erases the residual in both formats.
            let single = |bits| Value::Float(IeeeValue::binary32(bits));
            let double = |bits| Value::Float(IeeeValue::binary64(bits));
            both(
                source,
                bare,
                "single",
                vec![
                    single(0x3f80_0001),
                    single(0x3f7f_fffe),
                    single(0xbf80_0000),
                ],
                |v| matches!(v,Value::Float(f) if *f == IeeeValue::binary32(0xa880_0000)),
            );
            both(
                source,
                bare,
                "double",
                vec![
                    double(0x3ff0_0000_0000_0001),
                    double(0x3fef_ffff_ffff_fffe),
                    double(0xbff0_0000_0000_0000),
                ],
                |v| matches!(v,Value::Float(f) if *f == IeeeValue::binary64(0xb970_0000_0000_0000)),
            );
            both(
                source,
                bare,
                "fraction",
                vec![double(0x3fe8_0000_0000_0000)],
                |v| matches!(v,Value::Rational(q) if q == &rational(3,4)),
            );
        },
    );
}
