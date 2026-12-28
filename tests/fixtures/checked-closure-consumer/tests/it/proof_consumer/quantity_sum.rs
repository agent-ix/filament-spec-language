// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_exact::{Quantity, Rational, SemanticStop, Undefined};
use fsl_package::{BarePackage, BareSupply, EvaluationWitnessSupplier, SourceWitnessSupplier};
use fsl_proof_ir::term::Cause;

#[test]
#[trace(
    "FSpec-FR-840-AC-1",
    "FSpec-FR-840-AC-6",
    "FSpec-FR-142-AC-34",
    "FSpec-FR-142-AC-35",
    "FSpec-FR-142-AC-37",
    "FSpec-FR-142-AC-38"
)]
fn generated_quantity_sums_use_original_units_and_settle_each_carrier() {
    let (bounds, storage) = execution();
    let cases: &[(&str, &[(i64, i64)], (i64, i64))] = &[
        ("Quantity<m>", &[(2, 3), (1, 3)], (1, 1)),
        (
            "Quantity<m, Int[-5, 5]>",
            &[(2, 1), (-1, 1), (3, 1)],
            (4, 1),
        ),
        (
            "Quantity<m, Decimal[-500, 500; 2, 2; nearest-even]>",
            &[(5, 4), (5, 2)],
            (15, 4),
        ),
        (
            "Quantity<m, Rational[-3, 7; 1, 12]>",
            &[(1, 4), (1, 3)],
            (7, 12),
        ),
    ];
    for &(ty, inputs, expected) in cases {
        let source = format!(
            r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
dimension Length;
unit m : Length = rational(1, 1);
type N = {ty};
function total using v(items: Sequence<N>[0, 3]): N pure {{ sum<N>(x in items: x) }}
"#
        );
        let emitted = emit_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
        let read = || match read_checked_package(
            emitted.package().bytes(),
            CheckedPackageReadLimits::bounded(),
            emitted.evidence(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            outcome => panic!("the strict reader admits the original quantity sum: {outcome:?}"),
        };
        let package = read();
        let emission = emitted.shared_emission();
        let rows = fsl_package::identity_rows(emission, &package, &bounds, &storage).unwrap();
        let equality =
            fsl_package::equality_witness(emission, &package, &bounds, &storage).unwrap();
        let bare = BarePackage::new(&package)
            .with_supply(
                BareSupply {
                    identities: &rows,
                    equality: Some(&equality),
                },
                &bounds,
                &storage,
            )
            .unwrap();
        let units = bare.admitted_unit_world(&bounds, &storage).unwrap();
        let identities = SourceWitnessSupplier::new(emission)
            .supply(&package, &bounds, &storage)
            .unwrap()
            .identities
            .unwrap();
        let missing = try_with_generated_goal(
            &package,
            OriginalTypes {
                identities: &identities,
                nominal: None,
                quantity_scope: None,
            },
            &bounds,
            &storage,
            |_, _| panic!("this checked Sum owes its original unit world"),
        );
        assert_eq!(missing, Err(DiagnosticCode::MissingMember));
        let other = read();
        let other_identities = SourceWitnessSupplier::new(emission)
            .supply(&other, &bounds, &storage)
            .unwrap()
            .identities
            .unwrap();
        let foreign = try_with_generated_goal(
            &other,
            OriginalTypes {
                identities: &other_identities,
                nominal: None,
                quantity_scope: Some(&units),
            },
            &bounds,
            &storage,
            |_, _| panic!("equal package bytes cannot lend a foreign unit world"),
        );
        assert_eq!(foreign, Err(DiagnosticCode::ForeignOwner));

        with_generated_goal(
            &package,
            OriginalTypes {
                identities: &identities,
                nominal: None,
                quantity_scope: Some(&units),
            },
            &bounds,
            &storage,
            |goal, _| {
                let magnitude = |(numerator, denominator): (i64, i64)| {
                    Rational::from_parts(
                        &Integer::from(numerator),
                        &Integer::from(denominator),
                        &bounds,
                        &storage,
                    )
                    .unwrap()
                };
                let output = goal.program().site(goal.site()).unwrap().read().domain();
                let expected_unit = match output {
                    ValueType::Quantity(unit) => unit,
                    ValueType::CarriedQuantity(carried) => carried.unit(),
                    _ => panic!("the output has its checked unit"),
                };
                let run = |inputs: &[(i64, i64)]| {
                    goal.evaluate_observing(
                        |_, site| {
                            let ValueType::Collection(domain) = site.read().domain() else {
                                panic!("the original argument is a sequence");
                            };
                            let values = inputs
                                .iter()
                                .map(|input| {
                                    Value::Quantity(Quantity::new(
                                        magnitude(*input),
                                        expected_unit.clone(),
                                    ))
                                })
                                .collect();
                            // The native sum fixture uses form for its carrier values:
                            // Exact's plain element constructor cannot admit carried quantities.
                            let filament_exact::Outcome::Completed(value) =
                                filament_exact::form(domain, values, &bounds, &storage)
                            else {
                                panic!("the original sequence retains its elements");
                            };
                            Eval::Val(value, ())
                        },
                        |_, _| panic!("the quantity sum must not record any loss"),
                    )
                    .unwrap()
                };
                for (input, expected) in [(inputs, expected), (&[][..], (0, 1))] {
                    let result = run(input);
                    let Eval::Val(GoalValue::Defined(Value::Quantity(actual)), ()) = result else {
                        panic!("{ty} sum must complete: {result:?}");
                    };
                    assert_eq!(actual.unit(), expected_unit);
                    assert_eq!(actual.magnitude(), &magnitude(expected));
                }
                if ty == "Quantity<m, Int[-5, 5]>" {
                    assert!(matches!(run(&[(3, 1), (3, 1), (-2, 1)]),
                        Eval::Undefined(site, Cause::Semantic(_, SemanticStop::Undefined(Undefined::SumOutOfDomain)))
                            if site == goal.site()
                    ));
                }
            },
        );
    }
}
