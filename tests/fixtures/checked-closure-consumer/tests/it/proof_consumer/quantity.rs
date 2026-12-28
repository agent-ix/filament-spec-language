// SPDX-License-Identifier: AGPL-3.0-or-later
//! Match the checked quantity's unit conversion and observed carrier loss.

use super::*;
use filament_exact::{Quantity, Rational};
use fsl_package::{BarePackage, BareSupply, EvaluationWitnessSupplier, SourceWitnessSupplier};
use fsl_proof_ir::law::ScalarObservation;

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_quantity_conversion_uses_original_units_and_observes_carrier_loss() {
    let (bounds, storage) = execution();
    for (target, numerator, denominator, expects_loss) in [
        ("Quantity<m>", 127_i64, 5000_i64, false),
        (
            "Quantity<m, Decimal[-100, 100; 2, 2; nearest-even]>",
            3,
            100,
            true,
        ),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             dimension Length;\n\
             unit m : Length = rational(1, 1);\n\
             unit inch : Length = rational(127, 5000) * m;\n\
             function place using v(input: Quantity<inch>): {target} pure {{ convert<{target}>(input) }}"
        );
        let compiled = compile_fixture(&source, None, &bounds, &storage);
        let package = read_fixture(&compiled, None);
        let emission = compiled.package().shared_emission();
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
        let types = OriginalTypes {
            identities: &identities,
            nominal: None,
            quantity_scope: Some(&units),
            type_environment: None,
        };
        let independent = read_fixture(&compiled, None);
        let independent_identities = SourceWitnessSupplier::new(emission)
            .supply(&independent, &bounds, &storage)
            .unwrap()
            .identities
            .unwrap();
        assert!(!units.belongs_to(&independent));
        assert_eq!(
            try_with_generated_goal(
                &independent,
                OriginalTypes {
                    identities: &independent_identities,
                    nominal: None,
                    quantity_scope: Some(&units),
                    type_environment: None,
                },
                &bounds,
                &storage,
                |_, _| panic!("an independently admitted package cannot borrow this unit world"),
            ),
            Err(DiagnosticCode::ForeignOwner)
        );
        with_generated_goal(&package, types, &bounds, &storage, |goal, _| {
            let mut events = Vec::new();
            let result = goal
                .evaluate_observing(
                    |_, site| {
                        let ValueType::Quantity(unit) = site.read().domain() else {
                            panic!("the original input has its authored inch type");
                        };
                        Eval::Val(
                            Value::Quantity(Quantity::new(
                                Rational::from_parts(
                                    &Integer::one(),
                                    &Integer::one(),
                                    &bounds,
                                    &storage,
                                )
                                .unwrap(),
                                unit.clone(),
                            )),
                            (),
                        )
                    },
                    |site, event| {
                        events.push((site, event));
                        Ok(())
                    },
                )
                .unwrap();
            let Eval::Val(GoalValue::Defined(Value::Quantity(value)), ()) = result else {
                panic!("the original conversion must finish");
            };
            let expected = Rational::from_parts(
                &Integer::from(numerator),
                &Integer::from(denominator),
                &bounds,
                &storage,
            )
            .unwrap();
            assert_eq!(value.magnitude(), &expected);
            let domain = goal.program().site(goal.site()).unwrap().read().domain();
            let expected_unit = match domain {
                ValueType::Quantity(unit) => unit,
                ValueType::CarriedQuantity(carried) => carried.unit(),
                other => panic!("the original placement target is a quantity: {other:?}"),
            };
            assert_eq!(value.unit(), expected_unit);
            if expects_loss {
                let [(reached, ScalarObservation::DecimalLoss(_))] = events.as_slice() else {
                    panic!("the rounded native placement must retain one DecimalLoss");
                };
                assert_eq!(*reached, goal.site());
            } else {
                assert!(events.is_empty());
            }
        });
    }
}
