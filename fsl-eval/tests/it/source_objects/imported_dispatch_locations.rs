// SPDX-License-Identifier: AGPL-3.0-or-later
//! Strict intake coverage for selected functions of a distinct model package.

use crate::support::route;
use super::{holds, reader_dispatch::with_dispatch, Twin, Unit, MODEL, POPULATION, UNLIMITED};
use filament_contract_model::{
    CheckedPackageRefusalCause, CheckedPackageRefusalCode, CheckedPackageV2,
    CheckedPackageV2ReadResult,
};
use filament_semantic_value::location::ExpressionOwner;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::{EmitLimits, EmitRequest, V2ReadLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[test]
#[trace("FR-390-AC-11", "FR-390-AC-41", "FR-940-AC-86")]
fn different_receivers_select_the_imported_base_and_override() {
    let mut unit = Unit::new(
        Twin::Model,
        "invariant Base using P on M::Order at current { self.size() = 1 }",
    );
    assert_ne!(unit.package.checked().package_name(), MODEL);
    let current = unit.snapshot("current", "current", &POPULATION);
    with_dispatch(&unit, |bare| {
        let tables = &bare.package().checked_term_data().unwrap().dispatch_tables;
        let functions: std::collections::BTreeSet<_> = tables
            .iter()
            .flat_map(|table| &table.candidates)
            .filter(|candidate| candidate.selected_operation.operation.as_ref() == "size")
            .map(|candidate| &candidate.operation_body)
            .collect();
        assert_eq!(functions.len(), 2);
        assert!(functions
            .iter()
            .all(|function| function.package.as_ref() == MODEL));

        for (clause, receiver, expected) in [
            ("Base", "o1", true),
            ("Base", "o2", false),
            ("V5", "o1", false),
            ("V5", "o2", true),
        ] {
            let observations = unit.current(clause, &current, receiver).unwrap();
            let (source, source_charges) = unit.evaluate(clause, &observations);
            let name = QualifiedName::unqualified(clause, &route::bounds(), &route::builder(route::STORAGE_BYTES)).unwrap();
            let meter_bounds = route::bounds();
            let mut meter = route::root(&meter_bounds);
            meter.enable_charge_capture(256, 256);
            let result = bare
                .evaluate_clause(&name, &observations, &mut meter)
                .expect("the admitted dispatch runs")
                .evaluation;
            assert_eq!(holds(&source), expected, "source {clause} for {receiver}");
            assert_eq!(
                holds(&result.outcome),
                expected,
                "package {clause} for {receiver}"
            );
            let package_charges: Vec<_> = meter
                .admitted_charges()
                .iter()
                .map(|charge| format!("{charge:?}"))
                .collect();
            assert_eq!(package_charges, source_charges, "{clause} for {receiver}");
        }
    });
}

#[test]
#[trace("FSpec-FR-322-AC-678", "FR-390-AC-41")]
fn removing_all_foreign_body_or_guard_rows_names_the_exact_function() {
    let unit = Unit::new(
        Twin::Model,
        "body LocatedBase using P on M::Order::scaled(n) { n + 2 }
         body LocatedOverride using P on M::Sub::scaled(m) { m + 1 }
         invariant Located using P on M::Order at current { self.scaled(3) = 4 }",
    );
    assert_ne!(unit.package.checked().package_name(), MODEL);
    let emission = fsl_package::emit(&unit.package, &EmitRequest::new(EmitLimits::fixture()))
        .expect("foreign selected functions emit");
    let bytes = emission.package().bytes();
    let limits = V2ReadLimits::fixture();
    let mut evidence = emission.evidence().clone();
    for (identity, document) in unit.packages.iter() {
        evidence
            .insert_domain_package_document(identity.as_str(), document.to_json_bytes())
            .expect("the selected model is supplied with its original identity");
    }
    let original = CheckedPackageV2::read(bytes, limits.for_ir(), &evidence);
    assert!(
        matches!(&original, CheckedPackageV2ReadResult::Admitted(_)),
        "the unmodified emission admits: {original:?}"
    );
    let base: Value = serde_json::from_slice(bytes).expect("checked package JSON");
    for member in ["operation_body", "effective_precondition"] {
        let mut wire = base.clone();
        let data = &mut wire["checked_term_data"];
        let selected = data["selected_function_names"]
            .as_array()
            .expect("function names");
        let function = data["dispatch_tables"]
            .as_array()
            .expect("dispatch tables")
            .iter()
            .flat_map(|table| table["candidates"].as_array().expect("candidates"))
            .filter_map(|candidate| candidate.get(member))
            .find(|function| {
                function["package"] == MODEL
                    && data["body_locations"]
                        .as_array()
                        .expect("body locations")
                        .iter()
                        .any(|row| row["location"]["origin"]["function"] == **function)
            })
            .unwrap_or_else(|| panic!("a foreign {member} has a located term"))
            .clone();
        let name = selected
            .iter()
            .find(|row| row["function"] == function)
            .expect("the same full function key has an independent checker name")["name"]
            .as_str()
            .expect("a checker name")
            .to_owned();
        let locations = data["body_locations"]
            .as_array_mut()
            .expect("body locations");
        let original_count = locations.len();
        locations.retain(|row| row["location"]["origin"]["function"] != function);
        assert!(locations.len() < original_count);
        let mut previous = None;
        let mut ordinal = 0;
        for row in locations {
            let key = (row["application"].clone(), row["occurrence"].clone());
            if previous.as_ref() != Some(&key) {
                previous = Some(key);
                ordinal = 0;
            }
            row["term_ordinal"] = json!(ordinal);
            ordinal += 1;
        }

        let bytes = serde_json::to_vec(&wire).expect("the changed package serializes");
        let CheckedPackageV2ReadResult::Refused(refusal) =
            CheckedPackageV2::read(&bytes, limits.for_ir(), &evidence)
        else {
            panic!("strict intake requires all locations of the selected {member}");
        };
        assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidPackage);
        assert_eq!(
            refusal.cause,
            Some(CheckedPackageRefusalCause::InvalidValue)
        );
        assert_eq!(
            refusal.selected_function_name.as_deref(),
            Some(name.as_str())
        );
        assert_eq!(
            serde_json::to_value(&refusal.locus).expect("the function key serializes"),
            function
        );
        assert_eq!(
            refusal.loci[0].path.as_ref().map(|path| path.as_str()),
            Some("/checked_term_data/body_locations")
        );
    }
}

#[test]
#[trace("FSpec-FR-322-AC-678", "FR-940-AC-86")]
fn selected_imported_body_rounding_keeps_the_original_location() {
    let mut unit = Unit::new(
        Twin::Model,
        "body RoundBase using P on M::Order::scaled(n) { 1 }
         body RoundOverride using P on M::Sub::scaled(m) {
             let input: Decimal[0, 1000; 3, 3; exact] = decimal(335, 3) in
             let rounded: Decimal[0, 100; 2, 2; nearest-even] =
                 convert<Decimal[0, 100; 2, 2; nearest-even]>(input)
             in m + 1
         }
         invariant Rounded using P on M::Order at current { self.scaled(3) = 4 }",
    );
    let current = unit.snapshot("current", "current", &POPULATION);
    let observations = unit.current("Rounded", &current, "o2").unwrap();
    let name = QualifiedName::unqualified("Rounded", &route::bounds(), &route::builder(route::STORAGE_BYTES)).unwrap();
    let source = unit
        .package
        .evaluate_clause(&name, &observations, &mut route::root(&route::bounds()))
        .expect("the source clause runs")
        .evaluation;
    assert!(holds(&source.outcome));
    let [loss] = source.losses.as_slice() else {
        panic!("one rounding loss in the source body");
    };
    assert!(matches!(
        &loss.location.origin,
        ExpressionOwner::Body { function, .. } if function == "ix://test/orders/Sub/scaled"
    ));
    with_dispatch(&unit, |bare| {
        let evaluation = bare
            .evaluate_clause(&name, &observations, &mut route::root(&route::bounds()))
            .expect("the package clause runs")
            .evaluation;
        assert!(holds(&evaluation.outcome));
        let [actual] = evaluation.losses.as_slice() else {
            panic!("one rounding loss in the package body");
        };
        assert_eq!(actual.location, loss.location);
        assert_eq!(actual.loss, loss.loss);
    });
}
