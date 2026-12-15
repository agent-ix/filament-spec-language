// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same call site dispatches on the concrete receiver in either arena.

use super::*;
use fsl_package::{BarePackage, BareSupply, EmitLimits, EmitRequest, V2ReadLimits};
use fsl_semantics::library::LibraryName;

fn with_dispatch(unit: &Unit, inspect: impl FnOnce(&BarePackage<'_>)) {
    let limits = V2ReadLimits::fixture();
    let emission = fsl_package::emit(&unit.package, &EmitRequest::new(EmitLimits::fixture()))
        .expect("dispatch fixture emits");
    let read = fsl_package::read_evaluation_emission(
        &unit.package,
        &emission,
        LibraryName::new(unit.package.checked().package_name()).unwrap(),
        &unit.packages,
        limits,
        EmitLimits::fixture(),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("the original body and candidate rows are admitted");
    let admitted = read.admitted();
    let mut budget = limits.native_join_budget();
    let identities = fsl_package::identity_rows(&emission, admitted, &mut budget).unwrap();
    let equality = fsl_package::equality_witness(&emission, admitted, &mut budget).unwrap();
    let bare = BarePackage::new(admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .unwrap();
    inspect(&bare);
}

#[test]
#[trace("FR-940-AC-86", "FR-390-AC-41")]
fn a_foreign_model_guard_without_its_body_locations_refuses_dispatch() {
    // QSL-4832 owns foreign model function body locations.
    let unit = Unit::new(Twin::Model, "");
    with_dispatch(&unit, |bare| {
        let key = unit
            .package
            .checked()
            .state_clause("V5")
            .unwrap()
            .identity();
        let refusal = bare.project_state_clause(key, "V5").err().unwrap();
        assert!(
            matches!(&refusal, fsl_package::BareSelectionFailure::Unsupported(view)
            if matches!(view.reason(), fsl_package::UnsupportedReason::MissingOperationProjection { operation }
                if operation == "filament.op.model.dispatch_call")),
            "{refusal:?}"
        );
    });
}

#[test]
#[trace("FR-940-AC-86", "FR-390-AC-11", "FR-390-AC-15", "FR-390-AC-41")]
fn admitted_dispatch_selects_override_or_base_by_runtime_receiver() {
    // FR-531-AC-39's local model function captures the guard's body rows.
    let mut unit = Unit::in_package(
        Twin::Model,
        "invariant Base using P on M::Order at current { self.size() = 1 }
         invariant Twice using P on M::Order at current { self.size() = 7 and self.size() = 7 }",
        MODEL,
    );
    let current = unit.snapshot("current", "current", &POPULATION);
    with_dispatch(&unit, |bare| {
        let key = unit
            .package
            .checked()
            .state_clause("V5")
            .unwrap()
            .identity();
        let clause = bare.project_state_clause(key, "V5").unwrap();
        let projection = clause.projection();
        let attribute = (0..projection.nodes.len())
            .find(|&i| {
                matches!(
                    projection.kind(i),
                    Some(filament_checked::NodeKind::Attribute { .. })
                )
            })
            .expect("the effective precondition reads self.total");
        let location = projection
            .location(attribute)
            .expect("attribute keeps its body location");
        assert!(projection
            .located_applications()
            .any(|(at, occurrence)| at == location
                && Some(occurrence) == projection.occurrence(attribute)));
        for (clause, key, expected) in [
            ("V5", "o2", true),
            ("V5", "o1", false),
            ("Base", "o1", true),
            ("Base", "o2", false),
            ("Twice", "o2", true),
            ("Twice", "o1", false),
        ] {
            let observations = unit.current(clause, &current, key).unwrap();
            let (source, charges) = unit.evaluate(clause, &observations);
            let mut meter = Meter::new(UNLIMITED);
            let result = bare
                .evaluate_clause(
                    &QualifiedName::unqualified(clause).unwrap(),
                    &observations,
                    &mut meter,
                )
                .expect("projected call resolves its actual receiver");
            assert_eq!(holds(&source), expected);
            assert_eq!(holds(&result.evaluation.outcome), expected);
            let actual: Vec<_> = meter
                .admitted_charges()
                .iter()
                .map(|c| format!("{c:?}"))
                .collect();
            assert_eq!(actual, charges, "{clause} for {key}");
        }
    });
}
