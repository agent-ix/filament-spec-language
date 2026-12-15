// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same call site dispatches on the concrete receiver in either arena.

use super::*;
use fsl_package::{BarePackage, BareSupply, EmitLimits, EmitRequest, V2ReadLimits};
use fsl_semantics::library::LibraryName;

#[test]
#[trace("FR-940-AC-86", "FR-390-AC-11", "FR-390-AC-15", "FR-390-AC-41")]
fn admitted_dispatch_selects_override_or_base_by_runtime_receiver() {
    let mut unit = Unit::new(Twin::Model, "");
    let current = unit.snapshot("current", "current", &POPULATION);
    let limits = V2ReadLimits::fixture();
    let emission = fsl_package::emit(&unit.package, &EmitRequest::new(EmitLimits::fixture()))
        .expect("dispatch fixture emits");
    let read = fsl_package::read_evaluation_emission(
        &unit.package,
        &emission,
        LibraryName::new(crate::TEST_PACKAGE_NAME).unwrap(),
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
    for (key, expected) in [("o2", true), ("o1", false)] {
        let observations = unit.current("V5", &current, key).unwrap();
        let (source, charges) = unit.evaluate("V5", &observations);
        let mut meter = Meter::new(UNLIMITED);
        let result = bare
            .evaluate_clause(
                &QualifiedName::unqualified("V5").unwrap(),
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
        assert_eq!(actual, charges, "self.size() = 7 for {key}");
    }
}
