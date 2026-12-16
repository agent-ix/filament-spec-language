// SPDX-License-Identifier: AGPL-3.0-or-later
//! Strict intake coverage for selected functions of a distinct model package.

use super::{Twin, Unit, MODEL};
use filament_contract_model::{
    CheckedPackageRefusalCause, CheckedPackageRefusalCode, CheckedPackageV2,
    CheckedPackageV2ReadResult,
};
use fsl_package::{EmitLimits, EmitRequest, V2ReadLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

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
    let original = CheckedPackageV2::read(bytes, limits.for_ir(), emission.evidence());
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
            CheckedPackageV2::read(&bytes, limits.for_ir(), emission.evidence())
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
