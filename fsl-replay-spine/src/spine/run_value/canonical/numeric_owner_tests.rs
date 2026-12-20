// SPDX-License-Identifier: AGPL-3.0-or-later
//! Both canonical consumers use Exact's one finite-binary64 JSON owner.

use super::*;
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use ix_trace_rs::trace;

#[trace("FSpec-FR-181-AC-26")]
#[test]
fn canonical_json_numeric_admission_matches_the_bounded_oracle_and_single_exact_owner() {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let types = TypeEnvironment::bounded(
        Vec::new(),
        Vec::new(),
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        &bounds,
        exec.storage().budget(),
    )
    .unwrap();
    let forms = Forms::new(&types, &[], &exec);
    for (text, canonical, admitted) in [
        ("[]", Some("[]"), true),
        (r#"{"a":1.0}"#, Some(r#"{"a":1}"#), false),
        ("1.5", Some("1.5"), true),
        ("1e+30", Some("1e+30"), true),
        ("1e999", None, false),
        ("1.0", Some("1"), false),
        (
            r#"{"$serde_json::private::Number":"1.5"}"#,
            Some(r#"{"$serde_json::private::Number":"1.5"}"#),
            true,
        ),
        ("1e-24", Some("1e-24"), true),
        ("5e-324", Some("5e-324"), true),
        (
            "1.7976931348623157e+308",
            Some("1.7976931348623157e+308"),
            true,
        ),
        ("-0", Some("0"), false),
        (
            "1.00000000000000011102230246251565404236316680908203125",
            Some("1"),
            false,
        ),
        (
            "1.00000000000000033306690738754696212708950042724609375",
            Some("1.0000000000000004"),
            false,
        ),
    ] {
        let owned = JsonObject::from_json_text(text, &bounds, exec.storage().budget());
        match canonical {
            Some(expected) => assert_eq!(owned.unwrap().canonical_text(), expected),
            None => assert!(matches!(
                owned,
                Err(filament_exact::Stop::Semantic(_))
            )),
        }
        let form = json!({"type":"json_object", "value":text});
        for oracle in [false, true] {
            let run = std::sync::Mutex::new(
                SuppliedRun::new(
                    SuppliedLimits::default(),
                    bounds.clone(),
                    filament_exact::StorageBudget::new(
                        filament_exact::StorageClass::Builder,
                        crate::route::DEFAULT_BUILDER_BYTES,
                    ),
                )
                .unwrap(),
            );
            let mut position = Position {
                argument: 0,
                next: 0,
                run: &run,
            };
            let result = if oracle {
                forms.oracle_canonical_input(
                    &form,
                    &ValueType::JsonObject,
                    &mut Path::new(),
                    &mut position,
                )
            } else {
                forms.canonical_input(
                    &form,
                    &ValueType::JsonObject,
                    &mut Path::new(),
                    &mut position,
                )
            };
            if admitted {
                assert_eq!(
                    result.unwrap_or_else(|failure| panic!("{text}, oracle={oracle}: {failure:?}")),
                    json!({"kind":"json_object", "text":text})
                );
            } else {
                let Err(ReadStop::Defect(error)) = result else {
                    panic!(
                        "nonfinite/noncanonical {text} remains an input defect, oracle={oracle}"
                    );
                };
                assert_eq!(error.code, Code::InvalidRuntimeInput);
                assert_eq!(error.cause, "invalid-value");
                assert_eq!(error.path, "");
            }
        }
    }
}
