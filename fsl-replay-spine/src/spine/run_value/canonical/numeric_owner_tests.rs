// SPDX-License-Identifier: AGPL-3.0-or-later
//! Both canonical consumers use Exact's one finite-binary64 JSON owner.

use super::*;
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use ix_trace_rs::trace;

#[trace("FSpec-FR-181-AC-26")]
#[test]
fn canonical_json_numeric_admission_matches_the_bounded_oracle_and_single_exact_owner() {
    let types = TypeEnvironment::new(Vec::new(), Vec::new()).unwrap();
    let forms = Forms::new(&types, &[]);
    for (text, admitted) in [
        ("[]", true),
        (r#"{"a":1.0}"#, false),
        ("1.5", true),
        ("1e+30", true),
        ("1e999", false),
        ("1.0", false),
        (r#"{"$serde_json::private::Number":"1.5"}"#, true),
    ] {
        let form = json!({"type":"json_object", "value":text});
        for oracle in [false, true] {
            let run = std::sync::Mutex::new(
                SuppliedRun::new(SuppliedLimits::default(), filament_exact::Cancel::new()).unwrap(),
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
