// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use fsl_foundation::budget::DiagnosticGrant;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::super::intake_with_bytes;

fn grant(cap: u64) -> Value {
    let count = cap.to_string();
    json!({
        "retained_bytes": count,
        "scalar_limits": {
            "integer_bits": count, "decimal_digits": count, "scale_expansion": count,
            "text_input_bytes": count, "text_scalars": count, "normalized_scalars": count,
            "unit_edges": count, "value_occurrences": count
        },
        "expansion_limits": {"max_candidates": count}
    })
}

fn document(package: bool, grant: Value) -> Value {
    let mut request = json!({"items": [], "diagnostics": {"load_buffering": grant}});
    if package {
        request["package"] = json!({"directory": "not-provisioned-handoff"});
    } else {
        request["program"] = json!({"source": {
            "file": "not-provisioned.native", "authority": "test",
            "identity": "diagnostic-intake", "document": "Diagnostics", "formal_revision": 1
        }});
    }
    json!({"format": "native-analyze/1", "request": request})
}

#[trace("FR-226-AC-13", "FSpec-FR-520-AC-11")]
#[test]
fn source_and_package_request_readers_retain_explicit_exact_diagnostic_caps() {
    for package in [false, true] {
        for cap in [0, u64::MAX] {
            let original = grant(cap);
            let encoded = serde_json::to_vec(&document(package, original.clone())).unwrap();
            let read: wire::AnalyzeRequest = super::super::request(&encoded).unwrap();
            let grant: DiagnosticGrant = read.diagnostics.unwrap().load_buffering;
            assert_eq!(serde_json::to_value(grant).unwrap(), original);
            assert_eq!(grant.scalar_limits.value_occurrences, cap);
            assert_eq!(grant.retained_bytes, cap);
            assert_eq!(grant.max_candidates, cap);
            assert_eq!(read.package.is_some(), package);
            assert_eq!(read.program.is_some(), !package);
            let mut intake = intake_with_bytes(
                Path::new("/not-provisioned-diagnostic-intake"),
                FileCounts {
                    programs: usize::from(!package),
                    models: 0,
                    observations: 0,
                    extensions: 0,
                },
                RunLimits::default().dependent_bytes,
            )
            .unwrap();
            let members = read_run_members(&read, &mut intake, &CommandLimits::analyze()).unwrap();
            assert_eq!(members.limits.diagnostics, Some(grant));
        }
    }
}

#[trace("FR-226-AC-13", "FSpec-FR-520-AC-11")]
#[test]
fn malformed_diagnostic_caps_refuse_before_source_or_package_intake() {
    // A grant that still names a counter that bounds no value refuses too.
    let mut removed = grant(1);
    removed["scalar_limits"]["unknown_setting"] = json!("1");
    let bounds = route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        &Cancel::new(),
    );
    let exec = route_exec(&bounds);
    for package in [false, true] {
        for (pointer, bad, member) in [
            (
                "/scalar_limits/value_occurrences",
                json!(0),
                "value_occurrences",
            ),
            ("/retained_bytes", json!(null), "retained_bytes"),
            (
                "/expansion_limits/max_candidates",
                json!("18446744073709551616"),
                "max_candidates",
            ),
            ("", removed.clone(), "unknown_setting"),
        ] {
            let mut value = grant(1);
            *value.pointer_mut(pointer).unwrap() = bad;
            let bytes = serde_json::to_vec(&document(package, value)).unwrap();
            let Err(cause) = read(
                Path::new("/not-provisioned-diagnostic-intake"),
                &bytes,
                RunLimits::default(),
                &CommandLimits::analyze(),
                super::super::request_shape::Family::Analyze,
                &exec,
            ) else {
                panic!("a malformed diagnostic cap cannot reach acquisition");
            };
            assert_eq!(cause.code(), fsl_foundation::Code::InvalidRequest);
            let detail = format!("{cause:?}");
            assert!(
                detail.contains("diagnostics") && detail.contains(member),
                "{detail}"
            );
        }
    }
}
