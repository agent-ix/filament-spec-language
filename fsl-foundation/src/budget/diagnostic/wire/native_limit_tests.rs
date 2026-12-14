// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original identity-limit transport, not native H/frontier authority evidence.

use alloc::string::ToString;
use filament_exact::ScalarLimits;
use ix_trace_rs::trace;
use serde_json::json;

use super::{DiagnosticCause, DiagnosticWireError};
use crate::budget::{DiagnosticGrant, DiagnosticStop};
use crate::diagnostic::LimitExceeded;
use crate::Setting;

fn grant() -> DiagnosticGrant {
    DiagnosticGrant {
        retained_bytes: 0,
        scalar_limits: ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
            projection_bytes: 0,
        },
        max_candidates: 0,
    }
}

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
#[test]
fn identity_limit_keeps_actual_wide_counter_and_own_setting_in_native_transport() {
    let required = u128::from(u64::MAX) + 17;
    let original = LimitExceeded::new(Setting::IdentityInputBytes, 23, required);
    let projected: DiagnosticCause<()> = DiagnosticCause::from_native(
        DiagnosticStop::NativeLimit(original.clone()),
        None,
        &grant(),
    )
    .expect("original native identity limit is not diagnostic grant exhaustion");
    assert!(matches!(
        projected.native_stop(),
        Some(DiagnosticStop::NativeLimit(record)) if record == &original
    ));
    let wire = serde_json::to_value(&projected).unwrap();
    assert_eq!(
        wire,
        json!({
            "type":"native-stopped", "outcome":"stopped",
            "diagnostic":{
                "code":"stage_limit_exceeded", "cause":"input-bytes-exceeded",
                "detail":{
                    "kind":"input-bytes-exceeded", "bound":"23",
                    "actual":required.to_string(), "setting":"identity.input_bytes"
                }
            }
        })
    );
    let read: DiagnosticCause<()> = serde_json::from_value(wire.clone())
        .expect("original closed native-stopped schema; no new pair");
    assert_eq!(serde_json::to_value(read).unwrap(), wire);
    assert_eq!(
        projected.catalog_pair(),
        Some(("stage_limit_exceeded", "input-bytes-exceeded"))
    );
    for name in ["kind", "bound", "actual", "setting"] {
        assert!(projected.catalog_detail_is_text(name));
    }
    assert!(!projected.catalog_detail_is_text("site"));
    assert!(projected.is_fixed_storage());
}

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
#[test]
fn identity_limit_is_distinct_from_diagnostic_budget_and_preserves_refused_originals() {
    let identity = LimitExceeded::new(Setting::IdentityInputBytes, 3, 4);
    let wrong_owner = DiagnosticStop::Budget(crate::budget::BudgetStop::Limit(identity.clone()));
    let Err((error, recovered, at)) =
        DiagnosticCause::<()>::from_native_preserving(wrong_owner, None, &grant())
    else {
        panic!("identity byte limit cannot be relabelled as diagnostic grant exhaustion");
    };
    assert_eq!(error, DiagnosticWireError::LimitSetting);
    assert!(matches!(
        recovered,
        DiagnosticStop::Budget(crate::budget::BudgetStop::Limit(record)) if record == identity
    ));
    assert_eq!(at, None);

    let actual_budget = LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, 8);
    let wrong_native = DiagnosticStop::NativeLimit(actual_budget.clone());
    let Err((error, recovered, at)) =
        DiagnosticCause::<()>::from_native_preserving(wrong_native, None, &grant())
    else {
        panic!("diagnostic storage exhaustion keeps its actual Budget owner");
    };
    assert_eq!(error, DiagnosticWireError::LimitSetting);
    assert!(matches!(
        recovered,
        DiagnosticStop::NativeLimit(record) if record == actual_budget
    ));
    assert_eq!(at, None);

    let projected =
        DiagnosticCause::<()>::from_native(DiagnosticStop::NativeLimit(identity), None, &grant())
            .expect("same native record has its owning identity-limit encoding");
    assert_eq!(
        serde_json::to_value(projected).unwrap()["type"],
        "native-stopped"
    );
}
