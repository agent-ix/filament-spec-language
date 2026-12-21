// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-286: a kernel bound stop is one `stopped` cause carrying the common
//! stop-record fields, and never a verdict.

use filament_exact::{LimitKind, Needed, PhysicalStop, Stop, StorageClass};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::DiagnosticCause;
use crate::budget::{BudgetStop, DiagnosticGrant, DiagnosticStop};

fn grant() -> DiagnosticGrant {
    DiagnosticGrant {
        retained_bytes: 1 << 20,
        scalar_limits: crate::budget::diagnostic::tests::limits(),
        max_candidates: 0,
    }
}

fn written(stop: Stop) -> Value {
    let cause: DiagnosticCause<Value> = DiagnosticCause::from_native(
        DiagnosticStop::Budget(BudgetStop::Kernel(stop)),
        None,
        &grant(),
    )
    .expect("a bound stop has a wire form");
    serde_json::to_value(cause).expect("serializes")
}

#[trace("FR-286-AC-5", "FSpec-FR-331-AC-80")]
#[test]
fn a_value_limit_stop_is_one_stopped_cause_with_its_setting_bound_and_needed() {
    let wire = written(Stop::ValueLimit {
        limit: LimitKind::IntegerBits,
        bound: 64,
        needed: Needed::AtLeast(100),
    });
    assert_eq!(
        wire,
        json!({
            "type": "stopped",
            "cause": "value-limit",
            "setting": "value.integer_bits",
            "bound": "64",
            "needed": {"kind": "at-least", "amount": "100", "unit": "bits"},
            "location": null,
            "call_stack": null,
            "position": null,
        })
    );
    let read: DiagnosticCause<Value> = serde_json::from_value(wire.clone()).expect("reads back");
    assert_eq!(serde_json::to_value(read).unwrap(), wire);
}

#[trace("FR-286-AC-5", "FSpec-FR-331-AC-80")]
#[test]
fn a_workspace_stop_names_the_diagnostic_storage_setting_and_an_unrepresentable_need() {
    let wire = written(Stop::Physical(PhysicalStop::WorkspaceLimit {
        class: StorageClass::Workspace,
        bound: 4096,
        requested: Needed::Unrepresentable,
    }));
    assert_eq!(wire["type"], "stopped");
    assert_eq!(wire["cause"], "storage-limit");
    assert_eq!(wire["setting"], "analysis.retained_bytes");
    assert_eq!(wire["bound"], "4096");
    assert_eq!(
        wire["needed"],
        json!({"kind": "unrepresentable", "amount": null, "unit": "bytes"})
    );
}

#[trace("FR-286-AC-5", "FSpec-FR-331-AC-80")]
#[test]
fn a_stopped_cause_outside_the_closed_vocabulary_is_refused() {
    for wire in [
        json!({"type":"stopped","cause":"verdict","setting":"x","bound":"1",
               "needed":null,"location":null,"call_stack":null,"position":null}),
        json!({"type":"stopped","cause":"value-limit","setting":null,"bound":null,
               "needed":null,"location":null,"call_stack":null,"position":null}),
        json!({"type":"stopped","cause":"value-limit","setting":"value.integer_bits","bound":"1",
               "needed":{"kind":"exact","amount":null,"unit":"bits"},
               "location":null,"call_stack":null,"position":null}),
        json!({"type":"stopped","cause":"cancelled","setting":null,"bound":null,
               "needed":null,"location":null,"call_stack":null,"position":null,"limit":"x"}),
    ] {
        assert!(
            serde_json::from_value::<DiagnosticCause<Value>>(wire.clone()).is_err(),
            "{wire}"
        );
    }
    let cancelled = json!({"type":"stopped","cause":"cancelled","setting":null,"bound":null,
        "needed":null,"location":null,"call_stack":null,"position":null});
    assert!(serde_json::from_value::<DiagnosticCause<Value>>(cancelled).is_ok());
}
