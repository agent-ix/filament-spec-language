// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2049: the Required-row check. The Required marker and the recorded
//! refusal with its ticket key are the standard's published data; the cases
//! below pass slices of that same typed shape.

use filament_specification::{
    CapabilityClass, ConformancePolicyBinding, CorpusConsumerType, CorpusSubject,
    InventoryCapability, TicketKey, UnsupportedVectorPolicy,
};
use ix_trace_rs::trace;
use xtask::qualify::{check_required_rows, ExecutedVector, RequiredRowFailure};

const REQUIRED: InventoryCapability<'static> = InventoryCapability {
    id: "V1-X-001",
    class: CapabilityClass::Required,
};
const INTEGRITY: InventoryCapability<'static> = InventoryCapability {
    id: "V1-X-002",
    class: CapabilityClass::Integrity,
};

fn binding(capability: &'static str, vector: &'static str) -> ConformancePolicyBinding<'static> {
    ConformancePolicyBinding {
        corpus: "proposals/conformance-corpus-v1/fixtures/complete-v1.json",
        vector_id: vector,
        capability_id: capability,
        subject: CorpusSubject {
            consumer_type: CorpusConsumerType::Language,
            operation: "compile",
        },
        policy: UnsupportedVectorPolicy::RequiredException {
            ticket: TicketKey::parse("QSL-1946").unwrap(),
        },
    }
}

fn executed(capability: &'static str, unsupported: bool) -> ExecutedVector<'static> {
    ExecutedVector {
        vector_id: "VEC-1",
        capability_id: capability,
        engine_unsupported: unsupported,
    }
}

#[trace("FR-351-AC-5")]
#[test]
fn an_unsupported_outcome_on_a_required_row_without_a_ticket_fails() {
    let failures = check_required_rows(&[REQUIRED], &[], &[executed("V1-X-001", true)]);
    assert_eq!(
        failures,
        vec![RequiredRowFailure::UnsupportedWithoutTicket {
            capability: "V1-X-001".into(),
            vector: "VEC-1".into(),
        }]
    );
}

#[trace("FR-351-AC-5")]
#[test]
fn the_same_outcome_with_the_recorded_ticket_passes() {
    let bindings = [binding("V1-X-001", "VEC-1")];
    assert!(check_required_rows(&[REQUIRED], &bindings, &[executed("V1-X-001", true)]).is_empty());
}

#[trace("FR-351-AC-5")]
#[test]
fn a_recorded_refusal_the_engine_no_longer_produces_fails() {
    let bindings = [binding("V1-X-001", "VEC-1")];
    let failures = check_required_rows(&[REQUIRED], &bindings, &[executed("V1-X-001", false)]);
    assert_eq!(
        failures,
        vec![RequiredRowFailure::StaleRecordedRefusal {
            capability: "V1-X-001".into(),
            vector: "VEC-1".into(),
            ticket: "QSL-1946".into(),
        }]
    );
}

#[trace("FR-351-AC-5")]
#[test]
fn only_required_rows_in_the_run_are_judged() {
    // An Integrity row may refuse; a binding for a vector the run did not
    // execute is neither confirmed nor stale.
    let bindings = [binding("V1-X-001", "VEC-9")];
    let run = [executed("V1-X-002", true), executed("V1-X-001", true)];
    let failures = check_required_rows(&[REQUIRED, INTEGRITY], &bindings, &run);
    assert_eq!(failures.len(), 1, "{failures:?}");
    assert!(matches!(
        failures[0],
        RequiredRowFailure::UnsupportedWithoutTicket { .. }
    ));
}
