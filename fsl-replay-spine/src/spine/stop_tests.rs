// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bound, the deadline, a cancellation or a storage limit stops a value
//! read; it is never a defect of the argument and never a value.

use super::run_value::{Forms, ReadStop};
use super::RunRefusal;
use crate::route::{route_bounds, route_exec, test_limits};
use filament_exact::{
    Cancel, CancelCause, StorageBudget, StorageClass, Value, ValueLimits, ValueType,
};
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_foundation::exec::{Exec, StorageOwner};
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;
use serde_json::json;

fn types() -> TypeEnvironment {
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    TypeEnvironment::bounded(
        Vec::new(),
        Vec::new(),
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        &bounds,
        exec.storage().budget(),
    )
    .expect("the empty environment is valid")
}

fn read_integer(exec: &Exec, digits: &str) -> Result<Value, ReadStop> {
    let types = types();
    Forms::new(&types, &[], exec).read(&json!({ "integer": digits }), &ValueType::Integer)
}

fn refusal(stop: ReadStop) -> RunRefusal {
    match stop {
        ReadStop::Refusal(refusal) => *refusal,
        other => panic!("expected a refusal that stopped the read, got {other:?}"),
    }
}

/// A front-end stage failure keeps cancellation, a raw kernel stop and a
/// fault in distinct typed outcomes instead of inventing compile refusals.
#[trace("FR-276-AC-5", "FR-285-AC-3")]
#[test]
fn front_end_refusal_or_fault_preserves_each_stop_kind() {
    use super::{refusal_or_fault, FrontEndFailure, FrontEndStop};
    use filament_exact::{CancelCause, PhysicalStop, Stop};
    use fsl_foundation::diagnostic::StageFailure;

    let cancelled: FrontEndFailure = StageFailure::Cancelled(CancelCause::Deadline);
    assert!(matches!(
        refusal_or_fault(cancelled),
        Err(FrontEndStop::Cancelled(CancelCause::Deadline))
    ));

    let kernel_stop = Stop::Physical(PhysicalStop::Allocation {
        requested_bytes: 17,
    });
    let stopped: FrontEndFailure = StageFailure::Stopped(kernel_stop.clone());
    assert!(matches!(
        refusal_or_fault(stopped),
        Err(FrontEndStop::Kernel(actual)) if actual == kernel_stop
    ));

    let fault = filament_semantic_value::catalog::InternalFault::new("S2", "fixture-fault");
    let failed: FrontEndFailure = StageFailure::Fault(fault.clone());
    assert!(matches!(
        refusal_or_fault(failed),
        Err(FrontEndStop::Fault(actual)) if actual == fault
    ));
}

/// An integer at the digit limit reads; one digit more stops the read with the
/// value limit, the bound and the size needed.
#[trace("FR-286-AC-5")]
#[test]
fn an_integer_one_digit_over_the_limit_stops_the_read_and_one_at_it_reads() {
    let limits = ValueLimits {
        decimal_digits: 5,
        ..test_limits()
    };
    let bounds = route_bounds(limits, &Cancel::new());
    let exec = route_exec(&bounds);
    assert!(matches!(
        read_integer(&exec, "12345"),
        Ok(Value::Integer(_))
    ));
    let RunRefusal::Stopped(record) = refusal(read_integer(&exec, "123456").unwrap_err()) else {
        panic!("a value past its limit stops the read")
    };
    assert_eq!(record.cause, StopCause::ValueLimit);
    assert_eq!(record.setting, Some("value.decimal_digits"));
    assert_eq!(record.bound, Some(5));
}

/// A cancellation or deadline observed by the read keeps its observed cause and
/// is not an `invalid-value` defect of the argument.
#[trace("FR-286-AC-5")]
#[test]
fn a_cancelled_read_keeps_its_cause_and_is_not_an_argument_defect() {
    for cause in [CancelCause::Deadline, CancelCause::Requested] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let bounds = route_bounds(test_limits(), &cancel);
        let exec = route_exec(&bounds);
        let stop = read_integer(&exec, "7").unwrap_err();
        assert!(
            matches!(refusal(stop), RunRefusal::Cancelled(observed) if observed == cause),
            "{cause:?}"
        );
    }
}

/// A route whose storage owner cannot hold the value's limbs stops with the
/// storage limit it names, not with a defect of the argument.
#[trace("FR-286-AC-5")]
#[test]
fn a_read_past_its_storage_owner_stops_with_the_storage_limit() {
    let bounds = route_bounds(test_limits(), &Cancel::new());
    let exec = Exec::route_root(
        &bounds,
        StorageOwner::new(
            StorageBudget::new(StorageClass::Builder, 0),
            "storage.builder_bytes",
        ),
    );
    let wide = "9".repeat(60);
    let RunRefusal::Stopped(record) = refusal(read_integer(&exec, &wide).unwrap_err()) else {
        panic!("a value the owner cannot hold stops the read")
    };
    assert_eq!(record.cause, StopCause::StorageLimit);
    assert_eq!(record.setting, Some("storage.builder_bytes"));
    assert_eq!(record.bound, Some(0));
}

/// A malformed integer is the argument's own defect, which a stop never
/// replaces.
#[trace("FR-286-AC-5")]
#[test]
fn a_noncanonical_integer_is_a_defect_and_not_a_stop() {
    let bounds = route_bounds(test_limits(), &Cancel::new());
    let exec = route_exec(&bounds);
    assert!(matches!(
        read_integer(&exec, "007").unwrap_err(),
        ReadStop::Defect(_)
    ));
}
