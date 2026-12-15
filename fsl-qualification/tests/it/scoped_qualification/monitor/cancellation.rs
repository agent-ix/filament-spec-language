// SPDX-License-Identifier: AGPL-3.0-or-later
//! A real adapter meter charge trips the original invocation handle.

use std::sync::{Arc, Weak};

use fsl_qualification::{Code, Error};
use fsl_replay::CancelCause;

use super::*;

fn trip_on_charge(cause: CancelCause) -> Arc<Cancel> {
    Arc::new_cyclic(|handle: &Weak<Cancel>| {
        let handle = handle.clone();
        Cancel::observing(move || handle.upgrade().unwrap().cancel(cause))
    })
}

fn assert_stopped(error: Error, cancel: &Cancel, expected: CancelCause) {
    // The dispatch boundary only reads cause(). A recorded denial proves
    // the selected operation itself observed this particular handle.
    assert_eq!(cancel.tripped(), Some(expected));
    assert!(matches!(error, Error::Cancelled(cause) if cause == expected));
    assert_eq!(error.code(), Code::Qualification);
    assert_eq!(error.exit_code(), 2);
    assert!(error.to_string().contains("cancelled"));
}

#[test]
#[trace("FR-350-AC-86")]
fn incremental_monitor_cancellation_suppresses_the_entire_execution() {
    let fixture = super::stream::stream_fixture();
    let cancel = trip_on_charge(CancelCause::Deadline);
    let mut inputs = fixture.inputs(&["V1-RUN-004"]);
    inputs.cancel = Some(&cancel);
    let error = qualify::execute(&inputs).err().expect("no execution");
    assert_stopped(error, &cancel, CancelCause::Deadline);
}

#[test]
#[trace("FR-350-AC-86")]
fn function_call_stops_at_an_original_spine_charge() {
    let fixture = Fixture::new();
    let cancel = trip_on_charge(CancelCause::Requested);
    let mut inputs = fixture.inputs(&[A]);
    inputs.cancel = Some(&cancel);
    let error = qualify::execute(&inputs).err().expect("no execution");
    assert_stopped(error, &cancel, CancelCause::Requested);
}

#[test]
#[trace("FR-350-AC-86")]
fn runtime_run_batch_stops_at_the_first_hosted_vector() {
    let mut fixture = fixture();
    fixture.document["vectors"]
        .as_array_mut()
        .unwrap()
        .truncate(3);
    fixture.write();
    let host = Host(Cell::new(0));
    let cancel = trip_on_charge(CancelCause::Requested);
    let mut inputs = fixture.inputs(&[B]);
    inputs.cancel = Some(&cancel);
    let error = qualify::execute_with_analysis(&inputs, Some(&host))
        .err()
        .expect("no execution");
    assert_stopped(error, &cancel, CancelCause::Requested);
    assert_eq!(host.0.get(), 1);
}
