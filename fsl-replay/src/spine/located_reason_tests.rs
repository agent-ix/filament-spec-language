// SPDX-License-Identifier: AGPL-3.0-or-later
//! How the native run errors render a located reason.

use super::{NativeRunReadError, NativeRunResultError};
use crate::shared_wire::LocatedReason;
use ix_trace_rs::trace;

#[test]
#[trace("TC-3306", "FR-1067-AC-6")]
fn a_ledger_that_has_no_document_form_keeps_its_prefix() {
    let error = NativeRunResultError::Ledger(LocatedReason::new(
        "entries.binding.clause",
        "has no text spelling",
    ));
    assert_eq!(
        error.to_string(),
        "cannot write the progress ledger: entries.binding.clause: has no text spelling"
    );
}

#[test]
#[trace("TC-3306", "FR-1067-AC-6")]
fn a_native_run_result_member_fault_keeps_its_invalid_member_text() {
    let error = NativeRunReadError::invalid(
        "disposition.outcome.cause",
        "kernel refusal cause disagrees with catalog code",
    );
    assert_eq!(
        error.to_string(),
        "invalid member disposition.outcome.cause: kernel refusal cause disagrees with catalog code"
    );
}
