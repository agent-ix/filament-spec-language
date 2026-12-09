// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4413: the read refusals that carry a location and a reason render the
//! text they rendered before they shared `LocatedReason`.

use fsl_replay::shared_wire::LocatedReason;
use fsl_replay::spine::NativeRunResultError;
use fsl_replay::statistical::StatisticalVerdictReadError;
use fsl_replay::OutcomeReadError;
use ix_trace_rs::trace;

#[test]
#[trace("FR-502-AC-7")]
fn a_ledger_or_request_refusal_renders_member_then_reason() {
    assert_eq!(
        LocatedReason::new("ledger.entries[0].covered", "each identity held once").to_string(),
        "ledger.entries[0].covered: each identity held once"
    );
}

#[test]
#[trace("FR-502-AC-7")]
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
#[trace("FR-621-AC-38")]
fn an_outcome_schema_violation_renders_pointer_then_message() {
    let error = OutcomeReadError::Schema(LocatedReason::new(
        "/items/0/accounting",
        "accounting names an unknown dependency graph",
    ));
    assert_eq!(
        error.to_string(),
        "outcome schema violation at /items/0/accounting: accounting names an unknown dependency graph"
    );
}

#[test]
#[trace("FSpec-FR-410-AC-12")]
fn a_statistical_schema_violation_renders_pointer_then_message_and_names_its_wire_path() {
    let error = StatisticalVerdictReadError::Schema(LocatedReason::new("/decision", "no spelling"));
    assert_eq!(
        error.to_string(),
        "FR-410 schema violation at /decision: no spelling"
    );
    assert_eq!(error.wire_path(), "/decision");
}
