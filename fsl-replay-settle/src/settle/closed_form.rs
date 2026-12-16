// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consuming terminal projection of the closed-form checker's own claim.

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::proof_result::closed_form_outcome::ClosedFormOutcome;
use fsl_replay_base::proof_result::TerminalValue;
use fsl_replay_certificate_check::certificate::closed_form::settle::ClosedFormSettlement;

use crate::settling::{refuted_record, settled_record, SettledEvidence};
use crate::TerminalRecord;
use ix_trace_rs::implements;

/// The unchanged checked settlement and the reason it could not be retained.
#[derive(Debug)]
pub enum ClosedFormTerminalRefusal {
    /// This settlement belongs to a different checked occurrence.
    ForeignClaim(ClosedFormSettlement),
    /// The original output owner refused retention of the stopped source.
    Retention(ClosedFormSettlement, OutputAdmissionFailure),
}

/// Bind the checker's own occurrence before moving its verdict into native
/// terminal storage. Raw values and merely present miss data are not inputs.
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_replay_base::proof_result::{TerminalValue, closed_form_outcome::ClosedFormOutcome};
/// use fsl_foundation::{BackendId, RequestIndex};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-248-AC-6")]
/// fn raw(outcome: &ClosedFormOutcome) {
///     let _ = TerminalRecord::of_closed_form(
///         RequestIndex::new(0), BackendId::new("en-7"), TerminalValue::Refuted, outcome,
///     );
/// }
/// ```
#[implements("FR-289-AC-3", "FR-248-AC-6", "FSpec-FR-331-AC-87")]
pub fn closed_form_terminal(
    index: RequestIndex,
    backend: BackendId,
    expected: &OccurrenceKey,
    settlement: ClosedFormSettlement,
    owner: &mut OutputAdmission,
) -> Result<(TerminalRecord, ClosedFormOutcome), ClosedFormTerminalRefusal> {
    if settlement.claim() != expected {
        return Err(ClosedFormTerminalRefusal::ForeignClaim(settlement));
    }
    let (value, outcome, _) = settlement.into_retained_parts(owner)
        .map_err(|(original, failure)| ClosedFormTerminalRefusal::Retention(original, failure))?;
    let record = if matches!(value.native_value(), TerminalValue::Refuted) {
        refuted_record(index, backend, None)
    } else {
        settled_record(index, backend, value, SettledEvidence::default())
    };
    Ok((record, outcome))
}
