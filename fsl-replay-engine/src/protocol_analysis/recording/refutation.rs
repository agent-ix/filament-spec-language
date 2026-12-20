// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original recording cut, replay debit, parity and funded checked witness.

use super::{NativeFunds, NativeSubject, RecordingFunds, RecordingRefusal, RecordingSelection};
use ix_trace_rs::implements;

mod cut_parity;

#[implements(
    "FR-895-AC-58",
    "FR-895-AC-60",
    "FR-895-AC-61",
    "FR-896-AC-12",
    "FR-991-AC-4"
)]
#[implements("FR-289-AC-3")]
pub(super) fn prepare_recording_counterexample<M: fsl_eval::simulation::protocol::MemoryModel>(
    operations: &super::NativeRecordingOperations<M>,
    (assessment, admitted): (&super::RecordingAssessment, &super::AdmittedRecording),
    deciding: Option<&filament_exact::NodeKey>,
    root: crate::protocol_analysis::AssessedRoot,
    selection: RecordingSelection<'_>,
    native: NativeSubject<'_, '_, M>,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<std::sync::Arc<super::CheckedRecordingCounterexample>, super::RecordingRefusal> {
    if assessment.trace_position().is_none() && !assessment.absence_is_eligible() {
        return Err(RecordingRefusal::unavailable(
            "the original missing decision has no complete closing scope",
        ));
    }
    let deciding = deciding.ok_or_else(|| {
        RecordingRefusal::unavailable("the original checked deciding node is unavailable")
    })?;
    let mut funds = NativeFunds::new(operations, native);
    // The shortest causal-order cut that holds the deciding observation and
    // its witnesses and in which the same row is still violated (FR-895).
    let mut at_least = 0;
    let (bytes, semantic, kept, position) = loop {
        let (bytes, semantic, kept, position) = super::recording_counterexample_retained_funded(
            operations,
            assessment,
            admitted,
            Some(deciding),
            native,
            ctx,
            at_least,
        )?;
        // Each candidate replay observes the route before it runs; the search
        // never replenishes the original allowance.
        funds.poll()?;
        // This is the actual raw candidate replay, over the same original model
        // input and its route. It grants no native lifecycle authority.
        let (replayed, same_deciding) = super::assess_selected_recording_against_decision(
            native.system.model().input(),
            native.system.protocol_name(),
            &bytes,
            selection,
            deciding,
            ctx,
        )?;
        if cut_parity::row_is_violated(&replayed, position, same_deciding) {
            if !cut_parity::cut_reproduces_row(assessment, &replayed, &kept) {
                return Err(cut_parity::parity_fault());
            }
            break (bytes, semantic, kept, position);
        }
        if position.is_none() || kept.len() >= admitted.observation_count() {
            return Err(cut_parity::parity_fault());
        }
        at_least = kept.len() + 1;
    };
    // The kernel's NodeKey copy shares its handle; it allocates nothing.
    funds.poll()?;
    let deciding = deciding.clone();
    let record = root
        .recording_record_funded(&deciding, position, native, ctx, &mut funds)
        .map_err(|refusal| *refusal)?;
    // Retain only the original gate result. Wire publication remains with its owner.
    funds.reserve(
        (std::mem::size_of::<(
            Vec<usize>,
            Option<usize>,
            filament_exact::NodeKey,
            fsl_replay_base::result::SeparatingWitnessRecord,
            serde_json::Value,
        )>() + std::mem::size_of::<super::CheckedRecordingCounterexample>()) as u128,
    )?;
    Ok(std::sync::Arc::new(super::CheckedRecordingCounterexample {
        bytes,
        owner: std::sync::Arc::new((kept, position, deciding, record, semantic)),
        _storage: funds.into_lease(),
    }))
}
