// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original recording cut, replay debit, parity and funded checked witness.

use super::{NativeSubject, RecordingRefusal, RecordingSelection};
use crate::protocol_analysis::AssessedRoot;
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
    assessment: &super::RecordingAssessment,
    admitted: &super::AdmittedRecording,
    deciding: Option<&filament_exact::NodeKey>,
    root: crate::protocol_analysis::AssessedRoot,
    selection: RecordingSelection<'_>,
    native: NativeSubject<'_, '_, M>,
) -> Result<std::sync::Arc<super::CheckedRecordingCounterexample>, super::RecordingRefusal> {
    if assessment.trace_position().is_none() && !assessment.absence_is_eligible() {
        return Err(RecordingRefusal::unavailable(
            "the original missing decision has no complete closing scope",
        ));
    }
    let deciding = deciding.ok_or_else(|| {
        RecordingRefusal::unavailable("the original checked deciding node is unavailable")
    })?;
    let NativeSubject {
        system,
        original,
        cancel,
        locus,
    } = native;
    use filament_contract_model::NativeJoinChargeKind as K;
    let mut admit = |kind, amount| {
        crate::protocol_analysis::admit_native_protocol_charge(
            system, original, cancel, kind, amount, locus,
        )
        .map_err(super::RecordingRefusal::native_prefix_failure)
    };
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
            at_least,
        )?;
        // FR-255 Behavior 12: each candidate replay pays the encoded bytes of its
        // operands plus one for each kept observation, before it runs, with no
        // refund; the search never replenishes the original allowance.
        admit(
            K::Work,
            (bytes.len() as u128 + 1).saturating_mul(kept.len() as u128 + 1),
        )?;
        // This is the actual raw candidate replay, over the same original model
        // input and its spent controls. It grants no native lifecycle authority.
        let (replayed, same_deciding) = super::assess_selected_recording_against_decision(
            crate::protocol_analysis::admit_recording_read_charge,
            system.model().input(),
            system.protocol_name(),
            &bytes,
            selection,
            deciding,
            cancel,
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
    // Pinned Exact's NodeKey clone is an Arc-handle retention, not a key walk.
    admit(K::Work, 1)?;
    admit(
        K::Storage,
        std::mem::size_of::<filament_exact::NodeKey>() as u128,
    )?;
    let deciding = deciding.clone();
    let record = root
        .recording_record_funded(&deciding, position, system, original, cancel, locus)
        .map_err(super::RecordingRefusal::native_prefix_failure)?;
    // Retain only the original gate result. Wire publication remains with its owner.
    admit(K::Work, 2)?;
    admit(
        K::Storage,
        (std::mem::size_of::<(
            Vec<usize>,
            Option<usize>,
            filament_exact::NodeKey,
            fsl_replay_base::result::SeparatingWitnessRecord,
            serde_json::Value,
        )>() + std::mem::size_of::<super::CheckedRecordingCounterexample>()
            + 4 * std::mem::size_of::<usize>()) as u128,
    )?;
    Ok(std::sync::Arc::new(super::CheckedRecordingCounterexample {
        bytes,
        owner: std::sync::Arc::new((kept, position, deciding, record, semantic)),
    }))
}
