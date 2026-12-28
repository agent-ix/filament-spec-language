// SPDX-License-Identifier: AGPL-3.0-or-later
//! The GPU consumer reads the same stable CPU-prepared rows and packed stride.

use super::shared_native_packed_layout_abi::fixture;
use fsl_eval::simulation::model::native_ir::{
    NativeCandidatePhase, NativeCandidatePhaseDisposition, NativeCandidatePhaseOutcome,
    NativeCandidatePhaseReply, NativeCandidateValue, NativeFiniteValue, NativeOptionalValue,
    NativePackedLayoutView, NativePreparedCandidateBatch, NativePreparedCandidateRow, NativeRank,
    NativeStateLayout,
};

#[test]
fn gpu_consumer_observes_shared_cross_word_rows_and_original_candidate_ordinals() {
    let fixture = fixture();
    let layout = NativeStateLayout {
        objects: Vec::new(),
        references: Vec::new(),
        bit_len: fixture.bit_len,
    }
    .packed_view();
    assert_shared_layout_dimensions(&layout);

    let rows = fixture
        .successors
        .iter()
        .map(|successor| {
            let padded = layout
                .pad_logical_row(&successor.logical_state)
                .expect("fixture state matches the common logical byte length");
            NativePreparedCandidateRow {
                parent: fsl_eval::simulation::NativeParentOrdinal(0),
                ordinal: fsl_eval::simulation::model::native_ir::NativeRowOrdinal(
                    successor.ordinal,
                ),
                operation: successor.operation,
                receiver: successor.receiver,
                parameters: Vec::new(),
                bound_locals: Vec::new(),
                postcondition: None,
                frame_values: vec![
                    optional_boolean(successor.maybe_flag),
                    optional_reference(successor.maybe_reference_rank),
                    integer(successor.prefix),
                    integer(successor.crossing_value),
                ],
                predecessor_state: padded.clone(),
                candidate_state: Some(padded),
            }
        })
        .collect();
    let batch = NativePreparedCandidateBatch::new(
        NativeCandidatePhase::FieldValues,
        std::num::NonZeroUsize::new(2).expect("fixture batch limit is nonzero"),
        rows,
        None,
    )
    .expect("the complete fixture fits one bounded batch");
    assert_eq!(
        batch
            .rows()
            .iter()
            .map(|row| row.ordinal.0)
            .collect::<Vec<_>>(),
        vec![17, 29]
    );
    assert!(batch
        .rows()
        .iter()
        .all(|row| row.candidate_state.as_ref().is_some_and(|bytes| {
            bytes.len() == layout.row_stride_bytes
                && bytes[layout.logical_byte_len..]
                    .iter()
                    .all(|byte| *byte == 0)
        })));
    let reply = NativeCandidatePhaseReply {
        phase: NativeCandidatePhase::FieldValues,
        outcomes: batch
            .rows()
            .iter()
            .map(|row| NativeCandidatePhaseOutcome {
                parent: row.parent,
                ordinal: row.ordinal,
                disposition: NativeCandidatePhaseDisposition::Accepted,
            })
            .collect(),
    };
    assert_eq!(batch.validate_reply(&reply), Ok(()));
}

fn optional_boolean(value: Option<bool>) -> NativeCandidateValue {
    let Some(value) = value else {
        return NativeCandidateValue::new(
            NativeRank::Absent,
            NativeFiniteValue::Optional(NativeOptionalValue::Absent),
        )
        .expect("absent optional Boolean has no rank");
    };
    NativeCandidateValue::new(
        NativeRank::Present(1 + u128::from(value)),
        NativeFiniteValue::Optional(NativeOptionalValue::Present(Box::new(
            NativeCandidateValue::new(
                NativeRank::Present(u128::from(value)),
                NativeFiniteValue::Boolean(value),
            )
            .expect("present Boolean has its exact payload rank"),
        ))),
    )
    .expect("present optional Boolean has an independent rank and payload")
}

fn optional_reference(rank: Option<u64>) -> NativeCandidateValue {
    let Some(rank) = rank else {
        return NativeCandidateValue::new(
            NativeRank::Absent,
            NativeFiniteValue::Optional(NativeOptionalValue::Absent),
        )
        .expect("absent optional reference has no rank");
    };
    NativeCandidateValue::new(
        NativeRank::Present(u128::from(rank) + 1),
        NativeFiniteValue::Optional(NativeOptionalValue::Present(Box::new(
            NativeCandidateValue::new(
                NativeRank::Present(u128::from(rank)),
                NativeFiniteValue::ReferenceOrdinal(u128::from(rank)),
            )
            .expect("present reference has its exact payload rank"),
        ))),
    )
    .expect("present optional reference has an independent rank and payload")
}

fn integer(value: u64) -> NativeCandidateValue {
    NativeCandidateValue::new(
        NativeRank::Present(u128::from(value)),
        NativeFiniteValue::Integer(value.to_string()),
    )
    .expect("integer value has a full-width finite rank")
}

fn assert_shared_layout_dimensions(layout: &NativePackedLayoutView) {
    assert_eq!(layout.bit_len, 74);
    assert_eq!(layout.logical_byte_len, 10);
    assert_eq!(layout.word_count, 2);
    assert_eq!(layout.row_stride_bytes, 16);
    assert_eq!(layout.trailing_byte_padding_bits, 6);
    assert_eq!(layout.trailing_row_padding_bytes, 6);
}
