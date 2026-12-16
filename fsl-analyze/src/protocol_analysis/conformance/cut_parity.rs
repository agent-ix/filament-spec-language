// SPDX-License-Identifier: AGPL-3.0-or-later
//! The cut of a recording counterexample and the check that the kept subset
//! reproduces the deciding row (FR-895-AC-61).

use super::super::recording::{RecordingAssessment, RecordingRefusal, RecordingVerdict};
use ix_trace_rs::implements;

/// Whether the raw replay of a candidate cut has the original deciding row
/// violated at the compact position of the deciding observation. The producer
/// grows the causal cut until this holds, which makes the cut the shortest
/// causal prefix that holds the deciding observation and its witnesses and in
/// which that row is violated (FR-895).
#[implements("FR-895-AC-61")]
pub(super) fn row_is_violated(
    replayed: &RecordingAssessment,
    position: Option<usize>,
    same_deciding: bool,
) -> bool {
    same_deciding
        && if position.is_some() {
            replayed.trace_position() == position
                && replayed
                    .decisive_obligation()
                    .is_some_and(|row| row.verdict == RecordingVerdict::Violated)
        } else {
            replayed.absence_is_eligible()
        }
}

/// Whether the replay of the selected cut reproduces the original deciding
/// row: the same refuted label and position, and witnesses that name, through
/// `kept`, the observations the original row names. This is checked on the
/// chosen subset and never steers the cut.
#[implements("FR-895-AC-61")]
pub(super) fn cut_reproduces_row(
    original: &RecordingAssessment,
    replayed: &RecordingAssessment,
    kept: &[usize],
) -> bool {
    if replayed.global().label != "refuted" {
        return false;
    }
    let (Some(original), Some(replayed)) = (
        original.decisive_obligation(),
        replayed.decisive_obligation(),
    ) else {
        return false;
    };
    let mut expected = original.witness.clone();
    let Some(mut actual) = replayed
        .witness
        .iter()
        .map(|compact| kept.get(*compact).copied())
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    expected.sort_unstable();
    actual.sort_unstable();
    expected == actual
}

/// The fault of a selected cut that does not reproduce its deciding row.
pub(super) fn parity_fault() -> RecordingRefusal {
    RecordingRefusal::fault(
        "recording-causal-counterexample-parity",
        "the original causal subset must reproduce its actual checked deciding association",
    )
}
