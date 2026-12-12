// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
/// Assert that the entry reader refuses `entry` with `cause` at `pointer`.
pub fn recording_result_refusal(
    entry: &serde_json::Value,
    cause: crate::outcome::RecordingResultCause,
    pointer: &str,
) {
    use crate::outcome::{read_recording_result_entry, OutcomeReadError};
    match read_recording_result_entry(entry).expect_err("mutated recording result must refuse") {
        OutcomeReadError::Recording {
            cause: actual,
            pointer: actual_pointer,
            ..
        } => {
            assert_eq!(actual, cause);
            assert_eq!(actual_pointer, pointer);
        }
        error => panic!("expected typed recording contract error, got {error}"),
    }
}
