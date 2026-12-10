// SPDX-License-Identifier: AGPL-3.0-or-later
//! Adapt producer-owned evidence documents to the native command result.

use crate::command::{NativeResult, RunResult};
use fsl_export::evidence::outcome::EvidenceOutcome;
use serde_json::json;

pub(super) fn command_result(outcome: EvidenceOutcome) -> RunResult {
    let exit_code = outcome.exit_code();
    RunResult {
        exit_code,
        value: NativeResult::export_document(json!({
            "export_evidence": outcome.into_document()
        })),
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    }
}
