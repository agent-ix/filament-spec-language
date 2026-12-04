// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only corpus-part execution without lifecycle or generated parity work.

use std::ffi::OsString;
use std::path::Path;

use ix_trace_rs::implements;
use serde_json::Value;

/// Use the real corpus/schema/settings preflight and per-vector operation,
/// comparison and report. This runs no other qualification part and issues no
/// whole-corpus qualification verdict.
#[implements("FR-1062-AC-3", "FR-1063-AC-3")]
pub fn execute_corpus_vectors(
    fspec: &Path,
    operands: &[OsString],
) -> crate::error::Result<Vec<Value>> {
    let prepared = super::prepare(fspec, operands)?;
    let mut reports = Vec::new();
    for vector in &prepared.corpus.vectors {
        if !prepared.scope_ids.contains(&vector.capability_id)
            || !vector
                .applicability
                .consumer_types
                .contains(&vector.subject.consumer_type)
        {
            continue;
        }
        let (report, _) = super::execute_vector_with_analysis(
            vector,
            &prepared.corpus_root,
            &prepared.limits,
            &prepared.args.limits,
            &prepared.adapters,
            None,
        );
        reports.push(
            serde_json::to_value(report)
                .map_err(|error| crate::error::Error::QualificationRefusal(error.to_string()))?,
        );
    }
    Ok(reports)
}
