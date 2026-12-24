// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `tool/read-result` subject: one typed result document read through the
//! strict `native-run-result/2` reader (FR-350-AC-60).

use fsl_foundation::unique_json::Deep;
use fsl_replay::protocol_analysis::KeyReadError;
use fsl_replay::spine::{
    read_native_run_result_bounded, NativeRunLimits, NativeRunReadError, NativeRunResult,
};
use fsl_replay::CauseCodecError;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::{Execution, Failure, InputKind, Inputs, Partition};

/// Harness cause of every refusal other than a wrong identifier. The library's
/// error kinds are not catalog causes, so they are not projected.
const READ_REFUSED: &str = "read-refused";

/// Read the vector's single `input` file, exactly as supplied, through the
/// strict reader and project the accept or refuse decision.
///
/// An admitted document projects as the document itself (read-back equality):
/// a protocol-analysis record is re-encoded from the typed record. A clause
/// record has no public re-encoder (`reencode_clause_document` is test-only),
/// so its projection is the admitted input document: for clause records the
/// vector proves admission only, not that every member decoded correctly. A
/// refused document projects `code`, `cause` and, as a harness projection,
/// `member`: a wrong or absent identifier is `unknown_wire` /
/// `unsupported-version` (FR-014-AC-3, FR-352-AC-2); every other refusal is
/// `invalid_runtime_input` with the harness cause `read-refused` and the member
/// the reader names.
#[implements("FR-350-AC-60")]
pub(super) fn execute(inputs: &Inputs<'_>) -> Result<Execution, Failure> {
    let (_, bytes) = inputs.one(InputKind::Input)?;
    // The reader has no caller-limit provision in `CallerLimits`; the bounds
    // are explicit and unbounded (FR-535 leaves them to the caller).
    let actual = match read_native_run_result_bounded(bytes, NativeRunLimits::UNBOUNDED) {
        Ok(result) => admitted(&result, bytes)?,
        Err(NativeRunReadError::Stopped(stop)) => {
            return Err(Failure::unclassified_kernel_stop(stop));
        }
        Err(
            error @ (NativeRunReadError::UnsupportedFormat(_)
            | NativeRunReadError::Malformed(_)
            | NativeRunReadError::MalformedMember { .. }
            | NativeRunReadError::Read(_)
            | NativeRunReadError::WorkingBytes { .. }
            | NativeRunReadError::Allocation { .. }
            | NativeRunReadError::Invalid(_)
            | NativeRunReadError::Witness(_)
            | NativeRunReadError::AnalysisKey(_)),
        ) => refused(&error),
    };
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: None,
        partition: Partition::Result,
    })
}

fn admitted(result: &NativeRunResult, input: &[u8]) -> Result<Value, Failure> {
    let document = match result {
        NativeRunResult::ProtocolAnalysis(record) => record
            .to_bytes()
            .map_err(|error| fault("re-encode", error.to_string()))?,
        NativeRunResult::Clause(_) | NativeRunResult::CommandError(_) => input.to_vec(),
    };
    serde_json::from_slice(&document).map_err(|error| fault("re-encode", error.to_string()))
}

#[implements("FR-350-AC-61")]
fn refused(error: &NativeRunReadError) -> Value {
    let member = match error {
        NativeRunReadError::UnsupportedFormat(_) => Some("format".to_owned()),
        NativeRunReadError::MalformedMember { member, .. } => {
            Some(member.rsplit('.').next().unwrap_or(member).to_owned())
        }
        NativeRunReadError::Allocation { member, .. } => Some((*member).to_owned()),
        NativeRunReadError::Invalid(located) => Some(
            located
                .at
                .rsplit('.')
                .next()
                .unwrap_or(&located.at)
                .to_owned(),
        ),
        NativeRunReadError::Witness(CauseCodecError::Shape(member)) => Some((*member).to_owned()),
        NativeRunReadError::AnalysisKey(KeyReadError::Missing(missing)) => {
            Some(missing.member.clone())
        }
        NativeRunReadError::Malformed(_)
        | NativeRunReadError::Read(_)
        | NativeRunReadError::WorkingBytes { .. }
        | NativeRunReadError::Stopped(_)
        | NativeRunReadError::Witness(_)
        | NativeRunReadError::AnalysisKey(
            KeyReadError::Malformed(_) | KeyReadError::UnknownKind(_),
        ) => None,
    };
    let (code, cause) = if matches!(error, NativeRunReadError::UnsupportedFormat(_)) {
        ("unknown_wire", "unsupported-version")
    } else {
        ("invalid_runtime_input", READ_REFUSED)
    };
    let mut value = json!({"code": code, "cause": cause, "message": error.to_string()});
    if let Some(member) = member {
        value["member"] = json!(member);
    }
    value
}

/// A failure of the tool itself, not of the corpus.
fn fault(cause: &'static str, message: String) -> Failure {
    Failure {
        code: "qualification_fault",
        cause: Some(cause),
        pointer: String::new(),
        message,
        stopped: None,
    }
}
