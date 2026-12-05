// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lossless recovering syntax through the public parser's byte entry point.

use fsl_command::unique_json::Deep;
use fsl_foundation::SourceIdentity;
use ix_trace_rs::implements;
use serde::Serialize;

use super::{Execution, Failure, InputKind, Inputs, Partition};

#[derive(Serialize)]
struct ParsedProjection {
    round_trip_identical: bool,
    recoveries: Vec<RecoveryRange>,
}

#[derive(Serialize)]
struct RecoveryRange {
    start: usize,
    end: usize,
}

#[implements("FR-350-AC-68")]
pub(super) fn execute(inputs: &Inputs<'_>, limits: fsl_cst::Limits) -> Result<Execution, Failure> {
    let (file, bytes) = inputs.one(InputKind::Source)?;
    let parsed = match fsl_cst::ParserContext::new().parse(
        SourceIdentity::new("agent-ix", &file.path),
        &file.path,
        bytes,
        limits,
    ) {
        Ok(parsed) => parsed,
        Err(diagnostic) => return super::diagnostic(&diagnostic),
    };
    let rendered = parsed.cst().render();
    let projection = ParsedProjection {
        round_trip_identical: rendered == bytes,
        recoveries: parsed
            .cst()
            .recoveries()
            .iter()
            .map(|recovery| RecoveryRange {
                start: recovery.span.start,
                end: recovery.span.end,
            })
            .collect(),
    };
    let actual =
        serde_json::to_value(projection).map_err(|error| Failure::decode("", error.to_string()))?;
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: Some(rendered),
        partition: Partition::Result,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qualification::InputFile;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-350-AC-68")]
    fn recovering_parse_retains_bytes_and_exact_eof_locus() {
        let file = InputFile {
            kind: InputKind::Source,
            path: "source.native".to_owned(),
        };
        let complete = b"// retained trivia\nlanguage \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction one using v(): Integer pure { 1 }";
        for (bytes, recoveries) in [
            (complete.as_slice(), json!([])),
            (
                &complete[..complete.len() - 1],
                json!([{"start": complete.len() - 1, "end": complete.len() - 1}]),
            ),
        ] {
            let inputs = Inputs {
                files: vec![(&file, bytes.to_vec())],
                unreadable_bytes: Vec::new(),
            };
            let result = execute(&inputs, fsl_cst::Limits::default()).expect("parse result");
            assert_eq!(
                *result.actual,
                json!({"round_trip_identical":true, "recoveries":recoveries})
            );
            assert_eq!(result.bytes.as_deref(), Some(bytes));
        }
    }

    #[test]
    #[trace("FR-350-AC-68")]
    fn ambiguous_sources_fail_and_effective_source_limit_is_preserved() {
        let first = InputFile {
            kind: InputKind::Source,
            path: "first.native".to_owned(),
        };
        let second = InputFile {
            kind: InputKind::Source,
            path: "second.native".to_owned(),
        };
        let mut inputs = Inputs {
            files: vec![(&first, b"language".to_vec()), (&second, Vec::new())],
            unreadable_bytes: Vec::new(),
        };
        let failure = execute(&inputs, fsl_cst::Limits::default()).expect_err("ambiguous sources");
        assert_eq!(failure.cause, Some("corpus-decode"));
        inputs.files.pop();
        let result = execute(&inputs, fsl_cst::Limits::default().with_source_bytes(1))
            .expect("typed parser refusal");
        assert_eq!(result.actual["code"], "stage_limit_exceeded");
        assert_eq!(result.actual["cause"], "input-bytes-exceeded");
    }
}
