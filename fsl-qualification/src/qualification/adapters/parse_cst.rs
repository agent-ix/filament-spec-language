// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lossless recovering syntax through the public parser's byte entry point.

use fsl_foundation::unique_json::Deep;
use fsl_foundation::SourceIdentity;
use ix_trace_rs::implements;
use serde::Serialize;

use super::{Execution, Failure, InputKind, Inputs, Partition};

#[derive(Serialize)]
struct ParsedProjection {
    round_trip_identical: bool,
    recovered: bool,
    recovery_loci_valid: bool,
}

#[implements("FR-350-AC-68")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    limits: fsl_cst::SyntaxLimits,
) -> Result<Execution, Failure> {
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
        recovered: !parsed.cst().recoveries().is_empty(),
        recovery_loci_valid: recovery_loci_valid(
            parsed.cst().source(),
            &SourceIdentity::new("agent-ix", &file.path),
            &file.path,
            bytes,
            parsed.cst().recoveries(),
        ),
    };
    let actual =
        serde_json::to_value(projection).map_err(|error| Failure::decode("", error.to_string()))?;
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: Some(rendered),
        partition: Partition::Result,
    })
}

#[implements("FR-350-AC-68")]
fn recovery_loci_valid(
    source: &fsl_foundation::Source,
    identity: &SourceIdentity,
    path: &str,
    bytes: &[u8],
    recoveries: &[fsl_cst::Recovery],
) -> bool {
    source.identity() == identity
        && source.path() == path
        && source.text().as_bytes() == bytes
        && recoveries.iter().all(|recovery| {
            recovery.span.start <= recovery.span.end && recovery.span.end <= bytes.len()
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
    fn recovering_parse_retains_bytes_and_explicit_valid_loci() {
        let file = InputFile {
            kind: InputKind::Source,
            path: "source.native".to_owned(),
        };
        let complete = b"// retained trivia\nlanguage \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction one using v(): Integer pure { 1 }";
        for (bytes, recovered) in [
            (complete.as_slice(), false),
            (&complete[..complete.len() - 1], true),
        ] {
            let inputs = Inputs {
                files: vec![(&file, bytes.to_vec())],
                unreadable_bytes: Vec::new(),
            };
            let result = execute(&inputs, fsl_cst::SyntaxLimits::default()).expect("parse result");
            assert_eq!(
                *result.actual,
                json!({"round_trip_identical":true, "recovered":recovered,"recovery_loci_valid":true})
            );
            assert_eq!(result.bytes.as_deref(), Some(bytes));
        }
    }

    #[test]
    #[trace("FR-350-AC-68")]
    fn recovery_loci_reject_foreign_source_and_out_of_range_spans() {
        let bytes = b"language \"ix:native\" edition \"1-draft\";";
        let identity = SourceIdentity::new("owner", "source");
        let parsed = fsl_cst::ParserContext::new()
            .parse(
                identity.clone(),
                "source.native",
                bytes,
                fsl_cst::SyntaxLimits::default(),
            )
            .unwrap();
        let source = parsed.cst().source();
        let recovery = |start, end| fsl_cst::Recovery {
            kind: fsl_cst::RecoveryKind::Insert,
            span: fsl_foundation::Span { start, end },
            expected: "}".to_owned(),
        };
        assert!(recovery_loci_valid(
            source,
            &identity,
            "source.native",
            bytes,
            &[recovery(bytes.len(), bytes.len())]
        ));
        assert!(!recovery_loci_valid(
            source,
            &SourceIdentity::new("other", "source"),
            "source.native",
            bytes,
            &[recovery(0, 0)]
        ));
        assert!(!recovery_loci_valid(
            source,
            &identity,
            "other.native",
            bytes,
            &[recovery(0, 0)]
        ));
        assert!(!recovery_loci_valid(
            source,
            &identity,
            "source.native",
            bytes,
            &[recovery(bytes.len(), bytes.len() + 1)]
        ));
        assert!(!recovery_loci_valid(
            source,
            &identity,
            "source.native",
            bytes,
            &[recovery(1, 0)]
        ));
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
        let failure =
            execute(&inputs, fsl_cst::SyntaxLimits::default()).expect_err("ambiguous sources");
        assert_eq!(failure.cause, Some("corpus-decode"));
        inputs.files.pop();
        let result = execute(
            &inputs,
            fsl_cst::SyntaxLimits::default().with_source_bytes(1),
        )
        .expect("typed parser refusal");
        assert_eq!(result.actual["code"], "stage_limit_exceeded");
        assert_eq!(result.actual["cause"], "input-bytes-exceeded");
    }
}
