// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded byte and keyword-splice inputs for the S1 parser (FR-002-AC-6).

use fsl_cst::{CompleteCause, CompleteDiagnostic, SyntaxLimits, ParsedSource};
use fsl_foundation::diagnostic::LimitKind;
use fsl_foundation::source::render_offered;
use ix_trace_rs::trace;

use crate::parse::{ParseSession, PRELUDE};

/// Maximum number of raw fuzzer bytes consumed by either driver.
pub const MAX_INPUT_BYTES: usize = 64 * 1024;

thread_local! {
    static SESSION: ParseSession = ParseSession::new();
}

/// Exercise raw (lossy UTF-8 when necessary) and token-aware splice modes.
/// A recovered CST is a refusal, not an admitted unit.
///
/// # Panics
/// Panics when a parser result violates the diagnostic-location oracle.
#[trace("FR-002-AC-6")]
pub fn fuzz_fr_002_ac_6(data: &[u8]) {
    let data = &data[..data.len().min(MAX_INPUT_BYTES)];
    let raw = String::from_utf8_lossy(data);
    let _ = parse_checked(&raw);
    let _ = parse_checked(&keyword_splices(data));
}

pub(crate) fn parse_checked(text: &str) -> Option<ParsedSource> {
    SESSION.with(|session| {
        let result = fsl_cst::parse(
            session.context(),
            fsl_foundation::SourceIdentity {
                authority: "agent-ix".into(),
                identity: "fuzz:parse-bytes".into(),
            },
            "fuzz.native",
            text.as_bytes(),
            SyntaxLimits::default(),
        );
        match result {
            Ok(parsed) => {
                if parsed.is_admissible() {
                    assert!(parsed.diagnostics().is_empty(), "admitted with diagnostics");
                    Some(parsed)
                } else {
                    assert!(!parsed.diagnostics().is_empty(), "unlocated recovery");
                    for diagnostic in parsed.diagnostics() {
                        assert_located(text.as_bytes(), diagnostic);
                    }
                    None
                }
            }
            Err(diagnostic) => {
                assert_located(text.as_bytes(), &diagnostic);
                None
            }
        }
    })
}

fn assert_located(bytes: &[u8], diagnostic: &CompleteDiagnostic) {
    if diagnostic.cause == CompleteCause::StageLimit(LimitKind::InputBytes) {
        // LIM_* oversized-source probes: intake refuses before retaining source.
        assert!(diagnostic.region.is_none(), "oversized source has a locus");
        return;
    }
    let region = diagnostic.region.as_ref().expect("refusal has a region");
    let locus = render_offered(bytes, region).expect("region resolves in offered source");
    assert!(locus.start.line > 0 && locus.start.column > 0);
    assert!(locus.end.line > 0 && locus.end.column > 0);
}

pub(crate) fn keyword_splices(data: &[u8]) -> String {
    use fsl_cst::token::Kind;
    let keywords = [
        Kind::Let,
        Kind::In,
        Kind::If,
        Kind::Then,
        Kind::Else,
        Kind::Not,
        Kind::And,
        Kind::Or,
        Kind::Invariant,
        Kind::Function,
    ];
    let mut text = format!("{PRELUDE}function fuzz using Complete(): Boolean pure {{ true");
    for &byte in data {
        let word = keywords[usize::from(byte) % keywords.len()].description();
        if text.len() + word.len() + 3 > MAX_INPUT_BYTES {
            break;
        }
        text.push(' ');
        text.push_str(word);
    }
    text.push_str(" }");
    text
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_cst::CompleteCode;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-002-AC-6", "TC-019")]
    fn a_fixed_seed_set_meets_the_parse_oracle() {
        let mut state = 0x4f1b_23a9_u32;
        for length in [0, 1, 2, 31, 256, 4096, MAX_INPUT_BYTES] {
            let bytes: Vec<_> = (0..length)
                .map(|_| {
                    state ^= state << 13;
                    state ^= state >> 17;
                    state ^= state << 5;
                    state.to_le_bytes()[0]
                })
                .collect();
            fuzz_fr_002_ac_6(&bytes);
        }
        fuzz_fr_002_ac_6(b"\xff\xfe\x80");
        assert!(parse_checked(&format!(
            "{PRELUDE}function ok using Complete(): Boolean pure {{ true }}"
        ))
        .is_some());
    }

    #[test]
    #[trace("FR-002-AC-6", "TC-019")]
    fn malformed_inputs_refuse_with_a_locus_and_oversize_is_unlocated() {
        for suffix in ["\0", "#", "\"unterminated"] {
            let text = format!("{PRELUDE}{suffix}");
            assert!(parse_checked(&text).is_none(), "{suffix:?} refuses");
            SESSION.with(|session| match session.parse(&text) {
                Ok(parsed) => {
                    assert!(!parsed.is_admissible());
                    assert!(parsed
                        .diagnostics()
                        .iter()
                        .any(|d| d.code == CompleteCode::InvalidSyntax));
                }
                Err(diagnostic) => assert_eq!(diagnostic.code, CompleteCode::InvalidSyntax),
            });
        }
        let oversized = " ".repeat(1_140_000);
        SESSION.with(|session| {
            let diagnostic = session.parse(&oversized).expect_err("LIM_* input ceiling");
            assert_eq!(diagnostic.code, CompleteCode::StageLimitExceeded);
            assert_eq!(
                diagnostic.cause,
                CompleteCause::StageLimit(LimitKind::InputBytes)
            );
            assert!(diagnostic.region.is_none());
        });
        assert!(parse_checked(&oversized).is_none());
    }
}
