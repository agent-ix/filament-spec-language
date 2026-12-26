// SPDX-License-Identifier: AGPL-3.0-or-later
//! S1 parser inputs: complete-V1 source text for `fsl_cst::parse`, and the
//! classification of what one parse returned.

use fsl_cst::{SyntaxLimits, ParsedSource, ParserContext};
use fsl_foundation::SourceIdentity;
use ix_trace_rs::implements;

/// The two-line prelude every generated source starts with: the language
/// line and the `Complete` profile selection every `function ... using
/// Complete` declaration names.
pub const PRELUDE: &str = concat!(
    "language \"ix:native\" edition \"1-draft\";\n",
    "profile Complete = \"filament.value.complete/v1\";\n",
);

/// The source identity every generated source is parsed under.
pub const IDENTITY: &str = "bench:qsl-196";

/// One benchmark process's reused caller-owned parser context.
#[implements("NFR-141-AC-10")]
pub struct ParseSession {
    context: ParserContext,
}

impl Default for ParseSession {
    fn default() -> Self {
        Self::new()
    }
}

impl ParseSession {
    /// Construct the parser context once for this benchmark process.
    #[must_use]
    #[implements("NFR-141-AC-10")]
    pub fn new() -> Self {
        Self {
            context: ParserContext::new(),
        }
    }

    /// Parse `text` under the default limits using this session's context.
    #[implements("NFR-141-AC-10")]
    pub fn parse(&self, text: &str) -> Result<ParsedSource, Box<fsl_cst::CompleteDiagnostic>> {
        self.parse_with(text, SyntaxLimits::default())
    }

    /// The context reused by this process-owned benchmark session.
    #[implements("NFR-141-AC-10")]
    pub fn context(&self) -> &ParserContext {
        &self.context
    }

    /// Parse `text` under `limits` using this session's context.
    #[implements("NFR-141-AC-10")]
    pub fn parse_with(
        &self,
        text: &str,
        limits: SyntaxLimits,
    ) -> Result<ParsedSource, Box<fsl_cst::CompleteDiagnostic>> {
        self.context.parse(
            SourceIdentity {
                authority: "agent-ix".into(),
                identity: IDENTITY.to_owned(),
            },
            "bench.native",
            text.as_bytes(),
            limits,
        )
    }
}

/// One function whose body nests `depth` parenthesis pairs:
/// `depth = 3` is `((( x + x) + x) + x)`. `depth = 0` is the bare `x`.
pub fn nested_source(depth: usize) -> String {
    let mut body = String::from("x");
    for _ in 0..depth {
        body = format!("({body} + x)");
    }
    format!("{PRELUDE}function nest using Complete (x: Integer): Integer pure {{ {body} }}")
}

/// `functions` one-line functions, `f0` .. `f{functions - 1}`, each
/// `function fI using Complete (x: Integer): Integer pure { x }`.
pub fn volume_source(functions: usize) -> String {
    let mut text = String::from(PRELUDE);
    for index in 0..functions {
        text.push_str(&format!(
            "function f{index} using Complete (x: Integer): Integer pure {{ x }}\n"
        ));
    }
    text
}

/// Parse text at the default limits, reusing the caller-owned session.
#[implements("NFR-141-AC-10")]
pub fn parse(
    session: &ParseSession,
    text: &str,
) -> Result<ParsedSource, Box<fsl_cst::CompleteDiagnostic>> {
    session.parse(text)
}

/// Parse text at the requested limits, reusing the caller-owned session.
#[implements("NFR-141-AC-10")]
pub fn parse_with(
    session: &ParseSession,
    text: &str,
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<fsl_cst::CompleteDiagnostic>> {
    session.parse_with(text, limits)
}

/// What one parse returned, reduced to benchmark outcome metadata.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ParseOutcome {
    /// Parsed with no diagnostic and no recovery.
    Admitted {
        /// CST token (leaf) count.
        tokens: usize,
        /// CST node (interior) count.
        nodes: usize,
    },
    /// Parsed, but recovered or diagnosed: never admissible.
    Recovered {
        /// The first diagnostic's stable code, if any was recorded.
        first_code: Option<&'static str>,
    },
    /// `fsl_cst::parse` refused outright.
    Refused {
        /// The refusal's stable code.
        code: &'static str,
        /// The refusal's stable cause tag.
        cause: &'static str,
        /// The refusal's human-readable detail.
        message: String,
    },
}

impl ParseOutcome {
    /// Classify one [`parse`] result.
    pub fn of(result: &Result<ParsedSource, Box<fsl_cst::CompleteDiagnostic>>) -> Self {
        match result {
            Ok(parsed) if parsed.is_admissible() => Self::Admitted {
                tokens: parsed.cst().tokens().len(),
                nodes: parsed.cst().nodes().len(),
            },
            Ok(parsed) => Self::Recovered {
                first_code: parsed
                    .diagnostics()
                    .first()
                    .map(|diagnostic| diagnostic.code.as_str()),
            },
            Err(diagnostic) => Self::Refused {
                code: diagnostic.code.as_str(),
                cause: diagnostic.cause.as_str(),
                message: diagnostic.message.clone(),
            },
        }
    }

    /// Whether the parse was admitted.
    pub fn is_admitted(&self) -> bool {
        matches!(self, Self::Admitted { .. })
    }

    /// The outcome's name in a benchmark id (`parser/depth/refused/5`), so
    /// a benchmark whose input changes from refused to admitted gets a new
    /// id instead of reading as a regression or a speed-up.
    pub fn label(&self) -> &'static str {
        match self {
            Self::Admitted { .. } => "admitted",
            Self::Recovered { .. } => "recovered",
            Self::Refused { .. } => "refused",
        }
    }
}

/// The benchmark id for `input` under `outcome`: `<outcome>/<input>`.
pub fn outcome_id(outcome: &ParseOutcome, input: impl std::fmt::Display) -> String {
    format!("{}/{input}", outcome.label())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    fn depth_zero_uses_the_ticket_150_byte_input() {
        assert_eq!(nested_source(0).len(), 150);
    }
    #[test]
    #[trace("NFR-141-AC-10")]
    fn smallest_inputs_parse() {
        let session = ParseSession::new();
        for text in [nested_source(0), volume_source(1)] {
            assert!(
                ParseOutcome::of(&session.parse(&text)).is_admitted(),
                "{text}"
            );
        }
    }

    /// The parser benchmark entry reuses one process-owned session over parses.
    #[trace("NFR-141-AC-10")]
    #[test]
    fn one_parse_session_handles_repeated_sources() {
        let session = ParseSession::new();
        for text in [nested_source(0), volume_source(1)] {
            assert!(
                ParseOutcome::of(&session.parse(&text)).is_admitted(),
                "{text}"
            );
        }
    }
}
