// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-002: apply token budgets and delimiter checks to the generated recognizer.
// Kept crate-private: `token::Kind` is `fsl_cst::token::Kind`'s own public
// path; the root crate's base-grammar `parser` imports it from there
// directly, not through this re-export.
use crate::token::Kind;
use crate::token::LexError;
use fsl_foundation::diagnostic::{error, resource_exhausted};
use fsl_foundation::{Code, Diagnostic, Phase, Source, Span, SyntaxLimit};
use logos::Logos;

/// Layer-1 parse limits: the lexer's own recognizer bounds and the
/// complete-V1 CST bounds built on it. Every field is used exactly as the
/// caller supplies it, above or below [`Self::default`]: an implementation
/// ceiling is not a domain bound (NFR-001), and the default is only the
/// starting point for a caller who configures none. The limits one parse ran
/// under are recorded on its [`crate::ParsedSource::effective_limits`].
/// Equality compares the requested capacities, so a resource-only
/// configuration change remains visible in retained build provenance.
///
/// filament:canonical
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SyntaxLimits {
    /// Inclusive input-content ceiling. Defaults to 1 MiB.
    pub source_bytes: usize,
    /// Maximum tokens the lexer's recognizer admits, and the retained CST
    /// leaf ceiling for complete-V1 parsing. Defaults to 100,000.
    pub tokens: usize,
    /// Maximum CST nodes. Defaults to 50,000: complete-V1 parsing counts one
    /// node per matched grammar production.
    ///
    /// Bracket nesting and operator, prefix, `let … in` and `if … else`
    /// chains have no ceiling of their own: the lexer and parser keep
    /// explicit heap stacks that grow by at most a constant per token or
    /// node already charged, so these three ceilings and the parser's work
    /// budget bound them (NFR-001, FR-256).
    pub nodes: usize,
    /// Parser work units per significant token: the complete-V1 parser
    /// stops once it has taken this many steps per token, plus this many
    /// for the end of input. Defaults to 288.
    pub work_units: usize,
    /// Syntax diagnostics one parse reports before the list is cut (FR-762):
    /// reaching it keeps the refusal. Defaults to 100.
    pub diagnostics: usize,
}

impl Default for SyntaxLimits {
    fn default() -> Self {
        Self {
            source_bytes: fsl_foundation::source::MAX_SOURCE_BYTES,
            tokens: 100_000,
            nodes: 50_000,
            work_units: crate::parser::DEFAULT_WORK_UNITS,
            diagnostics: crate::parser::DEFAULT_SYNTAX_DIAGNOSTICS,
        }
    }
}

impl SyntaxLimits {
    /// These limits with the input-content ceiling set to `source_bytes`.
    #[must_use]
    pub fn with_source_bytes(mut self, source_bytes: usize) -> Self {
        self.source_bytes = source_bytes;
        self
    }

    /// These limits with the token ceiling set to `tokens`.
    #[must_use]
    pub fn with_tokens(mut self, tokens: usize) -> Self {
        self.tokens = tokens;
        self
    }

    /// These limits with the CST node ceiling set to `nodes`.
    #[must_use]
    pub fn with_nodes(mut self, nodes: usize) -> Self {
        self.nodes = nodes;
        self
    }

    /// These limits with the syntax diagnostic bound set to `diagnostics`.
    #[must_use]
    pub fn with_diagnostics(mut self, diagnostics: usize) -> Self {
        self.diagnostics = diagnostics;
        self
    }

    /// These limits with the parser's work units per token set to
    /// `work_units`.
    #[must_use]
    pub fn with_work_units(mut self, work_units: usize) -> Self {
        self.work_units = work_units;
        self
    }
}

/// FR-255: S1's five limits and the settings that raise them.
impl fsl_foundation::SettingLimits for SyntaxLimits {
    fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
        use fsl_foundation::Setting;
        let widen = |bound: usize| u64::try_from(bound).unwrap_or(u64::MAX);
        vec![
            (Setting::S1InputBytes, widen(self.source_bytes)),
            (Setting::S1Tokens, widen(self.tokens)),
            (Setting::S1Nodes, widen(self.nodes)),
            (Setting::S1WorkUnits, widen(self.work_units)),
            (Setting::S1Diagnostics, widen(self.diagnostics)),
        ]
    }

    fn set_bound(&mut self, setting: fsl_foundation::Setting, bound: u64) -> bool {
        use fsl_foundation::Setting;
        let bound = usize::try_from(bound).unwrap_or(usize::MAX);
        match setting {
            Setting::S1InputBytes => self.source_bytes = bound,
            Setting::S1Tokens => self.tokens = bound,
            Setting::S1Nodes => self.nodes = bound,
            Setting::S1WorkUnits => self.work_units = bound,
            Setting::S1Diagnostics => self.diagnostics = bound,
            _ => return false,
        }
        true
    }
}

// `Token` and `lex`/`recognize` are widened to `pub`: the root crate's own
// base-grammar `parser` calls all three across the crate boundary
// (ADR-011 §7.3 X-3).
/// One recognized token and its exact source span.
#[derive(Clone, Debug)]
pub struct Token {
    /// Recognized token kind.
    pub kind: Kind,
    /// Exact half-open source span.
    pub span: Span,
}

/// The edition a source's header declares, and the span of its quoted
/// literal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclaredEdition {
    /// The decoded edition literal, exactly as written.
    pub edition: String,
    /// The quoted literal's half-open byte span.
    pub span: Span,
}

/// The language a source's header declares, and the span of its quoted
/// literal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclaredLanguage {
    /// The decoded language literal, exactly as written.
    pub language: String,
    /// The quoted literal's half-open byte span.
    pub span: Span,
}

/// The language `text`'s header declares: the literal of `language "<label>"`,
/// read from the first two significant tokens and nothing after them. `None`
/// when the source does not open with a `language` keyword and a literal.
#[ix_trace_rs::string_edge]
pub fn declared_language(text: &str) -> Option<DeclaredLanguage> {
    let mut tokens = Kind::lexer(text)
        .spanned()
        .filter(|(kind, _)| kind != &Ok(Kind::Comment));
    let (Some((Ok(Kind::Language), _)), Some((Ok(Kind::Text(language)), range))) =
        (tokens.next(), tokens.next())
    else {
        return None;
    };
    Some(DeclaredLanguage {
        language,
        span: Span {
            start: range.start,
            end: range.end,
        },
    })
}

/// The edition `text`'s header declares: the literal of
/// `language "ix:native" edition "<edition>"`, read from the first four
/// significant tokens and nothing after them. `None` when the source does
/// not open with that header; the parser that reads the source reports why.
#[ix_trace_rs::string_edge]
pub fn declared_edition(text: &str) -> Option<DeclaredEdition> {
    let mut tokens = Kind::lexer(text)
        .spanned()
        .filter(|(kind, _)| kind != &Ok(Kind::Comment));
    let (
        Some((Ok(Kind::Language), _)),
        Some((Ok(Kind::Text(language)), _)),
        Some((Ok(Kind::Edition), _)),
        Some((Ok(Kind::Text(edition)), range)),
    ) = (tokens.next(), tokens.next(), tokens.next(), tokens.next())
    else {
        return None;
    };
    (language == "ix:native").then_some(DeclaredEdition {
        edition,
        span: Span {
            start: range.start,
            end: range.end,
        },
    })
}

/// Recognize `source` and reclassify each token under the historical
/// `0-draft` grammar's reservation set.
pub fn lex(source: &Source, limits: SyntaxLimits) -> Result<Vec<Token>, Box<Diagnostic>> {
    let mut tokens = recognize(source, limits)?;
    for token in &mut tokens {
        token.kind = token
            .kind
            .clone()
            .historical(source.slice(token.span).expect("token span"));
    }
    Ok(tokens)
}

/// Recognize `source` into tokens under `limits`' recognizer bounds, without
/// the historical edition's reclassification.
pub fn recognize(source: &Source, limits: SyntaxLimits) -> Result<Vec<Token>, Box<Diagnostic>> {
    let mut tokens = Vec::new();
    let mut delimiters = Vec::new();
    for (result, range) in Kind::lexer(source.text()).spanned() {
        let span = Span {
            start: range.start,
            end: range.end,
        };
        let kind = result.map_err(|reason| {
            error(
                source,
                Code::InvalidSyntax,
                Phase::Lex,
                span.start,
                span.end,
                match reason {
                    LexError::Character => "unexpected source character or unterminated string",
                    LexError::LeadingZero => "integer literals cannot have leading zeros",
                    LexError::String => "invalid JSON string",
                },
            )
        })?;
        // These lexical forms exist only in the separately selected complete
        // grammar. The historical/composed recognizer must retain its prior
        // invalid-syntax result rather than reclassifying them as unsupported.
        if matches!(
            kind,
            Kind::Caret | Kind::Question | Kind::Apostrophe | Kind::Tilde | Kind::Hex(_)
        ) {
            return Err(error(
                source,
                Code::InvalidSyntax,
                Phase::Lex,
                span.start,
                span.end,
                "unexpected source character",
            ));
        }
        if kind == Kind::Comment {
            continue;
        }
        if tokens.len() >= limits.tokens {
            return Err(resource_exhausted(
                source,
                Phase::Lex,
                span,
                SyntaxLimit::Tokens {
                    bound: limits.tokens,
                },
            ));
        }
        if kind == Kind::BadExponent {
            return Err(error(
                source,
                Code::InvalidSyntax,
                Phase::Lex,
                span.start,
                span.end,
                "numeric exponent has no digits",
            ));
        }
        // This profile distinguishes malformed delimiters from balanced reserved
        // forms, so check structure before the parser reports unsupported syntax.
        match kind {
            // One entry per open bracket token, already charged against
            // `limits.tokens`.
            Kind::OpenParen | Kind::OpenBrace | Kind::OpenBracket => {
                delimiters.push((kind.clone(), span));
                #[cfg(test)]
                DELIMITER_PEAK.with(|peak| peak.set(peak.get().max(delimiters.len())));
            }
            Kind::CloseParen | Kind::CloseBrace | Kind::CloseBracket => {
                let expected = match kind {
                    Kind::CloseParen => Kind::OpenParen,
                    Kind::CloseBrace => Kind::OpenBrace,
                    _ => Kind::OpenBracket,
                };
                if delimiters.pop().is_none_or(|(open, _)| open != expected) {
                    return Err(error(
                        source,
                        Code::InvalidSyntax,
                        Phase::Lex,
                        span.start,
                        span.end,
                        "mismatched closing delimiter",
                    ));
                }
            }
            _ => {}
        }
        tokens.push(Token { kind, span });
    }
    if let Some((_, span)) = delimiters.pop() {
        return Err(error(
            source,
            Code::InvalidSyntax,
            Phase::Lex,
            span.start,
            span.end,
            "unclosed delimiter",
        ));
    }
    let end = source.text().len();
    tokens.push(Token {
        kind: Kind::End,
        span: Span { start: end, end },
    });
    Ok(tokens)
}

#[cfg(test)]
thread_local! {
    /// The longest the delimiter stack grew in this thread's last
    /// [`recognize`] runs, for the stack-charge test.
    static DELIMITER_PEAK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
mod tests {
    use super::{declared_edition, DeclaredEdition, SyntaxLimits, DELIMITER_PEAK};
    use fsl_foundation::{Source, SourceIdentity};

    /// The delimiter stack holds at most one entry per token already
    /// charged against `limits.tokens`: brackets nested 100,000 deep peak
    /// at one entry per open bracket.
    #[trace("TC-722", "FR-256-AC-1")]
    #[test]
    fn the_delimiter_stack_grows_by_at_most_one_entry_per_charged_token() {
        const DEPTH: usize = 100_000;
        let text = format!("{}1{}", "(".repeat(DEPTH), ")".repeat(DEPTH));
        let source = Source::read(
            SourceIdentity::new("agent-ix", "test:lexer"),
            "deep.native",
            text.as_bytes(),
            usize::MAX,
        )
        .expect("the source reads");
        DELIMITER_PEAK.with(|peak| peak.set(0));
        let tokens = super::recognize(&source, SyntaxLimits::default().with_tokens(usize::MAX))
            .expect("balanced brackets recognize");
        let peak = DELIMITER_PEAK.with(std::cell::Cell::get);
        assert_eq!(peak, DEPTH);
        assert!(
            peak <= tokens.len(),
            "{peak} entries for {} tokens",
            tokens.len()
        );
    }
    use fsl_foundation::Span;
    use ix_trace_rs::trace;

    /// FR-027-AC-5: the header names the edition compile routes on, past
    /// comments, whatever follows the header.
    #[trace("TC-435", "FR-027-AC-5")]
    #[test]
    fn the_header_declares_the_edition() {
        for (text, edition, start) in [
            ("language \"ix:native\" edition \"1-draft\";", "1-draft", 29),
            (
                "// c\nlanguage \"ix:native\" edition \"0-draft\"; ? ?",
                "0-draft",
                34,
            ),
            ("language \"ix:native\" edition \"9-draft\"", "9-draft", 29),
        ] {
            assert_eq!(
                declared_edition(text),
                Some(DeclaredEdition {
                    edition: edition.to_owned(),
                    span: Span {
                        start,
                        end: start + 9
                    },
                }),
                "{text}"
            );
        }
    }

    /// FR-027-AC-5: a source that does not open with an `ix:native`
    /// header declares no edition.
    #[trace("TC-435", "FR-027-AC-5")]
    #[test]
    fn a_source_without_the_header_declares_none() {
        for text in [
            "",
            "language ?",
            "language \"ix:other\" edition \"1-draft\";",
            "edition \"1-draft\";",
            "language \"ix:native\" edition 1;",
        ] {
            assert_eq!(declared_edition(text), None, "{text}");
        }
    }
}
