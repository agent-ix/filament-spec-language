// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-003: format validated complete-V1 source over the S1 lossless CST
//! (ADR-011 §6.1 layer 1, depending on F only; §6.2 `format`
//! row). Formatting rewrites whitespace between the CST's own tokens and
//! keeps every token spelling and comment in order. It admits only a
//! `ParsedSource` that `is_admissible()`; a recovering or diagnosed parse
//! refuses with a typed cause and no output.
//!
use crate::{
    CompleteCause, CompleteCode, CompleteDiagnostic, CstElement, CstToken, ParsedSource,
    Production, TokenClass, TokenKind,
};
use filament_exact::{Cancel, CancelCause};
use fsl_foundation::source::MAX_SOURCE_BYTES;
use fsl_foundation::{Phase, Setting, SettingLimits, Span};
use ix_trace_rs::implements;

/// The default output-byte ceiling: 1 MiB, replaceable by the caller.
pub const OUTPUT_BYTE_CEILING: usize = MAX_SOURCE_BYTES;

/// FR-277: caller-selected limits for formatting, including every emitted byte.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FormatLimits {
    /// Inclusive output length, including comments, indentation and final LF.
    pub output_bytes: usize,
}

impl Default for FormatLimits {
    fn default() -> Self {
        Self {
            output_bytes: OUTPUT_BYTE_CEILING,
        }
    }
}

impl FormatLimits {
    const OUTPUT_SETTING: Setting = Setting::FormatOutputBytes;

    /// Replace the output-byte bound with the supplied value, including zero.
    pub fn with_output_bytes(mut self, output_bytes: usize) -> Self {
        self.output_bytes = output_bytes;
        self
    }
}

impl SettingLimits for FormatLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        [(
            Self::OUTPUT_SETTING,
            u64::try_from(self.output_bytes).unwrap_or(u64::MAX),
        )]
        .into_iter()
        .collect()
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        if setting != Self::OUTPUT_SETTING {
            return false;
        }
        self.output_bytes = usize::try_from(bound).unwrap_or(usize::MAX);
        true
    }
}

/// Why `format` returned no output. Each arm holds the diagnostic that
/// carries its code, cause and source location.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FormatRefusal {
    /// The CST carries a recovery. The diagnostic is the input's first
    /// diagnostic, whose code the refusal keeps.
    RecoveringCst(Box<CompleteDiagnostic>),
    /// The parse carries a diagnostic and no recovery, for example a
    /// profile refusal added through `ParsedSource::prepend_diagnostic`.
    /// The diagnostic is the input's first diagnostic.
    DiagnosedSource(Box<CompleteDiagnostic>),
    /// The formatted text would exceed the selected output-byte ceiling
    /// (`resource_exhausted`/`input-bytes-exceeded`).
    OutputBudgetExhausted(Box<CompleteDiagnostic>),
    /// An established S1 invariant does not hold: a recovery with no
    /// diagnostic, or a token span that is not a UTF-8 slice of the source
    /// (`runtime_invariant`).
    BrokenInvariant(Box<CompleteDiagnostic>),
    /// The original caller's cancellation stopped formatting before publication.
    Cancelled {
        /// The cause recorded by the caller's handle.
        cause: CancelCause,
        /// The format-stage diagnostic for the stopped request.
        diagnostic: Box<CompleteDiagnostic>,
    },
}

impl FormatRefusal {
    /// The diagnostic this refusal carries.
    pub fn diagnostic(&self) -> &CompleteDiagnostic {
        match self {
            Self::RecoveringCst(diagnostic)
            | Self::DiagnosedSource(diagnostic)
            | Self::OutputBudgetExhausted(diagnostic)
            | Self::BrokenInvariant(diagnostic)
            | Self::Cancelled { diagnostic, .. } => diagnostic,
        }
    }

    /// The refusal's catalog code.
    pub fn code(&self) -> CompleteCode {
        self.diagnostic().code
    }

    /// The diagnostic this refusal carries, by value.
    pub fn into_diagnostic(self) -> Box<CompleteDiagnostic> {
        match self {
            Self::RecoveringCst(diagnostic)
            | Self::DiagnosedSource(diagnostic)
            | Self::OutputBudgetExhausted(diagnostic)
            | Self::BrokenInvariant(diagnostic)
            | Self::Cancelled { diagnostic, .. } => diagnostic,
        }
    }
}

impl std::fmt::Display for FormatRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.diagnostic().fmt(formatter)
    }
}

impl std::error::Error for FormatRefusal {}

/// Format admissible complete-V1 source under the 1 MiB output ceiling.
pub fn format(parsed: &ParsedSource) -> Result<String, FormatRefusal> {
    format_with_limits(parsed, FormatLimits::default())
}

/// Format admissible complete-V1 source under an inclusive selected
/// output-byte ceiling used as given. Every append is
/// checked before it grows the output, and a refusal returns no partial
/// string.
pub fn format_with_limit(
    parsed: &ParsedSource,
    output_bytes: usize,
) -> Result<String, FormatRefusal> {
    format_with_limits(
        parsed,
        FormatLimits::default().with_output_bytes(output_bytes),
    )
}

/// Format under the caller's typed limits without imposing a hidden ceiling.
pub fn format_with_limits(
    parsed: &ParsedSource,
    limits: FormatLimits,
) -> Result<String, FormatRefusal> {
    format_with_limits_and_cancel(parsed, limits, &Cancel::new())
}

/// Format under the caller's typed limits and original cancellation handle.
#[implements("FR-003-AC-17")]
pub fn format_with_limits_and_cancel(
    parsed: &ParsedSource,
    limits: FormatLimits,
    cancel: &Cancel,
) -> Result<String, FormatRefusal> {
    poll_format(parsed, cancel)?;
    admit(parsed)?;
    let mut output = Output {
        parsed,
        text: String::new(),
        limit: limits.output_bytes,
        cancel,
    };
    // A `bound` declaration (FR-380) ends in `]`, which no other rule ends a
    // line at, so its end offset is taken from the CST.
    let mut bound_ends = std::collections::BTreeSet::new();
    // A population bound's `[` is none of FR-003's unspaced brackets (type
    // bounds, indexes, collection values, intervals), so it keeps the space.
    let mut bound_brackets = std::collections::BTreeSet::new();
    for node in parsed.cst().nodes() {
        poll_format(parsed, cancel)?;
        if node.production() != Production::PopulationBound {
            continue;
        }
        bound_ends.insert(node.span().end);
        for child in node.children() {
            poll_format(parsed, cancel)?;
            if let CstElement::Token(index) = child {
                if let Some(token) = parsed
                    .cst()
                    .tokens()
                    .get(*index)
                    .filter(|token| token.spelling() == b"[")
                {
                    bound_brackets.insert(token.span().start);
                }
            }
        }
    }
    let mut tokens = Vec::new();
    for token in parsed.cst().tokens() {
        poll_format(parsed, cancel)?;
        if token.class() != TokenClass::Whitespace {
            tokens.push(token);
        }
    }
    let generic_angles = generic_angles(&tokens, || poll_format(parsed, cancel))?;
    let mut indent = 0_usize;
    let mut previous: Option<&CstToken> = None;
    let mut square_depth = 0_usize;
    for (index, token) in tokens.iter().copied().enumerate() {
        poll_format(parsed, cancel)?;
        let span = token.span();
        let text = output.token_text(token)?;
        if token.class() == TokenClass::Comment {
            output.begin_line(indent, span)?;
            // A comment never touches the previous token: `/` then `// c`
            // would otherwise lex as the comment `/// c`.
            if !output.text.is_empty() && !output.text.ends_with([' ', '\n']) {
                output.push(" ", span)?;
            }
            output.push(text, span)?;
            output.newline(span)?;
            previous = None;
            continue;
        }
        let spelling = token.spelling();
        let next = tokens.get(index + 1).copied();
        if spelling == b"}" {
            indent = indent.saturating_sub(1);
            output.newline(span)?;
            output.begin_line(indent, span)?;
        } else if previous.is_some_and(|previous| previous.spelling() == b"}") && is_word(token) {
            output.newline(span)?;
            output.begin_line(indent, span)?;
        } else if output.text.ends_with('\n') {
            output.begin_line(indent, span)?;
        }
        if needs_space(
            previous,
            token,
            &output.text,
            if generic_angles[index] {
                GenericAnglePosition::GenericAngle
            } else {
                GenericAnglePosition::Other
            },
            if bound_brackets.contains(&span.start) {
                BoundBracketPosition::BoundBracket
            } else {
                BoundBracketPosition::Other
            },
            if index
                .checked_sub(1)
                .is_some_and(|previous| generic_angles[previous])
            {
                GenericAnglePosition::GenericAngle
            } else {
                GenericAnglePosition::Other
            },
        ) {
            output.push(" ", span)?;
        }
        output.push(text, span)?;
        if spelling == b"{" {
            indent = indent.saturating_add(1);
            output.newline(span)?;
        } else if (spelling == b";" && square_depth == 0) || bound_ends.contains(&span.end) {
            output.newline(span)?;
        } else if spelling == b";" {
            output.push(" ", span)?;
        }
        if spelling == b"[" {
            square_depth = square_depth.saturating_add(1);
        } else if spelling == b"]" {
            square_depth = square_depth.saturating_sub(1);
        }
        if spelling == b"}" && next.is_some_and(|next| next.spelling() == b"{") {
            // Keep `match { ... } { ... }` together at the brace boundary.
        } else if spelling == b"}" && next.is_some_and(is_word) {
            output.newline(span)?;
        }
        previous = Some(token);
    }
    if !output.text.ends_with('\n') {
        let end = parsed.source().text().len();
        output.push("\n", Span { start: end, end })?;
    }
    poll_format(parsed, cancel)?;
    Ok(output.text)
}

fn poll_format(parsed: &ParsedSource, cancel: &Cancel) -> Result<(), FormatRefusal> {
    let _ = cancel.poll();
    if let Some(cause) = cancel.cause() {
        return Err(FormatRefusal::Cancelled {
            cause,
            diagnostic: crate::diagnostic::error_without_region(
                parsed.source(),
                CompleteCode::Cancelled,
                CompleteCause::CallerCancelled,
                Phase::Format,
                "formatting was cancelled",
            ),
        });
    }
    Ok(())
}

/// Admit only an unrecovered, diagnostic-free parse (FR-003 Behavior).
fn admit(parsed: &ParsedSource) -> Result<(), FormatRefusal> {
    let recovering = !parsed.cst().recoveries().is_empty();
    match (parsed.diagnostics().first(), recovering) {
        (None, false) => Ok(()),
        (Some(first), true) => Err(FormatRefusal::RecoveringCst(Box::new(first.clone()))),
        (Some(first), false) => Err(FormatRefusal::DiagnosedSource(Box::new(first.clone()))),
        (None, true) => Err(FormatRefusal::BrokenInvariant(whole_source_error(
            parsed,
            CompleteCode::RuntimeInvariant,
            CompleteCause::EstablishedInvariantBroken,
            "the CST carries a recovery with no diagnostic",
        ))),
    }
}

fn whole_source_error(
    parsed: &ParsedSource,
    code: CompleteCode,
    cause: CompleteCause,
    message: &str,
) -> Box<CompleteDiagnostic> {
    crate::diagnostic::error(
        parsed.source(),
        code,
        cause,
        Phase::Format,
        0,
        parsed.source().text().len(),
        message,
    )
}

/// Whether a token completes the braced construct before it and so stays
/// on the line of a declaration-level closing brace.
/// Whether a space separates `current` from the previous significant token.
#[derive(Clone, Copy)]
enum GenericAnglePosition {
    GenericAngle,
    Other,
}

#[derive(Clone, Copy)]
enum BoundBracketPosition {
    BoundBracket,
    Other,
}

fn needs_space(
    previous: Option<&CstToken>,
    current: &CstToken,
    output: &str,
    current_generic_angle: GenericAnglePosition,
    current_bound_bracket: BoundBracketPosition,
    previous_generic_angle: GenericAnglePosition,
) -> bool {
    let Some(previous) = previous else {
        return false;
    };
    if output.ends_with([' ', '\n']) {
        return false;
    }
    if matches!(current_generic_angle, GenericAnglePosition::GenericAngle) {
        return false;
    }
    if matches!(current_bound_bracket, BoundBracketPosition::BoundBracket) {
        return true;
    }
    if current.spelling() == b"#" || previous.spelling() == b"#" {
        return false;
    }
    if matches!(previous_generic_angle, GenericAnglePosition::GenericAngle)
        && previous.spelling() == b"<"
    {
        return false;
    }
    if previous.span().end == current.span().start
        && matches!(
            (previous.kind(), current.kind()),
            (
                TokenKind::HexPrefix | TokenKind::HexDigit,
                TokenKind::HexDigit
            )
        )
    {
        return false;
    }
    if matches!(
        current.spelling(),
        b")" | b"]" | b"[" | b"," | b";" | b"." | b"::" | b"?" | b":"
    ) {
        return false;
    }
    if current.spelling() == b"(" {
        return !matches!(previous_generic_angle, GenericAnglePosition::GenericAngle)
            && !is_call_parenthesis(previous);
    }
    if current.spelling() == b"@" || previous.spelling() == b"@" {
        return true;
    }
    !matches!(previous.spelling(), b"(" | b"[" | b"." | b"::" | b"^")
}

fn is_word(token: &CstToken) -> bool {
    token
        .spelling()
        .first()
        .is_some_and(u8::is_ascii_alphabetic)
}

fn is_call_parenthesis(previous: &CstToken) -> bool {
    if previous.spelling() == b"behaviours" {
        return false;
    }
    if previous.kind() == TokenKind::Identifier {
        return true;
    }
    matches!(
        previous.spelling(),
        b"present"
            | b"value"
            | b"deref"
            | b"ref"
            | b"pre"
            | b"size"
            | b"contains"
            | b"forall"
            | b"exists"
            | b"filter"
            | b"map"
            | b"collect"
            | b"flatMap"
            | b"flatten"
            | b"dropFirst"
            | b"removeOne"
            | b"fold"
            | b"reduce"
            | b"count"
            | b"sum"
            | b"only"
            | b"seq"
            | b"holds"
            | b"reaches"
            | b"rational"
            | b"decimal"
            | b"float32"
            | b"float64"
            | b"Text"
            | b"Some"
            | b"decreases"
    )
}

fn generic_angles(
    tokens: &[&CstToken],
    mut poll: impl FnMut() -> Result<(), FormatRefusal>,
) -> Result<Vec<bool>, FormatRefusal> {
    let mut generic = vec![false; tokens.len()];
    let mut depth = 0_usize;
    for (index, token) in tokens.iter().enumerate() {
        poll()?;
        match token.spelling() {
            b"<" if depth > 0
                || index > 0
                    && matches!(
                        tokens[index - 1].spelling(),
                        b"Option"
                            | b"Sequence"
                            | b"Set"
                            | b"Bag"
                            | b"OrderedSet"
                            | b"Reference"
                            | b"Population"
                            | b"Quantity"
                            | b"convert"
                            | b"allInstances"
                            | b"lookup"
                            | b"size"
                            | b"count"
                            | b"sum"
                            | b"fold"
                            | b"reduce"
                    ) =>
            {
                generic[index] = true;
                depth = depth.saturating_add(1);
            }
            b">" if depth > 0 => {
                generic[index] = true;
                depth -= 1;
            }
            _ => {}
        }
    }
    Ok(generic)
}

/// The output under construction and its inclusive byte ceiling.
struct Output<'a> {
    parsed: &'a ParsedSource,
    text: String,
    limit: usize,
    cancel: &'a Cancel,
}

impl<'a> Output<'a> {
    /// A token's exact text, sliced from the source by the token's span.
    fn token_text(&self, token: &CstToken) -> Result<&'a str, FormatRefusal> {
        let span = token.span();
        self.parsed
            .source()
            .text()
            .get(span.start..span.end)
            .ok_or_else(|| {
                FormatRefusal::BrokenInvariant(whole_source_error(
                    self.parsed,
                    CompleteCode::RuntimeInvariant,
                    CompleteCause::EstablishedInvariantBroken,
                    "a lossless CST token span is not a UTF-8 slice of its source",
                ))
            })
    }

    fn push(&mut self, value: &str, span: Span) -> Result<(), FormatRefusal> {
        poll_format(self.parsed, self.cancel)?;
        if self
            .text
            .len()
            .checked_add(value.len())
            .is_none_or(|length| length > self.limit)
        {
            let mut diagnostic = crate::diagnostic::resource_exhausted(
                self.parsed.source(),
                Phase::Format,
                span,
                fsl_foundation::SyntaxLimit::SourceBytes { bound: self.limit },
            );
            diagnostic.code = CompleteCode::ResourceExhausted;
            let actual = u128::try_from(self.text.len())
                .unwrap_or(u128::MAX)
                .saturating_add(u128::try_from(value.len()).unwrap_or(u128::MAX));
            diagnostic.message = format!(
                "format output-byte limit {} reached ({} emitted UTF-8 bytes); raise {} with FormatLimits.output_bytes or format_with_limit",
                self.limit, actual, FormatLimits::OUTPUT_SETTING.name()
            );
            return Err(FormatRefusal::OutputBudgetExhausted(diagnostic));
        }
        self.text.push_str(value);
        Ok(())
    }

    fn begin_line(&mut self, indent: usize, span: Span) -> Result<(), FormatRefusal> {
        if self.text.is_empty() || self.text.ends_with('\n') {
            for _ in 0..indent {
                self.push("  ", span)?;
            }
        }
        Ok(())
    }

    /// End the current line. A comment's own trailing spaces are part of its
    /// spelling and stay.
    fn newline(&mut self, span: Span) -> Result<(), FormatRefusal> {
        if !self.text.is_empty() && !self.text.ends_with('\n') {
            self.push("\n", span)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_foundation::SourceIdentity;
    use ix_trace_rs::trace;

    fn parse(text: &str) -> ParsedSource {
        let context = crate::ParserContext::new();
        crate::parse(
            &context,
            SourceIdentity {
                authority: "test".into(),
                identity: "test:format".into(),
            },
            "format.quire",
            text.as_bytes(),
            crate::SyntaxLimits::default(),
        )
        .expect("the source reads")
    }

    #[test]
    #[trace("TC-404", "FR-003-AC-17")]
    fn formatting_uses_the_original_cancellation_handle() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::{Arc, OnceLock};

        let parsed = parse("language \"ix:native\" edition \"1-draft\"; profile v=\"filament.value.complete/v1\"; function f using v(): Boolean pure { true }");
        assert!(parsed.is_admissible());
        let limits = FormatLimits::default();
        let live = Cancel::new();
        assert_eq!(
            format_with_limits(&parsed, limits),
            format_with_limits_and_cancel(&parsed, limits, &live)
        );
        live.cancel(CancelCause::Requested);
        assert!(matches!(
            format_with_limits_and_cancel(&parsed, limits, &live),
            Err(FormatRefusal::Cancelled { cause: CancelCause::Requested, diagnostic })
              if diagnostic.code == CompleteCode::Cancelled
        ));

        let slot = Arc::new(OnceLock::<Cancel>::new());
        let owner = Arc::downgrade(&slot);
        let polls = AtomicUsize::new(0);
        let cancel = Cancel::observing(move || {
            if polls.fetch_add(1, Ordering::Relaxed) == 10 {
                owner
                    .upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(CancelCause::Deadline);
            }
        });
        slot.set(cancel.clone()).unwrap();
        assert!(matches!(
            format_with_limits_and_cancel(&parsed, limits, &cancel),
            Err(FormatRefusal::Cancelled { cause: CancelCause::Deadline, diagnostic })
              if diagnostic.code == CompleteCode::Cancelled
        ));
    }

    fn significant(parsed: &ParsedSource) -> Vec<(TokenClass, Vec<u8>)> {
        parsed
            .cst()
            .tokens()
            .iter()
            .filter(|token| token.class() != TokenClass::Whitespace)
            .map(|token| (token.class(), token.spelling().to_vec()))
            .collect()
    }

    const HEADER: &str = concat!(
        "language \"ix:native\" edition \"1-draft\";\n",
        "profile v = \"filament.value.complete/v1\";\n",
    );

    #[trace("TC-013", "FR-003-AC-1", "FR-003-AC-2", "FR-003-AC-3")]
    #[test]
    fn formatter_preserves_ordered_token_and_comment_spellings() {
        for declarations in [
            "function f using v(x: Int[0, 9]): Int[0, 10] pure { let y = x in if y > 0 then y + 1 else 0 }",
            "function g using v(xs: Sequence<Int[0, 9]>[0, 4]): Boolean pure { forall(x in xs: exists(y in xs: x = y)) }",
            "record Point { x: Int[0, 9]; y: Text[0, 4; nfc]?; }\ntuple Pair(Int[0, 9], Boolean);",
            "type Digit = Int[0, 9];\nfunction h using v(p: Point): Int[0, 9] pure { p.x }",
            "function k using v(): Boolean pure { not not (true // retained café comment  \n and false) }",
            "function m using v(): Rational[0, 1; 1, 4] pure { rational(1, 2) }",
            "function d using v(x: Rational[0, 9; 1, 9]): Rational[0, 9; 1, 9] pure { x / // divide\n rational(3, 1) }",
            "function c using v(): Boolean pure { true// c\n }",
        ] {
            let source = format!("// leading comment\n{HEADER}{declarations}\n");
            let parsed = parse(&source);
            assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
            let formatted = format(&parsed).expect("admissible source formats");
            let reparsed = parse(&formatted);
            assert!(reparsed.is_admissible(), "{formatted}");
            assert_eq!(significant(&parsed), significant(&reparsed), "{formatted}");
            assert!(formatted.contains("// leading comment"));
            assert_eq!(format(&reparsed).expect("formats again"), formatted);
        }
    }

    #[trace("TC-013", "FR-003-AC-2")]
    #[test]
    fn a_comment_never_joins_the_token_before_it() {
        let parsed = parse(&format!(
            "{HEADER}function d using v(x: Rational[0, 9; 1, 9]): Rational[0, 9; 1, 9] pure {{ x / // divide\n rational(3, 1) }}\nfunction c using v(): Boolean pure {{ true// c\n }}\n"
        ));
        let formatted = format(&parsed).expect("admissible source formats");
        assert!(formatted.contains("x / // divide\n"), "{formatted}");
        assert!(formatted.contains("true // c\n"), "{formatted}");
    }

    /// FR-380: a `bound` declaration has no closing `;` or `}`, so each one
    /// still ends its own line.
    #[trace("TC-013", "FR-003-AC-3")]
    #[test]
    fn a_population_bound_ends_its_own_line() {
        let parsed = parse(&format!(
            "{HEADER}bound A on M::orders [8] bound B on M::people [2] invariant I using v on M::Order at current {{ true }} bound C on M::staff [0]\n"
        ));
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let formatted = format(&parsed).expect("admissible source formats");
        let expected = format!(
            "{HEADER}bound A on M::orders [8]\nbound B on M::people [2]\ninvariant I using v on M::Order at current {{\n  true\n}}\nbound C on M::staff [0]\n"
        );
        assert_eq!(formatted, expected);
        assert_eq!(
            format(&parse(&formatted)).expect("formats again"),
            formatted
        );
    }

    #[trace("TC-013", "FR-003-AC-3")]
    #[test]
    fn a_closing_brace_before_a_word_starts_a_new_line() {
        let parsed = parse(&format!(
            "{HEADER}record P {{ x: Int[0, 9]; }} function f using v(b: Boolean): Int[0, 9] pure {{ if b then P {{ x: 1 }}.x else 0 }}\n"
        ));
        let formatted = format(&parsed).expect("admissible source formats");
        let expected = format!(
            "{HEADER}record P {{\n  x: Int[0, 9];\n}}\nfunction f using v(b: Boolean): Int[0, 9] pure {{\n  if b then P {{\n    x: 1\n  }}.x else 0\n}}\n"
        );
        assert_eq!(formatted, expected);
        assert_eq!(
            format(&parse(&formatted)).expect("formats again"),
            formatted
        );
    }
}
