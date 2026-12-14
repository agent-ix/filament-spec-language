// SPDX-License-Identifier: AGPL-3.0-or-later
//! One bounded interpreter for the declarative complete-V1 grammar.
use std::cell::Cell;
use std::collections::BTreeSet;
use std::rc::Rc;

use logos::Logos;

use super::cst::{
    self, CstElement, LosslessCst, Production, RawNode, Recovery, RecoveryKind, TokenClass,
    TokenKind,
};
use super::diagnostic::{CompleteCause, HostCause};
use super::grammar::{self, Grammar, Rule, Terminal};
use super::{
    CompleteCode, CompleteDiagnostic, ExtensionForms, ParsedSource, ParserContext, ParserWork,
};
use crate::lexer::SyntaxLimits;
use crate::token::{Kind, LexError};
use filament_exact::Cancel;
use filament_semantic_value::selection::valid_selection_identity;
use fsl_foundation::selection::{
    AuthoredProfileSelection, ImportSelection, ModelSelection, SourceSelections,
};
use fsl_foundation::{Phase, Source, Span, SyntaxLimit};
use ix_trace_rs::implements;

#[derive(Clone, Debug)]
struct Significant {
    kind: Option<Kind>,
    span: Span,
    spelling: Box<str>,
}

impl Significant {
    /// FR-035-AC-7: whether this token can name a function or predicate or
    /// select its profile alias. `helper`, `rec`, `cast` and `Tuple` are
    /// ordinary identifiers under `1-draft` (FSpec FR-339-AC-5), so every
    /// identifier-shaped spelling can.
    fn names(&self) -> bool {
        crate::token::identifier_spelling(&self.spelling)
    }
}

type Scan = (
    Vec<super::CstToken>,
    Vec<Significant>,
    Vec<CompleteDiagnostic>,
    Vec<Recovery>,
);

pub(crate) const DEFAULT_SYNTAX_DIAGNOSTICS: usize = 100;
const EXPECTED_ALTERNATIVE_BOUND: usize = 12;

#[cfg(test)]
std::thread_local! {
    static TERMINAL_DESCRIPTION_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Expected<'g> {
    Terminal(&'g Terminal),
    Production(Production),
    Text(&'static str),
}

impl Expected<'_> {
    #[implements("NFR-141-AC-8")]
    fn description(self) -> String {
        match self {
            Self::Terminal(terminal) => terminal.description(),
            Self::Production(production) => format!("{production:?}"),
            Self::Text(text) => (*text).into(),
        }
    }

    #[implements("NFR-141-AC-8")]
    fn matches_spelling(self, spelling: &str) -> bool {
        match self {
            Self::Terminal(
                Terminal::Exact(value) | Terminal::Literal(value) | Terminal::ContextualWord(value),
            ) => *value == spelling,
            Self::Terminal(Terminal::ExtensionKeyword(value)) => value.as_ref() == spelling,
            _ => false,
        }
    }
}

const INLINE_EXPECTATIONS: usize = 4;

#[derive(Clone, Debug)]
struct ExpectedSet<'g> {
    inline: [Option<Expected<'g>>; INLINE_EXPECTATIONS],
    inline_len: usize,
    overflow: Vec<Expected<'g>>,
}

impl<'g> ExpectedSet<'g> {
    #[implements("NFR-141-AC-8")]
    fn one(expected: Expected<'g>) -> Self {
        let mut inline = [None; INLINE_EXPECTATIONS];
        inline[0] = Some(expected);
        Self {
            inline,
            inline_len: 1,
            overflow: Vec::new(),
        }
    }

    #[implements("NFR-141-AC-8")]
    fn iter(&self) -> impl Iterator<Item = Expected<'g>> + '_ {
        self.inline[..self.inline_len]
            .iter()
            .flatten()
            .chain(self.overflow.iter())
            .copied()
    }

    #[implements("NFR-141-AC-8")]
    fn insert(&mut self, expected: Expected<'g>) {
        if self.iter().any(|existing| existing == expected) {
            return;
        }
        if self.inline_len < INLINE_EXPECTATIONS {
            self.inline[self.inline_len] = Some(expected);
            self.inline_len += 1;
        } else {
            self.overflow.push(expected);
        }
    }

    #[implements("NFR-141-AC-8")]
    fn extend(&mut self, other: &Self) {
        for expected in other.iter() {
            self.insert(expected);
        }
    }

    #[implements("NFR-141-AC-8")]
    fn contains_spelling(&self, spelling: &str) -> bool {
        self.iter()
            .any(|expected| expected.matches_spelling(spelling))
    }

    #[implements("NFR-141-AC-8")]
    fn contains_description(&self, description: &str) -> bool {
        self.iter()
            .any(|expected| matches!(expected, Expected::Text(value) if value == description))
    }

    #[implements("NFR-141-AC-8")]
    fn descriptions(&self) -> BTreeSet<String> {
        self.iter().map(Expected::description).collect()
    }

    #[implements("NFR-141-AC-8")]
    fn joined_descriptions(&self) -> String {
        self.descriptions()
            .into_iter()
            .collect::<Vec<_>>()
            .join(" or ")
    }
}

#[derive(Clone, Debug)]
struct Failure<'g> {
    position: usize,
    expected: ExpectedSet<'g>,
}

impl<'g> Failure<'g> {
    #[implements("NFR-141-AC-8")]
    fn expected(position: usize, expected: Expected<'g>) -> Self {
        Self {
            position,
            expected: ExpectedSet::one(expected),
        }
    }

    #[implements("NFR-141-AC-8")]
    fn merge(mut self, other: Self) -> Self {
        match other.position.cmp(&self.position) {
            std::cmp::Ordering::Greater => other,
            std::cmp::Ordering::Equal => {
                self.expected.extend(&other.expected);
                self
            }
            std::cmp::Ordering::Less => self,
        }
    }
}

fn format_expected(
    tokens: &[Significant],
    position: usize,
    expected: &BTreeSet<String>,
    reserved_words: &BTreeSet<&'static str>,
) -> String {
    if let Some(token) = tokens.get(position) {
        if reserved_words.contains(token.spelling.as_ref())
            && expected.iter().any(|item| {
                item.as_bytes() == b"identifier"
                    || item.as_bytes().starts_with(b"identifier or ")
                    || item.as_bytes().starts_with(b"type name other than ")
            })
        {
            return format!("`{}` is a reserved word", token.spelling);
        }
    }

    let lowercase_hex_digits = (b'0'..=b'9')
        .chain(b'a'..=b'f')
        .map(|byte| format!("`{}`", byte as char))
        .collect::<BTreeSet<_>>();
    if expected == &lowercase_hex_digits
        && tokens.get(position).is_some_and(|token| {
            token.spelling.len() == 1
                && token
                    .spelling
                    .chars()
                    .next()
                    .is_some_and(|character| ('A'..='F').contains(&character))
        })
    {
        return "expected a lowercase hex digit".into();
    }

    if expected.len() > EXPECTED_ALTERNATIVE_BOUND {
        return if expected.get("decimal literal").is_some()
            || expected.get("quoted string").is_some()
        {
            "expected an expression".into()
        } else {
            "expected a declaration".into()
        };
    }

    let expression_start = expected.get("true").is_some()
        || expected.get("false").is_some()
        || expected.get("decimal literal").is_some() && expected.get("quoted string").is_some()
        || expected.get("identifier").is_some()
        || expected
            .iter()
            .any(|item| item.as_bytes().starts_with(b"identifier or "));
    let mut alternatives = expected
        .iter()
        .filter(|item| !item.as_bytes().starts_with(b"one of `"))
        .filter(|item| !(expression_start && item.as_bytes() == b"decimal literal"))
        .cloned()
        .collect::<Vec<_>>();
    if alternatives.is_empty() {
        alternatives.push("an expression".into());
    }
    format!("expected {}", alternatives.join(" or "))
}

#[implements("FR-762-AC-7", "NFR-141-AC-8", "NFR-141-AC-9", "NFR-141-AC-10")]
#[ix_trace_rs::string_edge]
pub(super) fn parse(
    source: Source,
    limits: SyntaxLimits,
    cancel: &Cancel,
    forms: &ExtensionForms,
    context: &ParserContext,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    let custom_grammar =
        (!forms.productions().is_empty()).then(|| grammar::complete_v1_with(forms));
    let grammar = custom_grammar.as_ref().unwrap_or(&context.grammar);
    let custom_compounds = custom_grammar
        .as_ref()
        .map(grammar::complete_compound_spellings);
    let compounds = custom_compounds
        .as_deref()
        .unwrap_or(&context.compound_spellings);
    let custom_reserved_words = custom_grammar
        .as_ref()
        .map(grammar::complete_reserved_words);
    let reserved_words = custom_reserved_words
        .as_ref()
        .unwrap_or(&context.reserved_words);
    let (tokens, significant, mut diagnostics, mut recoveries) =
        scan(&source, limits, compounds, cancel)?;
    if diagnostics.len() > limits.diagnostics {
        let cut_span = diagnostics[limits.diagnostics].byte_span().unwrap_or(Span {
            start: source.text().len(),
            end: source.text().len(),
        });
        diagnostics.truncate(limits.diagnostics);
        diagnostics.push(*super::diagnostic::error(
            &source,
            CompleteCode::InvalidSyntax,
            CompleteCause::DiagnosticListCut,
            Phase::Parse,
            cut_span.start,
            cut_span.end,
            format!(
                "the diagnostic list was cut after {} syntax errors; raise s1.diagnostics to see the rest",
                limits.diagnostics
            ),
        ));
    }
    let work = Rc::new(Cell::new(ParserWork::default()));
    let prelude_nodes = selection_prelude_nodes(
        &source,
        grammar,
        reserved_words,
        &significant,
        limits,
        cancel,
        &work,
    );
    let declaration_words = declaration_starts(grammar);
    let declaration_token_starts: Vec<_> = significant
        .iter()
        .filter(|token| declaration_words.contains(token.spelling.as_ref()))
        .map(|token| token.span.start)
        .collect();
    let (matched, parse_significant, mut parser_diagnostics, parser_recoveries) =
        parse_with_declaration_recovery(
            &source,
            grammar,
            significant,
            &diagnostics,
            reserved_words,
            limits,
            cancel,
            &work,
        )?;
    // A lexical refusal fails the parse as a parser diagnostic does: the
    // declarations behind it never matched, so the selections they hold are
    // unread rather than malformed (FR-762 "Lexical errors").
    let parser_failed = !parser_diagnostics.is_empty() || !diagnostics.is_empty();
    diagnostics.append(&mut parser_diagnostics);
    recoveries.extend(parser_recoveries);
    diagnostics
        .sort_by_key(|diagnostic| diagnostic.byte_span().map_or(usize::MAX, |span| span.start));

    let (mut nodes, root) = if let Some(forest) = matched {
        lower_tree(&source, &parse_significant, &forest)
    } else {
        (
            vec![RawNode {
                production: Production::CompleteUnit,
                span: Span {
                    start: 0,
                    end: source.text().len(),
                },
                children: Vec::new(),
            }],
            0,
        )
    };
    // A declaration the recovery skipped is kept as a `Declaration` node,
    // whether or not the declarations around it matched (FR-762-AC-3, AC-9).
    {
        let recovered_declarations: Vec<_> = recoveries
            .iter()
            .filter(|recovery| recovery.expected == "next declaration")
            .filter(|recovery| {
                declaration_token_starts
                    .binary_search(&recovery.span.start)
                    .is_ok()
            })
            .map(|recovery| recovery.span)
            .collect();
        for span in recovered_declarations {
            let child = nodes.len();
            nodes.push(RawNode {
                production: Production::Declaration,
                span,
                children: Vec::new(),
            });
            let at = nodes.get(root).map_or(0, |unit| {
                unit.children
                    .iter()
                    .take_while(|sibling| match sibling {
                        CstElement::Node(index) => nodes
                            .get(*index)
                            .is_none_or(|node| node.span.start < span.start),
                        CstElement::Token(_) => true,
                    })
                    .count()
            });
            if let Some(unit) = nodes.get_mut(root) {
                unit.children.insert(at, CstElement::Node(child));
            }
        }
    }
    let parsed_selections = nodes.iter().any(|node| {
        matches!(
            node.production,
            Production::Profile | Production::ImportDeclaration | Production::Model
        )
    });
    // A failed parse still reports the header selections its prelude holds,
    // so a caller can select the extensions the unit names (FR-354 "Compile
    // path" step 1); the prelude's own diagnostics are not reported
    // there, because the parser's refusal already locates the failure.
    let mut prelude_diagnostics = Vec::new();
    let (selection_nodes, selection_diagnostics): (&[RawNode], _) = if parsed_selections {
        (&nodes, &mut diagnostics)
    } else if parser_failed {
        (&prelude_nodes, &mut prelude_diagnostics)
    } else {
        (&prelude_nodes, &mut diagnostics)
    };
    let selections = extract_selections(
        &source,
        &parse_significant,
        selection_nodes,
        selection_diagnostics,
    );
    // An unselected declaration form names the selections the unit made
    // (FR-354 "Admission"), which are known only once they are extracted.
    let summary = selection_summary(&selections);
    for diagnostic in &mut diagnostics {
        if diagnostic.cause == CompleteCause::DeclarationForm {
            diagnostic.message = format!(
                "{}; the unit's selections are {summary}",
                diagnostic.message
            );
        }
    }
    let cst = LosslessCst::new(source.clone(), tokens, nodes, root, recoveries);
    diagnostics.extend(reference_literal_spacing(&source, &cst));
    diagnostics.extend(interval_bounds(&source, &cst));
    diagnostics.extend(decimal_constructor_numbers(&source, &cst));
    for diagnostic in bit_constructor_diagnostics(&source, &cst) {
        let span = diagnostic.byte_span();
        diagnostics.retain(|existing| {
            existing.byte_span().is_none_or(|existing_span| {
                span.is_some_and(|span| {
                    existing_span.end <= span.start || span.end <= existing_span.start
                })
            })
        });
        diagnostics.push(diagnostic);
    }
    diagnostics
        .sort_by_key(|diagnostic| diagnostic.byte_span().map_or(usize::MAX, |span| span.start));
    Ok(ParsedSource::from_parts(
        source,
        cst,
        diagnostics,
        selections,
        false,
        limits,
        work.get(),
    ))
}

/// The unit's header selections in source order, as a refusal names them.
fn selection_summary(selections: &SourceSelections) -> String {
    let profiles = selections.profiles.iter().map(|selection| {
        format!(
            "profile {} = \"{}\"",
            selection.selection.alias, selection.selection.identity
        )
    });
    let imports = selections
        .imports
        .iter()
        .map(|selection| format!("import \"{}\"", selection.identity));
    let models = selections
        .models
        .iter()
        .map(|selection| format!("model {} = \"{}\"", selection.alias, selection.identity));
    let all: Vec<String> = profiles.chain(imports).chain(models).collect();
    if all.is_empty() {
        "none".into()
    } else {
        all.join(", ")
    }
}

/// Reject trivia around the reference literal's `#`; this grammar's ordinary
/// terminals intentionally ignore trivia, while FR-1000 requires the three
/// tokens of this spelling to be adjacent.
fn reference_literal_spacing(source: &Source, cst: &LosslessCst) -> Vec<CompleteDiagnostic> {
    let mut diagnostics = Vec::new();
    for node in cst.nodes() {
        if node.production() != Production::ReferenceLiteral {
            continue;
        }
        let mut name_end = None;
        let mut hash = None;
        let mut text_span = None;
        for child in node.children() {
            match *child {
                CstElement::Node(index)
                    if cst
                        .nodes()
                        .get(index)
                        .is_some_and(|n| n.production() == Production::QualifiedName) =>
                {
                    name_end = cst.nodes().get(index).map(|n| n.span().end);
                }
                CstElement::Token(index)
                    if cst
                        .tokens()
                        .get(index)
                        .is_some_and(|t| t.spelling() == b"#") =>
                {
                    hash = cst.tokens().get(index).map(|t| t.span());
                }
                CstElement::Token(index)
                    if cst
                        .tokens()
                        .get(index)
                        .is_some_and(|t| t.kind() == TokenKind::Text) =>
                {
                    text_span = cst.tokens().get(index).map(|t| t.span());
                }
                _ => {}
            }
        }
        let (Some(name_end), Some(hash), Some(text_span)) = (name_end, hash, text_span) else {
            continue;
        };
        let invalid = if name_end != hash.start {
            Some((
                hash,
                "the `#` of a reference literal must touch its type name",
            ))
        } else if hash.end != text_span.start {
            Some((
                text_span,
                "the string key of a reference literal must touch its `#`",
            ))
        } else {
            None
        };
        if let Some((span, message)) = invalid {
            diagnostics.push(*super::diagnostic::error(
                source,
                CompleteCode::InvalidSyntax,
                CompleteCause::UnexpectedToken,
                Phase::Parse,
                span.start,
                span.end,
                message,
            ));
        }
    }
    diagnostics
        .sort_by_key(|diagnostic| diagnostic.byte_span().map_or(usize::MAX, |span| span.start));
    diagnostics
}

/// Parse a unit, recovering independently at declaration boundaries. The
/// recovery path removes only a failed declaration from the parser's view;
/// the original token stream remains the lossless CST source.
type DeclarationRecovery = (
    Option<Forest>,
    Vec<Significant>,
    Vec<CompleteDiagnostic>,
    Vec<Recovery>,
);

#[implements(
    "FR-762-AC-1",
    "FR-762-AC-2",
    "FR-762-AC-3",
    "FR-762-AC-4",
    "FR-762-AC-6",
    "FR-762-AC-8",
    "FR-762-AC-9",
    "FR-762-AC-10",
    "FR-002-AC-9",
    "FR-503-AC-1"
)]
#[ix_trace_rs::string_edge]
fn parse_with_declaration_recovery(
    source: &Source,
    grammar: &Grammar,
    significant: Vec<Significant>,
    scanned: &[CompleteDiagnostic],
    reserved_words: &std::collections::BTreeSet<&'static str>,
    limits: SyntaxLimits,
    cancel: &Cancel,
    work: &Rc<Cell<ParserWork>>,
) -> Result<DeclarationRecovery, Box<CompleteDiagnostic>> {
    let lexical_spans: Vec<_> = scanned
        .iter()
        .filter(|diagnostic| diagnostic.phase == Phase::Lex)
        .filter_map(CompleteDiagnostic::byte_span)
        .collect();
    let mut tokens: Vec<_> = significant
        .into_iter()
        .filter(|token| {
            !lexical_spans
                .iter()
                .any(|span| token.span.start < span.end && span.start < token.span.end)
        })
        .collect();
    let mut diagnostics = Vec::new();
    let mut recoveries = Vec::new();
    let mut recovered_any = false;
    let mut omitted_count = 0_usize;
    let mut first_omitted_span = None;

    if scanned
        .iter()
        .any(|diagnostic| diagnostic.cause == CompleteCause::DiagnosticListCut)
    {
        return Ok((None, tokens, diagnostics, recoveries));
    }

    loop {
        let mut engine =
            Engine::new(grammar, reserved_words, &tokens, limits, cancel).with_ledger(work);
        match engine.production(Production::CompleteUnit, 0) {
            Outcome::Match(_) => {
                append_omitted_diagnostic(
                    source,
                    limits.diagnostics,
                    &mut diagnostics,
                    first_omitted_span,
                    omitted_count,
                );
                return Ok((engine.into_forest(), tokens, diagnostics, recoveries));
            }
            Outcome::Exhausted(refusal) => {
                let span = tokens.get(refusal.position).map_or(
                    Span {
                        start: source.text().len(),
                        end: source.text().len(),
                    },
                    |token| token.span,
                );
                if recovered_any || !scanned.is_empty() {
                    let reported = scanned.len().saturating_add(diagnostics.len());
                    diagnostics.push(*super::diagnostic::error(
                        source,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::DiagnosticListCut,
                        Phase::Parse,
                        span.start,
                        span.end,
                        format!(
                            "the diagnostic list was cut after {reported} syntax errors because s1.work_units was reached; raise s1.work_units to see the rest"
                        ),
                    ));
                    return Ok((None, tokens, diagnostics, recoveries));
                }
                return Err(super::diagnostic::resource_exhausted(
                    source,
                    Phase::Parse,
                    span,
                    refusal.limit,
                ));
            }
            Outcome::No(failure) => {
                if let Some((forest, recovered, recovery_span, declaration_span)) =
                    recover_at_protocol_delimiter(
                        grammar,
                        reserved_words,
                        &tokens,
                        limits,
                        cancel,
                        work,
                        failure.position,
                    )
                {
                    if scanned.len().saturating_add(diagnostics.len()) < limits.diagnostics {
                        diagnostics.push(*super::diagnostic::error(
                            source,
                            CompleteCode::InvalidSyntax,
                            CompleteCause::UnexpectedToken,
                            Phase::Parse,
                            declaration_span.start,
                            declaration_span.end,
                            "expected `}` before the next protocol declaration",
                        ));
                    } else {
                        omitted_count = omitted_count.saturating_add(1);
                        first_omitted_span.get_or_insert(declaration_span);
                    }
                    append_omitted_diagnostic(
                        source,
                        limits.diagnostics,
                        &mut diagnostics,
                        first_omitted_span,
                        omitted_count,
                    );
                    push_recovery(
                        &mut recoveries,
                        limits.diagnostics,
                        Recovery {
                            kind: RecoveryKind::Insert,
                            span: recovery_span,
                            expected: "}".into(),
                        },
                    );
                    return Ok((Some(forest), recovered, diagnostics, recoveries));
                }

                // An unknown word where a declaration starts is an unselected
                // declaration form (FR-354 "Admission"), refused as such
                // rather than recovered as a malformed header.
                let unknown_declaration = engine.starts_unknown_declaration(failure.position);
                // FSpec FR-500-AC-1: a language or edition the header names but this
                // grammar does not admit is the unit's one refusal, ahead of any recovery
                // that would report the header as malformed syntax.
                // Only a string literal in the slot is an unsupported selection; any
                // other token there is malformed syntax.
                let selection_preflight = !recovered_any
                    && selection_code(&tokens, failure.position).is_some()
                    && tokens
                        .get(failure.position)
                        .is_some_and(|token| matches!(token.kind, Some(Kind::Text(_))));
                let header_start = if recovered_any || unknown_declaration || selection_preflight {
                    None
                } else {
                    header_start_for_failure(grammar, &tokens, failure.position)
                };
                let declaration_start = if header_start.is_some() {
                    header_start
                } else if unknown_declaration || selection_preflight {
                    None
                } else {
                    engine
                        .declaration_starts
                        .iter()
                        .enumerate()
                        .take(failure.position.saturating_add(1))
                        .filter_map(|(index, started)| {
                            (index < tokens.len() && *started).then_some(index)
                        })
                        .next_back()
                        // A declaration word the engine tried right after another
                        // one (`record tuple`) is a name slot of that declaration, not
                        // a second declaration: recover from the first word, so the
                        // failed declaration is one skipped region with one diagnostic.
                        .map(|mut start| {
                            while start > 0
                                && engine
                                    .declaration_starts
                                    .get(start - 1)
                                    .copied()
                                    .unwrap_or(false)
                            {
                                start -= 1;
                            }
                            start
                        })
                };
                let Some(start) = declaration_start else {
                    if recovered_any {
                        append_omitted_diagnostic(
                            source,
                            limits.diagnostics,
                            &mut diagnostics,
                            first_omitted_span,
                            omitted_count,
                        );
                        return Ok((None, tokens, diagnostics, recoveries));
                    }
                    let span = tokens.get(failure.position).map_or(
                        Span {
                            start: source.text().len(),
                            end: source.text().len(),
                        },
                        |token| token.span,
                    );
                    let declaration_form = engine.starts_unknown_declaration(failure.position)
                        && !empty_unknown_declaration_body(&tokens, failure.position);
                    let (code, cause) = if declaration_form {
                        (
                            CompleteCode::UnsupportedConstruct,
                            CompleteCause::DeclarationForm,
                        )
                    } else {
                        selection_code(&tokens, failure.position).map_or(
                            (
                                CompleteCode::InvalidSyntax,
                                failure_cause(&tokens, failure.position),
                            ),
                            |code| (code, CompleteCause::UnsupportedSelection),
                        )
                    };
                    let expected = failure.expected.joined_descriptions();
                    let message = tokens
                        .get(failure.position)
                        .filter(|_| declaration_form)
                        .map(|token| format!("`{}` begins no declaration form", token.spelling))
                        .unwrap_or_else(|| {
                            derived_form(&tokens, &failure).map_or_else(
                                || {
                                    format_expected(
                                        &tokens,
                                        failure.position,
                                        &failure.expected.descriptions(),
                                        reserved_words,
                                    )
                                },
                                str::to_owned,
                            )
                        });
                    diagnostics.push(*super::diagnostic::error(
                        source,
                        code,
                        cause,
                        if code == CompleteCode::InvalidSyntax || declaration_form {
                            Phase::Parse
                        } else {
                            Phase::Profile
                        },
                        span.start,
                        span.end,
                        message,
                    ));
                    push_recovery(
                        &mut recoveries,
                        limits.diagnostics,
                        Recovery {
                            kind: if failure.position == tokens.len() {
                                RecoveryKind::Insert
                            } else {
                                RecoveryKind::Delete
                            },
                            span,
                            expected,
                        },
                    );
                    return Ok((None, tokens, diagnostics, recoveries));
                };

                let next = if is_header_start(&tokens[start]) {
                    next_header_resumption(grammar, &tokens, start, failure.position)
                } else {
                    // A failing word that directly follows a declaration word is that
                    // declaration's own name slot, so the resumption point is after it.
                    let in_name_slot = failure.position > start
                        && failure.position.checked_sub(1).is_some_and(|before| {
                            engine.declaration_starts.get(before).copied() == Some(true)
                        });
                    next_declaration_start(
                        grammar,
                        source,
                        &tokens,
                        failure
                            .position
                            .saturating_add(usize::from(in_name_slot))
                            .max(start.saturating_add(1)),
                        start,
                    )
                };
                let end = next.unwrap_or(tokens.len());
                let region = if start < end {
                    Span {
                        start: tokens[start].span.start,
                        end: tokens[end - 1].span.end,
                    }
                } else {
                    tokens.get(start).map_or(
                        Span {
                            start: source.text().len(),
                            end: source.text().len(),
                        },
                        |token| token.span,
                    )
                };
                let has_lexical_error = lexical_spans
                    .iter()
                    .any(|span| span.start < region.end && region.start < span.end);
                if next.is_none()
                    && !has_lexical_error
                    && failure.expected.contains_description(";")
                {
                    let insertion_span = failure_span(source, &tokens, failure.position);
                    let mut inserted = tokens.clone();
                    inserted.insert(
                        failure.position.min(inserted.len()),
                        Significant {
                            kind: None,
                            span: Span {
                                start: insertion_span.start,
                                end: insertion_span.start,
                            },
                            spelling: ";".into(),
                        },
                    );
                    let mut retry = Engine::new(grammar, reserved_words, &inserted, limits, cancel)
                        .with_ledger(work);
                    if let Outcome::Match(_) = retry.production(Production::CompleteUnit, 0) {
                        let span = failure_span(source, &tokens, failure.position);
                        let expected = failure.expected.joined_descriptions();
                        let message = derived_form(&tokens, &failure).map_or_else(
                            // Explain query type arguments at the parser's
                            // failure point before falling back to grammar details.
                            // `count<T>` and `sum<T>` accept declared names.
                            || {
                                format_expected(
                                    &tokens,
                                    failure.position,
                                    &failure.expected.descriptions(),
                                    reserved_words,
                                )
                            },
                            str::to_owned,
                        );
                        if scanned.len().saturating_add(diagnostics.len()) < limits.diagnostics {
                            diagnostics.push(*super::diagnostic::error(
                                source,
                                CompleteCode::InvalidSyntax,
                                CompleteCause::UnexpectedToken,
                                Phase::Parse,
                                span.start,
                                span.end,
                                message,
                            ));
                        } else {
                            omitted_count = omitted_count.saturating_add(1);
                            first_omitted_span.get_or_insert(span);
                        }
                        append_omitted_diagnostic(
                            source,
                            limits.diagnostics,
                            &mut diagnostics,
                            first_omitted_span,
                            omitted_count,
                        );
                        push_recovery(
                            &mut recoveries,
                            limits.diagnostics,
                            Recovery {
                                kind: RecoveryKind::Insert,
                                span,
                                expected,
                            },
                        );
                        return Ok((retry.into_forest(), inserted, diagnostics, recoveries));
                    }
                }
                if !has_lexical_error {
                    let span = failure_span(source, &tokens, failure.position);
                    let message = derived_form(&tokens, &failure)
                        .or_else(|| declared_type_name_hint(&tokens, failure.position))
                        .map_or_else(
                            || {
                                format_expected(
                                    &tokens,
                                    failure.position,
                                    &failure.expected.descriptions(),
                                    reserved_words,
                                )
                            },
                            str::to_owned,
                        );
                    if scanned.len().saturating_add(diagnostics.len()) < limits.diagnostics {
                        diagnostics.push(*super::diagnostic::error(
                            source,
                            CompleteCode::InvalidSyntax,
                            failure_cause(&tokens, failure.position),
                            Phase::Parse,
                            span.start,
                            span.end,
                            message,
                        ));
                    } else {
                        omitted_count = omitted_count.saturating_add(1);
                        first_omitted_span.get_or_insert(span);
                    }
                }
                push_recovery(
                    &mut recoveries,
                    limits.diagnostics,
                    Recovery {
                        kind: RecoveryKind::Delete,
                        span: region,
                        expected: "next declaration".into(),
                    },
                );
                tokens.drain(start..end);
                recovered_any = true;
                if next.is_none() && tokens.is_empty() {
                    append_omitted_diagnostic(
                        source,
                        limits.diagnostics,
                        &mut diagnostics,
                        first_omitted_span,
                        omitted_count,
                    );
                    return Ok((None, tokens, diagnostics, recoveries));
                }
            }
        }
    }
}

/// The cause of a parse failure at `position`: a malformed numeric spelling is a
/// lexical `invalid-token` (FR-091-AC-58) wherever the failure is recovered, the
/// end of input is `unexpected-end`, and anything else `unexpected-token`.
fn failure_cause(tokens: &[Significant], position: usize) -> CompleteCause {
    if position == tokens.len() {
        CompleteCause::UnexpectedEnd
    } else if malformed_decimal_argument(tokens, position) {
        CompleteCause::InvalidToken
    } else {
        CompleteCause::UnexpectedToken
    }
}

fn failure_span(source: &Source, tokens: &[Significant], position: usize) -> Span {
    tokens.get(position).map_or(
        Span {
            start: source.text().len(),
            end: source.text().len(),
        },
        |token| token.span,
    )
}

/// Bit constructors have a closed, width-specific hexadecimal token shape.
/// If a constructor-shaped call violates that shape, report the spelling
/// failure at the constructor instead of exposing a later parser-recovery token.
#[implements("FR-397-AC-11", "FR-091-AC-49")]
fn bit_constructor_diagnostics(source: &Source, cst: &LosslessCst) -> Vec<CompleteDiagnostic> {
    let text = source.text();
    let bytes = text.as_bytes();
    let constructor_starts: BTreeSet<usize> = cst
        .tokens()
        .iter()
        .filter(|token| {
            token.class() == TokenClass::Token
                && matches!(token.spelling(), b"float32" | b"float64")
        })
        .map(|token| token.span().start)
        .collect();
    let mut diagnostics = Vec::new();
    let mut cursor = 0;
    while cursor < bytes.len() {
        let (name, digits) = if bytes[cursor..].starts_with(b"float32") {
            (b"float32".as_slice(), 8)
        } else if bytes[cursor..].starts_with(b"float64") {
            (b"float64".as_slice(), 16)
        } else {
            cursor += 1;
            continue;
        };
        let start = cursor;
        if !constructor_starts.contains(&start) {
            cursor += 1;
            continue;
        }
        if start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_') {
            cursor += 1;
            continue;
        }
        let after_name = cursor + name.len();
        if after_name < bytes.len()
            && (bytes[after_name].is_ascii_alphanumeric() || bytes[after_name] == b'_')
        {
            cursor = after_name;
            continue;
        }
        let mut at = after_name;
        skip_trivia(bytes, &mut at);
        if bytes.get(at) != Some(&b'(') {
            cursor = after_name;
            continue;
        }
        at += 1;
        skip_trivia(bytes, &mut at);
        let has_bits = bytes.get(at..at + 4) == Some(b"bits");
        if has_bits {
            at += 4;
            skip_trivia(bytes, &mut at);
        }
        let has_colon = bytes.get(at) == Some(&b':');
        if has_colon {
            at += 1;
            skip_trivia(bytes, &mut at);
        }
        let payload_start = at;
        while bytes.get(at).is_some_and(|byte| {
            !byte.is_ascii_whitespace() && *byte != b')' && !bytes[at..].starts_with(b"//")
        }) {
            at += 1;
        }
        let payload = &bytes[payload_start..at];
        let uppercase_hex = payload.starts_with(b"0x")
            && payload
                .get(2..)
                .is_some_and(|hex| hex.iter().any(|byte| (b'A'..=b'F').contains(byte)));
        let valid_payload = payload.len() == digits + 2
            && payload.starts_with(b"0x")
            && payload[2..]
                .iter()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(byte));
        skip_trivia(bytes, &mut at);
        let has_close = bytes.get(at) == Some(&b')');
        let valid = has_bits && has_colon && valid_payload && has_close;
        if !valid {
            let end = if has_close {
                at + 1
            } else {
                at.max(payload_start)
            };
            let message = if uppercase_hex {
                "expected a lowercase hex digit".to_owned()
            } else {
                format!("malformed {name:?} bit constructor")
            };
            diagnostics.push(*super::diagnostic::error(
                source,
                CompleteCode::InvalidSyntax,
                CompleteCause::InvalidToken,
                Phase::Parse,
                start,
                end.max(start + name.len()),
                message,
            ));
        }
        cursor = (at + usize::from(has_close)).max(start + name.len());
    }
    diagnostics
}

fn skip_trivia(bytes: &[u8], at: &mut usize) {
    loop {
        while bytes.get(*at).is_some_and(u8::is_ascii_whitespace) {
            *at += 1;
        }
        if bytes.get(*at..).is_some_and(|tail| tail.starts_with(b"//")) {
            *at += 2;
            while bytes
                .get(*at)
                .is_some_and(|byte| *byte != b'\n' && *byte != b'\r')
            {
                *at += 1;
            }
        } else {
            break;
        }
    }
}

fn append_omitted_diagnostic(
    source: &Source,
    bound: usize,
    diagnostics: &mut Vec<CompleteDiagnostic>,
    first_omitted_span: Option<Span>,
    omitted_count: usize,
) {
    if omitted_count == 0 {
        return;
    }
    let span = first_omitted_span.unwrap_or(Span {
        start: source.text().len(),
        end: source.text().len(),
    });
    diagnostics.push(*super::diagnostic::error(
        source,
        CompleteCode::InvalidSyntax,
        CompleteCause::DiagnosticListCut,
        Phase::Parse,
        span.start,
        span.end,
        format!(
            "the diagnostic list was cut after {bound} syntax errors; raise s1.diagnostics to see the rest"
        ),
    ));
}

fn push_recovery(recoveries: &mut Vec<Recovery>, bound: usize, recovery: Recovery) {
    if recoveries.len() < bound {
        recoveries.push(recovery);
    }
}

fn is_header_start(token: &Significant) -> bool {
    matches!(
        token.spelling.as_ref(),
        "language" | "profile" | "import" | "model"
    )
}

fn header_start_for_failure(
    grammar: &Grammar,
    tokens: &[Significant],
    position: usize,
) -> Option<usize> {
    let header = tokens
        .iter()
        .enumerate()
        .take(position.saturating_add(1))
        .filter_map(|(index, token)| is_header_start(token).then_some(index))
        .next_back()?;
    let declaration_words = declaration_starts(grammar);
    let declaration_after_header = tokens
        .iter()
        .enumerate()
        .take(position.saturating_add(1))
        .skip(header.saturating_add(1))
        .any(|(_, token)| declaration_words.contains(token.spelling.as_ref()));
    (!declaration_after_header).then_some(header)
}

#[ix_trace_rs::string_edge]
fn next_header_resumption(
    grammar: &Grammar,
    tokens: &[Significant],
    start: usize,
    failure: usize,
) -> Option<usize> {
    let starts = declaration_starts(grammar);
    let mut delimiters = Vec::new();
    for (position, token) in tokens.iter().enumerate().skip(start) {
        match token.spelling.as_ref() {
            "(" | "[" | "{" => delimiters.push(token.spelling.as_ref()),
            ")" if delimiters.last() == Some(&"(") => {
                delimiters.pop();
            }
            "]" if delimiters.last() == Some(&"[") => {
                delimiters.pop();
            }
            "}" if delimiters.last() == Some(&"{") => {
                delimiters.pop();
            }
            ";" if position >= failure && delimiters.is_empty() => {
                return tokens.get(position + 1).map(|_| position + 1);
            }
            _ => {}
        }
        if position > failure
            && delimiters.is_empty()
            && (starts.contains(token.spelling.as_ref()) || is_header_start(token))
        {
            return Some(position);
        }
    }
    None
}

#[ix_trace_rs::string_edge]
fn next_declaration_start(
    grammar: &Grammar,
    source: &Source,
    tokens: &[Significant],
    from: usize,
    declaration: usize,
) -> Option<usize> {
    let starts = declaration_starts(grammar);
    let mut delimiters = Vec::new();
    let mut previous_end = tokens.get(declaration).map_or(0, |token| token.span.start);
    for (position, token) in tokens.iter().enumerate().skip(declaration) {
        let line_start = source.text()[previous_end..token.span.start]
            .bytes()
            .any(|byte| matches!(byte, b'\n' | b'\r'));
        if position >= from && delimiters.is_empty() && starts.contains(token.spelling.as_ref()) {
            return Some(position);
        }
        if position >= from
            && !delimiters.is_empty()
            && line_start
            && starts.contains(token.spelling.as_ref())
        {
            return Some(position);
        }
        match token.spelling.as_ref() {
            "(" | "[" | "{" => delimiters.push(token.spelling.as_ref()),
            ")" if delimiters.last() == Some(&"(") => {
                delimiters.pop();
            }
            "]" if delimiters.last() == Some(&"[") => {
                delimiters.pop();
            }
            "}" if delimiters.last() == Some(&"{") => {
                delimiters.pop();
            }
            _ => {}
        }
        previous_end = token.span.end;
    }
    None
}

fn declaration_starts(grammar: &Grammar) -> BTreeSet<String> {
    fn first(
        rule: &Rule,
        grammar: &Grammar,
        seen: &mut BTreeSet<Production>,
        output: &mut BTreeSet<String>,
    ) {
        match rule {
            Rule::Terminal(
                Terminal::Exact(word) | Terminal::Literal(word) | Terminal::ContextualWord(word),
            ) => {
                output.insert((*word).to_owned());
            }
            Rule::Terminal(Terminal::ExtensionKeyword(word)) => {
                output.insert(word.to_string());
            }
            Rule::Terminal(_) => {}
            Rule::Production(production) => {
                if seen.insert(*production) {
                    if let Some(rule) = grammar.get(production) {
                        first(rule, grammar, seen, output);
                    }
                    seen.remove(production);
                }
            }
            Rule::Sequence(rules) => {
                if let Some(rule) = rules.first() {
                    first(rule, grammar, seen, output);
                }
            }
            Rule::Choice(rules) => {
                for rule in rules {
                    first(rule, grammar, seen, output);
                }
            }
            Rule::Optional(rule) | Rule::Repeat { rule, .. } => first(rule, grammar, seen, output),
        }
    }

    let mut output = BTreeSet::new();
    if let Some(rule) = grammar.get(&Production::Declaration) {
        first(rule, grammar, &mut BTreeSet::new(), &mut output);
    }
    output
}

/// Recover a missing protocol-body close immediately before the next
/// protocol keyword. Only a delimiter attributable to the preceding
/// declaration is recoverable; header, selection and EOF errors stay at the
/// unit boundary.
#[implements("FR-002-AC-9")]
#[implements("FR-503-AC-1")]
fn recover_at_protocol_delimiter(
    grammar: &Grammar,
    reserved_words: &BTreeSet<&'static str>,
    significant: &[Significant],
    limits: SyntaxLimits,
    cancel: &Cancel,
    work: &Rc<Cell<ParserWork>>,
    failure_position: usize,
) -> Option<(Forest, Vec<Significant>, Span, Span)> {
    let is_protocol = |token: &Significant| token.kind == Some(Kind::Protocol);
    let next = significant
        .iter()
        .enumerate()
        .skip(failure_position)
        .find(|(_, token)| is_protocol(token))
        .map(|(index, _)| index)?;
    let owner = significant
        .iter()
        .enumerate()
        .take(next)
        .filter(|(_, token)| is_protocol(token))
        .map(|(index, _)| index)
        .next_back()?;
    if owner >= failure_position {
        return None;
    }
    let mut depth_at_failure = 0_usize;
    let mut opened_body = false;
    for token in significant.get(owner..=failure_position)? {
        match token.kind {
            Some(Kind::OpenBrace) => {
                depth_at_failure = depth_at_failure.checked_add(1)?;
                opened_body = true;
            }
            Some(Kind::CloseBrace) => {
                depth_at_failure = depth_at_failure.checked_sub(1)?;
                if opened_body && depth_at_failure == 0 {
                    return None;
                }
            }
            _ => {}
        }
    }
    if depth_at_failure == 0 {
        return None;
    }
    let mut depth = 0_usize;
    for token in significant.get(owner..next)? {
        match token.kind {
            Some(Kind::OpenBrace) => depth = depth.checked_add(1)?,
            Some(Kind::CloseBrace) => depth = depth.checked_sub(1)?,
            _ => {}
        }
    }
    if depth == 0 {
        return None;
    }
    let position = significant.get(next)?.span.start;
    let recovery_span = Span {
        start: position,
        end: position,
    };
    let declaration_span = Span {
        start: significant.get(owner)?.span.start,
        end: significant.get(next.checked_sub(1)?)?.span.end,
    };
    let mut recovered = significant.to_vec();
    for _ in 0..depth {
        recovered.insert(
            next,
            Significant {
                kind: Some(Kind::CloseBrace),
                span: recovery_span,
                spelling: "}".into(),
            },
        );
    }
    let mut engine =
        Engine::new(grammar, reserved_words, &recovered, limits, cancel).with_ledger(work);
    let Outcome::Match(_) = engine.production(Production::CompleteUnit, 0) else {
        return None;
    };
    Some((
        engine.into_forest()?,
        recovered,
        recovery_span,
        declaration_span,
    ))
}

fn selection_prelude_nodes(
    source: &Source,
    grammar: &Grammar,
    reserved_words: &BTreeSet<&'static str>,
    tokens: &[Significant],
    limits: SyntaxLimits,
    cancel: &Cancel,
    work: &Rc<Cell<ParserWork>>,
) -> Vec<RawNode> {
    fn raw(source: &Source, tokens: &[Significant], node: &Matched) -> RawNode {
        RawNode {
            production: node.production,
            span: token_span(source, tokens, node.start, node.end),
            children: Vec::new(),
        }
    }

    let mut engine = Engine::new(grammar, reserved_words, tokens, limits, cancel).with_ledger(work);
    let Outcome::Match(mut position) = engine.production(Production::Header, 0) else {
        return Vec::new();
    };
    let mut output = Vec::new();
    for (production, required) in [
        (Production::Profile, true),
        (Production::ImportDeclaration, false),
        (Production::Model, false),
    ] {
        let mut count = 0_usize;
        while let Outcome::Match(end) = engine.production(production, position) {
            if end <= position {
                break;
            }
            position = end;
            let Some(node) = engine.last_match() else {
                break;
            };
            output.push(raw(source, tokens, node));
            count += 1;
        }
        if required && count == 0 {
            return Vec::new();
        }
    }
    output
}

fn extract_selections(
    source: &Source,
    tokens: &[Significant],
    nodes: &[RawNode],
    diagnostics: &mut Vec<CompleteDiagnostic>,
) -> SourceSelections {
    struct SelectionCapture<'a> {
        alias: Option<&'a Significant>,
        identity: &'a Significant,
    }

    #[ix_trace_rs::string_edge]
    fn capture<'a>(
        production: Production,
        selected: &'a [Significant],
    ) -> Option<SelectionCapture<'a>> {
        let schema = grammar::selection_schema(production)?;
        let mut cursor = 0_usize;
        let mut alias = None;
        let mut identity = None;
        for part in schema {
            use grammar::SelectionPart;
            match part {
                SelectionPart::Exact(expected) => {
                    let token = selected.get(cursor)?;
                    if token.spelling.as_ref() != *expected {
                        return None;
                    }
                    cursor += 1;
                }
                SelectionPart::Alias => {
                    alias = Some(selected.get(cursor)?);
                    cursor += 1;
                }
                SelectionPart::Identity => {
                    identity = Some(selected.get(cursor)?);
                    cursor += 1;
                }
                SelectionPart::OptionalAlias => {
                    if selected
                        .get(cursor)
                        .is_some_and(|token| token.spelling.as_ref() == "as")
                    {
                        alias = Some(selected.get(cursor + 1)?);
                        cursor += 2;
                    }
                }
            }
        }
        (cursor == selected.len()).then_some(SelectionCapture {
            alias,
            identity: identity?,
        })
    }

    fn text(token: &Significant) -> Option<&str> {
        match &token.kind {
            Some(Kind::Text(value)) => Some(value),
            _ => None,
        }
    }

    struct InvalidDefinition<'a> {
        token: &'a Significant,
        cause: HostCause,
        message: &'static str,
    }

    /// A header profile's identity (FSpec shared grammar
    /// `profile = 'profile', ident, '=', string, ';'`).
    fn profile_identity(identity: &Significant) -> Result<String, InvalidDefinition<'_>> {
        text(identity)
            .filter(|value| valid_selection_identity(value))
            .map(str::to_owned)
            .ok_or(InvalidDefinition {
                token: identity,
                cause: HostCause::SelectionIdentity,
                message: "profile identity must be non-empty and at most 512 bytes",
            })
    }

    /// An `import` selection (ADR-015 D-2): the library identity alone,
    /// under the profile bounds. The library is selected by identity.
    fn import_identity(identity: &Significant) -> Result<String, InvalidDefinition<'_>> {
        text(identity)
            .filter(|value| valid_selection_identity(value))
            .map(str::to_owned)
            .ok_or(InvalidDefinition {
                token: identity,
                cause: HostCause::SelectionIdentity,
                message: "import identity must be non-empty and at most 512 bytes",
            })
    }

    /// A `model` selection: the domain package identity alone (FSpec
    /// FR-154). It carries no version and no digest.
    fn model_identity(identity: &Significant) -> Result<String, InvalidDefinition<'_>> {
        text(identity)
            .filter(|value| valid_selection_identity(value))
            .map(str::to_owned)
            .ok_or(InvalidDefinition {
                token: identity,
                cause: HostCause::SelectionIdentity,
                message: "model identity must be a non-empty string of at most 512 bytes",
            })
    }

    fn record_invalid(
        source: &Source,
        invalid: InvalidDefinition<'_>,
        diagnostics: &mut Vec<CompleteDiagnostic>,
    ) {
        diagnostics.push(*super::diagnostic::error(
            source,
            invalid.cause.code(),
            CompleteCause::Host(invalid.cause),
            Phase::Profile,
            invalid.token.span.start,
            invalid.token.span.end,
            invalid.message,
        ));
    }

    let mut selections = SourceSelections::default();
    for node in nodes {
        let start = tokens.partition_point(|token| token.span.end <= node.span.start);
        let end = tokens.partition_point(|token| token.span.start < node.span.end);
        let selected = &tokens[start..end];
        let Some(captured) = capture(node.production, selected) else {
            // A selection node whose tokens do not fit its schema is never
            // dropped silently: it is located at the declaration.
            if matches!(
                node.production,
                Production::Profile | Production::ImportDeclaration | Production::Model
            ) {
                diagnostics.push(*super::diagnostic::error(
                    source,
                    HostCause::SelectionIdentity.code(),
                    CompleteCause::Host(HostCause::SelectionIdentity),
                    Phase::Profile,
                    node.span.start,
                    node.span.end,
                    "selection declaration does not carry its identity string",
                ));
            }
            continue;
        };
        match node.production {
            Production::Profile => {
                let Some(alias) = captured.alias else {
                    continue;
                };
                match profile_identity(captured.identity) {
                    Ok(identity) => selections.profiles.push(AuthoredProfileSelection {
                        selection: filament_semantic_value::selection::ProfileSelection {
                            alias: alias.spelling.to_string(),
                            identity,
                        },
                        span: node.span,
                        identity_span: captured.identity.span,
                    }),
                    Err(invalid) => record_invalid(source, invalid, diagnostics),
                }
            }
            Production::ImportDeclaration => match import_identity(captured.identity) {
                Ok(identity) => selections.imports.push(ImportSelection {
                    alias: captured.alias.map(|alias| alias.spelling.to_string()),
                    identity,
                    span: node.span,
                    identity_span: captured.identity.span,
                }),
                Err(invalid) => record_invalid(source, invalid, diagnostics),
            },
            Production::Model => {
                let Some(alias) = captured.alias else {
                    continue;
                };
                match model_identity(captured.identity) {
                    Ok(identity) => selections.models.push(ModelSelection {
                        alias: alias.spelling.to_string(),
                        identity,
                        span: node.span,
                        identity_span: captured.identity.span,
                    }),
                    Err(invalid) => record_invalid(source, invalid, diagnostics),
                }
            }
            _ => {}
        }
    }
    selections
        .profiles
        .sort_by_key(|selection| selection.span.start);
    selections
        .imports
        .sort_by_key(|selection| selection.span.start);
    selections
        .models
        .sort_by_key(|selection| selection.span.start);
    selections
}

struct LeafBudget<'a> {
    source: &'a Source,
    compounds: &'a [&'static str],
    pending: Vec<Span>,
    retained: usize,
    limit: usize,
    cancel: &'a Cancel,
}

impl LeafBudget<'_> {
    fn token(&mut self, span: Span) -> Result<(), Box<CompleteDiagnostic>> {
        self.pending.push(span);
        self.settle(false)
    }

    fn leaf(&mut self, span: Span) -> Result<(), Box<CompleteDiagnostic>> {
        self.settle(true)?;
        self.commit(span)
    }

    fn finish(&mut self) -> Result<(), Box<CompleteDiagnostic>> {
        self.settle(true)
    }

    fn settle(&mut self, boundary: bool) -> Result<(), Box<CompleteDiagnostic>> {
        while let (Some(first), Some(last)) = (self.pending.first(), self.pending.last()) {
            let whole_span = Span {
                start: first.start,
                end: last.end,
            };
            let whole = &self.source.text()[whole_span.start..whole_span.end];
            let exact = self.compounds.contains(&whole);
            let has_longer = self
                .compounds
                .iter()
                .any(|compound| compound.len() > whole.len() && compound.starts_with(whole));
            if !boundary && has_longer {
                break;
            }
            if exact {
                self.pending.clear();
                self.commit(whole_span)?;
                continue;
            }

            let start = first.start;
            let compound_end = self
                .pending
                .iter()
                .enumerate()
                .filter(|(_, part)| {
                    self.compounds
                        .contains(&&self.source.text()[start..part.end])
                })
                .map(|(index, _)| index)
                .next_back();
            let end = compound_end.unwrap_or(0);
            let span = Span {
                start,
                end: self.pending[end].end,
            };
            self.pending.drain(..=end);
            self.commit(span)?;
        }
        Ok(())
    }

    fn commit(&mut self, span: Span) -> Result<(), Box<CompleteDiagnostic>> {
        // A cancelled handle stops here as the token ceiling does; the
        // lifecycle operation reports the cancellation, not the ceiling.
        if self.retained >= self.limit || self.cancel.poll() {
            return Err(super::diagnostic::resource_exhausted(
                self.source,
                Phase::Lex,
                span,
                SyntaxLimit::Tokens { bound: self.limit },
            ));
        }
        self.retained += 1;
        Ok(())
    }
}

fn enforce_leaf_budget(
    source: &Source,
    limit: usize,
    compounds: &[&'static str],
    cancel: &Cancel,
) -> Result<(), Box<CompleteDiagnostic>> {
    // Count the final retained leaves before allocating one CST record per leaf.
    // `pending` is bounded by the longest grammar-owned compound spelling.
    let mut budget = LeafBudget {
        source,
        compounds,
        pending: Vec::new(),
        retained: 0,
        limit,
        cancel,
    };
    let mut cursor = 0;
    for (result, range) in Kind::lexer(source.text()).spanned() {
        if range.start > cursor {
            budget.leaf(Span {
                start: cursor,
                end: range.start,
            })?;
        }
        let span = Span {
            start: range.start,
            end: range.end,
        };
        match result {
            Ok(Kind::Comment) | Err(_) => budget.leaf(span)?,
            Ok(Kind::Hex(_)) => {
                budget.token(Span {
                    start: span.start,
                    end: span.start + 2,
                })?;
                for offset in 0..span.end - span.start - 2 {
                    budget.token(Span {
                        start: span.start + 2 + offset,
                        end: span.start + 3 + offset,
                    })?;
                }
            }
            Ok(_) => budget.token(span)?,
        }
        cursor = range.end;
    }
    budget.finish()?;
    if cursor < source.text().len() {
        budget.commit(Span {
            start: cursor,
            end: source.text().len(),
        })?;
    }
    Ok(())
}

fn scan(
    source: &Source,
    limits: SyntaxLimits,
    compounds: &[&'static str],
    cancel: &Cancel,
) -> Result<Scan, Box<CompleteDiagnostic>> {
    enforce_leaf_budget(source, limits.tokens, compounds, cancel)?;
    let mut tokens = Vec::new();
    let mut significant = Vec::new();
    let mut diagnostics = Vec::new();
    let mut recoveries = Vec::new();
    let mut cursor = 0;
    for (result, range) in Kind::lexer(source.text()).spanned() {
        if range.start > cursor {
            let span = Span {
                start: cursor,
                end: range.start,
            };
            tokens.push(cst::token(
                source,
                TokenClass::Whitespace,
                TokenKind::Whitespace,
                span,
            ));
        }
        let span = Span {
            start: range.start,
            end: range.end,
        };
        let spelling = &source.text()[range.clone()];
        let (class, kind) = match result {
            Ok(Kind::Comment) => (TokenClass::Comment, Some(Kind::Comment)),
            Ok(Kind::Fractional) if spelling.contains(['e', 'E']) => {
                diagnostics.push(*super::diagnostic::error(
                    source,
                    CompleteCode::InvalidSyntax,
                    CompleteCause::InvalidToken,
                    Phase::Lex,
                    span.start,
                    span.end,
                    format!(
                        "`{spelling}` is not a numeric literal: an exponent is not part of a number; write a decimal literal such as 0.5, decimal(c, s) or rational(n, d)"
                    ),
                ));
                recoveries.push(Recovery {
                    kind: RecoveryKind::Delete,
                    span,
                    expected: "decimal literal or exact number".into(),
                });
                (TokenClass::Invalid, None)
            }
            // FSpec FR-339-AC-5: `helper`, `rec`, `cast` and `Tuple`, which
            // the recognizer holds unsupported for the historical grammar,
            // are ordinary identifiers under `1-draft`.
            Ok(Kind::Unsupported) => (TokenClass::Token, Some(Kind::Identifier(spelling.into()))),
            // FSpec shared-grammar lexical contract (QSL-2683): the lowercase collection
            // constructor spellings are in neither reserved inventory, so they are
            // ordinary identifiers; `CollectionValue` recognizes them by spelling.
            Ok(Kind::SetValue | Kind::BagValue | Kind::OrderedSetValue) => {
                (TokenClass::Token, Some(Kind::Identifier(spelling.into())))
            }
            Ok(kind) => (TokenClass::Token, Some(kind)),
            Err(reason) => {
                // The string token pattern admits no raw control character, so a
                // recognized quoted region fails JSON decoding only at an escape.
                let (cause, message) = match reason {
                    LexError::Character => (
                        CompleteCause::InvalidToken,
                        "unexpected source character or unterminated string",
                    ),
                    LexError::LeadingZero => (
                        CompleteCause::InvalidToken,
                        "integer literals cannot have leading zeros",
                    ),
                    LexError::String => (CompleteCause::InvalidEscape, "invalid JSON string"),
                };
                diagnostics.push(*super::diagnostic::error(
                    source,
                    CompleteCode::InvalidSyntax,
                    cause,
                    Phase::Lex,
                    span.start,
                    span.end,
                    message,
                ));
                recoveries.push(Recovery {
                    kind: RecoveryKind::Delete,
                    span,
                    expected: "valid complete-V1 token".into(),
                });
                (TokenClass::Invalid, None)
            }
        };
        let token_kind = match kind.as_ref() {
            Some(Kind::Comment) => TokenKind::Comment,
            Some(Kind::Identifier(_)) => TokenKind::Identifier,
            Some(Kind::Integer(_)) => TokenKind::Integer,
            Some(Kind::Text(_)) => TokenKind::Text,
            Some(Kind::Hex(_)) => TokenKind::HexPrefix,
            Some(_) => TokenKind::Grammar,
            None => TokenKind::Invalid,
        };
        if matches!(kind, Some(Kind::Hex(_))) {
            tokens.push(cst::token(
                source,
                class,
                TokenKind::HexPrefix,
                Span {
                    start: span.start,
                    end: span.start + 2,
                },
            ));
            for offset in 0..(spelling.len() - 2) {
                tokens.push(cst::token(
                    source,
                    class,
                    TokenKind::HexDigit,
                    Span {
                        start: span.start + 2 + offset,
                        end: span.start + 3 + offset,
                    },
                ));
            }
        } else {
            tokens.push(cst::token(source, class, token_kind, span));
        }
        if !matches!(class, TokenClass::Whitespace | TokenClass::Comment) {
            let parts = if matches!(kind, Some(Kind::Hex(_))) {
                std::iter::once(Significant {
                    kind: None,
                    span: Span {
                        start: span.start,
                        end: span.start + 2,
                    },
                    spelling: "0x".into(),
                })
                .chain(
                    spelling[2..]
                        .char_indices()
                        .map(|(offset, character)| Significant {
                            kind: None,
                            span: Span {
                                start: span.start + 2 + offset,
                                end: span.start + 3 + offset,
                            },
                            spelling: character.to_string().into(),
                        }),
                )
                .collect::<Vec<_>>()
            } else {
                vec![Significant {
                    kind,
                    span,
                    spelling: spelling.into(),
                }]
            };
            significant.extend(parts);
        }
        cursor = range.end;
    }
    if cursor < source.text().len() {
        let span = Span {
            start: cursor,
            end: source.text().len(),
        };
        tokens.push(cst::token(
            source,
            TokenClass::Whitespace,
            TokenKind::Whitespace,
            span,
        ));
    }
    let tokens = coalesce_complete_cst_tokens(source, tokens, compounds);
    let significant = coalesce_complete_compounds(significant, compounds);
    if let Some(excess) = tokens.get(limits.tokens) {
        return Err(super::diagnostic::resource_exhausted(
            source,
            Phase::Lex,
            excess.span(),
            SyntaxLimit::Tokens {
                bound: limits.tokens,
            },
        ));
    }
    Ok((tokens, significant, diagnostics, recoveries))
}

fn coalesce_complete_cst_tokens(
    source: &Source,
    tokens: Vec<super::CstToken>,
    compounds: &[&'static str],
) -> Vec<super::CstToken> {
    let mut output = Vec::with_capacity(tokens.len());
    let mut index = 0;
    while index < tokens.len() {
        let matched = compounds
            .iter()
            .filter_map(|compound| {
                let mut spelling = Vec::new();
                let mut end = index;
                while end < tokens.len()
                    && tokens[end].class() == TokenClass::Token
                    && (end == index || tokens[end - 1].span().end == tokens[end].span().start)
                    && spelling.len() < compound.len()
                {
                    spelling.extend_from_slice(tokens[end].spelling());
                    end += 1;
                }
                (spelling == compound.as_bytes()).then_some((compound, end))
            })
            .max_by_key(|(compound, _)| compound.len());
        if let Some((_, end)) = matched {
            output.push(cst::token(
                source,
                TokenClass::Token,
                TokenKind::Grammar,
                Span {
                    start: tokens[index].span().start,
                    end: tokens[end - 1].span().end,
                },
            ));
            index = end;
        } else {
            output.push(tokens[index].clone());
            index += 1;
        }
    }
    output
}

fn coalesce_complete_compounds(
    tokens: Vec<Significant>,
    compounds: &[&'static str],
) -> Vec<Significant> {
    let mut output = Vec::with_capacity(tokens.len());
    let mut index = 0;
    while index < tokens.len() {
        let matched = compounds
            .iter()
            .filter_map(|compound| {
                let mut spelling = String::new();
                let mut end = index;
                while end < tokens.len()
                    && (end == index || tokens[end - 1].span.end == tokens[end].span.start)
                    && spelling.len() < compound.len()
                {
                    spelling.push_str(&tokens[end].spelling);
                    end += 1;
                }
                (spelling == *compound).then_some((compound, end))
            })
            .max_by_key(|(compound, _)| compound.len());
        if let Some((compound, end)) = matched {
            output.push(Significant {
                kind: None,
                span: Span {
                    start: tokens[index].span.start,
                    end: tokens[end - 1].span.end,
                },
                spelling: (*compound).into(),
            });
            index = end;
        } else {
            output.push(tokens[index].clone());
            index += 1;
        }
    }
    output
}

/// Whether the token at `position` is a numeric token whose spelling is not
/// the `signed-int` coefficient or the `uint` scale of a `decimal(c, s)`
/// constructor (FR-091-AC-58): a sign `+`, a second `-` for the scale, or a
/// fractional literal, written where the constructor expects an argument.
fn malformed_decimal_argument(tokens: &[Significant], position: usize) -> bool {
    let Some(token) = tokens.get(position) else {
        return false;
    };
    let numeric = matches!(token.kind, Some(Kind::Fractional))
        || matches!(token.spelling.as_ref(), "+" | "-");
    if !numeric || position == 0 {
        return false;
    }
    let spelling = |index: usize| tokens.get(index).map(|each| each.spelling.as_ref());
    match spelling(position - 1) {
        Some("(") => position >= 2 && spelling(position - 2) == Some("decimal"),
        Some(",") => {
            let opened_at = |open: usize| {
                position > open
                    && spelling(position - open) == Some("(")
                    && spelling(position - open - 1) == Some("decimal")
            };
            // `decimal(` N `,` or `decimal(` `-` N `,`.
            opened_at(3) || (position >= 3 && spelling(position - 3) == Some("-") && opened_at(4))
        }
        _ => false,
    }
}

/// The parse diagnostics of every `decimal(c, s)` constructor whose numbers
/// have a malformed spelling that S1's token grammar admits: a negative zero
/// coefficient, and a scale that does not fit `u32` (FR-091-AC-58; the scale
/// bound is FR-091-AC-57's, an unsigned 32-bit integer).
fn decimal_constructor_numbers(source: &Source, cst: &LosslessCst) -> Vec<CompleteDiagnostic> {
    let mut diagnostics = Vec::new();
    for node in cst.nodes() {
        if node.production() != Production::ExactNumber {
            continue;
        }
        let span = node.span();
        let tokens: Vec<(Span, &[u8])> = cst
            .tokens()
            .iter()
            .filter(|token| {
                token.class() == TokenClass::Token
                    && token.span().start >= span.start
                    && token.span().end <= span.end
            })
            .map(|token| (token.span(), token.spelling()))
            .collect();
        if tokens.first().map(|token| token.1) != Some(b"decimal".as_slice()) {
            continue;
        }
        let mut refuse = |span: Span, message: &'static str| {
            diagnostics.push(*super::diagnostic::error(
                source,
                CompleteCode::InvalidSyntax,
                CompleteCause::InvalidToken,
                Phase::Parse,
                span.start,
                span.end,
                message,
            ));
        };
        if let [_, _, sign, digits, ..] = tokens[..] {
            if sign.1 == b"-" && digits.1.iter().all(|byte| *byte == b'0') {
                refuse(
                    Span {
                        start: sign.0.start,
                        end: digits.0.end,
                    },
                    "a decimal constructor's coefficient has no negative zero",
                );
            }
        }
        if let Some(scale) = tokens
            .len()
            .checked_sub(2)
            .and_then(|index| tokens.get(index))
        {
            let fits =
                std::str::from_utf8(scale.1).is_ok_and(|digits| digits.parse::<u32>().is_ok());
            if !fits {
                refuse(
                    scale.0,
                    "a decimal constructor's scale is an unsigned 32-bit integer",
                );
            }
        }
    }
    diagnostics
}

/// The parse diagnostics of every bracketed interval's bounds, each located
/// at the bound's own span: a step interval (`Interval`) bound that does not
/// fit `u64` (FR-325) or an upper end that is a quantity literal, and a timed
/// interval whose upper end is a bare `uint` or `*` (FR-393). The grammar
/// admits these bounds only so that this check, not the ordered choice,
/// decides where the refusal is located.
fn interval_bounds(source: &Source, cst: &LosslessCst) -> Vec<CompleteDiagnostic> {
    let mut diagnostics = Vec::new();
    let mut refuse = |span: Span, message: &'static str| {
        diagnostics.push(*super::diagnostic::error(
            source,
            CompleteCode::InvalidSyntax,
            CompleteCause::UnexpectedToken,
            Phase::Parse,
            span.start,
            span.end,
            message,
        ));
    };
    for node in cst.nodes() {
        let timed = match node.production() {
            Production::Interval => false,
            Production::TimedInterval => true,
            Production::DeliveryInterval => false,
            _ => continue,
        };
        // `open lower , upper close`, trivia excluded.
        let significant: Vec<(Span, Option<Production>, &[u8])> = node
            .children()
            .iter()
            .filter_map(|child| match child {
                CstElement::Token(index) => cst
                    .tokens()
                    .get(*index)
                    .filter(|token| token.class() == TokenClass::Token)
                    .map(|token| (token.span(), None, token.spelling())),
                CstElement::Node(index) => cst
                    .nodes()
                    .get(*index)
                    .map(|child| (child.span(), Some(child.production()), &[][..])),
            })
            .collect();
        let [_, lower, _, upper, _] = significant[..] else {
            continue;
        };
        let quantity = |(_, production, _): (Span, Option<Production>, &[u8])| {
            production == Some(Production::QuantityLiteral)
        };
        let fits = |(_, _, spelling): (Span, Option<Production>, &[u8])| {
            std::str::from_utf8(spelling).is_ok_and(|digits| digits.parse::<u64>().is_ok())
        };
        if timed {
            // `[q, *]` is admitted at S1 in every temporal clause; S3 refuses
            // it where the clause is no hybrid claim (FR-447).
            if !quantity(upper) && upper.2 != b"*" {
                refuse(
                    upper.0,
                    "a timed interval's upper bound is a quantity literal or `*`",
                );
            }
            continue;
        }
        if !fits(lower) {
            refuse(
                lower.0,
                "a step interval bound is an unsigned 64-bit integer",
            );
        }
        if quantity(upper) {
            refuse(
                upper.0,
                "a step interval's upper bound is an unsigned integer or `*`",
            );
        } else if upper.2 != b"*" && !fits(upper) {
            refuse(
                upper.0,
                "a step interval bound is an unsigned 64-bit integer",
            );
        }
    }
    diagnostics
}

/// FR-611: the message for `previous`, `next` or `weak until` written where
/// a temporal formula admits an operator, naming the derived form that
/// expresses it (FSpec FR-092 "Derived forms"); `None` for any other failure.
#[implements("FR-611-AC-1", "NFR-141-AC-8")]
#[ix_trace_rs::string_edge]
fn derived_form(tokens: &[Significant], failure: &Failure<'_>) -> Option<&'static str> {
    const FORMULA_STARTS: [&str; 16] = [
        "holds",
        "(",
        "not",
        "true",
        "false",
        "eventually",
        "always",
        "once",
        "historically",
        "count",
        "sum",
        "min",
        "max",
        "fraction",
        "previous",
        "next",
    ];
    let word = tokens.get(failure.position)?;
    let follower = tokens.get(failure.position + 1)?;
    let admits = |operator: &str| failure.expected.contains_spelling(operator);
    let starts_formula = || FORMULA_STARTS.contains(&follower.spelling.as_ref());
    match word.spelling.as_ref() {
        "previous" if admits("once") && starts_formula() => {
            Some("`previous` is not a temporal operator; strong previous is written `once[1,1] p`")
        }
        "next" if admits("eventually") && starts_formula() => {
            Some("`next` is not a temporal operator; next is written `eventually[1,1] p`")
        }
        "weak" if follower.spelling.as_ref() == "until" => Some(
            "`weak until` is not a temporal operator; weak until is written \
             `(p until[a,b] q) or always[a,b] p`, and under the infinite-trace profile \
             `(p until q) or always p`",
        ),
        _ => None,
    }
}

/// Explain that query type arguments take declared names, not inline types,
/// when parsing stops at the type argument.
#[ix_trace_rs::string_edge]
fn declared_type_name_hint(tokens: &[Significant], position: usize) -> Option<&'static str> {
    let is_query = |at: usize| {
        tokens.get(at).is_some_and(|token| {
            matches!(token.spelling.as_ref(), "count" | "sum" | "fold" | "reduce")
        })
    };
    let type_argument_start = if tokens
        .get(position.checked_sub(1)?)
        .is_some_and(|token| token.spelling.as_ref() == "<")
    {
        position.checked_sub(2)?
    } else if tokens
        .get(position)
        .is_some_and(|token| token.spelling.as_ref() == "[")
        && tokens
            .get(position.checked_sub(2)?)
            .is_some_and(|token| token.spelling.as_ref() == "<")
    {
        position.checked_sub(3)?
    } else {
        return None;
    };
    is_query(type_argument_start).then_some(
        "`count`, `sum`, `fold`, and `reduce` require a declared type name here; declare an alias such as `type Total = Integer;` and use the declared alias as the type argument",
    )
}

/// An empty unknown declaration body is malformed syntax, while a non-empty
/// unselected extension-shaped form retains the unsupported cause. Keep the
/// refusal located at the declaration word in either case.
#[ix_trace_rs::string_edge]
fn empty_unknown_declaration_body(tokens: &[Significant], position: usize) -> bool {
    tokens.get(position).is_some_and(Significant::names)
        && tokens.get(position + 1).is_some_and(Significant::names)
        && tokens
            .get(position + 2)
            .is_some_and(|token| token.spelling.as_ref() == "{")
        && tokens
            .get(position + 3)
            .is_some_and(|token| token.spelling.as_ref() == "}")
}

#[ix_trace_rs::string_edge]
fn selection_code(tokens: &[Significant], position: usize) -> Option<CompleteCode> {
    match position {
        1 if tokens
            .first()
            .is_some_and(|token| token.spelling.as_ref() == "language") =>
        {
            Some(CompleteCode::UnknownLanguage)
        }
        3 if tokens
            .get(2)
            .is_some_and(|token| token.spelling.as_ref() == "edition") =>
        {
            Some(CompleteCode::UnknownEdition)
        }
        _ => None,
    }
}

/// One matched production in the engine's append-only match store.
///
/// A stored match is immutable once made, and names its direct children by
/// store index. A memoized match is therefore shared, not copied, by every
/// later attempt that reuses it.
#[derive(Clone, Debug)]
struct Matched {
    production: Production,
    /// First significant-token index covered.
    start: usize,
    /// One past the last significant-token index covered.
    end: usize,
    /// This match's direct children, left to right, as a range of the
    /// store's child links.
    children: std::ops::Range<usize>,
    /// Matches in this subtree, itself included: the CST nodes it lowers to.
    size: usize,
    /// The match stored before this one at the same `start`: the memo is
    /// one list per position, threaded through the store.
    earlier: Option<usize>,
}

/// A completed match not yet adopted by the production that encloses it.
#[derive(Clone, Copy, Debug)]
struct Pending {
    /// Store index of the match.
    node: usize,
    /// Subtree sizes of this and every earlier pending match, summed, so the
    /// matches made since any pending length are counted in O(1).
    total: usize,
}

/// The engine's result for a matched unit: the match store and its root.
struct Forest {
    matches: Vec<Matched>,
    links: Vec<usize>,
    root: usize,
}

/// The steps one engine run has taken and the budget it is held to. A run
/// adds both to its ledger when the engine is dropped, so every return path of
/// every run is counted. It is a field of the engine, not a `Drop` on the
/// engine, so the engine's borrows still end at their last use.
struct Tally {
    steps: usize,
    maximum_steps: usize,
    ledger: Option<Rc<Cell<ParserWork>>>,
}

impl Drop for Tally {
    #[implements("FR-663-AC-7")]
    fn drop(&mut self) {
        if let Some(ledger) = &self.ledger {
            ledger.set(
                ledger
                    .get()
                    .plus(ParserWork::of_run(self.steps, self.maximum_steps)),
            );
        }
    }
}

/// A resource ceiling hit while matching, and the significant-token index
/// its refusal is located at.
#[derive(Clone, Copy, Debug)]
struct Refusal {
    limit: SyntaxLimit,
    position: usize,
}

/// Result of matching one rule at one position.
#[derive(Debug)]
enum Outcome<'g> {
    /// Matched; the value is the position after the match.
    Match(usize),
    /// Did not match; the failure is recoverable by an enclosing choice,
    /// option or repetition.
    No(Failure<'g>),
    /// A resource ceiling was hit; fatal for the whole parse.
    Exhausted(Refusal),
}

/// A rule suspended on the engine's explicit stack, waiting for the outcome
/// of the sub-rule it started. Each variant holds the state the recursive
/// formulation would have kept in its Rust stack frame.
enum Frame<'g> {
    /// A production whose rule is being matched.
    Production {
        production: Production,
        position: usize,
        first: usize,
    },
    /// `rules[index]` is being matched.
    Sequence {
        rules: &'g [Rule],
        index: usize,
        first: usize,
    },
    /// Alternative `rules[index]` is being matched at `position`.
    Choice {
        rules: &'g [Rule],
        index: usize,
        position: usize,
        first: usize,
        failure: Option<Failure<'g>>,
    },
    /// The optional rule is being matched at `position`.
    Optional { position: usize, first: usize },
    /// One more repetition of `rule` is being matched at `end`.
    Repeat {
        rule: &'g Rule,
        minimum: usize,
        commit_on_progress: bool,
        end: usize,
        count: usize,
        first: usize,
        iteration: usize,
    },
}

/// What the engine does next.
enum Step<'g> {
    /// Start matching `rule` at a position.
    Rule(&'g Rule, usize),
    /// Start matching a production at a position.
    Production(Production, usize),
    /// Hand an outcome to the innermost suspended frame.
    Return(Outcome<'g>),
}

/// Interpreter steps the work budget allows per significant token.
///
/// Derivation. The engine charges one step per rule entry and one per
/// production entry. Without backtracking that re-reads input, the steps a
/// unit takes grow linearly with its significant tokens, so the budget is a
/// per-token constant. Measured steps per significant token at default
/// ceilings (`tests::measured_work_leaves_headroom_under_the_budget`, which
/// re-measures these inputs and fails if any exceeds a third of the budget):
///
/// | input (function body unless noted)   | steps / token |
/// | ------------------------------------ | ------------- |
/// | `x = x and x = x ...`                | 75.0          |
/// | `x + x + ...`                        | 70.4          |
/// | 63 nested parentheses                | 70.8          |
/// | `g(x, x) + ...`                      | 70.0          |
/// | `x * x * ...`                        | 64.9          |
/// | `x[x][x]...`                         | 64.2          |
/// | `set[x, x] + ...`                    | 67.7          |
/// | `forall(v in x: v) and ...`          | 59.7          |
/// | `M::T(x, x) + ...`                   | 54.8          |
/// | `M::R { a: x, b: x } + ...`          | 38.3          |
/// | `size<M::T>(x) + ...`                | 36.6          |
/// | `if true then x else ...`            | 55.7          |
/// | `let v = x in ...`                   | 39.5          |
/// | `true implies true ...`              | 36.0          |
/// | `not not ... true`                   | 6.1           |
/// | 63 nested `Option<...>` (alias)      | 7.8           |
/// | `always [0,1] ...` (temporal clause) | 6.4           |
///
/// Re-measured 2026-12-04. The table dated 2026-11-04 was stale: it no longer
/// matched the current code. Rows follow the order of the inputs in the test,
/// and each number was printed next to its input when measured.
///
/// Measured with production memoization. The same inputs store
/// 0.03 to 0.17 matches per step.
///
/// An identifier operand is the costliest token: `Primary` tries every
/// alternative before `QualifiedName`. 288 is over three times the worst
/// measured case.
///
/// Alternatives that share a prefix re-read it: a failed `TupleValue` is
/// parsed again as a call argument list, and in `f(g(f(g(x,)),))` each
/// level repeats the whole level inside it. The engine memoizes every
/// production that matched, so such a re-read costs one step per production
/// it reuses and work stays linear in bracket depth
/// (`tests::nested_trailing_comma_work_is_linear_in_depth`).
pub(crate) const DEFAULT_WORK_UNITS: usize = 288;

/// A bounded interpreter for the declarative grammar table.
///
/// It runs on explicit heap stacks: `frames` holds suspended rules,
/// `matches` holds every completed production match, and `pending` holds the
/// completed matches not yet adopted by an enclosing production. No Rust call
/// recursion depends on the input, so neither a long
/// operator/prefix/`let`/`if`/temporal chain nor a deeply bracketed unit can
/// overflow the thread's stack (NFR-001). Every structure is flat, so
/// discarding a failed attempt truncates `pending` and dropping a result
/// never recurses.
///
/// A production's outcome is a function of the production and position
/// alone, so a match is memoized under that key and reused by reference:
/// the memo holds at most one match per production per position (FR-256).
/// Bracket nesting is not tracked; it is bounded only by the token, node
/// and work ceilings.
///
/// Memory. `matches` and `links` are append-only for the engine's lifetime,
/// so they are bounded by the work budget, not by the node ceiling: a failed
/// attempt's matches stay stored. A new match costs at least two charged
/// steps (its production entry and its rule entry) and takes 72 bytes; a
/// child link costs at least one step and takes 8 bytes; `pending` holds at
/// most the links of the productions still open. With 2 × matches + reuses
/// ≤ steps, the store takes at most 40 bytes per step of the budget, plus 16
/// bytes per token for the memo heads. At the default ceilings
/// (100,000 tokens, so 28,800,288 steps) that is about 1 GiB in the worst
/// case. The measured inputs at the default
/// [`SyntaxLimits::work_units`] store at most 0.17
/// matches and 0.17 links per step, about 14 bytes per step.
struct Engine<'a> {
    grammar: &'a Grammar,
    reserved_words: &'a std::collections::BTreeSet<&'static str>,
    tokens: &'a [Significant],
    limits: SyntaxLimits,
    cancel: &'a Cancel,
    frames: Vec<Frame<'a>>,
    matches: Vec<Matched>,
    links: Vec<usize>,
    pending: Vec<Pending>,
    /// The latest stored match starting at each position `0..=tokens`, the
    /// head of that position's memo list.
    memo: Vec<Option<usize>>,
    tally: Tally,
    farthest: usize,
    /// Whether a `Declaration` was tried at each position `0..=tokens`.
    declaration_starts: Vec<bool>,
    /// The farthest-position failure any attempt hit during the current
    /// [`Self::production`] call, kept even where the frame that hit it
    /// (`Optional`, a backtracking `Repeat`, a `Choice` that picks a
    /// different alternative) goes on to discard its own copy because that
    /// arm no longer needs it. Consulted only if the call's overall outcome
    /// is [`Outcome::No`]: a successful parse never reports it, so this
    /// never changes what a valid input produces.
    farthest_failure: Option<Failure<'a>>,
    /// The longest `frames` and `pending` grew, for the stack-charge test.
    #[cfg(test)]
    peak: (usize, usize),
}

impl<'a> Engine<'a> {
    /// The work budget is [`SyntaxLimits::work_units`] steps per significant
    /// token, plus one token's worth for the end of input, so parsing work
    /// is linear in the input.
    fn new(
        grammar: &'a Grammar,
        reserved_words: &'a std::collections::BTreeSet<&'static str>,
        tokens: &'a [Significant],
        limits: SyntaxLimits,
        cancel: &'a Cancel,
    ) -> Self {
        Self {
            grammar,
            reserved_words,
            tokens,
            limits,
            frames: Vec::new(),
            matches: Vec::new(),
            links: Vec::new(),
            pending: Vec::new(),
            memo: vec![None; tokens.len().saturating_add(1)],
            cancel,
            tally: Tally {
                steps: 0,
                maximum_steps: tokens
                    .len()
                    .saturating_add(1)
                    .saturating_mul(limits.work_units),
                ledger: None,
            },
            farthest: 0,
            declaration_starts: vec![false; tokens.len().saturating_add(1)],
            farthest_failure: None,
            #[cfg(test)]
            peak: (0, 0),
        }
    }

    /// Add this engine's steps and budget to `ledger` when it is dropped, so
    /// every return path of every engine run is counted.
    fn with_ledger(mut self, ledger: &Rc<Cell<ParserWork>>) -> Self {
        self.tally.ledger = Some(Rc::clone(ledger));
        self
    }

    /// One parser step. A cancelled handle denies it as an exhausted work
    /// budget does; the lifecycle operation reports the cancellation.
    fn charge(&mut self, position: usize) -> bool {
        self.farthest = self.farthest.max(position.min(self.tokens.len()));
        self.tally.steps = self.tally.steps.saturating_add(1);
        self.tally.steps <= self.tally.maximum_steps && !self.cancel.poll()
    }

    /// Record `failure` as a farthest-failure candidate, then return it as
    /// an [`Outcome::No`]. Every fresh failure (a mismatched terminal, an
    /// unmatched production or alternative) is created through this method,
    /// so `farthest_failure` always holds the deepest position any attempt
    /// reached this call, independent of which frame later discards its own
    /// copy of the same failure.
    fn fail(&mut self, failure: Failure<'a>) -> Outcome<'a> {
        self.farthest_failure = Some(match self.farthest_failure.take() {
            Some(farthest) => farthest.merge(failure.clone()),
            None => failure.clone(),
        });
        Outcome::No(failure)
    }

    fn work_exhausted(&self) -> Outcome<'a> {
        Outcome::Exhausted(Refusal {
            limit: SyntaxLimit::Work {
                bound: self.tally.maximum_steps,
            },
            position: self.farthest,
        })
    }

    fn nodes_exhausted(&self) -> Outcome<'a> {
        Outcome::Exhausted(Refusal {
            limit: SyntaxLimit::Nodes {
                bound: self.limits.nodes,
            },
            position: self.farthest,
        })
    }

    /// Matches, descendants included, made since pending length `first`.
    fn matched_since(&self, first: usize) -> usize {
        let total = |length: usize| {
            length
                .checked_sub(1)
                .and_then(|index| self.pending.get(index))
                .map_or(0, |pending| pending.total)
        };
        total(self.pending.len()).saturating_sub(total(first))
    }

    /// Queue stored match `node` for adoption by the enclosing production.
    fn adopt_later(&mut self, node: usize) {
        let before = self.pending.last().map_or(0, |pending| pending.total);
        let size = self.matches.get(node).map_or(0, |matched| matched.size);
        debug_assert!(size > 0, "pending match {node} is stored");
        self.pending.push(Pending {
            node,
            total: before.saturating_add(size),
        });
    }

    /// Match `production` at `position`. On [`Outcome::Match`], the
    /// production's own match is the last pending match.
    ///
    /// The store and memo persist across calls on one engine: the tokens are
    /// the same, so a memoized match stays valid, and every call charges the
    /// one work budget. Clearing them per call would cost O(tokens) each time
    /// `selection_prelude_nodes` reads one more declaration.
    ///
    /// `farthest_failure` is scoped to this one call: it is reset on entry
    /// and, when the call's own outcome is [`Outcome::No`], consulted before
    /// returning. It replaces the bubbled failure only when it sits strictly
    /// farther, so the reported failure sits at the deepest position any
    /// attempt reached rather than wherever the outermost frame happened to
    /// be looking when the whole match gave up. A tie keeps the bubbled
    /// failure exactly as it was (including its own `expected` set):
    /// `farthest_failure` is a whole-call accumulator, so two rules that
    /// happen to fail at the same position for unrelated reasons must not
    /// blend their `expected` sets the way two alternatives of the same
    /// `Choice` deliberately do.
    fn production(&mut self, production: Production, position: usize) -> Outcome<'a> {
        self.frames.clear();
        self.pending.clear();
        self.farthest_failure = None;
        let mut step = Step::Production(production, position);
        loop {
            #[cfg(test)]
            {
                self.peak = (
                    self.peak.0.max(self.frames.len()),
                    self.peak.1.max(self.pending.len()),
                );
            }
            step = match step {
                Step::Production(production, position) => {
                    self.enter_production(production, position)
                }
                Step::Rule(rule, position) => self.enter_rule(rule, position),
                Step::Return(outcome) => match self.frames.pop() {
                    None => {
                        return match outcome {
                            Outcome::No(failure) => {
                                Outcome::No(match self.farthest_failure.take() {
                                    Some(farthest) if farthest.position > failure.position => {
                                        farthest
                                    }
                                    _ => failure,
                                })
                            }
                            other => other,
                        };
                    }
                    Some(frame) => self.resume(frame, outcome),
                },
            };
        }
    }

    /// The match the last successful [`Self::production`] call produced.
    fn last_match(&self) -> Option<&Matched> {
        let pending = self.pending.last()?;
        self.matches.get(pending.node)
    }

    /// The store and root of the last successful [`Self::production`] call.
    fn into_forest(mut self) -> Option<Forest> {
        let root = self.pending.last()?.node;
        Some(Forest {
            matches: std::mem::take(&mut self.matches),
            links: std::mem::take(&mut self.links),
            root,
        })
    }

    /// Whether `position` is where a top-level declaration was tried and
    /// holds a word that neither a core keyword nor a selected extension's
    /// leading keyword accepted (FR-354): an identifier-shaped, non-reserved
    /// word every declaration alternative refused at its first token.
    /// Induction member words are contextual inside `induction` only; when
    /// they start a top-level declaration they are syntax errors (FR-1064).
    #[implements("FR-1064-AC-1")]
    fn starts_unknown_declaration(&self, position: usize) -> bool {
        self.declaration_starts.get(position).copied() == Some(true)
            && self.tokens.get(position).is_some_and(|token| {
                token.names()
                    && !matches!(token.spelling.as_ref(), "base" | "step" | "order")
                    && !self.reserved_words.contains(token.spelling.as_ref())
            })
    }

    fn enter_production(&mut self, production: Production, position: usize) -> Step<'a> {
        if !self.charge(position) {
            return Step::Return(self.work_exhausted());
        }
        if production == Production::Declaration {
            if let Some(started) = self.declaration_starts.get_mut(position) {
                *started = true;
            }
        }
        // Reuse, not copy: the memoized match joins this attempt by
        // reference, one step for the whole subtree. The walk is not charged
        // per entry. It is bounded: a production is stored at most once per
        // position, because once stored it is never matched again there, so
        // the list holds at most one entry per production, and in practice
        // the few productions that can start at one token.
        let mut cursor = self.memo.get(position).copied().flatten();
        while let Some(node) = cursor {
            let Some(matched) = self.matches.get(node) else {
                break;
            };
            if matched.production == production {
                let end = matched.end;
                self.adopt_later(node);
                return Step::Return(Outcome::Match(end));
            }
            cursor = matched.earlier;
        }
        let grammar = self.grammar;
        let Some(rule) = grammar.get(&production) else {
            return Step::Return(self.fail(Failure::expected(
                position,
                Expected::Production(production),
            )));
        };
        self.frames.push(Frame::Production {
            production,
            position,
            first: self.pending.len(),
        });
        Step::Rule(rule, position)
    }

    fn enter_rule(&mut self, rule: &'a Rule, position: usize) -> Step<'a> {
        if !self.charge(position) {
            return Step::Return(self.work_exhausted());
        }
        let first = self.pending.len();
        match rule {
            Rule::Terminal(terminal) => Step::Return(self.terminal(terminal, position)),
            Rule::Production(production) => Step::Production(*production, position),
            Rule::Sequence(rules) => {
                let Some(head) = rules.first() else {
                    return Step::Return(Outcome::Match(position));
                };
                self.frames.push(Frame::Sequence {
                    rules,
                    index: 0,
                    first,
                });
                Step::Rule(head, position)
            }
            Rule::Choice(rules) => {
                let Some(head) = rules.first() else {
                    return Step::Return(
                        self.fail(Failure::expected(position, Expected::Text("alternative"))),
                    );
                };
                self.frames.push(Frame::Choice {
                    rules,
                    index: 0,
                    position,
                    first,
                    failure: None,
                });
                Step::Rule(head, position)
            }
            Rule::Optional(inner) => {
                self.frames.push(Frame::Optional { position, first });
                Step::Rule(inner, position)
            }
            Rule::Repeat {
                rule: inner,
                minimum,
                commit_on_progress,
            } => {
                self.frames.push(Frame::Repeat {
                    rule: inner,
                    minimum: *minimum,
                    commit_on_progress: *commit_on_progress,
                    end: position,
                    count: 0,
                    first,
                    iteration: first,
                });
                Step::Rule(inner, position)
            }
        }
    }

    /// Continue the suspended `frame` with the outcome of the sub-rule it
    /// started. Every recovery point (a later alternative, an absent option,
    /// the end of a repetition) truncates `pending` to where the failed
    /// attempt began, so the attempt's matches leave the tree. They stay in
    /// the store, where a memoized one can still be reused.
    fn resume(&mut self, frame: Frame<'a>, outcome: Outcome<'a>) -> Step<'a> {
        match frame {
            Frame::Production {
                production,
                position,
                first,
            } => match outcome {
                Outcome::Match(end) => {
                    let descendants = self.matched_since(first);
                    if descendants >= self.limits.nodes {
                        return Step::Return(self.nodes_exhausted());
                    }
                    let links = self.links.len();
                    debug_assert!(first <= self.pending.len(), "a frame's pending start");
                    self.links.extend(
                        self.pending
                            .get(first..)
                            .unwrap_or_default()
                            .iter()
                            .map(|pending| pending.node),
                    );
                    self.pending.truncate(first);
                    let node = self.matches.len();
                    let earlier = self
                        .memo
                        .get_mut(position)
                        .and_then(|head| head.replace(node));
                    self.matches.push(Matched {
                        production,
                        start: position,
                        end,
                        children: links..self.links.len(),
                        size: descendants + 1,
                        earlier,
                    });
                    self.adopt_later(node);
                    Step::Return(Outcome::Match(end))
                }
                other => Step::Return(other),
            },
            Frame::Sequence {
                rules,
                index,
                first,
            } => match outcome {
                Outcome::Match(end) => {
                    if self.matched_since(first) > self.limits.nodes {
                        return Step::Return(self.nodes_exhausted());
                    }
                    let index = index + 1;
                    let Some(next) = rules.get(index) else {
                        return Step::Return(Outcome::Match(end));
                    };
                    self.frames.push(Frame::Sequence {
                        rules,
                        index,
                        first,
                    });
                    Step::Rule(next, end)
                }
                other => Step::Return(other),
            },
            Frame::Choice {
                rules,
                index,
                position,
                first,
                failure,
            } => match outcome {
                Outcome::No(next) => {
                    let failure = match failure {
                        None => next,
                        Some(current) => current.merge(next),
                    };
                    self.pending.truncate(first);
                    let index = index + 1;
                    let Some(alternative) = rules.get(index) else {
                        return Step::Return(Outcome::No(failure));
                    };
                    self.frames.push(Frame::Choice {
                        rules,
                        index,
                        position,
                        first,
                        failure: Some(failure),
                    });
                    Step::Rule(alternative, position)
                }
                other => Step::Return(other),
            },
            Frame::Optional { position, first } => match outcome {
                Outcome::No(failure) if failure.position > position => {
                    Step::Return(Outcome::No(failure))
                }
                Outcome::No(_) => {
                    self.pending.truncate(first);
                    Step::Return(Outcome::Match(position))
                }
                other => Step::Return(other),
            },
            Frame::Repeat {
                rule,
                minimum,
                commit_on_progress,
                end,
                count,
                first,
                iteration,
            } => {
                let failure = match outcome {
                    Outcome::Match(next) if next > end => {
                        if self.matched_since(first) > self.limits.nodes {
                            return Step::Return(self.nodes_exhausted());
                        }
                        self.frames.push(Frame::Repeat {
                            rule,
                            minimum,
                            commit_on_progress,
                            end: next,
                            count: count + 1,
                            first,
                            iteration: self.pending.len(),
                        });
                        return Step::Rule(rule, next);
                    }
                    // A repetition that consumed nothing ends the loop and
                    // keeps none of its matches.
                    Outcome::Match(_) => {
                        self.pending.truncate(iteration);
                        None
                    }
                    Outcome::No(next) if commit_on_progress && next.position > end => {
                        return Step::Return(Outcome::No(next));
                    }
                    Outcome::No(next) => {
                        self.pending.truncate(iteration);
                        Some(next)
                    }
                    exhausted @ Outcome::Exhausted(_) => return Step::Return(exhausted),
                };
                if count >= minimum {
                    Step::Return(Outcome::Match(end))
                } else {
                    Step::Return(match failure {
                        Some(failure) => Outcome::No(failure),
                        None => self.fail(Failure::expected(
                            end,
                            Expected::Text("repeated production"),
                        )),
                    })
                }
            }
        }
    }

    #[ix_trace_rs::string_edge]
    fn terminal(&mut self, terminal: &'a Terminal, position: usize) -> Outcome<'a> {
        let accepted = match terminal {
            Terminal::End => {
                return if position == self.tokens.len() {
                    Outcome::Match(position)
                } else {
                    self.fail(Failure::expected(position, Expected::Text("end of source")))
                };
            }
            _ => {
                let Some(token) = self.tokens.get(position) else {
                    return self.fail(Failure::expected(position, Expected::Terminal(terminal)));
                };
                match terminal {
                    Terminal::Exact(value)
                    | Terminal::Literal(value)
                    | Terminal::ContextualWord(value) => token.spelling.as_ref() == *value,
                    Terminal::Identifier => {
                        crate::token::unreserved_identifier(&token.spelling, self.reserved_words)
                    }
                    Terminal::CallableName(allowed) => {
                        token.names()
                            && (!self.reserved_words.contains(token.spelling.as_ref())
                                || Some(token.spelling.as_ref()) == *allowed)
                    }
                    Terminal::MemberName => crate::token::identifier_spelling(&token.spelling),
                    Terminal::Text => matches!(token.kind, Some(Kind::Text(_))),
                    Terminal::TextValue(expected) => {
                        matches!(&token.kind, Some(Kind::Text(value)) if value == expected)
                    }
                    Terminal::UnsignedInteger => matches!(token.kind, Some(Kind::Integer(_))),
                    Terminal::DecimalLiteral => {
                        matches!(token.kind, Some(Kind::Fractional))
                            && !token.spelling.contains(['e', 'E'])
                    }
                    Terminal::Peek(spellings) => {
                        return if spellings.contains(&token.spelling.as_ref()) {
                            Outcome::Match(position)
                        } else {
                            self.fail(Failure::expected(position, Expected::Terminal(terminal)))
                        };
                    }
                    Terminal::Bound => {
                        matches!(&token.kind, Some(Kind::Integer(digits)) if digits.parse::<u64>().is_ok())
                    }
                    Terminal::ClockType { word, qualifier } => {
                        token.spelling.as_ref() == *word
                            && self
                                .tokens
                                .get(position + 1)
                                .is_none_or(|next| next.spelling.as_ref() != *qualifier)
                    }
                    Terminal::TypeIdentifier { except } => {
                        crate::token::identifier_spelling(&token.spelling)
                            && !self.reserved_words.contains(token.spelling.as_ref())
                            && token.spelling.as_ref() != *except
                    }
                    Terminal::EmptyCallEnd { namespace, names } => {
                        let intrinsic = position
                            .checked_sub(namespace.len() + 2)
                            .and_then(|start| {
                                self.tokens
                                    .get(start..position)
                                    .map(|prefix| (start, prefix))
                            })
                            .is_some_and(|(start, prefix)| {
                                prefix
                                    .iter()
                                    .zip(namespace.iter())
                                    .all(|(token, spelling)| token.spelling.as_ref() == *spelling)
                                    && prefix
                                        .get(namespace.len())
                                        .is_some_and(|name| names.contains(&name.spelling.as_ref()))
                                    && prefix
                                        .get(namespace.len() + 1)
                                        .is_some_and(|open| open.spelling.as_ref() == "(")
                                    && start
                                        .checked_sub(1)
                                        .and_then(|before| self.tokens.get(before))
                                        .is_none_or(|before| before.spelling.as_ref() != "::")
                            });
                        if intrinsic && token.spelling.as_ref() == ")" {
                            return self.fail(Failure::expected(
                                position,
                                Expected::Text("an expression"),
                            ));
                        }
                        token.spelling.as_ref() == ")"
                    }
                    Terminal::ExtensionKeyword(word) | Terminal::ExtensionClause(word) => {
                        token.spelling.as_ref() == word.as_ref()
                    }
                    Terminal::ExtensionSeparator(_) => token.spelling.as_ref() == ",",
                    Terminal::End => false,
                }
            }
        };
        if !accepted {
            return self.fail(Failure::expected(position, Expected::Terminal(terminal)));
        }
        Outcome::Match(position + 1)
    }
}

impl Terminal {
    #[implements("NFR-141-AC-8")]
    fn description(&self) -> String {
        #[cfg(test)]
        TERMINAL_DESCRIPTION_CALLS.with(|calls| calls.set(calls.get().saturating_add(1)));
        match self {
            Self::Exact(value) | Self::Literal(value) | Self::ContextualWord(value) => {
                format!("`{value}`")
            }
            Self::Identifier => "identifier".into(),
            Self::CallableName(None) => "identifier".into(),
            Self::CallableName(Some(allowed)) => format!("identifier or `{allowed}`"),
            Self::MemberName => "qualified ASCII member name".into(),
            Self::Text => "quoted string".into(),
            Self::TextValue(value) => format!("`\"{value}\"`"),
            Self::UnsignedInteger => "unsigned integer".into(),
            Self::DecimalLiteral => "decimal literal".into(),
            Self::Peek(spellings) => format!("one of `{}`", spellings.join("`, `")),
            Self::Bound => "unsigned 64-bit integer".into(),
            Self::ClockType { word, .. } => format!("`{word}`"),
            Self::TypeIdentifier { except } => format!("type name other than `{except}`"),
            Self::EmptyCallEnd { .. } => "`)`".into(),
            Self::ExtensionKeyword(word) => format!("`{word}`"),
            Self::ExtensionClause(name) => format!("clause-name, the clause `{name}`"),
            Self::ExtensionSeparator(next) => format!("`,` before clause `{next}`"),
            Self::End => "end of source".into(),
        }
    }
}

/// Source span of significant tokens `start..end`; empty at `start`'s
/// offset when the range is empty.
fn token_span(source: &Source, tokens: &[Significant], start: usize, end: usize) -> Span {
    let span_start = tokens
        .get(start)
        .map_or(source.text().len(), |token| token.span.start);
    let span_end = end
        .checked_sub(1)
        .and_then(|index| tokens.get(index))
        .map_or(span_start, |token| token.span.end);
    Span {
        start: span_start,
        end: span_end,
    }
}

/// Lower the matched tree under the forest's root into CST raw nodes in
/// post-order (every descendant before its ancestor, siblings left to
/// right). Each reference to a stored match lowers to its own CST node, so a
/// memoized match reused in the tree is never a shared CST node. The walk
/// keeps its path on a heap stack, so it is iterative and linear in the
/// nodes it emits.
fn lower_tree(source: &Source, tokens: &[Significant], forest: &Forest) -> (Vec<RawNode>, usize) {
    /// A stored match being lowered: its next child link and the CST
    /// children lowered so far.
    struct Visit<'f> {
        matched: &'f Matched,
        next: usize,
        children: Vec<CstElement>,
    }

    let visit = |node: usize| {
        forest.matches.get(node).map(|matched| Visit {
            matched,
            next: matched.children.start,
            children: Vec::new(),
        })
    };
    let capacity = forest.matches.get(forest.root).map_or(0, |root| root.size);
    let mut nodes = Vec::with_capacity(capacity);
    let mut path: Vec<Visit<'_>> = visit(forest.root).into_iter().collect();
    while let Some(top) = path.last_mut() {
        if top.next < top.matched.children.end {
            let child = forest.links.get(top.next).and_then(|&child| visit(child));
            debug_assert!(child.is_some(), "child link {} is stored", top.next);
            top.next += 1;
            path.extend(child);
            continue;
        }
        let Some(done) = path.pop() else {
            break;
        };
        let matched = done.matched;
        let span = if matched.production == Production::CompleteUnit {
            Span {
                start: 0,
                end: source.text().len(),
            }
        } else {
            token_span(source, tokens, matched.start, matched.end)
        };
        let index = nodes.len();
        nodes.push(RawNode {
            production: matched.production,
            span,
            children: done.children,
        });
        if let Some(parent) = path.last_mut() {
            parent.children.push(CstElement::Node(index));
        }
    }
    let root = nodes.len().saturating_sub(1);
    (nodes, root)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_foundation::SourceIdentity;

    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\nprofile Complete = \"filament.value.complete/v1\";\n";

    fn source(text: &str) -> Source {
        Source::read(
            SourceIdentity {
                authority: "test".into(),
                identity: "test:engine".into(),
            },
            "engine.native",
            text.as_bytes(),
            fsl_foundation::source::MAX_SOURCE_BYTES,
        )
        .expect("test source")
    }

    fn function(body: &str) -> String {
        format!("{HEADER}function f using Complete (x: Integer): Boolean pure {{ {body} }}\n")
    }

    /// Interpreter steps and significant tokens for a unit that must parse.
    fn work(text: &str) -> (usize, usize) {
        let source = source(text);
        let grammar = grammar::complete_v1();
        let compounds = grammar::complete_compound_spellings(&grammar);
        let reserved_words = grammar::complete_reserved_words(&grammar);
        let cancel = Cancel::new();
        let (_, significant, diagnostics, _) =
            scan(&source, SyntaxLimits::default(), &compounds, &cancel).expect("scan");
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        let mut engine = Engine::new(
            &grammar,
            &reserved_words,
            &significant,
            SyntaxLimits::default(),
            &cancel,
        );
        let outcome = engine.production(Production::CompleteUnit, 0);
        assert!(matches!(outcome, Outcome::Match(_)), "{outcome:?}");
        (engine.tally.steps, significant.len())
    }

    /// FR-663-AC-7: a parse reports the steps and budgets of every engine run
    /// it made, the selection prelude and the main parse, and the steps fit the
    /// budgets.
    #[ix_trace_rs::trace("FR-663-AC-7")]
    #[test]
    fn parser_work_sums_every_engine_run_and_stays_within_its_budgets() {
        let text = function("x");
        let (steps, significant) = work(&text);
        let parsed = ParserContext::new()
            .parse_with_cancel(
                SourceIdentity {
                    authority: "test".into(),
                    identity: "test:engine".into(),
                },
                "engine.native",
                text.as_bytes(),
                SyntaxLimits::default(),
                &Cancel::new(),
            )
            .expect("the unit parses");
        let applied = parsed.parser_work();
        // Each engine run is held to (significant tokens + 1) * 288 steps, and
        // the two runs (selection prelude, main parse) to twice that.
        assert_eq!(applied.budget, 2 * (significant as u128 + 1) * 288);
        // The steps are the main run, counted by a direct engine run above, plus
        // the prelude run, counted by its own ledger: neither is read from the
        // parse's report. No step count is fixed, since the grammar sets it.
        let (_, prelude_tokens, _, _) = scan(
            &source(&text),
            SyntaxLimits::default(),
            &grammar::complete_compound_spellings(&grammar::complete_v1()),
            &Cancel::new(),
        )
        .expect("scan");
        let prelude = Rc::new(Cell::new(ParserWork::default()));
        selection_prelude_nodes(
            &source(&text),
            &grammar::complete_v1(),
            &grammar::complete_reserved_words(&grammar::complete_v1()),
            &prelude_tokens,
            SyntaxLimits::default(),
            &Cancel::new(),
            &prelude,
        );
        assert_eq!(applied.steps, steps as u128 + prelude.get().steps);
        assert!(applied.steps < applied.budget);
    }

    #[ix_trace_rs::trace("NFR-141-AC-8")]
    #[test]
    fn successful_parse_defers_expected_terminal_descriptions() {
        TERMINAL_DESCRIPTION_CALLS.with(|calls| calls.set(0));
        work(&function("x"));
        let descriptions = TERMINAL_DESCRIPTION_CALLS.with(std::cell::Cell::get);
        assert_eq!(
            descriptions, 0,
            "successful parses do not format expectations"
        );
    }

    #[ix_trace_rs::trace("NFR-141-AC-8")]
    #[test]
    fn diagnostic_expectations_keep_sorted_unique_descriptions() {
        let z = Terminal::Exact("z");
        let a = Terminal::Literal("a");
        let duplicate = Terminal::Exact("a");
        let mut expected = ExpectedSet::one(Expected::Terminal(&z));
        expected.insert(Expected::Terminal(&a));
        expected.insert(Expected::Terminal(&duplicate));

        assert_eq!(
            expected.descriptions().into_iter().collect::<Vec<_>>(),
            ["`a`", "`z`"]
        );
    }

    #[ix_trace_rs::trace("FR-611-AC-1", "NFR-141-AC-8")]
    #[test]
    fn derived_form_matches_extension_keyword_expectations() {
        let tokens = [
            Significant {
                kind: None,
                span: Span { start: 0, end: 8 },
                spelling: "previous".into(),
            },
            Significant {
                kind: None,
                span: Span { start: 9, end: 13 },
                spelling: "true".into(),
            },
        ];
        let once = Terminal::ExtensionKeyword("once".into());
        let failure = Failure::expected(0, Expected::Terminal(&once));

        assert!(derived_form(&tokens, &failure).is_some());
    }

    /// The parser's `frames` and `pending` stacks grow by at most a
    /// constant per significant token, which `limits.tokens` charges: on
    /// 100,000-deep brackets, a `not` chain and a `let` chain, each stack's
    /// peak stays within 16 entries per token.
    #[ix_trace_rs::trace("TC-722", "FR-256-AC-1")]
    #[test]
    fn the_parser_stacks_grow_by_a_constant_per_charged_token() {
        const DEPTH: usize = 100_000;
        let unlimited = SyntaxLimits::default()
            .with_source_bytes(usize::MAX)
            .with_tokens(usize::MAX)
            .with_nodes(usize::MAX);
        for text in [
            function(&format!("{}x{}", "(".repeat(DEPTH), ")".repeat(DEPTH))),
            function(&format!("{}true", "not ".repeat(DEPTH))),
            function(&format!("{}x", "let v = x in ".repeat(DEPTH))),
        ] {
            let source = Source::read(
                SourceIdentity::new("test", "test:engine"),
                "engine.native",
                text.as_bytes(),
                usize::MAX,
            )
            .expect("test source");
            let grammar = grammar::complete_v1();
            let compounds = grammar::complete_compound_spellings(&grammar);
            let reserved_words = grammar::complete_reserved_words(&grammar);
            let cancel = Cancel::new();
            let (_, significant, diagnostics, _) =
                scan(&source, unlimited, &compounds, &cancel).expect("scan");
            assert!(diagnostics.is_empty(), "{diagnostics:?}");
            let mut engine =
                Engine::new(&grammar, &reserved_words, &significant, unlimited, &cancel);
            let outcome = engine.production(Production::CompleteUnit, 0);
            assert!(matches!(outcome, Outcome::Match(_)), "{outcome:?}");
            let tokens = significant.len();
            let (frames, pending) = engine.peak;
            assert!(frames >= DEPTH, "the frames stack holds the nest: {frames}");
            assert!(frames <= 16 * tokens, "{frames} frames for {tokens} tokens");
            assert!(
                pending <= 16 * tokens,
                "{pending} pending for {tokens} tokens"
            );
        }
    }

    // Re-measures the table recorded at `DEFAULT_WORK_UNITS`.
    #[test]
    fn measured_work_leaves_headroom_under_the_budget() {
        let temporal = |formula: String| {
            format!(
                "{HEADER}temporal W using Complete over (s: Integer) clock \"t\" on origin {{ {formula} }}\n"
            )
        };
        let inputs = [
            function(&["x = x"; 500].join(" and ")),
            function(&["x"; 1000].join(" + ")),
            function(&format!("{}x{}", "(".repeat(63), ")".repeat(63))),
            function(&["g(x, x)"; 250].join(" + ")),
            function(&["x"; 1000].join(" * ")),
            function(&format!("x{}", "[x]".repeat(750))),
            function(&["set[x, x]"; 200].join(" + ")),
            function(&["forall(v in x: v)"; 200].join(" and ")),
            function(&["M::T(x, x)"; 200].join(" + ")),
            function(&["M::R { a: x, b: x }"; 125].join(" + ")),
            function(&["size<M::T>(x)"; 200].join(" + ")),
            function(&format!("{}x", "if true then x else ".repeat(400))),
            function(&format!("{}x", "let v = x in ".repeat(400))),
            function(&["true"; 500].join(" implies ")),
            function(&format!("{}true", "not ".repeat(2000))),
            format!(
                "{HEADER}type T = {}Integer{};\n",
                "Option<".repeat(63),
                ">".repeat(63)
            ),
            temporal("always [0,1] ".repeat(750) + "true"),
        ];
        for text in inputs {
            let (steps, tokens) = work(&text);
            let budget_third = (tokens + 1) * DEFAULT_WORK_UNITS / 3;
            assert!(
                steps <= budget_third,
                "{steps} steps for {tokens} tokens exceeds a third of the budget: {}",
                &text[HEADER.len()..HEADER.len() + 80]
            );
        }
    }

    /// `f(g(f(...x,)...,),)` with `depth` calls, each with a trailing comma
    /// the argument list does not admit.
    fn nested_trailing_comma(depth: usize) -> String {
        let open: String = (0..depth)
            .map(|level| if level % 2 == 0 { "f(" } else { "g(" })
            .collect();
        function(&format!("{open}x{}", ",)".repeat(depth)))
    }

    // Each level fails as a tuple and is re-read as a call argument list; the
    // memoized argument expression makes the re-read one step, not a
    // re-parse of every level inside it. Without memoization the work
    // doubles per level and depth 4 already exhausts the budget.
    #[test]
    fn nested_trailing_comma_work_is_linear_in_depth() {
        let grammar = grammar::complete_v1();
        let compounds = grammar::complete_compound_spellings(&grammar);
        let reserved_words = grammar::complete_reserved_words(&grammar);
        let steps = |depth: usize| {
            let source = source(&nested_trailing_comma(depth));
            let cancel = Cancel::new();
            let (_, significant, _, _) =
                scan(&source, SyntaxLimits::default(), &compounds, &cancel).expect("scan");
            let mut engine = Engine::new(
                &grammar,
                &reserved_words,
                &significant,
                SyntaxLimits::default(),
                &cancel,
            );
            let outcome = engine.production(Production::CompleteUnit, 0);
            assert!(
                matches!(outcome, Outcome::No(_)),
                "depth {depth}: {outcome:?}"
            );
            engine.tally.steps
        };
        let counts: Vec<usize> = (2..=12).map(steps).collect();
        let increments: Vec<usize> = counts.windows(2).map(|pair| pair[1] - pair[0]).collect();
        // Linear: every added level costs the same number of steps.
        assert!(
            increments.windows(2).all(|pair| pair[0] == pair[1]),
            "steps by depth 2..=12: {counts:?}"
        );
    }

    /// Run `run` on a 512 KiB thread; overflowing it aborts the test process.
    fn on_bounded_stack<F: FnOnce() + Send + 'static>(run: F) {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(run)
            .expect("spawn a 512 KiB thread")
            .join()
            .expect("the parser must not overflow a 512 KiB stack");
    }

    // Brackets nested deep never recurse: they parse, or are refused by the
    // token or node ceiling.
    #[test]
    fn deep_brackets_never_overflow_the_stack() {
        on_bounded_stack(|| {
            let parser_context = ParserContext::new();
            let limits = SyntaxLimits::default();
            // Deeper than the node ceiling can hold for parentheses.
            let depth = 6_000;
            let temporal = format!(
                "{HEADER}temporal W using Complete over (s: Integer) clock \"t\" on origin {{ {}true{} }}\n",
                "(".repeat(depth),
                ")".repeat(depth)
            );
            for text in [
                function(&format!("{}x{}", "(".repeat(depth), ")".repeat(depth))),
                function(&format!("{}x{}", "x[".repeat(depth), "]".repeat(depth))),
                format!(
                    "{HEADER}type T = {}Integer{};\n",
                    "Option<".repeat(depth),
                    ">".repeat(depth)
                ),
                temporal,
            ] {
                match parse(
                    source(&text),
                    limits,
                    &Cancel::new(),
                    &ExtensionForms::default(),
                    &parser_context,
                ) {
                    Ok(parsed) => assert!(parsed.is_admissible()),
                    Err(refusal) => {
                        let defaults = SyntaxLimits::default();
                        assert!(
                            refusal.limit()
                                == Some(SyntaxLimit::Nodes {
                                    bound: defaults.nodes
                                })
                                || refusal.limit()
                                    == Some(SyntaxLimit::Tokens {
                                        bound: defaults.tokens
                                    }),
                            "{refusal:?}"
                        );
                    }
                }
            }
            // Within the node ceiling, deep brackets parse.
            let parsed = parse(
                source(&format!(
                    "{HEADER}type T = {}Integer{};\n",
                    "Option<".repeat(2_000),
                    ">".repeat(2_000)
                )),
                limits,
                &Cancel::new(),
                &ExtensionForms::default(),
                &parser_context,
            )
            .expect("2000 nested Option<...> fit the node ceiling");
            assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        });
    }
}
