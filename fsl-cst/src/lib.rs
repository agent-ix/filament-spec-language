// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! `fsl-cst`: the ADR-011 §6.1 layer **1** crate (ADR-011 §7.3 X-3).
//!
//! This layer preserves an exact, recovering concrete syntax tree for the
//! complete-V1 grammar. Recovery is authoring evidence only: a source with
//! any diagnostic or proposed edit is never exposed as an admitted semantic
//! unit.
//!
//! Module order: [`token`] < [`lexer`] < [`diagnostic`] < [`grammar`] <
//! [`cst`] < `parser` < [`mod@format`] (`parser` is crate-private: [`parse`]/[`parse_source`] are its
//! only outward surface). Every module here depends only on
//! `fsl-foundation`
//! (layer F) -- no module imports the FSL root crate or a SEAM module
//! (ADR-011 §6.1's leaf-of-FSL-workspace rule for layer 1).
//!
//! The root crate's `complete` module (its editor and edit tooling) is built
//! on this crate and re-exports none of its types (ADR-011 §7.2).

#![forbid(unsafe_code)]
// The `productions!` macro recurses once per production.
#![recursion_limit = "512"]

pub mod cst;
pub mod diagnostic;
pub mod extension;
pub mod format;
pub mod grammar;
pub mod lexer;
mod parser;
pub mod token;

pub use cst::{
    CstElement, CstNode, CstToken, LosslessCst, NodeIdentity, NodeIndex, Production, Recovery,
    RecoveryKind, SourceChange, TokenClass, TokenKind,
};
pub use diagnostic::{CompleteCause, CompleteCode, CompleteDiagnostic, HostCause};
pub use extension::{ExtensionForms, ExtensionProduction};
pub use lexer::{
    declared_edition, declared_language, DeclaredEdition, DeclaredLanguage, SyntaxLimits,
};

/// Every edition the complete-V1 grammar admits (its `Header` rule), the
/// build inventory (FR-661) and the command header check read this one table.
pub const EDITIONS: &[&str] = &["1-draft"];

/// FR-286: every typed cause this crate can report.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[
    fsl_foundation::diagnostic::CatalogCode::new("invalid_syntax", "unexpected-token"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_syntax", "unexpected-end"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_syntax", "invalid-token"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_syntax", "diagnostic-list-cut"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_syntax", "invalid-escape"),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_construct", "declaration-form"),
    fsl_foundation::diagnostic::CatalogCode::new("unknown_language", "unsupported-selection"),
    fsl_foundation::diagnostic::CatalogCode::new("unknown_edition", "unsupported-selection"),
    fsl_foundation::diagnostic::CatalogCode::new("unknown_profile", "unsupported-selection"),
    fsl_foundation::diagnostic::CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
    fsl_foundation::diagnostic::CatalogCode::new("missing_import", "missing-selection"),
    fsl_foundation::diagnostic::CatalogCode::new("ambiguous_declaration", "ambiguous-name"),
    fsl_foundation::diagnostic::CatalogCode::new("ambiguous_declaration", "conflicting-authority"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_package", "duplicate-member"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_package", "invalid-value"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_package", "definition-cycle"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_package", "feature-set-mismatch"),
    fsl_foundation::diagnostic::CatalogCode::new("unknown_required_feature", "unknown-feature"),
    fsl_foundation::diagnostic::CatalogCode::new("unknown_required_feature", "unsupported-feature"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_model_binding", "conflicting-binding"),
    fsl_foundation::diagnostic::CatalogCode::new("cancelled", "caller-cancelled"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "invalid_projection_correspondence",
        "correspondence-loss",
    ),
    fsl_foundation::diagnostic::CatalogCode::new(
        "runtime_invariant",
        "established-invariant-broken",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_identifier", "selection-identity"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_source_identity", "blank-label"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_source_identity", "empty-path"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_source_map", "edit-predecessor"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_source_map", "foreign-node"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_source_map", "request-revision"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_source_map", "edit-ranges"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_utf8", "invalid_utf8"),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "input-bytes-exceeded"),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "token-count-exceeded"),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "node-count-exceeded"),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "edge-count-exceeded"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "stage_limit_exceeded",
        "occurrence-count-exceeded",
    ),
    fsl_foundation::diagnostic::CatalogCode::new(
        "stage_limit_exceeded",
        "diagnostic-count-exceeded",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "work-budget-exceeded"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "stage_limit_exceeded",
        "logical-storage-exceeded",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "rational-bits-exceeded"),
    fsl_foundation::diagnostic::CatalogCode::new("resource_exhausted", "input-bytes-exceeded"),
];

use filament_exact::Cancel;
use fsl_foundation::selection::SourceSelections;
use fsl_foundation::{Source, SourceIdentity, Span};
use ix_trace_rs::implements;
use std::collections::BTreeSet;

/// The parser work one parse applied: the interpreter steps its engine runs took
/// and the budgets those runs were held to, each summed over every run (the
/// selection prelude, the main parse and each recovery retry). `s1.work_units`
/// sets each run's budget, so `steps` never exceeds `budget` for a parse that
/// succeeded (FR-255, NFR-001).
///
/// Lexer leaves are not parser steps; `s1.tokens` bounds them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ParserWork {
    /// Interpreter steps taken, summed over every engine run.
    pub steps: u128,
    /// Step budgets applied, summed over every engine run.
    pub budget: u128,
}

impl ParserWork {
    /// The work of one engine run. The step that exhausts the budget is denied, so
    /// it is not counted as taken.
    #[implements("FR-663-AC-7")]
    pub(crate) fn of_run(steps: usize, budget: usize) -> Self {
        Self {
            steps: steps.min(budget) as u128,
            budget: budget as u128,
        }
    }

    /// This work and `other`'s. Each side is at most `usize::MAX` per run, so
    /// a sum over fewer than 2^64 runs fits in `u128`; the saturation is only
    /// the no-panic form of that bound.
    #[implements("FR-663-AC-7")]
    pub(crate) fn plus(self, other: Self) -> Self {
        Self {
            steps: self.steps.saturating_add(other.steps),
            budget: self.budget.saturating_add(other.budget),
        }
    }
}

/// A version-bound source artifact and its lossless parse evidence.
///
/// filament:canonical
#[derive(Clone, Debug)]
pub struct ParsedSource {
    source: Source,
    cst: LosslessCst,
    diagnostics: Vec<CompleteDiagnostic>,
    selections: SourceSelections,
    incremental: bool,
    effective_limits: SyntaxLimits,
    parser_work: ParserWork,
}

impl ParsedSource {
    /// The parser work this parse applied (see [`ParserWork`]). A
    /// whitespace-insertion fast path runs no engine, so it reports none.
    #[implements("FR-663-AC-7")]
    pub fn parser_work(&self) -> ParserWork {
        self.parser_work
    }

    /// Exact immutable input source.
    pub fn source(&self) -> &Source {
        &self.source
    }

    /// The [`SyntaxLimits`] this parse was checked against, exactly as the caller
    /// supplied them: every field is enforced as given, with no hidden
    /// ceiling beneath it, so a caller-raised ceiling is visible
    /// with the result it produced. A whitespace fast-path edit
    /// ([`Self::with_whitespace_insertion`]) records its predecessor's limits,
    /// which it applies only when they equal the edit's own.
    pub fn effective_limits(&self) -> SyntaxLimits {
        self.effective_limits
    }

    /// Lossless CST, including trivia and any proposed recovery edits.
    pub fn cst(&self) -> &LosslessCst {
        &self.cst
    }

    /// Stable typed diagnostics in source order.
    pub fn diagnostics(&self) -> &[CompleteDiagnostic] {
        &self.diagnostics
    }

    /// Exact package-relevant selections recovered from the source prelude.
    pub fn selections(&self) -> &SourceSelections {
        &self.selections
    }

    /// Only an unrecovered, diagnostic-free parse may enter semantic admission.
    pub fn is_admissible(&self) -> bool {
        self.diagnostics.is_empty() && self.cst.recoveries().is_empty()
    }

    /// Whether this artifact was updated through the bounded incremental CST
    /// path rather than reconstructed by the full parser.
    pub fn is_incremental_result(&self) -> bool {
        self.incremental
    }

    /// Assemble a parse result from its already-computed layer-1 evidence.
    /// Owned by layer 1: the caller (the full parser, or this crate's own
    /// [`Self::with_whitespace_insertion`] fast path) has already produced
    /// every field, and this is the one place that pairs them, so no other
    /// module reaches into [`ParsedSource`]'s private fields directly. Kept
    /// `pub(crate)`: a downstream crate that could pair arbitrary source,
    /// CST and diagnostics could forge a value [`Self::is_admissible`]
    /// accepts without ever having gone through a real parse.
    pub(crate) fn from_parts(
        source: Source,
        cst: LosslessCst,
        diagnostics: Vec<CompleteDiagnostic>,
        selections: SourceSelections,
        incremental: bool,
        effective_limits: SyntaxLimits,
        parser_work: ParserWork,
    ) -> Self {
        Self {
            source,
            cst,
            diagnostics,
            selections,
            incremental,
            effective_limits,
            parser_work,
        }
    }

    /// Prepend a diagnostic, ahead of every diagnostic already recorded from
    /// parsing. Used by the root crate's `complete::parse_with_catalog` to
    /// record a profile refusal that only a layer-3 catalog can detect --
    /// prepending only ever makes a parse less admissible, unlike an
    /// arbitrary-index insert, which could panic past the current length.
    pub fn prepend_diagnostic(&mut self, diagnostic: CompleteDiagnostic) {
        self.diagnostics.insert(0, diagnostic);
    }

    /// Apply a single whitespace-only insertion to this already-admissible
    /// parse without reparsing, or `Ok(None)` when the fast path does not
    /// apply (the caller should fall back to a full reparse of `bytes`).
    /// `bytes` is the whole edited document (already assembled and
    /// byte-budget-checked by the caller); `at`/`inserted` describe the
    /// single insertion within it. Kept as the only public entry point onto
    /// `LosslessCst`'s own crate-private whitespace-insertion fast path and
    /// this crate's own `from_parts`, since it is the one place that checks
    /// the insertion is actually whitespace-only against an admissible
    /// predecessor before pairing the resulting evidence.
    ///
    /// The fast path re-reads `bytes` under `limits.source_bytes` but does
    /// not re-count tokens, nodes or nesting: it only widens one existing
    /// whitespace token, so those counts are the predecessor's. It applies
    /// only when `limits` equals the predecessor's
    /// [`Self::effective_limits`], so the limits it records were enforced
    /// against this exact structure; any other `limits` returns `Ok(None)`
    /// for a full reparse.
    pub fn with_whitespace_insertion(
        &self,
        new_identity: SourceIdentity,
        at: usize,
        inserted: &str,
        bytes: &[u8],
        limits: SyntaxLimits,
    ) -> Result<Option<Self>, Box<CompleteDiagnostic>> {
        if !self.is_admissible()
            || !token::is_lexer_whitespace(inserted)
            || limits != self.effective_limits
        {
            return Ok(None);
        }
        let edited_source =
            diagnostic::read_source(new_identity, self.source.path(), bytes, limits.source_bytes)?;
        let Some(cst) = self
            .cst
            .with_whitespace_insertion(edited_source.clone(), at, inserted)
        else {
            return Ok(None);
        };
        Ok(Some(Self::from_parts(
            edited_source,
            cst,
            Vec::new(),
            shifted_selections(&self.selections, at, inserted.len()),
            true,
            limits,
            ParserWork::default(),
        )))
    }
}

/// Shift every span in `selections` by `added` bytes wherever it starts at
/// or after `at` (or only its end, when it merely spans across `at`) -- pure
/// span arithmetic over layer-1 selection types, used only by
/// [`ParsedSource::with_whitespace_insertion`] to keep an edited parse's
/// selections aligned with its shifted source.
fn shifted_selections(selections: &SourceSelections, at: usize, added: usize) -> SourceSelections {
    fn shifted(mut span: Span, at: usize, added: usize) -> Span {
        if span.start >= at {
            span.start = span.start.saturating_add(added);
            span.end = span.end.saturating_add(added);
        } else if span.end > at {
            span.end = span.end.saturating_add(added);
        }
        span
    }

    let mut selections = selections.clone();
    for profile in &mut selections.profiles {
        profile.span = shifted(profile.span, at, added);
        profile.identity_span = shifted(profile.identity_span, at, added);
    }
    for import in &mut selections.imports {
        import.span = shifted(import.span, at, added);
        import.identity_span = shifted(import.identity_span, at, added);
    }
    for model in &mut selections.models {
        model.span = shifted(model.span, at, added);
        model.identity_span = shifted(model.identity_span, at, added);
    }
    selections
}

/// Caller-owned complete-V1 parser tables, reusable across parses in one process entry point.
///
/// Construct one context at the process entry point and reuse it for each source
/// that uses the default grammar. Caller-supplied extension forms are assembled
/// for that parse and do not change these default tables.
#[implements("NFR-141-AC-10")]
pub struct ParserContext {
    grammar: grammar::Grammar,
    reserved_words: BTreeSet<&'static str>,
    compound_spellings: Box<[&'static str]>,
}

impl ParserContext {
    /// Construct one complete-V1 grammar context.
    #[must_use]
    #[implements("NFR-141-AC-10")]
    pub fn new() -> Self {
        let grammar = grammar::complete_v1();
        let reserved_words = grammar::default_reserved_words(&grammar);
        let compound_spellings = grammar::default_compound_spellings(&grammar);
        Self {
            grammar,
            reserved_words,
            compound_spellings,
        }
    }

    /// Whether the complete-V1 grammar admits the entire spelling as an identifier.
    #[must_use]
    pub fn admits_identifier(&self, spelling: &str) -> bool {
        token::unreserved_identifier(spelling, &self.reserved_words)
    }

    /// Parse bytes with the default complete-V1 grammar.
    #[implements("NFR-141-AC-10")]
    pub fn parse(
        &self,
        identity: SourceIdentity,
        path: impl Into<String>,
        bytes: &[u8],
        limits: SyntaxLimits,
    ) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
        self.parse_with_cancel(identity, path, bytes, limits, &Cancel::new())
    }

    /// Parse bytes under a caller-owned [`Cancel`] handle (FR-276).
    #[implements("NFR-141-AC-10")]
    pub fn parse_with_cancel(
        &self,
        identity: SourceIdentity,
        path: impl Into<String>,
        bytes: &[u8],
        limits: SyntaxLimits,
        cancel: &Cancel,
    ) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
        let source = diagnostic::read_source(identity, path, bytes, limits.source_bytes)?;
        parser::parse(source, limits, cancel, &ExtensionForms::default(), self)
    }

    /// Parse bytes where each supplied form is also a top-level declaration form (FR-354).
    #[implements("NFR-141-AC-10")]
    pub fn parse_with_extensions(
        &self,
        identity: SourceIdentity,
        path: impl Into<String>,
        bytes: &[u8],
        limits: SyntaxLimits,
        forms: &ExtensionForms,
        cancel: &Cancel,
    ) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
        let source = diagnostic::read_source(identity, path, bytes, limits.source_bytes)?;
        parser::parse(source, limits, cancel, forms, self)
    }

    /// Parse an already admitted exact source.
    #[implements("NFR-141-AC-10")]
    pub fn parse_source(
        &self,
        source: Source,
        limits: SyntaxLimits,
    ) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
        parser::parse(
            source,
            limits,
            &Cancel::new(),
            &ExtensionForms::default(),
            self,
        )
    }
}

#[implements("NFR-141-AC-10")]
impl Default for ParserContext {
    fn default() -> Self {
        Self::new()
    }
}

/// Parse complete-V1 source while retaining every original source byte.
/// Invalid syntax returns a recovered [`ParsedSource`]; only fatal source or
/// resource failures use the outer error result.
#[implements("NFR-141-AC-10")]
pub fn parse(
    context: &ParserContext,
    identity: SourceIdentity,
    path: impl Into<String>,
    bytes: &[u8],
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    context.parse(identity, path, bytes, limits)
}

/// Parse with a caller-owned cancellation handle (FR-276).
#[implements("NFR-141-AC-10")]
pub fn parse_with_cancel(
    context: &ParserContext,
    identity: SourceIdentity,
    path: impl Into<String>,
    bytes: &[u8],
    limits: SyntaxLimits,
    cancel: &Cancel,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    context.parse_with_cancel(identity, path, bytes, limits, cancel)
}

/// Parse with caller-supplied extension forms (FR-354).
#[implements("NFR-141-AC-10")]
pub fn parse_with_extensions(
    context: &ParserContext,
    identity: SourceIdentity,
    path: impl Into<String>,
    bytes: &[u8],
    limits: SyntaxLimits,
    forms: &ExtensionForms,
    cancel: &Cancel,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    context.parse_with_extensions(identity, path, bytes, limits, forms, cancel)
}

/// Parse an already admitted exact source.
#[implements("NFR-141-AC-10")]
pub fn parse_source(
    context: &ParserContext,
    source: Source,
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    context.parse_source(source, limits)
}
