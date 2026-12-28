// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-710's layer-2 parsing seam for model-unit intake.
//!
//! The forms crate owns access to layer-1 parsing for downstream layers. These
//! wrappers expose only the source, token and diagnostic facts model intake
//! needs, and return no layer-1 type. Layer 3 parses through
//! [`ParserContext`](crate::cst::ParserContext)'s methods. The free
//! [`parse`](crate::cst::parse) and [`parse_source`](crate::cst::parse_source) take
//! layer 1's `fsl_cst::ParserContext`, for callers that already depend on
//! layer 1 and hold one.

use crate::{ClauseTextRefusal, TypeForm};
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::source::SourceReadCause;
use fsl_foundation::{Code, Phase, Source, SourceIdentity, SourceLabel, Span};
use ix_trace_rs::implements;
use std::fmt;

/// The stable complete-source diagnostic code.
pub type CompleteCode = Code;

/// A complete-source diagnostic cause, retained by its stable catalog tag.
#[derive(Clone, Copy, Debug)]
pub struct CompleteCause(fsl_cst::CompleteCause);

impl PartialEq for CompleteCause {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl Eq for CompleteCause {}

#[allow(non_upper_case_globals)]
impl CompleteCause {
    /// An unexpected token.
    pub const UnexpectedToken: Self = Self(fsl_cst::CompleteCause::UnexpectedToken);
    /// A required token was absent at end of input.
    pub const UnexpectedEnd: Self = Self(fsl_cst::CompleteCause::UnexpectedEnd);
    /// The source contains bytes that are not a token.
    pub const InvalidToken: Self = Self(fsl_cst::CompleteCause::InvalidToken);
    /// The parser reached its diagnostic-list bound.
    pub const DiagnosticListCut: Self = Self(fsl_cst::CompleteCause::DiagnosticListCut);
    /// A string contains an invalid escape.
    pub const InvalidEscape: Self = Self(fsl_cst::CompleteCause::InvalidEscape);
    /// A declaration form is not admitted.
    pub const DeclarationForm: Self = Self(fsl_cst::CompleteCause::DeclarationForm);
    /// A selection is unsupported.
    pub const UnsupportedSelection: Self = Self(fsl_cst::CompleteCause::UnsupportedSelection);
    /// A resource budget denied the next charge.
    pub const InsufficientNextCharge: Self = Self(fsl_cst::CompleteCause::InsufficientNextCharge);
    /// A selected definition is missing.
    pub const MissingSelection: Self = Self(fsl_cst::CompleteCause::MissingSelection);
    /// A name is ambiguous.
    pub const AmbiguousName: Self = Self(fsl_cst::CompleteCause::AmbiguousName);
    /// An identity has conflicting authorities.
    pub const ConflictingAuthority: Self = Self(fsl_cst::CompleteCause::ConflictingAuthority);
    /// A package member is duplicated.
    pub const DuplicateMember: Self = Self(fsl_cst::CompleteCause::DuplicateMember);
    /// A package value is invalid.
    pub const InvalidValue: Self = Self(fsl_cst::CompleteCause::InvalidValue);
    /// A definition graph contains a cycle.
    pub const DefinitionCycle: Self = Self(fsl_cst::CompleteCause::DefinitionCycle);
    /// A selected feature set is inconsistent.
    pub const FeatureSetMismatch: Self = Self(fsl_cst::CompleteCause::FeatureSetMismatch);
    /// A required feature is unknown.
    pub const UnknownFeature: Self = Self(fsl_cst::CompleteCause::UnknownFeature);
    /// A required feature is unsupported.
    pub const UnsupportedFeature: Self = Self(fsl_cst::CompleteCause::UnsupportedFeature);
    /// A model selection is wrong.
    pub const WrongModelSelection: Self = Self(fsl_cst::CompleteCause::WrongModelSelection);
    /// A model declaration is malformed.
    pub const MalformedDeclaration: Self = Self(fsl_cst::CompleteCause::MalformedDeclaration);
    /// A model-unit meaning cannot be preserved in the admitted package.
    pub const UnpreservedModelMeaning: Self = Self(fsl_cst::CompleteCause::UnpreservedModelMeaning);
    /// A model reference has the wrong exported kind.
    pub const WrongExport: Self = Self(fsl_cst::CompleteCause::WrongExport);
    /// A model declaration is missing.
    pub const MissingDeclaration: Self = Self(fsl_cst::CompleteCause::MissingDeclaration);
    /// A model identity has conflicting bindings.
    pub const ConflictingBinding: Self = Self(fsl_cst::CompleteCause::ConflictingBinding);
    /// An established runtime invariant failed.
    pub const EstablishedInvariantBroken: Self =
        Self(fsl_cst::CompleteCause::EstablishedInvariantBroken);

    /// The stable complete-source cause tag.
    pub fn as_str(self) -> &'static str {
        self.0.as_str()
    }

    /// The source label named by an `invalid_source_identity` blank-label
    /// cause, if this diagnostic carries one.
    pub fn identity_label(self) -> Option<SourceLabel> {
        match self.0.identity_cause() {
            Some(SourceReadCause::BlankLabel { label }) => Some(label),
            _ => None,
        }
    }

    fn from_layer_one(cause: fsl_cst::CompleteCause) -> Self {
        Self(cause)
    }
}

/// A located source diagnostic, with only the fields needed by model intake.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompleteDiagnostic {
    /// Phase that observed the failure.
    pub phase: Phase,
    /// Stable machine-readable classification.
    pub code: CompleteCode,
    /// Human-readable detail.
    pub message: String,
    cause: CompleteCause,
    source: SourceIdentity,
    path: String,
    span: Option<Span>,
    region: Option<SourceRegion>,
}

impl CompleteDiagnostic {
    /// The stable typed cause tag.
    pub const fn cause(&self) -> CompleteCause {
        self.cause
    }

    /// The byte span of the diagnostic, or `None` if it names no source region.
    pub const fn byte_span(&self) -> Option<Span> {
        self.span
    }

    /// The exact source region, when this diagnostic names one.
    pub fn source_region(&self) -> Option<&SourceRegion> {
        self.region.as_ref()
    }

    /// The exact source identity supplied for this diagnostic.
    pub fn source_identity(&self) -> &SourceIdentity {
        &self.source
    }

    /// The display path supplied for this diagnostic.
    pub fn source_path(&self) -> &str {
        &self.path
    }

    fn from_layer_one(diagnostic: fsl_cst::CompleteDiagnostic) -> Self {
        let span = diagnostic.byte_span();
        let region = diagnostic.region;
        let source = diagnostic.source;
        let path = diagnostic.path;
        Self {
            phase: diagnostic.phase,
            code: diagnostic.code,
            message: diagnostic.message,
            cause: CompleteCause::from_layer_one(diagnostic.cause),
            source,
            path,
            span,
            region,
        }
    }
}

impl fmt::Display for CompleteDiagnostic {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}: {}", self.code.as_str(), self.message)
    }
}

/// An admitted or recovering source parse, without exposing its CST type.
#[derive(Clone, Debug)]
pub struct FormsSource(fsl_cst::ParsedSource);

impl FormsSource {
    /// The exact source bytes and identity.
    pub fn source(&self) -> &Source {
        self.0.source()
    }

    /// A read-only token view of the lossless CST.
    pub fn cst(&self) -> CstView<'_> {
        CstView(self.0.cst())
    }

    /// Whether the parse has no syntax diagnostics or recovery.
    pub fn is_admissible(&self) -> bool {
        self.0.is_admissible()
    }

    /// The parse diagnostics in source order.
    pub fn diagnostics(&self) -> Vec<CompleteDiagnostic> {
        self.0
            .diagnostics()
            .iter()
            .cloned()
            .map(CompleteDiagnostic::from_layer_one)
            .collect()
    }
}

/// A read-only view of the token leaves needed by model intake.
pub struct CstView<'a>(&'a fsl_cst::LosslessCst);

impl CstView<'_> {
    /// Token leaves, retaining their source order and exact spelling.
    pub fn tokens(&self) -> Vec<CstToken<'_>> {
        self.0.tokens().iter().map(CstToken).collect()
    }
}

/// A borrowed token leaf without exposing the layer-1 token type.
#[derive(Clone, Copy)]
pub struct CstToken<'a>(&'a fsl_cst::CstToken);

impl CstToken<'_> {
    /// Its significant-token/trivia classification.
    pub fn class(&self) -> TokenClass {
        if self.0.class() == fsl_cst::TokenClass::Token {
            TokenClass::Token
        } else {
            TokenClass::Other
        }
    }

    /// Exact token bytes.
    pub fn spelling(&self) -> &[u8] {
        self.0.spelling()
    }

    /// Source byte span.
    pub fn span(&self) -> Span {
        self.0.span()
    }
}

/// The token distinction model intake needs from a lossless CST.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TokenClass {
    /// A significant grammar token.
    Token,
    /// Any retained trivia or invalid token.
    Other,
}

/// Caller-owned parser tables for a layer above this one: layer 1's
/// context, held privately, so that layer 3 owns and passes one without
/// depending on layer 1 (ADR-011 §6.1).
#[derive(Default)]
pub struct ParserContext(fsl_cst::ParserContext);

impl ParserContext {
    /// Construct one complete-V1 grammar context.
    #[must_use]
    #[implements("NFR-141-AC-10")]
    pub fn new() -> Self {
        Self(fsl_cst::ParserContext::new())
    }

    /// [`parse`] with these tables.
    #[implements("NFR-141-AC-10")]
    pub fn parse(
        &self,
        identity: SourceIdentity,
        path: impl Into<String>,
        bytes: &[u8],
        limits: fsl_cst::SyntaxLimits,
    ) -> Result<FormsSource, Box<CompleteDiagnostic>> {
        parse(&self.0, identity, path, bytes, limits)
    }

    /// [`parse_source`] with these tables.
    #[implements("NFR-141-AC-10")]
    pub(crate) fn parse_source(
        &self,
        source: Source,
        limits: fsl_cst::SyntaxLimits,
    ) -> Result<FormsSource, Box<CompleteDiagnostic>> {
        parse_source(&self.0, source, limits)
    }

    /// Parse a complete source with the standard parser limits.
    #[implements("NFR-141-AC-10")]
    pub fn parse_with_defaults(
        &self,
        identity: SourceIdentity,
        path: impl Into<String>,
        bytes: &[u8],
    ) -> Result<FormsSource, Box<CompleteDiagnostic>> {
        self.parse(identity, path, bytes, fsl_cst::SyntaxLimits::default())
    }

    /// Parse an already-labelled source with the standard parser limits.
    #[implements("NFR-141-AC-10")]
    pub fn parse_source_with_defaults(
        &self,
        source: Source,
    ) -> Result<FormsSource, Box<CompleteDiagnostic>> {
        self.parse_source(source, fsl_cst::SyntaxLimits::default())
    }

    /// [`crate::parse_type_text`] with these tables and the default limits.
    #[implements("NFR-141-AC-10")]
    pub fn parse_type_text(&self, text: &str) -> Result<TypeForm, ClauseTextRefusal> {
        crate::parse_type_text(&self.0, text)
    }
}

/// Parse a source identity and byte buffer, retaining its lossless parse.
#[implements("NFR-141-AC-10")]
pub fn parse(
    context: &fsl_cst::ParserContext,
    identity: SourceIdentity,
    path: impl Into<String>,
    bytes: &[u8],
    limits: fsl_cst::SyntaxLimits,
) -> Result<FormsSource, Box<CompleteDiagnostic>> {
    fsl_cst::parse(context, identity, path, bytes, limits)
        .map(FormsSource)
        .map_err(|diagnostic| Box::new(CompleteDiagnostic::from_layer_one(*diagnostic)))
}

/// Parse an already-labelled source.
#[implements("NFR-141-AC-10")]
pub fn parse_source(
    context: &fsl_cst::ParserContext,
    source: Source,
    limits: fsl_cst::SyntaxLimits,
) -> Result<FormsSource, Box<CompleteDiagnostic>> {
    fsl_cst::parse_source(context, source, limits)
        .map(FormsSource)
        .map_err(|diagnostic| Box::new(CompleteDiagnostic::from_layer_one(*diagnostic)))
}

/// Layer-1 diagnostic constructors needed by model intake.
pub mod diagnostic {
    use super::{CompleteCause, CompleteCode, CompleteDiagnostic};
    use fsl_foundation::{Phase, Source, SourceIdentity, Span, SyntaxLimit};

    /// Read exact source bytes under the standard source-byte bound.
    pub fn read_source_with_defaults(
        identity: SourceIdentity,
        path: impl Into<String>,
        bytes: &[u8],
    ) -> Result<Source, Box<CompleteDiagnostic>> {
        read_source(
            identity,
            path,
            bytes,
            fsl_cst::SyntaxLimits::default().source_bytes,
        )
    }

    /// Read exact source bytes under the supplied source-byte bound.
    pub fn read_source(
        identity: SourceIdentity,
        path: impl Into<String>,
        bytes: &[u8],
        byte_limit: usize,
    ) -> Result<Source, Box<CompleteDiagnostic>> {
        fsl_cst::diagnostic::read_source(identity, path, bytes, byte_limit)
            .map_err(|diagnostic| Box::new(CompleteDiagnostic::from_layer_one(*diagnostic)))
    }

    /// Build a located source diagnostic.
    pub fn error(
        source: &Source,
        code: CompleteCode,
        cause: CompleteCause,
        phase: Phase,
        start: usize,
        end: usize,
        message: impl Into<String>,
    ) -> Box<CompleteDiagnostic> {
        let cause = layer_one_cause(cause);
        let diagnostic =
            fsl_cst::diagnostic::error(source, code, cause, phase, start, end, message);
        Box::new(CompleteDiagnostic::from_layer_one(*diagnostic))
    }

    /// Build a source-byte resource refusal at an exact span.
    pub fn resource_exhausted(
        source: &Source,
        phase: Phase,
        span: Span,
        limit: SyntaxLimit,
    ) -> Box<CompleteDiagnostic> {
        let diagnostic = fsl_cst::diagnostic::resource_exhausted(source, phase, span, limit);
        Box::new(CompleteDiagnostic::from_layer_one(*diagnostic))
    }

    fn layer_one_cause(cause: CompleteCause) -> fsl_cst::CompleteCause {
        cause.0
    }
}
