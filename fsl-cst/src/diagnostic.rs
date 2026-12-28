// SPDX-License-Identifier: AGPL-3.0-or-later
//! Located complete-source diagnostics over the crate's existing code type.

use fsl_foundation::diagnostic::LimitKind;
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::source::{
    SourceLabel, SourceReadCause, SourceReadRefusal, BLANK_LABEL_TAG, EMPTY_PATH_TAG,
};
use fsl_foundation::{Phase, Source, SourceIdentity, SyntaxLimit};

/// Compatibility name for the crate's pre-existing diagnostic code type. The
/// authority-bound complete-V1 catalog is deliberately not selected here.
pub type CompleteCode = fsl_foundation::Code;

/// The closed typed cause of a complete-source diagnostic, selected by its
/// producer at the failing operation under `filament.native.diagnostics/v1`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CompleteCause {
    /// `invalid_syntax`: a token the grammar does not admit at its position.
    UnexpectedToken,
    /// `invalid_syntax`: the source ends where the grammar requires more.
    UnexpectedEnd,
    /// `invalid_syntax`: bytes that form no token.
    InvalidToken,
    /// `invalid_syntax`: further independent diagnostics were suppressed at
    /// the configured diagnostic-list bound.
    DiagnosticListCut,
    /// `invalid_syntax`: a string literal with a malformed escape.
    InvalidEscape,
    /// `unsupported_construct`: a top-level declaration begins with a word that
    /// is neither a core keyword nor a selected extension's leading keyword.
    DeclarationForm,
    /// `unknown_language`, `unknown_edition` or `unknown_profile`: the
    /// selection is not supported by this consumer.
    UnsupportedSelection,
    /// `resource_exhausted`: the next charge exceeds its limit.
    InsufficientNextCharge,
    /// `missing_import`: no known definition has the selected identity.
    MissingSelection,
    /// `ambiguous_declaration`: one alias is declared twice in a namespace.
    AmbiguousName,
    /// `ambiguous_declaration`: one definition identity is selected at two
    /// distinct exact selections.
    ConflictingAuthority,
    /// `invalid_package`: a catalog holds one exact selection twice.
    DuplicateMember,
    /// `invalid_package`: a definition or model member is malformed.
    InvalidValue,
    /// `invalid_package`: the definition dependency graph has a cycle.
    DefinitionCycle,
    /// `invalid_package`: the resolved closure lacks a required facet.
    FeatureSetMismatch,
    /// `unknown_required_feature`: a capability name outside the inventory.
    UnknownFeature,
    /// `unknown_required_feature`: a known capability the closure does not
    /// provide.
    UnsupportedFeature,
    /// `invalid_model_binding`: the selected compiled model is absent or stale.
    WrongModelSelection,
    /// `invalid_model_binding`: a model-unit declaration is malformed under
    /// FR-154.
    MalformedDeclaration,
    /// `invalid_model_binding`: a model-unit meaning cannot be preserved in
    /// the admitted domain-package member shape.
    UnpreservedModelMeaning,
    /// `invalid_model_binding`: a model-unit reference names the wrong kind.
    WrongExport,
    /// `missing_declaration`: a model-unit reference names no declaration.
    MissingDeclaration,
    /// `invalid_model_binding`: one model identity is selected twice with
    /// distinct exact selections.
    ConflictingBinding,
    /// `cancelled`: the caller cancelled the request.
    CallerCancelled,
    /// `invalid_projection_correspondence`: a derived artifact lost its exact
    /// correspondence to the source.
    CorrespondenceLoss,
    /// `runtime_invariant`: an established evaluator or input invariant broke.
    EstablishedInvariantBroken,
    /// A retained host or source code with its original structured cause.
    Host(HostCause),
    /// `stage_limit_exceeded`: a
    /// [`SyntaxLimit`], named by its [`LimitKind`]. The token ceiling is
    /// `token-count-exceeded`.
    StageLimit(LimitKind),
}

/// The original structured cause of a retained host or source code.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum HostCause {
    /// `invalid_identifier`: a definition or model identity is empty or
    /// exceeds its bound.
    SelectionIdentity,
    /// `invalid_source_identity`, cause `blank-label`: a source label is
    /// empty or only Unicode `White_Space`; `label` is the first such label
    /// in FR-001's order.
    BlankLabel {
        /// The first blank label.
        label: SourceLabel,
    },
    /// `invalid_source_identity`, cause `empty-path`: every label is
    /// non-blank and the path is empty (FR-001).
    EmptyPath,
    /// `invalid_source_map`: an edit names a different predecessor
    /// (FR-001-AC-12); the refusal names no region.
    EditPredecessor,
    /// `invalid_source_map`: the node's structural identity does not resolve
    /// in this CST; the refusal names no region.
    ForeignNode,
    /// `invalid_source_map`: a request is bound to another revision; the
    /// refusal names no region.
    RequestRevision,
    /// `invalid_source_map`: edits are unordered, overlapping or off a UTF-8
    /// boundary.
    EditRanges,
    /// `invalid_utf8`: the source bytes are not UTF-8.
    InvalidUtf8,
}

impl CompleteCause {
    /// The stable catalog tag. A host cause is tagged by its code.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::UnexpectedToken => "unexpected-token",
            Self::UnexpectedEnd => "unexpected-end",
            Self::InvalidToken => "invalid-token",
            Self::DiagnosticListCut => "diagnostic-list-cut",
            Self::InvalidEscape => "invalid-escape",
            Self::DeclarationForm => "declaration-form",
            Self::UnsupportedSelection => "unsupported-selection",
            Self::InsufficientNextCharge => "insufficient-next-charge",
            Self::MissingSelection => "missing-selection",
            Self::AmbiguousName => "ambiguous-name",
            Self::MalformedDeclaration => "malformed-declaration",
            Self::UnpreservedModelMeaning => "unpreserved-model-meaning",
            Self::WrongExport => "wrong-export",
            Self::MissingDeclaration => "missing-name",
            Self::ConflictingAuthority => "conflicting-authority",
            Self::DuplicateMember => "duplicate-member",
            Self::InvalidValue => "invalid-value",
            Self::DefinitionCycle => "definition-cycle",
            Self::FeatureSetMismatch => "feature-set-mismatch",
            Self::UnknownFeature => "unknown-feature",
            Self::UnsupportedFeature => "unsupported-feature",
            Self::WrongModelSelection => "wrong-model-selection",
            Self::ConflictingBinding => "conflicting-binding",
            Self::CallerCancelled => "caller-cancelled",
            Self::CorrespondenceLoss => "correspondence-loss",
            Self::EstablishedInvariantBroken => "established-invariant-broken",
            Self::Host(cause) => cause.tag(),
            Self::StageLimit(kind) => kind.catalog_cause(),
        }
    }

    /// The `invalid_source_identity` cause of a blank label or empty path,
    /// as the reader produced it; `None` for every other cause.
    pub fn identity_cause(self) -> Option<SourceReadCause> {
        match self {
            Self::Host(HostCause::BlankLabel { label }) => {
                Some(SourceReadCause::BlankLabel { label })
            }
            Self::Host(HostCause::EmptyPath) => Some(SourceReadCause::EmptyPath),
            _ => None,
        }
    }

    /// Whether the catalog admits this cause for `code`.
    pub fn is_cause_of(self, code: CompleteCode) -> bool {
        match self {
            Self::UnexpectedToken
            | Self::UnexpectedEnd
            | Self::InvalidToken
            | Self::DiagnosticListCut
            | Self::InvalidEscape => code == CompleteCode::InvalidSyntax,
            Self::DeclarationForm => code == CompleteCode::UnsupportedConstruct,
            Self::UnsupportedSelection => matches!(
                code,
                CompleteCode::UnknownLanguage
                    | CompleteCode::UnknownEdition
                    | CompleteCode::UnknownProfile
            ),
            Self::InsufficientNextCharge => code == CompleteCode::ResourceExhausted,
            Self::MissingSelection => code == CompleteCode::MissingImport,
            Self::AmbiguousName | Self::ConflictingAuthority => {
                code == CompleteCode::AmbiguousDeclaration
            }
            Self::DuplicateMember
            | Self::InvalidValue
            | Self::DefinitionCycle
            | Self::FeatureSetMismatch => code == CompleteCode::InvalidPackage,
            Self::UnknownFeature | Self::UnsupportedFeature => {
                code == CompleteCode::UnknownRequiredFeature
            }
            Self::WrongModelSelection
            | Self::ConflictingBinding
            | Self::UnpreservedModelMeaning => code == CompleteCode::InvalidModelBinding,
            Self::MalformedDeclaration | Self::WrongExport => {
                code == CompleteCode::InvalidModelBinding
            }
            Self::MissingDeclaration => code == CompleteCode::MissingDeclaration,
            Self::CallerCancelled => code == CompleteCode::Cancelled,
            Self::CorrespondenceLoss => code == CompleteCode::InvalidProjectionCorrespondence,
            Self::EstablishedInvariantBroken => code == CompleteCode::RuntimeInvariant,
            Self::Host(cause) => cause.code() == code,
            Self::StageLimit(kind) => {
                code == CompleteCode::StageLimitExceeded
                    || (kind == LimitKind::InputBytes && code == CompleteCode::ResourceExhausted)
            }
        }
    }
}

impl HostCause {
    /// The stable catalog tag: `blank-label` and `empty-path` for the two
    /// source-identity causes, the code's own tag for every other host cause.
    pub fn tag(self) -> &'static str {
        match self {
            Self::BlankLabel { .. } => BLANK_LABEL_TAG,
            Self::EmptyPath => EMPTY_PATH_TAG,
            Self::SelectionIdentity
            | Self::EditPredecessor
            | Self::ForeignNode
            | Self::RequestRevision
            | Self::EditRanges
            | Self::InvalidUtf8 => self.code().as_str(),
        }
    }

    /// The retained code this cause refines.
    pub fn code(self) -> CompleteCode {
        match self {
            Self::SelectionIdentity => CompleteCode::InvalidIdentifier,
            Self::BlankLabel { .. } | Self::EmptyPath => CompleteCode::InvalidSourceIdentity,
            Self::EditPredecessor
            | Self::ForeignNode
            | Self::RequestRevision
            | Self::EditRanges => CompleteCode::InvalidSourceMap,
            Self::InvalidUtf8 => CompleteCode::InvalidUtf8,
        }
    }
}

/// A located complete-source producer diagnostic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompleteDiagnostic {
    /// Phase that observed the failure.
    pub phase: Phase,
    /// Stable complete-V1 machine classification.
    pub code: CompleteCode,
    /// Closed typed cause, admitted by the catalog for `code`.
    pub cause: CompleteCause,
    /// The caller's four source labels, exactly as offered.
    pub source: SourceIdentity,
    /// Display path associated with the source.
    pub path: String,
    /// ADR-013 O-12: the refusal's region under the source's `RawSourceRef`,
    /// which holds bytes only; a renderer derives line and column from the
    /// source (`Source::render`, FR-001). `None` only for an S0 refusal
    /// FR-001 locates at no region: an unnamed source or input beyond the
    /// byte ceiling.
    pub region: Option<SourceRegion>,
    /// Deterministically ordered secondary source regions relevant to the refusal.
    pub related: Vec<SourceRegion>,
    /// Human-readable detail; never used to recover the code.
    pub message: String,
    /// Set only by [`resource_exhausted`], so it never disagrees with
    /// `code`; read through [`CompleteDiagnostic::limit`].
    limit: Option<SyntaxLimit>,
}

impl CompleteDiagnostic {
    /// The byte range of the refusal's region, or `None` when it has none.
    pub fn byte_span(&self) -> Option<fsl_foundation::Span> {
        let region = self.region.as_ref()?;
        Some(fsl_foundation::Span {
            start: usize::try_from(region.start()).ok()?,
            end: usize::try_from(region.end()).ok()?,
        })
    }

    /// The resource ceiling a `resource_exhausted` refusal names; `None`
    /// for every other diagnostic.
    pub fn limit(&self) -> Option<SyntaxLimit> {
        self.limit
    }
}

impl std::fmt::Display for CompleteDiagnostic {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {}", self.code.as_str(), self.message)
    }
}

impl std::error::Error for CompleteDiagnostic {}

/// Read exact source bytes at the complete API boundary, refusing with a typed
/// cause.
// Widened to `pub`: the root crate's `complete::parse_with_catalog` calls it
// across the crate boundary (ADR-011 §7.3 X-3).
pub fn read_source(
    identity: SourceIdentity,
    path: impl Into<String>,
    bytes: &[u8],
    byte_limit: usize,
) -> Result<Source, Box<CompleteDiagnostic>> {
    Source::read_typed(identity, path, bytes, byte_limit)
        .map_err(|refusal| source_refusal(*refusal, byte_limit))
}

/// Project a typed source refusal without reading bytes or admitting a source.
///
/// Retains the offered identity, path, human detail and optional region exactly.
/// Only a byte-budget refusal carries `byte_limit` as its source-byte ceiling.
pub fn source_refusal(refusal: SourceReadRefusal, byte_limit: usize) -> Box<CompleteDiagnostic> {
    let limit = (refusal.cause == SourceReadCause::ByteBudget)
        .then_some(SyntaxLimit::SourceBytes { bound: byte_limit });
    let (code, cause) = match refusal.cause {
        SourceReadCause::BlankLabel { label } => (
            CompleteCode::InvalidSourceIdentity,
            CompleteCause::Host(HostCause::BlankLabel { label }),
        ),
        SourceReadCause::EmptyPath => (
            CompleteCode::InvalidSourceIdentity,
            CompleteCause::Host(HostCause::EmptyPath),
        ),
        SourceReadCause::ReferenceInvariant => (
            CompleteCode::RuntimeInvariant,
            CompleteCause::EstablishedInvariantBroken,
        ),
        // The source's own byte ceiling is `SyntaxLimit::SourceBytes`,
        // one of the four kinds the catalog admits.
        SourceReadCause::ByteBudget => (
            CompleteCode::StageLimitExceeded,
            CompleteCause::StageLimit(LimitKind::InputBytes),
        ),
        SourceReadCause::InvalidUtf8 => (
            CompleteCode::InvalidUtf8,
            CompleteCause::Host(HostCause::InvalidUtf8),
        ),
        SourceReadCause::Bom | SourceReadCause::Nul => {
            (CompleteCode::InvalidSyntax, CompleteCause::InvalidToken)
        }
    };
    Box::new(CompleteDiagnostic {
        phase: Phase::Source,
        code,
        cause,
        source: refusal.error.source,
        path: refusal.error.path,
        region: refusal.error.region,
        related: Vec::new(),
        message: refusal.error.message,
        limit,
    })
}

/// Build a located diagnostic at `source`'s exact `start..end` byte span.
// Widened to `pub`: the root crate's `complete::parse_with_catalog` calls it
// across the crate boundary (ADR-011 §7.3 X-3).
pub fn error(
    source: &Source,
    code: CompleteCode,
    cause: CompleteCause,
    phase: Phase,
    start: usize,
    end: usize,
    message: impl Into<String>,
) -> Box<CompleteDiagnostic> {
    Box::new(CompleteDiagnostic {
        phase,
        code,
        cause,
        source: source.identity().clone(),
        path: source.path().into(),
        region: Some(
            source
                .region(fsl_foundation::Span { start, end })
                .expect("internal offsets are UTF-8 boundaries"),
        ),
        related: Vec::new(),
        message: message.into(),
        limit: None,
    })
}

/// Build a diagnostic that names no region: a refusal about the request or
/// the source's identity rather than about a byte range (FR-001-AC-12).
pub fn error_without_region(
    source: &Source,
    code: CompleteCode,
    cause: CompleteCause,
    phase: Phase,
    message: impl Into<String>,
) -> Box<CompleteDiagnostic> {
    Box::new(CompleteDiagnostic {
        phase,
        code,
        cause,
        source: source.identity().clone(),
        path: source.path().into(),
        region: None,
        related: Vec::new(),
        message: message.into(),
        limit: None,
    })
}

/// The one constructor for a complete-V1 syntax-ceiling refusal, at `span`:
/// `stage_limit_exceeded`/[`CompleteCause::StageLimit`] naming every
/// [`SyntaxLimit`] kind's catalog cause, and a message rendered from
/// `limit`.
pub fn resource_exhausted(
    source: &Source,
    phase: Phase,
    span: fsl_foundation::Span,
    limit: SyntaxLimit,
) -> Box<CompleteDiagnostic> {
    let mut diagnostic = error(
        source,
        CompleteCode::StageLimitExceeded,
        CompleteCause::StageLimit(limit.stage_kind()),
        phase,
        span.start,
        span.end,
        limit.to_string(),
    );
    diagnostic.limit = Some(limit);
    diagnostic
}

#[cfg(test)]
mod tests {
    use super::{resource_exhausted, CompleteCause, CompleteCode, HostCause};
    use fsl_foundation::diagnostic::LimitKind;
    use fsl_foundation::{Phase, Source, SourceIdentity, Span, SyntaxLimit};

    fn source() -> Source {
        Source::read(
            SourceIdentity::new("agent-ix", "test:diagnostic"),
            "diagnostic.native",
            b"x",
            fsl_foundation::source::MAX_SOURCE_BYTES,
        )
        .expect("test source")
    }

    /// Every `SyntaxLimit` kind reports `stage_limit_exceeded/<kind>-exceeded`;
    /// the token ceiling is
    /// `token-count-exceeded`.
    #[test]
    fn resource_exhausted_reports_the_kind_that_maps_to_the_catalog() {
        let source = source();
        let span = Span { start: 0, end: 1 };
        let cases = [
            (
                SyntaxLimit::Nodes { bound: 4 },
                CompleteCode::StageLimitExceeded,
                "node-count-exceeded",
            ),
            (
                SyntaxLimit::Steps { bound: 4 },
                CompleteCode::StageLimitExceeded,
                "work-budget-exceeded",
            ),
            (
                SyntaxLimit::SourceBytes { bound: 4 },
                CompleteCode::StageLimitExceeded,
                "input-bytes-exceeded",
            ),
            (
                SyntaxLimit::Tokens { bound: 4 },
                CompleteCode::StageLimitExceeded,
                "token-count-exceeded",
            ),
        ];
        for (limit, code, cause) in cases {
            let diagnostic = resource_exhausted(&source, Phase::Parse, span, limit);
            assert_eq!(diagnostic.code, code, "{limit:?}");
            assert_eq!(diagnostic.cause.as_str(), cause, "{limit:?}");
            assert!(diagnostic.cause.is_cause_of(diagnostic.code), "{limit:?}");
            assert_eq!(diagnostic.limit(), Some(limit));
        }
        assert!(matches!(
            resource_exhausted(
                &source,
                Phase::Parse,
                span,
                SyntaxLimit::Tokens { bound: 4 }
            )
            .cause,
            CompleteCause::StageLimit(LimitKind::TokenCount)
        ));
    }

    /// Every typed complete-source cause maps to a code admitted by the
    /// diagnostic catalogue; the parser's independent invalid-token causes
    /// remain distinct entries in this table.
    #[test]
    fn each_complete_cause_is_checked_against_its_catalogued_code() {
        let cases = [
            (CompleteCause::UnexpectedToken, CompleteCode::InvalidSyntax),
            (CompleteCause::UnexpectedEnd, CompleteCode::InvalidSyntax),
            (CompleteCause::InvalidToken, CompleteCode::InvalidSyntax),
            // TC-2153 exercises this cut marker when the retained list reaches
            // its bound; it remains an invalid-syntax diagnostic.
            (
                CompleteCause::DiagnosticListCut,
                CompleteCode::InvalidSyntax,
            ),
            (CompleteCause::InvalidEscape, CompleteCode::InvalidSyntax),
            (
                CompleteCause::DeclarationForm,
                CompleteCode::UnsupportedConstruct,
            ),
            (
                CompleteCause::UnsupportedSelection,
                CompleteCode::UnknownProfile,
            ),
            (
                CompleteCause::InsufficientNextCharge,
                CompleteCode::ResourceExhausted,
            ),
            (CompleteCause::MissingSelection, CompleteCode::MissingImport),
            (
                CompleteCause::AmbiguousName,
                CompleteCode::AmbiguousDeclaration,
            ),
            (
                CompleteCause::ConflictingAuthority,
                CompleteCode::AmbiguousDeclaration,
            ),
            (CompleteCause::DuplicateMember, CompleteCode::InvalidPackage),
            (CompleteCause::InvalidValue, CompleteCode::InvalidPackage),
            (CompleteCause::DefinitionCycle, CompleteCode::InvalidPackage),
            (
                CompleteCause::FeatureSetMismatch,
                CompleteCode::InvalidPackage,
            ),
            (
                CompleteCause::UnknownFeature,
                CompleteCode::UnknownRequiredFeature,
            ),
            (
                CompleteCause::UnsupportedFeature,
                CompleteCode::UnknownRequiredFeature,
            ),
            (
                CompleteCause::WrongModelSelection,
                CompleteCode::InvalidModelBinding,
            ),
            (
                CompleteCause::MalformedDeclaration,
                CompleteCode::InvalidModelBinding,
            ),
            (
                CompleteCause::MissingDeclaration,
                CompleteCode::MissingDeclaration,
            ),
            (
                CompleteCause::ConflictingBinding,
                CompleteCode::InvalidModelBinding,
            ),
            (CompleteCause::CallerCancelled, CompleteCode::Cancelled),
            (
                CompleteCause::CorrespondenceLoss,
                CompleteCode::InvalidProjectionCorrespondence,
            ),
            (
                CompleteCause::EstablishedInvariantBroken,
                CompleteCode::RuntimeInvariant,
            ),
            (
                CompleteCause::Host(HostCause::InvalidUtf8),
                CompleteCode::InvalidUtf8,
            ),
            (
                CompleteCause::StageLimit(LimitKind::TokenCount),
                CompleteCode::StageLimitExceeded,
            ),
        ];

        for (cause, code) in cases {
            assert!(cause.is_cause_of(code), "{cause:?} must map to {code}");
        }
    }
}
