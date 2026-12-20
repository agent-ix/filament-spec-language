// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-010: stable source-bound native diagnostics and standard error propagation.
//!
//! [`Locus`] is ADR-013 T-5's foundation diagnostic locus.
use crate::setting::Setting;
use crate::source::{LocatedSpan, Source, SourceIdentity, SourceReadCause, Span};
use alloc::{
    borrow::ToOwned, boxed::Box, collections::BTreeMap, format, string::String, string::ToString,
    vec::Vec,
};
use filament_semantic_value::identity_limits::IdentityLimits;

mod admission_path;
mod budget;
mod evaluation;
mod fault;
mod locus;
mod stage;
mod value_spelling;
mod warning;
pub use admission_path::AdmissionPath;
pub use budget::{BudgetDenial, BudgetOwner, DeniedCharge};
pub use evaluation::{DiagnosticEvaluation, DiagnosticFrameError, ProtocolFrame};
pub use fault::FaultEnvelope;
pub use locus::{InvalidJsonPointer, JsonPointer, Locus, UnresolvedLocus};
pub use stage::{
    LimitExceeded, LimitKind, RenderedLimit, RequestKind, StageFailure, StageWork, Staged, Stopped,
};
pub use warning::LoadBufferingWarning;

pub use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::catalog::{CatalogCoded, Category};
use ix_trace_rs::implements;

/// A `TransitionSystem::Key` or `TransitionId` was not encoded under
/// `filament-canonical`: it has no RFC 8785 encoding, or its canonical bytes
/// reached the caller's `identity.input_bytes` limit. These caller-provided
/// values are refused rather than treated as internal invariant failures.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum EncodingRefusal {
    /// No RFC 8785 encoding exists for the value: for example an integer
    /// outside the exact-double range, a non-finite float, a non-string map
    /// key, or events written out of order.
    #[error("no RFC 8785 encoding: {0}")]
    NoEncoding(String),
    /// The value's canonical bytes would exceed `identity.input_bytes`.
    #[error("{0}")]
    Limit(LimitExceeded),
    /// A heap reservation for the canonical bytes failed: this is
    /// `resource_exhausted`/`allocation-failed`, with no limit and no setting.
    #[error("resource_exhausted/allocation-failed: {requested} bytes")]
    Allocation {
        /// The size in bytes of the reservation that failed.
        requested: usize,
    },
}

impl EncodingRefusal {
    /// Convert an encoding error under `identity` into the caller's refusal.
    pub fn of(error: &filament_canonical::Error, identity: IdentityLimits) -> Self {
        match error {
            filament_canonical::Error::Limit(limit) => Self::Limit(LimitExceeded::new(
                Setting::IdentityInputBytes,
                identity.input_bytes,
                u128::from(limit.required),
            )),
            filament_canonical::Error::Allocation { requested } => Self::Allocation {
                requested: *requested,
            },
            other => Self::NoEncoding(other.to_string()),
        }
    }
}

/// Native processing phase; successful syntax does not imply later execution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Phase {
    /// Immutable source intake and byte integrity.
    Source,
    /// Token recognition and delimiter/budget checks.
    Lex,
    /// Declaration and expression parsing.
    Parse,
    /// Admitted language/edition/profile selection.
    Profile,
    /// Token-preserving formatting.
    Format,
    /// Extracted-body correspondence validation or mapping.
    SourceMap,
    /// Exact formal import and native declaration resolution.
    Link,
    /// Native contextual typing and guarded proof checking.
    Check,
    /// Model-aware runtime population and invocation validation.
    Validate,
    /// Independent execution of a checked clause over validated inputs.
    Evaluate,
}

impl Phase {
    /// Stable phase label used by the native CLI.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::Lex => "lex",
            Self::Parse => "parse",
            Self::Profile => "profile",
            Self::Format => "format",
            Self::SourceMap => "source_map",
            Self::Link => "link",
            Self::Check => "check",
            Self::Validate => "validate",
            Self::Evaluate => "evaluate",
        }
    }
}

/// Stable native code vocabulary; see docs/native-error-codes.md.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum Code {
    /// A selected local file could not be read.
    IoError,
    /// The closed command request is malformed.
    InvalidRequest,
    /// A supplied result violates the existing result contract (FR-990).
    InvalidResult,
    /// A command's selected identifier is invalid.
    InvalidIdentifier,
    /// A typed command result could not be serialized.
    OutputFailure,
    /// A real, admitted capability this build does not implement yet: a
    /// `filament.checked-package/v2` emission path (`fsl-package`'s `emit`) not
    /// yet built.
    UnsupportedProjection,
    /// Checked native correspondence could not be preserved in the projection.
    InvalidProjectionCorrespondence,
    /// Source-only export cannot use extracted Markdown.
    ExtractionRequiresRun,
    /// Selected package bytes conflict with extracted compilation.
    ExtractionPackageConflict,
    /// Extracted compilation did not select exactly one authored binding.
    ExtractionClauseCount,
    /// Pinned Quire rejected the local semantic context.
    InvalidQuireContext,
    /// Required source identity, revision or path is absent.
    InvalidSourceIdentity,
    /// Supplied correspondence or query does not match the selected sources.
    InvalidSourceMap,
    /// Input bytes are not valid UTF-8.
    InvalidUtf8,
    /// Source is malformed under the admitted grammar.
    InvalidSyntax,
    /// Recognized syntax is outside the admitted profile.
    UnsupportedConstruct,
    /// A native declaration or expression violates a fixed representability
    /// limit or required policy of the admitted profile, rather than naming
    /// a real capability outside it.
    UnrepresentableConstraint,
    /// Language label is not admitted.
    UnknownLanguage,
    /// Edition label is not admitted.
    UnknownEdition,
    /// Profile label is not admitted.
    UnknownProfile,
    /// Native package encoding, structure or reconstructed claims are invalid.
    InvalidPackage,
    /// Native artifact format selection is not implemented.
    UnknownWire,
    /// Native package requires an unknown or unavailable feature.
    UnknownRequiredFeature,
    /// A selected implementation budget prevented completion.
    ResourceExhausted,
    /// No supplied formal model matches a required package or alias.
    MissingImport,
    /// Selected dependency identity, revision or bytes differ from the artifact.
    StaleDependency,
    /// More than one formal candidate supplies the selected declaration.
    AmbiguousDeclaration,
    /// A required formal or lexical declaration is absent.
    MissingDeclaration,
    /// Two declarations that must be unique resolve to one identity (FR-302:
    /// two unit `operation-body` declarations resolving to one operation).
    ConflictingDeclaration,
    /// Import digest, context binding or clause identity is invalid.
    InvalidModelBinding,
    /// Native runtime artifact structure or selected runtime data is invalid.
    InvalidRuntimeInput,
    /// One selected source artifact identity is supplied with different bytes.
    IdentityContentConflict,
    /// An invocation result or value is unavailable in the requested access form.
    WrongSnapshot,
    /// Native types, nominal identities or operator constraints disagree.
    IllTyped,
    /// An actual IR proof could not establish potentially evaluated definedness.
    UndefinedExpression,
    /// A target is absent from a declared complete population.
    DanglingReference,
    /// A required finite population is unavailable or declared incomplete.
    IncompletePopulation,
    /// A required artifact, observation or State root is unavailable.
    UnavailableObservation,
    /// Recorded created/deleted identities disagree with complete populations.
    PopulationDeltaMismatch,
    /// An observed change lies outside the immutable model's effect frame.
    FrameViolation,
    /// The caller requested cancellation before the next work unit.
    Cancelled,
    /// Execution encountered a violated established typing or input invariant.
    RuntimeInvariant,
    /// FR-151 dispatch linking found no, or several undominated, applicable
    /// candidates for a closed subtype.
    AmbiguousDispatch,
    /// FR-153: a population document's `modelIdentity`, a lookup key's
    /// universe, or a population member's declared type names something
    /// outside the bound closed environment.
    ForeignReference,
    /// FR-153: a formed population selection's count is outside its declared
    /// `allInstances<T>(p)` bound.
    CardinalityOutOfBound,
    /// ADR-013 O-01/QC-5: a second selection of a domain-package identity
    /// already selected at a different (or the same) version.
    DuplicateSelection,
    /// FSpec FR-011: a snapshot repeats an object identity in one population.
    DuplicateObject,
    /// A stage-entry limit was reached (`stage_limit_exceeded`). The exhausted kind is a `SyntaxLimit`
    /// or [`LimitKind`] carried alongside, not part of this code.
    StageLimitExceeded,
    /// A document is not in its canonical form (FSpec FR-271): a domain
    /// package or observation document carries a number with no exact RFC
    /// 8785 spelling (FR-056, FR-106), or a checked-package/v2 wire's bytes
    /// are not RFC 8785 bytes.
    NoncanonicalWire,
    /// FSpec FR-271: valid complete-V1 meaning the selected producer does not
    /// implement (a driver asked for an AOT or JIT engine it has not built).
    /// Distinct from [`Self::UnsupportedConstruct`], a source form the
    /// selected profile prohibits. Category unsupported, exit 21.
    UnimplementedCapability,
    /// A built backend can translate the entry but the host denied a required resource.
    EnvironmentRefused,
    /// FSpec FR-405, FR-407: a random parameter, reward, workload or
    /// `probabilistic` claim that breaks the rule its cause names.
    InvalidProbabilisticModel,
    /// FSpec FR-415, FR-416: a timed model, clock binding or timed interval
    /// that breaks the rule its cause names.
    InvalidTimedModel,
    /// The replay facade exhausted its process-unique run-token space.
    RunTokenExhausted,
}

impl Code {
    /// Stable code spelling, independent of the diagnostic message.
    #[implements("FR-404-AC-11")]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::IoError => "io-error",
            Self::InvalidRequest => "invalid-request",
            Self::InvalidResult => "invalid_result",
            Self::InvalidIdentifier => "invalid-identifier",
            Self::OutputFailure => "output-failure",
            Self::UnsupportedProjection => "unsupported_projection",
            Self::InvalidProjectionCorrespondence => "invalid_projection_correspondence",
            Self::ExtractionRequiresRun => "extraction-requires-run",
            Self::ExtractionPackageConflict => "extraction-package-conflict",
            Self::ExtractionClauseCount => "extraction-clause-count",
            Self::InvalidQuireContext => "invalid-quire-context",
            Self::InvalidSourceIdentity => "invalid_source_identity",
            Self::InvalidSourceMap => "invalid_source_map",
            Self::InvalidUtf8 => "invalid_utf8",
            Self::InvalidSyntax => "invalid_syntax",
            Self::UnsupportedConstruct => "unsupported_construct",
            Self::UnrepresentableConstraint => "unrepresentable_constraint",
            Self::UnknownLanguage => "unknown_language",
            Self::UnknownEdition => "unknown_edition",
            Self::UnknownProfile => "unknown_profile",
            Self::InvalidPackage => "invalid_package",
            Self::UnknownWire => "unknown_wire",
            Self::UnknownRequiredFeature => "unknown_required_feature",
            Self::ResourceExhausted => "resource_exhausted",
            Self::MissingImport => "missing_import",
            Self::StaleDependency => "stale_dependency",
            Self::AmbiguousDeclaration => "ambiguous_declaration",
            Self::MissingDeclaration => "missing_declaration",
            Self::ConflictingDeclaration => "conflicting_declaration",
            Self::InvalidModelBinding => "invalid_model_binding",
            Self::InvalidRuntimeInput => "invalid_runtime_input",
            Self::IdentityContentConflict => "identity_content_conflict",
            Self::WrongSnapshot => "wrong_snapshot",
            Self::IllTyped => "ill_typed",
            Self::UndefinedExpression => "undefined_expression",
            Self::DanglingReference => "dangling_reference",
            Self::IncompletePopulation => "incomplete_population",
            Self::UnavailableObservation => "unavailable_observation",
            Self::PopulationDeltaMismatch => "population_delta_mismatch",
            Self::FrameViolation => "frame_violation",
            Self::Cancelled => "cancelled",
            Self::RuntimeInvariant => "runtime_invariant",
            Self::AmbiguousDispatch => "ambiguous_dispatch",
            Self::ForeignReference => "foreign_reference",
            Self::CardinalityOutOfBound => "cardinality_out_of_bound",
            Self::DuplicateSelection => "duplicate_selection",
            Self::DuplicateObject => "duplicate_object",
            Self::StageLimitExceeded => "stage_limit_exceeded",
            Self::NoncanonicalWire => "noncanonical_wire",
            Self::UnimplementedCapability => "unimplemented_capability",
            Self::EnvironmentRefused => "environment_refused",
            Self::InvalidProbabilisticModel => "invalid_probabilistic_model",
            Self::InvalidTimedModel => "invalid_timed_model",
            Self::RunTokenExhausted => "run-token-exhausted",
        }
    }

    /// Complete code vocabulary for enumeration and compatibility checks.
    #[implements("FR-404-AC-11")]
    pub fn all() -> &'static [Self] {
        &[
            Self::IoError,
            Self::InvalidRequest,
            Self::InvalidResult,
            Self::InvalidIdentifier,
            Self::OutputFailure,
            Self::UnsupportedProjection,
            Self::InvalidProjectionCorrespondence,
            Self::ExtractionRequiresRun,
            Self::ExtractionPackageConflict,
            Self::ExtractionClauseCount,
            Self::InvalidQuireContext,
            Self::InvalidSourceIdentity,
            Self::InvalidSourceMap,
            Self::InvalidUtf8,
            Self::InvalidSyntax,
            Self::UnsupportedConstruct,
            Self::UnrepresentableConstraint,
            Self::UnknownLanguage,
            Self::UnknownEdition,
            Self::UnknownProfile,
            Self::InvalidPackage,
            Self::UnknownWire,
            Self::UnknownRequiredFeature,
            Self::ResourceExhausted,
            Self::MissingImport,
            Self::StaleDependency,
            Self::AmbiguousDeclaration,
            Self::MissingDeclaration,
            Self::ConflictingDeclaration,
            Self::InvalidModelBinding,
            Self::InvalidRuntimeInput,
            Self::IdentityContentConflict,
            Self::WrongSnapshot,
            Self::IllTyped,
            Self::UndefinedExpression,
            Self::DanglingReference,
            Self::IncompletePopulation,
            Self::UnavailableObservation,
            Self::PopulationDeltaMismatch,
            Self::FrameViolation,
            Self::Cancelled,
            Self::RuntimeInvariant,
            Self::AmbiguousDispatch,
            Self::ForeignReference,
            Self::CardinalityOutOfBound,
            Self::DuplicateSelection,
            Self::DuplicateObject,
            Self::StageLimitExceeded,
            Self::NoncanonicalWire,
            Self::UnimplementedCapability,
            Self::EnvironmentRefused,
            Self::InvalidProbabilisticModel,
            Self::InvalidTimedModel,
            Self::RunTokenExhausted,
        ]
    }

    /// Resolve a known stable spelling; unknown codes remain explicit absence.
    pub fn from_code(value: &str) -> Option<Self> {
        Self::all()
            .iter()
            .copied()
            .find(|code| code.as_str() == value)
    }

    /// Whether this code records incomplete work rather than invalid input:
    /// a reached limit or budget, a cancellation, or an unavailable
    /// observation (ADR-029 CB-4's incomplete row, exit 22).
    pub fn is_incomplete(self) -> bool {
        matches!(
            self,
            Self::ResourceExhausted
                | Self::StageLimitExceeded
                | Self::Cancelled
                | Self::IncompletePopulation
                | Self::UnavailableObservation
        )
    }

    /// A valid request that this build or host cannot execute exits 21.
    #[implements("FR-286-AC-45")]
    pub fn is_unsupported(self) -> bool {
        matches!(
            self,
            Self::UnsupportedProjection
                | Self::UnsupportedConstruct
                | Self::UnknownRequiredFeature
                | Self::UnimplementedCapability
                | Self::EnvironmentRefused
        )
    }

    /// This code's ADR-013 O-16 category, on FSpec FR-301's single-code
    /// ladder: `runtime_invariant` (an internal fault, ADR-013 T-4) and
    /// `output-failure` are internal failures; then unsupported before incomplete before invalid
    /// or refused input. Exit codes come from a category
    /// ([`Category::exit_code`], FR-285), and this is the code-to-category
    /// map an exit derived from a `Code` uses. It is not [`category_of`],
    /// the refusal-record map, which gives `Refusal` for the unsupported
    /// and incomplete codes this ladder separates.
    pub fn category(self) -> Category {
        if matches!(self, Self::RuntimeInvariant | Self::OutputFailure) {
            Category::InternalFailure
        } else if self.is_unsupported() {
            Category::Unsupported
        } else if self.is_incomplete() {
            Category::Incomplete
        } else {
            Category::Refusal
        }
    }
}

impl core::fmt::Display for Code {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A failed native phase with original source coordinates; never a Boolean result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Diagnostic {
    /// Phase that observed the failure.
    pub phase: Phase,
    /// Stable machine-readable classification.
    pub code: Code,
    /// The caller's four source labels (FR-001), exactly as offered.
    pub source: SourceIdentity,
    /// Display path; not a portable artifact identity or an OS path round trip.
    pub path: String,
    /// Half-open original byte range with one-based line/scalar positions.
    pub span: LocatedSpan,
    /// Contextual human-readable explanation; code carries stable classification.
    pub message: String,
    /// Set only by [`resource_exhausted`], so it never disagrees with
    /// `code`; read through [`Diagnostic::limit`].
    limit: Option<SyntaxLimit>,
    /// Set only for an `invalid_source_identity` refusal: `BlankLabel`
    /// (which label) or `EmptyPath` (`filament.native.diagnostics/v1`,
    /// FR-001); read through [`Diagnostic::identity_cause`].
    identity_cause: Option<SourceReadCause>,
}

/// The syntax resource ceiling a `resource_exhausted` refusal names
/// (NFR-001: a refusal names the limit kind, the bound and the span). Both
/// S1 parsers and both lexers refuse through this one type, so a caller
/// distinguishes the ceilings by variant, never by message text.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SyntaxLimit {
    /// Token (complete-V1: retained CST leaf) ceiling:
    /// `stage_limit_exceeded`/`token-count-exceeded`.
    Tokens {
        /// Selected token ceiling.
        bound: usize,
    },
    /// Syntax-node ceiling.
    Nodes {
        /// Selected syntax-node ceiling.
        bound: usize,
    },
    /// Parser work budget, in interpreter steps.
    Work {
        /// Step budget: a fixed number of steps per significant token of
        /// the unit, plus one token's worth for the end of input.
        bound: usize,
    },
    /// Source or output byte ceiling.
    SourceBytes {
        /// Selected byte ceiling.
        bound: usize,
    },
}

impl core::fmt::Display for SyntaxLimit {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Tokens { bound } => write!(f, "token ceiling of {bound} tokens exhausted"),
            Self::Nodes { bound } => write!(f, "syntax node ceiling of {bound} nodes exhausted"),
            Self::Work { bound } => write!(f, "parser work budget of {bound} steps exhausted"),
            Self::SourceBytes { bound } => {
                write!(f, "source byte ceiling of {bound} bytes exhausted")
            }
        }
    }
}

impl SyntaxLimit {
    /// The T-4 [`LimitKind`] this ceiling names.
    pub const fn stage_kind(self) -> LimitKind {
        match self {
            Self::Tokens { .. } => LimitKind::TokenCount,
            Self::Nodes { .. } => LimitKind::NodeCount,
            Self::Work { .. } => LimitKind::WorkBudget,
            Self::SourceBytes { .. } => LimitKind::InputBytes,
        }
    }
}

/// The one constructor for a syntax-ceiling refusal, at `span`: code
/// `stage_limit_exceeded` for every [`SyntaxLimit`] kind, and a message rendered from `limit`.
pub fn resource_exhausted(
    source: &Source,
    phase: Phase,
    span: Span,
    limit: SyntaxLimit,
) -> Box<Diagnostic> {
    let mut diagnostic = error(
        source,
        Code::StageLimitExceeded,
        phase,
        span.start,
        span.end,
        limit.to_string(),
    );
    diagnostic.limit = Some(limit);
    diagnostic
}

// FR-010: thiserror infers `source` as an Error cause, but this public field
// carries source identity. Preserve the API and implement standard traits.
impl core::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for Diagnostic {}

impl Diagnostic {
    /// The resource ceiling a `resource_exhausted` refusal names; `None`
    /// for every other diagnostic.
    pub fn limit(&self) -> Option<SyntaxLimit> {
        self.limit
    }
    /// The `invalid_source_identity` cause (`BlankLabel` naming its label,
    /// or `EmptyPath`); `None` for every other diagnostic.
    pub fn identity_cause(&self) -> Option<SourceReadCause> {
        self.identity_cause
    }
    /// Whether incomplete work, rather than invalid input, caused this diagnostic.
    pub fn is_incomplete(&self) -> bool {
        self.code.is_incomplete()
    }
    /// Whether this diagnostic names a real, catalogued capability this
    /// build does not implement, rather than input that is itself invalid.
    pub fn is_unsupported(&self) -> bool {
        self.code.is_unsupported()
    }
}

/// Build a [`Diagnostic`] at a source region, locating `start..end` and
/// cloning the source's identity and path. `pub`: root-crate modules
/// (`command`, `formal_source`, `linking`) and the `fsl-source` crate are
/// real cross-crate call sites.
pub fn error(
    source: &Source,
    code: Code,
    phase: Phase,
    start: usize,
    end: usize,
    message: impl Into<String>,
) -> Box<Diagnostic> {
    Box::new(Diagnostic {
        code,
        phase,
        source: source.identity().clone(),
        path: source.path().into(),
        span: source
            .locate(Span { start, end })
            .expect("internal offsets are UTF-8 boundaries"),
        message: message.into(),
        limit: None,
        identity_cause: None,
    })
}

// ADR-011 §6.1: `source` (and `source_map`) precede `diagnostic` in layer F's
// module order, so neither may depend on `diagnostic`. These `impl Source`
// and `impl SourceMap` blocks live here, not in `source.rs`/`source_map.rs`,
// so that `source`/`source_map` construct only their own typed refusal
// (`SourceReadError`, `SourceMapError`) and `diagnostic` — the owner of the
// code vocabulary — maps that refusal onto a stable `Code`. Public callers
// see no difference: `Source::read`,
// `SourceMap::verify` and `SourceMap::map_span` keep their existing
// `Result<_, Box<Diagnostic>>` signatures.
impl crate::source::Source {
    /// Read original UTF-8 bytes without normalization, refusing more than
    /// `byte_limit` bytes. The caller's `byte_limit` is used as given.
    pub fn read(
        identity: SourceIdentity,
        path: impl Into<String>,
        bytes: &[u8],
        byte_limit: usize,
    ) -> Result<Self, Box<Diagnostic>> {
        Self::read_typed(identity, path, bytes, byte_limit)
            .map_err(|refusal| source_refusal(&refusal, bytes, byte_limit))
    }
}

/// The native-v1 rendering of an S0 refusal over the offered `bytes`. A
/// refusal with a region renders it over those bytes (FR-001). One with no
/// region renders byte 0, because this lane-private `Diagnostic` requires a
/// span: retained native-v1 debt (ADR-013 §6, FR-001 "Where an S0 refusal
/// is located"), not the canonical refusal's location.
/// Borrowing leaves the typed refusal available for its canonical projection.
/// The offered bytes are used only to render the native lane's coordinates.
pub fn source_refusal(
    refusal: &crate::source::SourceReadRefusal,
    bytes: &[u8],
    byte_limit: usize,
) -> Box<Diagnostic> {
    let code = match refusal.cause {
        SourceReadCause::BlankLabel { .. } | SourceReadCause::EmptyPath => {
            Code::InvalidSourceIdentity
        }
        SourceReadCause::ReferenceInvariant => Code::RuntimeInvariant,
        // The source's own byte ceiling is `SyntaxLimit::SourceBytes`,
        // one of the four kinds the catalog admits.
        SourceReadCause::ByteBudget => Code::StageLimitExceeded,
        SourceReadCause::InvalidUtf8 => Code::InvalidUtf8,
        SourceReadCause::Bom | SourceReadCause::Nul => Code::InvalidSyntax,
    };
    // L3: only a `ByteBudget` refusal names a `SyntaxLimit` --
    // every other cause's `limit` stays `None`.
    let limit = (refusal.cause == SourceReadCause::ByteBudget)
        .then_some(SyntaxLimit::SourceBytes { bound: byte_limit });
    let origin = crate::source::Position {
        byte: 0,
        line: 1,
        column: 1,
    };
    let span = refusal
        .error
        .region
        .as_ref()
        .and_then(|region| crate::source::render_offered(bytes, region))
        .unwrap_or(LocatedSpan {
            start: origin,
            end: origin,
        });
    Box::new(Diagnostic {
        phase: Phase::Source,
        code,
        source: refusal.error.source.clone(),
        path: refusal.error.path.clone(),
        span,
        message: refusal.error.message.clone(),
        limit,
        identity_cause: matches!(
            refusal.cause,
            SourceReadCause::BlankLabel { .. } | SourceReadCause::EmptyPath
        )
        .then_some(refusal.cause),
    })
}

impl crate::source_map::SourceMap {
    /// Validate a complete monotonic map against immutable exact source bytes.
    /// Both sources are loaded as text under their declared identities.
    pub fn verify(
        original: Source,
        body: Source,
        region: crate::source::Span,
        segments: Vec<crate::source_map::Segment>,
        layout: crate::source_map::Layout,
        segment_limit: usize,
    ) -> Result<Self, Box<Diagnostic>> {
        Self::verify_typed(original, body, region, segments, layout, segment_limit)
            .map_err(|error| Box::new(Diagnostic::from(*error)))
    }

    /// Map a span from the exact body source. Discontiguous regions stay separate;
    /// concatenating their original bytes reproduces the body region exactly.
    /// A zero-width boundary selects the following segment, except EOF uses the last end.
    pub fn map_span(
        &self,
        source: &Source,
        span: crate::source::Span,
    ) -> Result<Vec<LocatedSpan>, Box<Diagnostic>> {
        self.map_span_typed(source, span)
            .map_err(|error| Box::new(Diagnostic::from(*error)))
    }
}

impl From<crate::source_map::SourceMapError> for Diagnostic {
    fn from(error: crate::source_map::SourceMapError) -> Self {
        use crate::source_map::SourceMapErrorCause;
        let code = match error.cause {
            SourceMapErrorCause::SegmentBudget => Code::ResourceExhausted,
            SourceMapErrorCause::InvalidMap => Code::InvalidSourceMap,
        };
        Diagnostic {
            phase: Phase::SourceMap,
            code,
            source: error.source,
            path: error.path,
            span: error.span,
            message: error.message,
            limit: None,
            identity_cause: None,
        }
    }
}

// ADR-013 slice S-5 (agent-ix/filament-spec-language#213), part one of a split
// slice ("S-5a"; the owner's ruling on QSL-26, 2026-09-20). This is the start
// of this module's move to the ADR-011 §6.1 foundation `diagnostic` module
// (M-1: "codes, typed causes, locus"), which lands piecemeal across #213's
// slices. `Code`, `Phase` and `Diagnostic` above are the pre-existing
// native-v1 lane-private catalog (ADR-013 §6: "Box<Diagnostic> 45-variant
// Code"); they retain no canonical authority and gain no new consumer (R-09),
// and nothing below converts to or from them.
//
// S-5b adds T-4's `LimitKind`, `LimitExceeded`, `Staged` and
// `StageFailure` in `stage`, and O-17's `RefusalRecord` below, each naming
// its position by T-5's `Locus`. `stage_limit_exceeded` has one cause per
// `LimitKind`.

/// FR-259 B6: `filament-canonical` could not reserve memory for a read or an
/// encoding. Intake, observation digest admission and the library package
/// identity read each report this one outcome, carrying the size in bytes of
/// the reservation that failed (`requested`). Memory is not a configured
/// limit, so the outcome names no bound and no setting.
pub const ALLOCATION_FAILED: CatalogCode =
    CatalogCode::new("resource_exhausted", "allocation-failed");

/// FR-082-AC-11: the shared type registry could not represent or compute the
/// requested reservation size. The payload carries the original amount and
/// unit, distinct from a denied allocator request.
pub const RESERVATION_SIZE_OVERFLOW: CatalogCode =
    CatalogCode::new("resource_exhausted", "reservation-size-overflow");

/// Every code of the `filament.native.diagnostics/v1` "Required distinguishing
/// causes" table with its ADR-013 O-16 category, in the catalog's row order.
/// One row has no catalog row yet: `conflicting_declaration`, which FSpec
/// FR-151 requires but FSpec's native-diagnostics catalog (FR-271, FR-272)
/// does not list.
///
/// This is the refusal-record map: the category a code has when a refusal
/// record carries it (O-17: each cause type has a fixed category). Every
/// code is `Category::Refusal` except `runtime_invariant`, which is
/// `InternalFault`'s one code and category `internal failure` (T-4), and
/// `cancelled`, `stage_limit_exceeded` (a reached stage limit),
/// `incomplete_population` and `unavailable_observation`, which O-16's
/// `incomplete` row names (FR-106, ADR-012's admission table) and
/// [`Code::is_incomplete`] agrees with.
/// `resource_exhausted` is the caller work-budget code (the catalog's
/// `insufficient-next-charge`; a maximum fixed by the language is not a work budget). It
/// is a refusal here, when a refusal record carries it (ADR-013's read-only
/// ceiling row). When a denied charge stops a run instead, the outcome is
/// incomplete and still carries `resource_exhausted` (ADR-014 B-2; FR-101's
/// `Outcome::Stopped`), and that outcome's own category map says so rather
/// than reading this table. The `unsupported_*`
/// codes are refusals too: the catalog has no category column, and O-16's
/// evaluation column rules `unsupported` out of an evaluation outcome.
/// This table is only the category a refusal record reports (ADR-013
/// O-17). No exit code is derived from it: exits come from the O-16
/// category ([`Category::exit_code`]), which for a native code is
/// [`Code::category`]. That map separates the unsupported
/// codes (`unsupported_construct`, `unknown_required_feature`,
/// `unsupported_projection`) and the incomplete `resource_exhausted` that
/// this table files under `Refusal`.
const CATALOG_CATEGORIES: [(&str, Category); 54] = [
    ("invalid_syntax", Category::Refusal),
    ("invalid_evidence_attachment", Category::Refusal),
    ("unsupported_construct", Category::Refusal),
    ("unknown_language", Category::Refusal),
    ("unknown_edition", Category::Refusal),
    ("unknown_profile", Category::Refusal),
    ("unknown_wire", Category::Refusal),
    ("unknown_required_feature", Category::Refusal),
    ("missing_import", Category::Refusal),
    ("missing_declaration", Category::Refusal),
    ("conflicting_declaration", Category::Refusal),
    ("stale_dependency", Category::Refusal),
    ("ambiguous_declaration", Category::Refusal),
    ("invalid_package", Category::Refusal),
    ("invalid_model_binding", Category::Refusal),
    ("ill_typed", Category::Refusal),
    ("undefined_expression", Category::Refusal),
    ("ambiguous_dispatch", Category::Refusal),
    ("cardinality_out_of_bound", Category::Refusal),
    ("inexact_decimal", Category::Refusal),
    ("inexact_conversion", Category::Refusal),
    ("decimal_out_of_domain", Category::Refusal),
    ("division_out_of_domain", Category::Refusal),
    ("modulo_out_of_domain", Category::Refusal),
    ("text_length_out_of_domain", Category::Refusal),
    ("integer_out_of_domain", Category::Refusal),
    ("rational_out_of_domain", Category::Refusal),
    ("ieee_not_exact", Category::Refusal),
    ("ieee_nan_payload_not_representable", Category::Refusal),
    ("ieee_rational_out_of_domain", Category::Refusal),
    ("wrong_snapshot", Category::Refusal),
    ("invalid_runtime_input", Category::Refusal),
    ("invalid_model_transition", Category::Refusal),
    ("unavailable_observation", Category::Incomplete),
    ("incomplete_population", Category::Incomplete),
    ("foreign_reference", Category::Refusal),
    ("dangling_reference", Category::Refusal),
    ("population_delta_mismatch", Category::Refusal),
    ("frame_violation", Category::Refusal),
    ("resource_exhausted", Category::Refusal),
    ("cancelled", Category::Incomplete),
    ("duplicate_selection", Category::Refusal),
    ("duplicate_object", Category::Refusal),
    ("stage_limit_exceeded", Category::Incomplete),
    ("noncanonical_wire", Category::Refusal),
    ("invalid_probabilistic_model", Category::Refusal),
    ("unsupported_projection", Category::Refusal),
    ("invalid_capability", Category::Refusal),
    ("invalid_projection_correspondence", Category::Refusal),
    ("extraction-requires-run", Category::Refusal),
    ("extraction-package-conflict", Category::Refusal),
    ("extraction-clause-count", Category::Refusal),
    ("run-token-exhausted", Category::Refusal),
    ("runtime_invariant", Category::InternalFailure),
];

/// FR-090-AC-5: the category a refusal record carrying this catalog code
/// reports, read from the code alone (`CATALOG_CATEGORIES`, the ADR-013
/// O-17 refusal-record map). Never an exit code's source: exits come from
/// the O-16 category ([`Category::exit_code`]). `None` for a code the catalog does not define: an
/// unknown code has no category, and this map never guesses one.
pub fn category_of(code: &CatalogCode) -> Option<Category> {
    catalog_category(code.code())
}

/// FR-285: the category an exit derives from for a catalog code, one
/// category per code. It is [`category_of`] except that every code
/// [`Code::is_unsupported`] names (`unsupported_construct`,
/// `unsupported_projection`, `unknown_required_feature`,
/// `unimplemented_capability`, `environment_refused`), which the refusal-record map files under
/// `Refusal` or not at all, is `Unsupported` (exit 21), and that
/// `resource_exhausted`, which it also files under `Refusal`, is `Incomplete`
/// (exit 22): a reached limit or budget is incomplete under FR-285. Both are
/// as [`Code::category`] gives them. Use it wherever the category feeds an
/// exit; [`category_of`] stays the ADR-013 O-17 record map.
pub fn exit_category_of(code: &CatalogCode) -> Option<Category> {
    match Code::from_code(code.code()) {
        Some(known) if known.is_unsupported() => Some(Category::Unsupported),
        Some(Code::ResourceExhausted) => Some(Category::Incomplete),
        _ => category_of(code),
    }
}

/// The refusal-record category of the catalog code spelled `code`
/// ([`category_of`]); `None` for a spelling the catalog does not define.
#[implements("FR-404-AC-11")]
pub fn catalog_category(code: &str) -> Option<Category> {
    CATALOG_CATEGORIES
        .iter()
        .find(|(spelling, _)| *spelling == code)
        .map(|&(_, category)| category)
}

/// ADR-013 O-17: `cause` as a [`RefusalRecord`] raised at `locus`: its code,
/// its fields and category refusal. `None` when
/// [`CatalogCoded::catalog_fields`] is.
pub fn refusal_record(cause: &dyn CatalogCoded, locus: Option<Locus>) -> Option<RefusalRecord> {
    Some(RefusalRecord::new(
        cause.catalog_code(),
        cause.catalog_fields()?,
        locus,
    ))
}

/// FR-096-AC-8 and FR-497-AC-7: a kernel [`filament_exact::Refusal`] as O-17's
/// [`RefusalRecord`] raised at `locus`, for each kernel cause the key table
/// gives a code and fields. The code and cause are the
/// refusal's own [`filament_exact::Refusal::code`]/[`cause`](filament_exact::Refusal::cause);
/// the fields are read from the variant, never from a message: each domain
/// or width is spelled exactly as the catalog spells it (FR-096 "A kernel
/// value refusal carries what its record renders"), and
/// `CardinalityOutOfBound`/`ForeignReference` keep their own fields.
///
/// `None` for `CheckedInvariant`: it is an [`filament_semantic_value::catalog::InternalFault`], never a
/// refusal record (a record is always category refusal).
#[deny(clippy::wildcard_enum_match_arm)]
pub fn kernel_refusal_record(
    refusal: &filament_exact::Refusal,
    locus: Option<Locus>,
    spelling: &Spelling<'_>,
) -> Result<Option<RefusalRecord>, filament_exact::Stop> {
    use filament_exact::{CollectionKind, InexactTarget, Refusal};
    let (Some(code), Some(cause)) = (refusal.code(), refusal.cause()) else {
        return Ok(None);
    };
    let code = CatalogCode::new(code, cause);
    let fields = match refusal {
        Refusal::CardinalityOutOfBound {
            kind, bound, count, ..
        } => {
            let collection = match kind {
                CollectionKind::Sequence => "sequence",
                CollectionKind::Set => "set",
                CollectionKind::Bag => "bag",
                CollectionKind::OrderedSet => "ordered-set",
            };
            BTreeMap::from([
                ("collection", collection.to_owned()),
                (
                    "bound",
                    format!("[{}, {}]", bound.minimum(), bound.maximum()),
                ),
                ("count", count.to_string()),
            ])
        }
        Refusal::ForeignReference { required, supplied } => BTreeMap::from([
            ("required", spelling.key(required.root_type())?),
            ("supplied", spelling.key(supplied.root_type())?),
        ]),
        Refusal::InexactDecimal { target } | Refusal::InexactConversion { target } => {
            BTreeMap::from([(
                "expected",
                match target {
                    InexactTarget::Decimal(decimal) => spell_decimal(decimal, spelling)?,
                    InexactTarget::Integer(interval) => spell_int(interval, spelling)?,
                },
            )])
        }
        Refusal::DecimalOutOfDomain { target } => {
            BTreeMap::from([("expected", spell_decimal(target, spelling)?)])
        }
        Refusal::DivisionOutOfDomain { domain, .. } | Refusal::ModuloOutOfDomain { domain } => {
            BTreeMap::from([("expected", spell_int(domain, spelling)?)])
        }
        Refusal::IntegerOutOfDomain { target } => {
            BTreeMap::from([("expected", spell_int(target, spelling)?)])
        }
        Refusal::TextLengthOutOfDomain { target } => BTreeMap::from([(
            "expected",
            format!(
                "Text[{}, {}; {}]",
                target.min(),
                target.max(),
                target.profile().as_str()
            ),
        )]),
        Refusal::RationalOutOfDomain { target } | Refusal::IeeeRationalOutOfDomain { target } => {
            BTreeMap::from([("expected", spell_rational(target, spelling)?)])
        }
        Refusal::BoundedQuantityOutOfDomain { target } => BTreeMap::from([(
            "expected",
            format!(
                "Quantity<{}>[{}, {}]",
                unit_spelling(target.unit(), spelling)?,
                spelling.rational(target.min())?,
                spelling.rational(target.max())?
            ),
        )]),
        Refusal::IeeeNotExact { target, would_be } => BTreeMap::from([
            ("expected", target.as_str().to_owned()),
            (
                "flags",
                would_be
                    .iter()
                    .map(filament_exact::IeeeFlag::as_str)
                    .collect::<Vec<_>>()
                    .join(","),
            ),
        ]),
        Refusal::IeeeNanPayloadNotRepresentable { target, source } => BTreeMap::from([
            ("expected", target.as_str().to_owned()),
            ("actual", source.as_str().to_owned()),
        ]),
        Refusal::CheckedInvariant { .. } => return Ok(None),
    };
    Ok(Some(RefusalRecord::new(code, fields, locus)))
}

/// The bounds and storage owner under which a spelling is rendered. Every
/// integer, rational and node key is written through the kernel's bounded
/// render entries, so a spelling of a huge value stops at the caller's bound.
#[derive(Clone, Copy)]
pub struct Spelling<'a> {
    bounds: &'a filament_exact::Bounds,
    storage: &'a filament_exact::StorageBudget,
}

impl<'a> Spelling<'a> {
    /// Render under `bounds`, reserving output in `storage`.
    pub fn new(
        bounds: &'a filament_exact::Bounds,
        storage: &'a filament_exact::StorageBudget,
    ) -> Self {
        Self { bounds, storage }
    }

    /// The canonical decimal spelling of `value`.
    ///
    /// # Errors
    /// The kernel stop when the value or its spelling exceeds a bound.
    pub fn integer(&self, value: &filament_exact::Integer) -> Result<String, filament_exact::Stop> {
        Ok(value
            .to_decimal_text(self.bounds, self.storage)?
            .as_str()
            .to_owned())
    }

    /// `numerator/denominator` in lowest terms.
    ///
    /// # Errors
    /// The kernel stop when a part or its spelling exceeds a bound.
    pub fn rational(
        &self,
        value: &filament_exact::Rational,
    ) -> Result<String, filament_exact::Stop> {
        Ok(format!(
            "{}/{}",
            self.integer(value.numerator())?,
            self.integer(value.denominator())?
        ))
    }

    /// The canonical structural spelling of `key`.
    ///
    /// # Errors
    /// The kernel stop when the key or its spelling exceeds a bound.
    pub fn key(&self, key: &filament_exact::NodeKey) -> Result<String, filament_exact::Stop> {
        Ok(key
            .to_identity_text(self.bounds, self.storage)?
            .as_str()
            .to_owned())
    }
}

/// A structural spelling of a unit: the declared node's full key, or the
/// ordered compound terms as `key^exponent` factors joined by `*`.
/// An empty compound unit has an empty spelling.
///
/// # Errors
/// The kernel stop when a key or exponent exceeds a bound.
pub fn unit_spelling(
    unit: &filament_exact::UnitId,
    spelling: &Spelling<'_>,
) -> Result<String, filament_exact::Stop> {
    match unit {
        filament_exact::UnitId::Declared(key) => spelling.key(key),
        filament_exact::UnitId::Compound(terms) => {
            let mut factors = Vec::with_capacity(terms.len());
            for (key, exponent) in terms.iter() {
                factors.push(format!(
                    "{}^{}",
                    spelling.key(key)?,
                    spelling.integer(exponent)?
                ));
            }
            Ok(factors.join("*"))
        }
    }
}

/// `Int[lo, hi]`, each bound as FSpec FR-038 writes an integer.
///
/// # Errors
/// The kernel stop when a bound exceeds the spelling's limits.
pub fn spell_int(
    interval: &filament_exact::IntegerInterval,
    spelling: &Spelling<'_>,
) -> Result<String, filament_exact::Stop> {
    Ok(format!(
        "Int[{}, {}]",
        spelling.integer(interval.lower())?,
        spelling.integer(interval.upper())?
    ))
}

/// `Decimal[lo, hi; smin, smax]`; no rounding mode is written.
///
/// # Errors
/// The kernel stop when a bound exceeds the spelling's limits.
pub fn spell_decimal(
    decimal: &filament_exact::DecimalType,
    spelling: &Spelling<'_>,
) -> Result<String, filament_exact::Stop> {
    Ok(format!(
        "Decimal[{}, {}; {}, {}]",
        spelling.integer(decimal.lower())?,
        spelling.integer(decimal.upper())?,
        decimal.min_scale(),
        decimal.max_scale()
    ))
}

/// `Rational[lo, hi; dmin, dmax]`.
///
/// # Errors
/// The kernel stop when a bound exceeds the spelling's limits.
pub fn spell_rational(
    domain: &filament_exact::RationalDomain,
    spelling: &Spelling<'_>,
) -> Result<String, filament_exact::Stop> {
    let (numerator, denominator) = (domain.numerator(), domain.denominator());
    Ok(format!(
        "Rational[{}, {}; {}, {}]",
        spelling.integer(numerator.lower())?,
        spelling.integer(numerator.upper())?,
        spelling.integer(denominator.lower())?,
        spelling.integer(denominator.upper())?
    ))
}

/// ADR-013 O-17 (FR-096): a refusal as a consumer outside its producer
/// reads it -- the catalog code, the O-16 category (always
/// [`Category::Refusal`]), the T-5 [`Locus`] where the refusal was raised,
/// and the structured fields the catalog row requires for that code, other
/// than a location (a location is the locus). The producer reads the fields
/// from its typed cause, never from a message.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RefusalRecord {
    code: CatalogCode,
    locus: Option<Locus>,
    fields: BTreeMap<&'static str, String>,
}

impl RefusalRecord {
    /// A refusal with catalog code `code` and catalog fields `fields`,
    /// raised at `locus` (`None` where no producer can know a position,
    /// FR-096).
    pub fn new(
        code: CatalogCode,
        fields: BTreeMap<&'static str, String>,
        locus: Option<Locus>,
    ) -> Self {
        Self {
            code,
            locus,
            fields,
        }
    }

    /// The cause's catalog code.
    pub fn code(&self) -> CatalogCode {
        self.code
    }

    /// Always [`Category::Refusal`] (ADR-013 O-17: a `CatalogCoded` cause's
    /// category is fixed).
    pub fn category(&self) -> Category {
        Category::Refusal
    }

    /// Where the refusal was raised, when known.
    pub fn locus(&self) -> Option<&Locus> {
        self.locus.as_ref()
    }

    /// The cause's catalog fields, keyed by the catalog's payload names.
    pub fn fields(&self) -> &BTreeMap<&'static str, String> {
        &self.fields
    }
}

#[cfg(test)]
mod foundation_tests {
    use alloc::{string::ToString, vec, vec::Vec};

    use super::{
        category_of, exit_category_of, resource_exhausted, Code, Phase, Source, SourceIdentity,
        Span, SyntaxLimit, CATALOG_CATEGORIES,
    };
    use filament_semantic_value::catalog::{CatalogCode, Category, InternalFault};
    use ix_trace_rs::trace;

    /// FR-285-AC-1 (TC-769 step 1): each of the ten table rows maps to its
    /// code, with undefined folding to 10 beside violation, an inconclusive
    /// proof or `analyze` item at 22 and a supplied-trace clause pending at
    /// the trace's end at 0.
    #[trace("TC-769", "FR-285-AC-1")]
    #[test]
    fn tc_769_exit_function_maps_every_table_row() {
        let rows = [
            Category::Success.exit_code(),
            Category::Violation.exit_code(),
            Category::Undefined.exit_code(),
            Category::Refusal.exit_code(),
            Category::Unsupported.exit_code(),
            Category::Incomplete.exit_code(),
            Category::Pending.exit_code(),
            Category::Indeterminate.exit_code(),
            Category::Inconclusive.exit_code(),
            Category::InternalFailure.exit_code(),
        ];
        assert_eq!(rows, [0, 10, 10, 20, 21, 22, 0, 11, 22, 30]);
        for category in Category::ALL {
            assert_eq!(
                category.trace_exit_code(),
                category.exit_code(),
                "{category}"
            );
        }
    }

    /// FR-285-AC-2 (TC-769 step 2): a multi-item outcome exits with the most
    /// severe item code under the order 30, 20, 21, 22, 10, 0, in any item
    /// order.
    #[trace("TC-769", "FR-285-AC-2")]
    #[test]
    fn tc_769_multi_item_outcomes_exit_with_the_most_severe_code() {
        let cases: [(&[u8], u8); 6] = [
            (&[10, 22], 22),
            (&[0, 30, 20], 30),
            (&[21, 22], 21),
            (&[20, 21], 20),
            (&[0, 10], 10),
            (&[0], 0),
        ];
        for (codes, expected) in cases {
            assert_eq!(
                Category::most_severe(codes.iter().copied()),
                Some(expected),
                "{codes:?}"
            );
            assert_eq!(
                Category::most_severe(codes.iter().rev().copied()),
                Some(expected),
                "{codes:?} reversed"
            );
        }
        assert_eq!(Category::most_severe(core::iter::empty()), None);
    }

    /// `Code::from_code` is the typed reverse lookup of `Code::as_str`,
    /// round-tripping every code, and `None` for an unrecognized spelling.
    #[test]
    fn from_code_round_trips_every_code_and_refuses_an_unknown_one() {
        for code in Code::all() {
            assert_eq!(Code::from_code(code.as_str()), Some(*code));
        }
        assert_eq!(Code::from_code("not_a_real_code"), None);
    }

    /// FR-001-AC-11: the native `Diagnostic` of `Source::read` carries
    /// `blank-label` with its label, or `empty-path`, on
    /// `invalid_source_identity`.
    #[ix_trace_rs::trace("TC-424", "FR-001-AC-11")]
    #[test]
    fn the_native_diagnostic_carries_the_identity_cause() {
        use crate::source::{SourceLabel, SourceReadCause};
        let read = |identity, path| {
            *Source::read(identity, path, b"x", crate::source::MAX_SOURCE_BYTES)
                .expect_err("refused")
        };
        let blank = read(SourceIdentity::new("a", " "), "");
        let empty = read(SourceIdentity::new("a", "u"), "");
        assert_eq!(
            blank.identity_cause(),
            Some(SourceReadCause::BlankLabel {
                label: SourceLabel::Identity
            })
        );
        assert_eq!(empty.identity_cause(), Some(SourceReadCause::EmptyPath));
        assert!(matches!(
            (blank.code, empty.code),
            (Code::InvalidSourceIdentity, Code::InvalidSourceIdentity)
        ));
    }

    fn source() -> Source {
        Source::read(
            SourceIdentity::new("agent-ix", "test:diagnostic"),
            "diagnostic.native",
            b"x",
            crate::source::MAX_SOURCE_BYTES,
        )
        .expect("test source")
    }

    /// Every `SyntaxLimit` kind reports `Code::StageLimitExceeded`, and
    /// names its catalog `LimitKind`: the token
    /// ceiling is `token-count-exceeded`. The native-v1 `Diagnostic` has no
    /// typed cause field, so the kind is named in the rendered message.
    #[test]
    fn resource_exhausted_reports_the_kind_that_maps_to_the_catalog() {
        let source = source();
        let span = Span { start: 0, end: 1 };
        let cases = [
            (SyntaxLimit::Nodes { bound: 4 }, Code::StageLimitExceeded),
            (SyntaxLimit::Work { bound: 4 }, Code::StageLimitExceeded),
            (
                SyntaxLimit::SourceBytes { bound: 4 },
                Code::StageLimitExceeded,
            ),
            (SyntaxLimit::Tokens { bound: 4 }, Code::StageLimitExceeded),
        ];
        for (limit, code) in cases {
            let diagnostic = resource_exhausted(&source, Phase::Parse, span, limit);
            assert_eq!(diagnostic.code, code, "{limit:?}");
            assert_eq!(diagnostic.limit(), Some(limit));
        }
        assert_eq!(
            SyntaxLimit::Tokens { bound: 4 }
                .stage_kind()
                .catalog_cause(),
            "token-count-exceeded"
        );
    }

    /// FR-285-AC-1: the exit category of each unsupported code is
    /// `Unsupported` (exit 21), `Code::category`'s answer, though the record
    /// map files them under `Refusal`; every other code keeps its record
    /// category and an unknown code has none.
    #[trace("TC-769", "FR-285-AC-1")]
    #[test]
    fn exit_category_of_files_the_unsupported_codes_as_unsupported() {
        for code in [
            "unsupported_construct",
            "unsupported_projection",
            "unknown_required_feature",
            "unimplemented_capability",
        ] {
            let catalog = CatalogCode::new(code, "x");
            assert_ne!(category_of(&catalog), Some(Category::Unsupported), "{code}");
            assert_eq!(exit_category_of(&catalog), Some(Category::Unsupported));
            assert_eq!(Category::Unsupported.exit_code(), 21);
        }
        let ill_typed = CatalogCode::new("ill_typed", "x");
        assert_eq!(exit_category_of(&ill_typed), Some(Category::Refusal));
        let cancelled = CatalogCode::new("cancelled", "x");
        assert_eq!(exit_category_of(&cancelled), Some(Category::Incomplete));
        let exhausted = CatalogCode::new("resource_exhausted", "insufficient-next-charge");
        assert_eq!(category_of(&exhausted), Some(Category::Refusal));
        assert_eq!(exit_category_of(&exhausted), Some(Category::Incomplete));
        assert_eq!(
            exit_category_of(&CatalogCode::new("not_a_catalog_code", "x")),
            None
        );
    }

    /// FR-090-AC-5's map: one row per catalog code, the internal-fault code
    /// is `internal failure`, and an unknown code has no category.
    #[test]
    fn category_of_reads_the_code_and_refuses_an_unknown_one() {
        let mut spellings: Vec<&str> = CATALOG_CATEGORIES.iter().map(|(code, _)| *code).collect();
        spellings.sort_unstable();
        spellings.dedup();
        assert_eq!(spellings.len(), CATALOG_CATEGORIES.len());
        assert_eq!(
            category_of(&InternalFault::new("S6a", "x").catalog_code()),
            Some(Category::InternalFailure)
        );
        assert_eq!(
            category_of(&CatalogCode::new("wrong_snapshot", "wrong-anchor")),
            Some(Category::Refusal)
        );
        for code in [
            "cancelled",
            "stage_limit_exceeded",
            "incomplete_population",
            "unavailable_observation",
        ] {
            assert_eq!(
                category_of(&CatalogCode::new(code, "x")),
                Some(Category::Incomplete),
                "{code}"
            );
            assert!(Code::from_code(code).unwrap().is_incomplete(), "{code}");
        }
        assert_eq!(
            category_of(&CatalogCode::new("not_a_catalog_code", "x")),
            None
        );
    }

    #[test]
    fn category_has_exactly_the_adr_013_o16_ten_values() {
        let spellings: Vec<&str> = Category::ALL
            .iter()
            .map(|category| category.as_str())
            .collect();
        assert_eq!(
            spellings,
            vec![
                "success",
                "violation",
                "undefined",
                "refusal",
                "unsupported",
                "incomplete",
                "pending",
                "indeterminate",
                "inconclusive",
                "internal-failure",
            ]
        );
        // Every match over `Category` in this crate must be exhaustive; an
        // eleventh variant added here without a corresponding compile error
        // elsewhere would mean some consumer grew a `_` arm.
        for category in Category::ALL {
            match category {
                Category::Success
                | Category::Violation
                | Category::Undefined
                | Category::Refusal
                | Category::Unsupported
                | Category::Incomplete
                | Category::Pending
                | Category::Indeterminate
                | Category::Inconclusive
                | Category::InternalFailure => {}
            }
        }
    }

    #[test]
    fn catalog_code_display_is_code_slash_cause() {
        let code = CatalogCode::new("runtime_invariant", "established-invariant-broken");
        assert_eq!(code.code(), "runtime_invariant");
        assert_eq!(code.cause(), "established-invariant-broken");
        assert_eq!(
            code.to_string(),
            "runtime_invariant/established-invariant-broken"
        );
    }

    #[test]
    fn internal_fault_never_reports_a_refusal_code_or_category() {
        let fault = InternalFault::new("S3", "checked-node-not-in-model-correspondence");
        assert_eq!(fault.stage(), "S3");
        assert_eq!(
            fault.invariant(),
            "checked-node-not-in-model-correspondence"
        );
        assert_eq!(
            fault.catalog_code(),
            CatalogCode::new("runtime_invariant", "established-invariant-broken")
        );
        assert_eq!(fault.category(), Category::InternalFailure);
    }
    #[test]
    #[ix_trace_rs::trace("FR-404-AC-11", "FR-990-AC-17")]
    fn invalid_result_is_represented_with_its_existing_catalog_spelling() {
        assert_eq!(Code::from_code("invalid_result"), Some(Code::InvalidResult));
        assert_eq!(Code::InvalidResult.as_str(), "invalid_result");
        assert_eq!(Code::InvalidResult.category(), Category::Refusal);
        assert_eq!(
            Code::all()
                .iter()
                .filter(|code| **code == Code::InvalidResult)
                .count(),
            1
        );
    }
}
