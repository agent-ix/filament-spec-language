// SPDX-License-Identifier: AGPL-3.0-or-later
//! Revision-bound formatter and editor snapshot over the lossless CST.
use fsl_foundation::{
    budget::OutputAdmissionFailure, source::provenance::SourceRegion, Phase, Source,
    SourceIdentity, Span,
};
use ix_trace_rs::implements;
use std::sync::Arc;

mod authoring;
mod checking;

use authoring::{CompilerInputs, Snapshot};
use fsl_replay::spine::PreparedPositionInputs;
pub use fsl_semantics::check::{
    AuthoringDeclarationIdentity, CheckedCompletion, CompletionAnswer, HyperBindingSlot, PositionProfile,
    ResolvedDeclarationType,
};

/// Owner-issued identity of one immutable authoring snapshot.
#[derive(Clone)]
pub struct DocumentRevision {
    owner: Arc<()>,
    snapshot: Arc<()>,
}

impl PartialEq for DocumentRevision {
    #[implements("FSpec-FR-303-AC-3")]
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.owner, &other.owner) && Arc::ptr_eq(&self.snapshot, &other.snapshot)
    }
}
impl Eq for DocumentRevision {}

impl std::fmt::Debug for DocumentRevision {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("DocumentRevision(..)")
    }
}

/// The current immutable snapshot and its sole mutation authority.
pub struct AuthoringDocument {
    parser: Arc<super::CompleteParser>,
    current: Arc<Snapshot>,
}

/// Retained immutable source and explicit compiler inputs for one request.
pub struct DocumentRequest {
    parser: Arc<super::CompleteParser>,
    snapshot: Arc<Snapshot>,
    binding: DocumentBinding,
    inputs: CompilerInputs,
    admission: Option<Box<CompleteDiagnostic>>,
}

/// A processing answer whose origin and payload cannot be rebound by a host.
#[derive(Debug)]
#[must_use]
pub struct DocumentAnswer<T> {
    binding: DocumentBinding,
    outcome: Result<T, DocumentFailure>,
}

/// The owner's receipt decision; stale results expose no applicable payload.
#[derive(Debug)]
#[must_use]
pub enum DocumentResult<T> {
    /// The answer belongs to the owner's current immutable snapshot.
    Current {
        /// Full source/revision/profile tuple requested by the caller.
        requested: DocumentBinding,
        /// The original processing result, including typed failures.
        outcome: Result<T, DocumentFailure>,
    },
    /// The owner has moved on, or the answer belongs to another owner.
    Stale {
        /// Full source/revision/profile tuple of the obsolete request.
        requested: DocumentBinding,
        /// The revision against which a new request can be made.
        current: DocumentRevision,
    },
}

/// An original source or compiler failure, retaining its owning coordinates.
#[derive(Debug)]
pub enum DocumentFailure {
    /// Original lossless-source, profile, edit or formatter diagnostic.
    Cst(Box<CompleteDiagnostic>),
    /// Original compiler stage failure, with every retained payload intact.
    Compiler(Box<fsl_replay::spine::FrontEndFailure>),
    /// The original stage failure already retained by the prepared input.
    PositionPreparation(Arc<fsl_replay::spine::FrontEndFailure>),
    /// A failure in the candidate's source, never relabelled as original offsets.
    FormatCandidate {
        /// Exact formatted source whose coordinates the failure names.
        source: Source,
        /// The original source/compiler failure in that candidate.
        refusal: Box<DocumentFailure>,
    },
    /// A position outside the retained UTF-8 coordinate space.
    InvalidPosition {
        /// The offered zero-based byte offset.
        byte_offset: usize,
    },
    /// The checker has no admitted semantic view at this position.
    NoCheckedView {
        /// Any existing source diagnostics for the requested snapshot.
        diagnostics: Vec<CompleteDiagnostic>,
    },
    /// Several distinct admitted profile contexts can supply this position.
    AmbiguousPositionProfiles {
        /// All actual candidates in stable order.
        candidates: Vec<PositionProfile>,
    },
    /// The request reached its projected node limit.
    OutputLimit {
        /// The original projected node denial.
        cause: OutputAdmissionFailure,
        /// The query point in the exact requested source.
        region: SourceRegion,
    },
    /// Semantic authoring stopped while checking or projecting the answer.
    AuthoringStopped {
        /// The original bounded operation failure.
        stop: Box<filament_exact::Stop>,
        /// The query point in the exact requested source.
        region: SourceRegion,
    },
}

use super::SourceEdit;
use fsl_cst::{
    CompleteCause, CompleteCode, CompleteDiagnostic, HostCause, ParsedSource, Production,
    SyntaxLimits, TokenClass,
};
use fsl_foundation::selection::ProfileCatalog;

/// Exact document/profile tuple carried by every editor request and response.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DocumentBinding {
    /// The document's two source labels (FR-001), exactly as admitted.
    pub source: SourceIdentity,
    /// Opaque identity of the immutable snapshot this tuple names.
    pub revision: DocumentRevision,
    /// The selected formatting/language profile identity.
    pub profile: String,
}

/// One deterministic source-outline symbol.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DocumentSymbol {
    /// Grammar production that owns the source region.
    pub production: Production,
    /// Exact half-open source region.
    pub span: Span,
}

/// A position in the exact source of an owner-issued authoring request.
pub struct DocumentPositionRequest {
    snapshot: Arc<Snapshot>,
    inputs: Arc<PreparedPositionInputs>,
    byte_offset: usize,
    admission: Option<Box<CompleteDiagnostic>>,
}

/// A position answer sealed to its originating immutable source revision.
#[derive(Debug)]
#[must_use]
pub struct PositionAnswer<T> {
    binding: PositionBinding,
    outcome: Result<T, DocumentFailure>,
}

/// The immutable source and checker context carried by a position receipt.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PositionBinding {
    /// The exact requesting document identity.
    pub source: SourceIdentity,
    /// The private identity of the snapshot requested.
    pub revision: DocumentRevision,
    /// The checker-selected context, when the position supplies one.
    pub profile: Option<PositionProfile>,
}

/// The owner's publication decision for a checked position answer.
#[derive(Debug)]
#[must_use]
pub enum PositionResult<T> {
    /// The answer belongs to the current snapshot.
    Current {
        /// The retained source, revision and context.
        requested: PositionBinding,
        /// The original success or typed failure.
        outcome: Result<T, DocumentFailure>,
    },
    /// The answer belongs to an obsolete snapshot or a different owner.
    Stale {
        /// The retained source, revision and context of the old answer.
        requested: PositionBinding,
        /// The owner's current immutable revision.
        current: DocumentRevision,
    },
}

/// The checker's binding at the requested position.
#[derive(Debug)]
pub enum NavigationAnswer {
    /// The checked source position has no binding.
    Unbound,
    /// The declaration and its authored uses in the requested document.
    Bound {
        /// The exact identity reached by the checker.
        declaration: AuthoringDeclarationIdentity,
        /// The original declaration token in its own source.
        definition: CheckedSourceSpan,
        /// Reference tokens ordered by position in the requested source.
        references: Vec<CheckedSourceSpan>,
    },
}

/// A checked byte range under the exact source that owns those coordinates.
#[derive(Debug)]
pub struct CheckedSourceSpan {
    /// The admitted source snapshot, including a library's own source for an import.
    pub source: Source,
    /// The original half-open UTF-8 byte range.
    pub span: Span,
}

/// Versioned diagnostics and symbols returned by the shared parser service.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DocumentSnapshot {
    /// Request tuple this result answers.
    pub binding: DocumentBinding,
    /// Diagnostics in stable primary-span/code/related-span/message order.
    pub diagnostics: Vec<CompleteDiagnostic>,
    /// Document symbols in source order.
    pub symbols: Vec<DocumentSymbol>,
}

/// Deterministic, non-overlapping formatting edits for an exact revision.
#[derive(Debug)]
#[must_use]
pub struct FormatResponse {
    /// Request tuple this result answers.
    binding: DocumentBinding,
    /// At most one whole-document edit; empty means already formatted.
    edits: Vec<SourceEdit>,
    /// Exact token correspondence from the original to formatted revision.
    correspondence: Vec<FormatCorrespondence>,
    candidate: Source,
    catalog: ProfileCatalog,
    limits: SyntaxLimits,
}

/// One exact non-whitespace token correspondence produced by formatting.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FormatCorrespondence {
    /// Token range in the original revision.
    pub original: Span,
    /// Same exact token spelling in the formatted candidate.
    pub formatted: Span,
}

/// Produce diagnostics and outline symbols through the same parsed artifact used
/// by full and incremental requests.
#[implements("FSpec-FR-303-AC-2", "FSpec-FR-303-AC-3")]
pub fn analyze_document(request: &DocumentRequest) -> DocumentAnswer<DocumentSnapshot> {
    DocumentAnswer {
        binding: request.binding.clone(),
        outcome: authoring::analyze(request),
    }
}

/// Resolve the retained position through the ordinary checker.
#[implements("FSpec-FR-303-AC-4")]
pub fn navigate_document(request: &DocumentPositionRequest) -> PositionAnswer<NavigationAnswer> {
    position_answer(request, checking::navigate)
}

/// Complete the retained position from its checker-admitted scope.
#[implements("FSpec-FR-303-AC-5")]
pub fn complete_document(request: &DocumentPositionRequest) -> PositionAnswer<CompletionAnswer> {
    position_answer(request, checking::complete)
}

fn position_answer<T>(
    request: &DocumentPositionRequest,
    run: impl FnOnce(
        &DocumentPositionRequest,
        &mut Option<PositionProfile>,
    ) -> Result<T, DocumentFailure>,
) -> PositionAnswer<T> {
    let mut profile = None;
    let outcome = run(request, &mut profile);
    PositionAnswer {
        binding: PositionBinding {
            source: request.snapshot.source.identity().clone(),
            revision: request.snapshot.revision.clone(),
            profile,
        },
        outcome,
    }
}

#[implements("FSpec-FR-303-AC-2")]
fn syntax_snapshot(
    parsed: &ParsedSource,
    binding: DocumentBinding,
    catalog: &ProfileCatalog,
) -> Result<DocumentSnapshot, Box<CompleteDiagnostic>> {
    validate_binding(parsed, &binding, catalog)?;
    let mut diagnostics = parsed.diagnostics().to_vec();
    diagnostics.sort_by(|left, right| {
        // One document's regions have the same source owner.
        (&left.region, left.code.as_str(), &left.related)
            .cmp(&(&right.region, right.code.as_str(), &right.related))
            .then_with(|| left.message.cmp(&right.message))
    });
    let mut symbols: Vec<_> = parsed
        .cst()
        .nodes()
        .iter()
        .filter(|node| is_symbol(node.production()))
        .map(|node| DocumentSymbol {
            production: node.production(),
            span: node.span(),
        })
        .collect();
    symbols.sort_by_key(|symbol| (symbol.span.start, symbol.span.end, symbol.production));
    Ok(DocumentSnapshot {
        binding,
        diagnostics,
        symbols,
    })
}

/// Format valid complete-V1 source from exact CST token spellings. The candidate
/// is reparsed under the same profile catalog and explicit limits, then every
/// non-whitespace token must correspond exactly before edits are returned. The
/// later checked-package authority owns semantic-identity validation.
#[implements(
    "NFR-141-AC-10",
    "FSpec-FR-303-AC-1",
    "FSpec-FR-303-AC-3",
    "FR-003-AC-9"
)]
pub fn format_document(request: &DocumentRequest) -> DocumentAnswer<FormatResponse> {
    DocumentAnswer {
        binding: request.binding.clone(),
        outcome: authoring::format(request),
    }
}

#[implements("FSpec-FR-303-AC-1", "FR-003-AC-9")]
fn format_syntax(
    request: &DocumentRequest,
    parsed: &ParsedSource,
) -> Result<FormatResponse, DocumentFailure> {
    let binding = request.binding.clone();
    let catalog = &request.inputs.catalog;
    let limits = request.inputs.limits.spine.source;
    let format_limits = request.inputs.limits.format;
    validate_binding(parsed, &binding, catalog).map_err(DocumentFailure::Cst)?;
    if !parsed.is_admissible() {
        // The refusal retains the originating code and cause. The parser
        // records a diagnostic with every recovery, so a recovery without one
        // breaks that invariant.
        return Err(DocumentFailure::Cst(
            parsed
                .diagnostics()
                .first()
                .cloned()
                .map(Box::new)
                .unwrap_or_else(|| {
                    fsl_cst::diagnostic::error_without_region(
                        parsed.source(),
                        CompleteCode::RuntimeInvariant,
                        CompleteCause::EstablishedInvariantBroken,
                        Phase::Format,
                        "parser recovery has no originating diagnostic",
                    )
                }),
        ));
    }
    let formatted = fsl_cst::format::format_with_limits(parsed, format_limits)
        .map_err(|failure| DocumentFailure::Cst(failure.into_diagnostic()))?;
    // Retention is bounded by the caller's formatter allowance. Rechecking
    // below still applies the independent, unchanged source-stage limits.
    let candidate_source = fsl_cst::diagnostic::read_source(
        binding.source.clone(),
        parsed.source().path(),
        formatted.as_bytes(),
        format_limits.output_bytes,
    )
    .map_err(DocumentFailure::Cst)?;
    let candidate = authoring::parse(request, &candidate_source).map_err(|failure| {
        DocumentFailure::FormatCandidate {
            source: candidate_source.clone(),
            refusal: Box::new(failure),
        }
    })?;
    validate_binding(&candidate, &binding, catalog).map_err(|failure| {
        DocumentFailure::FormatCandidate {
            source: candidate_source.clone(),
            refusal: Box::new(DocumentFailure::Cst(failure)),
        }
    })?;
    if !candidate.is_admissible() {
        let failure = candidate
            .diagnostics()
            .first()
            .cloned()
            .map(Box::new)
            .unwrap_or_else(|| {
                fsl_cst::diagnostic::error_without_region(
                    &candidate_source,
                    CompleteCode::InvalidProjectionCorrespondence,
                    CompleteCause::CorrespondenceLoss,
                    Phase::Format,
                    "formatter candidate contains a recovery",
                )
            });
        return Err(DocumentFailure::FormatCandidate {
            source: candidate_source,
            refusal: Box::new(DocumentFailure::Cst(failure)),
        });
    }
    let original_tokens: Vec<_> = parsed
        .cst()
        .tokens()
        .iter()
        .filter(|token| token.class() != TokenClass::Whitespace)
        .collect();
    let candidate_tokens: Vec<_> = candidate
        .cst()
        .tokens()
        .iter()
        .filter(|token| token.class() != TokenClass::Whitespace)
        .collect();
    if original_tokens.len() != candidate_tokens.len()
        || original_tokens
            .iter()
            .zip(&candidate_tokens)
            .any(|(original, formatted)| original.spelling() != formatted.spelling())
    {
        return Err(DocumentFailure::FormatCandidate {
            source: candidate_source.clone(),
            refusal: Box::new(DocumentFailure::Cst(fsl_cst::diagnostic::error(
                &candidate_source,
                CompleteCode::InvalidProjectionCorrespondence,
                CompleteCause::CorrespondenceLoss,
                Phase::Format,
                0,
                candidate_source.text().len(),
                "formatter could not retain exact token correspondence",
            ))),
        });
    }
    let correspondence = original_tokens
        .iter()
        .zip(candidate_tokens)
        .map(|(original, formatted)| FormatCorrespondence {
            original: original.span(),
            formatted: formatted.span(),
        })
        .collect();
    let edits = if formatted == parsed.source().text() {
        Vec::new()
    } else {
        vec![SourceEdit {
            range: Span {
                start: 0,
                end: parsed.source().text().len(),
            },
            replacement: formatted,
        }]
    };
    Ok(FormatResponse {
        binding,
        edits,
        correspondence,
        candidate: candidate_source,
        catalog: catalog.clone(),
        limits,
    })
}

#[implements("FR-001-AC-12", "FSpec-FR-303-AC-2")]
fn validate_binding(
    parsed: &ParsedSource,
    binding: &DocumentBinding,
    catalog: &ProfileCatalog,
) -> Result<(), Box<CompleteDiagnostic>> {
    validate_catalog_profiles(parsed, catalog)?;
    if parsed.source().identity() != &binding.source {
        return Err(fsl_cst::diagnostic::error_without_region(
            parsed.source(),
            CompleteCode::InvalidSourceMap,
            CompleteCause::Host(HostCause::RequestRevision),
            Phase::SourceMap,
            "editor request is bound to a different document revision",
        ));
    }
    let selected_profiles = &parsed.selections().profiles;
    let selected = selected_profiles.is_empty()
        || selected_profiles
            .iter()
            .any(|selection| selection.selection.identity == binding.profile);
    if selected && catalog.contains(&binding.profile) {
        return Ok(());
    }
    Err(fsl_cst::diagnostic::error_without_region(
        parsed.source(),
        CompleteCode::UnknownProfile,
        CompleteCause::UnsupportedSelection,
        Phase::Profile,
        "editor request did not select a known complete-V1 profile",
    ))
}

/// The refusal of the profile `identity`, if `catalog` does not hold it.
pub(super) fn profile_refusal(
    catalog: &ProfileCatalog,
    identity: &str,
) -> Option<(CompleteCode, CompleteCause, &'static str)> {
    (!catalog.contains(identity)).then_some((
        CompleteCode::UnknownProfile,
        CompleteCause::UnsupportedSelection,
        "selected profile definition is unknown to this consumer",
    ))
}

pub(super) fn validate_catalog_profiles(
    parsed: &ParsedSource,
    catalog: &ProfileCatalog,
) -> Result<(), Box<CompleteDiagnostic>> {
    for selection in &parsed.selections().profiles {
        let Some((code, cause, message)) = profile_refusal(catalog, &selection.selection.identity)
        else {
            continue;
        };
        return Err(fsl_cst::diagnostic::error(
            parsed.source(),
            code,
            cause,
            Phase::Profile,
            selection.identity_span.start,
            selection.identity_span.end,
            message,
        ));
    }
    Ok(())
}

fn is_symbol(production: Production) -> bool {
    matches!(
        production,
        Production::Profile
            | Production::ImportDeclaration
            | Production::Model
            | Production::DimensionDeclaration
            | Production::DimensionEquivalence
            | Production::UnitDeclaration
            | Production::EnumDeclaration
            | Production::RecordDeclaration
            | Production::TupleDeclaration
            | Production::AliasDeclaration
            | Production::FunctionDeclaration
            | Production::Predicate
            | Production::StateClause
            | Production::OperationBody
            | Production::PopulationBound
            | Production::TemporalClause
            | Production::TerminalDeclaration
            | Production::RandomDeclaration
            | Production::RewardDeclaration
            | Production::DelayDeclaration
            | Production::WorkloadDeclaration
            | Production::TasksetDeclaration
            | Production::SchedulableDeclaration
            | Production::ResponseDeclaration
            | Production::ReleaseDeclaration
            | Production::ModeSwitchDeclaration
            | Production::ProbabilisticClause
            | Production::StateGraphClaim
            | Production::ProtocolClause
            | Production::Refinement
            | Production::RelationClause
            | Production::HyperClause
            | Production::HybridDeclaration
            | Production::SynthesisDeclaration
            | Production::VerificationPlan
            | Production::AbstractionDeclaration
            | Production::GuaranteeDeclaration
            | Production::InductionDeclaration
            | Production::CompositionDeclaration
    )
}

#[cfg(test)]
mod tests {
    use fsl_semantics::value::HeaderLayer;
    use ix_trace_rs::trace;

    use super::*;

    /// FR-110: the editor's profile check is catalog-driven, so a catalog that
    /// holds the five header-selectable layer identities accepts each, and
    /// an identity it does not hold is `unknown_profile`/`unsupported-selection`.
    #[trace("TC-490", "FR-110-AC-7")]
    #[test]
    fn the_five_header_layers_are_accepted_by_a_catalog_that_holds_them() {
        let catalog =
            ProfileCatalog::new(HeaderLayer::ALL.map(HeaderLayer::identity)).expect("a catalog");
        for layer in HeaderLayer::ALL {
            assert!(
                profile_refusal(&catalog, layer.identity()).is_none(),
                "{}",
                layer.identity()
            );
        }
        let refused = profile_refusal(&catalog, "test:unknown-profile").expect("unknown refuses");
        assert!(matches!(refused.0, CompleteCode::UnknownProfile));
        assert!(matches!(refused.1, CompleteCause::UnsupportedSelection));
        let empty = ProfileCatalog::new(Vec::<String>::new()).expect("empty");
        assert!(profile_refusal(&empty, HeaderLayer::StateCore.identity()).is_some());
    }
}
