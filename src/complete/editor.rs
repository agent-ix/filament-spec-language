// SPDX-License-Identifier: AGPL-3.0-or-later
//! Revision-bound formatter and editor snapshot over the lossless CST.
use fsl_foundation::{Phase, SourceIdentity, Span};
use ix_trace_rs::implements;
use std::collections::BTreeSet;

use super::SourceEdit;
use fsl_cst::{
    CompleteCause, CompleteCode, CompleteDiagnostic, HostCause, SyntaxLimits, NodeIdentity, ParsedSource,
    Production, TokenClass,
};
use fsl_foundation::selection::ProfileCatalog;

/// Exact document/profile tuple carried by every editor request and response.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DocumentBinding {
    /// The document's four source labels (FR-001), exactly as admitted.
    pub source: SourceIdentity,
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

/// One revision-bound syntax navigation entry for language-server consumers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DocumentNavigation {
    /// Grammar production owning the navigable region.
    pub production: Production,
    /// Exact half-open source region.
    pub span: Span,
    /// Exchange identity bound to the exact document bytes and revision.
    pub identity: NodeIdentity,
}

/// Typed origin of one deterministic completion spelling.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CompletionKind {
    /// Closed base complete-V1 grammar spelling.
    GrammarToken,
    /// Selected profile alias.
    ProfileAlias,
    /// Selected import alias.
    ImportAlias,
    /// Selected model alias.
    ModelAlias,
}

/// One bounded completion candidate from the same parsed document authority.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompletionItem {
    /// Exact insertion spelling.
    pub spelling: String,
    /// Typed origin used for deterministic client presentation.
    pub kind: CompletionKind,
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
    /// Revision-bound CST navigation index in source order.
    pub navigation: Vec<DocumentNavigation>,
    /// Closed grammar and selected package aliases in spelling order.
    pub completions: Vec<CompletionItem>,
}

/// Deterministic, non-overlapping formatting edits for an exact revision.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FormatResponse {
    /// Request tuple this result answers.
    pub binding: DocumentBinding,
    /// At most one whole-document edit; empty means already formatted.
    pub edits: Vec<SourceEdit>,
    /// Exact token correspondence from the original to formatted revision.
    pub correspondence: Vec<FormatCorrespondence>,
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
pub fn analyze_document(
    parsed: &ParsedSource,
    binding: DocumentBinding,
    cancelled: bool,
    catalog: &ProfileCatalog,
) -> Result<DocumentSnapshot, Box<CompleteDiagnostic>> {
    validate_binding(parsed, &binding, catalog)?;
    if cancelled {
        return Err(fsl_cst::diagnostic::error(
            parsed.source(),
            CompleteCode::Cancelled,
            CompleteCause::CallerCancelled,
            Phase::Check,
            0,
            0,
            "document analysis cancelled before publication",
        ));
    }
    let mut diagnostics = parsed.diagnostics().to_vec();
    diagnostics.sort_by(|left, right| {
        // One document: every region shares its digest, so region order is
        // byte order.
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
    let mut navigation: Vec<_> = parsed
        .cst()
        .nodes()
        .iter()
        .map(|node| DocumentNavigation {
            production: node.production(),
            span: node.span(),
            identity: *node.identity(),
        })
        .collect();
    navigation.sort_by_key(|entry| (entry.span.start, entry.span.end, entry.production));
    let mut completion_set = BTreeSet::new();
    completion_set.extend(
        fsl_cst::grammar::base_reserved_spellings()
            .into_iter()
            .map(|spelling| (spelling.to_string(), CompletionKind::GrammarToken)),
    );
    completion_set.extend(
        fsl_cst::grammar::contextual_spellings()
            .into_iter()
            .map(|spelling| (spelling.to_string(), CompletionKind::GrammarToken)),
    );
    completion_set.extend(parsed.selections().profiles.iter().map(|selection| {
        (
            selection.selection.alias.clone(),
            CompletionKind::ProfileAlias,
        )
    }));
    completion_set.extend(parsed.selections().imports.iter().filter_map(|selection| {
        selection
            .alias
            .clone()
            .map(|alias| (alias, CompletionKind::ImportAlias))
    }));
    completion_set.extend(
        parsed
            .selections()
            .models
            .iter()
            .map(|selection| (selection.alias.clone(), CompletionKind::ModelAlias)),
    );
    let completions = completion_set
        .into_iter()
        .map(|(spelling, kind)| CompletionItem { spelling, kind })
        .collect();
    Ok(DocumentSnapshot {
        binding,
        diagnostics,
        symbols,
        navigation,
        completions,
    })
}

/// Format valid complete-V1 source from exact CST token spellings. The candidate
/// is reparsed under the same profile catalog and explicit limits, then every
/// non-whitespace token must correspond exactly before edits are returned. The
/// later checked-package authority owns semantic-identity validation.
#[implements("NFR-141-AC-10")]
pub fn format_document(
    parser: &super::CompleteParser,
    parsed: &ParsedSource,
    binding: DocumentBinding,
    catalog: &ProfileCatalog,
    limits: SyntaxLimits,
) -> Result<FormatResponse, Box<CompleteDiagnostic>> {
    validate_binding(parsed, &binding, catalog)?;
    if !parsed.is_admissible() {
        // The refusal retains the originating code and cause. The parser
        // records a diagnostic with every recovery, so a recovery without one
        // breaks that invariant.
        let (code, cause) = parsed.diagnostics().first().map_or(
            (
                CompleteCode::RuntimeInvariant,
                CompleteCause::EstablishedInvariantBroken,
            ),
            |origin| (origin.code, origin.cause),
        );
        return Err(fsl_cst::diagnostic::error(
            parsed.source(),
            code,
            cause,
            Phase::Format,
            0,
            parsed.source().text().len(),
            "formatting requires an unrecovered complete-V1 source",
        ));
    }
    let formatted = fsl_cst::format::format_with_limit(parsed, limits.source_bytes)
        .map_err(fsl_cst::format::FormatRefusal::into_diagnostic)?;
    let candidate = super::parse_with_catalog(
        parser,
        binding.source.clone(),
        parsed.source().path(),
        formatted.as_bytes(),
        catalog,
        limits,
    )?;
    if !candidate.is_admissible() {
        return Err(fsl_cst::diagnostic::error(
            parsed.source(),
            CompleteCode::InvalidProjectionCorrespondence,
            CompleteCause::CorrespondenceLoss,
            Phase::Format,
            0,
            parsed.source().text().len(),
            "formatter candidate is not admissible under the selected profile catalog",
        ));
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
        return Err(fsl_cst::diagnostic::error(
            parsed.source(),
            CompleteCode::InvalidProjectionCorrespondence,
            CompleteCause::CorrespondenceLoss,
            Phase::Format,
            0,
            parsed.source().text().len(),
            "formatter could not retain exact token correspondence",
        ));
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
    })
}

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
    Err(fsl_cst::diagnostic::error(
        parsed.source(),
        CompleteCode::UnknownProfile,
        CompleteCause::UnsupportedSelection,
        Phase::Profile,
        0,
        0,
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
