// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete-V1 tooling built on the `fsl-cst` layer.
//!
//! The recovering concrete syntax tree itself -- token vocabulary, lexer,
//! parser, declarative grammar and located diagnostics -- lives in the
//! `fsl-cst` crate (ADR-011 §6.1 layer 1). This module holds
//! `editor`/`edit`, the tooling built on that layer. The complete-V1
//! definition bundle (ADR-011 §6.2 layer 3) is `fsl_semantics::library::bundle`
//! (FR-111). This module re-exports no item of either crate (ADR-011 §7.2).

mod edit;
mod editor;

pub use edit::{
    apply_edit, apply_edit_with_catalog, apply_edits, apply_edits_with_catalog, SourceEdit,
};
pub use editor::{
    analyze_document, complete_document, format_document, navigate_document,
    AuthoringDeclarationIdentity, AuthoringDocument, CheckedCompletion, CheckedSourceSpan, HyperBindingSlot,
    CompletionAnswer, DocumentAnswer, DocumentBinding, DocumentFailure, DocumentPositionRequest,
    DocumentRequest, DocumentResult, DocumentRevision, DocumentSnapshot, DocumentSymbol,
    FormatCorrespondence, FormatResponse, NavigationAnswer, PositionAnswer, PositionBinding,
    PositionProfile, PositionResult, ResolvedDeclarationType,
};

use ix_trace_rs::implements;

use fsl_cst::ParserContext;
use fsl_cst::{CompleteDiagnostic, ParsedSource, SyntaxLimits};
use fsl_foundation::selection::ProfileCatalog;
use fsl_foundation::SourceIdentity;
use fsl_semantics::library::extension::HeldExtensions;
use fsl_semantics::value::HeaderLayer;

/// Process-owned parser for repeated complete-V1 tooling operations.
pub struct CompleteParser {
    context: ParserContext,
}

impl CompleteParser {
    /// Construct the parser context once for a process entry.
    #[must_use]
    #[implements("NFR-141-AC-10")]
    pub fn new() -> Self {
        Self {
            context: ParserContext::new(),
        }
    }

    /// Parse while validating profiles against `catalog`, reusing this process context.
    #[implements("NFR-141-AC-10")]
    pub fn parse_with_catalog(
        &self,
        identity: SourceIdentity,
        path: impl Into<String>,
        bytes: &[u8],
        catalog: &ProfileCatalog,
        limits: SyntaxLimits,
    ) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
        parse_with_catalog_using(&self.context, identity, path, bytes, catalog, limits)
    }

    /// Parse with held extension forms using this process context.
    #[implements("NFR-141-AC-10")]
    pub fn parse_with_extensions(
        &self,
        identity: SourceIdentity,
        path: impl Into<String>,
        bytes: &[u8],
        held: &HeldExtensions,
        limits: SyntaxLimits,
    ) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
        parse_with_extensions_using(&self.context, identity, path, bytes, held, limits)
    }
}

impl Default for CompleteParser {
    fn default() -> Self {
        Self::new()
    }
}

/// The current build's header-selectable layer and division-law identities.
pub fn header_profile_catalog() -> ProfileCatalog {
    ProfileCatalog::new(
        HeaderLayer::ALL
            .map(HeaderLayer::identity)
            .into_iter()
            .chain([
                fsl_semantics::value::DefinitionRole::IntegerDivisionEuclidean.identity(),
                fsl_semantics::value::DefinitionRole::IntegerDivisionFloor.identity(),
                fsl_semantics::value::DefinitionRole::IntegerDivisionTruncating.identity(),
            ]),
    )
    .expect("the closed header identities fit the profile catalog")
}

/// Parse while validating every selected profile against an exact definition
/// catalog. An older catalog retains all bytes and reports the unknown profile
/// at its source selection.
#[implements("NFR-141-AC-10")]
pub fn parse_with_catalog(
    parser: &CompleteParser,
    identity: SourceIdentity,
    path: impl Into<String>,
    bytes: &[u8],
    catalog: &ProfileCatalog,
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    parser.parse_with_catalog(identity, path, bytes, catalog, limits)
}

fn parse_with_catalog_using(
    context: &ParserContext,
    identity: SourceIdentity,
    path: impl Into<String>,
    bytes: &[u8],
    catalog: &ProfileCatalog,
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    let source = fsl_cst::diagnostic::read_source(identity, path, bytes, limits.source_bytes)?;
    let mut base = context.parse_source(source.clone(), limits)?;
    let refused = base.selections().profiles.iter().find_map(|selection| {
        editor::profile_refusal(catalog, &selection.selection.identity)
            .map(|refusal| (selection.identity_span, refusal))
    });
    if let Some((identity_span, (code, cause, message))) = refused {
        base.prepend_diagnostic(*fsl_cst::diagnostic::error(
            &source,
            code,
            cause,
            fsl_foundation::Phase::Profile,
            identity_span.start,
            identity_span.end,
            message,
        ));
    }
    Ok(base)
}

/// Parse a unit whose selected extensions are `held` (FR-354). S1 reads the
/// held definitions' productions only: a held leading keyword begins a
/// declaration form at the first token of a top-level declaration and is an
/// ordinary identifier anywhere else.
#[implements("NFR-141-AC-10")]
pub fn parse_with_extensions(
    parser: &CompleteParser,
    identity: SourceIdentity,
    path: impl Into<String>,
    bytes: &[u8],
    held: &HeldExtensions,
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    parser.parse_with_extensions(identity, path, bytes, held, limits)
}

fn parse_with_extensions_using(
    context: &ParserContext,
    identity: SourceIdentity,
    path: impl Into<String>,
    bytes: &[u8],
    held: &HeldExtensions,
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    let forms = fsl_replay::spine::extension_forms(held);
    context.parse_with_extensions(
        identity,
        path,
        bytes,
        limits,
        &forms,
        &filament_exact::Cancel::new(),
    )
}
