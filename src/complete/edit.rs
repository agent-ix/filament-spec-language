// SPDX-License-Identifier: AGPL-3.0-or-later
use super::CompleteParser;
use fsl_cst::{
    CompleteCause, CompleteCode, CompleteDiagnostic, HostCause, ParsedSource, SyntaxLimits,
};
use fsl_foundation::selection::ProfileCatalog;
use fsl_foundation::{Phase, SourceIdentity, Span, SyntaxLimit};
use ix_trace_rs::implements;

/// One UTF-8-boundary-preserving source replacement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceEdit {
    /// Half-open range in the predecessor revision.
    pub range: Span,
    /// Exact replacement text.
    pub replacement: String,
}

/// Apply one edit and reparse under the source's own identity.
#[implements("NFR-141-AC-10")]
pub fn apply_edit(
    parser: &CompleteParser,
    parsed: &ParsedSource,
    new_identity: SourceIdentity,
    edit: SourceEdit,
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    apply_edits_selected(parser, parsed, new_identity, &[edit], limits, None)
}

/// Apply one edit and reparse with the same exact definition catalog used to
/// validate selected profiles.
#[implements("NFR-141-AC-10")]
pub fn apply_edit_with_catalog(
    parser: &CompleteParser,
    parsed: &ParsedSource,
    new_identity: SourceIdentity,
    edit: SourceEdit,
    catalog: &ProfileCatalog,
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    apply_edits_selected(parser, parsed, new_identity, &[edit], limits, Some(catalog))
}

/// Apply ordered, non-overlapping edits and reparse under the source's own identity.
#[implements("NFR-141-AC-10")]
pub fn apply_edits(
    parser: &CompleteParser,
    parsed: &ParsedSource,
    new_identity: SourceIdentity,
    edits: &[SourceEdit],
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    apply_edits_selected(parser, parsed, new_identity, edits, limits, None)
}

/// Apply ordered edits and reparse with exact profile-catalog validation.
#[implements("NFR-141-AC-10")]
pub fn apply_edits_with_catalog(
    parser: &CompleteParser,
    parsed: &ParsedSource,
    new_identity: SourceIdentity,
    edits: &[SourceEdit],
    catalog: &ProfileCatalog,
    limits: SyntaxLimits,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    apply_edits_selected(parser, parsed, new_identity, edits, limits, Some(catalog))
}

#[implements("NFR-141-AC-10")]
fn apply_edits_selected(
    parser: &CompleteParser,
    parsed: &ParsedSource,
    new_identity: SourceIdentity,
    edits: &[SourceEdit],
    limits: SyntaxLimits,
    catalog: Option<&ProfileCatalog>,
) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    let source = parsed.source();
    if let Some(catalog) = catalog {
        super::editor::validate_catalog_profiles(parsed, catalog)?;
    }
    let failure = |code, cause, span: Span, message| {
        fsl_cst::diagnostic::error(
            source,
            code,
            cause,
            Phase::SourceMap,
            span.start,
            span.end,
            message,
        )
    };
    // An edit is made against the one `Source` it names and reparses under
    // that source's own two labels (FR-001-AC-12).
    if new_identity != *source.identity() {
        return Err(fsl_cst::diagnostic::error_without_region(
            source,
            CompleteCode::InvalidSourceMap,
            CompleteCause::Host(HostCause::EditPredecessor),
            Phase::SourceMap,
            "incremental edit identity does not match the exact source predecessor",
        ));
    }
    let mut previous = None;
    for (index, edit) in edits.iter().enumerate() {
        let range_valid = source.slice(edit.range).is_some();
        let conflicts = previous.is_some_and(|previous: Span| {
            edit.range.start < previous.end
                || (edit.range.start == previous.end
                    && edit.range.start == edit.range.end
                    && previous.start == previous.end)
        });
        if !range_valid || (index > 0 && conflicts) {
            return Err(failure(
                CompleteCode::InvalidSourceMap,
                CompleteCause::Host(HostCause::EditRanges),
                if range_valid {
                    edit.range
                } else {
                    Span { start: 0, end: 0 }
                },
                "incremental edits must be ordered, non-overlapping UTF-8 ranges",
            ));
        }
        previous = Some(edit.range);
    }
    let removed_bytes = edits.iter().try_fold(0_usize, |total, edit| {
        total.checked_add(edit.range.end - edit.range.start)
    });
    let replacement_bytes = edits.iter().try_fold(0_usize, |total, edit| {
        total.checked_add(edit.replacement.len())
    });
    let output_len = removed_bytes
        .and_then(|removed| source.text().len().checked_sub(removed))
        .and_then(|retained| replacement_bytes.and_then(|added| retained.checked_add(added)));
    let Some(output_len) = output_len else {
        return Err(fsl_cst::diagnostic::resource_exhausted(
            source,
            Phase::SourceMap,
            Span { start: 0, end: 0 },
            SyntaxLimit::SourceBytes {
                bound: limits.source_bytes,
            },
        ));
    };
    if output_len > limits.source_bytes {
        return Err(fsl_cst::diagnostic::resource_exhausted(
            source,
            Phase::SourceMap,
            Span { start: 0, end: 0 },
            SyntaxLimit::SourceBytes {
                bound: limits.source_bytes,
            },
        ));
    }
    let mut bytes = Vec::with_capacity(output_len);
    let mut cursor = 0;
    for edit in edits {
        bytes.extend_from_slice(&source.text().as_bytes()[cursor..edit.range.start]);
        bytes.extend_from_slice(edit.replacement.as_bytes());
        cursor = edit.range.end;
    }
    bytes.extend_from_slice(&source.text().as_bytes()[cursor..]);
    if edits.len() == 1
        && edits[0].range.start == edits[0].range.end
        && fsl_cst::token::is_lexer_whitespace(&edits[0].replacement)
        && limits.source_bytes == SyntaxLimits::default().source_bytes
        && limits.tokens == SyntaxLimits::default().tokens
        && limits.nodes == SyntaxLimits::default().nodes
    {
        if let Some(result) = parsed.with_whitespace_insertion(
            new_identity.clone(),
            edits[0].range.start,
            &edits[0].replacement,
            &bytes,
            limits,
        )? {
            return Ok(result);
        }
    }
    if let Some(catalog) = catalog {
        parser.parse_with_catalog(new_identity, source.path(), &bytes, catalog, limits)
    } else {
        parser
            .context
            .parse(new_identity, source.path(), &bytes, limits)
    }
}
