// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-355: check each Filament fence against its declaration in the domain package.

use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::Cancel;
use filament_semantic_value::catalog::Category;
use fsl_forms::{ClauseTextRefusal, CLAUSE_TEXT_OFFSET};
use fsl_foundation::diagnostic::Diagnostic;
use fsl_foundation::diagnostic::{StageFailure, StageWork, Staged};
use fsl_foundation::{Code, Source, SourceIdentity, Span};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use serde::Serializer;

use super::{
    check_category_and_diagnostics, CheckLimits, CompileRefusal, DependencyInput, ParseRequest,
};
use crate::{OutcomeDiagnostic, OutcomeLocus};

/// One explicit source artifact and its FR-001 identity.
pub struct FenceArtifact<'a> {
    /// Path label.
    pub path: &'a str,
    /// Exact caller-supplied bytes.
    pub bytes: &'a [u8],
    /// The caller-supplied source identity.
    pub identity: SourceIdentity,
}

/// Inventory and neutral package inputs for [`check_fences`].
pub struct FenceCheckRequest<'a> {
    /// Artifacts in report order.
    pub inventory: &'a [FenceArtifact<'a>],
    /// FSL-neutral package input admitted by the outer boundary.
    pub package: &'a ModelPackageInput,
    /// Neutral artifact metadata, keyed by path.
    pub artifacts: &'a BTreeMap<String, FenceArtifactMetadata>,
    /// Alias by which the inventory command selects the package for checking.
    pub alias: &'a str,
}

/// Neutral inventory metadata used by the FSL fence checker.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FenceArtifactMetadata {
    /// Authored document id.
    pub id: String,
}

/// Original source coordinates for one fence diagnostic.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct FenceDiagnostic {
    /// The compiler diagnostic with its body-relative locus.
    #[serde(flatten)]
    pub diagnostic: OutcomeDiagnostic,
    /// Verified source regions in the original artifact.
    pub original_regions: Vec<OutcomeLocus>,
}

/// One checked Filament fence, in inventory and document order.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct FenceResult {
    /// Position in the report's ordered fence list.
    pub request_index: usize,
    /// The fence check ran, including when its body is refused.
    pub result: &'static str,
    /// Artifact display path.
    pub path: String,
    /// Owning Quire clause heading.
    pub clause: String,
    /// First body line in the original artifact.
    pub first_line: usize,
    /// Most severe outcome reached by this fence.
    #[serde(serialize_with = "serialize_category")]
    pub category: Category,
    /// Body check diagnostics; empty means the invariant passed.
    pub diagnostics: Vec<FenceDiagnostic>,
}

/// The ordered results of checking every `filament` fence in an inventory.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct FenceReport {
    /// One entry per Filament fence.
    pub fences: Vec<FenceResult>,
}

/// A failure that prevents producing any fence report.
#[derive(Debug, thiserror::Error)]
pub enum FilamentFenceCheckCause {
    /// The outer intake boundary refused the complete inventory.
    #[error("inventory intake failed: {detail}")]
    Intake {
        /// Stable refusal code supplied by the outer intake boundary.
        code: Code,
        /// Boundary diagnostic.
        detail: String,
    },
    /// A caller-supplied artifact identity or source was refused.
    #[error("artifact source refused: {0}")]
    Source(#[source] Box<Diagnostic>),
    /// Quire extraction or verified source-map construction failed.
    #[error("Filament fence extraction failed: {0}")]
    Extraction(#[source] Box<fsl_source::Error>),
    /// Quire could not construct its explicit context for the supplied artifact.
    #[error("Quire context is invalid: {0}")]
    Context(String),
    /// An artifact has no package identity after successful inventory intake.
    #[error("inventory produced no domain package identity")]
    MissingPackage,
}

impl FilamentFenceCheckCause {
    /// Stable catalog code of a whole-inventory refusal.
    #[implements("FR-355-AC-7")]
    pub fn code(&self) -> Code {
        match self {
            Self::Intake { code, .. } => *code,
            Self::MissingPackage | Self::Context(_) => Code::InvalidModelBinding,
            Self::Source(diagnostic) => diagnostic.code,
            Self::Extraction(error) => error.code(),
        }
    }
}

/// Check every Filament fence against its owner in the admitted inventory.
/// One refused body does not stop later fences.
#[implements(
    "FR-355-AC-1",
    "FR-355-AC-2",
    "FR-355-AC-3",
    "FR-355-AC-4",
    "FR-355-AC-5",
    "FR-355-AC-6",
    "FR-355-AC-7",
    "FR-355-AC-8",
    "FR-355-AC-9",
    "FR-355-AC-10",
    "FR-355-AC-11",
    "FR-355-AC-12"
)]
pub fn check_fences<W: super::SourceWriter>(
    request: &FenceCheckRequest<'_>,
    limits: CheckLimits,
    cancel: &Cancel,
) -> Result<Staged<FenceReport>, StageFailure<FilamentFenceCheckCause>> {
    if let Some(cause) = cancel.cause() {
        return Err(StageFailure::Cancelled(cause));
    }
    let Some((package_identity, document)) = request.package.iter().next() else {
        return Err(StageFailure::Refused(
            FilamentFenceCheckCause::MissingPackage,
        ));
    };
    let declared_identity = document
        .tree()
        .get("package")
        .and_then(|package| package.get("identity"))
        .and_then(serde_json::Value::as_str)
        .unwrap_or_default();
    if declared_identity != package_identity {
        return Err(StageFailure::Refused(FilamentFenceCheckCause::Intake {
            code: Code::InvalidModelBinding,
            detail: format!(
                "inventory package key {package_identity:?} does not match its declared identity {declared_identity:?}"
            ),
        }));
    }
    let package_identity = package_identity.as_str();
    let parser = fsl_cst::ParserContext::new();
    if !parser.admits_identifier(request.alias) {
        return Err(StageFailure::Refused(FilamentFenceCheckCause::Intake {
            code: Code::InvalidModelBinding,
            detail: "inventory model alias must be one FSL identifier".to_owned(),
        }));
    }
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nmodel {} = {package_identity:?};\n",
        request.alias,
    );
    let mut report = FenceReport { fences: Vec::new() };
    let mut work = StageWork::default();
    for artifact in request.inventory {
        if cancel.poll() {
            if let Some(cause) = cancel.cause() {
                return Err(StageFailure::Cancelled(cause));
            }
        }
        let original = Source::read(
            artifact.identity.clone(),
            artifact.path,
            artifact.bytes,
            artifact.bytes.len(),
        )
        .map_err(|diagnostic| StageFailure::Refused(FilamentFenceCheckCause::Source(diagnostic)))?;
        let context =
            fsl_source::clause_context(package_identity, &original).map_err(|failures| {
                StageFailure::Refused(FilamentFenceCheckCause::Context(format!("{failures:?}")))
            })?;
        let fences = fsl_source::extract_filament_fences(
            &original,
            &context,
            package_identity,
            limits.extraction,
        )
        .map_err(|error| StageFailure::Refused(FilamentFenceCheckCause::Extraction(error)));
        with_verified_fences(fences, |fences| {
            for (index, fence) in fences.into_iter().enumerate() {
                if cancel.poll() {
                    if let Some(cause) = cancel.cause() {
                        return Err(StageFailure::Cancelled(cause));
                    }
                }
                let metadata = request.artifacts.get(artifact.path);
                let Some(metadata) = metadata else {
                    report.fences.push(missing_owner_result(
                        report.fences.len(),
                        artifact.path,
                        artifact.path,
                        &fence.clause,
                        fence.first_line,
                        &fence.map,
                    ));
                    continue;
                };
                let identity = SourceIdentity::new(
                    artifact.identity.authority.clone(),
                    format!("{}#filament-{}", artifact.identity.identity, index + 1),
                );
                let parsed = match super::parse(
                    &ParseRequest {
                        source: &identity,
                        path: artifact.path,
                        bytes: unit.as_bytes(),
                    },
                    limits.spine.source,
                    cancel,
                ) {
                    Ok(parsed) => {
                        add_work(&mut work, parsed.work());
                        parsed.into_value()
                    }
                    Err(failure) => {
                        if let Some(terminal) = whole_failure_ref(&failure) {
                            return Err(terminal);
                        }
                        let checked = Err(failure);
                        report.fences.push(result_for_failure(
                            report.fences.len(),
                            artifact.path,
                            &fence.clause,
                            fence.first_line,
                            &fence.map,
                            &[],
                            &checked,
                        ));
                        continue;
                    }
                };
                let body = fence.map.body();
                let parsed_clause = super::lifecycle::parse_inventory_clause(
                    &parser,
                    body.text(),
                    limits.spine.source,
                    cancel,
                );
                let parsed_clause = match parsed_clause {
                    Ok(parsed) => {
                        add_work(&mut work, parsed.work());
                        parsed.into_value()
                    }
                    Err(failure) => {
                        if let Some(terminal) = whole_failure_ref(&failure) {
                            return Err(terminal);
                        }
                        report.fences.push(result_for_failure(
                            report.fences.len(),
                            artifact.path,
                            &fence.clause,
                            fence.first_line,
                            &fence.map,
                            &[],
                            &Err(failure),
                        ));
                        continue;
                    }
                };
                let clause = match parsed_clause {
                    Ok(clause) => clause,
                    Err(refusal) => {
                        let (category, diagnostic, span) = malformed_clause(refusal);
                        report.fences.push(FenceResult {
                            request_index: report.fences.len(),
                            result: "checked",
                            path: artifact.path.to_owned(),
                            clause: fence.clause,
                            first_line: fence.first_line,
                            category,
                            diagnostics: vec![map_diagnostic(
                                &fence.map,
                                artifact.path,
                                diagnostic,
                                span,
                            )],
                        });
                        continue;
                    }
                };
                let owner = DeclarationKey {
                    package: package_identity.to_owned(),
                    node: format!("ix://{package_identity}/{}", metadata.id),
                };
                let models = match super::lifecycle::select_inventory_clause(
                    &parsed,
                    request.package,
                    limits.spine.model,
                    cancel,
                    &owner,
                    &fence.clause,
                    clause.body,
                ) {
                    Ok(models) => {
                        add_work(&mut work, models.work());
                        let Some(models) = models.into_value() else {
                            report.fences.push(missing_owner_result(
                                report.fences.len(),
                                artifact.path,
                                &metadata.id,
                                &fence.clause,
                                fence.first_line,
                                &fence.map,
                            ));
                            continue;
                        };
                        models
                    }
                    Err(failure) => {
                        if let Some(terminal) = whole_failure_ref(&failure) {
                            return Err(terminal);
                        }
                        let checked = Err(failure);
                        report.fences.push(result_for_failure(
                            report.fences.len(),
                            artifact.path,
                            &fence.clause,
                            fence.first_line,
                            &fence.map,
                            &[],
                            &checked,
                        ));
                        continue;
                    }
                };
                let checked = super::check::<W>(
                    &parsed,
                    crate::spine::UnitCheckOptions::new(
                        identity.identity.clone(),
                        &models,
                        &DependencyInput::default(),
                        limits.spine,
                        cancel,
                    ),
                );
                if let Ok(checked) = &checked {
                    add_work(&mut work, checked.work());
                }
                if let Err(failure) = &checked {
                    if let Some(terminal) = whole_failure_ref(failure) {
                        return Err(terminal);
                    }
                }
                let refusal = match &checked {
                    Err(StageFailure::Refused(refusal)) => Some(refusal.as_ref()),
                    Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                        Some(refusal.as_ref().as_ref())
                    }
                    _ => None,
                };
                let diagnostic_spans = match refusal {
                    Some(refusal) => match refusal {
                        CompileRefusal::Check { refusals } => refusals
                            .iter()
                            .map(|refusal| {
                                let cause = refusal
                                    .type_invariant_cause()
                                    .unwrap_or_else(|| refusal.cause.as_ref());
                                if let fsl_semantics::check::CheckCause::MissingQualifiedName(
                                    name,
                                ) = cause
                                {
                                    if name.span.start >= CLAUSE_TEXT_OFFSET {
                                        return Some(name.span);
                                    }
                                }
                                let mut span = clause.spans.body.span_at(&refusal.location)?;
                                if let fsl_semantics::check::CheckCause::MissingName(name) = cause {
                                    let start = span.start.checked_sub(CLAUSE_TEXT_OFFSET)?;
                                    let end = span.end.checked_sub(CLAUSE_TEXT_OFFSET)?;
                                    if body
                                        .text()
                                        .get(start..end)
                                        .and_then(|text| text.strip_prefix(name))
                                        .is_some_and(|rest| rest.trim_start().starts_with("::"))
                                    {
                                        span.end =
                                            span.start.checked_add(name.len()).unwrap_or(span.end);
                                    }
                                }
                                Some(span)
                            })
                            .collect(),
                        _ => Vec::new(),
                    },
                    None => Vec::new(),
                };
                report.fences.push(result_for_failure(
                    report.fences.len(),
                    artifact.path,
                    &fence.clause,
                    fence.first_line,
                    &fence.map,
                    &diagnostic_spans,
                    &checked,
                ));
            }
            Ok(())
        })?;
    }
    Ok(Staged::new(report).with_work(work))
}

/// Run offset translation only after extraction returned verified fence maps.
#[implements("FR-355-AC-8")]
fn with_verified_fences<Fence, Error>(
    verified: Result<Vec<Fence>, Error>,
    translate: impl FnOnce(Vec<Fence>) -> Result<(), Error>,
) -> Result<(), Error> {
    translate(verified?)
}

#[implements("FR-355-AC-1", "FR-355-AC-2", "FR-355-AC-3", "FR-355-AC-5")]
fn serialize_category<S>(category: &Category, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(category.as_str())
}

#[implements("FR-355-AC-5")]
fn missing_owner_result(
    request_index: usize,
    path: &str,
    id: &str,
    clause: &str,
    first_line: usize,
    map: &fsl_foundation::source_map::SourceMap,
) -> FenceResult {
    let body = map.body();
    let span = Span { start: 0, end: 0 };
    let original_regions: Vec<OutcomeLocus> = map
        .map_regions(body, span)
        .unwrap_or_default()
        .into_iter()
        .filter_map(|region| {
            map.original()
                .render(&region)
                .map(|span| OutcomeLocus::Located {
                    file: path.to_owned(),
                    span,
                })
        })
        .collect();
    let locus = original_regions
        .first()
        .cloned()
        .unwrap_or_else(|| OutcomeLocus::Region {
            source: body.reference().clone(),
            start: 0,
            end: 0,
        });
    FenceResult {
        request_index,
        result: "checked",
        path: path.to_owned(),
        clause: clause.to_owned(),
        first_line,
        category: Category::Refusal,
        diagnostics: vec![FenceDiagnostic {
            diagnostic: OutcomeDiagnostic::new(
                Some("missing-name"),
                Code::MissingDeclaration.as_str(),
                Some(locus),
                format!("artifact {id:?} declares no owner for clause {clause:?} in the admitted package"),
            ),
            original_regions,
        }],
    }
}

#[implements("FR-355-AC-2", "FR-355-AC-4", "FR-355-AC-8")]
fn result_for_failure(
    request_index: usize,
    path: &str,
    clause: &str,
    first_line: usize,
    map: &fsl_foundation::source_map::SourceMap,
    diagnostic_spans: &[Option<Span>],
    checked: &Result<Staged<super::CheckedUnit>, super::FrontEndFailure>,
) -> FenceResult {
    // `fsl_source::extract_filament_fences` returns only after `body_map` has
    // constructed this map through `SourceMap::verify`; all offset translation
    // is deliberately downstream of that verified boundary.
    let (category, reported) = check_category_and_diagnostics(checked);
    let diagnostics = reported
        .into_iter()
        .enumerate()
        .map(|(index, diagnostic)| {
            let span = diagnostic_spans.get(index).copied().flatten();
            map_diagnostic(map, path, diagnostic, span)
        })
        .collect();
    FenceResult {
        request_index,
        result: "checked",
        path: path.to_owned(),
        clause: clause.to_owned(),
        first_line,
        category,
        diagnostics,
    }
}

#[implements("FR-355-AC-2", "FR-355-AC-4")]
fn malformed_clause(refusal: ClauseTextRefusal) -> (Category, OutcomeDiagnostic, Option<Span>) {
    let (refusal, span) = match refusal {
        ClauseTextRefusal::Source(diagnostic) => {
            let span = diagnostic.byte_span();
            (CompileRefusal::Source(diagnostic), span)
        }
        ClauseTextRefusal::Forms(failure) => {
            let span = failure.span;
            (
                CompileRefusal::Forms {
                    failure: *failure,
                    region: None,
                },
                span,
            )
        }
        ClauseTextRefusal::NotOneExpression => {
            return (
                Category::Refusal,
                OutcomeDiagnostic::new(
                    Some("unexpected-token"),
                    Code::InvalidSyntax.as_str(),
                    None,
                    "a Filament clause must contain exactly one expression",
                ),
                Some(Span {
                    start: CLAUSE_TEXT_OFFSET,
                    end: CLAUSE_TEXT_OFFSET,
                }),
            );
        }
    };
    (
        refusal.code().category(),
        OutcomeDiagnostic::from_compile_refusal(&refusal),
        span,
    )
}

#[implements("FR-355-AC-4", "FR-355-AC-8", "FR-355-AC-11")]
fn map_diagnostic(
    map: &fsl_foundation::source_map::SourceMap,
    path: &str,
    diagnostic: OutcomeDiagnostic,
    span: Option<Span>,
) -> FenceDiagnostic {
    let body = map.body();
    let original_regions: Vec<_> = span
        .and_then(|span| {
            let start = span.start.checked_sub(CLAUSE_TEXT_OFFSET)?;
            let end = span.end.checked_sub(CLAUSE_TEXT_OFFSET)?;
            let body_span = if end > body.text().len() {
                let end = body.text().trim_end().len();
                Span { start: end, end }
            } else {
                Span { start, end }
            };
            map.map_regions(body, body_span)
        })
        .unwrap_or_default()
        .into_iter()
        .filter_map(|region| {
            let span = map.original().render(&region)?;
            Some(OutcomeLocus::Located {
                file: path.to_owned(),
                span,
            })
        })
        .collect();
    let diagnostic = match original_regions.first() {
        Some(locus) => diagnostic.with_locus(Some(locus.clone())),
        None => diagnostic,
    };
    FenceDiagnostic {
        diagnostic,
        original_regions,
    }
}

#[implements("FR-355-AC-6", "FR-355-AC-7")]
fn whole_failure_ref(
    failure: &super::FrontEndFailure,
) -> Option<StageFailure<FilamentFenceCheckCause>> {
    match failure {
        StageFailure::Cancelled(cause) => Some(StageFailure::Cancelled(*cause)),
        StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => {
            Some(StageFailure::Limit(limit.clone()))
        }
        StageFailure::Fault(fault) => Some(StageFailure::Fault(fault.clone())),
        StageFailure::Refused(_) | StageFailure::RefusedWithPayload(_, _) => None,
    }
}

#[implements("FR-355-AC-6")]
fn add_work(total: &mut StageWork, stage: StageWork) {
    total.s1 = total.s1.saturating_add(stage.s1);
    total.s2 = total.s2.saturating_add(stage.s2);
    total.i1 = total.i1.saturating_add(stage.i1);
    total.s3 = total.s3.saturating_add(stage.s3);
    total.s4 = total.s4.saturating_add(stage.s4);
    total.e4 = total.e4.saturating_add(stage.e4);
}

#[cfg(test)]
mod tests;
