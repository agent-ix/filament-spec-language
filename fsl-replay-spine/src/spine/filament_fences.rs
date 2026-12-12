// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-355: check Filament fences as state invariants over an explicit artifact inventory.

use std::collections::BTreeMap;

use filament_exact::Cancel;
use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::Diagnostic;
use fsl_foundation::diagnostic::{StageFailure, StageWork, Staged};
use fsl_foundation::{Code, Source, SourceIdentity, Span};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use serde::Serializer;

use super::{check_category_and_diagnostics, CheckLimits, DependencyInput, ParseRequest};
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
    /// Alias used by invariant bodies to name declarations in the admitted package.
    pub alias: &'a str,
}

/// Neutral inventory metadata used by the FSL fence checker.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FenceArtifactMetadata {
    /// Authored document id.
    pub id: String,
}

/// Original source coordinates for one synthetic invariant diagnostic.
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

/// Check every Filament fence as an invariant over the package built from the same
/// explicit inventory. One refused body does not stop later fences.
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
    "FR-355-AC-10"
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
                let body = fence.map.body();
                let metadata = request.artifacts.get(artifact.path);
                let object_type = metadata
                    .filter(|metadata| {
                        package_has_object_type(request.package, package_identity, &metadata.id)
                    })
                    .map(|metadata| metadata.id.as_str());
                let Some(object_type) = object_type else {
                    report.fences.push(missing_object_result(
                        report.fences.len(),
                        artifact.path,
                        metadata.map_or_else(|| artifact.path, |metadata| metadata.id.as_str()),
                        &fence.clause,
                        fence.first_line,
                        &fence.map,
                    ));
                    continue;
                };
                let (unit, body_offset) = synthetic_invariant(
                    request.alias,
                    package_identity,
                    object_type,
                    index,
                    body.text(),
                );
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
                            body_offset,
                            &checked,
                        ));
                        continue;
                    }
                };
                let models =
                    match super::select(&parsed, request.package, limits.spine.model, cancel) {
                        Ok(models) => {
                            add_work(&mut work, models.work());
                            models.into_value()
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
                                body_offset,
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
                report.fences.push(result_for_failure(
                    report.fences.len(),
                    artifact.path,
                    &fence.clause,
                    fence.first_line,
                    &fence.map,
                    body_offset,
                    &checked,
                ));
            }
            Ok(())
        })?;
    }
    Ok(Staged::new(report).with_work(work))
}

#[implements("FR-355-AC-1", "FR-355-AC-5")]
fn package_has_object_type(packages: &ModelPackageInput, package_identity: &str, id: &str) -> bool {
    let Some(document) = packages.get(package_identity) else {
        return false;
    };
    let expected = format!("ix://{package_identity}/{id}");
    document
        .tree()
        .get("types")
        .and_then(serde_json::Value::as_array)
        .is_some_and(|types| {
            types.iter().any(|definition| {
                definition
                    .get("identity")
                    .and_then(serde_json::Value::as_str)
                    == Some(expected.as_str())
                    && document
                        .tree()
                        .get("constructs")
                        .and_then(serde_json::Value::as_array)
                        .is_some_and(|constructs| {
                            constructs.iter().any(|construct| {
                                construct.get("kind") == definition.get("kind")
                                    && construct
                                        .get("construct")
                                        .and_then(|construct| construct.get("meaning"))
                                        .and_then(serde_json::Value::as_str)
                                        == Some(fsl_semantics::model::intake::meaning::OBJECT_TYPE)
                            })
                        })
            })
        })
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

#[implements("FR-355-AC-1", "FR-355-AC-2", "FR-355-AC-3", "FR-355-AC-4")]
fn synthetic_invariant(
    alias: &str,
    package: &str,
    object_type: &str,
    index: usize,
    body: &str,
) -> (String, usize) {
    let mut unit = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nmodel {alias} = {package:?};\n"
    );
    unit.push_str(&format!(
        "invariant FilamentFence{index} using v on {alias}::{object_type} at current {{\n"
    ));
    let body_offset = unit.len();
    unit.push_str(body);
    unit.push_str("\n}\n");
    (unit, body_offset)
}

#[implements("FR-355-AC-5")]
fn missing_object_result(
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
                format!("artifact {id:?} declares no object type in the admitted package"),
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
    body_offset: usize,
    checked: &Result<Staged<super::CheckedUnit>, super::FrontEndFailure>,
) -> FenceResult {
    // `fsl_source::extract_filament_fences` returns only after `body_map` has
    // constructed this map through `SourceMap::verify`; all offset translation
    // is deliberately downstream of that verified boundary.
    let (category, reported) = check_category_and_diagnostics(checked);
    let diagnostics = reported
        .iter()
        .map(|diagnostic| {
            let original_regions: Vec<OutcomeLocus> = match diagnostic.locus() {
                Some(OutcomeLocus::Region { start, end, .. }) => usize::try_from(*start)
                    .ok()
                    .zip(usize::try_from(*end).ok())
                    .and_then(|(start, end)| {
                        let body = map.body();
                        let start = start.checked_sub(body_offset)?;
                        let end = end.checked_sub(body_offset)?;
                        let body_len = body.text().len();
                        let (start, end) = if end > body_len {
                            // A refusal at the generated closing brace is the
                            // authored body's end, not a location in the
                            // synthetic invariant unit. Point it after the
                            // final non-whitespace body byte so the diagnostic
                            // remains on the fence's last authored line.
                            let body_end = body.text().trim_end().len();
                            (body_end, body_end)
                        } else {
                            (start, end)
                        };
                        map.map_regions(body, Span { start, end })
                    })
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
                    .collect(),
                _ => Vec::new(),
            };
            let diagnostic = original_regions.first().map_or_else(
                || diagnostic.clone(),
                |locus| {
                    OutcomeDiagnostic::new(
                        diagnostic.cause(),
                        diagnostic.code(),
                        Some(locus.clone()),
                        diagnostic.message(),
                    )
                },
            );
            FenceDiagnostic {
                diagnostic,
                original_regions,
            }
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
