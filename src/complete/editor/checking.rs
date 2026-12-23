// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real front-end checking and position-independent comparison of its emissions.

use std::fmt;
use std::mem::size_of;
use std::sync::Arc;

use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::{
    diagnostic::StageFailure, source::provenance::SourceRegion, Phase, Source, Span,
};
use fsl_replay::spine::{self, CheckedUnit, EmittedUnit, ParseRequest, UnitCheckOptions};
use ix_trace_rs::implements;
use serde::{
    de::{DeserializeSeed, Error, IgnoredAny, MapAccess, SeqAccess, Visitor},
    Deserialize, Deserializer,
};

use super::{
    CheckedSourceSpan, CompletionAnswer, DocumentFailure, DocumentPositionRequest, DocumentRequest,
    FormatCorrespondence, NavigationAnswer, PositionProfile,
};
use fsl_package_base::TemporalClockSelection;
use fsl_semantics::check::{
    AuthoringObservation, AuthoringQueryFailure, AuthoringQueryKind, AuthoringQueryOutput,
};

fn compiler(failure: spine::FrontEndFailure) -> DocumentFailure {
    DocumentFailure::Compiler(Box::new(failure))
}

#[implements("FSpec-FR-303-AC-4")]
pub(super) fn navigate(
    request: &DocumentPositionRequest,
    profile: &mut Option<PositionProfile>,
) -> Result<NavigationAnswer, DocumentFailure> {
    let query = checked_position(request, AuthoringQueryKind::Navigation, profile)?;
    project_navigation(request, query)
}

fn project_navigation(
    request: &DocumentPositionRequest,
    query: CheckedPosition,
) -> Result<NavigationAnswer, DocumentFailure> {
    match (query.output, query.checked) {
        (AuthoringQueryOutput::Unbound, _) => Ok(NavigationAnswer::Unbound),
        (
            AuthoringQueryOutput::Navigation {
                declaration,
                definition,
                references,
            },
            Some(checked),
        ) => {
            let cancel = request.inputs.cancel();
            let spans = references.len().saturating_add(1);
            query
                .observation
                .admit_projection(
                    u64::try_from(spans).unwrap_or(u64::MAX),
                    spans.saturating_mul(size_of::<CheckedSourceSpan>()),
                )
                .map_err(|failure| authoring_failure(failure, &query.point))?;
            let definition = checked_source_span(&checked, definition, cancel)?;
            let mut projected = Vec::with_capacity(references.len());
            for region in references {
                projected.push(checked_source_span(&checked, region, cancel)?);
            }
            poll_cancel(cancel)?;
            Ok(NavigationAnswer::Bound {
                declaration,
                definition,
                references: projected,
            })
        }
        (AuthoringQueryOutput::AmbiguousProfiles(candidates), _) => {
            Err(DocumentFailure::AmbiguousPositionProfiles { candidates })
        }
        _ => Err(unavailable()),
    }
}

#[cfg(test)]
mod position_tests {
    use super::*;
    use filament_exact::{Cancel, CancelCause};
    use fsl_command::command::{prepare_check_position, CheckInputs};
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;
    use std::path::Path;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::OnceLock;

    /// Project one position, cancelling with the given cause at the given
    /// projection poll (zero-based), and count the projection's polls.
    fn project_cancelling_at(
        cancel_at: Option<(usize, CancelCause)>,
    ) -> (Result<NavigationAnswer, DocumentFailure>, usize) {
        let source = b"language \"ix:native\" edition \"1-draft\"; profile v=\"filament.value.complete/v1\"; function f using v(x: Boolean): Boolean pure { x and x }";
        let armed = Arc::new(AtomicBool::new(false));
        let probe = Arc::clone(&armed);
        let owner = Arc::new(OnceLock::<Cancel>::new());
        let owner_ref = Arc::downgrade(&owner);
        let polls = Arc::new(AtomicUsize::new(0));
        let counted = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if probe.load(Ordering::Relaxed) {
                let poll = counted.fetch_add(1, Ordering::Relaxed);
                if let Some((_, cause)) = cancel_at.filter(|(at, _)| *at == poll) {
                    owner_ref.upgrade().unwrap().get().unwrap().cancel(cause);
                }
            }
        });
        owner.set(cancel.clone()).unwrap();
        let prepared = Arc::new(
            prepare_check_position(
                Path::new("projection.native"),
                &CheckInputs::default(),
                source,
                &BTreeMap::new(),
                &cancel,
            )
            .unwrap(),
        );
        let document = crate::complete::AuthoringDocument::open_prepared(
            Arc::new(crate::complete::CompleteParser::new()),
            Arc::clone(&prepared),
        );
        let request = document.position_request(
            prepared,
            source.iter().rposition(|byte| *byte == b'x').unwrap(),
        );
        let mut profile = None;
        let checked =
            checked_position(&request, AuthoringQueryKind::Navigation, &mut profile).unwrap();
        armed.store(true, Ordering::Relaxed);
        let answer = project_navigation(&request, checked);
        (answer, polls.load(Ordering::Relaxed))
    }

    #[test]
    #[trace("FSpec-TC-223")]
    fn authoring_projection_returns_only_the_original_cancellation() {
        let (answer, polls) = project_cancelling_at(None);
        let Ok(NavigationAnswer::Bound { references, .. }) = answer else {
            panic!("the live projection is bound");
        };
        // One poll per projected span, definition included, and a final one.
        assert!(
            polls >= references.len() + 2,
            "{polls} polls for {} references",
            references.len()
        );
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            for at in 0..polls {
                let (answer, _) = project_cancelling_at(Some((at, cause)));
                assert!(
                    matches!(
                        answer,
                        Err(DocumentFailure::Compiler(failure))
                            if matches!(*failure, StageFailure::Cancelled(actual) if actual == cause)
                    ),
                    "cancelled at projection poll {at}"
                );
            }
        }
    }
}

#[implements("FSpec-FR-303-AC-5")]
pub(super) fn complete(
    request: &DocumentPositionRequest,
    profile: &mut Option<PositionProfile>,
) -> Result<CompletionAnswer, DocumentFailure> {
    match checked_position(request, AuthoringQueryKind::Completion, profile)?.output {
        AuthoringQueryOutput::Completion(answer) => Ok(answer),
        AuthoringQueryOutput::AmbiguousProfiles(candidates) => {
            Err(DocumentFailure::AmbiguousPositionProfiles { candidates })
        }
        _ => Err(unavailable()),
    }
}

fn unavailable() -> DocumentFailure {
    DocumentFailure::NoCheckedView {
        diagnostics: Vec::new(),
    }
}

fn checked_source_span(
    checked: &CheckedUnit,
    region: SourceRegion,
    cancel: &filament_exact::Cancel,
) -> Result<CheckedSourceSpan, DocumentFailure> {
    let span = Span {
        start: usize::try_from(region.start()).map_err(|_| unavailable())?,
        end: usize::try_from(region.end()).map_err(|_| unavailable())?,
    };
    for source in std::iter::once(checked.source()).chain(checked.libraries()) {
        poll_cancel(cancel)?;
        if source.reference() == region.source() && source.slice(span).is_some() {
            return Ok(CheckedSourceSpan {
                source: source.clone(),
                span,
            });
        }
    }
    Err(unavailable())
}

struct CheckedPosition {
    output: AuthoringQueryOutput,
    checked: Option<CheckedUnit>,
    observation: AuthoringObservation,
    point: SourceRegion,
}

fn poll_cancel(cancel: &filament_exact::Cancel) -> Result<(), DocumentFailure> {
    let _ = cancel.poll();
    cancel.cause().map_or(Ok(()), |cause| {
        Err(compiler(StageFailure::Cancelled(cause)))
    })
}

fn authoring_failure(failure: AuthoringQueryFailure, point: &SourceRegion) -> DocumentFailure {
    match failure {
        AuthoringQueryFailure::ProjectedNodes(cause) => DocumentFailure::OutputLimit {
            cause,
            region: point.clone(),
        },
        AuthoringQueryFailure::Stopped(filament_exact::Stop::Cancelled { cause }) => {
            compiler(StageFailure::Cancelled(cause))
        }
        AuthoringQueryFailure::Stopped(stop) => DocumentFailure::AuthoringStopped {
            stop: Box::new(stop),
            region: point.clone(),
        },
    }
}

#[implements("FSpec-FR-303-AC-4", "FSpec-FR-303-AC-5", "FR-255-AC-72")]
fn checked_position(
    request: &DocumentPositionRequest,
    kind: AuthoringQueryKind,
    profile: &mut Option<PositionProfile>,
) -> Result<CheckedPosition, DocumentFailure> {
    let inputs = &request.inputs;
    let cancel = inputs.cancel();
    poll_cancel(cancel)?;
    if let Some(error) = &request.admission {
        return Err(DocumentFailure::Cst(error.clone()));
    }
    let source = inputs.source();
    if !source.text().is_char_boundary(request.byte_offset) {
        return Err(DocumentFailure::InvalidPosition {
            byte_offset: request.byte_offset,
        });
    }
    let observation = AuthoringObservation::new(
        source.clone(),
        request.byte_offset,
        kind,
        inputs.output_limits(),
        cancel.clone(),
    );
    let checked = inputs.check_for_authoring::<fsl_package::UseEmissionBudget>(&observation);
    let offset = u64::try_from(request.byte_offset).expect("admitted source offset fits u64");
    let point = SourceRegion::new(source.reference().clone(), offset, offset)
        .expect("equal bounds form a point");
    let (resolved, output) = observation
        .finish()
        .map_err(|failure| authoring_failure(failure, &point))?;
    *profile = resolved;
    let (output, checked) = match checked {
        Ok(Some(checked)) => (output, Some(checked.into_value())),
        Ok(None) => (AuthoringQueryOutput::Unavailable, None),
        Err(failure)
            if matches!(output, AuthoringQueryOutput::Unbound)
                && matches!(
                    failure.as_ref(),
                    StageFailure::Refused(_) | StageFailure::RefusedWithPayload(_, _)
                ) =>
        {
            (AuthoringQueryOutput::Unbound, None)
        }
        Err(failure) => {
            if let Some(diagnostics) = incomplete_diagnostics(&failure, source) {
                return Err(DocumentFailure::NoCheckedView {
                    diagnostics: diagnostics.to_vec(),
                });
            }
            return Err(match Arc::try_unwrap(failure) {
                Ok(failure) => compiler(failure),
                Err(retained) => DocumentFailure::PositionPreparation(retained),
            });
        }
    };
    Ok(CheckedPosition {
        output,
        checked,
        observation,
        point,
    })
}

fn incomplete_diagnostics<'a>(
    failure: &'a spine::FrontEndFailure,
    source: &Source,
) -> Option<&'a [fsl_cst::CompleteDiagnostic]> {
    let refusal = match failure {
        StageFailure::Refused(refusal) => refusal.as_ref(),
        StageFailure::RefusedWithPayload(refusal, _) => refusal.as_ref().as_ref(),
        _ => return None,
    };
    let diagnostics = match refusal {
        spine::CompileRefusal::Source(diagnostic) => std::slice::from_ref(diagnostic.as_ref()),
        spine::CompileRefusal::SourceDiagnostics { diagnostics } => diagnostics.as_slice(),
        _ => return None,
    };
    diagnostics
        .iter()
        .all(|diagnostic| {
            &diagnostic.source == source.identity()
                && matches!(diagnostic.phase, Phase::Lex | Phase::Parse)
        })
        .then_some(diagnostics)
}

#[implements("FSpec-FR-303-AC-2")]
pub(super) fn checked(
    request: &DocumentRequest,
    source: &Source,
) -> Result<CheckedUnit, DocumentFailure> {
    checked_with_selections(request, source, &request.inputs.temporal_selections)
}

#[implements("FSpec-FR-303-AC-2")]
fn checked_with_selections(
    request: &DocumentRequest,
    source: &Source,
    selections: &[TemporalClockSelection],
) -> Result<CheckedUnit, DocumentFailure> {
    let inputs = &request.inputs;
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        &inputs.cancel,
    );
    let route = fsl_replay_spine::route::route_ctx(&bounds, Default::default());
    let parsed = spine::parse_with_context(
        &ParseRequest {
            source: source.identity(),
            path: source.path(),
            bytes: source.text().as_bytes(),
        },
        inputs.limits.spine.source,
        &inputs.cancel,
        &request.parser.context,
    )
    .map_err(compiler)?
    .into_value();
    let models = spine::select(
        &parsed,
        &inputs.packages,
        inputs.limits.spine.model,
        &bounds,
        route.builder(),
    )
    .map_err(compiler)?
    .into_value();
    let mut options = UnitCheckOptions::new(
        inputs.package_name.clone(),
        &models,
        &inputs.dependencies,
        inputs.limits.spine,
        &bounds,
        route.builder(),
    );
    options.integer_division = inputs.integer_division;
    options.temporal_selections = selections;
    let subject = spine::CheckSubject {
        parsed: &parsed,
        execution_points: inputs.execution_points.as_ref(),
    };
    spine::check(subject, options)
        .map_err(compiler)
        .map(|unit| unit.into_value())
}

#[implements("FSpec-FR-303-AC-1", "FR-003-AC-9")]
pub(super) fn emitted(
    request: &DocumentRequest,
    source: &Source,
) -> Result<EmittedUnit, DocumentFailure> {
    emitted_with_selections(request, source, &request.inputs.temporal_selections)
}

#[implements("FSpec-FR-303-AC-1", "FR-003-AC-9")]
pub(super) fn emitted_formatted(
    request: &DocumentRequest,
    source: &Source,
    correspondence: &[FormatCorrespondence],
) -> Result<EmittedUnit, DocumentFailure> {
    let mut selections = request.inputs.temporal_selections.clone();
    for selection in &mut selections {
        if &selection.source != request.snapshot.source.reference() {
            continue;
        }
        let start = correspondence.iter().find_map(|token| {
            (token.original.start == selection.declaration_span.start)
                .then_some(token.formatted.start)
        });
        let end = correspondence.iter().find_map(|token| {
            (token.original.end == selection.declaration_span.end).then_some(token.formatted.end)
        });
        let (Some(start), Some(end)) = (start, end) else {
            return Err(DocumentFailure::Cst(
                fsl_cst::diagnostic::error_without_region(
                    source,
                    fsl_cst::CompleteCode::InvalidProjectionCorrespondence,
                    fsl_cst::CompleteCause::CorrespondenceLoss,
                    fsl_foundation::Phase::Format,
                    "formatter could not retain a selected temporal declaration's token boundaries",
                ),
            ));
        };
        selection.declaration_span = fsl_foundation::Span { start, end };
    }
    emitted_with_selections(request, source, &selections)
}

#[implements("FSpec-FR-303-AC-1", "FR-003-AC-9")]
fn emitted_with_selections(
    request: &DocumentRequest,
    source: &Source,
    selections: &[TemporalClockSelection],
) -> Result<EmittedUnit, DocumentFailure> {
    let checked = checked_with_selections(request, source, selections)?;
    spine::package_with_temporal_selections(
        &checked,
        selections,
        request.inputs.limits.spine.package,
        &request.inputs.cancel,
    )
    .map_err(compiler)
    .map(|unit| unit.into_value())
}

#[implements("FSpec-FR-303-AC-1", "FR-003-AC-9")]
pub(super) fn same_semantics(
    left: &EmittedUnit,
    right: &EmittedUnit,
) -> Result<bool, DocumentFailure> {
    if left.package().name() != right.package().name() {
        return Ok(false);
    }
    let project = |package: &EmittedUnit| {
        projection(package.package().bytes()).map_err(|_error| {
            DocumentFailure::Compiler(Box::new(StageFailure::Fault(InternalFault::new(
                "authoring",
                "emitted-semantic-graph-is-not-json",
            ))))
        })
    };
    Ok(project(left)? == project(right)?)
}

#[derive(Deserialize)]
struct Package<'a> {
    #[serde(borrow)]
    semantic_graph: &'a serde_json::value::RawValue,
}

#[implements("FSpec-FR-303-AC-1", "FR-003-AC-9")]
fn projection(bytes: &[u8]) -> Result<Vec<u8>, serde_json::Error> {
    let mut reader = serde_json::Deserializer::from_slice(bytes);
    reader.disable_recursion_limit();
    let package = Package::deserialize(serde_stacker::Deserializer::new(&mut reader))?;
    reader.end()?;
    let mut graph = serde_json::Deserializer::from_str(package.semantic_graph.get());
    graph.disable_recursion_limit();
    let mut result = Vec::new();
    Positionless(&mut result).deserialize(serde_stacker::Deserializer::new(&mut graph))?;
    graph.end()?;
    Ok(result)
}

struct Positionless<'a>(&'a mut Vec<u8>);
impl Positionless<'_> {
    fn scalar<T: serde::Serialize + ?Sized, E: Error>(self, value: &T) -> Result<(), E> {
        serde_json::to_writer(self.0, value).map_err(E::custom)
    }
}
impl<'de> DeserializeSeed<'de> for Positionless<'_> {
    type Value = ();
    fn deserialize<D: Deserializer<'de>>(self, reader: D) -> Result<(), D::Error> {
        reader.deserialize_any(self)
    }
}
impl<'de> Visitor<'de> for Positionless<'_> {
    type Value = ();
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a semantic graph value")
    }
    fn visit_unit<E: Error>(self) -> Result<(), E> {
        self.scalar(&())
    }
    fn visit_bool<E: Error>(self, value: bool) -> Result<(), E> {
        self.scalar(&value)
    }
    fn visit_i64<E: Error>(self, value: i64) -> Result<(), E> {
        self.scalar(&value)
    }
    fn visit_u64<E: Error>(self, value: u64) -> Result<(), E> {
        self.scalar(&value)
    }
    fn visit_f64<E: Error>(self, value: f64) -> Result<(), E> {
        self.scalar(&value)
    }
    fn visit_str<E: Error>(self, value: &str) -> Result<(), E> {
        self.scalar(value)
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut values: A) -> Result<(), A::Error> {
        self.0.push(b'[');
        while values.next_element_seed(Positionless(self.0))?.is_some() {
            self.0.push(b',');
        }
        self.0.push(b']');
        Ok(())
    }
    #[implements("FSpec-FR-303-AC-1", "FR-003-AC-9")]
    fn visit_map<A: MapAccess<'de>>(self, mut fields: A) -> Result<(), A::Error> {
        self.0.push(b'{');
        while let Some(name) = fields.next_key::<String>()? {
            if matches!(name.as_str(), "region" | "regions" | "span") {
                fields.next_value::<IgnoredAny>()?;
            } else {
                serde_json::to_writer(&mut *self.0, &name).map_err(A::Error::custom)?;
                self.0.push(b':');
                fields.next_value_seed(Positionless(self.0))?;
                self.0.push(b',');
            }
        }
        self.0.push(b'}');
        Ok(())
    }
}
