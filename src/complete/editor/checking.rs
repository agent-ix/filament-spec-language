// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real front-end checking and position-independent comparison of its emissions.

use std::fmt;

use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::{diagnostic::StageFailure, Source};
use fsl_replay::spine::{self, CheckedUnit, EmittedUnit, ParseRequest, UnitCheckOptions};
use ix_trace_rs::implements;
use serde::{
    de::{DeserializeSeed, Error, IgnoredAny, MapAccess, SeqAccess, Visitor},
    Deserialize, Deserializer,
};

use super::{DocumentFailure, DocumentRequest, FormatCorrespondence};
use fsl_package_base::TemporalClockSelection;

fn compiler(failure: spine::FrontEndFailure) -> DocumentFailure {
    DocumentFailure::Compiler(Box::new(failure))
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
        &inputs.cancel,
    )
    .map_err(compiler)?
    .into_value();
    let mut options = UnitCheckOptions::new(
        inputs.package_name.clone(),
        &models,
        &inputs.dependencies,
        inputs.limits.spine,
        &inputs.cancel,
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
