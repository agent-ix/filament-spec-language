// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-898: evaluate a checked finite-hyperproperty over its request population.

use filament_exact::{FieldValue, OptionValue, Value, ValueType};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{
    evaluate_finite_hyper, FiniteHyperOutcome, FinitePopulationError, FiniteQuantifier,
    FiniteTrace, FiniteTraceClosure, FiniteTracePopulation, FiniteTupleOutcome,
};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_replay::settle::TerminalRecordSettlement;
use fsl_replay::{FiniteHyperReplayFailure, FiniteHyperReplayRequest, PopulationDocument};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use serde_json::Value as Json;
use std::collections::BTreeSet;

use super::{AnalyzeItem, EngineReport, FiniteHyperReport, Refusal, RunInput, SubjectBinding};
use crate::analyze::{AnalyzeLimits, ClaimItem, FiniteHyperItem};
use fsl_semantics::model::observation::{admit_record_sample, PathStep};
use ix_trace_rs::implements;

#[derive(Debug)]
struct FiniteRecord {
    values: Vec<Value>,
    source: Json,
}

impl PartialEq for FiniteRecord {
    fn eq(&self, other: &Self) -> bool {
        self.source == other.source
    }
}

#[ix_trace_rs::string_edge]
#[implements("FR-898-AC-3", "FR-898-AC-4", "FR-898-AC-6")]
#[implements("FR-898-AC-8")]
#[implements("FSpec-FR-191-AC-7")]
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
pub(super) fn item<'a>(
    analysis: &'a RunInput<'a>,
    binding: &SubjectBinding<'a>,
    item: &'a ClaimItem,
    form: &'a FiniteHyperItem,
    limits: &AnalyzeLimits,
) -> AnalyzeItem<'a> {
    let package = analysis.package;
    let request = item.clone();
    let request_index = item.request_index;
    let binding = binding.clone();
    let form = form.clone();
    let limits = *limits;
    AnalyzeItem::new(
        item.request_index,
        item.kind,
        crate::claim_family::claim_family(
            package,
            fsl_route::request::ItemKind::Formula,
            &item.claim,
        ),
        fsl_route::Mode::Bounded,
        crate::model_check::manifest::BACKEND_ID,
        move |cancel| {
            let root = limits.route_root(cancel);
            let mut exec = root.exec();
            let Some(reference) = request.options.traces.as_ref() else {
                return invalid_population(
                    None,
                    None,
                    None,
                    "finite trace population is not selected",
                );
            };
            let Some(bytes) = binding.snapshots.get(reference) else {
                return invalid_population(
                    Some(reference),
                    None,
                    None,
                    "selected finite trace population is not provisioned",
                );
            };
            let invalid_at = |pointer: String, message: String| {
                invalid_population(
                    Some(reference),
                    form.population_path.as_deref(),
                    Some(pointer),
                    message,
                )
            };
            let document = match serde_json::from_slice::<PopulationDocument>(bytes) {
                Ok(document) => document,
                Err(error) => return invalid_at(String::new(), error.to_string()),
            };
            if !population_header_is_valid(
                &document,
                record_type_name(package, form.clause.record()),
            ) {
                return invalid_at(
                    String::new(),
                    "finite trace population header is invalid".to_owned(),
                );
            }
            let expression = match package.checker_record().finite_hyper_expression(
                form.clause.name(),
                exec.bounds(),
                exec.builder(),
            ) {
                Ok(expression) => expression,
                Err(stop) => return stop_refusal(&exec, stop),
            };
            let Some(expression) = expression else {
                return EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                )));
            };
            let types = package.checked().scope().types();
            let enums = package.checked().scope().enums();
            let record_fields: Vec<_> = expression
                .term()
                .parameters()
                .iter()
                .map(|(name, field_type)| (name.clone(), field_type.clone()))
                .collect();
            let Some(fields_per_trace) = record_fields
                .len()
                .checked_div(form.clause.quantifiers().len())
            else {
                return EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                )));
            };
            let mut traces = Vec::with_capacity(document.traces.len());
            let mut identities = BTreeSet::new();
            for (trace_index, trace) in document.traces.into_iter().enumerate() {
                let named = trace.identity.clone();
                if named.is_empty() {
                    return invalid_at(
                        format!("/traces/{trace_index}/identity"),
                        "trace identity is empty".to_owned(),
                    );
                }
                if !identities.insert(named.clone()) {
                    return invalid_at(
                        format!("/traces/{trace_index}/identity"),
                        "trace identity is duplicated".to_owned(),
                    );
                }
                if trace.states.is_empty() {
                    return invalid_at(
                        format!("/traces/{trace_index}/states"),
                        "trace has no states".to_owned(),
                    );
                }
                let mut records = Vec::with_capacity(trace.states.len());
                for (state_index, state) in trace.states.into_iter().enumerate() {
                    let state_pointer = format!("/traces/{trace_index}/states/{state_index}");
                    if state.as_object().is_none() {
                        return invalid_at(
                            state_pointer,
                            "trace state must be a canonical record value".to_owned(),
                        );
                    }
                    let canonical_record = match fsl_replay::spine::admit_canonical_value_form(
                        &state,
                        &ValueType::Composite(form.clause.record().clone()),
                        types,
                        enums,
                        exec.route(),
                    ) {
                        Ok(value) => value,
                        Err(fsl_replay::spine::CanonicalValueReadError::Defect(defect)) => {
                            return invalid_at(
                                format!("{state_pointer}{}", defect.path),
                                format!(
                                    "finite trace record does not conform to the selected type: {}/{}",
                                    defect.code, defect.cause
                                ),
                            );
                        }
                        Err(fsl_replay::spine::CanonicalValueReadError::Fault(_)) => {
                            return EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                                "runtime_invariant",
                                "established-invariant-broken",
                            )));
                        }
                        Err(fsl_replay::spine::CanonicalValueReadError::Refusal(refusal)) => {
                            return EngineReport::Refused(canonical_read_refusal(*refusal));
                        }
                    };
                    let Some(fields) = canonical_record
                        .get("record")
                        .and_then(|record| record.get("fields"))
                        .filter(|fields| fields.is_object())
                    else {
                        return EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )));
                    };
                    let encoded_fields = match serde_json::to_vec(fields) {
                        Ok(bytes) => bytes,
                        Err(_) => {
                            return invalid_at(
                                format!("{state_pointer}/fields"),
                                "record fields cannot be serialized canonically".to_owned(),
                            );
                        }
                    };
                    let admitted =
                        match admit_record_sample(
                            types,
                            form.clause.record(),
                            &encoded_fields,
                            exec.bounds(),
                            exec.builder(),
                        ) {
                            Ok(value) => value,
                            Err(fsl_semantics::model::observation::RecordFailure::Record(error)) => {
                                let pointer = admission_pointer(
                                    &format!("{state_pointer}/fields"),
                                    &error.path,
                                );
                                let message =
                                    error.fields.get("message").cloned().unwrap_or_else(|| {
                                        format!(
                                            "admission refused: {}/{}",
                                            error.catalog.code(),
                                            error.catalog.cause()
                                        )
                                    });
                                return invalid_at(pointer, message);
                            }
                            Err(fsl_semantics::model::observation::RecordFailure::Stopped(stop)) => {
                                return stop_refusal(&exec, stop);
                            }
                        };
                    let Value::Composite(admitted) = admitted else {
                        return EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )));
                    };
                    if admitted.declaration() != form.clause.record()
                        || admitted.slots().len() != fields_per_trace
                    {
                        return EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )));
                    }
                    let mut values = Vec::with_capacity(fields_per_trace);
                    for (slot_index, (slot, (_, field_type))) in admitted
                        .slots()
                        .iter()
                        .zip(record_fields.iter().take(fields_per_trace))
                        .enumerate()
                    {
                        match slot {
                            FieldValue::Present(value) => match value.checked_copy(exec.bounds(), exec.builder()) {
                                Ok(value) => values.push(value),
                                Err(stop) => return stop_refusal(&exec, stop),
                            },
                            FieldValue::Absent | FieldValue::Null => match field_type {
                                ValueType::Option(payload) => {
                                    match payload.checked_copy(exec.bounds(), exec.builder()) {
                                        Ok(payload) => match OptionValue::construct(
                                            payload,
                                            None,
                                            exec.bounds(),
                                            exec.builder(),
                                        ) {
                                            filament_exact::Outcome::Completed(value) => values.push(value),
                                            filament_exact::Outcome::Stopped(stop) => return stop_refusal(&exec, stop),
                                        },
                                        Err(stop) => return stop_refusal(&exec, stop),
                                    }
                                }
                                _ => {
                                    let Some((_, field_name)) =
                                        record_fields[slot_index].0.split_once('.')
                                    else {
                                        return EngineReport::Refused(Refusal::Failed(
                                            CatalogCode::new(
                                                "runtime_invariant",
                                                "established-invariant-broken",
                                            ),
                                        ));
                                    };
                                    return invalid_at(
                                        format!(
                                            "{state_pointer}/record/fields/{}",
                                            pointer_escape(field_name)
                                        ),
                                        "required record field is absent or null".to_owned(),
                                    );
                                }
                            },
                        }
                    }
                    records.push(FiniteRecord {
                        values,
                        source: state,
                    });
                }
                traces.push(FiniteTrace {
                    identity: trace.identity,
                    records,
                });
            }
            let closure = if document.closure == "closed" {
                FiniteTraceClosure::Closed
            } else {
                FiniteTraceClosure::Open
            };
            let population = match FiniteTracePopulation::new(
                format!("{}:{}", reference.authority, reference.identity),
                document.record_type,
                closure,
                traces,
            ) {
                Ok(population) => population,
                Err(error) => {
                    let (pointer, message) = match error {
                        FinitePopulationError::EmptyTraceIdentity => (
                            "/traces".to_owned(),
                            "finite trace identity is empty".to_owned(),
                        ),
                        FinitePopulationError::EmptyTrace { .. } => (
                            "/traces".to_owned(),
                            "finite trace contains no states".to_owned(),
                        ),
                        FinitePopulationError::DuplicateTraceIdentity { index, .. } => (
                            format!("/traces/{index}/identity"),
                            "finite trace identity is duplicated".to_owned(),
                        ),
                    };
                    return invalid_at(pointer, message);
                }
            };
            let quantifiers = finite_quantifiers(&form);
            let mut stop_cause = None;
            let evaluated =
                evaluate_finite_hyper(&population, form.clause.bound(), &quantifiers, |selected| {
                    let max_positions = selected
                        .iter()
                        .map(|trace| trace.records.len())
                        .max()
                        .unwrap_or(0);
                    for position in 0..max_positions {
                        let mut arguments = Vec::with_capacity(record_fields.len());
                        let mut aligned = true;
                        for trace in selected {
                            let Some(record) = trace.records.get(position) else {
                                aligned = false;
                                break;
                            };
                            for value in &record.values {
                                match value.checked_copy(exec.bounds(), exec.builder()) {
                                    Ok(value) => arguments.push(value),
                                    Err(stop) => {
                                        stop_cause = Some(stop_cause_from_kernel(&exec, stop));
                                        return FiniteTupleOutcome::Incomplete;
                                    }
                                }
                            }
                        }
                        if !aligned {
                            return FiniteTupleOutcome::Incomplete;
                        }
                        let evaluation = match package.evaluate(
                            &expression,
                            arguments,
                            &ObjectEnvironment::default(),
                            &mut exec,
                        ) {
                            Ok(evaluation) => evaluation,
                            Err(failure) => {
                                let cause = match failure {
                                    filament_eval::CallFailure::Cancelled(source) => {
                                        crate::analyze::interrupted_cause(source)
                                    }
                                    filament_eval::CallFailure::Supplied(stop) => {
                                        match stop.cause {
                                            filament_semantic_value::supplied_stop::SuppliedCause::Cancelled(source) => {
                                                crate::analyze::interrupted_cause(source)
                                            }
                                            _ => fsl_replay::IncompleteCause::ResourceExhausted,
                                        }
                                    }
                                    filament_eval::CallFailure::Storage { .. } => {
                                        fsl_replay::IncompleteCause::ResourceExhausted
                                    }
                                    filament_eval::CallFailure::Stopped(stop) => {
                                        crate::analyze::stop_cause(&stop)
                                    }
                                    _ => match exec.poll() {
                                        Ok(()) => fsl_replay::IncompleteCause::ResourceExhausted,
                                        Err(record) => crate::analyze::stop_cause(&record),
                                    },
                                };
                                stop_cause = Some(cause);
                                return FiniteTupleOutcome::Incomplete;
                            }
                        };
                        match evaluation.outcome {
                            filament_eval::FamilyOutcome::Evaluated(
                                filament_exact::Outcome::Completed(Value::Boolean(true)),
                            ) => {}
                            filament_eval::FamilyOutcome::Evaluated(
                                filament_exact::Outcome::Completed(Value::Boolean(false)),
                            ) => {
                                return FiniteTupleOutcome::False {
                                    position: position as u64,
                                };
                            }
                            _ => return FiniteTupleOutcome::Incomplete,
                        }
                    }
                    FiniteTupleOutcome::True
                });
            let backend = fsl_foundation::BackendId::new(crate::model_check::manifest::BACKEND_ID);
            match evaluated {
                FiniteHyperOutcome::Proved => {
                    EngineReport::FiniteHyper(Box::new(FiniteHyperReport {
                        terminal: fsl_replay::TerminalRecord::exhaustive(request_index, backend),
                        counterexample: None,
                    }))
                }
                FiniteHyperOutcome::Inconclusive => {
                    EngineReport::FiniteHyper(Box::new(FiniteHyperReport {
                        terminal: match stop_cause {
                            Some(cause) => fsl_replay::TerminalRecord::incomplete(
                                request_index,
                                backend,
                                cause,
                            ),
                            None => fsl_replay::TerminalRecord::inconclusive(
                                request_index,
                                backend,
                                fsl_replay::InconclusiveCause::TemporalIndeterminate,
                            ),
                        },
                        counterexample: None,
                    }))
                }
                FiniteHyperOutcome::RequiresBound { bound, .. } => {
                    let found = population.traces.len();
                    EngineReport::Refused(Refusal::RequiresFiniteHyperBound { bound, found })
                }
                FiniteHyperOutcome::Refuted { false_tuples } => {
                    let replay_request = FiniteHyperReplayRequest {
                        source: package,
                        claim: request.claim.clone(),
                        binding: binding.clone(),
                        traces: reference.clone(),
                        accounting: limits.value,
                        cancel,
                    };
                    let reproduced = match fsl_replay::reproduce_finite_hyper_refutation(
                        &replay_request,
                        &false_tuples,
                        &mut exec,
                    ) {
                        Ok(Some(reproduced)) => reproduced,
                        Err(FiniteHyperReplayFailure::Refused(
                            fsl_replay::ReplayRefusal::Stopped(record),
                        )) => {
                            return EngineReport::FiniteHyper(Box::new(FiniteHyperReport {
                                terminal: fsl_replay::TerminalRecord::incomplete(
                                    request_index,
                                    backend,
                                    crate::analyze::stop_cause(&record),
                                ),
                                counterexample: None,
                            }));
                        }
                        _ => {
                            return EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                                "runtime_invariant",
                                "established-invariant-broken",
                            )))
                        }
                    };
                    let counterexample = serde_json::json!({
                        "false_tuples": false_tuples.iter().map(|tuple| serde_json::json!({
                            "traces": tuple.traces,
                            "position": tuple.position,
                        })).collect::<Vec<_>>(),
                    });
                    EngineReport::FiniteHyper(Box::new(FiniteHyperReport {
                        terminal: <fsl_replay::TerminalRecord as TerminalRecordSettlement>::refuted_by_finite_hyper(
                            request_index,
                            backend,
                            &reproduced,
                        ),
                        counterexample: Some(counterexample),
                    }))
                }
            }
        },
    )
    .at_claim(package, fsl_route::request::ItemKind::Formula, &item.claim)
}

fn stop_refusal(exec: &EvalContext<'_>, stop: filament_exact::Stop) -> EngineReport {
    match exec.portable_stop(stop, None) {
        Ok(record) => {
            EngineReport::Refused(Refusal::Incomplete(crate::analyze::stop_cause(&record)))
        }
        Err(_) => EngineReport::Refused(Refusal::Failed(CatalogCode::new(
            "runtime_invariant",
            "established-invariant-broken",
        ))),
    }
}

fn stop_cause_from_kernel(
    exec: &EvalContext<'_>,
    stop: filament_exact::Stop,
) -> fsl_replay::IncompleteCause {
    exec.portable_stop(stop, None)
        .map(|record| crate::analyze::stop_cause(&record))
        .unwrap_or(fsl_replay::IncompleteCause::ResourceExhausted)
}

fn population_header_is_valid(document: &PopulationDocument, expected_record_type: String) -> bool {
    document.format == fsl_foundation::wire_format::WireFormat::TracePopulation.as_str()
        && matches!(document.closure.as_str(), "closed" | "open")
        && document.record_type == expected_record_type
}

fn finite_quantifiers(form: &FiniteHyperItem) -> Vec<(FiniteQuantifier, String)> {
    form.clause
        .quantifiers()
        .iter()
        .map(|quantifier| {
            (
                match quantifier.kind {
                    fsl_semantics::check::QuantifierKind::Forall => FiniteQuantifier::Forall,
                    fsl_semantics::check::QuantifierKind::Exists => FiniteQuantifier::Exists,
                },
                quantifier.variable.clone(),
            )
        })
        .collect()
}

#[implements("FR-898-AC-8")]
fn canonical_read_refusal(refusal: fsl_replay::spine::RunRefusal) -> Refusal {
    use filament_semantic_value::catalog::Category;
    use fsl_replay::{DeclineCode, IncompleteCause, ProofRefusalCause};

    if let Some(source) = refusal.cancel_cause() {
        return Refusal::Incomplete(crate::analyze::interrupted_cause(source));
    }
    let refusal = match refusal {
        fsl_replay::spine::RunRefusal::Stopped(stop) => {
            return Refusal::Incomplete(IncompleteCause::Stopped { stop });
        }
        fsl_replay::spine::RunRefusal::KernelStop(stop) => {
            if let Some(requested) =
                fsl_replay_base::shared_wire::diagnostic::stop_allocation_bytes(&stop)
            {
                return Refusal::Allocation {
                    requested,
                    location: None,
                };
            }
            return Refusal::ReplayMaterialization(Box::new(
                fsl_replay::ReplayRefusal::ValueMaterialization(stop),
            ));
        }
        other => other,
    };

    let category = refusal.category();
    let code = refusal.code();
    let catalog = CatalogCode::new(
        code.as_str(),
        match category {
            Category::Unsupported => "unsupported-feature",
            Category::Incomplete => "resource-exhausted",
            Category::InternalFailure => "established-invariant-broken",
            _ => "invalid-input",
        },
    );

    match category {
        Category::Incomplete => Refusal::Incomplete(IncompleteCause::ResourceExhausted),
        Category::InternalFailure => match refusal {
            fsl_replay::spine::RunRefusal::Fault(fault) => Refusal::Failed(fault.catalog_code()),
            _ => Refusal::Failed(catalog),
        },
        Category::Unsupported => Refusal::Unsupported(catalog),
        _ => Refusal::Declined(
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(code),
            catalog,
        ),
    }
}

#[cfg(test)]
mod refusal_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-898-AC-8")]
    fn canonical_value_cancel_refusal_stays_incomplete() {
        let report = canonical_read_refusal(fsl_replay::spine::RunRefusal::Cancelled(
            filament_exact::CancelCause::Requested,
        ));
        assert!(matches!(
            report,
            Refusal::Incomplete(fsl_replay::IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ));
    }
}

fn record_type_name(
    package: &fsl_package::CheckedPackage,
    key: &filament_exact::NodeKey,
) -> String {
    package
        .checker_record()
        .semantic_graph()
        .node(key.clone())
        .and_then(|node| node.declaration())
        .map(|name| {
            name.iter()
                .map(|part| part.as_str())
                .collect::<Vec<_>>()
                .join("::")
        })
        .unwrap_or_default()
}

fn invalid_population_code() -> CatalogCode {
    CatalogCode::new("invalid_runtime_input", "invalid-value")
}

/// The FR-898 invalid population refusal, naming `trace` when one is at fault.
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
fn invalid_population(
    reference: Option<&fsl_semantics::model::observation::DocumentRef>,
    path: Option<&str>,
    pointer: Option<String>,
    message: impl Into<String>,
) -> EngineReport {
    let cause = fsl_replay::ProofRefusalCause::InvalidInput;
    let decline = fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput);
    let locus = pointer.map(|pointer| fsl_replay::OutcomeLocus::Document {
        document: reference.and_then(|reference| {
            fsl_foundation::source::provenance::RawSourceRef::new(
                reference.authority.clone(),
                reference.identity.clone(),
            )
            .ok()
        }),
        path: path.map(str::to_owned),
        member: pointer_member(&pointer),
        pointer,
        object: None,
    });
    let diagnostic = fsl_replay::OutcomeDiagnostic::new(
        Some(invalid_population_code().cause()),
        invalid_population_code().code(),
        locus,
        message,
    );
    EngineReport::Refused(Refusal::DeclinedWithOutcomeDiagnostic(
        cause,
        decline,
        invalid_population_code(),
        Box::new(diagnostic),
    ))
}

fn pointer_member(pointer: &str) -> Option<String> {
    let member = pointer.rsplit('/').next()?;
    (!member.is_empty()).then(|| member.replace("~1", "/").replace("~0", "~"))
}

fn pointer_escape(segment: &str) -> String {
    segment.replace('~', "~0").replace('/', "~1")
}

fn admission_pointer(root: &str, path: &[PathStep]) -> String {
    let mut pointer = root.to_owned();
    for step in path {
        match step {
            PathStep::Field(name) => {
                pointer.push('/');
                pointer.push_str(&pointer_escape(name));
            }
            PathStep::OptionValue => pointer.push_str("/option"),
            PathStep::Index(index) => {
                pointer.push('/');
                pointer.push_str(&index.to_string());
            }
        }
    }
    pointer
}
