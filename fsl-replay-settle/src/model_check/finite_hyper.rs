// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked finite-population evaluation and settlement for FR-898.

use std::collections::BTreeSet;

use filament_exact::{FieldValue, OptionValue, Value, ValueType};
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{
    evaluate_finite_hyper, FiniteHyperOutcome, FinitePopulationError, FiniteQuantifier,
    FiniteTrace, FiniteTraceClosure, FiniteTracePopulation, FiniteTupleOutcome,
};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::{BackendId, RequestIndex, Setting};
use fsl_replay_base::model_check::finite_hyper_replay::data::vocabulary::PopulationDocument;
use fsl_replay_base::proof_result::InconclusiveCause;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_certificate_check::model_check::finite_hyper_replay::{
    reproduce_finite_hyper_refutation, FiniteHyperReplayFailure, FiniteHyperReplayRequest,
};
use fsl_semantics::check::CheckedFiniteHyperClause;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{admit_record_sample, PathStep};
use ix_trace_rs::implements;
use serde_json::Value as Json;

use crate::settle::TerminalRecordSettlement;
use crate::TerminalRecord;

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

/// A checked finite-population decision and its original false tuples, if any.
pub struct FiniteHyperSettlement {
    terminal: TerminalRecord,
    counterexample: Option<Json>,
    checked: bool,
}

impl FiniteHyperSettlement {
    /// Return the native result, original false tuples and completed replay status.
    pub fn into_parts(self) -> (TerminalRecord, Option<Json>, bool) {
        (self.terminal, self.counterexample, self.checked)
    }
}

/// A refusal before the finite-population item could settle.
pub enum FiniteHyperRefusal {
    /// The original population could not be admitted.
    Population {
        /// The member at fault, when available.
        pointer: Option<String>,
        /// The native admission failure.
        message: String,
    },
    /// Canonical value admission refused.
    Canonical(Box<fsl_replay_spine::spine::RunRefusal>),
    /// A native preparation or value expansion failure.
    Expansion(fsl_eval::simulation::ExpansionFailure),
    /// The original population exceeds the authored trace bound.
    RequiresBound {
        /// The authored bound.
        bound: u64,
        /// The observed trace count.
        found: usize,
    },
    /// The checked package or evaluator broke an invariant.
    Fault,
}

/// Evaluate the original occurrence against its admitted finite population.
/// Replay the exact false tuples only when requested.
///
/// # Errors
/// Preserves native admission refusals and checked evaluator faults.
#[implements("FR-898-AC-3", "FR-898-AC-4", "FR-898-AC-6")]
pub fn settle_finite_hyper(
    request_index: RequestIndex,
    request: &FiniteHyperReplayRequest<'_, '_>,
    evidence_mode: EvidenceMode,
    exec: &mut EvalContext<'_>,
) -> Result<FiniteHyperSettlement, FiniteHyperRefusal> {
    let package = request.source;
    let mut matching = package
        .checker_record()
        .finite_hyper_clauses()
        .iter()
        .filter(|clause| clause.occurrence() == Some(&request.claim));
    let clause = matching.next().ok_or(FiniteHyperRefusal::Fault)?;
    if matching.next().is_some() {
        return Err(FiniteHyperRefusal::Fault);
    }
    let Some(bytes) = request.binding.snapshots.get(&request.traces) else {
        return Err(FiniteHyperRefusal::Population {
            pointer: None,
            message: "selected finite trace population is not provisioned".to_owned(),
        });
    };
    let invalid_at = |pointer, message| {
        Err(FiniteHyperRefusal::Population {
            pointer: Some(pointer),
            message,
        })
    };
    let document = match serde_json::from_slice::<PopulationDocument>(bytes) {
        Ok(document) => document,
        Err(error) => return invalid_at(String::new(), error.to_string()),
    };
    if !population_header_is_valid(&document, record_type_name(package, clause.record())) {
        return invalid_at(
            String::new(),
            "finite trace population header is invalid".to_owned(),
        );
    }
    let expression = match package.checker_record().finite_hyper_expression(
        clause.name(),
        exec.bounds(),
        exec.builder(),
    ) {
        Ok(expression) => expression,
        Err(stop) => return Err(FiniteHyperRefusal::Expansion(stop.into())),
    };
    let Some(expression) = expression else {
        return Err(FiniteHyperRefusal::Fault);
    };
    let types = package.checked().scope().types();
    let enums = package.checked().scope().enums();
    let record_fields: Vec<_> = expression
        .term()
        .parameters()
        .iter()
        .map(|(name, field_type)| (name.clone(), field_type.clone()))
        .collect();
    let Some(fields_per_trace) = record_fields.len().checked_div(clause.quantifiers().len()) else {
        return Err(FiniteHyperRefusal::Fault);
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
            let canonical_record = match fsl_replay_spine::spine::admit_canonical_value_form(
                &state,
                &ValueType::Composite(clause.record().clone()),
                types,
                enums,
                exec.route(),
            ) {
                Ok(value) => value,
                Err(fsl_replay_spine::spine::CanonicalValueReadError::Defect(defect)) => {
                    return invalid_at(
                        format!("{state_pointer}{}", defect.path),
                        format!(
                            "finite trace record does not conform to the selected type: {}/{}",
                            defect.code, defect.cause
                        ),
                    );
                }
                Err(fsl_replay_spine::spine::CanonicalValueReadError::Fault(_)) => {
                    return Err(FiniteHyperRefusal::Fault);
                }
                Err(fsl_replay_spine::spine::CanonicalValueReadError::Refusal(refusal)) => {
                    return Err(FiniteHyperRefusal::Canonical(refusal));
                }
            };
            let Some(fields) = canonical_record
                .get("record")
                .and_then(|record| record.get("fields"))
                .filter(|fields| fields.is_object())
            else {
                return Err(FiniteHyperRefusal::Fault);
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
            let admitted = match admit_record_sample(
                types,
                clause.record(),
                &encoded_fields,
                exec.bounds(),
                exec.builder(),
            ) {
                Ok(value) => value,
                Err(fsl_semantics::model::observation::RecordFailure::Record(error)) => {
                    let pointer =
                        admission_pointer(&format!("{state_pointer}/fields"), &error.path);
                    let message = error.fields.get("message").cloned().unwrap_or_else(|| {
                        format!(
                            "admission refused: {}/{}",
                            error.catalog.code(),
                            error.catalog.cause()
                        )
                    });
                    return invalid_at(pointer, message);
                }
                Err(fsl_semantics::model::observation::RecordFailure::Stopped(stop)) => {
                    return Err(FiniteHyperRefusal::Expansion(stop.into()));
                }
            };
            let Value::Composite(admitted) = admitted else {
                return Err(FiniteHyperRefusal::Fault);
            };
            if admitted.declaration() != clause.record()
                || admitted.slots().len() != fields_per_trace
            {
                return Err(FiniteHyperRefusal::Fault);
            }
            let mut values = Vec::with_capacity(fields_per_trace);
            for (slot_index, (slot, (_, field_type))) in admitted
                .slots()
                .iter()
                .zip(record_fields.iter().take(fields_per_trace))
                .enumerate()
            {
                match slot {
                    FieldValue::Present(value) => {
                        match value.checked_copy(exec.bounds(), exec.builder()) {
                            Ok(value) => values.push(value),
                            Err(stop) => return Err(FiniteHyperRefusal::Expansion(stop.into())),
                        }
                    }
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
                                    filament_exact::Outcome::Stopped(stop) => {
                                        return Err(FiniteHyperRefusal::Expansion(stop.into()))
                                    }
                                },
                                Err(stop) => {
                                    return Err(FiniteHyperRefusal::Expansion(stop.into()))
                                }
                            }
                        }
                        _ => {
                            let Some((_, field_name)) = record_fields[slot_index].0.split_once('.')
                            else {
                                return Err(FiniteHyperRefusal::Fault);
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
        format!("{}:{}", request.traces.authority, request.traces.identity),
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
    let quantifiers = finite_quantifiers(clause);
    let mut stop_cause = None;
    let evaluated = evaluate_finite_hyper(&population, clause.bound(), &quantifiers, |selected| {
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
                            stop_cause = Some(stop_cause_from_kernel(exec, stop));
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
                exec,
            ) {
                Ok(evaluation) => evaluation,
                Err(failure) => {
                    let cause = match failure {
                        filament_eval::CallFailure::Cancelled(source) => interrupted_cause(source),
                        filament_eval::CallFailure::Supplied(stop) => match stop.cause {
                            filament_semantic_value::supplied_stop::SuppliedCause::Cancelled(
                                source,
                            ) => interrupted_cause(source),
                            _ => IncompleteCause::ResourceExhausted,
                        },
                        filament_eval::CallFailure::Storage { .. } => {
                            IncompleteCause::ResourceExhausted
                        }
                        _ => match exec.poll() {
                            Ok(()) => IncompleteCause::ResourceExhausted,
                            Err(record) => IncompleteCause::Stopped {
                                stop: record,
                            },
                        },
                    };
                    stop_cause = Some(cause);
                    return FiniteTupleOutcome::Incomplete;
                }
            };
            match evaluation.outcome {
                filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                    Value::Boolean(true),
                )) => {}
                filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                    Value::Boolean(false),
                )) => {
                    return FiniteTupleOutcome::False {
                        position: position as u64,
                    };
                }
                _ => return FiniteTupleOutcome::Incomplete,
            }
        }
        FiniteTupleOutcome::True
    });
    let backend = BackendId::new("en-1");
    let terminal = match evaluated {
        FiniteHyperOutcome::Proved => TerminalRecord::exhaustive(request_index, backend),
        FiniteHyperOutcome::Inconclusive => match stop_cause {
            Some(cause) => TerminalRecord::incomplete(request_index, backend, cause),
            None => TerminalRecord::inconclusive(
                request_index,
                backend,
                InconclusiveCause::TemporalIndeterminate,
            ),
        },
        FiniteHyperOutcome::RequiresBound { bound, found } => {
            return Err(FiniteHyperRefusal::RequiresBound { bound, found });
        }
        FiniteHyperOutcome::Refuted { false_tuples } => {
            let (terminal, checked) = if evidence_mode.is_checked() {
                match reproduce_finite_hyper_refutation(request, &false_tuples, exec) {
                    Ok(Some(reproduced)) => (
                        TerminalRecord::refuted_by_finite_hyper(
                            request_index,
                            backend,
                            &reproduced,
                        ),
                        true,
                    ),
                    Err(FiniteHyperReplayFailure::Refused(ReplayRefusal::Stopped(stop))) => {
                        let terminal = TerminalRecord::incomplete(
                            request_index,
                            backend,
                            IncompleteCause::Stopped {
                                stop,
                            },
                        );
                        return Ok(FiniteHyperSettlement {
                            terminal,
                            counterexample: None,
                            checked: false,
                        });
                    }
                    _ => return Err(FiniteHyperRefusal::Fault),
                }
            } else {
                (
                    crate::settling::checked_record_value(
                        request_index,
                        backend,
                        fsl_replay_base::proof_result::TerminalValue::Refuted,
                    ),
                    false,
                )
            };
            let counterexample = serde_json::json!({
                "false_tuples": false_tuples.iter().map(|tuple| serde_json::json!({
                    "traces": tuple.traces,
                    "position": tuple.position,
                })).collect::<Vec<_>>(),
            });
            return Ok(FiniteHyperSettlement {
                terminal,
                counterexample: Some(counterexample),
                checked,
            });
        }
    };
    Ok(FiniteHyperSettlement {
        terminal,
        counterexample: None,
        checked: false,
    })
}

fn interrupted_cause(cause: filament_exact::CancelCause) -> IncompleteCause {
    let stop = fsl_foundation::stop_record::StopRecord::from_kernel(
        filament_exact::Stop::Cancelled { cause },
        Setting::ModelCheckSpillMemoryCeilingBytes.name(),
    )
    .expect("a cancellation is a common stop");
    IncompleteCause::Stopped {
        stop: Box::new(stop),
    }
}

fn stop_cause_from_kernel(exec: &EvalContext<'_>, stop: filament_exact::Stop) -> IncompleteCause {
    exec.portable_stop(stop, None)
        .map(|record| IncompleteCause::Stopped {
            stop: record,
        })
        .unwrap_or(IncompleteCause::ResourceExhausted)
}

fn population_header_is_valid(document: &PopulationDocument, expected_record_type: String) -> bool {
    document.format == fsl_foundation::wire_format::WireFormat::TracePopulation.as_str()
        && matches!(document.closure.as_str(), "closed" | "open")
        && document.record_type == expected_record_type
}

fn finite_quantifiers(clause: &CheckedFiniteHyperClause) -> Vec<(FiniteQuantifier, String)> {
    clause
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
