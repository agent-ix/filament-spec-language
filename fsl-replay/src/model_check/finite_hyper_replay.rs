// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-898 finite-trace counterexample replay.

use filament_eval::FamilyOutcome;
use filament_exact::{Cancel, FieldValue, Integer, Meter, Outcome, Value, ValueType};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::hyper::FiniteFalseTuple;
use fsl_semantics::check::{CheckedFiniteHyperClause, QuantifierKind};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;
use serde_json::Value as Json;

use crate::certificate::subject::SubjectBinding;
use crate::execute::refusal::ReplayRefusal;
use crate::model_check::replay::ModelTraceRefusal;

pub(crate) mod checked_body;
mod data;
pub use data::{PopulationDocument, PopulationTrace};

/// Original inputs of one finite hyper claim. Semantic readings come only
/// from the selected occurrence in this checked owner.
pub struct FiniteHyperReplayRequest<'p, 'r> {
    /// Original checked source owner.
    pub source: &'p fsl_package::CheckedPackage,
    /// Complete authored claim occurrence.
    pub claim: OccurrenceKey,
    /// Original native document provision and bindings.
    pub binding: SubjectBinding<'p>,
    /// Original population document selection.
    pub traces: DocumentRef,
    /// Original scalar limits for the cumulative replay-stage meter.
    pub accounting: filament_exact::ScalarLimits,
    /// Original invocation cancellation handle.
    pub cancel: &'r Cancel,
}

/// A native replay refusal or an exact scalar accounting stop.
#[derive(Debug, thiserror::Error)]
pub enum FiniteHyperReplayFailure {
    /// Input, evaluator or cancellation refusal.
    #[error(transparent)]
    Refused(#[from] ReplayRefusal),
    /// The body exhausted its original scalar accounting limit.
    #[error("finite hyper body accounting stopped: {0:?}")]
    Accounting(filament_exact::Incomplete),
    /// The supplied population violates its record or trace identity contract.
    #[error("invalid_runtime_input/invalid-value at {pointer}")]
    Population {
        /// The member of the original population document that was refused.
        pointer: String,
        /// The trace identified at that member, when available.
        trace: Option<String>,
    },
}

/// Evidence that a finite-hyperproperty refutation reproduced against its
/// admitted population and checked body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReproducedFiniteHyperRefutation {
    counterexample: Vec<FiniteFalseTuple>,
}

impl ReproducedFiniteHyperRefutation {
    /// The exact witness tuples accepted by replay.
    pub fn counterexample(&self) -> &[FiniteFalseTuple] {
        &self.counterexample
    }
}

/// Independently read the checked claim and original population, accepting
/// only its exact falsifying trace identities and first positions.
///
/// # Errors
/// Returns native input, cancellation, evaluator and scalar limit failures.
#[implements("FR-898-AC-6")]
pub fn replay_finite_hyper_refutation(
    request: &FiniteHyperReplayRequest<'_, '_>,
    counterexample: &[FiniteFalseTuple],
) -> Result<bool, FiniteHyperReplayFailure> {
    poll(request)?;
    let mut matching = request
        .source
        .checker_record()
        .finite_hyper_clauses()
        .iter()
        .filter(|clause| clause.occurrence() == Some(&request.claim));
    let clause = matching
        .next()
        .ok_or_else(|| invalid("unknown finite hyper claim"))?;
    if matching.next().is_some() {
        return Err(invalid("ambiguous finite hyper claim").into());
    }
    let bytes = request
        .binding
        .snapshots
        .get(&request.traces)
        .ok_or_else(|| invalid("missing finite population document"))?;
    let population: PopulationDocument = serde_json::from_slice(bytes)
        .map_err(|_| invalid("malformed finite population document"))?;
    let record_name = request
        .source
        .checker_record()
        .semantic_graph()
        .node(clause.record().clone())
        .and_then(|node| node.declaration())
        .map(|name| {
            name.iter()
                .map(|part| part.as_str())
                .collect::<Vec<_>>()
                .join("::")
        })
        .ok_or_else(|| invalid("finite record declaration is absent"))?;
    if population.format != fsl_foundation::wire_format::WireFormat::TracePopulation.as_str()
        || population.record_type != record_name
        || !matches!(population.closure.as_str(), "closed" | "open")
    {
        return Err(invalid("finite population differs from checked record domain").into());
    }
    let expression = request
        .source
        .checker_record()
        .finite_hyper_expression(clause.name())
        .ok_or_else(|| invalid("finite claim expression is absent"))?;
    let parameters = expression.term().parameters();
    let depth = clause.quantifiers().len();
    let width = parameters
        .len()
        .checked_div(depth)
        .filter(|width| width.checked_mul(depth) == Some(parameters.len()))
        .ok_or_else(|| invalid("finite claim field parameters do not align"))?;
    let types = request.source.checked().scope().types();
    let mut unique: Vec<usize> = Vec::new();
    let mut projected: Vec<Vec<Vec<Value>>> = Vec::new();
    for (index, trace) in population.traces.iter().enumerate() {
        poll(request)?;
        if trace.identity.is_empty() || trace.states.is_empty() {
            return Err(invalid("finite trace identity or states are empty").into());
        }
        if unique
            .iter()
            .filter_map(|index| population.traces.get(*index))
            .any(|previous| previous.identity == trace.identity)
        {
            return Err(FiniteHyperReplayFailure::Population {
                pointer: format!("/traces/{index}/identity"),
                trace: Some(trace.identity.clone()),
            });
        }
        let mut records = Vec::new();
        for state in &trace.states {
            poll(request)?;
            let fields = state
                .get("fields")
                .and_then(Json::as_array)
                .ok_or_else(|| invalid("finite state is not a record"))?;
            let record = project_value(
                state,
                &ValueType::Composite(clause.record().clone()),
                types,
                request.cancel,
            );
            poll(request)?;
            record.ok_or_else(|| invalid("finite state does not conform to its checked record"))?;
            let mut values = Vec::new();
            for (qualified, value_type) in parameters.iter().take(width) {
                let (_, field) = qualified
                    .split_once('.')
                    .ok_or_else(|| invalid("finite expression field is not qualified"))?;
                let value = fields
                    .iter()
                    .find(|entry| entry.get("name").and_then(Json::as_str) == Some(field))
                    .and_then(|entry| entry.get("value"))
                    .ok_or_else(|| invalid("finite record field is absent"))?;
                let projected = project_value(value, value_type, types, request.cancel);
                poll(request)?;
                values.push(
                    projected.ok_or_else(|| invalid("finite record field has the wrong type"))?,
                );
            }
            records.push(values);
        }
        unique.push(index);
        projected.push(records);
    }
    if u64::try_from(unique.len()).map_or(true, |count| count > clause.bound()) {
        return Ok(false);
    }
    let mut accounting_stop = None;
    let mut meter = Meter::new(request.accounting).with_cancel(request.cancel.clone());
    let truth = quantify(request, clause, unique.len(), |selected| {
        let length = selected
            .iter()
            .filter_map(|index| projected.get(*index))
            .map(Vec::len)
            .max()
            .unwrap_or(0);
        for position in 0..length {
            poll(request)?;
            let mut arguments = Vec::new();
            for index in selected {
                let Some(record) = projected.get(*index).and_then(|trace| trace.get(position))
                else {
                    return Ok(Truth::Incomplete);
                };
                arguments.extend(record.iter().cloned());
            }
            let evaluation = checked_body::evaluate(
                request.source,
                &expression,
                arguments,
                &ObjectEnvironment::default(),
                &mut meter,
                request.cancel,
            );
            poll(request)?;
            let evaluation = match evaluation {
                Ok(evaluation) => evaluation,
                Err(filament_eval::CallFailure::Cancelled(cause)) => {
                    return Err(ReplayRefusal::Cancelled(cause).into())
                }
                Err(filament_eval::CallFailure::Fault(fault)) => {
                    return Err(ReplayRefusal::Fault(fault).into())
                }
                Err(_) => return Ok(Truth::Incomplete),
            };
            match evaluation.outcome {
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true))) => {}
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false))) => {
                    let traces = selected
                        .iter()
                        .map(|index| {
                            unique
                                .get(*index)
                                .and_then(|index| population.traces.get(*index))
                                .map(|trace| trace.identity.clone())
                                .ok_or_else(|| invalid("finite trace selection is absent"))
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    return Ok(Truth::False(vec![FiniteFalseTuple {
                        traces,
                        position: u64::try_from(position)
                            .map_err(|_| invalid("finite position is unrepresentable"))?,
                    }]));
                }
                FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
                    accounting_stop = Some(incomplete);
                    return Ok(Truth::Incomplete);
                }
                _ => return Ok(Truth::Incomplete),
            }
        }
        Ok(Truth::True)
    })?;
    poll(request)?;
    match truth {
        Truth::False(tuples) => Ok(tuples == counterexample),
        Truth::True => Ok(false),
        Truth::Incomplete => match accounting_stop {
            Some(incomplete) => Err(FiniteHyperReplayFailure::Accounting(incomplete)),
            None => Ok(false),
        },
    }
}

/// Replay a finite-hyperproperty refutation and return evidence only when the
/// supplied tuple identities and positions reproduce exactly.
///
/// # Errors
/// Returns the same native failures as [`replay_finite_hyper_refutation`].
#[implements("FR-898-AC-6")]
pub fn reproduce_finite_hyper_refutation(
    request: &FiniteHyperReplayRequest<'_, '_>,
    counterexample: &[FiniteFalseTuple],
) -> Result<Option<ReproducedFiniteHyperRefutation>, FiniteHyperReplayFailure> {
    Ok(
        replay_finite_hyper_refutation(request, counterexample)?.then(|| {
            ReproducedFiniteHyperRefutation {
                counterexample: counterexample.to_vec(),
            }
        }),
    )
}

fn invalid(reason: &'static str) -> ReplayRefusal {
    ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::HyperShape { reason }))
}

fn poll(request: &FiniteHyperReplayRequest<'_, '_>) -> Result<(), ReplayRefusal> {
    request.cancel.poll();
    match request.cancel.tripped() {
        Some(cause) => Err(ReplayRefusal::Cancelled(cause)),
        None => Ok(()),
    }
}

enum Truth {
    True,
    False(Vec<FiniteFalseTuple>),
    Incomplete,
}

/// One open subtree, with the next population member and its collected results.
struct Prefix {
    next: usize,
    incomplete: bool,
    witnesses: Vec<FiniteFalseTuple>,
}

#[implements("FR-898-AC-4", "FR-898-AC-5", "FR-898-AC-6")]
fn quantify(
    request: &FiniteHyperReplayRequest<'_, '_>,
    clause: &CheckedFiniteHyperClause,
    count: usize,
    mut body: impl FnMut(&[usize]) -> Result<Truth, FiniteHyperReplayFailure>,
) -> Result<Truth, FiniteHyperReplayFailure> {
    let mut selected = Vec::new();
    let mut stack: Vec<Prefix> = Vec::new();
    let mut result = None;
    loop {
        poll(request)?;
        if let Some(truth) = result.take() {
            let level = stack.len().checked_sub(1);
            let Some(frame) = stack.last_mut() else {
                return Ok(truth);
            };
            selected.pop();
            let kind = level
                .and_then(|level| clause.quantifiers().get(level))
                .ok_or_else(|| invalid("finite quantifier continuation is absent"))?
                .kind;
            match (kind, truth) {
                (QuantifierKind::Forall, Truth::False(tuples)) => {
                    stack.pop();
                    result = Some(Truth::False(tuples));
                    continue;
                }
                (QuantifierKind::Exists, Truth::True) => {
                    stack.pop();
                    result = Some(Truth::True);
                    continue;
                }
                (_, Truth::Incomplete) => frame.incomplete = true,
                (QuantifierKind::Exists, Truth::False(mut tuples)) => {
                    frame.witnesses.append(&mut tuples)
                }
                (QuantifierKind::Forall, Truth::True) => {}
            }
        }
        if selected.len() == clause.quantifiers().len() {
            result = Some(body(&selected)?);
            continue;
        }
        if stack.len() == selected.len() {
            stack.push(Prefix {
                next: 0,
                incomplete: false,
                witnesses: Vec::new(),
            });
        }
        let frame = stack
            .last_mut()
            .ok_or_else(|| invalid("finite continuation is absent"))?;
        if frame.next < count {
            selected.push(frame.next);
            frame.next += 1;
        } else {
            let kind = clause
                .quantifiers()
                .get(selected.len())
                .ok_or_else(|| invalid("finite quantifier is absent"))?
                .kind;
            let frame = stack
                .pop()
                .ok_or_else(|| invalid("finite continuation is absent"))?;
            result = Some(if frame.incomplete {
                Truth::Incomplete
            } else {
                match kind {
                    QuantifierKind::Forall => Truth::True,
                    QuantifierKind::Exists => Truth::False(frame.witnesses),
                }
            });
        }
    }
}

#[implements("FSpec-FR-739-AC-1")]
fn project_value(
    value: &Json,
    value_type: &ValueType,
    types: &TypeEnvironment,
    cancel: &Cancel,
) -> Option<Value> {
    enum Read<'a> {
        Value(&'a Json, &'a ValueType),
        Present(&'a ValueType),
        Record(&'a filament_exact::NodeKey, Vec<&'a str>),
    }
    let mut work = vec![Read::Value(value, value_type)];
    let mut values = Vec::new();
    while let Some(read) = work.pop() {
        if cancel.poll() {
            return None;
        }
        match read {
            Read::Value(json, ty) => match (json.get("type").and_then(Json::as_str), ty) {
                (Some("boolean"), ValueType::Boolean) => {
                    closed(json, &["type", "value"])?;
                    values.push(Value::Boolean(json.get("value")?.as_bool()?));
                }
                (Some("integer"), ValueType::Integer | ValueType::Int(_)) => {
                    closed(json, &["type", "value"])?;
                    let text = json.get("value")?.as_str()?;
                    let integer = text.parse::<Integer>().ok()?;
                    if integer.to_string() != text {
                        return None;
                    }
                    if let ValueType::Int(range) = ty {
                        if !range.contains(&integer) {
                            return None;
                        }
                    }
                    values.push(Value::Integer(integer));
                }
                (Some("string"), ValueType::String) => {
                    closed(json, &["type", "value"])?;
                    values.push(Value::String(json.get("value")?.as_str()?.to_owned()));
                }
                (Some("option"), ValueType::Option(payload)) => {
                    closed(json, &["type", "value"])?;
                    let inner = json.get("value")?;
                    if inner.is_null() {
                        values.push(filament_exact::OptionValue::none((**payload).clone()));
                    } else {
                        work.push(Read::Present(payload));
                        work.push(Read::Value(inner, payload));
                    }
                }
                (Some("record"), ValueType::Composite(key)) => {
                    closed(json, &["type", "name", "fields"])?;
                    let declaration = types.composite(key.clone())?;
                    let CompositeShape::Record(fields) = declaration.shape() else {
                        return None;
                    };
                    if json.get("name")?.as_str()?
                        != fsl_eval::simulation::model::run_declaration_name(key)?
                    {
                        return None;
                    }
                    let entries = json.get("fields")?.as_array()?;
                    if entries.len() != fields.len() {
                        return None;
                    }
                    for (entry, field) in entries.iter().zip(fields) {
                        closed(entry, &["name", "value"])?;
                        if entry.get("name")?.as_str()? != field.name() {
                            return None;
                        }
                    }
                    work.push(Read::Record(
                        key,
                        fields.iter().map(|field| field.name()).collect(),
                    ));
                    for (entry, field) in entries.iter().zip(fields).rev() {
                        work.push(Read::Value(entry.get("value")?, field.value_type()));
                    }
                }
                _ => return None,
            },
            Read::Present(payload) => {
                let value = values.pop()?;
                values.push(filament_exact::OptionValue::present(payload.clone(), value).ok()?);
            }
            Read::Record(key, names) => {
                let start = values.len().checked_sub(names.len())?;
                let fields = names
                    .into_iter()
                    .zip(values.split_off(start))
                    .map(|(name, value)| (name, FieldValue::Present(value)))
                    .collect();
                values.push(types.record(key.clone(), fields).ok()?);
            }
        }
    }
    if values.len() != 1 {
        return None;
    }
    values.pop()
}

/// A canonical value form carries exactly the named members.
fn closed(form: &Json, members: &[&str]) -> Option<()> {
    let object = form.as_object()?;
    (object.len() == members.len() && members.iter().all(|member| object.contains_key(*member)))
        .then_some(())
}
