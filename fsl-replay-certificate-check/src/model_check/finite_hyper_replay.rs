// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-898 finite-trace counterexample replay.

use filament_eval::FamilyOutcome;
use filament_exact::{
    Bounds, FieldValue, Integer, Needed, OptionValue, Outcome, PhysicalStop, Stop, StorageBudget,
    Value, ValueType,
};
use filament_semantic_value::declaration::{CompositeShape, ConstructionError, TypeEnvironment};
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::FiniteFalseTuple;
use fsl_semantics::check::{CheckedFiniteHyperClause, QuantifierKind};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;
use serde_json::Value as Json;

use crate::execute::refusal::ReplayRefusal;
use crate::model_check::replay::{fault, stop_refusal, ModelTraceRefusal};

pub(crate) mod checked_body;
mod data;
pub use data::{PopulationDocument, PopulationTrace};
use fsl_replay_base::model_check::finite_hyper_replay::vocabulary;
pub use vocabulary::FiniteHyperReplayRequest;

/// A native replay refusal or an invalid population.
#[derive(Debug, thiserror::Error)]
pub enum FiniteHyperReplayFailure {
    /// Input, evaluator or stop refusal.
    #[error(transparent)]
    Refused(#[from] ReplayRefusal),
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
/// Returns native input, stop, evaluator and population failures.
#[implements("FR-898-AC-6")]
pub fn replay_finite_hyper_refutation(
    request: &FiniteHyperReplayRequest<'_, '_>,
    counterexample: &[FiniteFalseTuple],
    ctx: &mut EvalContext<'_>,
) -> Result<bool, FiniteHyperReplayFailure> {
    poll(ctx)?;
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
        .finite_hyper_expression(clause.name(), ctx.bounds(), ctx.builder())
        .map_err(|stop| stop_refusal(ctx, stop))?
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
        poll(ctx)?;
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
            poll(ctx)?;
            let fields = state
                .get("fields")
                .and_then(Json::as_array)
                .ok_or_else(|| invalid("finite state is not a record"))?;
            let record = project_value(
                state,
                &ValueType::Composite(clause.record().clone()),
                types,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|stop| stop_refusal(ctx, stop))?;
            poll(ctx)?;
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
                let projected =
                    project_value(value, value_type, types, ctx.bounds(), ctx.builder())
                        .map_err(|stop| stop_refusal(ctx, stop))?;
                poll(ctx)?;
                values
                    .try_reserve(1)
                    .map_err(|_| fault("finite-record-values-reserve"))?;
                values.push(
                    projected.ok_or_else(|| invalid("finite record field has the wrong type"))?,
                );
            }
            records
                .try_reserve(1)
                .map_err(|_| fault("finite-trace-records-reserve"))?;
            records.push(values);
        }
        unique
            .try_reserve(1)
            .map_err(|_| fault("finite-unique-traces-reserve"))?;
        unique.push(index);
        projected
            .try_reserve(1)
            .map_err(|_| fault("finite-projected-traces-reserve"))?;
        projected.push(records);
    }
    if u64::try_from(unique.len()).map_or(true, |count| count > clause.bound()) {
        return Ok(false);
    }
    let truth = quantify(ctx, clause, unique.len(), |ctx, selected| {
        let length = selected
            .iter()
            .filter_map(|index| projected.get(*index))
            .map(Vec::len)
            .max()
            .unwrap_or(0);
        for position in 0..length {
            poll(ctx)?;
            let mut arguments = Vec::new();
            for index in selected {
                let Some(record) = projected.get(*index).and_then(|trace| trace.get(position))
                else {
                    return Ok(Truth::Incomplete);
                };
                arguments
                    .try_reserve(record.len())
                    .map_err(|_| fault("finite-arguments-reserve"))?;
                for value in record {
                    let copied = value
                        .checked_copy(ctx.bounds(), ctx.builder())
                        .map_err(|stop| stop_refusal(ctx, stop))?;
                    arguments.push(copied);
                }
            }
            let evaluation = checked_body::evaluate(
                request.source,
                &expression,
                arguments,
                &ObjectEnvironment::default(),
                ctx.exec_mut(),
            );
            poll(ctx)?;
            let evaluation = match evaluation {
                Ok(evaluation) => evaluation,
                Err(filament_eval::CallFailure::Cancelled(cause)) => {
                    return Err(crate::model_check::replay::cancelled(ctx, cause).into())
                }
                Err(filament_eval::CallFailure::Stopped(stop)) => {
                    return Err(ReplayRefusal::Stopped(stop).into())
                }
                Err(filament_eval::CallFailure::Fault(fault)) => {
                    return Err(ReplayRefusal::Fault(fault).into())
                }
                Err(_) => return Ok(Truth::Incomplete),
            };
            let stop_at = evaluation.stop;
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
                FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => {
                    return Err(match ctx.portable_stop(stop, stop_at.as_deref()) {
                        Ok(record) => ReplayRefusal::Stopped(record),
                        Err(_) => fault("a-finite-hyper-body-stops-or-completes"),
                    }
                    .into());
                }
                FamilyOutcome::Stopped(stop) => {
                    return Err(ReplayRefusal::Stopped(Box::new(stop)).into())
                }
                _ => return Ok(Truth::Incomplete),
            }
        }
        Ok(Truth::True)
    })?;
    poll(ctx)?;
    match truth {
        Truth::False(tuples) => Ok(tuples == counterexample),
        Truth::True | Truth::Incomplete => Ok(false),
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
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ReproducedFiniteHyperRefutation>, FiniteHyperReplayFailure> {
    Ok(
        replay_finite_hyper_refutation(request, counterexample, ctx)?.then(|| {
            ReproducedFiniteHyperRefutation {
                counterexample: counterexample.to_vec(),
            }
        }),
    )
}

fn invalid(reason: &'static str) -> ReplayRefusal {
    ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::HyperShape { reason }))
}

fn poll(ctx: &EvalContext<'_>) -> Result<(), ReplayRefusal> {
    ctx.poll().map_err(ReplayRefusal::Stopped)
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
    ctx: &mut EvalContext<'_>,
    clause: &CheckedFiniteHyperClause,
    count: usize,
    mut body: impl FnMut(&mut EvalContext<'_>, &[usize]) -> Result<Truth, FiniteHyperReplayFailure>,
) -> Result<Truth, FiniteHyperReplayFailure> {
    let mut selected = Vec::new();
    let mut stack: Vec<Prefix> = Vec::new();
    let mut result = None;
    loop {
        poll(ctx)?;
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
            result = Some(body(ctx, &selected)?);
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Value>, Stop> {
    enum Read<'a> {
        Value(&'a Json, &'a ValueType),
        Present(&'a ValueType),
        Record(&'a filament_exact::NodeKey, Vec<&'a str>),
    }
    // A form that does not conform reads as no value; any other stop is
    // carried.
    fn conforms<T>(result: Result<T, Stop>) -> Result<Option<T>, Stop> {
        match result {
            Ok(value) => Ok(Some(value)),
            Err(Stop::Semantic(_)) => Ok(None),
            Err(stop) => Err(stop),
        }
    }
    fn grow<T>(list: &mut Vec<T>) -> Result<(), Stop> {
        list.try_reserve(1).map_err(|_| {
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            })
        })
    }
    let mut work = Vec::new();
    grow(&mut work)?;
    work.push(Read::Value(value, value_type));
    let mut values = Vec::new();
    while let Some(read) = work.pop() {
        bounds.poll()?;
        match read {
            Read::Value(json, ty) => match (json.get("type").and_then(Json::as_str), ty) {
                (Some("boolean"), ValueType::Boolean) => {
                    let Some(boolean) = closed(json, &["type", "value"])
                        .and_then(|()| json.get("value"))
                        .and_then(Json::as_bool)
                    else {
                        return Ok(None);
                    };
                    grow(&mut values)?;
                    values.push(Value::Boolean(boolean));
                }
                (Some("integer"), ValueType::Integer | ValueType::Int(_)) => {
                    let Some(text) = closed(json, &["type", "value"])
                        .and_then(|()| json.get("value"))
                        .and_then(Json::as_str)
                    else {
                        return Ok(None);
                    };
                    // The canonical spelling is the only one admitted.
                    let Some(integer) = conforms(Integer::parse_canonical(text, bounds, storage))?
                    else {
                        return Ok(None);
                    };
                    if let ValueType::Int(range) = ty {
                        let contained = range
                            .try_contains_bounded(
                                &integer,
                                bounds.limits().integer_bits,
                                bounds.cancel(),
                            )
                            .map_err(checked_body::membership_stop)?;
                        if !contained {
                            return Ok(None);
                        }
                    }
                    grow(&mut values)?;
                    values.push(Value::Integer(integer));
                }
                (Some("string"), ValueType::String) => {
                    let Some(text) = closed(json, &["type", "value"])
                        .and_then(|()| json.get("value"))
                        .and_then(Json::as_str)
                    else {
                        return Ok(None);
                    };
                    let Some(string) = conforms(Value::string(text, bounds, storage))? else {
                        return Ok(None);
                    };
                    grow(&mut values)?;
                    values.push(string);
                }
                (Some("option"), ValueType::Option(payload)) => {
                    let Some(inner) =
                        closed(json, &["type", "value"]).and_then(|()| json.get("value"))
                    else {
                        return Ok(None);
                    };
                    if inner.is_null() {
                        let payload_type = payload.checked_copy(bounds, storage)?;
                        let none = match OptionValue::construct(payload_type, None, bounds, storage)
                        {
                            Outcome::Completed(none) => none,
                            Outcome::Stopped(stop) => {
                                return conforms::<Value>(Err(stop)).map(|_| None)
                            }
                        };
                        grow(&mut values)?;
                        values.push(none);
                    } else {
                        work.try_reserve(2).map_err(|_| {
                            Stop::Physical(PhysicalStop::Capacity {
                                requested: Needed::Unrepresentable,
                            })
                        })?;
                        work.push(Read::Present(payload));
                        work.push(Read::Value(inner, payload));
                    }
                }
                (Some("record"), ValueType::Composite(key)) => {
                    if closed(json, &["type", "name", "fields"]).is_none() {
                        return Ok(None);
                    }
                    let Some(declaration) = types.composite(key, bounds, storage)? else {
                        return Ok(None);
                    };
                    let CompositeShape::Record(fields) = declaration.shape() else {
                        return Ok(None);
                    };
                    let (Some(name), Some(declared)) = (
                        json.get("name").and_then(Json::as_str),
                        fsl_eval::simulation::model::run_declaration_name(key),
                    ) else {
                        return Ok(None);
                    };
                    if name != declared {
                        return Ok(None);
                    }
                    let Some(entries) = json.get("fields").and_then(Json::as_array) else {
                        return Ok(None);
                    };
                    if entries.len() != fields.len() {
                        return Ok(None);
                    }
                    for (entry, field) in entries.iter().zip(fields) {
                        bounds.poll()?;
                        let named = closed(entry, &["name", "value"])
                            .and_then(|()| entry.get("name"))
                            .and_then(Json::as_str);
                        if named != Some(field.name()) {
                            return Ok(None);
                        }
                    }
                    let mut names = Vec::new();
                    names.try_reserve(fields.len()).map_err(|_| {
                        Stop::Physical(PhysicalStop::Capacity {
                            requested: Needed::Unrepresentable,
                        })
                    })?;
                    names.extend(fields.iter().map(|field| field.name()));
                    work.try_reserve(entries.len().saturating_add(1))
                        .map_err(|_| {
                            Stop::Physical(PhysicalStop::Capacity {
                                requested: Needed::Unrepresentable,
                            })
                        })?;
                    work.push(Read::Record(key, names));
                    for (entry, field) in entries.iter().zip(fields).rev() {
                        let Some(value) = entry.get("value") else {
                            return Ok(None);
                        };
                        work.push(Read::Value(value, field.value_type()));
                    }
                }
                _ => return Ok(None),
            },
            Read::Present(payload) => {
                let Some(value) = values.pop() else {
                    return Ok(None);
                };
                let payload_type = payload.checked_copy(bounds, storage)?;
                let present =
                    match OptionValue::construct(payload_type, Some(value), bounds, storage) {
                        Outcome::Completed(present) => present,
                        Outcome::Stopped(stop) => {
                            return conforms::<Value>(Err(stop)).map(|_| None)
                        }
                    };
                values.push(present);
            }
            Read::Record(key, names) => {
                let Some(start) = values.len().checked_sub(names.len()) else {
                    return Ok(None);
                };
                let mut fields = Vec::new();
                fields.try_reserve(names.len()).map_err(|_| {
                    Stop::Physical(PhysicalStop::Capacity {
                        requested: Needed::Unrepresentable,
                    })
                })?;
                fields.extend(
                    names
                        .into_iter()
                        .zip(values.drain(start..))
                        .map(|(name, value)| (name, FieldValue::Present(value))),
                );
                let record = match types.record(key.clone(), fields, bounds, storage) {
                    Ok(record) => record,
                    Err(ConstructionError::Refused(_)) => return Ok(None),
                    Err(ConstructionError::Stopped(stop)) => {
                        return conforms::<Value>(Err(stop)).map(|_| None)
                    }
                };
                values.push(record);
            }
        }
    }
    if values.len() != 1 {
        return Ok(None);
    }
    Ok(values.pop())
}

/// A canonical value form carries exactly the named members.
fn closed(form: &Json, members: &[&str]) -> Option<()> {
    let object = form.as_object()?;
    (object.len() == members.len() && members.iter().all(|member| object.contains_key(*member)))
        .then_some(())
}
