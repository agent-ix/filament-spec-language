// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request selection mapping owned by the clause rank (ADR-039).

use std::collections::BTreeMap;

use super::super::request::{
    canonical_function_arguments, exact_rational, invalid, lower_boundary, named,
    progress_assertion, snapshot_value, trace_binding, ClauseRequestParts,
    ClauseSelectionPartsKind, CoverWire, LowerBoundaryWire, SuppliedObservation, TemporalPosition,
    TemporalTraceParts,
};
use super::super::sample_position;
use super::super::{
    ClauseArgument, ClauseArgumentValue, ClauseRunRequest, ClauseRunSelection, OperationName,
    OverObject, ProgressLedger, TimedObservation, TimestampedCover, TimestampedMissingValuation,
    TimestampedObservation, TimestampedOrderKey, TimestampedWindow, TraceInput,
};
use crate::shared_wire::LocatedReason;
use filament_canonical::Node;
use filament_exact::Identifier;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{
    ClauseSelection, ClauseSelectionInput, ContextSide, DocumentRef, SelectedAnchor, SelectedObject,
};

#[ix_trace_rs::string_edge]
fn selection(
    selected: ClauseSelectionPartsKind,
    observations: &BTreeMap<String, SuppliedObservation>,
    ledger: Option<ProgressLedger>,
) -> Result<ClauseRunSelection, LocatedReason> {
    match selected {
        ClauseSelectionPartsKind::Clause(clause) => {
            let document = named(observations, &clause.observation)?;
            let input = match (document.format.as_str(), document.role.as_deref()) {
                ("filament.state.snapshot/v1", Some("current")) => {
                    if clause.parameters.is_some() {
                        return Err(invalid("parameters", "forbidden for current snapshot"));
                    }
                    ClauseSelectionInput::Current {
                        snapshot: document.reference.clone(),
                        self_object: clause.self_object,
                        anchor: clause
                            .anchor
                            .ok_or_else(|| invalid("anchor", "required for current snapshot"))?,
                    }
                }
                ("filament.state.snapshot/v1", Some("pre")) => {
                    if clause.anchor.is_some() {
                        return Err(invalid("anchor", "forbidden for pre snapshot"));
                    }
                    let parameters = clause
                        .parameters
                        .ok_or_else(|| invalid("parameters", "required for pre snapshot"))?
                        .iter()
                        .map(|(name, value)| {
                            let name = Identifier::new(name)
                                .map_err(|error| invalid("parameters", error.to_string()))?;
                            let document =
                                filament_canonical::read(value.get().as_bytes(), u64::MAX)
                                    .map_err(|error| invalid("parameters", error.to_string()))?;
                            Ok((name, snapshot_value(document.root())?))
                        })
                        .collect::<Result<BTreeMap<_, _>, LocatedReason>>()?;
                    ClauseSelectionInput::PreCall {
                        snapshot: document.reference.clone(),
                        self_object: clause.self_object,
                        parameters,
                    }
                }
                ("filament.state.invocation/v1", _) => {
                    if clause.self_object.is_some() {
                        return Err(invalid("self", "forbidden for invocation"));
                    }
                    if clause.anchor.is_some() {
                        return Err(invalid("anchor", "forbidden for invocation"));
                    }
                    if clause.parameters.is_some() {
                        return Err(invalid("parameters", "forbidden for invocation"));
                    }
                    ClauseSelectionInput::Invocation {
                        invocation: document.reference.clone(),
                    }
                }
                _ => return Err(invalid("observation", "unsupported observation role")),
            };
            let selection = ClauseSelection {
                name: clause.name,
                input,
            };
            if matches!(&selection.input, ClauseSelectionInput::Current { .. })
                && document.path.is_some()
            {
                Ok(ClauseRunSelection::ClauseWithPath {
                    selection,
                    snapshot_path: document.path.clone(),
                })
            } else {
                Ok(ClauseRunSelection::Clause(selection))
            }
        }
        ClauseSelectionPartsKind::Context {
            name,
            invocation,
            side,
        } => {
            let document = named(observations, &invocation)?;
            if document.format != "filament.state.invocation/v1" {
                return Err(invalid("invocation", "context requires an invocation"));
            }
            Ok(ClauseRunSelection::Clause(ClauseSelection {
                name,
                input: ClauseSelectionInput::Context {
                    invocation: document.reference.clone(),
                    side,
                },
            }))
        }
        ClauseSelectionPartsKind::Frame {
            operation,
            invocation,
        } => {
            let document = named(observations, &invocation)?;
            if document.format != "filament.state.invocation/v1" {
                return Err(invalid("invocation", "frame requires an invocation"));
            }
            let segments = operation.split("::").collect::<Vec<_>>();
            let [model, object, operation] = segments.as_slice() else {
                return Err(invalid("operation", "expected M::T::op"));
            };
            let name = |segment: &str| {
                Identifier::new(segment).map_err(|error| invalid("operation", error.to_string()))
            };
            Ok(ClauseRunSelection::Frame {
                operation: OperationName {
                    model: name(model)?,
                    object: name(object)?,
                    operation: name(operation)?,
                },
                invocation: document.reference.clone(),
            })
        }
        ClauseSelectionPartsKind::Function {
            name,
            arguments,
            snapshot,
        } => {
            let document = named(observations, &snapshot)?;
            if document.format != "filament.state.snapshot/v1"
                || document.role.as_deref() != Some("current")
            {
                return Err(invalid("snapshot", "function requires a current snapshot"));
            }
            let arguments = arguments
                .into_iter()
                .map(|(parameter, value)| {
                    let raw = value.get().to_owned();
                    let document = filament_canonical::read(value.get().as_bytes(), u64::MAX)
                        .map_err(|error| invalid("arguments.value", error.to_string()))?;
                    let value = document.root();
                    let parsed_integer = match value.node() {
                        Node::Number(number) => number.text().parse::<i64>().ok(),
                        _ => None,
                    };
                    let value = if let Some(integer) = parsed_integer {
                        ClauseArgumentValue::Integer(integer)
                    } else if let Some(reference) = value.get("reference").filter(|reference| {
                        matches!(reference.node(), Node::Object(object) if object.len() == 2
                            && reference.get("population").is_some()
                            && reference.get("key").is_some())
                            && matches!(value.node(), Node::Object(members) if members.len() == 1)
                    }) {
                        let population = match reference.get("population").map(|v| v.node()) {
                            Some(Node::String(value)) => value,
                            _ => {
                                return Err(invalid(
                                    "arguments.value.population",
                                    "expected string",
                                ));
                            }
                        };
                        let key = match reference.get("key").map(|v| v.node()) {
                            Some(Node::String(value)) => value,
                            _ => return Err(invalid("arguments.value.key", "expected string")),
                        };
                        ClauseArgumentValue::Reference {
                            population: PopulationKey::decode(population.to_owned()),
                            key: key.to_owned(),
                        }
                    } else if matches!(value.node(), Node::Object(_)) {
                        // FR-650: any other run value form, read against the
                        // parameter's declared type at the call.
                        ClauseArgumentValue::Form(
                            serde_json::from_str(&raw)
                                .map_err(|error| invalid("arguments.value", error.to_string()))?,
                        )
                    } else {
                        return Err(invalid(
                            "arguments.value",
                            "expected integer or a run value",
                        ));
                    };
                    Ok(ClauseArgument { parameter, value })
                })
                .collect::<Result<Vec<_>, LocatedReason>>()?;
            Ok(ClauseRunSelection::Function {
                name,
                arguments,
                snapshot: document.reference.clone(),
                snapshot_path: document.path.clone(),
            })
        }
        ClauseSelectionPartsKind::Temporal { name, trace, over } => {
            let document = |key: &str| -> Result<DocumentRef, LocatedReason> {
                let observation = named(observations, key)?;
                if observation.format != "filament.state.snapshot/v1"
                    || observation.role.as_deref() != Some("current")
                {
                    return Err(invalid(
                        "trace",
                        "temporal trace requires current snapshots",
                    ));
                }
                Ok(observation.reference.clone())
            };
            // A key names a snapshot, a sample is its own position.
            let position = |part: &TemporalPosition| match part {
                TemporalPosition::Key(key) => document(key),
                TemporalPosition::Sample(sample) => Ok(sample_position(sample)),
            };
            let positions = |parts: &[TemporalPosition]| -> Result<Vec<DocumentRef>, _> {
                parts.iter().map(position).collect()
            };
            let trace = match trace {
                TemporalTraceParts::Finite(parts) => TraceInput::Finite(positions(&parts)?),
                TemporalTraceParts::Lasso { prefix, repeat } => TraceInput::Lasso {
                    prefix: positions(&prefix)?,
                    repeat: positions(&repeat)?,
                },
                TemporalTraceParts::Progressed(parts) => TraceInput::Progressed {
                    trace: positions(&parts.positions)?,
                    progress: progress_assertion(&parts.progress)?,
                    lower_boundary: lower_boundary(parts.lower_boundary),
                    binding: trace_binding(parts.binding),
                },
                TemporalTraceParts::Model(parts) => TraceInput::Model {
                    initial: document(&parts.initial)?,
                    universes: parts
                        .universes
                        .iter()
                        .map(|key| document(key))
                        .collect::<Result<Vec<_>, _>>()?,
                    prefix: parts.prefix,
                    repeat: parts.repeat,
                    terminal_stutter: parts.terminal_stutter,
                    max_candidates: parts.max_candidates,
                },
                TemporalTraceParts::Timed(parts) => {
                    let timed_positions = |parts: &[(TemporalPosition, String)], member: &str| {
                        parts
                            .iter()
                            .enumerate()
                            .map(|(index, (part, stamp))| {
                                Ok(TimedObservation {
                                    document: position(part)?,
                                    stamp: exact_rational(
                                        stamp,
                                        &format!("{member}[{index}].stamp"),
                                    )?,
                                })
                            })
                            .collect::<Result<Vec<_>, LocatedReason>>()
                    };
                    TraceInput::Timed {
                        prefix: timed_positions(&parts.prefix, "trace.timed.prefix")?,
                        repeat: timed_positions(&parts.repeat, "trace.timed.loop")?,
                        period: parts
                            .period
                            .as_deref()
                            .map(|period| exact_rational(period, "trace.timed.period"))
                            .transpose()?,
                        through: parts
                            .through
                            .as_deref()
                            .map(|through| exact_rational(through, "trace.timed.through"))
                            .transpose()?,
                        binding: None,
                    }
                }
                TemporalTraceParts::Timestamped(parts) => {
                    let observations = parts
                        .observations
                        .iter()
                        .map(|(part, stamp, order_key)| {
                            Ok(TimestampedObservation {
                                document: position(part)?,
                                stamp: *stamp,
                                order_key: order_key.as_ref().map(|order| TimestampedOrderKey {
                                    authority: order.authority.clone(),
                                    key: order.key,
                                }),
                            })
                        })
                        .collect::<Result<Vec<_>, LocatedReason>>()?;
                    TraceInput::Timestamped {
                        observations,
                        progress: progress_assertion(&parts.progress)?,
                        window: Box::new(TimestampedWindow {
                            binding: Some(trace_binding(parts.binding)),
                            authoritative_origin: matches!(
                                parts.lower_boundary,
                                LowerBoundaryWire::AuthoritativeOrigin
                            ),
                            cover: parts.cover.map(|cover| match cover {
                                CoverWire::Exact => TimestampedCover::Exact,
                                CoverWire::Counter { uncertainty } => {
                                    TimestampedCover::Counter { uncertainty }
                                }
                                CoverWire::Bounded { uncertainty } => {
                                    TimestampedCover::Bounded { uncertainty }
                                }
                            }),
                            missing_valuations: parts
                                .missing
                                .iter()
                                .map(|missing| TimestampedMissingValuation {
                                    position: missing.position,
                                    atom: missing.atom,
                                })
                                .collect(),
                            late: *parts.late,
                        }),
                    }
                }
            };
            Ok(match over {
                Some((population, key)) => ClauseRunSelection::Temporal {
                    name,
                    trace,
                    over: OverObject {
                        population: PopulationKey::decode(population),
                        key,
                    },
                    ledger,
                },
                None => ClauseRunSelection::SampledTemporal {
                    name,
                    trace,
                    ledger,
                },
            })
        }
    }
}

/// FR-312's selection of one temporal clause run, reconstructed against the
/// named observation documents. It reads no source and no path.
///
/// # Errors
///
/// [`LocatedReason`] for a selection that names an unbound
/// observation or does not fit its role.
pub fn read_clause_selection(
    selected: ClauseSelectionPartsKind,
    observations: &BTreeMap<String, SuppliedObservation>,
    ledger: Option<ProgressLedger>,
) -> Result<ClauseRunSelection, LocatedReason> {
    selection(selected, observations, ledger)
}

/// Reconstruct a public-command clause request. Function arguments retain
/// their canonical objects and use the caller's supplied-value allowance
/// and cancellation handle; other selections keep their native reader.
///
/// # Errors
/// A malformed canonical argument, unbound observation or invalid selection.
#[ix_trace_rs::string_edge]
pub fn read_canonical_clause_run_request(
    parts: ClauseRequestParts,
    supplied: filament_semantic_value::supplied_stop::SuppliedLimits,
    cancel: filament_exact::Cancel,
) -> Result<ClauseRunRequest, LocatedReason> {
    let canonical = match &parts.selection {
        ClauseSelectionPartsKind::Function {
            name,
            arguments,
            snapshot,
        } => {
            let observation = named(&parts.observations, snapshot)?;
            if observation.format != "filament.state.snapshot/v1"
                || observation.role.as_deref() != Some("current")
            {
                return Err(invalid("snapshot", "function requires a current snapshot"));
            }
            let wire_arguments = canonical_function_arguments(arguments)?;
            Some(ClauseRunSelection::CanonicalFunction {
                name: name.clone(),
                arguments: wire_arguments,
                snapshot: observation.clone(),
                supplied,
                cancel,
            })
        }
        ClauseSelectionPartsKind::Clause(_)
        | ClauseSelectionPartsKind::Frame { .. }
        | ClauseSelectionPartsKind::Temporal { .. }
        | ClauseSelectionPartsKind::Context { .. } => None,
    };
    let mut request = read_clause_run_request(parts)?;
    if let Some(selection) = canonical {
        request.selection = selection;
    }
    Ok(request)
}

/// Reconstruct the FR-109 request from file-admitted, typed parts. The root
/// command adapter owns paths, byte ceilings and selected-file reads; this
/// function owns the FR-106 role and selection mapping and reads no path.
#[ix_trace_rs::string_edge]
pub fn read_clause_run_request(
    parts: ClauseRequestParts,
) -> Result<ClauseRunRequest, LocatedReason> {
    let selection = selection(parts.selection, &parts.observations, parts.ledger)?;
    let mut snapshots = BTreeMap::new();
    let mut invocations = BTreeMap::new();
    for observation in parts.observations.into_values() {
        match observation.format.as_str() {
            "filament.state.snapshot/v1" => {
                snapshots.insert(observation.reference, observation.bytes);
            }
            "filament.state.invocation/v1" => {
                invocations.insert(observation.reference, observation.bytes);
            }
            _ => return Err(invalid("observation", "unsupported document format")),
        }
    }
    Ok(ClauseRunRequest {
        source: parts.source,
        package_name: parts.package_name,
        packages: parts.packages,
        dependencies: parts.dependencies,
        snapshots,
        invocations,
        selection,
        limits: parts.limits,
        observation_limits: parts.observation_limits,
        accounting: parts.accounting,
        clocks: parts.clocks,
    })
}
