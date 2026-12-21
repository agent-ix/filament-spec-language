// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-651: read several independent selections through the public run command.

use super::{
    output::NativeResult, prepare_run_bytes_with_sources, RequestOverrides, Result, RunCause,
    RunError, RunLimits, RunResult,
};
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};
use std::path::Path;

const FORMAT: &str = fsl_foundation::wire_format::WireFormat::RunItems.as_str();

enum ItemExecution {
    Run(Box<Result<RunResult>>),
    Batch {
        selection: Option<Box<fsl_replay::spine::ProgramBatchSelection>>,
        call_output: Option<CallOutput>,
    },
    ValueInvariants(Result<(Vec<Value>, u8)>),
    PopulationNotHeld(String),
}

struct CallOutput {
    item_limits: Box<fsl_analyze::analyze::AnalyzeLimits>,
    source: fsl_foundation::source::Source,
    function: String,
    requirements: Option<super::requirements::Requirements>,
    certification_override: Option<fsl_replay::CertificationPolicy>,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    extension_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
    output_admission: fsl_foundation::budget::OutputAdmission,
}

pub(super) struct ValueInvariantInput<'a> {
    pub(super) selection: &'a Value,
    pub(super) observations: &'a Value,
    pub(super) accounting: Option<&'a Value>,
    pub(super) observation_limits: Option<&'a Value>,
}

struct PreparedValueInvariants {
    compilation: fsl_replay::spine::ProgramCompilationRequest,
    request: fsl_replay::spine::ValueInvariantsBatchRequest,
}

/// FR-255: the `items` object carries only the four named members.
fn refuse_unknown_members(items: &serde_json::Map<String, Value>) -> Result<()> {
    match items.keys().find(|key| {
        ![
            "selections",
            "observations",
            "accounting",
            "observation_limits",
        ]
        .contains(&key.as_str())
    }) {
        Some(unknown) => Err(refused(unknown, "unknown items member")),
        None => Ok(()),
    }
}

#[implements("FR-1039-AC-16", "FR-1039-AC-21", "FR-100-AC-27", "FR-296-AC-5")]
#[implements("FR-651-AC-4")]
#[ix_trace_rs::string_edge]
pub(super) fn run_bytes(
    directory: &Path,
    bytes: &[u8],
    limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    settle: &super::settle::Settle<'_>,
    execution_backend: Option<filament_eval::ExecutionBackendChoice>,
    admitted_sources: &mut crate::Sources,
) -> Result<Option<RunResult>> {
    let mut request: Value = serde_json::from_slice(bytes).map_err(RunCause::Json)?;
    let Some(body) = request.get_mut("request").and_then(Value::as_object_mut) else {
        return Ok(None);
    };
    let Some(items) = body.remove("items") else {
        return Ok(None);
    };
    super::require_interpreter(execution_backend)?;
    if body.contains_key("call") || body.contains_key("clause") {
        return Err(refused(
            "items",
            "items is mutually exclusive with call and clause",
        ));
    }
    // FR-255 Behavior 16: each selection also refuses what its own route
    // does not apply.
    super::overrides::admit(super::overrides::RunRoute::Items, overrides)?;
    let Some(items) = items.as_object() else {
        return Err(refused("items", "expected an object"));
    };
    refuse_unknown_members(items)?;
    let Some(selections) = items.get("selections").and_then(Value::as_array) else {
        return Err(refused("selections", "expected a non-empty array"));
    };
    if selections.is_empty() {
        return Err(refused("selections", "must not be empty"));
    }
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        settle.cancel,
    );
    let route_ctx = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits::default(),
    );
    let observation_keys = items
        .get("observations")
        .and_then(Value::as_object)
        .map(|observations| {
            observations
                .keys()
                .map(String::as_str)
                .collect::<std::collections::BTreeSet<_>>()
        })
        .unwrap_or_default();
    let observations = items
        .get("observations")
        .cloned()
        .unwrap_or_else(|| json!({}));
    let mut normalized = Vec::with_capacity(selections.len());
    for (index, selection) in selections.iter().enumerate() {
        let Some(selection) = selection.as_object() else {
            return Err(refused("selections", "each selection must be an object"));
        };
        if selection.len() != 1 {
            return Err(refused(
                "selections",
                "each selection must have exactly one member",
            ));
        }
        let (kind, value) = selection.iter().next().expect("one member");
        if ![
            "call",
            "clause",
            "frame",
            "function",
            "temporal",
            "context",
            "value_invariants",
        ]
        .contains(&kind.as_str())
        {
            return Err(refused(
                "selections",
                format!("unknown selection member {kind}"),
            ));
        }
        if each_count(value) > 1 {
            return Err(refused(
                "each",
                "a selection can carry at most one population selector",
            ));
        }
        if kind == "value_invariants" {
            let Some(members) = value.as_object() else {
                return Err(refused("value_invariants", "expected an object"));
            };
            if members.contains_key("parameters") {
                return Err(refused(
                    "parameters",
                    "not valid for a value_invariants selection",
                ));
            }
            let valid_members = members.len() == 1 && members.contains_key("snapshot")
                || members.len() == 2
                    && members.contains_key("snapshot")
                    && members.contains_key("invocation");
            if !valid_members || members.values().any(|member| member.as_str().is_none()) {
                return Err(refused(
                    "value_invariants",
                    "expected snapshot and optional invocation string members",
                ));
            }
        } else if kind == "context" {
            let Some(members) = value.as_object() else {
                return Err(refused("context", "expected an object"));
            };
            if members.len() != 3
                || !["name", "invocation", "side"]
                    .iter()
                    .all(|member| members.get(*member).is_some_and(Value::is_string))
            {
                return Err(refused(
                    "context",
                    "expected name, invocation and side string members",
                ));
            }
            if !matches!(
                members.get("side").and_then(Value::as_str),
                Some("pre" | "post")
            ) {
                return Err(refused("side", "expected `pre` or `post`"));
            }
        }
        let mut decoded = value.clone();
        if find_selector_for(kind, &decoded).is_some() {
            set_selector_reference(
                kind,
                &mut decoded,
                json!({"population": "ix://request-preflight/placeholder", "key": "placeholder"}),
            )?;
        }
        if kind == "call" {
            serde_json::from_value::<super::wire::Call>(decoded)
                .map_err(|error| refused("selections", error.to_string()))?;
        } else if kind != "value_invariants" {
            serde_json::from_value::<fsl_replay_spine::spine::ClauseRunSelectionWire>(
                json!({kind: decoded}),
            )
            .map_err(|error| refused("selections", error.to_string()))?;
        }
        let observation = match kind.as_str() {
            "clause" => value.get("observation").and_then(Value::as_str),
            "context" | "frame" => value.get("invocation").and_then(Value::as_str),
            "call" | "function" => value.get("snapshot").and_then(Value::as_str),
            "value_invariants" => value.get("snapshot").and_then(Value::as_str),
            _ => None,
        };
        if kind == "value_invariants" {
            for member in ["snapshot", "invocation"] {
                if let Some(observation) = value.get(member).and_then(Value::as_str) {
                    if !observation_keys.contains(observation) {
                        return Err(refused(observation, "observation key is not present"));
                    }
                }
            }
        } else if let Some(observation) = observation {
            if !observation_keys.contains(observation) {
                return Err(refused(observation, "observation key is not present"));
            }
        }
        // FR-652 distinguishes a missing observation key from a key that
        // names the wrong document kind. Check the named bytes before any
        // program compilation so an invocation/snapshot swap is a request
        // refusal, never a later admission result.
        for (member, expected) in match kind.as_str() {
            "context" => vec![("invocation", "filament.state.invocation/v1")],
            "value_invariants" => {
                let mut expected = vec![("snapshot", "filament.state.snapshot/v1")];
                if value.get("invocation").is_some() {
                    expected.push(("invocation", "filament.state.invocation/v1"));
                }
                expected
            }
            _ => Vec::new(),
        } {
            let key = value
                .get(member)
                .and_then(Value::as_str)
                .expect("validated member");
            let file = observations
                .get(key)
                .and_then(Value::as_str)
                .ok_or_else(|| refused(key, "observation key is not present"))?;
            let bytes = super::read_file(&directory.join(file), limits.dependent_bytes)?;
            let document: Value = serde_json::from_slice(&bytes).map_err(RunCause::Json)?;
            if document.get("format").and_then(Value::as_str) != Some(expected) {
                return Err(refused(member, format!("expected a {expected} document")));
            }
        }
        normalized.push((index, kind.clone(), value.clone()));
    }

    let accounting = items.get("accounting").cloned();
    let observation_limits = items.get("observation_limits").cloned();
    let mut expanded = Vec::<(usize, String, Value, Option<Value>, Option<String>)>::new();
    let mut population_parameters = std::collections::BTreeMap::new();
    let mut selection_counts = Vec::with_capacity(normalized.len());
    for (index, kind, value) in normalized {
        let selector = find_selector_for(&kind, &value).map(str::to_owned);
        if selector.is_some() && matches!(kind.as_str(), "call" | "function") {
            let parameter = value
                .get("arguments")
                .and_then(Value::as_array)
                .and_then(|arguments| {
                    arguments.iter().find(|argument| {
                        argument
                            .get("value")
                            .and_then(|value| value.get("each"))
                            .is_some()
                    })
                })
                .and_then(|argument| argument.get("parameter"))
                .and_then(Value::as_str)
                .ok_or_else(|| refused("parameter", "a selected argument names its parameter"))?;
            population_parameters.insert(index, parameter.to_owned());
        }
        if selector.is_some()
            && !matches!(kind.as_str(), "clause" | "temporal" | "call" | "function")
        {
            return Err(refused(
                "each",
                "selector is not valid in this selection position",
            ));
        }
        if let Some(population) = selector {
            let observation_key = selector_observation(&kind, &value)
                .ok_or_else(|| refused("observation", "required for a population selector"))?;
            let file = observations
                .get(observation_key)
                .and_then(Value::as_str)
                .ok_or_else(|| refused(observation_key, "observation key is not present"))?;
            let bytes = super::read_file(&directory.join(file), limits.dependent_bytes)?;
            let snapshot: Value = serde_json::from_slice(&bytes).map_err(RunCause::Json)?;
            let population_entry = snapshot
                .get("populations")
                .and_then(Value::as_array)
                .and_then(|populations| {
                    populations.iter().find(|entry| {
                        entry.get("population").and_then(Value::as_str) == Some(population.as_str())
                    })
                });
            let objects = population_entry
                .and_then(|entry| entry.get("objects"))
                .and_then(Value::as_array);
            if let Some(objects) = objects {
                let mut expanded_count = 0;
                for object in objects {
                    let Some(key) = object.get("key").and_then(Value::as_str) else {
                        continue;
                    };
                    let mut selected_value = value.clone();
                    set_selector_reference(
                        &kind,
                        &mut selected_value,
                        json!({"population": &population, "key": key}),
                    )?;
                    expanded.push((
                        index,
                        kind.clone(),
                        selected_value,
                        Some(json!({"population": &population, "key": key})),
                        None,
                    ));
                    expanded_count += 1;
                }
                selection_counts.push(json!({"index": index, "expanded": expanded_count}));
            } else {
                expanded.push((index, kind.clone(), value, None, Some(population)));
                selection_counts.push(json!({"index": index, "expanded": 1}));
            }
        } else {
            if contains_each(&value) {
                return Err(refused(
                    "each",
                    "selector is not valid in this selection position",
                ));
            }
            expanded.push((index, kind.clone(), value, None, None));
            selection_counts.push(json!({"index": index, "expanded": 1}));
        }
    }

    let mut prepared = Vec::with_capacity(expanded.len());
    // FR-1039-AC-16: a package the selections run over is read once.
    let admission = super::package_run::AdmissionCache::default();
    let mut compilation = None;
    for (index, kind, value, object, missing_population) in expanded {
        if let Some(population) = missing_population {
            prepared.push((index, object, ItemExecution::PopulationNotHeld(population)));
            continue;
        }
        let mut single = request.clone();
        let single_body = single
            .get_mut("request")
            .and_then(Value::as_object_mut)
            .expect("request object was checked");
        if kind == "call" {
            let mut call = value
                .as_object()
                .cloned()
                .ok_or_else(|| refused("call", "expected a call object"))?;
            if let Some(accounting) = accounting.clone() {
                call.entry("accounting".to_owned()).or_insert(accounting);
            }
            // FR-650-AC-15: a call selection's `snapshot` names an
            // observation key of the items request; the run reads the
            // snapshot file that key names.
            if let Some(key) = call.get("snapshot").and_then(Value::as_str) {
                let file = observations
                    .get(key)
                    .and_then(Value::as_str)
                    .ok_or_else(|| refused(key, "observation key is not present"))?
                    .to_owned();
                call.insert("snapshot".to_owned(), Value::String(file));
            }
            single_body.insert("call".to_owned(), Value::Object(call));
        } else if kind != "value_invariants" {
            let mut clause = Map::new();
            let selection = json!({kind.clone(): value});
            clause.insert("selection".to_owned(), selection);
            clause.insert("observations".to_owned(), observations.clone());
            if let Some(accounting) = accounting.clone() {
                clause.insert("accounting".to_owned(), accounting);
            }
            if let Some(limits) = observation_limits.clone() {
                clause.insert("observation_limits".to_owned(), limits);
            }
            single_body.insert("clause".to_owned(), Value::Object(clause));
        }
        let single_bytes = serde_json::to_vec(&single).map_err(RunCause::Json)?;
        let execution = if kind == "value_invariants" {
            let input = ValueInvariantInput {
                selection: &value,
                observations: &observations,
                accounting: accounting.as_ref(),
                observation_limits: observation_limits.as_ref(),
            };
            let parsed: super::wire::Request =
                super::request_with_overrides(&single_bytes, overrides)?;
            if let Some(package) = &parsed.package {
                // FR-940: the package route runs from the admitted package's
                // own facts through the same selection, admission and
                // accounting; no source is read or compiled.
                let prepared = super::package_run::prepare_value_invariants(
                    directory,
                    &parsed,
                    package,
                    limits.dependent_bytes,
                    overrides,
                    &input,
                    settle.cancel,
                )?;
                let (result, package_id) = super::package_run::execute_value_invariants(prepared)?;
                ItemExecution::ValueInvariants(value_invariant_items(
                    result,
                    Some(&package_id),
                    Some(value_invariant_output_owner(input.accounting, overrides)?),
                    &route_ctx,
                ))
            } else {
                let prepared = prepare_value_invariants(
                    directory,
                    &single_bytes,
                    limits.dependent_bytes,
                    overrides,
                    input,
                    settle.cancel,
                )?;
                set_compilation(&mut compilation, prepared.compilation)?;
                ItemExecution::Batch {
                    selection: Some(Box::new(
                        fsl_replay::spine::ProgramBatchSelection::ValueInvariants(Box::new(
                            prepared.request,
                        )),
                    )),
                    call_output: None,
                }
            }
        } else {
            match prepare_run_bytes_with_sources(
                directory,
                &single_bytes,
                limits.dependent_bytes,
                overrides,
                admitted_sources,
                Some(&admission),
                fsl_replay::ExecutionBackendChoice::Interpreter,
                settle.cancel,
            ) {
                Ok(super::PreparedRun::Clause(request)) => {
                    let mut request = *request.into_request();
                    if let (Some(parameter), Some(object)) =
                        (population_parameters.get(&index), object.as_ref())
                    {
                        let fsl_replay_spine::spine::ClauseRunSelection::CanonicalFunction {
                            arguments,
                            ..
                        } = &mut request.selection
                        else {
                            return Err(refused(
                                "function",
                                "an expanded function has canonical arguments",
                            ));
                        };
                        bind_population_wire_argument(arguments, parameter, object)?;
                    }
                    let candidate = compilation_from_clause(&request)?;
                    set_compilation(&mut compilation, candidate)?;
                    ItemExecution::Batch {
                        selection: Some(Box::new(
                            fsl_replay::spine::ProgramBatchSelection::Clause(Box::new(request)),
                        )),
                        call_output: None,
                    }
                }
                Ok(super::PreparedRun::Function(mut prepared_function)) => {
                    let requirements = prepared_function.requirements().cloned();
                    let certification_override = prepared_function.certification_override();
                    let extension_catalog = prepared_function.take_extension_catalog();
                    let mut input = prepared_function.into_input();
                    if let (Some(parameter), Some(object)) =
                        (population_parameters.get(&index), object.as_ref())
                    {
                        bind_population_argument(&mut input.call, parameter, object)?;
                    }
                    let candidate = compilation_from_function(&input, overrides.spine_limits());
                    set_compilation(&mut compilation, candidate)?;
                    let call_output = Some(CallOutput {
                        item_limits: Box::new(super::overrides::item_limits(overrides)),
                        source: input.source.clone(),
                        function: input.call.function.clone(),
                        requirements: requirements.clone(),
                        certification_override,
                        packages: input.packages.clone(),
                        extension_catalog,
                        output_admission: super::package_run::output_owner(
                            super::overrides::stated_emit(overrides).unwrap_or_else(|| {
                                fsl_replay::spine::PackageEmissionLimits::default().output_bytes
                            }),
                        ),
                    });
                    ItemExecution::Batch {
                        selection: Some(Box::new(fsl_replay::spine::ProgramBatchSelection::Call {
                            call: Box::new(input.call),
                            include_requirements: requirements.is_some(),
                        })),
                        call_output,
                    }
                }
                Ok(super::PreparedRun::TlLowering(_)) => {
                    return Err(refused(
                        "items.selections",
                        "tl_lowering is not an item selection",
                    ));
                }
                Ok(super::PreparedRun::Package(mut package)) => {
                    // FR-1039: each selection executes from the admitted
                    // package bytes. The package route owns admission and
                    // evaluation; this batch layer only preserves selection
                    // order and result framing.
                    if let (Some(parameter), Some(object)) =
                        (population_parameters.get(&index), object.as_ref())
                    {
                        package.bind_population_argument(parameter, selected_object(object)?)?;
                    }
                    ItemExecution::Run(Box::new(super::package_run::execute_with_settle(
                        *package, settle,
                    )))
                }
                Ok(super::PreparedRun::ModelBasedTest(_)) => {
                    return Err(refused(
                        "model_based_test",
                        "model_based_test is not an item selection",
                    ));
                }
                Ok(super::PreparedRun::RefinementTransfer(_)) => {
                    return Err(refused(
                        "items.selections",
                        "refinement_transfer is not an item selection",
                    ));
                }
                Err(cause) => return Err(cause),
            }
        };
        // Package selections execute here. Stop before admitting another
        // selection, then settle the prepared prefix in its original order
        // so a prior internal failure still wins.
        let stopped = matches!(&execution, ItemExecution::ValueInvariants(Err(cause))
            if whole_request_failure(cause));
        prepared.push((index, object, execution));
        if stopped {
            break;
        }
    }

    let mut batch_slots = Vec::new();
    let mut batch_selections = Vec::new();
    let mut batch_source = None;
    for (slot, (_, _, execution)) in prepared.iter_mut().enumerate() {
        if let ItemExecution::Batch {
            selection,
            call_output,
        } = execution
        {
            if let Some(batch_selection) = selection.take() {
                if batch_source.is_none() {
                    batch_source = call_output
                        .as_ref()
                        .map(|output| {
                            (
                                output.source.identity().clone(),
                                output.source.path().to_owned(),
                            )
                        })
                        .or_else(|| {
                            compilation
                                .as_ref()
                                .map(|source| (source.source.clone(), source.path.clone()))
                        });
                }
                let clause_selection = match batch_selection.as_ref() {
                    fsl_replay::spine::ProgramBatchSelection::Clause(request) => {
                        Some(request.selection.clone())
                    }
                    _ => None,
                };
                let clause_output_owner = match batch_selection.as_ref() {
                    fsl_replay::spine::ProgramBatchSelection::Clause(request) => {
                        Some(super::package_run::output_owner(
                            fsl_package_base::internal::emit_limit_values(
                                &super::overrides::item_limits(overrides).subject.emit,
                            )
                            .0,
                        ))
                    }
                    _ => None,
                };
                let clause_accounting = match batch_selection.as_ref() {
                    fsl_replay::spine::ProgramBatchSelection::Clause(request) => {
                        Some(request.accounting)
                    }
                    _ => None,
                };
                batch_slots.push((
                    slot,
                    call_output.take(),
                    clause_selection,
                    clause_output_owner,
                    clause_accounting,
                ));
                batch_selections.push(*batch_selection);
            }
        }
    }
    if !batch_selections.is_empty() {
        let compilation = compilation.ok_or(RunCause::ItemsFault)?;
        let batch = fsl_replay::spine::run_program_batch_with_cancel(
            compilation,
            batch_selections,
            settle.cancel,
        )
        .map_err(|error| match error {
            fsl_replay::spine::ProgramBatchRefusal::DifferentCompilation => refused(
                "items.selections",
                "selections did not share one compilation",
            ),
            // FR-651: the one compile's refusal is the whole request's,
            // at its refusing stage, as a single run reports it.
            // A stop of the shared compile is the whole request's stop.
            fsl_replay::spine::ProgramBatchRefusal::Compile(report) => match report.disposition {
                fsl_replay::spine::ClauseDisposition::ArgumentRefusal(refusal)
                    if matches!(
                        *refusal,
                        fsl_replay::spine::RunRefusal::Cancelled(_)
                            | fsl_replay::spine::RunRefusal::Stopped(_)
                    ) =>
                {
                    RunCause::SpineRun(refusal)
                }
                fsl_replay::spine::ClauseDisposition::ArgumentRefusal(_) => RunCause::ItemsFault,
                fsl_replay::spine::ClauseDisposition::Compile(_) => report
                    .disposition
                    .into_compile_refusal()
                    .map_or(RunCause::ItemsFault, |refusal| {
                        located_compile_refusal(refusal, admitted_sources, batch_source)
                    }),
                fsl_replay::spine::ClauseDisposition::EvaluateFault(_) => report
                    .disposition
                    .into_evaluation_fault()
                    .map_or(RunCause::ItemsFault, |fault| {
                        RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(fault)))
                    }),
                _ => RunCause::ItemsFault,
            },
        })?;
        if batch.items.len() != batch_slots.len() {
            return Err(RunCause::ItemsFault);
        }
        for ((slot, call_output, clause_selection, clause_output_owner, clause_accounting), outcome) in
            batch_slots.into_iter().zip(batch.items)
        {
            let execution = match (outcome, call_output, clause_selection) {
                (
                    fsl_replay::spine::ProgramBatchItemResult::Clause(report),
                    None,
                    Some(selection),
                ) => match clause_output_owner {
                    Some(mut owner) => ItemExecution::Run(Box::new(super::output::clause_report(
                        *report,
                        &selection,
                        &mut owner,
                        clause_accounting
                            .unwrap_or_else(fsl_replay_base::limits::default_value_limits),
                        settle.cancel,
                    ))),
                    None => return Err(RunCause::ItemsFault),
                },
                (
                    fsl_replay::spine::ProgramBatchItemResult::Call(result),
                    Some(call_output),
                    None,
                ) => ItemExecution::Run(Box::new(result.map_err(RunCause::SpineRun).and_then(
                    |batch_call| {
                        let batch_call: fsl_replay::spine::ProgramBatchCallOutcome = *batch_call;
                        let settled = match (call_output.requirements, batch_call.requirements) {
                            (Some(selection), Some(requirements)) => {
                                Some(super::settle::settle_call(
                                    batch.checked.as_ref().ok_or(RunCause::ItemsFault)?,
                                    &requirements,
                                    &selection,
                                    &call_output.packages,
                                    &call_output.extension_catalog,
                                    *call_output.item_limits,
                                    settle,
                                    fsl_replay::CertificationPolicy::for_profile_selected(
                                        call_output.certification_override,
                                        batch
                                            .checked
                                            .as_ref()
                                            .ok_or(RunCause::ItemsFault)?
                                            .package()
                                            .checker_record()
                                            .assurance_profile_selected(),
                                    ),
                                )?)
                            }
                            (None, None) => None,
                            _ => return Err(RunCause::ItemsFault),
                        };
                        let execution: fsl_replay::spine::CallExecution = batch_call.outcome;
                        super::output::spine_run_result_for_source(
                            &call_output.source,
                            &call_output.function,
                            execution.outcome,
                            execution.backend,
                            settled,
                            Some(call_output.output_admission),
                        )
                    },
                ))),
                (
                    fsl_replay::spine::ProgramBatchItemResult::ValueInvariants(result),
                    None,
                    None,
                ) => {
                    use filament_contract_model::CheckedTraversalBudgetError as Budget;
                    use fsl_replay::spine::ValueInvariantsBatchFailure::Funding;
                    let result = result.map_err(|failure| *failure);
                    // The table read is item work. A refusal of the program's
                    // strict read-back still stops the request before execution.
                    let item_limit = matches!(
                        &result,
                        Err(Funding(fsl_package::BareFundingFailure::Budget(
                            Budget::Exhausted { .. } | Budget::ReadStorageExhausted { .. }
                        )))
                    );
                    let item = value_invariant_items(
                        result,
                        batch.package_id.as_ref(),
                        Some(value_invariant_output_owner(
                            accounting.as_ref(),
                            overrides,
                        )?),
                        &route_ctx,
                    );
                    match item {
                        Err(cause) if !item_limit => return Err(cause),
                        item => ItemExecution::ValueInvariants(item),
                    }
                }
                _ => return Err(RunCause::ItemsFault),
            };
            prepared[slot].2 = execution;
        }
    }

    if let Some(result) = prepared.iter().find_map(|(_, _, item)| match item {
        ItemExecution::Run(run) => match run.as_ref() {
            Ok(result) if is_compile_refusal(result.value.as_value()) => Some(result),
            _ => None,
        },
        _ => None,
    }) {
        return Err(RunCause::ClauseRequest {
            member: "items.selections".to_owned(),
            reason: format!("a selection failed compilation: {}", result.value),
        });
    }

    let mut item_values = Vec::with_capacity(prepared.len());
    let source = source_from_request(&request);
    let mut exit_code = 0;
    for (index, object, execution) in prepared {
        let (value, item_exit) = match execution {
            ItemExecution::PopulationNotHeld(population) => (population_refusal(&population)?, 20),
            ItemExecution::ValueInvariants(result) => match result {
                Ok((results, item_exit)) => {
                    exit_code = more_severe(exit_code, item_exit);
                    if let Some(count) = selection_counts
                        .iter_mut()
                        .find(|count| count["index"] == index)
                    {
                        count["expanded"] = json!(results.len());
                    }
                    for result in results {
                        let mut item = json!({
                            "selection": index,
                            "result": result["result"]
                        });
                        if let Some(invariant) = result.get("invariant") {
                            item["invariant"] = invariant.clone();
                        }
                        if let Some(path) = result.get("path") {
                            item["path"] = path.clone();
                        }
                        if let Some(object) = &object {
                            item["object"] = object.clone();
                        }
                        item_values.push(item);
                    }
                    continue;
                }
                Err(cause) => item_refusal(cause)?,
            },
            ItemExecution::Run(result) => match *result {
                Ok(result) if is_internal_item_failure(&result) => {
                    return Err(RunCause::ItemsFault);
                }
                Ok(result) => (result.value.as_value().clone(), result.exit_code),
                Err(cause) => item_refusal(cause)?,
            },
            ItemExecution::Batch { .. } => return Err(RunCause::ItemsFault),
        };
        exit_code = more_severe(exit_code, item_exit);
        let mut item = json!({"selection": index, "result": value});
        if let Some(object) = object {
            item["object"] = object;
        }
        item_values.push(item);
    }
    let category = category_for_exit(exit_code);
    let document = NativeResult::items_document(json!({
        "format": FORMAT,
        "source": source,
        "selections": selection_counts,
        "items": item_values,
        "category": category,
    }));
    Ok(Some(RunResult {
        exit_code,
        value: document,
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    }))
}

/// Prepare FR-652's actual no-clause item without applying function-selection
/// roles to its snapshot. FR-106 owns current/pre/post admission for this item.
#[ix_trace_rs::string_edge]
fn prepare_value_invariants(
    directory: &Path,
    bytes: &[u8],
    dependent_bytes: usize,
    overrides: &RequestOverrides<'_>,
    input: ValueInvariantInput<'_>,
    cancel: &filament_exact::Cancel,
) -> Result<PreparedValueInvariants> {
    super::overrides::admit(super::overrides::RunRoute::ValueInvariants, overrides)?;
    let request: super::wire::Request = super::request_with_overrides(bytes, overrides)?;
    if request.package.is_some()
        || request.refinement_transfer.is_some()
        || request.tl_lowering.is_some()
        || request.model_based_test.is_some()
        || request.verification_plan.is_some()
        || request.synthesis.is_some()
        || request.export_evidence.is_some()
    {
        return Err(refused(
            "value_invariants",
            "expected a source-program items request",
        ));
    }
    let program = super::required_program(&request)?;
    let _law = super::request_integer_division(request.integer_division.clone())?;
    for (index, library) in request.libraries.iter().enumerate() {
        let _law = super::read_integer_division(
            library.integer_division.as_ref(),
            &format!("libraries[{index}].integer_division"),
        )?;
    }
    super::validate_extension_entries(&request.extensions)?;
    let observation_files: std::collections::BTreeMap<String, String> =
        serde_json::from_value(input.observations.clone()).map_err(RunCause::Json)?;
    let accounting: super::wire::Accounting =
        serde_json::from_value(input.accounting.cloned().unwrap_or_else(|| json!({})))
            .map_err(RunCause::Json)?;
    let observation_limits: Option<fsl_replay::spine::ObservationLimitsWire> = input
        .observation_limits
        .cloned()
        .map(serde_json::from_value)
        .transpose()
        .map_err(RunCause::Json)?;
    let mut intake = super::intake_with_bytes(
        directory,
        super::FileCounts {
            programs: request.libraries.len().saturating_add(1),
            models: request.models.len(),
            observations: observation_files
                .values()
                .collect::<std::collections::BTreeSet<_>>()
                .len(),
            extensions: request.extensions.len(),
        },
        dependent_bytes,
    )?
    .with_cancel(cancel);
    let source = intake.source(&program.source, "program.source")?;
    super::require_native_header(source.source())?;
    let inputs = super::clause::read_observation_inputs(
        &mut intake,
        &request,
        &observation_files,
        observation_limits.as_ref(),
        overrides.observation_limits(),
    )?;
    let (snapshot, invocation) = {
        let reference = |member: &str| {
            let key = input
                .selection
                .get(member)
                .and_then(Value::as_str)
                .ok_or_else(|| refused(member, "expected an observation key"))?;
            inputs
                .observations
                .get(key)
                .map(|observation| observation.reference.clone())
                .ok_or_else(|| refused(key, "observation key is not present"))
        };
        let snapshot = reference("snapshot")?;
        let invocation = input
            .selection
            .get("invocation")
            .map(|_| reference("invocation"))
            .transpose()?;
        (snapshot, invocation)
    };
    let mut snapshots = std::collections::BTreeMap::new();
    let mut invocations = std::collections::BTreeMap::new();
    for observation in inputs.observations.into_values() {
        match observation.format.as_str() {
            "filament.state.snapshot/v1" => {
                snapshots.insert(observation.reference, observation.bytes);
            }
            "filament.state.invocation/v1" => {
                invocations.insert(observation.reference, observation.bytes);
            }
            _ => return Err(refused("observation", "unsupported document format")),
        }
    }
    Ok(PreparedValueInvariants {
        compilation: fsl_replay::spine::ProgramCompilationRequest {
            source: source.source().identity().clone(),
            path: source.source().path().to_owned(),
            value_limits: overrides.accounting_over(super::call_accounting(&accounting)),
            bytes: source.source().text().as_bytes().to_vec(),
            package_name: super::package_name(source.source().identity()),
            packages: inputs.packages,
            dependencies: inputs.dependencies,
            limits: overrides.spine_limits(),
            clocks: request.clocks,
        },
        request: fsl_replay::spine::ValueInvariantsBatchRequest {
            snapshots,
            invocations,
            snapshot,
            invocation,
            observation_limits: inputs.observation_limits,
            accounting: overrides.accounting_over(super::call_accounting(&accounting)),
            cancel: cancel.clone(),
        },
    })
}

fn compilation_from_clause(
    request: &fsl_replay::spine::ClauseRunRequest,
) -> Result<fsl_replay::spine::ProgramCompilationRequest> {
    let fsl_replay::spine::ClauseRunSource::Program {
        identity,
        path,
        bytes,
    } = &request.source
    else {
        return Err(refused("program", "items require a native program source"));
    };
    Ok(fsl_replay::spine::ProgramCompilationRequest {
        source: identity.clone(),
        path: path.clone(),
        value_limits: request.accounting,
        bytes: bytes.clone(),
        package_name: request.package_name.clone(),
        packages: request.packages.clone(),
        dependencies: request.dependencies.clone(),
        limits: request.limits,
        clocks: request.clocks.clone(),
    })
}

fn compilation_from_function(
    input: &super::FunctionRunInput,
    limits: fsl_replay::spine::SpineLimits,
) -> fsl_replay::spine::ProgramCompilationRequest {
    fsl_replay::spine::ProgramCompilationRequest {
        source: input.source.identity().clone(),
        path: input.source.path().to_owned(),
        value_limits: input.call.accounting,
        bytes: input.source.text().as_bytes().to_vec(),
        package_name: input.package_name.clone(),
        packages: input.packages.clone(),
        dependencies: input.dependencies.clone(),
        limits,
        clocks: input.call.clocks.clone(),
    }
}

fn set_compilation(
    shared: &mut Option<fsl_replay::spine::ProgramCompilationRequest>,
    candidate: fsl_replay::spine::ProgramCompilationRequest,
) -> Result<()> {
    if shared
        .as_ref()
        .is_some_and(|existing| existing != &candidate)
    {
        return Err(refused(
            "items.selections",
            "selections did not share one compilation",
        ));
    }
    *shared = Some(candidate);
    Ok(())
}

#[implements("FR-1039-AC-21", "FR-940-AC-67", "FR-531-AC-69")]
fn value_invariant_items(
    result: std::result::Result<
        fsl_replay::spine::ValueInvariantsBatchOutcome,
        fsl_replay::spine::ValueInvariantsBatchFailure,
    >,
    package_id: Option<&filament_contract_model::ContractSourceV1>,
    mut output_owner: Option<fsl_foundation::budget::OutputAdmission>,
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<(Vec<Value>, u8)> {
    use fsl_semantics::model::observation::AdmissionFailure;
    match result {
        Ok(outcome) => {
            let values = outcome
                .evaluation
                .results
                .iter()
                .map(|result| {
                    Ok(json!({
                        "invariant": {"package": result.clause.package, "node": result.clause.node},
                        "path": fsl_replay::runtime_value_path_json(&result.path, output_owner.as_mut(), &super::output::wire_limits())
                            .map_err(fsl_replay::spine::NativeRunResultError::Witness)
                            .map_err(RunCause::clause_output)?,
                        "result": item_document(
                            &fsl_replay::spine::ItemRunOutcome::Settled(result.holds()),
                            &outcome.admission_usage,
                            package_id,
                        )?,
                    }))
                })
                .collect::<Result<Vec<_>>>()?;
            let exit = match outcome.evaluation.outcome {
                fsl_eval::value::ValueInvariantOutcome::True => 0,
                fsl_eval::value::ValueInvariantOutcome::False => 10,
                fsl_eval::value::ValueInvariantOutcome::Stopped { stop, .. } => {
                    return Err(super::ctx_stop(route_ctx, stop));
                }
            };
            Ok((values, exit))
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Admission(failure)) => {
            let (exit, record) = match failure {
                AdmissionFailure::Refused(record) => (20, record),
                AdmissionFailure::Incomplete(record) => (22, record),
                AdmissionFailure::Fault(_) => return Err(RunCause::ItemsFault),
            };
            let result = item_document(
                &fsl_replay::spine::ItemRunOutcome::Unadmitted {
                    code: record.catalog.code().to_owned(),
                    cause: record.catalog.cause().to_owned(),
                    fields: record.fields,
                },
                &fsl_semantics::model::observation::AdmissionUsage::default(),
                package_id,
            )?;
            Ok((vec![json!({"result": result})], exit))
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Stopped(stop)) => {
            Err(super::ctx_stop(route_ctx, stop))
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Evaluation(
            filament_eval::CallFailure::Fault(_),
        )) => Err(RunCause::ItemsFault),
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Evaluation(
            filament_eval::CallFailure::Body(failure),
        )) => Err(match *failure {
            filament_eval::BodyFailure::Allocation { requested_bytes } => {
                RunCause::NativeConstruction {
                    requested: requested_bytes,
                    location: None,
                }
            }
            filament_eval::BodyFailure::Fault(_) => RunCause::ItemsFault,
            failure => refused("evaluation", failure.to_string()),
        }),
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Evaluation(
            filament_eval::CallFailure::Storage { stop, .. },
        )) => Err(super::ctx_stop(route_ctx, stop)),
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Evaluation(
            filament_eval::CallFailure::Cancelled(cause),
        )) => Err(cancelled_cause(cause)),
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Evaluation(failure)) => {
            Err(refused("evaluation", failure.to_string()))
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::PathComparison(_)) => {
            Err(RunCause::ItemsFault)
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::TypeInvariantsUnavailable) => {
            Err(super::package_run::unsupported_over_package(
                "/request/items/selections",
                "value-invariants-type-invariant-rows",
                "a value_invariants selection is not run over a package: the package holds no type-invariant rows",
            ))
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Funding(failure)) => {
            Err(funding_cause(&failure))
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Supply(refusal)) => {
            Err(super::settle::supply_cause(refusal))
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Join(refusal)) => {
            Err(super::analyze::dependency_join_cause(refusal))
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::ImportedUse(original)) => Err(
            super::analyze::reference_output_cause(Box::new(
                fsl_replay::ReferenceOutputError::UseSource(original),
            )),
        ),
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Preparation(original)) => {
            use filament_contract_model::CheckedTraversalBudgetError;
            use fsl_package::input_preparation::InputPreparationStop;
            match original.stop() {
                Some(InputPreparationStop::Cancelled(cause)
                    | InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled { cause, .. })) =>
                    Err(cancelled_cause(cause)),
                _ => Err(super::analyze::preparation_cause(original)),
            }
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::TimedProjection(original)) => Err(super::analyze::package_input_refusal(fsl_eval::simulation::model::PendingPackageForm::TimedProjection(original), package_id.map(|package| package.name.as_ref()).unwrap_or_default())),
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::ModelInput(refusal)) => Err(
            super::settle::pending_form_cause(&refusal, "/items/selections"),
        ),
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::Read(refusal)) => {
            Err(super::settle::read_refusal_cause(&refusal))
        }
        Err(fsl_replay::spine::ValueInvariantsBatchFailure::PackageName) => {
            Err(RunCause::AnalyzeFault)
        }
    }
}

/// The output owner of a value-invariants item. Its `accounting` member is
/// read so a malformed one refuses here as on the source route.
fn value_invariant_output_owner(
    accounting: Option<&Value>,
    overrides: &RequestOverrides<'_>,
) -> Result<fsl_foundation::budget::OutputAdmission> {
    let _: super::wire::Accounting =
        serde_json::from_value(accounting.cloned().unwrap_or_else(|| json!({})))
            .map_err(RunCause::Json)?;
    let output_bytes = super::overrides::stated_emit(overrides)
        .unwrap_or_else(|| fsl_replay::spine::PackageEmissionLimits::default().output_bytes);
    Ok(super::package_run::output_owner(output_bytes))
}

/// A cancelled request stops with its own refusal, never an item result.
fn cancelled_cause(cause: filament_exact::CancelCause) -> RunCause {
    RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
}

/// The typed outcome of a denied or cancelled funded read of the invariant
/// table (FR-940-AC-65): a denied native charge is its `i2.*` stage limit
/// with the first unpaid charge, a cancel is the request's cancellation.
#[implements("FR-255-AC-66")]
fn funding_cause(failure: &fsl_package::BareFundingFailure) -> RunCause {
    use filament_contract_model::{
        CheckedReferenceTraversalError as Traversal, CheckedTraversalBudgetError as Budget,
        NativeJoinChargeKind,
    };
    let stage_limit = |setting: fsl_foundation::Setting| RunCause::AnalyzePackage {
        code: fsl_foundation::Code::StageLimitExceeded,
        cause: None,
        pointer: None,
        message: format!("stage_limit_exceeded: {setting}: type invariant table read: {failure}"),
    };
    let native_join_limit = |setting, bound, actual| RunCause::NativeJoinLimit {
        limit: Box::new(fsl_foundation::diagnostic::LimitExceeded::new(
            setting, bound, actual,
        )),
        message: format!("stage_limit_exceeded: {setting}: type invariant table read: {failure}"),
    };
    match failure {
        Traversal::Budget(Budget::Cancelled { cause, .. }) => cancelled_cause(*cause),
        Traversal::Budget(Budget::Exhausted {
            denied,
            bound,
            paid,
            ..
        }) => {
            let (setting, attempted_total) = match denied.kind {
                NativeJoinChargeKind::Work => (
                    fsl_foundation::Setting::I2WorkUnits,
                    u128::from(paid.work).saturating_add(denied.amount),
                ),
                NativeJoinChargeKind::Storage => (
                    fsl_foundation::Setting::I2NativeJoinStorage,
                    u128::from(paid.storage).saturating_add(denied.amount),
                ),
            };
            native_join_limit(setting, *bound, attempted_total)
        }
        Traversal::Budget(Budget::ReadStorageExhausted { .. }) => {
            stage_limit(fsl_foundation::Setting::I2ReadStorageBytes)
        }
        Traversal::Allocation { .. } => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::ResourceExhausted,
            cause: None,
            pointer: None,
            message: format!("resource_exhausted: type invariant table read: {failure}"),
        },
    }
}

/// Every member, at any depth, of the JSON `value` keyed `each`.
struct EachMembers<'a> {
    /// How many were found.
    count: usize,
    /// Whether to stop at the first.
    first: bool,
    values: std::marker::PhantomData<&'a Value>,
}

impl<'a> filament_walk::Walk for EachMembers<'a> {
    type Node = &'a Value;
    type Frame = ();
    /// The first `each` member, when only the first is wanted.
    type Stop = ();

    #[ix_trace_rs::string_edge]
    fn enter(
        &mut self,
        value: &'a Value,
        children: &mut filament_walk::Children<'_, &'a Value>,
    ) -> std::ops::ControlFlow<()> {
        match value {
            Value::Object(object) => {
                for (key, child) in object {
                    if key == "each" {
                        self.count += 1;
                        if self.first {
                            return std::ops::ControlFlow::Break(());
                        }
                    }
                    children.push(child);
                }
            }
            Value::Array(values) => children.extend(values),
            _ => {}
        }
        std::ops::ControlFlow::Continue(())
    }

    fn exit(&mut self, (): ()) -> std::ops::ControlFlow<()> {
        std::ops::ControlFlow::Continue(())
    }
}

#[implements("FR-356-AC-10")]
fn contains_each(value: &Value) -> bool {
    filament_walk::walk(
        &mut EachMembers {
            count: 0,
            first: true,
            values: std::marker::PhantomData,
        },
        value,
    )
    .is_break()
}

#[implements("FR-356-AC-10")]
fn each_count(value: &Value) -> usize {
    let mut members = EachMembers {
        count: 0,
        first: false,
        values: std::marker::PhantomData,
    };
    let _ = filament_walk::walk(&mut members, value);
    members.count
}

fn find_selector(value: &Value) -> Option<&str> {
    value
        .get("self")
        .and_then(|self_object| self_object.get("each"))
        .and_then(|each| each.get("population"))
        .and_then(Value::as_str)
}

#[ix_trace_rs::string_edge]
fn find_selector_for<'a>(kind: &str, value: &'a Value) -> Option<&'a str> {
    match kind {
        "clause" => find_selector(value),
        "temporal" => value
            .get("over")
            .and_then(|over| over.get("reference"))
            .and_then(|reference| reference.get("each"))
            .and_then(|each| each.get("population"))
            .and_then(Value::as_str),
        "call" | "function" => {
            value
                .get("arguments")
                .and_then(Value::as_array)
                .and_then(|arguments| {
                    arguments.iter().find_map(|argument| {
                        argument
                            .get("value")
                            .and_then(|value| value.get("each"))
                            .and_then(|each| each.get("population"))
                            .and_then(Value::as_str)
                    })
                })
        }
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn selector_observation<'a>(kind: &str, value: &'a Value) -> Option<&'a str> {
    match kind {
        "clause" => value.get("observation").and_then(Value::as_str),
        "temporal" => {
            let trace = value.get("trace")?;
            trace
                .get("finite")
                .and_then(Value::as_array)
                .and_then(|positions| positions.first())
                .and_then(Value::as_str)
                .or_else(|| {
                    trace
                        .get("lasso")
                        .and_then(|lasso| lasso.get("prefix"))
                        .and_then(Value::as_array)
                        .and_then(|positions| positions.first())
                        .and_then(Value::as_str)
                })
                .or_else(|| {
                    trace
                        .get("timestamped")
                        .and_then(|trace| trace.get("observations"))
                        .and_then(Value::as_array)
                        .and_then(|positions| positions.first())
                        .and_then(|position| position.get("position"))
                        .and_then(Value::as_str)
                })
                .or_else(|| {
                    trace
                        .get("model")
                        .and_then(|trace| trace.get("initial"))
                        .and_then(Value::as_str)
                })
                .or_else(|| {
                    trace
                        .get("timed")
                        .and_then(|trace| trace.get("prefix"))
                        .and_then(Value::as_array)
                        .and_then(|positions| positions.first())
                        .and_then(|position| position.get("position"))
                        .and_then(Value::as_str)
                })
        }
        "call" | "function" => value.get("snapshot").and_then(Value::as_str),
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn set_selector_reference(kind: &str, value: &mut Value, reference: Value) -> Result<()> {
    if kind == "clause" {
        return set_clause_self(value, reference);
    }
    if matches!(kind, "call" | "function") {
        let arguments = value
            .get_mut("arguments")
            .and_then(Value::as_array_mut)
            .ok_or_else(|| refused("arguments", "expected an argument array"))?;
        let argument = arguments
            .iter_mut()
            .find(|argument| {
                argument
                    .get("value")
                    .is_some_and(|value| value.get("each").is_some())
            })
            .ok_or_else(|| {
                refused(
                    "each",
                    "expected a population selector in an argument value",
                )
            })?;
        argument["value"] = if reference.get("each").is_some() {
            reference
        } else {
            json!({"reference": reference})
        };
        return Ok(());
    }
    let Some(over) = value.get_mut("over").and_then(Value::as_object_mut) else {
        return Err(refused(
            "over",
            "expected an object for a population selector",
        ));
    };
    over.insert("reference".to_owned(), reference);
    Ok(())
}

fn set_clause_self(value: &mut Value, self_object: Value) -> Result<()> {
    let Some(object) = value.as_object_mut() else {
        return Err(refused("clause", "expected a clause selection object"));
    };
    object.insert("self".to_owned(), self_object);
    Ok(())
}

#[implements("FR-1039-AC-16")]
fn selected_object(object: &Value) -> Result<fsl_semantics::model::observation::SelectedObject> {
    let population = object
        .get("population")
        .and_then(Value::as_str)
        .ok_or_else(|| refused("population", "the expanded object names its population"))?;
    let key = object
        .get("key")
        .and_then(Value::as_str)
        .ok_or_else(|| refused("key", "the expanded object names its key"))?;
    Ok(fsl_semantics::model::observation::SelectedObject {
        population: fsl_semantics::model::key::PopulationKey::decode(population.to_owned()),
        key: key.to_owned(),
    })
}

fn bind_population_argument(
    call: &mut fsl_replay::spine::Call,
    parameter: &str,
    object: &Value,
) -> Result<()> {
    bind_population_wire_argument(&mut call.wire_arguments, parameter, object)
}

fn bind_population_wire_argument(
    arguments: &mut [fsl_replay::spine::WireArgument],
    parameter: &str,
    object: &Value,
) -> Result<()> {
    let argument = arguments
        .iter_mut()
        .find(|argument| argument.parameter == parameter)
        .ok_or_else(|| refused("parameter", "the expanded argument names its parameter"))?;
    argument.selected_object = Some(selected_object(object)?);
    Ok(())
}

fn source_from_request(request: &Value) -> Value {
    let Some(source) = request
        .get("request")
        .and_then(|request| request.get("program"))
        .and_then(|program| program.get("source"))
    else {
        return Value::Null;
    };
    json!({
        "authority": source.get("authority"),
        "identity": source.get("identity"),
        "path": source.get("file"),
    })
}

/// The shared program's compile refusal, located over the admitted source
/// its region is in, as a single run locates it (FR-100 mirrors FR-027).
fn located_compile_refusal(
    refusal: fsl_replay::spine::CompileRefusal,
    sources: &crate::Sources,
    program: Option<(fsl_foundation::SourceIdentity, String)>,
) -> RunCause {
    let located = refusal.region().and_then(|region| {
        sources
            .as_slice()
            .iter()
            .find(|source| source.reference() == region.source())
    });
    let (source, path) = match (located, program) {
        (Some(located), _) => (located.identity().clone(), located.path().to_owned()),
        (None, Some(program)) => program,
        (None, None) => return RunCause::ItemsFault,
    };
    let span = located
        .zip(refusal.region())
        .and_then(|(located, region)| located.render(region));
    RunCause::Spine(Box::new(super::SpineFailure {
        source,
        path,
        span,
        refusal,
    }))
}

fn refused(member: &str, reason: impl Into<String>) -> RunCause {
    RunCause::ClauseRequest {
        member: member.to_owned(),
        reason: reason.into(),
    }
}

/// FR-652, FSpec FR-352: a population the request does not hold is an admit
/// refusal clause-run document, written through the declared type.
fn population_refusal(population: &str) -> Result<Value> {
    item_document(
        &fsl_replay::spine::ItemRunOutcome::Unadmitted {
            code: "invalid_runtime_input".to_owned(),
            cause: "wrong-role-mapping".to_owned(),
            fields: std::collections::BTreeMap::from([("population", population.to_owned())]),
        },
        &fsl_semantics::model::observation::AdmissionUsage::default(),
        None,
    )
}

fn item_document(
    outcome: &fsl_replay::spine::ItemRunOutcome,
    usage: &fsl_semantics::model::observation::AdmissionUsage,
    package_id: Option<&filament_contract_model::ContractSourceV1>,
) -> Result<Value> {
    fsl_replay::spine::item_run_result_value(outcome, usage, package_id)
        .map_err(|_| RunCause::ItemsFault)
}

fn more_severe(left: u8, right: u8) -> u8 {
    fn rank(code: u8) -> u8 {
        match code {
            30 => 7,
            20 => 6,
            21 => 5,
            22 => 4,
            10 => 3,
            11 => 2,
            _ => 0,
        }
    }
    if rank(right) > rank(left) {
        right
    } else {
        left
    }
}

#[implements("FR-651-AC-3", "FR-651-AC-4")]
fn item_refusal(cause: RunCause) -> Result<(Value, u8)> {
    if whole_request_failure(&cause)
        || matches!(
            cause,
            RunCause::Spine(_) | RunCause::Source(_) | RunCause::Native(_)
        )
    {
        return Err(cause);
    }
    let error = RunError::new(
        fsl_replay::Operation::Execute,
        cause,
        crate::Sources::default(),
    );
    let value = error.value().map_err(RunCause::Output)?;
    Ok((value, error.category().exit_code()))
}

fn whole_request_failure(cause: &RunCause) -> bool {
    match cause {
        RunCause::SpineRun(refusal) => matches!(
            refusal.as_ref(),
            fsl_replay::spine::RunRefusal::Cancelled(_)
                | fsl_replay::spine::RunRefusal::Stopped(_)
                | fsl_replay::spine::RunRefusal::Fault(_)
        ),
        RunCause::MonitorFault | RunCause::AnalyzeFault | RunCause::ItemsFault => true,
        _ => cause.category().exit_code() == 30,
    }
}

fn is_compile_refusal(value: &Value) -> bool {
    value.get("format").and_then(Value::as_str)
        == Some(fsl_foundation::wire_format::WireFormat::RunResult.as_str())
        && value
            .get("disposition")
            .and_then(|disposition| disposition.get("stage"))
            .and_then(Value::as_str)
            == Some("compile")
        && value
            .get("disposition")
            .and_then(|disposition| disposition.get("category"))
            .and_then(Value::as_str)
            == Some("refusal")
}

fn is_internal_item_failure(result: &RunResult) -> bool {
    result.exit_code == 30
}

fn category_for_exit(exit_code: u8) -> &'static str {
    match exit_code {
        30 => "internal-failure",
        20 => "refusal",
        21 => "unsupported",
        22 => "incomplete",
        10 => "violation",
        11 => "indeterminate",
        _ => "success",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    const LABEL: &str = fsl_foundation::wire_format::WireFormat::RunResult.as_str();

    fn read_clause(value: &serde_json::Value) -> fsl_replay::spine::ClauseRunRecord {
        let bytes = fsl_foundation::canonical_json::encode(value).expect("canonical bytes");
        match fsl_replay::spine::read_native_run_result(&bytes) {
            Ok(fsl_replay::spine::NativeRunResult::Clause(record)) => *record,
            Ok(_) => panic!("the item document must read as a clause run"),
            Err(error) => panic!("the strict reader refused the item document: {error}"),
        }
    }

    fn admission_record(
        code: &'static str,
        cause: &'static str,
    ) -> Box<filament_semantic_value::admission::AdmissionRecord> {
        Box::new(filament_semantic_value::admission::AdmissionRecord {
            catalog: filament_semantic_value::catalog::CatalogCode::new(code, cause),
            fields: std::collections::BTreeMap::from([("population", "Order".to_owned())]),
            path: Vec::new(),
            kernel: None,
        })
    }

    /// FR-267-AC-8, FSpec FR-352: an item document through the production
    /// admit path is the admit-stage refusal FR-352 assigns, written with
    /// every axis member present (`null` where none applies) and no
    /// disposition `truth`, and the strict reader reads it as a clause run.
    #[trace("FR-267-AC-8")]
    #[test]
    fn the_production_admit_refusal_item_is_the_fr_352_refusal_form() {
        use fsl_semantics::model::observation::AdmissionFailure;
        let failure =
            fsl_replay::spine::ValueInvariantsBatchFailure::Admission(AdmissionFailure::Refused(
                admission_record("invalid_runtime_input", "wrong-role-mapping"),
            ));
        let (items, exit) =
            value_invariant_items(Err(failure), None, None).expect("an admit refusal item");
        assert_eq!(exit, 20);
        let expected = json!({
            "format": LABEL,
            "disposition": {
                "category": "refusal",
                "stage": "admit",
                "refusal": {
                    "code": "invalid_runtime_input",
                    "cause": "wrong-role-mapping",
                    "fields": {"population": "Order"},
                },
            },
            "basis": "unavailable",
            "axes": {
                "activation": "unavailable",
                "execution": null,
                "settlement": "unavailable",
                "truth": null,
            },
            "usage": {
                "admission": {"document_bytes": 0, "objects": 0, "values": 0},
                "evaluation_admissions": 0,
                "evaluation_consumed": [],
            },
        });
        assert_eq!(items, vec![json!({"result": expected.clone()})]);
        let read = read_clause(&expected);
        assert_eq!(
            (read.stage(), read.category(), read.truth(), read.basis()),
            ("admit", "refusal", None, "unavailable")
        );
        assert_eq!(population_refusal("Order").expect("document"), expected);
    }

    /// FR-267-AC-8, FSpec FR-352: an incomplete admission is an `incomplete`
    /// admit-stage record at exit 22 and reads as a clause run.
    #[trace("FR-267-AC-8")]
    #[test]
    fn the_production_incomplete_admit_item_reads_as_an_incomplete_clause_run() {
        use fsl_semantics::model::observation::AdmissionFailure;
        let failure = fsl_replay::spine::ValueInvariantsBatchFailure::Admission(
            AdmissionFailure::Incomplete(admission_record(
                "incomplete_population",
                "incomplete-scope",
            )),
        );
        let (items, exit) =
            value_invariant_items(Err(failure), None, None).expect("an incomplete item");
        assert_eq!(exit, 22);
        let document = items[0]["result"].clone();
        assert_eq!(document["disposition"]["category"], "incomplete");
        assert_eq!(
            document["disposition"]["refusal"]["code"],
            "incomplete_population"
        );
        assert!(document["disposition"].get("truth").is_none());
        let read = read_clause(&document);
        assert_eq!(
            (read.stage(), read.category(), read.truth()),
            ("admit", "incomplete", None)
        );
    }

    /// FR-267-AC-8, FSpec FR-352: a violated invariant is stage `evaluate`,
    /// category `violation`, `truth: false` with a completed Boolean outcome,
    /// `closed-scope` settlement and the admission usage it consumed.
    #[trace("FR-267-AC-8")]
    #[test]
    fn a_violated_item_is_the_fr_352_violation_form_and_reads_back() {
        let usage = fsl_semantics::model::observation::AdmissionUsage {
            document_bytes: 7,
            objects: 2,
            values: 3,
        };
        let document = item_document(
            &fsl_replay::spine::ItemRunOutcome::Settled(false),
            &usage,
            None,
        )
        .expect("document");
        assert_eq!(
            document,
            json!({
                "format": LABEL,
                "disposition": {
                    "category": "violation",
                    "stage": "evaluate",
                    "truth": false,
                    "outcome": {
                        "kind": "completed",
                        "value": {"kind": "boolean", "value": false},
                    },
                },
                "basis": "closed-scope",
                "axes": {
                    "activation": "active",
                    "execution": "completed",
                    "settlement": "closed-scope",
                    "truth": "false",
                },
                "usage": {
                    "admission": {"document_bytes": 7, "objects": 2, "values": 3},
                    "evaluation_admissions": 0,
                    "evaluation_consumed": [],
                },
            })
        );
        let read = read_clause(&document);
        assert_eq!(
            (read.stage(), read.category(), read.truth(), read.basis()),
            ("evaluate", "violation", Some(false), "closed-scope")
        );
    }

    #[test]
    fn internal_item_failure_is_request_fatal() {
        let result = RunResult {
            exit_code: 30,
            value: NativeResult::items_document(json!({"category": "internal-failure"})),
            outcome: None,
            requirements: None,
            sources: crate::Sources::default(),
        };
        assert!(is_internal_item_failure(&result));
        let refusal = RunResult {
            exit_code: 20,
            value: NativeResult::items_document(json!({"category": "refusal"})),
            outcome: None,
            requirements: None,
            sources: crate::Sources::default(),
        };
        assert!(!is_internal_item_failure(&refusal));
    }

    /// FR-356-AC-10: a 100,000-deep JSON value with one `each` member
    /// innermost is walked on a 512 KiB stack, then drained iteratively.
    #[trace("TC-3246", "FR-356-AC-10")]
    #[test]
    fn a_100000_deep_request_counts_its_one_each_on_a_small_stack() {
        let found = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut value = json!({"each": {"population": "p"}});
                for _ in 0..100_000 {
                    value = serde_json::Value::Array(vec![value]);
                }
                let found = (each_count(&value), contains_each(&value));
                filament_walk::drop_children(&mut value, |value, pending| match value {
                    serde_json::Value::Array(items) => pending.append(items),
                    serde_json::Value::Object(members) => {
                        pending.extend(std::mem::take(members).into_iter().map(|(_, v)| v));
                    }
                    _ => {}
                });
                found
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(found, (1, true));
    }

    /// FR-1039-AC-21: a package with no type-invariant table refuses the
    /// `value_invariants` selection as the AC states: `unknown_required_feature`
    /// at the selections pointer, naming `value-invariants-type-invariant-rows`.
    #[trace("TC-3019", "FR-1039-AC-21")]
    #[test]
    fn an_absent_type_invariant_table_refuses_the_selection_typed() {
        let refusal = value_invariant_items(
            Err(fsl_replay::spine::ValueInvariantsBatchFailure::TypeInvariantsUnavailable),
            None,
            None,
        )
        .expect_err("an absent table is a refusal");
        let RunCause::AnalyzePackage {
            code,
            cause,
            pointer,
            message,
        } = refusal
        else {
            panic!("expected the package refusal: {refusal:?}");
        };
        assert_eq!(code, fsl_foundation::Code::UnknownRequiredFeature);
        assert_eq!(cause.as_deref(), Some("unsupported-feature"));
        assert_eq!(pointer.as_deref(), Some("/request/items/selections"));
        assert!(
            message.contains("value-invariants-type-invariant-rows"),
            "{message}"
        );
    }
    #[test]
    #[trace("FR-255-AC-66")]
    fn invariant_table_funding_retains_the_native_first_unpaid_charge() {
        use filament_contract_model::{
            CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus,
            NativeJoinLocusSource,
        };
        use fsl_foundation::Setting;
        use fsl_package::input_preparation::{InputPreparation, InputPreparationStop};
        for (kind, setting) in [
            (NativeJoinChargeKind::Work, Setting::I2WorkUnits),
            (NativeJoinChargeKind::Storage, Setting::I2NativeJoinStorage),
        ] {
            let cancel = filament_exact::Cancel::new();
            let mut budget = NativeJoinBudget::new(7, 7);
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "type-invariant",
            };
            let mut input = InputPreparation::new(Some(&mut budget), &cancel, locus);
            input.work(3).unwrap();
            input.storage(3, 3).unwrap();
            let charge = match kind {
                NativeJoinChargeKind::Work => input.work(5),
                NativeJoinChargeKind::Storage => input.storage(5, 5),
            };
            let InputPreparationStop::Native(stop) = charge.unwrap_err() else {
                panic!("expected a native denial");
            };
            let CheckedTraversalBudgetError::Exhausted {
                denied,
                bound,
                paid,
                locus: at,
            } = stop
            else {
                panic!("expected a first unpaid charge");
            };
            assert_eq!(at, locus);
            assert_eq!((denied.kind, denied.amount, bound), (kind, 5, 7));
            assert_eq!((paid.work, paid.storage), (3, 3));
            let failure = fsl_package::BareFundingFailure::Budget(stop);
            let error = value_invariant_items(
                Err(fsl_replay::spine::ValueInvariantsBatchFailure::Funding(
                    failure,
                )),
                None,
                None,
            )
            .unwrap_err();
            assert!(!whole_request_failure(&error));
            let RunCause::NativeJoinLimit { limit, message } = error else {
                panic!("expected the typed native table-read limit: {error:?}");
            };
            assert_eq!(limit.setting(), setting);
            assert_eq!(limit.kind(), setting.kind());
            assert_eq!(limit.configured_bound(), 7);
            assert_eq!(limit.actual(), 8);
            assert!(message.contains(&format!("{setting}: type invariant table read")));
            assert_eq!(budget.first_unpaid(), Some(denied));
            assert_eq!(budget.consumed(), paid);
        }
    }

    #[test]
    #[trace("FR-255-AC-66")]
    fn invariant_table_funding_saturates_the_native_attempted_total() {
        use filament_contract_model::{
            CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus,
            NativeJoinLocusSource,
        };
        use fsl_foundation::{diagnostic::LimitKind, Setting};
        use fsl_package::input_preparation::{InputPreparation, InputPreparationStop};
        for (kind, setting, expected_kind) in [
            (
                NativeJoinChargeKind::Work,
                Setting::I2WorkUnits,
                LimitKind::WorkBudget,
            ),
            (
                NativeJoinChargeKind::Storage,
                Setting::I2NativeJoinStorage,
                LimitKind::LogicalStorage,
            ),
        ] {
            let cancel = filament_exact::Cancel::new();
            let mut budget = NativeJoinBudget::new(1, 1);
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "type-invariant",
            };
            let stop = {
                let mut input = InputPreparation::new(Some(&mut budget), &cancel, locus);
                let charge = match kind {
                    NativeJoinChargeKind::Work => {
                        input.work(1).unwrap();
                        input.work(u128::MAX)
                    }
                    NativeJoinChargeKind::Storage => {
                        input.storage(1, 1).unwrap();
                        input.storage(u128::MAX, 0)
                    }
                };
                let InputPreparationStop::Native(stop) = charge.unwrap_err() else {
                    panic!("expected a native denial");
                };
                stop
            };
            let CheckedTraversalBudgetError::Exhausted {
                denied,
                bound,
                paid,
                locus: at,
            } = stop
            else {
                panic!("expected a first unpaid charge");
            };
            assert_eq!(at, locus);
            assert_eq!((denied.kind, denied.amount, bound), (kind, u128::MAX, 1));
            match kind {
                NativeJoinChargeKind::Work => assert_eq!((paid.work, paid.storage), (1, 0)),
                NativeJoinChargeKind::Storage => assert_eq!((paid.work, paid.storage), (0, 1)),
            }
            let failure = fsl_package::BareFundingFailure::Budget(stop);
            let error = funding_cause(&failure);
            let RunCause::NativeJoinLimit { limit, message } = error else {
                panic!("expected the typed native table-read limit: {error:?}");
            };
            assert_eq!(limit.setting(), setting);
            assert_eq!(limit.kind(), expected_kind);
            assert_eq!(limit.configured_bound(), 1);
            assert_eq!(limit.actual(), u128::MAX);
            assert!(message.contains(&format!("{setting}: type invariant table read")));
            assert_eq!(budget.first_unpaid(), Some(denied));
            assert_eq!(budget.consumed(), paid);
        }
    }

    #[test]
    #[trace("FR-940-AC-67")]
    fn value_invariant_items_preserve_the_original_input_preparation_catalog() {
        use fsl_package::input_preparation::{
            InputPreparation, InputPreparationFailure, InputPreparationStop,
        };
        for cancelled in [false, true] {
            let mut original = filament_contract_model::NativeJoinBudget::new(3, 100);
            let cancel = filament_exact::Cancel::new();
            let mut input = InputPreparation::new(
                Some(&mut original),
                &cancel,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "value-invariant-input",
                },
            );
            input.work(1).unwrap();
            input.storage(2, 2).unwrap();
            if cancelled {
                cancel.cancel(filament_exact::CancelCause::Deadline);
            }
            let stop = input.work(4).unwrap_err();
            let paid = original.consumed();
            assert_eq!((paid.work, paid.storage), (1, 2));
            assert_eq!(original.first_unpaid().is_none(), cancelled);
            let failure = InputPreparationFailure::Graph(
                fsl_package_base::wire_id::NativeWireGraphError::Funding(stop),
            );
            let (expected_code, expected_cause) = failure.catalog();
            let error = value_invariant_items(
                Err(fsl_replay::spine::ValueInvariantsBatchFailure::Preparation(
                    failure,
                )),
                None,
                None,
            )
            .unwrap_err();
            assert_eq!(original.consumed(), paid);
            assert_eq!(whole_request_failure(&error), cancelled);
            assert_eq!(error.code(), expected_code);
            if cancelled {
                let RunCause::SpineRun(refusal) = error else {
                    panic!("a cancelled graph read stops the request");
                };
                assert_eq!(refusal.execution_cause(), expected_cause);
                assert!(matches!(
                    *refusal,
                    fsl_replay::spine::RunRefusal::Cancelled(filament_exact::CancelCause::Deadline)
                ));
                continue;
            }
            let RunCause::AnalyzePackage {
                code,
                cause,
                message,
                ..
            } = error
            else {
                panic!("the original input preparation catalog must survive");
            };
            assert_eq!(code, expected_code);
            assert_eq!(cause.as_deref(), expected_cause);
            assert_eq!(code, fsl_foundation::Code::StageLimitExceeded);
            assert!(message.contains("bound: 3"), "{message}");
        }
        let direct = InputPreparationFailure::Stop(InputPreparationStop::Cancelled(
            filament_exact::CancelCause::Requested,
        ));
        let error = value_invariant_items(
            Err(fsl_replay::spine::ValueInvariantsBatchFailure::Preparation(
                direct,
            )),
            None,
            None,
        )
        .unwrap_err();
        assert!(matches!(error, RunCause::SpineRun(stop)
            if matches!(*stop, fsl_replay::spine::RunRefusal::Cancelled(filament_exact::CancelCause::Requested))));
    }
    #[test]
    #[trace("FR-940-AC-67")]
    fn value_invariant_items_preserve_the_timed_reader_invariant_class() {
        let original = fsl_package::TimedModelError::ClockPlaceReferenceHasWrongForm;
        let error = value_invariant_items(
            Err(fsl_replay::spine::ValueInvariantsBatchFailure::TimedProjection(original)),
            None,
            None,
        )
        .unwrap_err();
        let RunCause::AnalyzePackage {
            code,
            cause,
            message,
            ..
        } = error
        else {
            panic!("the original reader failure retains its typed settlement");
        };
        assert_eq!(code, fsl_foundation::Code::RuntimeInvariant);
        assert_eq!(cause.as_deref(), Some("established-invariant-broken"));
        assert!(message.contains(original.invariant()), "{message}");
    }
}
