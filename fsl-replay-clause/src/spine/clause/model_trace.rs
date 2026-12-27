// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-330 `TraceInput::Model`: a clause run over a model-arm behaviour.
//!
//! The behaviour is an initial-state snapshot, the universes (the snapshots
//! whose complete populations are the simulated populations), and the steps
//! of its prefix and loop. The run admits the initial state and the
//! universes, re-executes the steps over the model system the package and
//! universes define, closes and fairness-checks the loop, and evaluates the
//! clause over the reconstructed states on the one evaluator a replayed
//! counterexample uses (FR-329 `Lasso::Model`).

use fsl_replay_spine::replay_model_input::PackageModelCheckInputExt as _;
use fsl_replay_spine::spine::native_failure::NativeConstructionFailureExt as _;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::FormulaNode;
use filament_exact::{Stop, ValueType};
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ClaimInstances, ExpansionLimits, ModelSimulationRequest, ModelSystem, NoClaimInstances,
    PopulationUniverse,
};
use fsl_eval::simulation::{ExpansionFailure, ExpansionLimit};
use fsl_eval::temporal::{DecisiveStop, TemporalOutcome, TemporalRefusal};
use fsl_semantics::model::observation::{admit_trace_snapshot, AdmissionUsage};
use ix_trace_rs::implements;
use serde::Deserialize;

use super::temporal::{decisive_over, observed_disposition, refused};
use super::trace_refusal::{ClauseSite, TraceSite};
use super::NativeConstructionFailure;
use super::{ClauseDisposition, ClauseRunUsage, CompiledRun};
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, Lasso, TemporalCounterexample, UndefinedEvaluation, UndefinedSite,
};
use fsl_replay_certificate_check::model_check::replay::{
    ModelTraceEnd, ModelTraceRefusal, ModelTraceRun,
};
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_replay_engine::model_check::trace_engine::{
    evaluate_model_trace, evaluate_model_trace_at_activation,
};
use fsl_replay_spine::spine::{OverObject, TemporalUndefinedCause, TemporalVerdict, TraceInput};

/// The `UndefinedEvaluation` of a replayed behaviour whose `outcome` is
/// undefined at the position of `site`, with the steps reaching it.
#[implements("FR-330-AC-21")]
pub(super) fn undefined_evaluation(
    outcome: &Result<TemporalOutcome, TemporalRefusal>,
    site: Option<(
        Vec<fsl_replay_base::model_check::counterexample::ModelStep>,
        UndefinedSite,
    )>,
) -> Option<(
    Vec<fsl_replay_base::model_check::counterexample::ModelStep>,
    UndefinedEvaluation,
)> {
    let Ok(TemporalOutcome::Undefined(undefined)) = outcome else {
        return None;
    };
    let (prefix, site) = site.filter(|(_, site)| site.position == undefined.at.index())?;
    let cause = undefined.cause.clone();
    Some((prefix, UndefinedEvaluation { site, cause }))
}

/// What a model-arm run reports besides its disposition.
pub(crate) struct ModelRun {
    pub(crate) disposition: ClauseDisposition,
    pub(crate) usage: ClauseRunUsage,
    pub(crate) decisive: Option<fsl_replay_base::result::TemporalDecisive>,
    pub(crate) counterexample:
        Option<fsl_replay_base::model_check::counterexample::ModelClauseCounterexample>,
}

/// The snapshot members the universes are read from.
#[derive(Deserialize)]
struct SnapshotRead {
    model: ModelRead,
    #[serde(default)]
    populations: Vec<PopulationRead>,
}

#[derive(Deserialize)]
struct ModelRead {
    identity: String,
}

#[derive(Deserialize)]
struct PopulationRead {
    population: fsl_semantics::model::key::PopulationKey,
    #[serde(default)]
    complete: bool,
    #[serde(default)]
    objects: Vec<ObjectRead>,
}

#[derive(Deserialize)]
struct ObjectRead {
    key: String,
}

/// FSpec FR-520's universes: one per complete population the universe
/// snapshots declare, its keys the union of their objects' keys in reference
/// order. `None` when an admitted snapshot is not there to read.
pub(super) fn universes(
    snapshots: &fsl_semantics::model::observation::DocumentProvision,
    documents: &[fsl_semantics::model::observation::DocumentRef],
) -> Option<Vec<PopulationUniverse>> {
    let mut found: BTreeMap<DeclarationKey, (Vec<String>, BTreeSet<String>)> = BTreeMap::new();
    for reference in documents {
        let bytes = snapshots.get(reference)?;
        let read = serde_json::from_slice::<SnapshotRead>(bytes).ok()?;
        for population in read
            .populations
            .iter()
            .filter(|population| population.complete)
        {
            let (keys, seen) = found
                .entry(DeclarationKey {
                    package: read.model.identity.clone(),
                    node: population.population.to_string(),
                })
                .or_default();
            for object in &population.objects {
                if seen.insert(object.key.clone()) {
                    keys.push(object.key.clone());
                }
            }
        }
    }
    Some(
        found
            .into_iter()
            .map(|(population, (keys, _))| PopulationUniverse { population, keys })
            .collect(),
    )
}

/// The behaviour a model-arm trace supplies, as the counterexample payload
/// the replay re-executes: the loop's steps follow the prefix's, and a
/// terminal stutter loop lists no step of its own (ADR-018 SM-4). The steps
/// are copied under the route's bounds, their list reserved before it grows.
///
/// # Errors
///
/// The route's stop while a step is copied or the list is reserved.
pub(super) fn behaviour_payload(
    prefix: &[fsl_replay_base::model_check::counterexample::ModelStep],
    repeat: &[fsl_replay_base::model_check::counterexample::ModelStep],
    terminal_stutter: bool,
    instance: fsl_eval::model_subject::ModelInstance,
    ctx: &EvalContext<'_>,
) -> Result<TemporalCounterexample, Stop> {
    let entry = prefix.len();
    let count = prefix.len().saturating_add(repeat.len());
    let mut steps = Vec::new();
    super::temporal::reserve_items(&mut steps, count)?;
    for step in prefix.iter().chain(repeat) {
        steps.push(step.copy_within(ctx.bounds(), ctx.builder())?);
    }
    let lasso_entry = if terminal_stutter { steps.len() } else { entry };
    Ok(TemporalCounterexample {
        initial_state: 0,
        prefix: steps,
        over_binding: Some(instance),
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry: lasso_entry,
            terminal_stutter,
            terminal_stutter_delay: None,
        }),
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    })
}

/// FR-330 "Admit" and "Evaluate" for `TraceInput::Model`.
#[implements("FR-330-AC-20")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub(super) fn run_model(
    run: &CompiledRun<'_>,
    node: &CheckedTemporalClauseNode,
    trace: &TraceInput,
    over: Option<&OverObject>,
    ctx: &mut EvalContext<'_>,
    activation_probe: Option<&super::ModelActivationProbe>,
) -> ModelRun {
    let TraceInput::Model {
        initial,
        universes: universe_documents,
        prefix,
        repeat,
        terminal_stutter,
        max_candidates,
    } = trace
    else {
        return faulted_run("model-run-has-a-model-trace");
    };
    let mut admitted = AdmissionUsage::default();
    let stopped = |disposition, admitted: AdmissionUsage| ModelRun {
        disposition,
        usage: ClauseRunUsage {
            admission_consumed: admitted,
            ..ClauseRunUsage::default()
        },
        decisive: None,
        counterexample: None,
    };
    if let Some(cause) = ctx.bounds().cancel().cause() {
        return stopped(
            ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
            admitted,
        );
    }
    let Some(over) = over else {
        return stopped(
            refused(
                "invalid-value",
                BTreeMap::from([("member", "over".to_owned())]),
            ),
            admitted,
        );
    };
    let clause = node.clause();
    let (_, over_type) = clause.over();
    // FR-645: a model behaviour whose loop holds no step is refused, as a
    // lasso with an empty loop is (FR-329-AC-3).
    if repeat.is_empty() && !*terminal_stutter {
        let site = ClauseSite {
            package: run.package,
            node,
        };
        return stopped(
            ClauseDisposition::TraceRefused(Box::new(site.empty_loop())),
            admitted,
        );
    }
    // FR-330: the universe snapshots are observations of the trace, admitted
    // by FR-106 before the behaviour is simulated over their populations.
    let graph = run.package.checker_record();
    for document in universe_documents {
        if let Some(cause) = ctx.bounds().cancel().cause() {
            return stopped(
                ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
                admitted,
            );
        }
        match admit_trace_snapshot(
            graph.model_inputs(),
            graph.scope().types(),
            run.packages,
            run.model_limits,
            run.provisions.snapshots,
            document,
            run.observation_limits,
            &[],
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok((_, usage)) => {
                admitted.document_bytes =
                    admitted.document_bytes.saturating_add(usage.document_bytes);
                admitted.objects = admitted.objects.saturating_add(usage.objects);
                admitted.values = admitted.values.saturating_add(usage.values);
            }
            Err(failure) => return stopped(ClauseDisposition::Admit(failure), admitted),
        }
    }
    let Some(universes) = universes(run.provisions.snapshots, universe_documents) else {
        return faulted_run("admitted-universe-snapshot-reads");
    };
    let request = ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(run.package),
        packages: run.packages,
        snapshots: run.provisions.snapshots,
        initial: vec![initial.clone()],
        universes,
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: run.model_limits,
            observation: run.observation_limits,
            expansion: ExpansionLimits {
                max_candidates: *max_candidates,
            },
            emit: run.emit,
        },
    };
    let system = ModelSystem::new(request, ctx);
    let system = match (ctx.bounds().cancel().cause(), system) {
        (Some(cause), _) => {
            return stopped(
                ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
                admitted,
            );
        }
        (None, Ok(system)) => system,
        (None, Err(failure)) => return stopped(ClauseDisposition::Admit(failure), admitted),
    };
    let instances = match claim_instances(&system, over_type, ctx) {
        Ok(instances) => instances,
        Err(disposition) => return stopped(*disposition, admitted),
    };
    let Some(instance) = instances
        .as_slice()
        .iter()
        .find(|instance| instance.key == over.key)
        .cloned()
    else {
        return stopped(
            refused(
                "wrong-role-mapping",
                BTreeMap::from([
                    ("population", over.population.to_string()),
                    ("object", over.key.clone()),
                ]),
            ),
            admitted,
        );
    };
    let letters = match system.clause_letters(node, ctx) {
        Ok(letters) => letters,
        Err(fsl_eval::simulation::model::LettersRefusal::ReferenceBindingsAdmission(failure)) => {
            return stopped(ClauseDisposition::Admit(failure), admitted);
        }
        Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
            return stopped(
                ClauseDisposition::Temporal(TemporalVerdict::Incomplete(Box::new(stop))),
                admitted,
            );
        }
        Err(_) => return faulted_run("model-clause-has-letters"),
    };
    let payload = match behaviour_payload(prefix, repeat, *terminal_stutter, instance, ctx) {
        Ok(payload) => payload,
        Err(stop) => return stopped(super::temporal::carried_stop(ctx, stop), admitted),
    };
    let evaluator_clause = clause;
    let outcome = match activation_probe {
        Some(probe) => evaluate_model_trace_at_activation(
            &system, &payload, evaluator_clause, &letters, ctx, probe.at,
        ),
        None => evaluate_model_trace(&system, &payload, evaluator_clause, &letters, ctx),
    };
    let evaluated = match outcome {
        Ok(ModelTraceEnd::Evaluated(evaluated)) => *evaluated,
        Ok(ModelTraceEnd::Stopped(stop)) => {
            return stopped(expansion_stop(stop), admitted);
        }
        Err(refusal) => return stopped(replay_refusal(refusal, ctx), admitted),
    };
    let ModelTraceRun {
        bound_over,
        terminal_state,
        use_failure,
        outcome,
        activation,
        decisive,
        observation,
        undefined,
        ..
    } = evaluated;
    if let Some(failure) = use_failure {
        return stopped(
            ClauseDisposition::UseSource {
                failure,
                slot: None,
            },
            admitted,
        );
    }
    let undefined = undefined_evaluation(&outcome, undefined);
    let (mut disposition, _) = observed_disposition(
        None,
        outcome,
        run.package.checker_record(),
        run.sources,
        ctx,
    );
    if activation.is_some_and(|entry| entry.clause_inactive)
        && matches!(disposition, ClauseDisposition::Temporal(TemporalVerdict::Holds))
    {
        disposition = ClauseDisposition::Temporal(TemporalVerdict::Inactive);
    }
    let violated = matches!(
        disposition,
        ClauseDisposition::Temporal(TemporalVerdict::Violated { .. })
    );
    let mut decisive_record = None;
    let mut disposition = disposition;
    if violated {
        match decisive {
            Some(Ok(Some(atom))) => {
                let holds = matches!(
                    clause.formula().nodes().get(atom.atom.index()),
                    Some(FormulaNode::Holds)
                );
                if let (true, Some(observed)) = (holds, observation) {
                    match decisive_over(
                        run,
                        node,
                        atom,
                        &observed.over,
                        &[],
                        &observed.environment,
                        ObservationIdentity {
                            authority: observed.identity.authority,
                            identity: observed.identity.identity,
                        },
                        ctx,
                    ) {
                        Ok(record) => decisive_record = record,
                        Err(stopped_at) => disposition = *stopped_at,
                    }
                }
            }
            Some(Err(DecisiveStop::NativeConstruction(outcome))) => {
                disposition = ClauseDisposition::TemporalRefusal(
                    super::TemporalTraceRefusal::NativeConstruction(
                        NativeConstructionFailure::from_outcome(*outcome),
                    ),
                );
            }
            Some(Err(DecisiveStop::Incomplete(incomplete))) => {
                disposition = ClauseDisposition::Temporal(TemporalVerdict::Incomplete(incomplete));
            }
            Some(Err(DecisiveStop::FamilyIncomplete(cause))) => {
                disposition = ClauseDisposition::Temporal(TemporalVerdict::FamilyIncomplete(
                    Box::new(*cause),
                ));
            }
            Some(Err(DecisiveStop::Encoding(error))) => {
                disposition = ClauseDisposition::TemporalRefusal(
                    fsl_replay_spine::spine::temporal_verdict::trace_refusal(
                        TemporalRefusal::Encoding(error),
                    ),
                );
            }
            Some(Err(DecisiveStop::Fault(internal))) => {
                disposition = ClauseDisposition::EvaluateFault(internal);
            }
            Some(Ok(None)) | None => {}
        }
    }
    let (disposition, counterexample) = model_counterexample(
        clause,
        disposition,
        payload,
        bound_over,
        terminal_state,
        undefined,
    );
    if let Some(probe) = activation_probe.filter(|_| matches!(
        disposition,
        ClauseDisposition::Temporal(TemporalVerdict::Holds | TemporalVerdict::Violated { .. } | TemporalVerdict::Inactive)
    )) {
        probe.observation.set(activation);
    }
    ModelRun {
        counterexample,
        disposition,
        usage: ClauseRunUsage {
            admission_consumed: admitted,
            ..ClauseRunUsage::default()
        },
        decisive: decisive_record,
    }
}

/// FR-931 `cross_evaluate.initial`: the valuation of the temporal clause
/// `name` over every behaviour of 1 to `max_steps` steps of the model
/// subject built from the one snapshot `initial`, for every instance of the
/// clause's `over` parameter. The subject's initial state is the snapshot
/// and its universes are the complete populations the snapshot declares,
/// each in ascending key order (FR-125 instancing). The caller refuses an
/// incomplete population before the run; an admission refusal is the run's
/// disposition, and the route's stop is carried.
pub(super) fn run_behaviours(
    run: &CompiledRun<'_>,
    name: &str,
    initial: &fsl_semantics::model::observation::DocumentRef,
    max_steps: usize,
    ctx: &mut EvalContext<'_>,
) -> ClauseDisposition {
    let graph = run.package.checker_record();
    let Some(node) = graph
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
    else {
        return ClauseDisposition::MissingName {
            name: name.to_owned(),
        };
    };
    if let Err(failure) = admit_trace_snapshot(
        graph.model_inputs(),
        graph.scope().types(),
        run.packages,
        run.model_limits,
        run.provisions.snapshots,
        initial,
        run.observation_limits,
        &[],
        ctx.bounds(),
        ctx.builder(),
    ) {
        return ClauseDisposition::Admit(failure);
    }
    let Some(mut universes) = universes(run.provisions.snapshots, std::slice::from_ref(initial))
    else {
        return faulted_run("admitted-universe-snapshot-reads").disposition;
    };
    for universe in &mut universes {
        universe.keys.sort();
    }
    let request = ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(run.package),
        packages: run.packages,
        snapshots: run.provisions.snapshots,
        initial: vec![initial.clone()],
        universes,
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: run.model_limits,
            observation: run.observation_limits,
            expansion: ExpansionLimits {
                max_candidates: fsl_replay_spine::spine::DEFAULT_MODEL_MAX_CANDIDATES,
            },
            emit: run.emit,
        },
    };
    let system = match ModelSystem::new(request, ctx) {
        Ok(system) => system,
        Err(failure) => return ClauseDisposition::Admit(failure),
    };
    let clause = node.clause();
    let instances = match listed_instances(&system, &clause.over().1, ctx) {
        Ok(instances) => instances,
        Err(disposition) => return *disposition,
    };
    let letters = match system.clause_letters(node, ctx) {
        Ok(letters) => letters,
        Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
            return ClauseDisposition::Temporal(TemporalVerdict::Incomplete(Box::new(stop)));
        }
        Err(_) => return faulted_run("model-clause-has-letters").disposition,
    };
    let evaluator_clause = clause;
    match fsl_replay_engine::model_check::trace_engine::behaviour_valuations(
        &system,
        evaluator_clause,
        &letters,
        &instances,
        max_steps,
        ctx,
    ) {
        Ok(behaviours) => {
            match super::TemporalValuation::from_node(node, graph, None, Some(behaviours), ctx) {
                Ok(valuation) => ClauseDisposition::TemporalValuation(Box::new(valuation)),
                Err(stop) => super::temporal::carried_stop(ctx, stop),
            }
        }
        Err(refusal) => behaviour_valuation_refusal(refusal, ctx),
    }
}

/// The instances a behaviour enumeration runs over. This path enumerates
/// every behaviour of a clause and checks no recorded binding, so an empty
/// list is a valid empty result. A stop while the instances are listed is
/// carried.
fn listed_instances(
    system: &ModelSystem<'_>,
    over: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<Vec<fsl_eval::model_subject::ModelInstance>, Box<ClauseDisposition>> {
    system
        .instances(over, ctx.bounds(), ctx.builder())
        .map_err(|refusal| match refusal {
            fsl_eval::simulation::NotSimulated::Stopped(stop) => Box::new(
                ClauseDisposition::Temporal(TemporalVerdict::Incomplete(Box::new(stop))),
            ),
            _ => Box::new(faulted_run("model-instances-are-listed").disposition),
        })
}

/// FR-931 `cross_evaluate.initial` over a checked package: what
/// [`run_package_behaviours`] reads.
pub struct PackageBehaviours<'a> {
    /// The package route's model-check input.
    pub input: fsl_replay_spine::replay_model_input::PackageModelCheckInput<'a>,
    /// The package form of the temporal clause.
    pub clause: &'a filament_checked::model::temporal::CheckedTemporalClause,
    /// The clause node's key.
    pub key: &'a filament_exact::NodeKey,
    /// The domain packages the package selects.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// The limits admission re-normalizes the domain packages under.
    pub model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    /// The snapshot documents, holding `initial`.
    pub snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    /// The snapshot the subject starts from.
    pub initial: &'a fsl_semantics::model::observation::DocumentRef,
    /// FR-106's observation limits.
    pub observation_limits: fsl_semantics::model::observation::ObservationLimits,
    /// The route's value limits.
    pub accounting: filament_exact::ValueLimits,
    /// The caller's cancellation handle for the whole route.
    pub cancel: &'a filament_exact::Cancel,
    /// The longest behaviour, in steps.
    pub max_steps: usize,
    /// The ceiling on the bytes of each package emission the run makes
    /// (`emit.output_bytes`).
    pub emit: fsl_package_base::EmitLimits,
}

/// `run_behaviours` over a checked package: the valuation of the clause
/// over every behaviour of 1 to `max_steps` steps of the model subject the
/// snapshot builds, for every instance of the clause's `over` parameter, the
/// atoms read through the package's own evaluator. A refusal or stop is the
/// disposition the source route reports for it.
///
/// # Errors
///
/// The [`ClauseDisposition`] of an admission refusal, a refused behaviour, a
/// broken invariant or the route's carried stop.
pub fn run_package_behaviours(
    request: PackageBehaviours<'_>,
) -> Result<
    fsl_replay_certificate_check::model_check::replay::BehaviourValuations,
    Box<ClauseDisposition>,
> {
    let PackageBehaviours {
        input,
        clause,
        key,
        packages,
        model_limits,
        snapshots,
        initial,
        observation_limits,
        accounting,
        cancel,
        max_steps,
        emit,
    } = request;
    let bounds = fsl_replay_spine::route::route_bounds(accounting, cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let ctx = &mut ctx;
    let Some(mut universes) = universes(snapshots, std::slice::from_ref(initial)) else {
        return Err(Box::new(
            faulted_run("admitted-universe-snapshot-reads").disposition,
        ));
    };
    for universe in &mut universes {
        universe.keys.sort();
    }
    let system = ModelSystem::new(
        ModelSimulationRequest {
            input: input.into_inner(),
            packages,
            snapshots,
            initial: vec![initial.clone()],
            universes,
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: model_limits,
                observation: observation_limits,
                expansion: ExpansionLimits {
                    max_candidates: fsl_replay_spine::spine::DEFAULT_MODEL_MAX_CANDIDATES,
                },
                emit,
            },
        },
        ctx,
    )
    .map_err(|failure| Box::new(ClauseDisposition::Admit(failure)))?;
    let instances = listed_instances(&system, &clause.over().1, ctx)?;
    let letters = match system.package_clause_letters(clause, key, ctx) {
        Ok(letters) => letters,
        Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
            return Err(Box::new(ClauseDisposition::Temporal(
                TemporalVerdict::Incomplete(Box::new(stop)),
            )));
        }
        Err(_) => {
            return Err(Box::new(
                faulted_run("model-clause-has-letters").disposition,
            ))
        }
    };
    let evaluator_clause = clause;
    fsl_replay_engine::model_check::trace_engine::behaviour_valuations(
        &system,
        evaluator_clause,
        &letters,
        &instances,
        max_steps,
        ctx,
    )
    .map_err(|refusal| Box::new(behaviour_valuation_refusal(refusal, ctx)))
}

fn behaviour_valuation_refusal(refusal: ReplayRefusal, ctx: &EvalContext<'_>) -> ClauseDisposition {
    match refusal {
        ReplayRefusal::ObservedTemporalRefusal(
            refusal @ TemporalRefusal::PopulationRefused { .. },
        ) => ClauseDisposition::TemporalRefusal(
            fsl_replay_spine::spine::temporal_verdict::trace_refusal(refusal),
        ),
        other => replay_refusal(other, ctx),
    }
}

/// The disposition of an expansion that stopped before the behaviour was
/// replayed (FR-203, FR-126): the candidate bound it reached and its value
/// in the run, or the kernel stop it carries, carried as the route's stop.
/// A stop that names neither is a fault, never a completed run.
pub(super) fn expansion_stop(stop: ExpansionFailure) -> ClauseDisposition {
    let candidate_limit = stop.limit() == Some(ExpansionLimit::MaxCandidates);
    match stop {
        ExpansionFailure::Stopped(record) if candidate_limit => {
            ClauseDisposition::Temporal(TemporalVerdict::ExpansionLimitReached(record))
        }
        ExpansionFailure::Stopped(record) => {
            ClauseDisposition::Temporal(TemporalVerdict::Incomplete(Box::new(record)))
        }
        ExpansionFailure::Allocation { requested_bytes } => {
            ClauseDisposition::TemporalRefusal(super::TemporalTraceRefusal::NativeConstruction(
                NativeConstructionFailure::Allocation {
                    requested: requested_bytes,
                    location: None,
                },
            ))
        }
        ExpansionFailure::Fault(code) => ClauseDisposition::EvaluateFault(
            filament_semantic_value::catalog::InternalFault::new(code.code(), code.cause()),
        ),
    }
}

/// FR-330 Outputs: the model-arm counterexample of a `Completed(false)`
/// violation, the behaviour as supplied, or of an `Undefined`, the steps
/// reaching the failing position with the evaluation there. As for a supplied
/// trace, a run that cannot build the one its verdict needs is an internal
/// failure.
#[implements("FR-330-AC-19", "FR-330-AC-21")]
pub(super) fn model_counterexample(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    disposition: ClauseDisposition,
    mut behaviour: TemporalCounterexample,
    over: Option<filament_exact::ObjectReference>,
    terminal_state: fsl_eval::simulation::StateKey,
    undefined: Option<(
        Vec<fsl_replay_base::model_check::counterexample::ModelStep>,
        UndefinedEvaluation,
    )>,
) -> (
    ClauseDisposition,
    Option<fsl_replay_base::model_check::counterexample::ModelClauseCounterexample>,
) {
    let (at, interval, built) = match &disposition {
        ClauseDisposition::Temporal(TemporalVerdict::Violated { at }) => (
            *at,
            fsl_replay_engine::observed_counterexample::step_interval(clause),
            true,
        ),
        ClauseDisposition::Temporal(TemporalVerdict::Undefined { at, cause })
            if !matches!(cause, TemporalUndefinedCause::InsufficientData { .. }) =>
        {
            let built = match undefined {
                Some((prefix, evaluation)) => {
                    behaviour.prefix = prefix;
                    behaviour.lasso = None;
                    behaviour.kind = CounterexampleKind::UndefinedEvaluation(evaluation);
                    true
                }
                None => false,
            };
            (*at, None, built)
        }
        _ => return (disposition, None),
    };
    behaviour.fairness = clause.fairness().to_vec();
    match over.filter(|_| built) {
        Some(over) => (
            disposition,
            Some(
                fsl_replay_base::model_check::counterexample::ModelClauseCounterexample {
                    behaviour,
                    over,
                    terminal_state,
                    trace_position: fsl_eval::temporal::TemporalPosition::new(at),
                    interval,
                },
            ),
        ),
        None => (
            faulted_run("violation-has-its-counterexample").disposition,
            None,
        ),
    }
}

/// The non-empty instance set a recorded object binding must name, or the
/// disposition that refuses the binding. The instance set and its refusals
/// are `ModelSystem::claim_instances`'; an empty claim refuses the binding
/// and the engine's simulation refusal is kept.
#[implements("FR-330-AC-20")]
pub(super) fn claim_instances(
    system: &ModelSystem<'_>,
    over: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<ClaimInstances, Box<ClauseDisposition>> {
    system
        .claim_instances(over, ctx.bounds(), ctx.builder())
        .map_err(|refusal| {
            let refusal = match refusal {
                NoClaimInstances::NotSimulated(fsl_eval::simulation::NotSimulated::Stopped(
                    stop,
                )) => {
                    return Box::new(ClauseDisposition::Temporal(TemporalVerdict::Incomplete(
                        Box::new(stop),
                    )))
                }
                NoClaimInstances::NotSimulated(refusal) => {
                    ModelTraceRefusal::NotSimulated(Box::new(refusal))
                }
                NoClaimInstances::NoInitialState | NoClaimInstances::NoInstance => {
                    ModelTraceRefusal::OverBinding
                }
            };
            Box::new(replay_refusal(
                ReplayRefusal::ModelTrace(Box::new(refusal)),
                ctx,
            ))
        })
}

/// The disposition of a refused model-arm re-execution: the subject's own
/// admission failure, the route's carried stop, or
/// `invalid_runtime_input`/`invalid-value` naming why.
pub(super) fn replay_refusal(refusal: ReplayRefusal, ctx: &EvalContext<'_>) -> ClauseDisposition {
    match refusal {
        ReplayRefusal::Stopped(record) => match ctx.bounds().cancel().cause() {
            Some(cause) => ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
            None => ClauseDisposition::Temporal(TemporalVerdict::Incomplete(record)),
        },
        ReplayRefusal::Admission(failure) => ClauseDisposition::Admit(failure),
        ReplayRefusal::ObservedTemporalRefusal(TemporalRefusal::PopulationRefused {
            refusal,
            ..
        }) => {
            use fsl_replay_spine::spine::{CallOutcome, CallRefusal};
            let record = match fsl_foundation::diagnostic::kernel_refusal_record(
                &refusal,
                None,
                &fsl_foundation::diagnostic::Spelling::new(ctx.bounds(), ctx.builder()),
            ) {
                Ok(Some(record)) => record,
                Ok(None) => {
                    return faulted_run("population-refusal-has-a-catalog-record").disposition
                }
                Err(stop) => return super::temporal::carried_stop(ctx, stop),
            };
            ClauseDisposition::Evaluate(CallOutcome::Refused(CallRefusal::Record {
                code: record.code(),
                fields: record.fields().clone(),
                locus: None,
                location: None,
            }))
        }
        ReplayRefusal::ConsumingUse { failure, .. } => ClauseDisposition::UseSource {
            failure: *failure,
            slot: None,
        },
        other => refused(
            "invalid-value",
            BTreeMap::from([("reason", other.to_string())]),
        ),
    }
}

/// Builds the model-clause run for a replay invariant failure.
fn faulted_run(invariant: &'static str) -> ModelRun {
    ModelRun {
        disposition: ClauseDisposition::EvaluateFault(fsl_replay_base::fault::identity(
            "temporal", invariant,
        )),
        usage: ClauseRunUsage::default(),
        decisive: None,
        counterexample: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_foundation::stop_record::{StopCause, StopRecord, StopUnit};

    /// FR-255: the candidate bound is reported as `max_candidates`, raised by
    /// `expansion.max_candidates`, with the value the run ran under.
    #[test]
    fn a_stop_at_the_candidate_bound_names_max_candidates() {
        let stop = StopRecord::named_limit(
            StopCause::SearchLimit,
            "expansion.max_candidates",
            7,
            8,
            StopUnit::Count,
        )
        .expect("a configured candidate limit");
        let disposition = expansion_stop(ExpansionFailure::Stopped(stop.clone()));
        let ClauseDisposition::Temporal(TemporalVerdict::ExpansionLimitReached(reached)) =
            &disposition
        else {
            panic!("a stop at the candidate bound is a limit");
        };
        assert_eq!(reached, &stop);
    }

    /// A stop that names no bound is a fault, never a completed run.
    #[test]
    fn a_stop_with_no_named_limit_is_a_fault() {
        let stop = ExpansionFailure::Fault(CatalogCode::new(
            "resource_exhausted",
            "insufficient-next-charge",
        ));
        assert!(matches!(
            expansion_stop(stop),
            ClauseDisposition::EvaluateFault(_)
        ));
    }
}
