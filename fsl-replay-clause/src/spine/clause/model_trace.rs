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
use filament_exact::ValueType;
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_eval::simulation::model::{
    ClaimInstances, ExpansionLimits, ModelSimulationRequest, ModelSystem, NoClaimInstances,
    PopulationUniverse,
};
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop};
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
use fsl_replay_base::model_check::limits::meter_bound;
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};
use fsl_replay_certificate_check::model_check::replay::{
    ModelTraceEnd, ModelTraceRefusal, ModelTraceRun,
};
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_replay_engine::model_check::trace_engine::evaluate_model_trace;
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
/// terminal stutter loop lists no step of its own (ADR-018 SM-4).
pub(super) fn behaviour_payload(
    prefix: &[fsl_replay_base::model_check::counterexample::ModelStep],
    repeat: &[fsl_replay_base::model_check::counterexample::ModelStep],
    terminal_stutter: bool,
    instance: fsl_eval::model_subject::ModelInstance,
) -> TemporalCounterexample {
    let entry = prefix.len();
    let mut steps = prefix.to_vec();
    steps.extend(repeat.iter().cloned());
    TemporalCounterexample {
        initial_state: 0,
        prefix: steps.clone(),
        over_binding: Some(instance),
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry: if terminal_stutter { steps.len() } else { entry },
            terminal_stutter,
            terminal_stutter_delay: None,
        }),
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    }
}

/// FR-330 "Admit" and "Evaluate" for `TraceInput::Model`.
#[implements("FR-330-AC-20")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub(super) fn run_model(
    run: &CompiledRun<'_>,
    node: &CheckedTemporalClauseNode,
    trace: &TraceInput,
    over: Option<&OverObject>,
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
    let cancel = run.cancel.cloned().unwrap_or_default();
    if let Some(cause) = cancel.cause() {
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
        if let Some(cause) = cancel.cause() {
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
            meter: run.accounting,
            emit: run.emit,
        },
    };
    let system = ModelSystem::new_with_cancel(request, &cancel);
    let system = match (cancel.cause(), system) {
        (Some(cause), _) => {
            return stopped(
                ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
                admitted,
            );
        }
        (None, Ok(system)) => system,
        (None, Err(failure)) => return stopped(ClauseDisposition::Admit(failure), admitted),
    };
    let instances = match claim_instances(&system, over_type) {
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
    let letters = match system.clause_letters(node) {
        Ok(letters) => letters,
        Err(fsl_eval::simulation::model::LettersRefusal::ReferenceBindingsAdmission(failure)) => {
            return stopped(ClauseDisposition::Admit(failure), admitted);
        }
        Err(_) => return faulted_run("model-clause-has-letters"),
    };
    let payload = behaviour_payload(prefix, repeat, *terminal_stutter, instance);
    let evaluator_clause = clause;
    let evaluated = match evaluate_model_trace(
        &system,
        &payload,
        evaluator_clause,
        &letters,
        run.accounting,
        &cancel,
    ) {
        Ok(ModelTraceEnd::Evaluated(evaluated)) => *evaluated,
        Ok(ModelTraceEnd::Stopped(stop)) => {
            return stopped(
                expansion_stop(&stop, run.accounting, *max_candidates),
                admitted,
            );
        }
        Err(refusal) => return stopped(replay_refusal(refusal), admitted),
    };
    let ModelTraceRun {
        bound_over,
        terminal_state,
        use_failure,
        outcome,
        decisive,
        observation,
        undefined,
        mut meter,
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
    let (disposition, _) = observed_disposition(
        None,
        outcome,
        run.package.checker_record(),
        run.sources,
        &mut meter,
    );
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
                        &mut meter,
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
    ModelRun {
        counterexample,
        disposition,
        usage: ClauseRunUsage::from_meter(&meter, admitted),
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
/// disposition.
pub(super) fn run_behaviours(
    run: &CompiledRun<'_>,
    name: &str,
    initial: &fsl_semantics::model::observation::DocumentRef,
    max_steps: usize,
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
            meter: run.accounting,
            emit: run.emit,
        },
    };
    let system = match ModelSystem::new(request) {
        Ok(system) => system,
        Err(failure) => return ClauseDisposition::Admit(failure),
    };
    let clause = node.clause();
    // This path enumerates every behavior for a package clause. It is not
    // checking a recorded binding, so an empty list is a valid empty result.
    let Ok(instances) = system.instances(&clause.over().1) else {
        return faulted_run("model-instances-are-listed").disposition;
    };
    let letters = match system.clause_letters(node) {
        Ok(letters) => letters,
        Err(_) => return faulted_run("model-clause-has-letters").disposition,
    };
    let evaluator_clause = clause;
    match fsl_replay_engine::model_check::trace_engine::behaviour_valuations(
        &system,
        evaluator_clause,
        &letters,
        &instances,
        max_steps,
        run.accounting,
    ) {
        Ok(behaviours) => ClauseDisposition::TemporalValuation(Box::new(
            super::TemporalValuation::from_node(node, graph, None, Some(behaviours)),
        )),
        Err(refusal) => behaviour_valuation_refusal(refusal),
    }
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
    /// The evaluation meter's accounting limits.
    pub accounting: filament_exact::ScalarLimits,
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
/// The [`ClauseDisposition`] of an admission refusal, a refused behaviour or a
/// broken invariant.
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
        max_steps,
        emit,
    } = request;
    let Some(mut universes) = universes(snapshots, std::slice::from_ref(initial)) else {
        return Err(Box::new(
            faulted_run("admitted-universe-snapshot-reads").disposition,
        ));
    };
    for universe in &mut universes {
        universe.keys.sort();
    }
    let system = ModelSystem::new(ModelSimulationRequest {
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
            meter: accounting,
            emit,
        },
    })
    .map_err(|failure| Box::new(ClauseDisposition::Admit(failure)))?;
    // This route enumerates the complete package behavior set. It does not
    // validate a recorded object binding, and an empty set remains readable.
    let Ok(instances) = system.instances(&clause.over().1) else {
        return Err(Box::new(
            faulted_run("model-instances-are-listed").disposition,
        ));
    };
    let Ok(letters) = system.package_clause_letters(clause, key) else {
        return Err(Box::new(
            faulted_run("model-clause-has-letters").disposition,
        ));
    };
    let evaluator_clause = clause;
    fsl_replay_engine::model_check::trace_engine::behaviour_valuations(
        &system,
        evaluator_clause,
        &letters,
        &instances,
        max_steps,
        accounting,
    )
    .map_err(|refusal| Box::new(behaviour_valuation_refusal(refusal)))
}

fn behaviour_valuation_refusal(refusal: ReplayRefusal) -> ClauseDisposition {
    match refusal {
        ReplayRefusal::ObservedTemporalRefusal(refusal @ TemporalRefusal::PopulationRefused { .. }) =>
            ClauseDisposition::TemporalRefusal(
                fsl_replay_spine::spine::temporal_verdict::trace_refusal(refusal),
            ),
        other => replay_refusal(other),
    }
}

/// The disposition of an expansion that stopped before the behaviour was
/// replayed (FR-203, FR-126): the bound it reached, or the `accounting.*`
/// counter, and its value in the run. A stop that names no bound is a fault,
/// never a completed run.
pub(super) fn expansion_stop(
    stop: &ExpansionStop,
    accounting: filament_exact::ScalarLimits,
    max_candidates: u64,
) -> ClauseDisposition {
    let reached = match stop.limit {
        Some(ExpansionLimit::MaxCandidates) => ReachedLimit {
            limit: ModelCheckLimit::MaxCandidates,
            value: max_candidates,
        },
        Some(ExpansionLimit::EvaluationMeter(counter)) => ReachedLimit {
            limit: ModelCheckLimit::EvaluationMeter { counter },
            value: meter_bound(&accounting, counter),
        },
        None => {
            return ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "model-expansion-stops-at-a-named-limit",
                ),
            );
        }
    };
    ClauseDisposition::Temporal(TemporalVerdict::ExpansionLimitReached(reached))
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
        ClauseDisposition::Temporal(TemporalVerdict::Violated { at }) => {
            (*at, fsl_replay_engine::observed_counterexample::step_interval(clause), true)
        }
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
) -> Result<ClaimInstances, Box<ClauseDisposition>> {
    system.claim_instances(over).map_err(|refusal| {
        let refusal = match refusal {
            NoClaimInstances::NotSimulated(refusal) => {
                ModelTraceRefusal::NotSimulated(Box::new(refusal))
            }
            NoClaimInstances::NoInitialState | NoClaimInstances::NoInstance => {
                ModelTraceRefusal::OverBinding
            }
        };
        Box::new(replay_refusal(ReplayRefusal::ModelTrace(Box::new(refusal))))
    })
}

/// The disposition of a refused model-arm re-execution: the subject's own
/// admission failure, or `invalid_runtime_input`/`invalid-value` naming why.
pub(super) fn replay_refusal(refusal: ReplayRefusal) -> ClauseDisposition {
    match refusal {
        ReplayRefusal::Cancelled(cause) => {
            ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause))
        }
        ReplayRefusal::Admission(failure) => ClauseDisposition::Admit(failure),
        ReplayRefusal::ObservedTemporalRefusal(TemporalRefusal::PopulationRefused { refusal, .. }) => {
            use fsl_replay_spine::spine::{CallOutcome, CallRefusal};
            let Some(record) = fsl_foundation::diagnostic::kernel_refusal_record(&refusal, None) else {
                return faulted_run("population-refusal-has-a-catalog-record").disposition;
            };
            ClauseDisposition::Evaluate(CallOutcome::Refused(CallRefusal::Record {
                code: record.code(), fields: record.fields().clone(), locus: None, location: None,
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

    /// FR-255: the candidate bound is reported as `max_candidates`, raised by
    /// `expansion.max_candidates`, with the value the run ran under.
    #[test]
    fn a_stop_at_the_candidate_bound_names_max_candidates() {
        let stop = ExpansionStop {
            allocation_requested: None,
            cause: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
            limit: Some(ExpansionLimit::MaxCandidates),
        };
        let ClauseDisposition::Temporal(TemporalVerdict::ExpansionLimitReached(reached)) =
            expansion_stop(
                &stop,
                fsl_replay_base::limits::AccountingLimits::default().0,
                7,
            )
        else {
            panic!("a stop at the candidate bound is a limit");
        };
        assert_eq!(reached.limit.as_str(), "max_candidates");
        assert_eq!(reached.limit.setting(), "expansion.max_candidates");
        assert_eq!(reached.value, 7);
    }

    /// A stop that names no bound is a fault, never a completed run.
    #[test]
    fn a_stop_with_no_named_limit_is_a_fault() {
        let stop = ExpansionStop {
            allocation_requested: None,
            cause: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
            limit: None,
        };
        assert!(matches!(
            expansion_stop(
                &stop,
                fsl_replay_base::limits::AccountingLimits::default().0,
                7
            ),
            ClauseDisposition::EvaluateFault(_)
        ));
    }
}
