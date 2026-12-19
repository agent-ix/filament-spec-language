// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-4 over a model subject (FR-189 "Inputs", "Tests" and "Per sample";
//! FR-190): the request, the tests of the subject, and the
//! [`BehaviourSampler`] that draws FR-188's behaviours and reads the checked
//! claim on each with the layer-5 evaluator.
//!
//! A sample of test `j` starts at the test's initial state and draws one
//! step at a time, reading the claim's state predicates at each position
//! with the test's `over` binding bound, until the claim's event or measure
//! is decided: a bounded event when FR-126's monitor decides it or its
//! `h + 1` positions are read, a measure when it ends, is censored or is not
//! activated within its window, a fraction once its window is read. Every
//! predicate the claim reads is read at every position read, as EN-5's
//! product reads them, so the first undefined evaluation along a sample
//! (ADR-018 UE-5) is a function of the positions alone. A regeneration walk
//! reads the long-run fraction's predicate at each position and cuts the
//! behaviour at each return to its initial state's key.

use std::cell::RefCell;
use std::collections::btree_map::Entry;
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::{Arc, Mutex};

use filament_checked::key::DeclarationKey;
use filament_checked::model::probabilistic::Bound as CheckedBound;
use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::CheckedTemporalFormula;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::FractionMeasure;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::Weighting;
use filament_checked::model::task::Workload;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{
    length_amount, Cancel, Identifier, Integer, ObjectReference, Rational, Value, ValueType,
};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::automaton::{translate_body, AutomatonError, Monitor, PropertyAutomaton, StateId};
use fsl_eval::model_subject::{ModelInstance, ModelSubject};
use fsl_eval::simulation::model::{
    advance_timed, step_rewards, ModelSimState, ModelSimulationRequest, ModelSystem,
    NoClaimInstances, PredicateReading, TimedAdvance, TimedRaceStep, TimedRaceStop,
    TimedSampleStop, TimedState, TimedStop, TimedSystem, TransitionId, UndefinedContract,
};
use fsl_eval::simulation::{
    ExpansionStop, NotSimulated, Permutation, ProbabilisticSampler, SampleStop,
    SampledDisagreement, SampledPosition, SampledReplayRefusal, SampledStep, StepAt, SymmetryGroup,
    TimedRecord, TotalAboveDrawRange, TransitionSystem,
};
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::cache::BoundedCache;
use fsl_package::CheckedPackage;
use fsl_replay_base::limits::model_check_limits::DEFAULT_MAX_AUTOMATON_STATES;
use fsl_replay_base::limits::statistical_limits::{StatisticalLimits, TimedSampling};
use fsl_replay_base::model_check::counterexample::{
    ClaimPredicate, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::statistical::claim::{
    ClaimForm, MeasureHorizon, MeasureValue, StatisticalMethod,
};
use fsl_replay_base::statistical::verdict::{
    SampledWitness, StatisticalConfidence, TestProvenance, WitnessValue,
};
use fsl_replay_base::statistical::vocabulary::{
    OnEachRead, StatisticalOutcome, StatisticalRefusal,
};
use fsl_replay_base::statistical::witness::vocabulary::{
    RecordedReading, WitnessReadStop, WitnessReader, WitnessReading,
};
use ix_trace_rs::implements;

use super::claim::{reduce_quantile, ClaimBound, Comparison, MeasureEvent, QuantileComparison};
use super::{
    check_sampled_with_meter, require_statistical, violating, BehaviourSampler, Drawn,
    RegenerationWalk, Sample, SampleHalt, SampledRequest, StatisticalClaim, TestSubject,
    UnitFraction, WalkStep, Weight,
};
use fsl_engine_kernel::engine_kernel::formula_monitor::{read_letter, PlanFault};
use fsl_engine_kernel::model_check::false_extension::false_extension_rejects;
use fsl_engine_kernel::model_check::reduce::admit;
use fsl_eval::probabilistic::{FormulaState, MonitorVerdict};
use fsl_route::reductions::SymmetryDeclaration;

pub(super) mod idle_clock;
mod window;

use window::{ReplayHalt, Replayed};

/// FR-189's statistical request over a model subject.
pub struct StatisticalRequest<'a> {
    /// FR-125's model subject.
    pub subject: ModelSubject<'a>,
    /// FR-186's checked claim: under a workload, with confidence parameters.
    pub claim: fsl_semantics::source::ClaimRef<'a>,
    /// The method.
    pub method: StatisticalMethod,
    /// The seed.
    pub seed: u64,
    /// Number of concurrent sample workers requested (FR-191); zero is
    /// refused before admission or sampling.
    pub workers: usize,
    /// The sampler, checked by identity: `filament.simulation.sampler/v1`.
    pub sampler: DefinitionRef,
    /// The budgets (FR-191).
    pub limits: StatisticalLimits,
    /// The most sampled witnesses kept beside an undefined one (FR-193).
    pub max_witnesses: u32,
    /// The symmetry declarations (ADR-021 SYM-5); empty selects none. Under
    /// an admitted declaration, when the workload and every random
    /// distribution are invariant under its group, one test runs per orbit
    /// of (initial state, binding) pairs (FR-189 "Tests", ADR-024 RX-1).
    /// Workload weights are per operation and a support holds no reference
    /// (S3 refuses a reference literal), so the invariance condition always
    /// holds today. SYM-4's closure is not checked: only given pairs merge.
    pub symmetry: Vec<SymmetryDeclaration>,
    /// The timed sampler settings (FR-254); ignored for untimed subjects.
    pub timed_sampling: TimedSampling,
}

/// FR-875 "Profile boundary": read the instance set of an `on each` claim
/// requested with statistical evidence. No sample is drawn.
#[implements("FR-875-AC-1", "FR-875-AC-5")]
fn read_on_each(
    simulation: ModelSimulationRequest<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    cancel: &Cancel,
) -> OnEachRead {
    if let Err(error) = fsl_engine_kernel::engine_kernel::claim_identity::claim_identity(claim) {
        return OnEachRead::Document(error.into());
    }
    let admitted = ModelSystem::new_with_cancel(simulation, cancel);
    if let Some(cause) = cancel.tripped() {
        return OnEachRead::Cancelled(cause);
    }
    let system = match admitted {
        Ok(system) => system,
        Err(failure) => return OnEachRead::Admission(Box::new(failure)),
    };
    match fsl_engine_kernel::engine_kernel::on_each_instancing::on_each_has_instance(
        &system, claim, cancel,
    ) {
        Ok(
            fsl_engine_kernel::engine_kernel::on_each_instancing::OnEachInstances::NoInitialState,
        ) => OnEachRead::NoInitialState,
        Ok(fsl_engine_kernel::engine_kernel::on_each_instancing::OnEachInstances::NoInstance) => {
            OnEachRead::NoInstance
        }
        Ok(fsl_engine_kernel::engine_kernel::on_each_instancing::OnEachInstances::Some) => {
            OnEachRead::Unimplemented
        }
        Err(error) => OnEachRead::Document(error),
    }
}

/// FR-189: decide `request`'s claim over its subject, polling `cancel`
/// before each draw and each step.
///
/// The claim is refused before the subject is read when only exact evidence
/// decides it ([`require_statistical`]) or the method does not decide its
/// form; the subject is then admitted, its tests listed, and the claim
/// decided by the sampled-checking route over FR-188's behaviours.
///
/// # Errors
///
/// [`StatisticalRefusal::EveryScheduler`], [`StatisticalRefusal::ExactOnlyForm`]
/// or [`StatisticalRefusal::MissingConfidence`] for a claim only exact
/// evidence decides; [`StatisticalRefusal::NotStatistical`];
/// [`StatisticalRefusal::Admission`] when the subject does not admit;
/// [`StatisticalRefusal::RequiresBound`] when the `over` type's population has
/// no universe; [`StatisticalRefusal::Workers`] for zero workers;
/// [`StatisticalRefusal::GeneratorMismatch`]; and every refusal returned by
/// sampled checking.
#[implements("FR-191-AC-8")]
pub fn check_statistical(
    request: StatisticalRequest<'_>,
    cancel: &Cancel,
) -> Result<StatisticalOutcome, StatisticalRefusal> {
    check_statistical_inner(request, cancel, None, None)
}

/// The references written for one statistical run.
#[derive(Default)]
pub struct StatisticalOutput {
    /// The optional sampled verdict reference.
    pub verdict: Option<fsl_replay_base::reference_codec::ReferenceOutput>,
    /// The optional reference to the sampled transition system.
    pub transition: Option<fsl_replay_base::reference_codec::ReferenceOutput>,
}

/// Backend output keeps the engine's native refusal distinct from a typed
/// reference conversion refusal made against that engine's actual runtime.
pub enum StatisticalOutputRefusal {
    /// EN-4 refused the statistical claim or its execution.
    Statistical(StatisticalRefusal),
    /// Writing sampled references refused a native value.
    Reference(fsl_replay_base::reference_codec::ReferenceOutputError),
    /// Encoding sampled evidence refused the wire value.
    Wire(fsl_replay_base::outcome::counterexample::CounterexampleWireError),
}

/// Check a statistical request while retaining the references needed by the
/// analysis adapter to settle its result.
#[implements("FR-940-AC-61", "FR-741-AC-1")]
pub fn check_statistical_with_references(
    request: StatisticalRequest<'_>,
    cancel: &Cancel,
) -> Result<(StatisticalOutcome, StatisticalOutput), StatisticalOutputRefusal> {
    use fsl_replay_base::reference_codec::ReferenceOutputKind;
    let mut converted = Ok(StatisticalOutput::default());
    let mut write = |system: &ModelSystem<'_>, outcome: &mut StatisticalOutcome| {
        let verdict = if let StatisticalOutcome::Completed(verdict) = &*outcome {
            match fsl_replay_base::statistical::wire::statistical_verdict_wire(verdict) {
                Ok(wire) => Some(wire),
                Err(cause) => {
                    converted = Err(StatisticalOutputRefusal::Wire(cause));
                    return;
                }
            }
        } else {
            None
        };
        converted = fsl_engine_kernel::engine_kernel::reference_system::with_system(
            system,
            cancel,
            |scope| {
                let mut output = StatisticalOutput::default();
                if let Some(verdict) = &verdict {
                    output.verdict = Some(
                        scope.retain_output(verdict, ReferenceOutputKind::StatisticalVerdict)?,
                    );
                }
                if let StatisticalOutcome::Unsupported { cause, .. } = &*outcome {
                    use fsl_replay_base::statistical::vocabulary::StatisticalUnsupported;
                    output.transition = match cause {
                        StatisticalUnsupported::NotMarkov(cause) => {
                            Some(scope.retain_transition(&cause.drawn_transition)?)
                        }
                        StatisticalUnsupported::NotStochastic { identity, .. } => {
                            Some(scope.retain_transition(identity)?)
                        }
                        StatisticalUnsupported::TotalAboveDrawRange { .. }
                        | StatisticalUnsupported::NotStochasticIdleTail { .. } => None,
                    };
                }
                Ok(output)
            },
        )
        .map(Option::unwrap_or_default)
        .map_err(StatisticalOutputRefusal::Reference);
    };
    let outcome = check_statistical_inner(request, cancel, None, Some(&mut write))
        .map_err(StatisticalOutputRefusal::Statistical)?;
    converted.map(|output| (outcome, output))
}

/// The model-sample event visible to the test-only worker observer.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[implements("FR-191-AC-8")]
pub enum ModelSampleEvent {
    /// A worker began processing the named trace.
    Started,
    /// The model route entered the sample's evaluator before ordered charges.
    Evaluating,
    /// A worker finished drawing the named trace.
    Finished,
}

#[derive(Clone, Copy)]
#[implements("FR-191-AC-8")]
enum WorkerSampleEvent {
    Started,
    Evaluating,
    Finished,
}

type WorkerSampleObserver = Arc<dyn Fn(u64, WorkerSampleEvent) + Send + Sync>;

/// Run a model claim while reporting sample-worker start and finish events.
/// This test-support entry observes the model route's worker task lifecycle;
/// production callers use [`check_statistical`].
#[cfg(feature = "test-support")]
pub fn check_statistical_with_worker_observer<F>(
    request: StatisticalRequest<'_>,
    cancel: &Cancel,
    observer: F,
) -> Result<StatisticalOutcome, StatisticalRefusal>
where
    F: Fn(u64, ModelSampleEvent) + Send + Sync + 'static,
{
    let observer = Arc::new(observer);
    let adapter: WorkerSampleObserver = Arc::new(move |trace, event| {
        observer(
            trace,
            match event {
                WorkerSampleEvent::Started => ModelSampleEvent::Started,
                WorkerSampleEvent::Evaluating => ModelSampleEvent::Evaluating,
                WorkerSampleEvent::Finished => ModelSampleEvent::Finished,
            },
        )
    });
    check_statistical_inner(request, cancel, Some(adapter), None)
}

type StatisticalOutputObserver<'a> = dyn FnMut(&ModelSystem<'_>, &mut StatisticalOutcome) + 'a;

#[implements("FR-191-AC-8")]
fn check_statistical_inner(
    request: StatisticalRequest<'_>,
    cancel: &Cancel,
    worker_observer: Option<WorkerSampleObserver>,
    output: Option<&mut StatisticalOutputObserver<'_>>,
) -> Result<StatisticalOutcome, StatisticalRefusal> {
    let StatisticalRequest {
        subject,
        claim,
        method,
        seed,
        workers,
        sampler,
        limits,
        max_witnesses,
        symmetry,
        timed_sampling,
    } = request;
    // The one gate for an `on each` claim, before any check that assumes a
    // claim a sample can decide.
    if claim.activation().is_each() {
        let read = read_on_each(subject.simulation, claim, cancel);
        return Err(StatisticalRefusal::OnEach(Box::new(read)));
    }
    if workers == 0 {
        return Err(StatisticalRefusal::Workers);
    }
    require_statistical(claim)?;
    let (statistical, reading) = reduce(claim)?;
    let scalar_limits = subject.simulation.limits.meter;
    let form = statistical.form();
    if !form.admits(method) {
        return Err(StatisticalRefusal::NotStatistical { method, form });
    }
    let package = subject.simulation.source_package().ok_or_else(|| {
        crate::statistical::internal_refusal("the-statistical-check-reads-source-forms")
    })?;
    let scope = filament_exact::WorkScope::new(scalar_limits);
    let worker_reading = reading.worker_copy();
    let worker_factory = WorkerFactory {
        simulation: subject.simulation.clone(),
        scope: scope.clone(),
        claim,
        reading: worker_reading.into_reading(),
        sampler: sampler.clone(),
        timed_sampling,
        cancel: cancel.clone(),
    };
    let system =
        ModelSystem::new_with_work_scope(subject.simulation.clone(), scope.clone(), cancel)
            .map_err(|failure| match failure {
                fsl_eval::simulation::model::ProbabilityAdmissionFailure::NativeConstruction(
                    stop,
                ) => StatisticalRefusal::NativeConstruction(stop),
                fsl_eval::simulation::model::ProbabilityAdmissionFailure::Admission(failure) => {
                    StatisticalRefusal::Admission(Box::new(failure))
                }
                fsl_eval::simulation::model::ProbabilityAdmissionFailure::Evaluation(
                    incomplete,
                ) => StatisticalRefusal::PredicateRefused(
                    fsl_eval::simulation::model::ClauseOutcome::Incomplete(incomplete),
                ),
            })?;
    let group = if symmetry.is_empty() {
        None
    } else {
        Some(admit(&system, &symmetry).map_err(StatisticalRefusal::Symmetry)?)
    };
    let (shared, mut tests) = open(
        &system,
        package,
        claim,
        reading,
        &sampler,
        timed_sampling,
        cancel,
    )?;
    if let Some(group) = group {
        tests = orbit_representatives(&system, &group, &shared.initial, tests)?;
    }
    let clause_meter = system.fresh_meter().with_cancel(cancel.clone());
    let request = SampledRequest {
        claim: &statistical,
        tests: &tests,
        method,
        seed,
        workers,
        sampler: &sampler,
        limits,
        max_witnesses,
        timed_sampling,
    };
    let mut outcome = if workers <= 1 {
        let mut model = ModelSampler {
            shared: Rc::new(RefCell::new(shared)),
            worker_observer,
            workers,
            worker_factory,
            worker_pool: None,
        };
        check_sampled_with_meter(request, &mut model, cancel, clause_meter)?
    } else {
        std::thread::scope(|thread_scope| {
            let mut worker_senders = Vec::new();
            let mut worker_results = Vec::new();
            let worker_count = workers.min(model_worker_ceiling());
            let initial = shared.initial.clone();
            let bindings = shared.bindings.clone();
            let sample_truths = Arc::clone(&shared.sample_truths);
            // Workers' caches reserve against the run's one cache owner.
            let cache_owner = shared.system.cache_owner().clone();
            for _ in 0..worker_count {
                let (worker_sender, worker_receiver) = std::sync::mpsc::sync_channel(1);
                let (result_sender, result_receiver) = std::sync::mpsc::channel();
                worker_senders.push(worker_sender);
                worker_results.push(result_receiver);
                let simulation = worker_factory.simulation.clone();
                let scope = worker_factory.scope.clone();
                let claim = worker_factory.claim;
                let reading = worker_factory.reading.worker_copy();
                let sampler = worker_factory.sampler.clone();
                let timed_sampling = worker_factory.timed_sampling;
                let worker_cancel = worker_factory.cancel.clone();
                let observer = worker_observer.clone();
                let initial = initial.clone();
                let bindings = bindings.clone();
                let sample_truths = Arc::clone(&sample_truths);
                let cache_owner = cache_owner.clone();
                thread_scope.spawn(move || {
                    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        let system =
                            ModelSystem::new_probability_worker(simulation, scope, &worker_cancel)
                                .ok()
                                .map(|system| system.with_cache_owner(cache_owner));
                        let mut shared = system.as_ref().and_then(|system| {
                            open_worker(
                                system,
                                claim,
                                reading.into_reading(),
                                &sampler,
                                timed_sampling,
                                &worker_cancel,
                                initial,
                                bindings,
                                sample_truths,
                            )
                            .ok()
                        });
                        while let Ok(command) = worker_receiver.recv() {
                            let WorkerCommand::Sample {
                                index,
                                test,
                                seed,
                                trace,
                                admission,
                            } = command;
                            if let Some(system) = &system {
                                system.set_probability_admission(Some(admission));
                            }
                            if let Some(observer) = &observer {
                                observer(trace, WorkerSampleEvent::Started);
                            }
                            let mut evaluating = || {
                                if let Some(observer) = &observer {
                                    observer(trace, WorkerSampleEvent::Evaluating);
                                }
                            };
                            let result = match shared.as_mut() {
                                Some(shared) => shared.sample(&test, seed, trace, &mut evaluating),
                                None => Err(broken()),
                            };
                            let result = match (result, worker_cancel.cause()) {
                                (Err(_), Some(cause)) => Err(SampleHalt::Cancelled(cause)),
                                (result, _) => result,
                            };
                            if let Some(observer) = &observer {
                                observer(trace, WorkerSampleEvent::Finished);
                            }
                            let (acknowledge, acknowledged) = std::sync::mpsc::channel();
                            if result_sender
                                .send(WorkerResponse {
                                    index,
                                    trace,
                                    result,
                                    acknowledge,
                                })
                                .is_err()
                            {
                                break;
                            }
                            // The acknowledgement only releases the sample; a
                            // stopped batch ends the batch, not the worker: the
                            // pool serves the run's later batches (each binding
                            // test), so a worker leaves only when the run
                            // drops its sender or stops listening.
                            let listening = acknowledged.recv().is_ok();
                            if let Some(system) = &system {
                                system.set_probability_admission(None);
                            }
                            if !listening {
                                break;
                            }
                        }
                    }));
                });
            }
            let mut model = ModelSampler {
                shared: Rc::new(RefCell::new(shared)),
                worker_observer,
                workers,
                worker_factory,
                worker_pool: Some(WorkerPool {
                    senders: worker_senders,
                    results: worker_results,
                }),
            };
            check_sampled_with_meter(request, &mut model, cancel, clause_meter)
        })?
    };
    if let StatisticalOutcome::Completed(verdict) = &mut outcome {
        // A witness's values are spelled here, where the subject's
        // declarations are held.
        use fsl_replay_base::statistical::wire::WitnessDeclarations;
        let spelling = fsl_replay_base::statistical::wire::SampledSpelling::new(&system);
        for test in &mut verdict.provenance.tests {
            test.binding_wire = test.reference.as_ref().and_then(|reference| {
                spelling.typed_value(&filament_exact::Value::Reference(reference.clone()))
            });
        }
        for witness in &mut verdict.witnesses {
            witness.wire = Some(fsl_replay_base::statistical::wire::sampled_witness_wire(
                witness, &spelling,
            ));
        }
    }
    if let Some(output) = output {
        output(&system, &mut outcome);
    }
    Ok(outcome)
}

/// The sampler state over an admitted `system`, and the claim's tests in
/// subject order: one per (initial state, `over` binding) pair.
#[implements("FR-191-AC-8")]
fn open<'s, 'a, 'c>(
    system: &'s ModelSystem<'a>,
    _package: &'s CheckedPackage,
    claim: fsl_semantics::source::ClaimRef<'c>,
    reading: Reading<'c>,
    sampler: &DefinitionRef,
    timed_sampling: TimedSampling,
    cancel: &'s Cancel,
) -> Result<(Shared<'s, 'a, 'c>, Vec<TestSubject>), StatisticalRefusal> {
    let ProbScheduler::Workload(name) = &claim.scheduler() else {
        return Err(crate::statistical::internal_refusal(
            "a-statistical-claim-is-under-a-workload",
        ));
    };
    let workload = system
        .input()
        .probabilistic
        .workload(name)
        .ok_or_else(|| crate::statistical::internal_refusal("claim-workload-is-declared"))?;
    let timed_system =
        if fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            == Some(TemporalProfile::Timed)
        {
            Some(
                TimedSystem::for_subject(system, claim.subject()).map_err(|_| {
                    crate::statistical::internal_refusal("timed-claim-subject-is-admitted")
                })?,
            )
        } else {
            None
        };
    let bindings = bindings(system, claim)?;
    let initial = system
        .try_initial()
        .map_err(StatisticalRefusal::NativeConstruction)?;
    let mut tests = Vec::with_capacity(initial.len().saturating_mul(bindings.len()));
    for index in 0..initial.len() {
        let index = u32::try_from(index).map_err(|_| StatisticalRefusal::TooManyTests {
            count: initial.len().saturating_mul(bindings.len()),
        })?;
        tests.extend(bindings.iter().map(|(binding, reference)| TestSubject {
            initial: index,
            binding: binding.clone(),
            reference: reference.clone(),
        }));
    }
    let generator =
        ProbabilisticSampler::new(system, workload, sampler).map_err(|stop| match stop {
            SampleStop::GeneratorMismatch { supplied } => {
                StatisticalRefusal::GeneratorMismatch { supplied }
            }
            _ => crate::statistical::internal_refusal("a-sampler-refuses-only-its-generator"),
        })?;
    let shared = Shared {
        generator,
        system,
        reading,
        workload,
        timed_system,
        timed_sampling,
        initial,
        bindings,
        sample_truths: Arc::new(Mutex::new(BoundedCache::new(system.cache_owner().clone()))),
        cancel,
    };
    Ok((shared, tests))
}

/// Open a private worker sampler using the request's already admitted test
/// metadata. Initial states and bindings are shared logical inputs; rebuilding
/// them for each worker would charge the same setup work once per worker.
#[implements("FR-191-AC-8")]
#[allow(clippy::too_many_arguments)] // each argument is a distinct shared input; a struct would add churn
fn open_worker<'s, 'a, 'c>(
    system: &'s ModelSystem<'a>,
    claim: fsl_semantics::source::ClaimRef<'c>,
    reading: Reading<'c>,
    sampler: &DefinitionRef,
    timed_sampling: TimedSampling,
    cancel: &'s Cancel,
    initial: Vec<ModelSimState>,
    bindings: Vec<Binding>,
    sample_truths: SampleTruths,
) -> Result<Shared<'s, 'a, 'c>, StatisticalRefusal> {
    let ProbScheduler::Workload(name) = &claim.scheduler() else {
        return Err(crate::statistical::internal_refusal(
            "a-statistical-claim-is-under-a-workload",
        ));
    };
    let workload = system
        .input()
        .probabilistic
        .workload(name)
        .ok_or_else(|| crate::statistical::internal_refusal("claim-workload-is-declared"))?;
    let timed_system =
        if fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            == Some(TemporalProfile::Timed)
        {
            Some(
                TimedSystem::new(system, &claim.subject().alias).map_err(|_| {
                    crate::statistical::internal_refusal("timed-claim-subject-is-admitted")
                })?,
            )
        } else {
            None
        };
    let generator =
        ProbabilisticSampler::new(system, workload, sampler).map_err(|stop| match stop {
            SampleStop::GeneratorMismatch { supplied } => {
                StatisticalRefusal::GeneratorMismatch { supplied }
            }
            _ => crate::statistical::internal_refusal("a-sampler-refuses-only-its-generator"),
        })?;
    Ok(Shared {
        generator,
        system,
        reading,
        workload,
        timed_system,
        timed_sampling,
        initial,
        bindings,
        sample_truths,
        cancel,
    })
}

/// The least key that exchanges with `key` under a transposition fixing the
/// state `canonical`, `key` itself when none does: the key's block among the
/// keys the state cannot tell apart (FR-152).
fn block_key(
    system: &ModelSystem<'_>,
    group: &SymmetryGroup,
    canonical: (&ModelSimState, &[u8]),
    binding: &ModelInstance,
) -> Result<String, StatisticalRefusal> {
    let Some(class) = group.class_of(&binding.population, &binding.key) else {
        return Ok(binding.key.clone());
    };
    for member in &class.keys {
        if *member == binding.key {
            break;
        }
        let swap = Permutation::of(
            &binding.population,
            [
                (member.clone(), binding.key.clone()),
                (binding.key.clone(), member.clone()),
            ],
        );
        let swapped = system
            .permute(canonical.0, &swap)
            .map_err(|_| crate::statistical::internal_refusal("a-canonical-state-permutes"))?;
        let swapped = system
            .state_key(
                &swapped,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| crate::statistical::internal_refusal("a-permuted-state-has-a-key"))?;
        if swapped.0 == canonical.1 {
            return Ok(member.clone());
        }
    }
    Ok(binding.key.clone())
}

/// FR-189 "Symmetry": one test per orbit of (initial state, binding) pairs
/// under `group`, on the orbit's least pair in key order, the tests in
/// subject order. Two pairs share an orbit when their initial states reach
/// the same canonical state (FR-152) and their bindings, carried to it, are
/// the same key or keys that a transposition fixing that state exchanges, so
/// the orbits found are never larger than the true ones: a pair whose orbit
/// is missed only adds a test, which `m` counts, so no verdict is wrong.
fn orbit_representatives(
    system: &ModelSystem<'_>,
    group: &SymmetryGroup,
    initial: &[ModelSimState],
    tests: Vec<TestSubject>,
) -> Result<Vec<TestSubject>, StatisticalRefusal> {
    // An orbit: its canonical state's key and its binding's block. Its
    // least member so far: the initial state's key and the binding.
    type Orbit = (Vec<u8>, Option<(DeclarationKey, String)>);
    type Member = (Vec<u8>, Option<ModelInstance>);
    let mut least: BTreeMap<Orbit, (Member, usize)> = BTreeMap::new();
    for (position, test) in tests.iter().enumerate() {
        let start = usize::try_from(test.initial)
            .ok()
            .and_then(|index| initial.get(index))
            .ok_or_else(|| {
                crate::statistical::internal_refusal("a-test-starts-at-an-initial-state")
            })?;
        let key_of = |state: &ModelSimState| {
            system
                .state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .map(|(key, _)| key)
                .map_err(|_| crate::statistical::internal_refusal("an-initial-state-has-a-key"))
        };
        let own = key_of(start)?;
        let (canonical, carry) = system
            .canonicalise(start, group)
            .map_err(|_| crate::statistical::internal_refusal("an-initial-state-canonicalises"))?;
        let canonical_key = key_of(&canonical)?;
        let block = match &test.binding {
            None => None,
            Some(binding) => {
                let carried = ModelInstance {
                    population: binding.population.clone(),
                    key: carry.image(&binding.population, &binding.key).to_owned(),
                };
                let key = block_key(system, group, (&canonical, &canonical_key), &carried)?;
                Some((binding.population.clone(), key))
            }
        };
        let member = (own, test.binding.clone());
        match least.entry((canonical_key, block)) {
            Entry::Vacant(slot) => {
                slot.insert((member, position));
            }
            Entry::Occupied(mut slot) => {
                if member < slot.get().0 {
                    slot.insert((member, position));
                }
            }
        }
    }
    let mut kept: Vec<usize> = least.values().map(|(_, position)| *position).collect();
    kept.sort_unstable();
    Ok(kept
        .into_iter()
        .filter_map(|position| tests.get(position).cloned())
        .collect())
}

/// Cached predicate readings keyed by binding index and canonical state
/// bytes: an optional cache on the run's cache owner (`storage.cache_bytes`),
/// shared by the run's parallel model workers. Readings that do not fit evict
/// older ones or are not kept, and are evaluated again when read.
type SampleTruths = Arc<Mutex<BoundedCache<(usize, Vec<u8>), Vec<PredicateReading>>>>;

/// The payload of one cached reading row: the state bytes, held by the
/// cache's lookup and order maps, and the readings.
fn sample_truth_bytes(key: &(usize, Vec<u8>), readings: &[PredicateReading]) -> u64 {
    length_amount(
        key.1
            .len()
            .saturating_mul(2)
            .saturating_add(std::mem::size_of_val(readings)),
    )
}

/// A cache hit needs no ordered work admission, but it still observes
/// cancellation before returning the cached readings.
#[implements("FR-191-AC-7", "FR-191-AC-8", "FR-255-AC-75")]
fn cached_predicate_readings(
    cache: &SampleTruths,
    key: &(usize, Vec<u8>),
    cancel: &Cancel,
) -> Result<Option<Vec<PredicateReading>>, SampleHalt> {
    cache
        .lock()
        .expect("sample truth cache lock is not poisoned")
        .get(key, Some(cancel))
        .map(|cached| cached.cloned())
        .map_err(SampleHalt::Cancelled)
}

/// A test's `over` binding, and the reference its predicates read.
type Binding = (Option<ModelInstance>, Option<ObjectReference>);

/// Each `over` binding of `claim`, in instance order, with the reference
/// its predicates read; one unbound test for a claim with no `over`.
#[implements("FR-125-AC-9")]
fn bindings(
    system: &ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
) -> Result<Vec<Binding>, StatisticalRefusal> {
    let Some(over) = &claim.over() else {
        return Ok(vec![(None, None)]);
    };
    let ValueType::Reference(object) = over.1 else {
        return Err(crate::statistical::internal_refusal(
            "over-is-an-object-type",
        ));
    };
    let instances = system.claim_instances(over.1).map_err(instancing_refusal)?;
    instances
        .as_slice()
        .iter()
        .cloned()
        .map(|instance| {
            let reference = system
                .written_reference(object.clone(), &instance)
                .map_err(StatisticalRefusal::Internal)?;
            Ok((Some(instance), Some(reference)))
        })
        .collect()
}

/// The refusal of a claim with no admitted instance: the bound and the
/// conflicting identity by their own refusals, no initial state as the
/// request having no test, and no instance (FR-125 "Instancing").
fn instancing_refusal(failure: NoClaimInstances) -> StatisticalRefusal {
    match failure {
        NoClaimInstances::NotSimulated(NotSimulated::RequiresBound(bound)) => {
            StatisticalRefusal::RequiresBound(bound)
        }
        NoClaimInstances::NotSimulated(NotSimulated::ConflictingIdentity(conflict)) => {
            StatisticalRefusal::Admission(Box::new(conflict.admission_failure()))
        }
        NoClaimInstances::NoInitialState => StatisticalRefusal::NoTest,
        NoClaimInstances::NoInstance => StatisticalRefusal::NoInstance,
        NoClaimInstances::NotSimulated(_) => {
            crate::statistical::internal_refusal("over-instances-classify")
        }
    }
}

/// What a sample of the claim reads, and how its reading is judged.
enum Reading<'c> {
    /// A bounded event: FR-126's monitor over `h + 1` positions.
    Formula {
        formula: &'c CheckedTemporalFormula,
        profile: TemporalProfile,
        horizon: u64,
        timed_horizon: Option<Rational>,
        /// The monitor and the predicates of its atoms, built at the first
        /// sample, so that a state limit stops the run (FR-126).
        compiled: Option<Compiled<'c>>,
    },
    /// A bounded measure, and the event or reduced event it is judged by.
    Measure {
        measure: Measure<'c>,
        judge: MeasureJudge,
    },
    /// A fraction, and the event it is judged by; `None` for a mean.
    Fraction {
        fraction: &'c FractionMeasure,
        event: Option<CheckedBound>,
    },
    /// A long-run fraction's predicate and weight (FR-190).
    LongRun {
        predicate: &'c CheckedPredicate,
        weight: Option<&'c Weighting>,
    },
}

impl<'c> Reading<'c> {
    #[implements("FR-191-AC-8")]
    fn worker_copy(&self) -> WorkerReading<'c> {
        match self {
            Self::Formula {
                formula,
                profile,
                horizon,
                timed_horizon,
                ..
            } => WorkerReading::Formula {
                formula,
                profile: *profile,
                horizon: *horizon,
                timed_horizon: timed_horizon.clone(),
            },
            Self::Measure { measure, judge } => WorkerReading::Measure {
                measure: Measure {
                    reward: measure.reward,
                    from: measure.from,
                    until: measure.until,
                    within: measure.within,
                    timed_within: measure.timed_within.clone(),
                    elapsed: measure.elapsed,
                },
                judge: match judge {
                    MeasureJudge::Compare { threshold, claim } => MeasureJudge::Compare {
                        threshold: threshold.clone(),
                        claim: *claim,
                    },
                    MeasureJudge::Quantile(event) => MeasureJudge::Quantile(event.clone()),
                },
            },
            Self::Fraction { fraction, event } => WorkerReading::Fraction {
                fraction,
                event: event.clone(),
            },
            Self::LongRun { predicate, weight } => WorkerReading::LongRun {
                predicate,
                weight: *weight,
            },
        }
    }
}

/// Transferable description from which a worker builds its private reading.
enum WorkerReading<'c> {
    Formula {
        formula: &'c CheckedTemporalFormula,
        profile: TemporalProfile,
        horizon: u64,
        timed_horizon: Option<Rational>,
    },
    Measure {
        measure: Measure<'c>,
        judge: MeasureJudge,
    },
    Fraction {
        fraction: &'c FractionMeasure,
        event: Option<CheckedBound>,
    },
    LongRun {
        predicate: &'c CheckedPredicate,
        weight: Option<&'c Weighting>,
    },
}

impl<'c> WorkerReading<'c> {
    #[implements("FR-191-AC-8")]
    fn into_reading(self) -> Reading<'c> {
        match self {
            Self::Formula {
                formula,
                profile,
                horizon,
                timed_horizon,
            } => Reading::Formula {
                formula,
                profile,
                horizon,
                timed_horizon,
                compiled: None,
            },
            Self::Measure { measure, judge } => Reading::Measure { measure, judge },
            Self::Fraction { fraction, event } => Reading::Fraction { fraction, event },
            Self::LongRun { predicate, weight } => Reading::LongRun { predicate, weight },
        }
    }
}

/// A bounded event's FR-126 monitor, and the predicate of each of its atoms
/// in letter order.
struct Compiled<'c> {
    monitor: Box<Monitor<PropertyAutomaton>>,
    reads: Vec<(UndefinedLocus, &'c CheckedPredicate)>,
}

/// The halt of an automaton refusal: a state limit is FR-126's
/// `ResourceExhausted`; any other refusal of a checked event is a broken
/// invariant.
fn automaton_halt(error: AutomatonError) -> SampleHalt {
    match error {
        AutomatonError::StateLimit { limit } => SampleHalt::AutomatonStates { value: limit },
        AutomatonError::Cancelled(cause) => SampleHalt::Cancelled(cause),
        _ => broken(),
    }
}

/// The halt of a monitor step that failed.
fn plan_halt(fault: PlanFault) -> SampleHalt {
    match fault {
        PlanFault::Automaton(error) => automaton_halt(error),
        PlanFault::TimedFormShape { .. } => broken(),
        PlanFault::Measure(fsl_eval::probabilistic::MeasureError::Undefined(cause)) => {
            SampleHalt::PredicateRefused(
                fsl_eval::simulation::model::ClauseOutcome::KernelUndefined(*cause),
            )
        }
        PlanFault::Measure(fsl_eval::probabilistic::MeasureError::Accounting(error)) => {
            SampleHalt::PredicateRefused(fsl_eval::simulation::model::ClauseOutcome::Incomplete(
                *error,
            ))
        }
        PlanFault::Broken(_)
        | PlanFault::Measure(fsl_eval::probabilistic::MeasureError::Broken(_)) => broken(),
    }
}

/// Build the monitor of `formula` under `profile` within FR-126's default
/// `max_automaton_states`.
fn compile<'c>(
    formula: &'c CheckedTemporalFormula,
    profile: TemporalProfile,
    meter: filament_exact::Meter,
) -> Result<Compiled<'c>, SampleHalt> {
    let evaluator_formula = formula.formula();
    let evaluator_profile = profile;
    let automaton = translate_body(
        evaluator_formula,
        evaluator_profile,
        DEFAULT_MAX_AUTOMATON_STATES,
        meter,
    )
    .map_err(automaton_halt)?;
    let reads = automaton
        .atoms()
        .iter()
        .map(|atom| {
            formula
                .condition(atom.index())
                .map(|predicate| {
                    (
                        UndefinedLocus::Atom(
                            filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                                atom.index(),
                            ),
                        ),
                        predicate,
                    )
                })
                .ok_or_else(broken)
        })
        .collect::<Result<_, _>>()?;
    let monitor =
        Monitor::bad_prefix(automaton, DEFAULT_MAX_AUTOMATON_STATES).map_err(automaton_halt)?;
    Ok(Compiled {
        monitor: Box::new(monitor),
        reads,
    })
}

/// An `accumulate`, `steps`, or dense-time `elapsed` measure: what the
/// claim says to read on one sampled behaviour.
///
/// The sampler sums it itself and does not use the exact engine's
/// [`fsl_eval::probabilistic::MeasurePlan`] and
/// [`fsl_eval::probabilistic::Accumulator`]:
///
/// - the shared sums make every amount above the claim's threshold one value
///   (`Amount::AboveBound`), which keeps the exact product finite, while a
///   sample reports the exact value, which a quantile tallies and a witness
///   keeps (FR-193);
/// - the shared operations charge a meter for each position and each
///   addition, which an untimed sample does not, so sharing them would add
///   stops to a run;
/// - the shared plan is untimed, while this also describes a dense-time
///   measure, which the timed readers of [`fsl_eval::temporal`] sum.
struct Measure<'c> {
    /// The reward summed; `None` for `steps`, 1 per step.
    reward: Option<&'c Identifier>,
    from: &'c CheckedPredicate,
    until: &'c CheckedPredicate,
    within: u64,
    timed_within: Option<Rational>,
    /// Whether the measure is `elapsed`, which FSpec FR-407 "Elapsed" reads
    /// by its own rule.
    elapsed: bool,
}

/// How a measured sample becomes the sample the statistics count. It judges
/// the exact value [`Measure`] reads, so it is not the shared
/// [`fsl_eval::probabilistic::MeasurePayoff`], which reads a product state's
/// normalized sums and yields a payoff rather than a [`Sample`].
enum MeasureJudge {
    /// A probability bound over `M <= c` or `M >= c`.
    Compare {
        /// The measure's threshold `c`.
        threshold: CheckedBound,
        /// The probability bound's comparison.
        claim: Comparison,
    },
    /// A quantile claim's reduced event (ADR-024 PF-4).
    Quantile(MeasureEvent),
}

fn bound_of(bound: &CheckedBound) -> ClaimBound {
    let (comparison, threshold) = match bound {
        CheckedBound::AtLeast(value) => (Comparison::AtLeast, value),
        CheckedBound::AtMost(value) => (Comparison::AtMost, value),
    };
    ClaimBound {
        comparison,
        threshold: threshold.clone(),
    }
}

fn measure_of(measure: &BoundedMeasure) -> Option<Measure<'_>> {
    match measure {
        BoundedMeasure::Accumulate {
            reward,
            from,
            until,
            within,
            timed_within,
        } => Some(Measure {
            reward: Some(reward),
            from,
            until,
            within: *within,
            timed_within: timed_within.clone(),
            elapsed: false,
        }),
        BoundedMeasure::Elapsed {
            from,
            until,
            within,
            ..
        } => Some(Measure {
            reward: None,
            from,
            until,
            within: 0,
            timed_within: Some(within.clone()),
            elapsed: true,
        }),
        BoundedMeasure::Steps {
            from,
            until,
            within,
            timed_within,
        } => Some(Measure {
            reward: None,
            from,
            until,
            within: *within,
            timed_within: timed_within.clone(),
            elapsed: false,
        }),
        BoundedMeasure::Fraction(_) => None,
    }
}

/// `claim` as the statistics decide it, and what each sample reads.
fn reduce(
    claim: fsl_semantics::source::ClaimRef<'_>,
) -> Result<(StatisticalClaim, Reading<'_>), StatisticalRefusal> {
    let claim = claim.claim();
    let confidence = claim
        .confidence()
        .ok_or(StatisticalRefusal::MissingConfidence)?;
    let confidence = StatisticalConfidence::new(
        confidence.alpha().clone(),
        confidence.beta().clone(),
        confidence.indifference().clone(),
    )
    .map_err(|_| {
        crate::statistical::internal_refusal("checked-confidence-is-in-the-unit-interval")
    })?;
    let mut written_quantile = None;
    let (form, bound, reading) = match &claim.form() {
        ProbForm::Probability { bound, event } => {
            let reading = match event {
                Event::Formula {
                    formula,
                    horizon,
                    timed_horizon,
                } => {
                    let profile = fsl_semantics::check::temporal_profile_from_identity(
                        claim.profile().identity(),
                    )
                    .ok_or_else(|| {
                        crate::statistical::internal_refusal("claim-profile-is-temporal")
                    })?;
                    Reading::Formula {
                        formula,
                        profile,
                        horizon: *horizon,
                        timed_horizon: timed_horizon.clone(),
                        compiled: None,
                    }
                }
                Event::Compare {
                    measure: BoundedMeasure::Fraction(fraction),
                    bound,
                } => Reading::Fraction {
                    fraction,
                    event: Some(bound.clone()),
                },
                Event::Compare {
                    measure,
                    bound: threshold,
                } => Reading::Measure {
                    measure: measure_of(measure).ok_or_else(|| {
                        crate::statistical::internal_refusal("a-measure-is-bounded")
                    })?,
                    judge: MeasureJudge::Compare {
                        threshold: threshold.clone(),
                        claim: bound_of(bound).comparison,
                    },
                },
            };
            (ClaimForm::Probability, bound_of(bound), reading)
        }
        ProbForm::Quantile {
            q,
            measure,
            threshold,
        } => {
            let (comparison, c) = match threshold {
                CheckedBound::AtLeast(c) => (QuantileComparison::AtLeast, c),
                CheckedBound::AtMost(c) => (QuantileComparison::AtMost, c),
            };
            let (event, bound) = reduce_quantile(q.clone(), comparison, c.clone());
            written_quantile = Some((q.clone(), comparison, c.clone()));
            let measure = measure_of(measure)
                .ok_or_else(|| crate::statistical::internal_refusal("a-quantile-measure-ends"))?;
            (
                ClaimForm::Quantile,
                bound,
                Reading::Measure {
                    measure,
                    judge: MeasureJudge::Quantile(event),
                },
            )
        }
        ProbForm::MeanOfFraction { bound, fraction } => (
            ClaimForm::MeanOfFraction,
            bound_of(bound),
            Reading::Fraction {
                fraction,
                event: None,
            },
        ),
        ProbForm::LongRunFraction {
            bound,
            predicate,
            weight,
        } => (
            ClaimForm::LongRunFraction,
            bound_of(bound),
            Reading::LongRun {
                predicate,
                weight: weight.as_ref(),
            },
        ),
        // `require_statistical` refused every exact-only form.
        ProbForm::Reach { .. } | ProbForm::ExpectedReward { .. } | ProbForm::MeanTime { .. } => {
            return Err(StatisticalRefusal::ExactOnlyForm);
        }
    };
    let is_timed = fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
        == Some(TemporalProfile::Timed);
    let timed_horizon = match &reading {
        Reading::Formula { timed_horizon, .. } => timed_horizon.clone(),
        Reading::Measure { measure, .. } => measure.timed_within.clone(),
        Reading::Fraction { fraction, .. } => fraction.timed_window().cloned(),
        Reading::LongRun { .. } => None,
    };
    let built = match written_quantile {
        Some((level, comparison, threshold)) => {
            StatisticalClaim::quantile(level, comparison, threshold, confidence)
        }
        None => StatisticalClaim::new(form, bound, confidence),
    };
    let mut claim = built.map_err(|_| {
        crate::statistical::internal_refusal("a-checked-claim-has-an-indifference-region")
    })?;
    claim.timed = is_timed;
    claim.set_timed_horizon(timed_horizon);
    Ok((claim, reading))
}

/// The run's sampler state, shared by its regeneration walks.
struct Shared<'s, 'a, 'c> {
    generator: ProbabilisticSampler<'s, 'a>,
    system: &'s ModelSystem<'a>,
    reading: Reading<'c>,
    workload: &'s Workload,
    timed_system: Option<TimedSystem<'s, 'a>>,
    timed_sampling: TimedSampling,
    initial: Vec<ModelSimState>,
    bindings: Vec<Binding>,
    /// One sample cache for the run, shared by parallel model workers. Cache
    /// misses acquire ordered work admission before taking the lock again.
    /// Reading an existing entry does not perform predicate evaluation.
    sample_truths: SampleTruths,
    cancel: &'s Cancel,
}

/// FR-189's sampler over a model subject: FR-188's behaviours, read by the
/// layer-5 evaluator.
struct ModelSampler<'s, 'a, 'c> {
    shared: Rc<RefCell<Shared<'s, 'a, 'c>>>,
    worker_observer: Option<WorkerSampleObserver>,
    workers: usize,
    worker_factory: WorkerFactory<'a, 'c>,
    worker_pool: Option<WorkerPool>,
}

struct WorkerPool {
    senders: Vec<std::sync::mpsc::SyncSender<WorkerCommand>>,
    results: Vec<std::sync::mpsc::Receiver<WorkerResponse>>,
}

impl WorkerPool {
    #[implements("FR-191-AC-6", "FR-191-AC-8")]
    fn send_chunk(
        &self,
        test: &TestSubject,
        seed: u64,
        first: usize,
        chunk: &[u64],
        ordered: &filament_exact::WorkScopeBatch,
    ) -> Vec<Option<filament_exact::WorkScopeTicket>> {
        let mut tickets = Vec::with_capacity(chunk.len());
        for (local, trace) in chunk.iter().copied().enumerate() {
            let index = first + local;
            let ticket = ordered.ticket(index);
            let command = WorkerCommand::Sample {
                index,
                test: test.clone(),
                seed,
                trace,
                admission: ticket.admission(),
            };
            if self.senders[local].send(command).is_err() {
                drop(ticket);
                // The failure belongs to this trace. Leave earlier tickets
                // open until their results reach the ordered merger.
                break;
            }
            tickets.push(Some(ticket));
        }
        tickets
    }
}

enum WorkerCommand {
    Sample {
        index: usize,
        test: TestSubject,
        seed: u64,
        trace: u64,
        admission: filament_exact::WorkScopeAdmission,
    },
}

struct WorkerResponse {
    index: usize,
    trace: u64,
    result: Result<Drawn, SampleHalt>,
    acknowledge: std::sync::mpsc::Sender<()>,
}

#[implements("FR-191-AC-8")]
fn model_worker_ceiling() -> usize {
    std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get)
}

struct WorkerFactory<'a, 'c> {
    simulation: ModelSimulationRequest<'a>,
    scope: filament_exact::WorkScope,
    claim: fsl_semantics::source::ClaimRef<'c>,
    reading: Reading<'c>,
    sampler: DefinitionRef,
    timed_sampling: TimedSampling,
    cancel: Cancel,
}

/// A predicate reading at a position: the truths, in read order, or the
/// first that has no value.
type Truths = Result<Vec<bool>, Box<UndefinedEvaluation>>;

/// A sample's or a walk's halt, or an undecided successor, which ends a
/// sample as a sample.
enum Ended {
    Halt(SampleHalt),
    Undecided,
    /// A contract conjunction had no value at the state the step expanded
    /// (ADR-018 UE-6): the caller knows the position and names the site.
    Contract(Box<UndefinedContract>),
}

/// The undefined evaluation of `contract` at the state `key` at `position`
/// (ADR-018 UE-6): the clause, with the guarded transition for a
/// precondition.
#[implements("FR-189-AC-21")]
fn contract_evaluation(
    position: u64,
    key: &fsl_eval::simulation::StateKey,
    contract: UndefinedContract,
) -> UndefinedEvaluation {
    UndefinedEvaluation::of_contract(position, key.clone(), contract)
}

impl From<SampleStop> for Ended {
    fn from(stop: SampleStop) -> Self {
        Self::Halt(match stop {
            SampleStop::UndecidedSuccessor => return Self::Undecided,
            SampleStop::UndefinedContract(contract) => return Self::Contract(Box::new(contract)),
            SampleStop::GeneratorMismatch { supplied } => {
                SampleHalt::GeneratorMismatch { supplied }
            }
            SampleStop::Expansion(stop) => SampleHalt::Expansion(stop),
            SampleStop::NotMarkov(cause) => SampleHalt::NotMarkov(Box::new(cause)),
            SampleStop::TotalAboveDrawRange(range) => {
                SampleHalt::TotalAboveDrawRange { total: range.total }
            }
            SampleStop::Cancelled(cause) => SampleHalt::Cancelled(cause),
        })
    }
}

impl From<SampleHalt> for Ended {
    fn from(halt: SampleHalt) -> Self {
        Self::Halt(halt)
    }
}

/// `runtime_invariant`/`established-invariant-broken`: a stop of a broken
/// invariant, which settles `failed` (FR-192).
fn broken() -> SampleHalt {
    SampleHalt::Expansion(fsl_eval::simulation::ExpansionStop {
        allocation_requested: None,
        cause: CatalogCode::new("runtime_invariant", "established-invariant-broken"),
        limit: None,
    })
}

/// A step's reward `name`, as a magnitude in the reward's own unit.
fn magnitude(step: &SampledStep, name: &Identifier) -> Result<Rational, SampleHalt> {
    // A step records only the rewards its operation declares: any other is
    // 0 on it (FSpec FR-405).
    let Some((_, value)) = step.rewards.iter().find(|(reward, _)| reward == name) else {
        return Ok(Rational::from_integer(Integer::zero()));
    };
    match value {
        Value::Integer(integer) => Ok(Rational::from_integer(integer.clone())),
        Value::Quantity(quantity) => Ok(quantity.magnitude().clone()),
        _ => Err(broken()),
    }
}

/// One behaviour being drawn: its position, its steps, and where its next
/// step draws; or, replaying a witness, the recorded steps still to take.
struct Cursor {
    position: SampledPosition,
    steps: Vec<SampledStep>,
    seed: u64,
    trace: u64,
    /// A witness's replayed positions after the current one, each with the
    /// recorded step that reaches it: the cursor takes its steps from these
    /// and runs no sampler (FSpec FR-410 "Witness replay").
    record: Option<std::collections::VecDeque<(SampledPosition, SampledStep)>>,
    /// Whether the reading asked for a step past the record.
    exhausted: bool,
}

impl Shared<'_, '_, '_> {
    /// The claim's declared finite horizon for a censored measure.
    #[implements("FSpec-FR-410-AC-7")]
    pub(super) fn measure_horizon(&self, measure: &Measure<'_>) -> Option<MeasureHorizon> {
        match &measure.timed_within {
            Some(value) => self
                .timed_system
                .as_ref()
                .filter(|timed| !timed.is_free_delay())
                .map(|timed| MeasureHorizon::Time {
                    value: value.clone(),
                    unit: timed.source().unit().to_owned(),
                }),
            None => Some(MeasureHorizon::Steps(measure.within)),
        }
    }

    /// The binding index of `test`, and the test's start.
    fn start(&self, test: &TestSubject) -> Result<(usize, ModelSimState), SampleHalt> {
        let binding = self
            .bindings
            .iter()
            .position(|(binding, _)| *binding == test.binding)
            .ok_or_else(broken)?;
        let start = usize::try_from(test.initial)
            .ok()
            .and_then(|index| self.initial.get(index))
            .ok_or_else(broken)?;
        Ok((binding, start.clone()))
    }

    fn cursor(&self, start: ModelSimState, seed: u64, trace: u64) -> Result<Cursor, Ended> {
        Ok(Cursor {
            position: self.generator.position(start)?,
            steps: Vec::new(),
            seed,
            trace,
            record: None,
            exhausted: false,
        })
    }

    /// Take `cursor`'s next step, after polling the cancellation handle.
    #[implements("FR-191-AC-8")]
    fn advance(&mut self, cursor: &mut Cursor) -> Result<(), Ended> {
        if let Some(cause) = self.cancel.cause() {
            return Err(SampleHalt::Cancelled(cause).into());
        }
        if let Some(record) = &mut cursor.record {
            // A reading past the record ends here; the caller reports it.
            let Some((position, taken)) = record.pop_front() else {
                cursor.exhausted = true;
                return Err(Ended::Undecided);
            };
            cursor.position = position;
            cursor.steps.push(taken);
            return Ok(());
        }
        let step = u64::try_from(cursor.steps.len()).map_err(|_| broken())?;
        let at = StepAt {
            seed: cursor.seed,
            trace: cursor.trace,
            step,
        };
        let system = self.system;
        let generator = &mut self.generator;
        let step = system
            .with_probability_admission(|| generator.step(&cursor.position, at).map_err(Box::new))
            .map_err(|stop| Ended::from(SampleHalt::Expansion(stop)))?;
        let (position, taken) = step.map_err(|stop| *stop)?;
        cursor.position = position;
        cursor.steps.push(taken);
        Ok(())
    }

    /// The predicates `reads` names at `position`, with the
    /// binding `binding` bound, at the sample's position `at`.
    #[implements("FR-191-AC-8")]
    fn read(
        &mut self,
        binding: usize,
        position: &SampledPosition,
        at: u64,
        reads: &[(UndefinedLocus, &CheckedPredicate)],
    ) -> Result<Truths, SampleHalt> {
        let key = (binding, position.key().as_bytes().to_vec());
        let readings = if let Some(known) =
            cached_predicate_readings(&self.sample_truths, &key, self.cancel)?
        {
            known
        } else {
            let over = self
                .bindings
                .get(binding)
                .and_then(|(_, over)| over.as_ref());
            let predicates: Vec<(&CheckedPredicate, Option<&ObjectReference>)> = reads
                .iter()
                .map(|(_, predicate)| (*predicate, over))
                .collect();
            let system = self.system;
            system
                .with_probability_admission(|| {
                    let mut cache = self
                        .sample_truths
                        .lock()
                        .expect("sample truth cache lock is not poisoned");
                    // Another worker's entry raced in since the polled read.
                    if let Ok(Some(known)) = cache.get(&key, None) {
                        return Ok(known.clone());
                    }
                    let readings = system.state_predicates(position.state(), &predicates)?;
                    let payload = sample_truth_bytes(&key, &readings);
                    cache.insert(key, readings.clone(), payload);
                    Ok(readings)
                })
                .map_err(SampleHalt::Expansion)?
                .map_err(SampleHalt::Expansion)?
        };
        let mut truths = Vec::with_capacity(readings.len());
        for ((locus, _), reading) in reads.iter().zip(readings) {
            match reading {
                PredicateReading::True => truths.push(true),
                PredicateReading::False => truths.push(false),
                PredicateReading::Undefined { cause, .. } => {
                    return Ok(Err(Box::new(UndefinedEvaluation {
                        site: UndefinedSite {
                            position: at,
                            state_key: position.key().clone(),
                            locus: locus.clone(),
                            transition: None,
                            time: None,
                        },
                        cause,
                    })));
                }
                // As EN-5 returns it (FR-196 `PredicateRefused`).
                PredicateReading::Refused(outcome) => {
                    return Err(SampleHalt::PredicateShared(outcome));
                }
            }
        }
        Ok(Ok(truths))
    }
}

/// What a sample read before its claim was decided.
enum Read {
    Sample(Sample),
    Undefined(Box<UndefinedEvaluation>),
}

/// `value` against `bound`: a censored measure exceeds every threshold.
fn compares(bound: &CheckedBound, value: &MeasureValue) -> bool {
    match (bound, value) {
        (CheckedBound::AtMost(c), MeasureValue::Value(value)) => value <= c,
        (CheckedBound::AtLeast(c), MeasureValue::Value(value)) => value >= c,
        (CheckedBound::AtMost(_), MeasureValue::Censored { .. }) => false,
        (CheckedBound::AtLeast(_), MeasureValue::Censored { .. }) => true,
    }
}

/// The sample a bounded measure's reading counts: its value, censored where
/// it was activated and never ended, or not activated.
#[implements("FSpec-FR-410-AC-7")]
fn judged(
    judge: &MeasureJudge,
    value: Option<MeasureValue>,
    active: bool,
    horizon: Option<MeasureHorizon>,
) -> Sample {
    let value = match (value, judge) {
        (Some(value), _) => value,
        (None, _) if active => MeasureValue::Censored { horizon },
        // ADR-024 PF-4, ST-6: a quantile is conditioned on activation.
        (None, MeasureJudge::Quantile(_)) => return Sample::NotActivated,
        // PF-3's probability is over every behaviour, and FR-189 gives the
        // comparison no value on one that never activates: it is counted on
        // the side that violates the bound, so it never helps the claim be
        // accepted.
        (None, MeasureJudge::Compare { claim, .. }) => {
            return Sample::Event(match claim {
                Comparison::AtLeast => false,
                Comparison::AtMost | Comparison::Below => true,
            });
        }
    };
    match judge {
        MeasureJudge::Compare { threshold, .. } => Sample::Event(compares(threshold, &value)),
        MeasureJudge::Quantile(event) => Sample::Measured {
            holds: event.holds(&value),
            value,
        },
    }
}

/// A sample whose tick step has an undecided successor.
fn undecided() -> Drawn {
    Drawn {
        sample: Sample::UndecidedSuccessor,
        steps: Vec::new(),
        end: None,
    }
}

impl<'c> Shared<'_, '_, 'c> {
    /// Draw and read one sample of `test` at `trace` (FR-189 "Per sample").
    #[implements("FR-191-AC-8")]
    fn sample(
        &mut self,
        test: &TestSubject,
        seed: u64,
        trace: u64,
        evaluating: &mut dyn FnMut(),
    ) -> Result<Drawn, SampleHalt> {
        let (binding, start) = self.start(test)?;
        // A timed formula, measure or delay-weighted fraction reads a time
        // window.
        if let Some(window) = self.timed_window() {
            evaluating();
            return self.timed_sample(test, binding, seed, trace, &window);
        }
        let mut cursor = match self.cursor(start, seed, trace) {
            Ok(cursor) => cursor,
            Err(Ended::Halt(halt)) => return Err(halt),
            Err(Ended::Undecided | Ended::Contract(_)) => return Err(broken()),
        };
        evaluating();
        self.read_untimed(binding, &mut cursor)
    }

    /// FSpec FR-410 "Witness replay": read the claim on `positions`, the
    /// positions the replay of an untimed record of `test` reaches, taking
    /// each step from `steps` and running no sampler. `None` where the
    /// reading needs a step past the record.
    #[implements("FSpec-FR-331-AC-70")]
    fn read_record(
        &mut self,
        test: &TestSubject,
        positions: &[SampledPosition],
        steps: &[SampledStep],
    ) -> Result<Option<Drawn>, SampleHalt> {
        let (binding, _) = self.start(test)?;
        let (first, rest) = positions.split_first().ok_or_else(broken)?;
        let mut cursor = Cursor {
            position: first.clone(),
            steps: Vec::new(),
            seed: 0,
            trace: 0,
            record: Some(rest.iter().cloned().zip(steps.iter().cloned()).collect()),
            exhausted: false,
        };
        let drawn = self.read_untimed(binding, &mut cursor)?;
        Ok((!cursor.exhausted).then_some(drawn))
    }

    /// A long-run fraction's undefined witness read on the last position of
    /// its replayed record, `at` steps from the start (FR-190): `P` at the
    /// position, then the contract conjunctions of the step the walk would
    /// take from it, expanded and not drawn.
    fn read_walk_end(
        &mut self,
        test: &TestSubject,
        position: &SampledPosition,
        at: u64,
    ) -> Result<Option<UndefinedEvaluation>, SampleHalt> {
        let Reading::LongRun { predicate, .. } = &self.reading else {
            return Err(broken());
        };
        let predicate = *predicate;
        let (binding, _) = self.start(test)?;
        let reads = [(
            UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
            predicate,
        )];
        if let Err(evaluation) = self.read(binding, position, at, &reads)? {
            return Ok(Some(*evaluation));
        }
        match self.generator.is_terminal(position) {
            Ok(_) | Err(SampleStop::UndecidedSuccessor) => Ok(None),
            Err(SampleStop::UndefinedContract(contract)) => {
                Ok(Some(contract_evaluation(at, position.key(), contract)))
            }
            Err(stop) => match Ended::from(stop) {
                Ended::Halt(halt) => Err(halt),
                Ended::Undecided | Ended::Contract(_) => Ok(None),
            },
        }
    }

    /// The claim read on `cursor`'s behaviour, whose next step the cursor
    /// takes.
    fn read_untimed(&mut self, binding: usize, cursor: &mut Cursor) -> Result<Drawn, SampleHalt> {
        let read = match &self.reading {
            Reading::Formula { .. } => self.formula(binding, cursor),
            Reading::Measure { .. } => self.measure(binding, cursor),
            Reading::Fraction { .. } => self.fraction(binding, cursor),
            Reading::LongRun { .. } => Err(Ended::Halt(broken())),
        };
        let sample = match read {
            Ok(Read::Sample(sample)) => sample,
            Ok(Read::Undefined(evaluation)) => Sample::Undefined(*evaluation),
            Err(Ended::Undecided) => Sample::UndecidedSuccessor,
            // The step out of the cursor's position failed: that state is the
            // one whose guard has no value.
            Err(Ended::Contract(contract)) => Sample::Undefined(contract_evaluation(
                u64::try_from(cursor.steps.len()).map_err(|_| broken())?,
                cursor.position.key(),
                *contract,
            )),
            Err(Ended::Halt(halt)) => return Err(halt),
        };
        Ok(Drawn {
            sample,
            steps: std::mem::take(&mut cursor.steps),
            end: None,
        })
    }

    /// A bounded event: the monitor reads one letter per position until it
    /// decides. At a terminal model state (ADR-018 SM-4), and after the
    /// `h + 1`-th letter, the profile's false extension closes it (FR-126),
    /// as EN-5's product does.
    fn formula(&mut self, binding: usize, cursor: &mut Cursor) -> Result<Read, Ended> {
        let Reading::Formula {
            formula,
            profile,
            horizon,
            compiled,
            ..
        } = &mut self.reading
        else {
            return Err(broken().into());
        };
        let horizon = *horizon;
        if compiled.is_none() {
            *compiled = Some(compile(
                formula,
                *profile,
                filament_exact::Meter::new(
                    fsl_replay_base::limits::spine_limits::default_accounting(u64::MAX),
                )
                .with_cancel(self.cancel.clone()),
            )?);
        }
        let reads = compiled.as_ref().ok_or_else(broken)?.reads.clone();
        let mut state: Option<StateId> = None;
        for at in 0..=horizon {
            if at > 0 {
                self.advance(cursor)?;
            }
            let truths = match self.read(binding, &cursor.position, at, &reads)? {
                Ok(truths) => truths,
                Err(undefined) => return Ok(Read::Undefined(undefined)),
            };
            let monitor = self.monitor()?;
            let from = match state {
                Some(state) => state,
                None => monitor.initial().map_err(automaton_halt)?,
            };
            let next = match read_letter(monitor, from, &truths).map_err(plan_halt)? {
                FormulaState::Decided(verdict) => {
                    return Ok(Read::Sample(Sample::Event(
                        verdict == MonitorVerdict::Accept,
                    )));
                }
                FormulaState::Running(next) => next,
            };
            state = Some(next);
            if at < horizon && self.generator.is_terminal(&cursor.position)? {
                break;
            }
        }
        let running = state.ok_or_else(broken)?;
        let rejects = false_extension_rejects(self.monitor()?, running).map_err(automaton_halt)?;
        Ok(Read::Sample(Sample::Event(!rejects)))
    }

    /// The bounded event's monitor, once compiled.
    fn monitor(&mut self) -> Result<&mut Monitor<PropertyAutomaton>, SampleHalt> {
        match &mut self.reading {
            Reading::Formula {
                compiled: Some(compiled),
                ..
            } => Ok(&mut compiled.monitor),
            _ => Err(broken()),
        }
    }

    /// An `accumulate` or `steps` measure (ADR-024 PF-2): the first
    /// activation `a <= h`, the first end `b` with `a <= b <= h`, and the
    /// reward of the steps into `a + 1` to `b`.
    fn measure(&mut self, binding: usize, cursor: &mut Cursor) -> Result<Read, Ended> {
        let Reading::Measure { measure, .. } = &self.reading else {
            return Err(broken().into());
        };
        let (reward, within) = (measure.reward, measure.within);
        let reads: Vec<(UndefinedLocus, &'c CheckedPredicate)> = vec![
            (
                UndefinedLocus::ClaimPredicate(ClaimPredicate::From),
                measure.from,
            ),
            (
                UndefinedLocus::ClaimPredicate(ClaimPredicate::Until),
                measure.until,
            ),
        ];
        let mut active = false;
        let mut amount = Rational::from_integer(Integer::zero());
        let mut value = None;
        for at in 0..=within {
            if at > 0 {
                self.advance(cursor)?;
                if active {
                    let step = cursor.steps.last().ok_or_else(broken)?;
                    let added = match reward {
                        Some(name) => magnitude(step, name)?,
                        None => Rational::from_integer(Integer::one()),
                    };
                    amount = amount.add(&added);
                }
            }
            let truths = match self.read(binding, &cursor.position, at, &reads)? {
                Ok(truths) => truths,
                Err(undefined) => return Ok(Read::Undefined(undefined)),
            };
            let [from, until] = truths[..] else {
                return Err(broken().into());
            };
            active = active || from;
            if active && until {
                value = Some(MeasureValue::Value(amount));
                break;
            }
        }
        let Reading::Measure { measure, judge } = &self.reading else {
            return Err(broken().into());
        };
        Ok(Read::Sample(judged(
            judge,
            value,
            active,
            self.measure_horizon(measure),
        )))
    }

    /// A fraction of the positions `[0, h]` (ADR-024 PF-2): unweighted over
    /// `h + 1`, or each position weighted by the reward of the step that
    /// leaves it, so a weighted fraction draws the step leaving position `h`.
    fn fraction(&mut self, binding: usize, cursor: &mut Cursor) -> Result<Read, Ended> {
        let Reading::Fraction { fraction, event } = &self.reading else {
            return Err(broken().into());
        };
        let (fraction, event) = (*fraction, event.clone());
        let reads = vec![(
            UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
            fraction.predicate(),
        )];
        let zero = Rational::from_integer(Integer::zero());
        let (mut held, mut total) = (zero.clone(), zero);
        // The state key at the window's last position.
        let mut last = None;
        for at in 0..=fraction.window() {
            if at > 0 && fraction.weight().is_none() {
                self.advance(cursor)?;
            }
            let truths = match self.read(binding, &cursor.position, at, &reads)? {
                Ok(truths) => truths,
                Err(undefined) => return Ok(Read::Undefined(undefined)),
            };
            let holds = truths.first().copied().ok_or_else(broken)?;
            last = Some(cursor.position.key().clone());
            let weight = match &fraction.weight() {
                None => Rational::from_integer(Integer::one()),
                // The step that leaves the position weighs it.
                Some(Weighting::Reward(name)) => {
                    self.advance(cursor)?;
                    magnitude(cursor.steps.last().ok_or_else(broken)?, name)?
                }
                Some(Weighting::Delay) => return Err(Ended::Halt(broken())),
            };
            if holds {
                held = held.add(&weight);
            }
            total = total.add(&weight);
        }
        // A weighted window whose every step has weight 0 divides 0 by 0:
        // the fraction is undefined at the window's last position (ADR-018
        // UE-1), which rejects the test (ADR-024 SV-11).
        let Some(value) = held.div(&total) else {
            return Ok(Read::Undefined(Box::new(UndefinedEvaluation {
                site: UndefinedSite {
                    position: fraction.window(),
                    state_key: last.ok_or_else(broken)?,
                    locus: UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
                    transition: None,
                    time: None,
                },
                cause: UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
            })));
        };
        Ok(Read::Sample(match event {
            Some(bound) => Sample::Event(compares(&bound, &MeasureValue::Value(value))),
            None => Sample::Fraction(UnitFraction::try_from(value).map_err(|_| broken())?),
        }))
    }
}

impl<'s, 'a, 'c> BehaviourSampler for ModelSampler<'s, 'a, 'c> {
    type Walk = ModelWalk<'s, 'a, 'c>;

    #[implements("FR-191-AC-8")]
    fn sample_batch_width(&self) -> usize {
        self.workers.min(model_worker_ceiling())
    }

    #[implements("FR-191-AC-8")]
    fn sample(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Result<Drawn, SampleHalt> {
        if let Some(observer) = &self.worker_observer {
            observer(trace, WorkerSampleEvent::Started);
        }
        let observer = self.worker_observer.clone();
        let mut evaluating = || {
            if let Some(observer) = &observer {
                observer(trace, WorkerSampleEvent::Evaluating);
            }
        };
        let result = self
            .shared
            .borrow_mut()
            .sample(test, seed, trace, &mut evaluating);
        if let Some(observer) = &self.worker_observer {
            observer(trace, WorkerSampleEvent::Finished);
        }
        result
    }

    #[implements("FR-191-AC-8")]
    fn sample_batch(
        &mut self,
        test: &TestSubject,
        seed: u64,
        traces: &[u64],
    ) -> Vec<(u64, Result<Drawn, SampleHalt>)> {
        let mut results = Vec::with_capacity(traces.len());
        let cancel = self.worker_factory.cancel.clone();
        self.sample_batch_with(test, seed, traces, &cancel, &mut |trace, result| {
            results.push((trace, result));
            true
        });
        results
    }

    #[implements("FR-191-AC-6", "FR-191-AC-8")]
    fn sample_batch_with(
        &mut self,
        test: &TestSubject,
        seed: u64,
        traces: &[u64],
        cancel: &Cancel,
        receive: &mut dyn FnMut(u64, Result<Drawn, SampleHalt>) -> bool,
    ) {
        if traces.is_empty() {
            return;
        }
        let workers = self.sample_batch_width().min(traces.len());
        let ordered = self.worker_factory.scope.ordered_batch(traces.len());
        if workers == 1 {
            for (index, trace) in traces.iter().copied().enumerate() {
                if cancel.tripped().is_some() || self.worker_factory.cancel.tripped().is_some() {
                    ordered.cancel();
                    break;
                }
                let ticket = ordered.ticket(index);
                let mut shared = self.shared.borrow_mut();
                shared
                    .system
                    .set_probability_admission(Some(ticket.admission()));
                if let Some(observer) = &self.worker_observer {
                    observer(trace, WorkerSampleEvent::Started);
                }
                let observer = self.worker_observer.clone();
                let mut evaluating = || {
                    if let Some(observer) = &observer {
                        observer(trace, WorkerSampleEvent::Evaluating);
                    }
                };
                let result = shared.sample(test, seed, trace, &mut evaluating);
                let result = match (result, cancel.cause()) {
                    (Err(_), Some(cause)) => Err(SampleHalt::Cancelled(cause)),
                    (result, _) => result,
                };
                if let Some(observer) = &self.worker_observer {
                    observer(trace, WorkerSampleEvent::Finished);
                }
                let keep_going = receive(trace, result);
                shared.system.set_probability_admission(None);
                drop(shared);
                drop(ticket);
                if !keep_going {
                    ordered.cancel();
                    break;
                }
            }
            return;
        }
        let Some(pool) = &self.worker_pool else {
            ordered.cancel();
            for trace in traces {
                if !receive(*trace, Err(broken())) {
                    break;
                }
            }
            return;
        };
        let worker_count = pool.senders.len();
        if worker_count == 0 {
            ordered.cancel();
            return;
        }
        for (chunk_index, chunk) in traces.chunks(worker_count).enumerate() {
            if cancel.tripped().is_some() || self.worker_factory.cancel.tripped().is_some() {
                ordered.cancel();
                return;
            }
            let first = chunk_index * worker_count;
            let mut tickets = pool.send_chunk(test, seed, first, chunk, &ordered);
            let sent_count = tickets.len();
            for local in 0..sent_count {
                let index = first + local;
                let response = match pool.results[local].recv() {
                    Ok(response) => response,
                    Err(_) => {
                        ordered.cancel();
                        for ticket in &mut tickets[local..] {
                            ticket.take();
                        }
                        let _ = receive(chunk[local], Err(broken()));
                        for results in &pool.results[local + 1..sent_count] {
                            if let Ok(response) = results.recv() {
                                let _ = response.acknowledge.send(());
                            }
                        }
                        return;
                    }
                };
                if response.index != index || traces.get(index) != Some(&response.trace) {
                    let _ = response.acknowledge.send(());
                    ordered.cancel();
                    for ticket in &mut tickets[local..] {
                        ticket.take();
                    }
                    let _ = receive(chunk[local], Err(broken()));
                    for results in &pool.results[local + 1..sent_count] {
                        if let Ok(response) = results.recv() {
                            let _ = response.acknowledge.send(());
                        }
                    }
                    return;
                }
                let keep_going = receive(response.trace, response.result);
                let acknowledged = response.acknowledge.send(()).is_ok();
                tickets[local].take();
                if !keep_going || !acknowledged {
                    ordered.cancel();
                    for ticket in &mut tickets[local + 1..] {
                        ticket.take();
                    }
                    for results in &pool.results[local + 1..sent_count] {
                        if let Ok(response) = results.recv() {
                            let _ = response.acknowledge.send(());
                        }
                    }
                    if keep_going && !acknowledged {
                        if let Some(trace) = chunk.get(local + 1) {
                            let _ = receive(*trace, Err(broken()));
                        }
                    }
                    return;
                }
            }
            if let Some(&trace) = chunk.get(sent_count) {
                // All successfully dispatched traces have reached the merger.
                // Report the disconnected worker only if the merger still
                // needs its trace, then end admission for this batch.
                ordered.cancel();
                let _ = receive(trace, Err(broken()));
                for ticket in &mut tickets {
                    ticket.take();
                }
                return;
            }
        }
    }

    fn walk(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Self::Walk {
        ModelWalk {
            shared: Rc::clone(&self.shared),
            test: test.clone(),
            seed,
            trace,
            walk: None,
            timed: None,
        }
    }
}

/// Where a regeneration walk stands.
struct Walking {
    binding: usize,
    start: ModelSimState,
    /// The initial state's key: a position with this key closes a cycle.
    initial: Vec<u8>,
    position: SampledPosition,
    /// Steps taken.
    taken: u64,
}

/// One regeneration walk of a long-run fraction claim (FR-190): one
/// behaviour from the test's initial state at trace index `j`, read one
/// position at a time.
struct ModelWalk<'s, 'a, 'c> {
    shared: Rc<RefCell<Shared<'s, 'a, 'c>>>,
    test: TestSubject,
    seed: u64,
    trace: u64,
    walk: Option<Walking>,
    timed: Option<TimedWalking>,
}

/// Where a delay-weighted regeneration walk stands (FSpec FR-420).
struct TimedWalking {
    binding: usize,
    /// The initial timed state's key: its discrete state and every clock. A
    /// position with this key and no tied step pending regenerates the run;
    /// each race redraws every delay, so no draw is pending at one.
    initial: fsl_eval::simulation::StateKey,
    state: TimedState,
    /// The tied steps of the last race still to take, in order.
    pending: std::collections::VecDeque<TimedRaceStep>,
    steps: Vec<SampledStep>,
    stamp: Rational,
    /// Positions read.
    taken: u64,
}

/// The end of a refused timed advance: an undecided successor where an
/// exponential delay's interval holds no grid multiple, else a halt.
fn timed_halt(stop: TimedSampleStop) -> Ended {
    Ended::Halt(match stop {
        TimedSampleStop::Race(TimedRaceStop::NoGridDelay) => return Ended::Undecided,
        TimedSampleStop::Race(TimedRaceStop::NotStochastic { state, identity }) => {
            SampleHalt::NotStochastic { state, identity }
        }
        TimedSampleStop::Race(TimedRaceStop::Timed(TimedStop::Expansion(stop))) => {
            SampleHalt::Expansion(stop)
        }
        _ => broken(),
    })
}

impl ModelWalk<'_, '_, '_> {
    /// The next position of a timed long-run walk: `P` at the position, then
    /// the next race, the position weighed by the delay of the step that
    /// leaves it, or by 1 for an unweighted fraction. A time-lock ends the
    /// behaviour with value 0 (FSpec FR-420-AC-19).
    #[implements("FSpec-FR-420-AC-19")]
    #[implements("FR-191-AC-8")]
    fn timed_step(&mut self) -> Result<WalkStep, Ended> {
        let mut shared = self.shared.borrow_mut();
        let Reading::LongRun { predicate, weight } = &shared.reading else {
            return Err(broken().into());
        };
        let predicate = *predicate;
        let weighting = (*weight).cloned();
        let Shared {
            system,
            workload,
            timed_system,
            timed_sampling,
            bindings,
            truths,
            cancel,
            ..
        } = &mut *shared;
        let timed = timed_system.as_ref().ok_or_else(broken)?;
        let mut walk = match self.timed.take() {
            Some(walk) => walk,
            None => {
                let binding = bindings
                    .iter()
                    .position(|(binding, _)| *binding == self.test.binding)
                    .ok_or_else(broken)?;
                let state = timed
                    .initial()
                    .map_err(|stop| Ended::Halt(SampleHalt::Expansion(stop)))?
                    .into_iter()
                    .nth(usize::try_from(self.test.initial).unwrap_or(usize::MAX))
                    .ok_or_else(broken)?;
                TimedWalking {
                    binding,
                    initial: timed.state_key(&state).map_err(|_| broken())?,
                    state,
                    pending: std::collections::VecDeque::new(),
                    steps: Vec::new(),
                    stamp: Rational::from_integer(Integer::zero()),
                    taken: 0,
                }
            }
        };
        let discrete = system
            .state_key(
                walk.state.discrete(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| broken())?;
        let key = (walk.binding, discrete.0.to_vec());
        let mut readings = match truths.get(&key) {
            Some(known) => known.clone(),
            None => {
                let over = bindings
                    .get(walk.binding)
                    .and_then(|(_, over)| over.as_ref());
                let readings = system
                    .with_probability_admission(|| {
                        system.state_predicates(walk.state.discrete(), &[(predicate, over)])
                    })
                    .map_err(|stop| Ended::from(SampleHalt::Expansion(stop)))?
                    .map_err(SampleHalt::Expansion)?;
                truths.insert(key, readings.clone());
                readings
            }
        };
        let holds = match readings.first().ok_or_else(broken)? {
            PredicateReading::True => true,
            PredicateReading::False => false,
            PredicateReading::Undefined { cause, .. } => {
                return Ok(WalkStep::Undefined {
                    evaluation: UndefinedEvaluation {
                        site: UndefinedSite {
                            position: walk.taken,
                            state_key: discrete.1,
                            locus: UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
                            transition: None,
                            time: Some(Box::new(
                                fsl_replay_base::model_check::counterexample::TimedPoint {
                                    stamp: walk.stamp.clone(),
                                    clocks: walk.state.clocks().values().to_vec(),
                                },
                            )),
                        },
                        cause: cause.clone(),
                    },
                    steps: walk.steps,
                    timed: true,
                });
            }
            PredicateReading::Refused(_) => {
                let PredicateReading::Refused(outcome) = readings.remove(0) else {
                    unreachable!("the first reading was refused")
                };
                return Err(SampleHalt::PredicateShared(outcome).into());
            }
        };
        if let Some(cause) = cancel.cause() {
            return Err(SampleHalt::Cancelled(cause).into());
        }
        if walk.pending.is_empty() {
            let at = fsl_eval::simulation::ChoicePoint {
                seed: self.seed,
                trace: self.trace,
                step: u64::try_from(walk.steps.len()).map_err(|_| broken())?,
                choice: 0,
            };
            let advance = system
                .with_probability_admission(|| {
                    advance_timed(timed, &walk.state, workload, at, timed_sampling.q)
                })
                .map_err(|stop| Ended::from(SampleHalt::Expansion(stop)))?;
            let advance = match advance {
                Ok(advance) => advance,
                // The behaviour ends in a time-lock and counts 0 (FR-420-AC-19).
                Err(TimedSampleStop::TimeLockedSample { .. }) => {
                    self.timed = Some(walk);
                    return Ok(WalkStep::TimeLocked);
                }
                Err(stop) => return Err(timed_halt(stop)),
            };
            match advance {
                TimedAdvance::Terminal => {
                    self.timed = Some(walk);
                    return Ok(WalkStep::Terminal { holds });
                }
                TimedAdvance::Race(steps) => {
                    walk.pending = steps.into();
                }
            }
        }
        let leaving = walk.pending.pop_front().ok_or_else(broken)?;
        // Every weighting walks the timed run, so that it meets a time-lock
        // (FR-420-AC-19); an unweighted position weighs 1.
        let rewards = match &weighting {
            Some(Weighting::Reward(_)) => system
                .with_probability_admission(|| {
                    step_rewards(timed, &walk.state, &leaving.transition)
                })
                .map_err(|stop| Ended::from(SampleHalt::Expansion(stop)))?
                .map_err(|stop| match stop {
                    TimedSampleStop::Step(stop) => Ended::from(*stop),
                    other => timed_halt(other),
                })?,
            _ => Vec::new(),
        };
        walk.stamp = walk.stamp.add(&leaving.delay);
        let post = timed.state_key(&leaving.state).map_err(|_| broken())?;
        let step = SampledStep {
            transition: TransitionId::Operation(leaving.transition),
            delay: Some(leaving.delay.clone()),
            post_state: post.clone(),
            draws: leaving.draws,
            random: Vec::new(),
            probability: leaving.probability,
            rewards,
        };
        let weight = match &weighting {
            Some(Weighting::Delay) => leaving.delay,
            Some(Weighting::Reward(name)) => magnitude(&step, name)?,
            None => Rational::from_integer(Integer::one()),
        };
        walk.steps.push(step);
        let returned = walk.pending.is_empty() && post == walk.initial;
        walk.state = leaving.state;
        walk.taken = walk.taken.checked_add(1).ok_or_else(broken)?;
        self.timed = Some(walk);
        Ok(WalkStep::Position {
            holds,
            weight: Weight::try_from(weight).map_err(|_| broken())?,
            returned,
        })
    }

    fn step_or_end(&mut self) -> Result<WalkStep, Ended> {
        let mut shared = self.shared.borrow_mut();
        let Reading::LongRun { predicate, weight } = &shared.reading else {
            return Err(broken().into());
        };
        let (predicate, weight) = (*predicate, *weight);
        if shared.timed_system.is_some() {
            drop(shared);
            return self.timed_step();
        }
        let walk = match self.walk.take() {
            Some(walk) => walk,
            None => {
                let (binding, start) = shared.start(&self.test)?;
                let position = shared.generator.position(start.clone())?;
                Walking {
                    binding,
                    start,
                    initial: position.key().as_bytes().to_vec(),
                    position,
                    taken: 0,
                }
            }
        };
        let reads = [(
            UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
            predicate,
        )];
        let holds = match shared.read(walk.binding, &walk.position, walk.taken, &reads)? {
            Ok(truths) => truths.first().copied().ok_or_else(broken)?,
            Err(evaluation) => {
                // The witness's steps: the walk again, to the position.
                let mut cursor = shared.cursor(walk.start.clone(), self.seed, self.trace)?;
                for _ in 0..walk.taken {
                    shared.advance(&mut cursor)?;
                }
                return Ok(WalkStep::Undefined {
                    evaluation: *evaluation,
                    steps: cursor.steps,
                    timed: false,
                });
            }
        };
        if let Some(cause) = shared.cancel.cause() {
            return Err(SampleHalt::Cancelled(cause).into());
        }
        let at = StepAt {
            seed: self.seed,
            trace: self.trace,
            step: walk.taken,
        };
        let (position, step) = match shared.generator.step(&walk.position, at) {
            Ok(stepped) => stepped,
            Err(SampleStop::UndefinedContract(contract)) => {
                // The state the walk expands has a guard with no value; the
                // witness's steps are the walk again, to that position.
                let evaluation = contract_evaluation(walk.taken, walk.position.key(), contract);
                let mut cursor = shared.cursor(walk.start.clone(), self.seed, self.trace)?;
                for _ in 0..walk.taken {
                    shared.advance(&mut cursor)?;
                }
                return Ok(WalkStep::Undefined {
                    evaluation,
                    steps: cursor.steps,
                    timed: false,
                });
            }
            Err(stop) => return Err(stop.into()),
        };
        let weight = match weight {
            None => Rational::from_integer(Integer::one()),
            Some(Weighting::Reward(name)) => magnitude(&step, name)?,
            Some(Weighting::Delay) => return Err(Ended::Halt(broken())),
        };
        let returned = position.key().as_bytes() == walk.initial.as_slice();
        self.walk = Some(Walking {
            position,
            taken: walk.taken.checked_add(1).ok_or_else(broken)?,
            ..walk
        });
        Ok(WalkStep::Position {
            holds,
            weight: Weight::try_from(weight).map_err(|_| broken())?,
            returned,
        })
    }
}

impl RegenerationWalk for ModelWalk<'_, '_, '_> {
    fn step(&mut self) -> Result<WalkStep, SampleHalt> {
        match self.step_or_end() {
            Ok(step) => Ok(step),
            Err(Ended::Undecided | Ended::Contract(_)) => Ok(WalkStep::UndecidedSuccessor),
            Err(Ended::Halt(halt)) => Err(halt),
        }
    }
}

/// FR-193's reader over a model subject: the sampler and claim of a
/// statistical run, kept to read the claim again on a recomputed sample.
pub struct ModelWitnessReader<'s, 'a, 'c> {
    shared: Rc<RefCell<Shared<'s, 'a, 'c>>>,
    bound: ClaimBound,
}

/// The reader of `claim` over the admitted `system` of `package`, drawing
/// with `sampler` (FR-193 "Replay").
///
/// # Errors
///
/// The refusals of [`check_statistical`] that depend on the claim and the
/// sampler alone: [`StatisticalRefusal::EveryScheduler`],
/// [`StatisticalRefusal::ExactOnlyForm`],
/// [`StatisticalRefusal::MissingConfidence`],
/// [`StatisticalRefusal::RequiresBound`] and
/// [`StatisticalRefusal::GeneratorMismatch`].
pub fn witness_reader<'s, 'a, 'c>(
    system: &'s ModelSystem<'a>,
    package: &'s CheckedPackage,
    claim: fsl_semantics::source::ClaimRef<'c>,
    sampler: &DefinitionRef,
    cancel: &'s Cancel,
) -> Result<ModelWitnessReader<'s, 'a, 'c>, StatisticalRefusal> {
    witness_reader_with_timed_sampling(
        system,
        package,
        claim,
        sampler,
        TimedSampling::default(),
        cancel,
    )
}

/// The reader of `claim` over `system` using the recorded timed sampling
/// settings. Use this when replaying a timed witness whose grid or step
/// budget differs from the published defaults (FR-254).
pub fn witness_reader_with_timed_sampling<'s, 'a, 'c>(
    system: &'s ModelSystem<'a>,
    package: &'s CheckedPackage,
    claim: fsl_semantics::source::ClaimRef<'c>,
    sampler: &DefinitionRef,
    timed_sampling: TimedSampling,
    cancel: &'s Cancel,
) -> Result<ModelWitnessReader<'s, 'a, 'c>, StatisticalRefusal> {
    require_statistical(claim)?;
    let (statistical, reading) = reduce(claim)?;
    let bound = statistical.bound().clone();
    let (shared, _) = open(
        system,
        package,
        claim,
        reading,
        sampler,
        timed_sampling,
        cancel,
    )?;
    Ok(ModelWitnessReader {
        shared: Rc::new(RefCell::new(shared)),
        bound,
    })
}

impl From<SampleHalt> for WitnessReadStop {
    fn from(halt: SampleHalt) -> Self {
        let stop = match halt {
            SampleHalt::NotMarkov(cause) => SampleStop::NotMarkov(*cause),
            SampleHalt::TotalAboveDrawRange { total } => {
                SampleStop::TotalAboveDrawRange(TotalAboveDrawRange { total })
            }
            SampleHalt::Expansion(stop) => SampleStop::Expansion(stop),
            SampleHalt::FamilyIncomplete(cause) => {
                return Self::FamilyIncomplete(cause);
            }
            SampleHalt::FamilyIncompleteShared(cause) => {
                return Self::FamilyIncompleteShared(cause)
            }
            SampleHalt::GeneratorMismatch { supplied } => {
                SampleStop::GeneratorMismatch { supplied }
            }
            SampleHalt::Cancelled(cause) => SampleStop::Cancelled(cause),
            SampleHalt::AutomatonStates { value } => {
                return Self::AutomatonStates { value };
            }
            SampleHalt::PredicateRefused(outcome) => {
                return Self::PredicateRefused(Box::new(outcome));
            }
            SampleHalt::PredicateShared(outcome) => {
                return Self::PredicateShared(outcome);
            }
            SampleHalt::NotStochastic { .. }
            | SampleHalt::NotStochasticIdleTail { .. }
            | SampleHalt::IdleTailUndecided(_)
            | SampleHalt::MaxSampleSteps { .. } => {
                return Self::Sample(Box::new(SampleStop::Expansion(ExpansionStop {
                    allocation_requested: None,
                    cause: CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                    limit: None,
                })));
            }
        };
        Self::Sample(Box::new(stop))
    }
}

impl WitnessReader for ModelWitnessReader<'_, '_, '_> {
    fn read_replayed(
        &mut self,
        test: &TestProvenance,
        witness: &SampledWitness,
        positions: &[SampledPosition],
    ) -> Result<RecordedReading, WitnessReadStop> {
        let subject = TestSubject {
            initial: test.initial,
            binding: test.binding.clone(),
            reference: test.reference.clone(),
        };
        let mut shared = self.shared.borrow_mut();
        if matches!(shared.reading, Reading::LongRun { .. }) {
            // A long-run fraction keeps only an undefined witness: the first
            // replayed position where its walk meets an undefined value.
            for (at, position) in (0_u64..).zip(positions) {
                if let Some(evaluation) = shared.read_walk_end(&subject, position, at)? {
                    let taken = usize::try_from(at).map_err(|_| WitnessReadStop::from(broken()))?;
                    return Ok(RecordedReading::Reproduced(Box::new(WitnessReading {
                        value: Some(WitnessValue::Undefined(evaluation)),
                        steps: witness.steps.get(..taken).unwrap_or_default().to_vec(),
                        end: None,
                    })));
                }
            }
            return Ok(RecordedReading::Reproduced(Box::new(WitnessReading {
                value: None,
                steps: witness.steps.clone(),
                end: None,
            })));
        }
        let Some(Drawn { sample, steps, end }) =
            shared.read_record(&subject, positions, &witness.steps)?
        else {
            return Ok(RecordedReading::Disagrees(SampledDisagreement::End));
        };
        let value = match sample {
            Sample::Undefined(evaluation) => Some(WitnessValue::Undefined(evaluation)),
            other => violating(&self.bound, &other),
        };
        Ok(RecordedReading::Reproduced(Box::new(WitnessReading {
            value,
            steps,
            end,
        })))
    }

    fn read_recorded(
        &mut self,
        test: &TestProvenance,
        seed: u64,
        trace: u64,
        q: u32,
        witness: &SampledWitness,
    ) -> Result<RecordedReading, WitnessReadStop> {
        let subject = TestSubject {
            initial: test.initial,
            binding: test.binding.clone(),
            reference: test.reference.clone(),
        };
        let end = witness
            .end
            .as_ref()
            .ok_or_else(|| WitnessReadStop::Record(Box::new(SampledReplayRefusal::MissingEnd)))?;
        let shared = self.shared.borrow();
        let window = shared
            .timed_window()
            .ok_or_else(|| WitnessReadStop::from(broken()))?;
        let (binding, _) = shared.start(&subject)?;
        let record = TimedRecord {
            steps: &witness.steps,
            end,
        };
        let replayed = shared
            .replay_timed(&subject, binding, seed, trace, q, record, &window)
            .map_err(|halt| match halt {
                ReplayHalt::Refused(refusal) => WitnessReadStop::Record(Box::new(refusal)),
                ReplayHalt::Halt(halt) => WitnessReadStop::from(halt),
            })?;
        let Drawn { sample, steps, end } = match replayed {
            Replayed::Read(drawn) => *drawn,
            Replayed::Disagrees(disagreement) => {
                return Ok(RecordedReading::Disagrees(disagreement));
            }
        };
        let value = match sample {
            Sample::Undefined(evaluation) => Some(WitnessValue::Undefined(evaluation)),
            other => violating(&self.bound, &other),
        };
        Ok(RecordedReading::Reproduced(Box::new(WitnessReading {
            value,
            steps,
            end,
        })))
    }
}

#[cfg(test)]
mod worker_pool_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-191-AC-6", "FR-191-AC-8")]
    #[test]
    fn failed_send_preserves_the_earlier_in_flight_sample() {
        let (first_sender, first_worker) = std::sync::mpsc::sync_channel(1);
        let (failed_sender, failed_worker) = std::sync::mpsc::sync_channel(1);
        drop(failed_worker);
        let pool = WorkerPool {
            senders: vec![first_sender, failed_sender],
            results: Vec::new(),
        };
        let scope = filament_exact::WorkScope::new(
            fsl_replay_base::limits::spine_limits::default_accounting(u64::MAX),
        );
        let ordered = scope.ordered_batch(2);
        let test = TestSubject {
            initial: 0,
            binding: None,
            reference: None,
        };

        let tickets = pool.send_chunk(&test, 7, 0, &[0, 1], &ordered);
        assert_eq!(tickets.len(), 1, "the second worker has disconnected");
        let WorkerCommand::Sample { admission, .. } = first_worker.recv().expect("sent sample");
        assert!(
            admission.try_enter().is_ok(),
            "the earlier in-flight trace can still complete after the second worker disconnects"
        );
    }
}

#[cfg(test)]
mod cache_tests {
    use super::*;
    use filament_exact::CancelCause;
    use ix_trace_rs::trace;

    fn cache(owner: filament_exact::StorageBudget) -> SampleTruths {
        Arc::new(Mutex::new(BoundedCache::new(owner)))
    }

    fn remember(cache: &SampleTruths, key: &(usize, Vec<u8>), readings: Vec<PredicateReading>) {
        let payload = sample_truth_bytes(key, &readings);
        cache
            .lock()
            .expect("cache lock")
            .insert(key.clone(), readings, payload);
    }

    #[trace("FR-191-AC-7", "FR-191-AC-8")]
    #[trace("TC-3312", "FR-255-AC-75")]
    #[test]
    fn cached_predicate_read_observes_an_unpolled_cancellation() {
        let key = (0, vec![1]);
        let cache = cache(fsl_foundation::cache::default_cache_owner());
        remember(&cache, &key, vec![PredicateReading::True]);
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            assert_eq!(cancel.tripped(), None, "the cause has not been polled");
            assert!(matches!(
                cached_predicate_readings(&cache, &key, &cancel),
                Err(SampleHalt::Cancelled(observed)) if observed == cause
            ));
            assert_eq!(cancel.tripped(), Some(cause));
        }
    }

    /// Off, at one row and at the default, a reading is the evaluator's:
    /// a skipped or evicted row is read again, never stopped on.
    #[trace("TC-3312", "FR-255-AC-75")]
    #[test]
    fn sample_truths_skip_or_evict_over_the_cache_owner_bound() {
        let first = (0, vec![1]);
        let second = (0, vec![2]);
        let row = BoundedCache::<(usize, Vec<u8>), Vec<PredicateReading>>::entry_bytes(
            sample_truth_bytes(&first, &[PredicateReading::True]),
        );
        let cancel = Cancel::new();
        for (owner, kept_first, kept_second) in [
            (fsl_foundation::cache::cache_owner(0), false, false),
            (fsl_foundation::cache::cache_owner(row), false, true),
            (fsl_foundation::cache::default_cache_owner(), true, true),
        ] {
            let cache = cache(owner.clone());
            remember(&cache, &first, vec![PredicateReading::True]);
            remember(&cache, &second, vec![PredicateReading::False]);
            let read =
                |key| cached_predicate_readings(&cache, key, &cancel).expect("not cancelled");
            assert_eq!(read(&first).is_some(), kept_first);
            assert_eq!(read(&second).is_some(), kept_second);
            assert!(owner.live() <= owner.bound());
            drop(cache);
            assert_eq!(owner.live(), 0);
        }
    }
}
