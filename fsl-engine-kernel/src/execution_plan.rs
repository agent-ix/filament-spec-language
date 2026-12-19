// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole-run execution-plan selection shared by EN-1 and EN-4.
//!
//! Route adapters perform the actual preparation and classify its result.
//! This module owns the common rule: a caller-selected alternate may be
//! attempted once, and only after an eligible preflight refusal. A terminal
//! refusal or a preparation stop never selects another plan.

use std::num::{NonZeroU64, NonZeroUsize};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{mpsc, Arc};
use std::thread;

use filament_exact::Cancel;
pub use fsl_eval::execution::ExecutionBackendChoice;
use fsl_eval::execution::{
    CallLimits, EntrySelection, PrepareFailure, PrepareLimits, SuppliedBackends,
};
use fsl_eval::simulation::model::{
    ModelEvaluationSource, ModelEvaluatorBinding, ModelEvaluatorBindingFailure,
    ModelEvaluatorBindingRefusal,
};
use ix_trace_rs::implements;

/// The explorer implementation selected with an evaluator for an EN-1 run.
///
/// This is engine mode, not an `ExecutionBackendChoice` or FR-294 scalar
/// backend.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExplorationMode {
    /// Canonical reference scheduling and merge.
    Standard,
    /// A packed CPU implementation of the same EN-1 merge contract.
    PackedCpu,
    /// A packed device implementation of the same EN-1 merge contract.
    PackedGpu,
}

/// One evaluator and optional EN-1 exploration mode for a whole run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutionPlan<Evaluator> {
    /// The evaluator used for every checked entry in the run.
    pub evaluator: Evaluator,
    /// The EN-1 mode, or `None` for routes such as EN-4 that have no explorer.
    pub exploration: Option<ExplorationMode>,
}

impl<Evaluator> ExecutionPlan<Evaluator> {
    /// Construct a run plan.
    #[must_use]
    pub const fn new(evaluator: Evaluator, exploration: Option<ExplorationMode>) -> Self {
        Self {
            evaluator,
            exploration,
        }
    }
}

/// The caller's strict primary and optional explicitly selected alternate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutionPlanRequest<Evaluator> {
    /// The required plan. It is always attempted first.
    pub primary: ExecutionPlan<Evaluator>,
    /// The sole plan eligible after a typed, eligible preflight refusal.
    pub alternate: Option<ExecutionPlan<Evaluator>>,
}

/// One checked source and the complete set of model entries reachable during
/// one route's run. Route adapters derive this list from their producer
/// request; the selector prepares every requirement as one whole-run cohort.
pub struct ModelEvaluationRequirement<'a> {
    /// The checked source or package-read form for this subject.
    pub source: ModelEvaluationSource<'a>,
    /// Every reachable entry, including transitive model calls.
    pub entries: Vec<EntrySelection>,
}

/// An eligible preflight refusal shared by model evaluator and route-mode
/// admission. Neither variant permits changing plans after work begins.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PlanSelectionRefusal {
    /// A checked model entry, backend, package form, or policy is unsupported.
    ModelEvaluator(ModelEvaluatorBindingRefusal),
    /// The route cannot implement the requested EN-1 exploration mode.
    UnsupportedExploration(ExplorationMode),
    /// The route requires an EN-1 exploration mode but the plan omitted it.
    MissingExplorationMode,
}

impl<'a> ModelEvaluationRequirement<'a> {
    /// Construct one route-derived model evaluation requirement.
    #[must_use]
    pub fn new(source: ModelEvaluationSource<'a>, entries: Vec<EntrySelection>) -> Self {
        Self { source, entries }
    }
}

/// Shared execution dependencies for selecting and preparing every model
/// evaluator in one run.
pub struct PlanExecutionContext<'a, Evaluator> {
    /// Strict primary and optional caller-selected alternate.
    pub request: ExecutionPlanRequest<Evaluator>,
    /// Supplied AOT/JIT implementations; interpreter is always available.
    pub backends: &'a SuppliedBackends<'a>,
    /// Separate compile ceilings for every attempted plan.
    pub prepare_limits: &'a PrepareLimits,
    /// Session ceiling for each selected evaluator invocation.
    pub call_limits: &'a CallLimits,
    /// Cancellation shared by all preparation attempts.
    pub cancel: &'a Cancel,
}

/// A selected whole-run plan and all policy-bound model evaluator carriers.
pub struct PlannedRun<'a, Evaluator> {
    /// The selection record and prepared bindings in requirement order.
    pub selected:
        SelectedExecutionPlan<Evaluator, Vec<ModelEvaluatorBinding<'a>>, PlanSelectionRefusal>,
}

/// A route's ordinary result paired with its non-semantic selection record.
pub struct PlannedRunOutcome<'a, Evaluator, Outcome, Refusal = PlanSelectionRefusal> {
    /// The ordinary result, unchanged by evaluator selection.
    pub outcome: Outcome,
    /// The selection and attempt metadata for outer-report provenance.
    pub selected: PlanSelectionRecord<Evaluator, Refusal>,
    marker: std::marker::PhantomData<&'a ModelEvaluatorBinding<'a>>,
}

impl<'a, Evaluator> PlannedRun<'a, Evaluator> {
    /// Attach a completed route result while retaining selection metadata
    /// outside its semantic outcome identity.
    #[must_use]
    pub fn with_outcome<Outcome>(
        self,
        outcome: Outcome,
    ) -> PlannedRunOutcome<'a, Evaluator, Outcome> {
        let (selected, _bindings) = self.selected.into_record_and_prepared();
        PlannedRunOutcome {
            outcome,
            selected,
            marker: std::marker::PhantomData,
        }
    }

    /// Separate reportable provenance from bindings to move into model
    /// systems. Use this when the route retains prepared evaluators.
    #[must_use]
    pub fn into_record_and_bindings(
        self,
    ) -> (
        PlanSelectionRecord<Evaluator, PlanSelectionRefusal>,
        Vec<ModelEvaluatorBinding<'a>>,
    ) {
        self.selected.into_record_and_prepared()
    }
}

impl<Evaluator> ExecutionPlanRequest<Evaluator> {
    /// Construct a plan request. Equality between primary and alternate is
    /// rejected by [`select_execution_plan`] before invoking preflight.
    #[must_use]
    pub const fn new(
        primary: ExecutionPlan<Evaluator>,
        alternate: Option<ExecutionPlan<Evaluator>>,
    ) -> Self {
        Self { primary, alternate }
    }
}

/// The route adapter's classification of one plan's preflight result.
#[derive(Debug)]
pub enum PlanPreflight<T, Refusal, Stop> {
    /// Every required entry and worker is ready under this plan.
    Ready(T),
    /// A typed capability or host refusal that permits the caller's alternate.
    EligibleRefusal(Refusal),
    /// A typed refusal that is terminal, such as a missing semantic bound.
    TerminalRefusal(Refusal),
    /// Preparation reached a limit, was cancelled, or faulted.
    PreparationStopped(Stop),
}

/// Result of attempting one plan during preflight.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PlanAttemptOutcome<Refusal> {
    /// This attempt selected the plan for the whole run.
    Selected,
    /// This attempt was eligible for the caller's one alternate.
    EligibleRefusal(Refusal),
    /// This refusal was terminal and did not try an alternate.
    TerminalRefusal(Refusal),
    /// Preparation stopped; details are on [`PlanSelectionFailure`].
    PreparationStopped,
}

/// One ordered plan attempt, retained as execution metadata.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlanAttempt<Evaluator, Refusal> {
    /// The exact requested plan that was attempted.
    pub plan: ExecutionPlan<Evaluator>,
    /// Its preflight outcome.
    pub outcome: PlanAttemptOutcome<Refusal>,
}

/// A selected whole-run plan, its prepared value, and its attempt metadata.
#[derive(Debug)]
pub struct SelectedExecutionPlan<Evaluator, Prepared, Refusal> {
    /// The caller's request, including an unused alternate if supplied.
    pub request: ExecutionPlanRequest<Evaluator>,
    /// The one plan selected for this run.
    pub actual: ExecutionPlan<Evaluator>,
    /// Ordered preflight provenance. A successful alternate selection has
    /// the primary refusal followed by the selected alternate.
    pub attempts: Vec<PlanAttempt<Evaluator, Refusal>>,
    /// Prepared, route-specific state for the selected plan.
    pub prepared: Prepared,
}

/// The plan request and ordered attempt metadata without prepared state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlanSelectionRecord<Evaluator, Refusal> {
    /// The exact caller request.
    pub request: ExecutionPlanRequest<Evaluator>,
    /// The plan selected for the run.
    pub actual: ExecutionPlan<Evaluator>,
    /// Ordered preflight attempts.
    pub attempts: Vec<PlanAttempt<Evaluator, Refusal>>,
}

impl<Evaluator, Refusal> PlanSelectionRecord<Evaluator, Refusal> {
    /// Attach an ordinary route result while keeping selection metadata in a
    /// separate non-semantic field.
    #[must_use]
    pub fn with_outcome<'a, Outcome>(
        self,
        outcome: Outcome,
    ) -> PlannedRunOutcome<'a, Evaluator, Outcome, Refusal> {
        PlannedRunOutcome {
            outcome,
            selected: self,
            marker: std::marker::PhantomData,
        }
    }
}

impl<Evaluator, Prepared, Refusal> SelectedExecutionPlan<Evaluator, Prepared, Refusal> {
    /// Separate provenance from route-specific prepared state.
    #[must_use]
    pub fn into_record_and_prepared(self) -> (PlanSelectionRecord<Evaluator, Refusal>, Prepared) {
        (
            PlanSelectionRecord {
                request: self.request,
                actual: self.actual,
                attempts: self.attempts,
            },
            self.prepared,
        )
    }
}

/// Why no whole-run plan was selected.
#[derive(Debug)]
pub enum PlanSelectionFailure<Evaluator, Refusal, Stop> {
    /// The same plan was provided as both primary and alternate.
    InvalidAlternate {
        /// The invalid original request.
        request: ExecutionPlanRequest<Evaluator>,
    },
    /// Every attempted plan returned an eligible preflight refusal.
    Refused {
        /// The original request.
        request: ExecutionPlanRequest<Evaluator>,
        /// Primary then alternate, when supplied.
        attempts: Vec<PlanAttempt<Evaluator, Refusal>>,
    },
    /// A terminal typed refusal stopped selection without an alternate.
    TerminalRefusal {
        /// The original request.
        request: ExecutionPlanRequest<Evaluator>,
        /// Attempts up to and including the terminal refusal.
        attempts: Vec<PlanAttempt<Evaluator, Refusal>>,
    },
    /// A preparation limit, cancellation, or fault stopped selection.
    PreparationStopped {
        /// The original request.
        request: ExecutionPlanRequest<Evaluator>,
        /// Attempts up to and including the stopped preparation.
        attempts: Vec<PlanAttempt<Evaluator, Refusal>>,
        /// The plan whose preparation stopped.
        plan: ExecutionPlan<Evaluator>,
        /// The route's existing typed prepare failure.
        stop: Stop,
    },
}

/// Descriptor for the next logical stop slot under the single accounting.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PendingStopDescriptor<Location, PaidPrefix> {
    /// The next 1-based logical slot that would be charged.
    pub next_slot: NonZeroU64,
    /// The checked source location fixed when the preceding slot was granted.
    pub location: Location,
    /// The logical accounting snapshot paid through the preceding slot.
    pub paid_prefix: PaidPrefix,
}

impl<Location, PaidPrefix> PendingStopDescriptor<Location, PaidPrefix> {
    /// Construct the pending stop descriptor for the next logical slot.
    #[must_use]
    pub fn new(next_slot: u64, location: Location, paid_prefix: PaidPrefix) -> Option<Self> {
        Some(Self {
            next_slot: NonZeroU64::new(next_slot)?,
            location,
            paid_prefix,
        })
    }
}

/// A positive FR-1055 interpreter-audit sample count.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AuditSampleCount(NonZeroU64);

/// Why an audit sample request cannot be admitted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AuditSampleRefusal {
    /// The request omitted its required audit count.
    Missing,
    /// Zero would disable the requested interpreter audit.
    Zero,
    /// The requested count exceeds a known eligible sample count.
    ExceedsAvailable {
        /// Requested distinct audit samples per test.
        requested: u64,
        /// Eligible merged samples available for the test.
        available: u64,
    },
}

impl AuditSampleCount {
    /// Admit an explicit positive request. Omission and zero are refused,
    /// including for interpreter-only runs.
    pub fn from_option(requested: Option<u64>) -> Result<Self, AuditSampleRefusal> {
        match requested {
            None => Err(AuditSampleRefusal::Missing),
            Some(0) => Err(AuditSampleRefusal::Zero),
            Some(value) => NonZeroU64::new(value)
                .map(Self)
                .ok_or(AuditSampleRefusal::Zero),
        }
    }

    /// Requested distinct audit samples for each test.
    #[must_use]
    pub const fn get(self) -> u64 {
        self.0.get()
    }

    /// Check a fixed-N upper bound before sampling starts.
    pub fn check_fixed_n(self, available: u64) -> Result<(), AuditSampleRefusal> {
        self.check_available(available)
    }

    /// Check the canonical merged sample count before publishing a result
    /// when N was not known before the run.
    pub fn check_merged_n(self, available: u64) -> Result<(), AuditSampleRefusal> {
        self.check_available(available)
    }

    fn check_available(self, available: u64) -> Result<(), AuditSampleRefusal> {
        if self.get() > available {
            Err(AuditSampleRefusal::ExceedsAvailable {
                requested: self.get(),
                available,
            })
        } else {
            Ok(())
        }
    }
}

/// Per-worker preparation result. Prepared values may be `!Send`: the factory
/// creates, uses, and drops them inside their worker thread.
#[derive(Debug)]
pub enum WorkerPreparationError<Refusal, Stop> {
    /// An eligible preflight refusal that can select the caller's alternate.
    EligibleRefusal(Refusal),
    /// The requested worker slot is unavailable; this is an eligible
    /// capability refusal for the caller-selected alternate.
    Unavailable,
    /// A terminal request or semantic admission refusal.
    TerminalRefusal(Refusal),
    /// A prepare limit, cancellation, or fault; never eligible for fallback.
    Stopped(Stop),
    /// The worker panicked before it reported readiness.
    Panicked,
}

/// Factory invoked inside each worker before the run may begin.
pub trait WorkerPreparationFactory: Send + Sync {
    /// Prepared value kept local to its worker; it need not be `Send` or `Sync`.
    type Prepared;
    /// Eligible or terminal typed refusal payload.
    type Refusal: Send;
    /// Terminal prepare stop payload.
    type Stop: Send;

    /// Prepare this worker's state before the cohort readiness barrier.
    fn prepare_worker(
        &self,
        worker: usize,
    ) -> Result<Self::Prepared, WorkerPreparationError<Self::Refusal, Self::Stop>>;
}

/// One worker's all-ready status.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WorkerReadiness {
    /// Zero-based worker index.
    pub worker: usize,
    /// Whether preparation completed before any worker began running.
    pub ready: bool,
}

/// A failed worker's typed preflight result.
#[derive(Debug)]
pub struct WorkerPreparationFailure<Refusal, Stop> {
    /// Zero-based worker index.
    pub worker: usize,
    /// The typed refusal or stop.
    pub error: WorkerPreparationError<Refusal, Stop>,
}

/// Cohort failure before work begins. Successful prepared values have already
/// been dropped in their owning workers.
#[derive(Debug)]
pub struct WorkerCohortFailure<Refusal, Stop> {
    /// Readiness observations in worker order.
    pub readiness: Vec<WorkerReadiness>,
    /// Typed failures in worker order.
    pub failures: Vec<WorkerPreparationFailure<Refusal, Stop>>,
}

impl<Refusal, Stop> WorkerCohortFailure<Refusal, Stop> {
    /// Whether every failure permits trying the caller-selected alternate.
    #[must_use]
    pub fn permits_alternate(&self) -> bool {
        !self.failures.is_empty()
            && self.failures.iter().all(|failure| {
                matches!(
                    &failure.error,
                    WorkerPreparationError::EligibleRefusal(_)
                        | WorkerPreparationError::Unavailable
                )
            })
    }
}

/// A worker's post-selection result. Failures never select a new plan; the
/// route decides whether a failed slot belongs to the committed prefix.
#[derive(Debug)]
pub enum WorkerRunFailure<Failure> {
    /// The worker's normal typed execution failure.
    Failed(Failure),
    /// The worker panicked while running.
    Panicked,
}

/// Eligible worker-cohort refusal retained in plan provenance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WorkerPlanRefusal<Refusal> {
    /// Route-specific backend or worker capability refusal.
    Refused(Refusal),
    /// A requested worker could not be started or made ready.
    WorkerUnavailable,
}

/// Terminal failure while preparing a scoped worker cohort.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WorkerPlanStop<Stop> {
    /// The worker's typed preparation stop.
    Stopped(Stop),
    /// A worker panicked before it reported readiness.
    Panicked,
}

/// Result from a worker after the all-ready barrier released the cohort.
#[derive(Debug)]
pub struct WorkerRunResult<Output, Failure> {
    /// Zero-based worker index.
    pub worker: usize,
    /// The worker's result or typed post-selection failure.
    pub result: Result<Output, WorkerRunFailure<Failure>>,
}

/// All workers that passed preflight, with their outputs.
#[derive(Debug)]
pub struct WorkerCohort<Output, Failure> {
    /// Every worker was ready before any result was produced.
    pub readiness: Vec<WorkerReadiness>,
    /// Results ordered by worker index.
    pub results: Vec<WorkerRunResult<Output, Failure>>,
}

/// An all-ready worker cohort held behind the selection gate. Worker-local
/// prepared values remain inside their owner threads and may be `!Send`.
pub struct PreparedWorkerCohort<Output, Failure> {
    /// Every worker completed preparation before the cohort was returned.
    pub readiness: Vec<WorkerReadiness>,
    controls: Option<Vec<mpsc::Sender<bool>>>,
    results: Option<mpsc::Receiver<WorkerResultMessage<Output, Failure>>>,
    joins: Option<Vec<thread::JoinHandle<()>>>,
}

impl<Output: Send + 'static, Failure: Send + 'static> PreparedWorkerCohort<Output, Failure> {
    /// Release all workers to run under the already selected plan.
    pub fn run(mut self) -> WorkerCohort<Output, Failure> {
        let controls = self.controls.take().unwrap_or_default();
        let results = self.results.take().expect("uncommitted worker results");
        let joins = self.joins.take().unwrap_or_default();
        for control in controls {
            let _ = control.send(true);
        }
        let mut results = results
            .into_iter()
            .map(|message| match message {
                WorkerResultMessage::Result(worker, result) => WorkerRunResult { worker, result },
            })
            .collect::<Vec<_>>();
        results.sort_by_key(|result| result.worker);
        for join in joins {
            let _ = join.join();
        }
        WorkerCohort {
            readiness: self.readiness.clone(),
            results,
        }
    }

    /// Abort this plan attempt and drop prepared values on their worker
    /// threads. This is also what happens when selector preflight drops it.
    pub fn abort(mut self) {
        self.abort_inner();
    }
}

impl<Output, Failure> PreparedWorkerCohort<Output, Failure> {
    fn abort_inner(&mut self) {
        if let Some(controls) = self.controls.take() {
            for control in controls {
                let _ = control.send(false);
            }
        }
        if let Some(joins) = self.joins.take() {
            for join in joins {
                let _ = join.join();
            }
        }
        self.results.take();
    }
}

impl<Output, Failure> Drop for PreparedWorkerCohort<Output, Failure> {
    fn drop(&mut self) {
        self.abort_inner();
    }
}

enum WorkerReadyMessage<Refusal, Stop> {
    Ready(usize),
    Failed(usize, WorkerPreparationError<Refusal, Stop>),
}

enum WorkerResultMessage<Output, Failure> {
    Result(usize, Result<Output, WorkerRunFailure<Failure>>),
}

/// Prepare every worker and return with successful prepared values waiting
/// behind the plan-selection gate. Drop or [`PreparedWorkerCohort::abort`] it
/// on an eligible refusal; call [`PreparedWorkerCohort::run`] only after the
/// shared selector commits the plan.
#[implements("FR-1054-AC-2")]
pub fn prepare_worker_cohort<Factory, Run, Output, Failure>(
    factory: Factory,
    workers: NonZeroUsize,
    run: Run,
) -> Result<
    PreparedWorkerCohort<Output, Failure>,
    WorkerCohortFailure<Factory::Refusal, Factory::Stop>,
>
where
    Factory: WorkerPreparationFactory + 'static,
    Run: Fn(usize, Factory::Prepared) -> Result<Output, Failure> + Send + Sync + 'static,
    Output: Send + 'static,
    Failure: Send + 'static,
    Factory::Refusal: 'static,
    Factory::Stop: 'static,
{
    let factory = Arc::new(factory);
    let run = Arc::new(run);
    let (ready_sender, ready_receiver) = mpsc::channel();
    let (result_sender, results) = mpsc::channel();
    let mut controls = Vec::with_capacity(workers.get());
    let mut joins = Vec::with_capacity(workers.get());
    for worker in 0..workers.get() {
        let factory = Arc::clone(&factory);
        let run = Arc::clone(&run);
        let ready_sender = ready_sender.clone();
        let result_sender = result_sender.clone();
        let (control_sender, control_receiver) = mpsc::channel();
        controls.push(control_sender);
        joins.push(thread::spawn(move || {
            let prepared = match catch_unwind(AssertUnwindSafe(|| factory.prepare_worker(worker))) {
                Ok(Ok(prepared)) => {
                    let _ = ready_sender.send(WorkerReadyMessage::Ready(worker));
                    prepared
                }
                Ok(Err(error)) => {
                    let _ = ready_sender.send(WorkerReadyMessage::Failed(worker, error));
                    let _ = control_receiver.recv();
                    return;
                }
                Err(_) => {
                    let _ = ready_sender.send(WorkerReadyMessage::Failed(
                        worker,
                        WorkerPreparationError::Panicked,
                    ));
                    let _ = control_receiver.recv();
                    return;
                }
            };
            if control_receiver.recv() != Ok(true) {
                drop(prepared);
                return;
            }
            let result = match catch_unwind(AssertUnwindSafe(|| run(worker, prepared))) {
                Ok(Ok(output)) => Ok(output),
                Ok(Err(error)) => Err(WorkerRunFailure::Failed(error)),
                Err(_) => Err(WorkerRunFailure::Panicked),
            };
            let _ = result_sender.send(WorkerResultMessage::Result(worker, result));
        }));
    }
    drop(ready_sender);
    drop(result_sender);

    let mut messages = (0..workers.get())
        .filter_map(|_| ready_receiver.recv().ok())
        .collect::<Vec<_>>();
    messages.sort_by_key(|message| match message {
        WorkerReadyMessage::Ready(worker) | WorkerReadyMessage::Failed(worker, _) => *worker,
    });
    let readiness = messages
        .iter()
        .map(|message| WorkerReadiness {
            worker: match message {
                WorkerReadyMessage::Ready(worker) | WorkerReadyMessage::Failed(worker, _) => {
                    *worker
                }
            },
            ready: matches!(message, WorkerReadyMessage::Ready(_)),
        })
        .collect::<Vec<_>>();
    let failures = messages
        .into_iter()
        .filter_map(|message| match message {
            WorkerReadyMessage::Failed(worker, error) => {
                Some(WorkerPreparationFailure { worker, error })
            }
            WorkerReadyMessage::Ready(_) => None,
        })
        .collect::<Vec<_>>();
    if !failures.is_empty() {
        for control in controls {
            let _ = control.send(false);
        }
        for join in joins {
            let _ = join.join();
        }
        return Err(WorkerCohortFailure {
            readiness,
            failures,
        });
    }
    Ok(PreparedWorkerCohort {
        readiness,
        controls: Some(controls),
        results: Some(results),
        joins: Some(joins),
    })
}

/// Prepare every worker, release the complete ready cohort, and collect the
/// resulting worker outputs.
pub fn prepare_and_run_workers<Factory, Output, Failure>(
    factory: Factory,
    workers: NonZeroUsize,
    run: impl Fn(usize, Factory::Prepared) -> Result<Output, Failure> + Send + Sync + 'static,
) -> Result<WorkerCohort<Output, Failure>, WorkerCohortFailure<Factory::Refusal, Factory::Stop>>
where
    Factory: WorkerPreparationFactory + 'static,
    Output: Send + 'static,
    Failure: Send + 'static,
    Factory::Refusal: 'static,
    Factory::Stop: 'static,
{
    Ok(prepare_worker_cohort(factory, workers, run)?.run())
}

/// The request's positive interpreter-audit count for EN-4.

/// Select and prepare one plan for a whole run.
///
/// `preflight` must validate every reachable checked entry and every worker
/// required by a route. It must classify only missing implementations,
/// eligible unsupported capabilities, and eligible host-resource refusals as
/// [`PlanPreflight::EligibleRefusal`]. Semantic admission refusals are
/// terminal. Preparation limits, cancellation, and faults are
/// [`PlanPreflight::PreparationStopped`] and never permit an alternate.
///
/// The callback is invoked for the primary first. The alternate is invoked
/// only after an eligible primary refusal, and at most once. The selected
/// prepared value is returned with request and attempt metadata; callers keep
/// this metadata outside semantic outcome and qualification identity.
#[implements("FR-1054-AC-3")]
pub fn select_execution_plan<Evaluator, Prepared, Refusal, Stop>(
    request: ExecutionPlanRequest<Evaluator>,
    mut preflight: impl FnMut(ExecutionPlan<Evaluator>) -> PlanPreflight<Prepared, Refusal, Stop>,
) -> Result<
    SelectedExecutionPlan<Evaluator, Prepared, Refusal>,
    PlanSelectionFailure<Evaluator, Refusal, Stop>,
>
where
    Evaluator: Copy + Eq,
{
    if request.alternate == Some(request.primary) {
        return Err(PlanSelectionFailure::InvalidAlternate { request });
    }

    let mut attempts = Vec::with_capacity(2);
    let primary = request.primary;
    match preflight(primary) {
        PlanPreflight::Ready(prepared) => {
            attempts.push(PlanAttempt {
                plan: primary,
                outcome: PlanAttemptOutcome::Selected,
            });
            Ok(SelectedExecutionPlan {
                request,
                actual: primary,
                attempts,
                prepared,
            })
        }
        PlanPreflight::EligibleRefusal(refusal) => {
            attempts.push(PlanAttempt {
                plan: primary,
                outcome: PlanAttemptOutcome::EligibleRefusal(refusal),
            });
            let Some(alternate) = request.alternate else {
                return Err(PlanSelectionFailure::Refused { request, attempts });
            };
            match preflight(alternate) {
                PlanPreflight::Ready(prepared) => {
                    attempts.push(PlanAttempt {
                        plan: alternate,
                        outcome: PlanAttemptOutcome::Selected,
                    });
                    Ok(SelectedExecutionPlan {
                        request,
                        actual: alternate,
                        attempts,
                        prepared,
                    })
                }
                PlanPreflight::EligibleRefusal(refusal) => {
                    attempts.push(PlanAttempt {
                        plan: alternate,
                        outcome: PlanAttemptOutcome::EligibleRefusal(refusal),
                    });
                    Err(PlanSelectionFailure::Refused { request, attempts })
                }
                PlanPreflight::TerminalRefusal(refusal) => {
                    attempts.push(PlanAttempt {
                        plan: alternate,
                        outcome: PlanAttemptOutcome::TerminalRefusal(refusal),
                    });
                    Err(PlanSelectionFailure::TerminalRefusal { request, attempts })
                }
                PlanPreflight::PreparationStopped(stop) => {
                    attempts.push(PlanAttempt {
                        plan: alternate,
                        outcome: PlanAttemptOutcome::PreparationStopped,
                    });
                    Err(PlanSelectionFailure::PreparationStopped {
                        request,
                        attempts,
                        plan: alternate,
                        stop,
                    })
                }
            }
        }
        PlanPreflight::TerminalRefusal(refusal) => {
            attempts.push(PlanAttempt {
                plan: primary,
                outcome: PlanAttemptOutcome::TerminalRefusal(refusal),
            });
            Err(PlanSelectionFailure::TerminalRefusal { request, attempts })
        }
        PlanPreflight::PreparationStopped(stop) => {
            attempts.push(PlanAttempt {
                plan: primary,
                outcome: PlanAttemptOutcome::PreparationStopped,
            });
            Err(PlanSelectionFailure::PreparationStopped {
                request,
                attempts,
                plan: primary,
                stop,
            })
        }
    }
}

/// Select a whole-run plan, prepare every worker locally, and run only after
/// the complete cohort is ready. Prepared values may be `!Send` and never
/// leave their worker. Borrowed route inputs are supported because both
/// closures run inside a scoped-thread session.
#[implements("FR-1054-AC-2", "FR-1054-AC-3")]
pub fn select_and_run_workers<Evaluator, Prepared, Refusal, Stop, Output, Failure>(
    request: ExecutionPlanRequest<Evaluator>,
    workers: NonZeroUsize,
    prepare: impl Fn(
            ExecutionPlan<Evaluator>,
            usize,
        ) -> Result<Prepared, WorkerPreparationError<Refusal, Stop>>
        + Sync,
    run: impl Fn(ExecutionPlan<Evaluator>, usize, Prepared) -> Result<Output, Failure> + Sync,
) -> Result<
    SelectedExecutionPlan<Evaluator, WorkerCohort<Output, Failure>, WorkerPlanRefusal<Refusal>>,
    PlanSelectionFailure<Evaluator, WorkerPlanRefusal<Refusal>, WorkerPlanStop<Stop>>,
>
where
    Evaluator: Copy + Eq + Send,
    Refusal: Clone + Send,
    Stop: Clone + Send,
    Output: Send,
    Failure: Send,
{
    select_execution_plan(request, |plan| {
        let cohort = std::thread::scope(|scope| {
            let (ready_sender, ready_receiver) = mpsc::channel();
            let (result_sender, result_receiver) = mpsc::channel();
            let mut controls = Vec::with_capacity(workers.get());
            let mut joins = Vec::with_capacity(workers.get());

            for worker in 0..workers.get() {
                let (control_sender, control_receiver) = mpsc::channel();
                controls.push(control_sender);
                let worker_ready_sender = ready_sender.clone();
                let result_sender = result_sender.clone();
                let prepare = &prepare;
                let run = &run;
                let spawn = thread::Builder::new()
                    .name(format!("fsl-plan-worker-{worker}"))
                    .spawn_scoped(scope, move || {
                        let prepared = match catch_unwind(AssertUnwindSafe(|| {
                            prepare(plan, worker)
                        })) {
                            Ok(Ok(prepared)) => {
                                let _ = worker_ready_sender.send(WorkerReadyMessage::Ready(worker));
                                prepared
                            }
                            Ok(Err(error)) => {
                                let _ = worker_ready_sender
                                    .send(WorkerReadyMessage::Failed(worker, error));
                                let _ = control_receiver.recv();
                                return;
                            }
                            Err(_) => {
                                let _ = worker_ready_sender.send(WorkerReadyMessage::Failed(
                                    worker,
                                    WorkerPreparationError::Panicked,
                                ));
                                let _ = control_receiver.recv();
                                return;
                            }
                        };
                        if control_receiver.recv() != Ok(true) {
                            drop(prepared);
                            return;
                        }
                        let result =
                            match catch_unwind(AssertUnwindSafe(|| run(plan, worker, prepared))) {
                                Ok(Ok(output)) => Ok(output),
                                Ok(Err(error)) => Err(WorkerRunFailure::Failed(error)),
                                Err(_) => Err(WorkerRunFailure::Panicked),
                            };
                        let _ = result_sender.send(WorkerResultMessage::Result(worker, result));
                    });
                match spawn {
                    Ok(join) => joins.push(join),
                    Err(_) => {
                        let _ = ready_sender.send(WorkerReadyMessage::Failed(
                            worker,
                            WorkerPreparationError::Unavailable,
                        ));
                    }
                }
            }
            drop(ready_sender);
            drop(result_sender);

            let mut messages = (0..workers.get())
                .filter_map(|_| ready_receiver.recv().ok())
                .collect::<Vec<_>>();
            messages.sort_by_key(|message| match message {
                WorkerReadyMessage::Ready(worker) | WorkerReadyMessage::Failed(worker, _) => {
                    *worker
                }
            });
            let readiness = messages
                .iter()
                .map(|message| WorkerReadiness {
                    worker: match message {
                        WorkerReadyMessage::Ready(worker)
                        | WorkerReadyMessage::Failed(worker, _) => *worker,
                    },
                    ready: matches!(message, WorkerReadyMessage::Ready(_)),
                })
                .collect::<Vec<_>>();
            let failures = messages
                .into_iter()
                .filter_map(|message| match message {
                    WorkerReadyMessage::Failed(worker, error) => {
                        Some(WorkerPreparationFailure { worker, error })
                    }
                    WorkerReadyMessage::Ready(_) => None,
                })
                .collect::<Vec<_>>();
            if !failures.is_empty() {
                for control in controls {
                    let _ = control.send(false);
                }
                for join in joins {
                    let _ = join.join();
                }
                return Err(WorkerCohortFailure {
                    readiness,
                    failures,
                });
            }

            for control in controls {
                let _ = control.send(true);
            }
            let mut results = result_receiver
                .into_iter()
                .map(|message| match message {
                    WorkerResultMessage::Result(worker, result) => {
                        WorkerRunResult { worker, result }
                    }
                })
                .collect::<Vec<_>>();
            results.sort_by_key(|result| result.worker);
            for join in joins {
                let _ = join.join();
            }
            Ok(WorkerCohort { readiness, results })
        });

        match cohort {
            Ok(cohort) => PlanPreflight::Ready(cohort),
            Err(cohort) => cohort_preflight_failure(&cohort.failures),
        }
    })
}

fn cohort_preflight_failure<Prepared, Refusal: Clone, Stop: Clone>(
    failures: &[WorkerPreparationFailure<Refusal, Stop>],
) -> PlanPreflight<Prepared, WorkerPlanRefusal<Refusal>, WorkerPlanStop<Stop>> {
    if let Some(stopped) = failures.iter().find_map(|failure| match &failure.error {
        WorkerPreparationError::Stopped(stop) => Some(WorkerPlanStop::Stopped(stop.clone())),
        WorkerPreparationError::Panicked => Some(WorkerPlanStop::Panicked),
        _ => None,
    }) {
        return PlanPreflight::PreparationStopped(stopped);
    }
    if let Some(refusal) = failures.iter().find_map(|failure| match &failure.error {
        WorkerPreparationError::TerminalRefusal(refusal) => {
            Some(WorkerPlanRefusal::Refused(refusal.clone()))
        }
        _ => None,
    }) {
        return PlanPreflight::TerminalRefusal(refusal);
    }
    let refusal = failures
        .iter()
        .find_map(|failure| match &failure.error {
            WorkerPreparationError::EligibleRefusal(refusal) => {
                Some(WorkerPlanRefusal::Refused(refusal.clone()))
            }
            WorkerPreparationError::Unavailable => Some(WorkerPlanRefusal::WorkerUnavailable),
            _ => None,
        })
        .expect("cohort failure has an eligible refusal or stop");
    PlanPreflight::EligibleRefusal(refusal)
}

/// Keep the coordinator's prepared value and route state on the calling
/// thread. All sibling workers prepare before either callback can run.
/// The caller returns its own result and closes any route queue on exit.
/// The cohort records readiness for all workers and results for siblings.
#[implements("FR-1054-AC-2", "FR-1054-AC-3")]
pub fn select_and_run_workers_on_caller<Evaluator, Prepared, Refusal, Stop, Output, Failure>(
    request: ExecutionPlanRequest<Evaluator>,
    workers: NonZeroUsize,
    prepare: impl Fn(
            ExecutionPlan<Evaluator>,
            usize,
        ) -> Result<Prepared, WorkerPreparationError<Refusal, Stop>>
        + Sync,
    run_caller: impl FnOnce(ExecutionPlan<Evaluator>, Prepared) -> Output,
    run_sibling: impl Fn(ExecutionPlan<Evaluator>, usize, Prepared) -> Result<(), Failure> + Sync,
) -> Result<
    SelectedExecutionPlan<
        Evaluator,
        (Output, WorkerCohort<(), Failure>),
        WorkerPlanRefusal<Refusal>,
    >,
    PlanSelectionFailure<Evaluator, WorkerPlanRefusal<Refusal>, WorkerPlanStop<Stop>>,
>
where
    Evaluator: Copy + Eq + Send,
    Refusal: Clone + Send,
    Stop: Clone + Send,
    Failure: Send,
{
    let mut run_caller = Some(run_caller);
    select_execution_plan(request, |plan| {
        thread::scope(|scope| {
            let (ready_sender, ready_receiver) = mpsc::channel();
            let mut controls = Vec::new();
            let mut joins = Vec::new();
            for worker in 1..workers.get() {
                let (control_sender, control_receiver) = mpsc::channel();
                let prepared_sender = ready_sender.clone();
                let prepare = &prepare;
                let run_sibling = &run_sibling;
                let spawn = thread::Builder::new()
                    .name(format!("fsl-plan-worker-{worker}"))
                    .spawn_scoped(scope, move || {
                        let prepared =
                            match catch_unwind(AssertUnwindSafe(|| prepare(plan, worker))) {
                                Ok(Ok(prepared)) => prepared,
                                Ok(Err(error)) => {
                                    let _ = prepared_sender
                                        .send(WorkerReadyMessage::Failed(worker, error));
                                    return None;
                                }
                                Err(_) => {
                                    let _ = prepared_sender.send(WorkerReadyMessage::Failed(
                                        worker,
                                        WorkerPreparationError::Panicked,
                                    ));
                                    return None;
                                }
                            };
                        let _ = prepared_sender.send(WorkerReadyMessage::Ready(worker));
                        if control_receiver.recv() != Ok(true) {
                            return None;
                        }
                        let result = match catch_unwind(AssertUnwindSafe(|| {
                            run_sibling(plan, worker, prepared)
                        })) {
                            Ok(Ok(())) => Ok(()),
                            Ok(Err(error)) => Err(WorkerRunFailure::Failed(error)),
                            Err(_) => Err(WorkerRunFailure::Panicked),
                        };
                        Some(WorkerRunResult { worker, result })
                    });
                match spawn {
                    Ok(join) => {
                        controls.push(control_sender);
                        joins.push(join);
                    }
                    Err(_) => {
                        let _ = ready_sender.send(WorkerReadyMessage::Failed(
                            worker,
                            WorkerPreparationError::Unavailable,
                        ));
                    }
                }
            }
            let local = match catch_unwind(AssertUnwindSafe(|| prepare(plan, 0))) {
                Ok(Ok(prepared)) => {
                    let _ = ready_sender.send(WorkerReadyMessage::Ready(0));
                    Some(prepared)
                }
                Ok(Err(error)) => {
                    let _ = ready_sender.send(WorkerReadyMessage::Failed(0, error));
                    None
                }
                Err(_) => {
                    let _ = ready_sender.send(WorkerReadyMessage::Failed(
                        0,
                        WorkerPreparationError::Panicked,
                    ));
                    None
                }
            };
            drop(ready_sender);
            let mut readiness = Vec::with_capacity(workers.get());
            let mut failures = Vec::new();
            for _ in 0..workers.get() {
                match ready_receiver.recv() {
                    Ok(WorkerReadyMessage::Ready(worker)) => readiness.push(WorkerReadiness {
                        worker,
                        ready: true,
                    }),
                    Ok(WorkerReadyMessage::Failed(worker, error)) => {
                        readiness.push(WorkerReadiness {
                            worker,
                            ready: false,
                        });
                        failures.push(WorkerPreparationFailure { worker, error });
                    }
                    Err(_) => break,
                }
            }
            failures.sort_by_key(|failure| failure.worker);
            readiness.sort_by_key(|worker| worker.worker);
            if !failures.is_empty() {
                drop(controls);
                return cohort_preflight_failure(&failures);
            }
            let Some(local) = local else {
                return PlanPreflight::PreparationStopped(WorkerPlanStop::Panicked);
            };
            if readiness.len() != workers.get() {
                return PlanPreflight::PreparationStopped(WorkerPlanStop::Panicked);
            }
            for control in controls {
                let _ = control.send(true);
            }
            let output =
                run_caller
                    .take()
                    .expect("the caller runs once after preparation")(plan, local);
            let results = joins
                .into_iter()
                .filter_map(|join| join.join().expect("worker panics are captured"))
                .collect();
            PlanPreflight::Ready((output, WorkerCohort { readiness, results }))
        })
    })
}

/// Select one plan and prepare each model evaluator on the worker that will
/// use it. Route adapters provide exact reachable-entry sets and a worker
/// callback that consumes local bindings while sharing one route work queue.
#[implements("FR-1054-AC-1", "FR-1054-AC-2", "FR-1054-AC-3")]
pub fn select_model_evaluators<'a, Evaluator, Output, Failure>(
    context: PlanExecutionContext<'a, Evaluator>,
    requirements: &[ModelEvaluationRequirement<'a>],
    workers: NonZeroUsize,
    backend_for: impl Fn(Evaluator) -> ExecutionBackendChoice + Sync,
    route_preflight: impl Fn(ExecutionPlan<Evaluator>) -> PlanPreflight<(), PlanSelectionRefusal, PrepareFailure>
        + Sync,
    run: impl Fn(
            ExecutionPlan<Evaluator>,
            usize,
            Vec<Option<ModelEvaluatorBinding<'a>>>,
        ) -> Result<Output, Failure>
        + Sync,
) -> Result<
    SelectedExecutionPlan<
        Evaluator,
        WorkerCohort<Output, Failure>,
        WorkerPlanRefusal<PlanSelectionRefusal>,
    >,
    PlanSelectionFailure<
        Evaluator,
        WorkerPlanRefusal<PlanSelectionRefusal>,
        WorkerPlanStop<PrepareFailure>,
    >,
>
where
    Evaluator: Copy + Eq + Send,
    Output: Send,
    Failure: Send,
{
    let PlanExecutionContext {
        request,
        backends,
        prepare_limits,
        call_limits,
        cancel,
        ..
    } = context;
    let selected = select_and_run_workers(
        request,
        workers,
        |plan, _worker| {
            prepare_model_bindings(
                requirements,
                backend_for(plan.evaluator),
                route_preflight(plan),
                backends,
                prepare_limits,
                call_limits,
                cancel,
            )
        },
        run,
    )?;
    Ok(selected)
}

/// Select model evaluators for a route whose coordinator must retain
/// caller-owned state, such as borrowed temporal letters. Sibling workers
/// keep their own prepared model bindings on their threads.
#[implements("FR-1054-AC-1", "FR-1054-AC-2", "FR-1054-AC-3")]
pub fn select_model_evaluators_on_caller<'a, Evaluator, Output, Failure>(
    context: PlanExecutionContext<'a, Evaluator>,
    requirements: &[ModelEvaluationRequirement<'a>],
    workers: NonZeroUsize,
    backend_for: impl Fn(Evaluator) -> ExecutionBackendChoice + Sync,
    route_preflight: impl Fn(ExecutionPlan<Evaluator>) -> PlanPreflight<(), PlanSelectionRefusal, PrepareFailure>
        + Sync,
    run_caller: impl FnOnce(ExecutionPlan<Evaluator>, Vec<Option<ModelEvaluatorBinding<'a>>>) -> Output,
    run_sibling: impl Fn(
            ExecutionPlan<Evaluator>,
            usize,
            Vec<Option<ModelEvaluatorBinding<'a>>>,
        ) -> Result<(), Failure>
        + Sync,
) -> Result<
    SelectedExecutionPlan<
        Evaluator,
        (Output, WorkerCohort<(), Failure>),
        WorkerPlanRefusal<PlanSelectionRefusal>,
    >,
    PlanSelectionFailure<
        Evaluator,
        WorkerPlanRefusal<PlanSelectionRefusal>,
        WorkerPlanStop<PrepareFailure>,
    >,
>
where
    Evaluator: Copy + Eq + Send,
    Failure: Send,
{
    let PlanExecutionContext {
        request,
        backends,
        prepare_limits,
        call_limits,
        cancel,
        ..
    } = context;
    select_and_run_workers_on_caller(
        request,
        workers,
        |plan, _worker| {
            prepare_model_bindings(
                requirements,
                backend_for(plan.evaluator),
                route_preflight(plan),
                backends,
                prepare_limits,
                call_limits,
                cancel,
            )
        },
        run_caller,
        run_sibling,
    )
}

fn prepare_model_bindings<'a>(
    requirements: &[ModelEvaluationRequirement<'a>],
    backend: ExecutionBackendChoice,
    route_preflight: PlanPreflight<(), PlanSelectionRefusal, PrepareFailure>,
    backends: &'a SuppliedBackends<'a>,
    prepare_limits: &PrepareLimits,
    call_limits: &CallLimits,
    cancel: &Cancel,
) -> Result<
    Vec<Option<ModelEvaluatorBinding<'a>>>,
    WorkerPreparationError<PlanSelectionRefusal, PrepareFailure>,
> {
    match route_preflight {
        PlanPreflight::EligibleRefusal(refusal) => {
            return Err(WorkerPreparationError::EligibleRefusal(refusal));
        }
        PlanPreflight::TerminalRefusal(refusal) => {
            return Err(WorkerPreparationError::TerminalRefusal(refusal));
        }
        PlanPreflight::PreparationStopped(stop) => {
            return Err(WorkerPreparationError::Stopped(stop));
        }
        PlanPreflight::Ready(()) => {}
    }
    let mut bindings = Vec::with_capacity(requirements.len());
    for requirement in requirements {
        let source = match &requirement.source {
            ModelEvaluationSource::Checked(package) => ModelEvaluationSource::Checked(package),
            ModelEvaluationSource::Bare(package) => {
                if backend == ExecutionBackendChoice::Interpreter {
                    bindings.push(None);
                    continue;
                }
                ModelEvaluationSource::Bare(package)
            }
        };
        match ModelEvaluatorBinding::prepare_source(
            source,
            backend,
            &requirement.entries,
            backends,
            prepare_limits,
            call_limits,
            cancel,
        ) {
            Ok(binding) => bindings.push(Some(binding)),
            Err(ModelEvaluatorBindingFailure::Refused(refusal)) => {
                return Err(WorkerPreparationError::EligibleRefusal(
                    PlanSelectionRefusal::ModelEvaluator(refusal),
                ));
            }
            Err(ModelEvaluatorBindingFailure::Preparation(stop)) => {
                return Err(WorkerPreparationError::Stopped(stop));
            }
            Err(ModelEvaluatorBindingFailure::Admission(_)) => {
                unreachable!("binding preparation does not perform model admission")
            }
        }
    }
    Ok(bindings)
}

#[cfg(test)]
mod tests;
