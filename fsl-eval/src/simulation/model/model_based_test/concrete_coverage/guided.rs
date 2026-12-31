// SPDX-License-Identifier: AGPL-3.0-or-later
//! Guided selection against immutable boundaries of native suite coverage.

use std::collections::BTreeSet;
use std::mem::size_of;
use std::num::NonZeroUsize;
use std::ops::Range;
use std::sync::Arc;
use std::time::{Duration, Instant};

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::{catalog::CatalogCode, selection::DefinitionRef};
use ix_trace_rs::implements;

use super::super::super::prepared_walk::guided::{
    check_cancel as check_probe_cancel, GuidedPaths, GuidedPlan,
};
pub use super::super::super::prepared_walk::guided::{
    GuidedWalkProbeFailure, GuidedWalkProbeLimits,
};
use super::super::super::{
    check_model_bounds, draw_model_sample_with_roots_and_memo, finish_drawn_model_sample_timed,
    prepare_model_initial_states, InitialState, ModelFinding, ModelRunView, ModelSampleError,
    ModelSimState, ModelTrace, ModelTransition, NodeKey, NotSimulated, SampledRuns, ValueType,
    WalkMemo,
};
use super::super::SelectedModelWalk;
use super::catalog::{CatalogEdgeId, CatalogPairId, CoverageIndex, PreparedTransitionCatalog};
use super::supports_explicit_snapshots;
use super::{
    assess_with_remaining, BoundedCoverageClosure, BoundedCoverageError, BoundedCoverageLimits,
    BoundedCoverageReport, ConcreteModelEdge, ConcreteModelPair, CoverageWalk, ModelSystem,
};
use crate::context::EvalContext;
use crate::execution::walk::SampledWalkBackend;
use crate::simulation::{StateKey, StopReason};

/// A finite suite using the native seeded walker and concrete coverage.
pub struct GuidedSuiteRequest<'a> {
    /// Native seeded-walk profile.
    pub sampler: &'a DefinitionRef,
    /// Native deterministic seed.
    pub seed: u64,
    /// Number of canonical candidate positions to examine across all windows.
    pub candidate_cases: usize,
    /// Number of positions sharing one frozen committed coverage set.
    pub window_cases: NonZeroUsize,
    /// Maximum transitions drawn in each candidate walk.
    pub walk_horizon: usize,
    /// Exact coverage-closure horizon and complete-suite limits.
    pub coverage: BoundedCoverageLimits,
}

/// One selected walk drawn by the native seeded sampler.
#[derive(Debug, Eq, PartialEq)]
pub struct GuidedCoverageCase {
    /// Position of this candidate in the prescribed seeded draw sequence.
    pub ordinal: u64,
    /// Exact admitted root of the walk.
    pub initial: StateKey,
    /// Ordered concrete replay evidence, including every successor ordinal.
    pub steps: Vec<Arc<ConcreteModelEdge>>,
    /// The native walk's observed termination.
    pub stopped: StopReason,
}

/// The native suite prefix committed before a window or denominator stopped.
#[derive(Debug)]
pub struct GuidedModelSuite {
    /// Exact bounded feasibility and facts credited from selected native actions.
    pub coverage: BoundedCoverageReport,
    /// Selected cases in fixed logical window order.
    pub selected: Vec<GuidedCoverageCase>,
    /// Selected native traces for the ordinary model-test oracle.
    pub(in crate::simulation::model::model_based_test) selected_models: Vec<SelectedModelWalk>,
    /// Typed interruption, with earlier windows retained.
    pub stopped: Option<GuidedSuiteStop>,
}

#[cfg(feature = "test-support")]
impl GuidedModelSuite {
    /// A settled native trace, for comparison with independent replay in tests.
    pub fn product_test_selected_model(&self, index: usize) -> Option<&ModelTrace> {
        self.selected_models.get(index).map(|walk| &walk.model)
    }
}

/// Direct timings for candidate selection and selected-path settlement.
#[derive(Clone, Copy, Debug, Default)]
pub struct GuidedSuiteTimings {
    /// Native seeded walks and exact score computation over every candidate.
    pub selection: Duration,
    /// Native effect evaluation of selected paths.
    pub effects: Duration,
}

/// The native suite prefix and its separate comparison disposition.
pub struct GuidedWalkProbeReport<E: std::error::Error> {
    /// Native denominator, selected traces and coverage.
    pub suite: GuidedModelSuite,
    /// Entire windows compared against their native ordered replays.
    pub compared_windows: usize,
    /// The comparison failure when it stopped a logical window.
    pub failure: Option<GuidedWalkProbeFailure<E>>,
}

/// Why the suite could not continue to select cases.
#[derive(Debug)]
pub enum GuidedSuiteStop {
    /// The separate bounded denominator was undetermined (see `coverage`).
    Denominator,
    /// The original caller cancellation cause.
    Cancelled(CancelCause),
    /// Bounded output admission denied the selected row of this window.
    ReportBytes(usize),
    /// The native sampler reported a stopped prefix.
    StoppedWalk {
        /// Native seeded case ordinal.
        ordinal: u64,
        /// Original native expansion stop code.
        cause: CatalogCode,
    },
    /// Native sampling or selected-action settlement refused.
    Replay {
        /// Native seeded case ordinal.
        ordinal: u64,
        /// Original native walker failure.
        cause: Box<ModelSampleError>,
    },
    /// Native sampling did not agree with the admitted coordinates or closure.
    InconsistentCase(u64),
    /// The comparison refused this whole window. Its report carries the cause.
    WalkProbe,
}

/// Select one improving path per logical window of prescribed seeded walks.
/// Rank by newly observed consecutive pairs, then newly observed edges, then
/// lowest case ordinal. Every candidate comes from the native seeded walker;
/// only the selected walk executes native effects before its coverage commits.
/// A stopped window contributes no coverage and earlier windows retain theirs.
///
/// # Errors
/// Refuses out-of-scope subjects and oversized candidate admission as for
/// [`super::assess_bounded_model_coverage`].
#[implements("FR-1074-AC-2")]
pub fn run_guided_model_suite(
    system: &ModelSystem<'_>,
    request: GuidedSuiteRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<GuidedModelSuite, BoundedCoverageError> {
    run_guided(system, request, ctx, &mut (), false).map(|(suite, _)| suite)
}

/// Run the native guided suite and return direct stage timings for measurement.
/// Timing excludes exact-denominator closure and does not affect decisions.
#[implements("FR-1074-AC-4")]
pub fn run_guided_model_suite_with_timings(
    system: &ModelSystem<'_>,
    request: GuidedSuiteRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<(GuidedModelSuite, GuidedSuiteTimings), BoundedCoverageError> {
    run_guided(system, request, ctx, &mut (), true)
}

/// Compare an explicitly supplied prepared-walk backend against the native
/// guided suite. The native seeded draw and replay still authenticate every
/// selected transition, successor ordinal and stop. A comparison disagreement
/// withholds the entire logical window and preserves earlier commitments.
///
/// # Errors
/// Returns the ordinary native suite admission failure.
#[implements("FR-1074-AC-1", "FR-1074-AC-2", "FR-1074-AC-3")]
pub fn run_guided_model_suite_with_walk_backend<B: SampledWalkBackend + ?Sized>(
    system: &ModelSystem<'_>,
    request: GuidedSuiteRequest<'_>,
    ctx: &mut EvalContext<'_>,
    limits: GuidedWalkProbeLimits,
    probe_cancel: &Cancel,
    backend: &mut B,
) -> Result<GuidedWalkProbeReport<B::Error>, BoundedCoverageError> {
    let mut verification = VerifyWalk {
        backend,
        limits,
        cancel: probe_cancel,
        plan: VerificationPlan::Unprepared,
        window: None,
        compared_windows: 0,
        failure: None,
    };
    let (suite, _) = run_guided(system, request, ctx, &mut verification, false)?;
    Ok(GuidedWalkProbeReport {
        suite,
        compared_windows: verification.compared_windows,
        failure: verification.failure,
    })
}

trait WindowVerification {
    fn requires_candidate_replay(&self) -> bool {
        false
    }

    fn start(
        &mut self,
        _system: &ModelSystem<'_>,
        _request: &GuidedSuiteRequest<'_>,
        _range: Range<u64>,
        _runs: SampledRuns,
        _ctx: &EvalContext<'_>,
    ) {
    }

    fn observe(&mut self, _ordinal: u64, _trace: &ModelTrace) {}

    fn accept(&mut self) -> bool {
        true
    }
}

impl WindowVerification for () {}

enum VerificationPlan {
    Unprepared,
    Native,
    Prepared(GuidedPlan),
}

struct VerifyWalk<'a, B: SampledWalkBackend + ?Sized> {
    backend: &'a mut B,
    limits: GuidedWalkProbeLimits,
    cancel: &'a Cancel,
    plan: VerificationPlan,
    window: Option<Result<GuidedPaths, GuidedWalkProbeFailure<B::Error>>>,
    compared_windows: usize,
    failure: Option<GuidedWalkProbeFailure<B::Error>>,
}

impl<B: SampledWalkBackend + ?Sized> WindowVerification for VerifyWalk<'_, B> {
    fn requires_candidate_replay(&self) -> bool {
        true
    }

    fn start(
        &mut self,
        system: &ModelSystem<'_>,
        request: &GuidedSuiteRequest<'_>,
        range: Range<u64>,
        runs: SampledRuns,
        ctx: &EvalContext<'_>,
    ) {
        self.window = None;
        if self.cancel == ctx.bounds().cancel() {
            self.window = Some(Err(GuidedWalkProbeFailure::SharedCancel));
            return;
        }
        if matches!(self.plan, VerificationPlan::Unprepared) {
            if !supports_explicit_snapshots(system) {
                self.plan = VerificationPlan::Native;
                return;
            }
            self.plan = GuidedPlan::prepare(
                system,
                request.coverage.position_limit,
                request.sampler,
                runs,
                self.limits,
                ctx,
                self.cancel,
            )
            .map_or(VerificationPlan::Native, VerificationPlan::Prepared);
            if let Err(cancel) = check_probe_cancel(self.cancel) {
                self.window = Some(Err(cancel));
                return;
            }
        }
        if let VerificationPlan::Prepared(plan) = &self.plan {
            self.window = plan
                .stage(runs, range, self.limits, ctx, self.cancel, self.backend)
                .transpose();
        }
    }

    fn observe(&mut self, ordinal: u64, trace: &ModelTrace) {
        if let (VerificationPlan::Prepared(plan), Some(Ok(paths))) = (&self.plan, &self.window) {
            if let Err(error) = plan.check(paths, ordinal, trace) {
                self.window = Some(Err(error));
            }
        }
    }

    fn accept(&mut self) -> bool {
        let Some(window) = self.window.take() else {
            return true;
        };
        match check_probe_cancel(self.cancel).and(window) {
            Ok(_) => {
                self.compared_windows += 1;
                true
            }
            Err(error) => {
                self.failure = Some(error);
                false
            }
        }
    }
}

fn run_guided(
    system: &ModelSystem<'_>,
    request: GuidedSuiteRequest<'_>,
    ctx: &mut EvalContext<'_>,
    verification: &mut impl WindowVerification,
    measure_timings: bool,
) -> Result<(GuidedModelSuite, GuidedSuiteTimings), BoundedCoverageError> {
    let count =
        u64::try_from(request.candidate_cases).map_err(|_| BoundedCoverageError::SuitePathLimit)?;
    let window = u64::try_from(request.window_cases.get())
        .map_err(|_| BoundedCoverageError::SuitePathLimit)?;
    let worst_steps = request.candidate_cases.checked_mul(request.walk_horizon);
    if request.candidate_cases > request.coverage.max_suite_paths {
        return Err(BoundedCoverageError::SuitePathLimit);
    }
    if worst_steps.is_none_or(|steps| steps > request.coverage.max_suite_steps) {
        return Err(BoundedCoverageError::SuiteStepLimit);
    }
    let mut walk = CoverageWalk::new();
    let (coverage, mut remaining) =
        assess_with_remaining(system, &[], request.coverage, &mut walk, ctx)?;
    let mut suite = GuidedModelSuite {
        stopped: match coverage.closure {
            BoundedCoverageClosure::ClosedWithinBound => None,
            BoundedCoverageClosure::Undetermined(_) => Some(GuidedSuiteStop::Denominator),
        },
        coverage,
        selected: Vec::new(),
        selected_models: Vec::new(),
    };
    let mut timings = GuidedSuiteTimings::default();
    if suite.stopped.is_some() {
        return Ok((suite, timings));
    }
    let preparation_started = measure_timings.then(Instant::now);
    let root_domains = if suite.stopped.is_none() && request.candidate_cases > 0 {
        match check_model_bounds(system, request.coverage.position_limit, ctx)
            .and_then(|()| system.rooted_domains(ctx).map_err(NotSimulated::from))
        {
            Ok(root_domains) => Some(root_domains),
            Err(cause) => {
                suite.stopped = Some(preparation_stop(ctx, cause));
                None
            }
        }
    } else {
        None
    };
    // A zero-horizon closure has not admitted roots. Otherwise the sampler
    // starts from the very states that produced the cached closure rows.
    if walk.initial.is_none() && root_domains.is_some() && !system.initial_domain {
        match prepare_model_initial_states(system, ctx) {
            Ok(initial) => walk.initial = Some(initial),
            Err(cause) => {
                suite.stopped = Some(preparation_stop(ctx, cause));
            }
        }
    }
    let roots = root_domains
        .as_ref()
        .map(|root_domains| {
            root_domains
                .iter()
                .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    if let Some(started) = preparation_started {
        timings.selection += started.elapsed();
    }
    let catalog = PreparedTransitionCatalog::from_parts(
        &suite.coverage.feasible_edges,
        &suite.coverage.feasible_pairs,
        &suite.coverage.outgoing,
    )
    .map_err(|_| BoundedCoverageError::ClosureInconsistent)?;
    let mut coverage_index = CoverageIndex::empty(&catalog);
    let mut start = 0_u64;
    let runs = SampledRuns {
        seed: request.seed,
        samples: count,
        max_steps: request.walk_horizon,
    };
    while start < count && suite.stopped.is_none() {
        let end = start.saturating_add(window).min(count);
        let range = start..end;
        verification.start(system, &request, range.clone(), runs, ctx);
        let selected = select_window(
            system,
            &request,
            &roots,
            walk.initial.as_deref(),
            range,
            count,
            &suite.coverage,
            &catalog,
            &coverage_index,
            verification,
            &walk.memo,
            &mut timings,
            measure_timings,
            ctx,
        );
        if selected.is_ok() && !verification.accept() {
            suite.stopped = Some(GuidedSuiteStop::WalkProbe);
            break;
        }
        match selected {
            Ok(Some(candidate)) => {
                if !candidate.commit(
                    &mut suite.coverage.observed_edges,
                    &mut suite.coverage.observed_pairs,
                    &mut suite.selected,
                    &mut suite.selected_models,
                    &mut remaining,
                    &catalog,
                    &mut coverage_index,
                ) {
                    suite.stopped = Some(GuidedSuiteStop::ReportBytes(
                        request.coverage.max_report_bytes,
                    ));
                }
            }
            Ok(None) => {}
            Err(stop) => suite.stopped = Some(stop),
        }
        start = end;
    }
    Ok((suite, timings))
}

fn preparation_stop(ctx: &EvalContext<'_>, cause: impl Into<ModelSampleError>) -> GuidedSuiteStop {
    ctx.bounds().cancel().cause().map_or_else(
        || GuidedSuiteStop::Replay {
            ordinal: 0,
            cause: Box::new(cause.into()),
        },
        GuidedSuiteStop::Cancelled,
    )
}

fn check_cancel(ctx: &EvalContext<'_>) -> Result<(), GuidedSuiteStop> {
    ctx.bounds()
        .cancel()
        .cause()
        .map_or(Ok(()), |cause| Err(GuidedSuiteStop::Cancelled(cause)))
}

#[implements("FR-1074-AC-2", "FR-1074-AC-3", "FR-1074-AC-4")]
fn select_window<'s, 'a>(
    system: &'s ModelSystem<'a>,
    request: &GuidedSuiteRequest<'_>,
    roots: &[(NodeKey, Vec<u32>, &ValueType)],
    prepared_initial: Option<&[InitialState<ModelSimState>]>,
    range: Range<u64>,
    count: u64,
    snapshot: &BoundedCoverageReport,
    catalog: &PreparedTransitionCatalog<'_>,
    coverage_index: &CoverageIndex,
    verification: &mut impl WindowVerification,
    memo: &WalkMemo,
    timings: &mut GuidedSuiteTimings,
    measure_timings: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ReplayedCandidate>, GuidedSuiteStop> {
    let mut best_drawn = None::<DrawnCandidate<'s, 'a>>;
    let verify_candidates = verification.requires_candidate_replay();
    // The ordinary route ranks the native draw's concrete transition facts
    // and settles only the selected trace. Explicit comparison callers opt in
    // to candidate replay through `WindowVerification`.
    for ordinal in range {
        let selection_started = measure_timings.then(Instant::now);
        check_cancel(ctx)?;
        let mut drawn_states = (!verify_candidates && prepared_initial.is_some()).then(Vec::new);
        let (view, trace) = draw_model_sample_with_roots_and_memo(
            system,
            request.coverage.position_limit,
            request.sampler,
            (request.seed, ordinal),
            request.walk_horizon,
            None,
            Some(memo),
            roots,
            prepared_initial,
            drawn_states.as_mut(),
            ctx,
        )
        .map_err(|cause| GuidedSuiteStop::Replay {
            ordinal,
            cause: Box::new(cause),
        })?;
        check_cancel(ctx)?;
        if let Some(started) = selection_started {
            timings.selection += started.elapsed();
        }
        let score_started = measure_timings.then(Instant::now);
        let score = CandidateScore::over(ordinal, &trace, snapshot, catalog, coverage_index)?;
        if let Some(started) = score_started {
            timings.selection += started.elapsed();
        }
        if verify_candidates {
            let (replayed, finish_timings) =
                finish_drawn_model_sample_timed(system, view, trace, None, ctx, measure_timings)
                    .map_err(|cause| GuidedSuiteStop::Replay {
                        ordinal,
                        cause: Box::new(cause),
                    })?;
            timings.effects += finish_timings.effects;
            verification.observe(ordinal, &replayed);
            let candidate = ReplayedCandidate::from_score(score, replayed)?;
            if candidate.gain() > (0, 0)
                && best_drawn
                    .as_ref()
                    .is_none_or(|prior| candidate.gain() > prior.score.gain())
            {
                best_drawn = Some(DrawnCandidate::replayed(candidate));
            }
        } else if score.gain() > (0, 0)
            && best_drawn
                .as_ref()
                .is_none_or(|prior| score.gain() > prior.score.gain())
        {
            best_drawn = Some(DrawnCandidate {
                view: Some(view),
                trace: Some(trace),
                drawn_states,
                score,
                replayed: None,
            });
        }
    }
    check_cancel(ctx)?;
    let Some(best) = best_drawn else {
        return Ok(None);
    };
    if let Some(replayed) = best.replayed {
        return Ok(Some(replayed));
    }
    let (Some(view), Some(trace)) = (best.view, best.trace) else {
        return Err(GuidedSuiteStop::InconsistentCase(best.score.ordinal));
    };
    let effects_started = measure_timings.then(Instant::now);
    let model =
        super::super::finish_selected_model_sample(system, view, trace, best.drawn_states, ctx)
            .map_err(|cause| GuidedSuiteStop::Replay {
                ordinal: best.score.ordinal,
                cause: Box::new(cause),
            })?;
    if let Some(started) = effects_started {
        timings.effects += started.elapsed();
    }
    Ok(Some(ReplayedCandidate::from_score_parts(best.score, model)))
}

struct DrawnCandidate<'s, 'a> {
    view: Option<ModelRunView<'s, 'a>>,
    trace: Option<crate::simulation::Trace<ModelTransition, ModelFinding>>,
    drawn_states: Option<Vec<ModelSimState>>,
    score: CandidateScore,
    replayed: Option<ReplayedCandidate>,
}

impl DrawnCandidate<'_, '_> {
    fn replayed(candidate: ReplayedCandidate) -> Self {
        let score = CandidateScore {
            ordinal: candidate.case.ordinal,
            case: GuidedCoverageCase {
                ordinal: candidate.case.ordinal,
                initial: candidate.case.initial.clone(),
                steps: candidate.case.steps.clone(),
                stopped: candidate.case.stopped,
            },
            new_edges: candidate.new_edges.clone(),
            new_pairs: candidate.new_pairs.clone(),
            extra_edge_bytes: candidate.extra_edge_bytes,
        };
        Self {
            view: None,
            trace: None,
            drawn_states: None,
            score,
            replayed: Some(candidate),
        }
    }
}

struct CandidateScore {
    ordinal: u64,
    case: GuidedCoverageCase,
    new_edges: BTreeSet<CatalogEdgeId>,
    new_pairs: BTreeSet<CatalogPairId>,
    extra_edge_bytes: usize,
}

impl CandidateScore {
    #[implements("FR-1074-AC-4")]
    fn over(
        ordinal: u64,
        trace: &crate::simulation::Trace<ModelTransition, ModelFinding>,
        snapshot: &BoundedCoverageReport,
        catalog: &PreparedTransitionCatalog<'_>,
        coverage_index: &CoverageIndex,
    ) -> Result<Self, GuidedSuiteStop> {
        let stopped = trace
            .provenance
            .as_ref()
            .filter(|provenance| provenance.trace == ordinal)
            .ok_or(GuidedSuiteStop::InconsistentCase(ordinal))?
            .stopped;
        match stopped {
            StopReason::Stopped(cause) => {
                return Err(GuidedSuiteStop::StoppedWalk { ordinal, cause })
            }
            StopReason::Reached => return Err(GuidedSuiteStop::InconsistentCase(ordinal)),
            StopReason::StepLimit | StopReason::NoSuccessors => {}
        }
        let mut steps = Vec::<Arc<ConcreteModelEdge>>::with_capacity(trace.steps.len());
        let mut new_edges = BTreeSet::new();
        let mut new_pairs = BTreeSet::new();
        let mut extra_edge_bytes = 0usize;
        let mut previous_catalog_edge = None::<CatalogEdgeId>;
        for step in &trace.steps {
            let source = steps.last().map_or(&trace.initial, |edge| &edge.target);
            let known = catalog.successor_id(source, step);
            let edge = match known {
                Some(edge_id) => {
                    if !coverage_index.has_edge(edge_id) {
                        new_edges.insert(edge_id);
                    }
                    if let Some(previous_id) = previous_catalog_edge {
                        if let Some(pair_id) = catalog.pair_id(previous_id, edge_id) {
                            if !coverage_index.has_pair(pair_id) {
                                new_pairs.insert(pair_id);
                            }
                        }
                    }
                    previous_catalog_edge = Some(edge_id);
                    catalog
                        .edge(edge_id)
                        .cloned()
                        .ok_or(GuidedSuiteStop::InconsistentCase(ordinal))?
                }
                None => {
                    if matches!(&snapshot.closure, BoundedCoverageClosure::ClosedWithinBound)
                        && catalog.contains_source(source)
                    {
                        return Err(GuidedSuiteStop::InconsistentCase(ordinal));
                    }
                    extra_edge_bytes = extra_edge_bytes
                        .checked_add(size_of::<ConcreteModelEdge>())
                        .and_then(|bytes| bytes.checked_add(source.as_bytes().len()))
                        .and_then(|bytes| bytes.checked_add(step.key.as_bytes().len()))
                        .and_then(|bytes| bytes.checked_add(step.transition.retained_bytes()))
                        .ok_or(GuidedSuiteStop::InconsistentCase(ordinal))?;
                    previous_catalog_edge = None;
                    Arc::new(ConcreteModelEdge {
                        source: source.clone(),
                        transition: step.transition.clone(),
                        ordinal: step.ordinal,
                        target: step.key.clone(),
                    })
                }
            };
            steps.push(edge);
        }
        Ok(Self {
            ordinal,
            case: GuidedCoverageCase {
                ordinal,
                initial: trace.initial.clone(),
                steps,
                stopped,
            },
            new_edges,
            new_pairs,
            extra_edge_bytes,
        })
    }

    fn gain(&self) -> (usize, usize) {
        (self.new_pairs.len(), self.new_edges.len())
    }
}

struct ReplayedCandidate {
    case: GuidedCoverageCase,
    new_edges: BTreeSet<CatalogEdgeId>,
    new_pairs: BTreeSet<CatalogPairId>,
    model: SelectedModelWalk,
    extra_edge_bytes: usize,
}

impl ReplayedCandidate {
    #[implements("FR-1074-AC-4")]
    fn from_score(score: CandidateScore, model: ModelTrace) -> Result<Self, GuidedSuiteStop> {
        if model.trace.initial != score.case.initial
            || model.trace.steps.len() != score.case.steps.len()
            || model
                .trace
                .steps
                .iter()
                .zip(&score.case.steps)
                .any(|(actual, expected)| {
                    actual.transition != expected.transition
                        || actual.ordinal != expected.ordinal
                        || actual.key != expected.target
                })
            || model.trace.provenance.as_ref().is_none_or(|provenance| {
                provenance.trace != score.ordinal || provenance.stopped != score.case.stopped
            })
        {
            return Err(GuidedSuiteStop::InconsistentCase(score.ordinal));
        }
        Ok(Self {
            case: score.case,
            new_edges: score.new_edges,
            new_pairs: score.new_pairs,
            model: SelectedModelWalk {
                model,
                states: None,
            },
            extra_edge_bytes: score.extra_edge_bytes,
        })
    }

    fn from_score_parts(score: CandidateScore, model: SelectedModelWalk) -> Self {
        Self {
            case: score.case,
            new_edges: score.new_edges,
            new_pairs: score.new_pairs,
            model,
            extra_edge_bytes: score.extra_edge_bytes,
        }
    }

    fn gain(&self) -> (usize, usize) {
        (self.new_pairs.len(), self.new_edges.len())
    }

    fn commit(
        self,
        observed_edges: &mut BTreeSet<Arc<ConcreteModelEdge>>,
        observed_pairs: &mut BTreeSet<super::ConcreteModelPair>,
        selected: &mut Vec<GuidedCoverageCase>,
        selected_models: &mut Vec<SelectedModelWalk>,
        remaining: &mut usize,
        catalog: &PreparedTransitionCatalog<'_>,
        coverage_index: &mut CoverageIndex,
    ) -> bool {
        let bytes = || {
            let edge_handles = self
                .case
                .steps
                .capacity()
                .checked_add(self.new_edges.len())?;
            let pair_bytes = self
                .new_pairs
                .len()
                .checked_mul(size_of::<ConcreteModelPair>())?;
            size_of::<GuidedCoverageCase>()
                .checked_add(self.case.initial.as_bytes().len())?
                .checked_add(edge_handles.checked_mul(size_of::<Arc<ConcreteModelEdge>>())?)?
                .checked_add(pair_bytes)
                .and_then(|bytes| bytes.checked_add(self.extra_edge_bytes))
        };
        let Some(after) = bytes().and_then(|bytes| remaining.checked_sub(bytes)) else {
            return false;
        };
        *remaining = after;
        for id in self.new_edges {
            if let Some(edge) = catalog.edge(id) {
                coverage_index.observe_edge(id);
                observed_edges.insert(edge.clone());
            }
        }
        for id in self.new_pairs {
            if let Some(pair) = catalog.pair(id) {
                coverage_index.observe_pair(id);
                observed_pairs.insert(pair.clone());
            }
        }
        selected.push(self.case);
        selected_models.push(self.model);
        true
    }
}
