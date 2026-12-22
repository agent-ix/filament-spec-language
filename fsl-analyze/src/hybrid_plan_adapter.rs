// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked hybrid-plan derivation and source-preserving rendering adapters.

use filament_exact::{
    evaluate_rational_arithmetic, Integer, Outcome, Rational, RationalArithmetic, Stop,
};
use fsl_eval::context::EvalContext;
use fsl_forms::{BinaryOperator, ExprNode, SynthesisDirectionForm};
use fsl_model_intake::hybrid::{self as form, ExpressionForm, HybridForm};
use fsl_replay::plan_certificate::{PlanStep, RetainedPlanSemanticIncomplete, RuleStop};
use fsl_semantics::check::{
    CheckedHybridModel, CheckedHybridSynthesis, CheckedSynthesis, HybridPlanGoal, ModeIndex,
};
use ix_trace_rs::implements;
use serde_json::Value;

use crate::plan_search::{PlanExplored, PlanLimit, PlanResult, PlanSearchLimits, PlanStatus};

/// Why an emitted hybrid candidate did not pass checked-package admission.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum HybridCandidateAdmissionFailure {
    /// Evidence derived from the source model could not be assembled.
    #[error("candidate package evidence could not be assembled")]
    Evidence,
    /// The emitted candidate was refused by checked-package admission.
    #[error("candidate package admission refused the emitted bytes")]
    Admission,
    /// The route stopped while admitting the emitted candidate.
    #[error("candidate package admission stopped: {0:?}")]
    Stopped(Stop),
}

/// Why an emitted hybrid candidate could not be validated by an analyzer.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum HybridCandidateValidationFailure {
    /// Candidate bytes failed independent checked-package admission.
    #[error("candidate package was refused by checked-package admission")]
    Admission,
    /// The provider returned a trace that violates the input bounds.
    #[error("provider trace {code} at {pointer} violates its bounds")]
    InvalidTrace {
        /// The trace-bounds failure code.
        code: String,
        /// Where in the trace the bound was violated.
        pointer: String,
    },
    /// The route stopped while reading the provider trace.
    #[error("provider trace bounds check stopped: {0:?}")]
    Stopped(Stop),
}

/// Whether the hybrid provider validated a final-mode candidate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FinalModeCandidateValidation {
    /// The checked generated model matched the goal and the provider
    /// validated its exact certificate.
    Validated,
    /// The generated candidate applies but the provider did not validate it.
    Rejected,
    /// The generated model does not represent this final-mode goal.
    NotApplicable,
}

/// Resource use by source-derived hybrid plan candidate search.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct HybridCandidateCounts {
    /// Candidate paths and dwell assignments admitted to the search.
    states: u64,
}

impl HybridCandidateCounts {
    /// Construct counts at the command edge.
    pub fn new(states: u64) -> Self {
        Self { states }
    }
    /// Candidate paths and dwell assignments admitted to the search.
    pub fn states(&self) -> u64 {
        self.states
    }
}

/// Why source-derived hybrid plan search stopped before exhausting its space.
#[derive(Debug, Eq, PartialEq)]
pub enum HybridCandidateStop {
    /// A caller limit was exhausted.
    Limit {
        /// The wire name of the exhausted limit.
        limit: &'static str,
        /// The configured value of that limit.
        value: u64,
    },
    /// The caller's deadline elapsed.
    Deadline,
    /// The caller cancelled the operation.
    Cancelled(filament_exact::CancelCause),
    /// No finite dwell grid covers the remaining hybrid state space.
    GridExhausted(filament_exact::Rational),
    /// The exact dwell arithmetic stopped on a route bound; the kernel stop
    /// is carried unchanged.
    Stopped(Stop),
}

impl From<Stop> for HybridCandidateStop {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Cancelled { cause } => Self::Cancelled(cause),
            other => Self::Stopped(other),
        }
    }
}

/// One exact rational operation under the route's bounds and builder storage.
fn exact(operation: RationalArithmetic<'_>, exec: &EvalContext<'_>) -> Result<Rational, Stop> {
    match evaluate_rational_arithmetic(operation, None, exec.bounds(), exec.builder()) {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// Copy a retained rational through the route's bounded value and storage owners.
fn copy_rational(value: &Rational, exec: &EvalContext<'_>) -> Result<Rational, Stop> {
    Rational::from_parts(
        value.numerator(),
        value.denominator(),
        exec.bounds(),
        exec.builder(),
    )
}

/// The whole rational `value`.
fn whole(value: u64, exec: &EvalContext<'_>) -> Result<Rational, Stop> {
    Rational::from_parts(
        &Integer::from(value),
        &Integer::one(),
        exec.bounds(),
        exec.builder(),
    )
}

/// `multiplier` steps of the dwell `grid`.
fn grid_multiple(
    grid: &Rational,
    multiplier: u64,
    exec: &EvalContext<'_>,
) -> Result<Rational, Stop> {
    let factor = whole(multiplier, exec)?;
    exact(RationalArithmetic::Multiply(grid, &factor), exec)
}

/// Result of enumerating hybrid candidates and asking the caller to settle them.
#[derive(Debug)]
pub enum HybridCandidateSearch<T> {
    /// A settled candidate proves a feasible plan.
    Feasible {
        /// The caller's proof result.
        value: T,
        /// The scheduled transitions that produced it.
        schedule: Vec<crate::hybrid_plan_rendering::ScheduledTransition>,
        /// Work charged by search.
        counts: HybridCandidateCounts,
    },
    /// The complete candidate space was searched without a proof.
    Exhausted {
        /// Work charged by search.
        counts: HybridCandidateCounts,
    },
    /// Search stopped at a finite bound.
    Stopped {
        /// Work charged by search before it stopped.
        counts: HybridCandidateCounts,
        /// The bound that stopped the search.
        cause: HybridCandidateStop,
    },
    /// The authored continuous-delay objective has no independent extremum
    /// proof, so no generated candidate can be admitted soundly.
    UnsupportedObjective,
}

struct CandidateMeter {
    counts: HybridCandidateCounts,
    max_states: u64,
    deadline_ms: Option<u64>,
    started: std::time::Instant,
}

impl CandidateMeter {
    fn new(limits: &PlanSearchLimits, deadline_ms: Option<u64>) -> Self {
        Self {
            counts: HybridCandidateCounts::default(),
            max_states: limits.get(PlanLimit::MaxStates),
            deadline_ms,
            started: std::time::Instant::now(),
        }
    }

    #[implements("FR-1010-AC-3")]
    fn check_deadline(&self) -> Result<(), HybridCandidateStop> {
        if self.deadline_ms.is_some_and(|limit| {
            u64::try_from(self.started.elapsed().as_millis()).unwrap_or(u64::MAX) >= limit
        }) {
            Err(HybridCandidateStop::Deadline)
        } else {
            Ok(())
        }
    }

    fn poll(&self, exec: &EvalContext<'_>) -> Result<(), HybridCandidateStop> {
        exec.bounds().poll().map_err(HybridCandidateStop::from)?;
        self.check_deadline()
    }

    #[implements("FR-1011-AC-1")]
    fn admit_state(&mut self) -> Result<(), HybridCandidateStop> {
        self.check_deadline()?;
        if self.counts.states >= self.max_states {
            return Err(HybridCandidateStop::Limit {
                limit: "max_states",
                value: self.max_states,
            });
        }
        self.counts.states += 1;
        Ok(())
    }
}

#[derive(Clone)]
struct CandidatePathState {
    path: Vec<(usize, usize)>,
    mode: usize,
}

/// Borrowed model inputs and controls for [`search_candidates`].
pub struct SearchCandidatesRequest<'a, 'c> {
    /// Source text whose hybrid model is being searched.
    pub source: &'a str,
    /// The authored hybrid model.
    pub model: &'a HybridForm,
    /// The checked form of the hybrid model.
    pub checked_model: &'a CheckedHybridModel,
    /// The checked source graph containing the model declarations.
    pub checked_graph: &'a fsl_semantics::check::SourceCheckedGraph,
    /// The checked hybrid synthesis declaration.
    pub synthesis: &'a CheckedHybridSynthesis,
    /// Minimum candidate path length.
    pub minimum: u64,
    /// Maximum candidate path length.
    pub maximum: u64,
    /// The dwell-assignment grid.
    pub grid: &'a filament_exact::Rational,
    /// The caller's search limits.
    pub limits: &'a PlanSearchLimits,
    /// Remaining request deadline in milliseconds, when supplied.
    pub deadline_ms: Option<u64>,
    /// The route's evaluation context: its bounds carry the caller's
    /// cancellation, and exact dwells are reserved against its builder.
    pub exec: &'a EvalContext<'c>,
}

/// Enumerate source-derived paths and dwell assignments, returning the first
/// candidate the command callback proves. Request decoding, candidate
/// compilation and settlement remain owned by the command edge.
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2", "FR-1011-AC-1")]
pub fn search_candidates<T, E>(
    request: SearchCandidatesRequest<'_, '_>,
    mut settle: impl FnMut(
        &str,
        &str,
        &[crate::hybrid_plan_rendering::ScheduledTransition],
    ) -> Result<Option<T>, E>,
) -> Result<HybridCandidateSearch<T>, E> {
    let SearchCandidatesRequest {
        source,
        model,
        checked_model,
        checked_graph,
        synthesis,
        minimum,
        maximum,
        grid,
        limits,
        deadline_ms,
        exec,
    } = request;
    let mut meter = CandidateMeter::new(limits, deadline_ms);
    if let Err(cause) = meter.poll(exec) {
        return Ok(HybridCandidateSearch::Stopped {
            counts: meter.counts,
            cause,
        });
    }
    match synthesis_has_unsupported_elapsed_objective(synthesis, checked_graph, exec.bounds()) {
        Ok(true) => return Ok(HybridCandidateSearch::UnsupportedObjective),
        Ok(false) => {}
        Err(stop) => {
            return Ok(HybridCandidateSearch::Stopped {
                counts: meter.counts,
                cause: stop.into(),
            })
        }
    }
    let initial_entries = match initial_entries_bounded(source, model, exec) {
        Ok(entries) => entries,
        Err(stop) => {
            return Ok(HybridCandidateSearch::Stopped {
                counts: meter.counts,
                cause: stop.into(),
            })
        }
    };
    let Some(initial) = initial_entries.and_then(|entries| {
        let [(mode, _)] = entries.as_slice() else {
            return None;
        };
        Some(*mode)
    }) else {
        return Ok(HybridCandidateSearch::Exhausted {
            counts: meter.counts,
        });
    };
    if let Err(cause) = meter.admit_state() {
        return Ok(HybridCandidateSearch::Stopped {
            counts: meter.counts,
            cause,
        });
    }
    let mut paths = vec![CandidatePathState {
        path: Vec::new(),
        mode: initial,
    }];
    for length in 0..=maximum {
        if let Err(cause) = meter.poll(exec) {
            return Ok(HybridCandidateSearch::Stopped {
                counts: meter.counts,
                cause,
            });
        }
        if paths.is_empty() {
            break;
        }
        if length >= minimum {
            for state in &paths {
                if let Err(cause) = meter.poll(exec) {
                    return Ok(HybridCandidateSearch::Stopped {
                        counts: meter.counts,
                        cause,
                    });
                }
                let path = &state.path;
                let dwell_horizon = match path_dwell_horizon(source, model, initial, path, exec) {
                    Ok(horizon) => horizon,
                    Err(stop) => {
                        return Ok(HybridCandidateSearch::Stopped {
                            counts: meter.counts,
                            cause: stop.into(),
                        })
                    }
                };
                let mut total = 0_u64;
                loop {
                    if let Err(cause) = meter.poll(exec) {
                        return Ok(HybridCandidateSearch::Stopped {
                            counts: meter.counts,
                            cause,
                        });
                    }
                    let total_dwell = match grid_multiple(grid, total, exec) {
                        Ok(dwell) => dwell,
                        Err(stop) => {
                            return Ok(HybridCandidateSearch::Stopped {
                                counts: meter.counts,
                                cause: stop.into(),
                            })
                        }
                    };
                    if let Some(maximum) = dwell_horizon.as_ref() {
                        let beyond = match exact(
                            RationalArithmetic::Subtract(&total_dwell, maximum),
                            exec,
                        ) {
                            Ok(beyond) => beyond,
                            Err(stop) => {
                                return Ok(HybridCandidateSearch::Stopped {
                                    counts: meter.counts,
                                    cause: stop.into(),
                                })
                            }
                        };
                        if !beyond.is_zero() && !beyond.numerator().is_negative() {
                            break;
                        }
                    }
                    let mut dwell_vectors =
                        match DwellVectors::new(path.len(), total, || meter.poll(exec)) {
                            Ok(vectors) => vectors,
                            Err(cause) => {
                                return Ok(HybridCandidateSearch::Stopped {
                                    counts: meter.counts,
                                    cause,
                                })
                            }
                        };
                    while dwell_vectors.has_next() {
                        let Some(dwell_values) =
                            (match dwell_vectors.next_bounded(|| meter.poll(exec)) {
                                Ok(values) => values,
                                Err(cause) => {
                                    return Ok(HybridCandidateSearch::Stopped {
                                        counts: meter.counts,
                                        cause,
                                    })
                                }
                            })
                        else {
                            break;
                        };
                        if let Err(cause) = meter.admit_state() {
                            return Ok(HybridCandidateSearch::Stopped {
                                counts: meter.counts,
                                cause,
                            });
                        }
                        let (schedule, horizon) =
                            match scheduled_dwells(model, path, &dwell_values, grid, exec) {
                                Ok(scheduled) => scheduled,
                                Err(stop) => {
                                    return Ok(HybridCandidateSearch::Stopped {
                                        counts: meter.counts,
                                        cause: stop.into(),
                                    })
                                }
                            };
                        let candidate = crate::hybrid_plan_rendering::candidate_source(
                            source,
                            model,
                            checked_model,
                            checked_graph,
                            synthesis.form(),
                            &schedule,
                            &horizon,
                            synthesis.goal(),
                            exec.bounds(),
                            exec.builder(),
                        );
                        let candidate = match candidate {
                            Ok(Some(candidate)) => candidate,
                            Ok(None) => continue,
                            Err(stop) => {
                                return Ok(HybridCandidateSearch::Stopped {
                                    counts: meter.counts,
                                    cause: stop.into(),
                                })
                            }
                        };
                        let claim = match fresh_claim_name(source, synthesis.name(), exec.bounds())
                        {
                            Ok(claim) => claim,
                            Err(stop) => {
                                return Ok(HybridCandidateSearch::Stopped {
                                    counts: meter.counts,
                                    cause: stop.into(),
                                })
                            }
                        };
                        let value = settle(&candidate, &claim, &schedule)?;
                        if let Err(cause) = meter.poll(exec) {
                            return Ok(HybridCandidateSearch::Stopped {
                                counts: meter.counts,
                                cause,
                            });
                        }
                        if let Some(value) = value {
                            return Ok(HybridCandidateSearch::Feasible {
                                value,
                                schedule,
                                counts: meter.counts,
                            });
                        }
                    }
                    if path.is_empty() || total == u64::MAX {
                        break;
                    }
                    total += 1;
                }
            }
        }
        if length < maximum {
            match expand_candidate_paths(model, &paths, &mut meter, exec) {
                Ok(next) => paths = next,
                Err(cause) => {
                    return Ok(HybridCandidateSearch::Stopped {
                        counts: meter.counts,
                        cause,
                    })
                }
            }
        }
    }
    if let Err(stop) = meter.poll(exec) {
        return Ok(HybridCandidateSearch::Stopped {
            counts: meter.counts,
            cause: stop,
        });
    }
    Ok(HybridCandidateSearch::Exhausted {
        counts: meter.counts,
    })
}

fn expression_reads_elapsed(
    root: fsl_forms::ExprRef<'_>,
    bounds: &filament_exact::Bounds,
) -> Result<bool, Stop> {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        bounds.poll()?;
        if matches!(node.node(), ExprNode::Field { field, .. } if field == "elapsed") {
            return Ok(true);
        }
        for child in node.children() {
            bounds.poll()?;
            pending.push(child);
        }
    }
    Ok(false)
}

fn synthesis_has_unsupported_elapsed_objective(
    synthesis: &CheckedHybridSynthesis,
    checked_graph: &fsl_semantics::check::SourceCheckedGraph,
    bounds: &filament_exact::Bounds,
) -> Result<bool, Stop> {
    let Some(objective) = synthesis.form().objective.as_ref() else {
        return Ok(false);
    };
    let model_name = &synthesis.model_form().name.name;
    let mut dense = false;
    for source in checked_graph.time_sources() {
        bounds.poll()?;
        if source.model.as_str() == model_name.as_str()
            && matches!(
                &source.source,
                filament_checked::model::temporal::TimeSourceKind::Dense
            )
        {
            dense = true;
            break;
        }
    }
    if !dense {
        return Ok(false);
    }
    let root = objective.expression.expression.root();
    if !expression_reads_elapsed(root, bounds)? {
        return Ok(false);
    }
    if objective.direction == SynthesisDirectionForm::Maximize {
        return Ok(true);
    }
    match root.node() {
        ExprNode::Binary {
            operator: BinaryOperator::Multiply,
            left,
            right,
        } => {
            let left = root.at(*left);
            let right = root.at(*right);
            if left.same_tree_bounded(right, bounds)? {
                expression_reads_elapsed(left, bounds)
            } else {
                Ok(false)
            }
        }
        _ => Ok(false),
    }
}

/// The scheduled transitions of `path` with the dwell `multipliers` of
/// `grid`, and the exact sum of those dwells.
fn scheduled_dwells(
    model: &HybridForm,
    path: &[(usize, usize)],
    multipliers: &[u64],
    grid: &Rational,
    exec: &EvalContext<'_>,
) -> Result<
    (
        Vec<crate::hybrid_plan_rendering::ScheduledTransition>,
        Rational,
    ),
    Stop,
> {
    let mut schedule = Vec::new();
    let mut horizon = whole(0, exec)?;
    for (&(source_mode, transition), &multiplier) in path.iter().zip(multipliers) {
        exec.bounds().poll()?;
        let dwell = grid_multiple(grid, multiplier, exec)?;
        horizon = exact(RationalArithmetic::Add(&horizon, &dwell), exec)?;
        schedule.push(crate::hybrid_plan_rendering::ScheduledTransition::new(
            source_mode,
            transition,
            model.modes[source_mode].transitions[transition]
                .target
                .name
                .clone(),
            dwell,
        ));
    }
    Ok((schedule, horizon))
}

fn expand_candidate_paths(
    model: &HybridForm,
    paths: &[CandidatePathState],
    meter: &mut CandidateMeter,
    exec: &EvalContext<'_>,
) -> Result<Vec<CandidatePathState>, HybridCandidateStop> {
    meter.poll(exec)?;
    let mut output = Vec::new();
    for state in paths {
        meter.poll(exec)?;
        let Some(current) = model.modes.get(state.mode) else {
            continue;
        };
        for (index, transition) in current.transitions.iter().enumerate() {
            meter.poll(exec)?;
            let target = match mode_index_bounded(model, &transition.target.name, exec) {
                Ok(target) => target,
                Err(stop) => return Err(stop.into()),
            };
            let Some(target) = target else {
                continue;
            };
            meter.admit_state()?;
            let mut next = Vec::with_capacity(state.path.len().saturating_add(1));
            for prior in &state.path {
                meter.poll(exec)?;
                next.push(*prior);
            }
            next.push((state.mode, index));
            output.push(CandidatePathState {
                path: next,
                mode: target,
            });
        }
    }
    Ok(output)
}

/// Independently admit an emitted hybrid-plan candidate against its model
/// documents before it is evaluated by a registered provider.
#[implements("FSpec-FR-819-AC-1")]
pub fn admit_candidate(
    package_bytes: &[u8],
    model_documents: &fsl_semantics::model::intake::ModelPackageInput,
    read_limits: fsl_package_base::V2ReadLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(), HybridCandidateAdmissionFailure> {
    let evidence =
        fsl_package::checked_package_evidence(model_documents, &std::collections::BTreeMap::new())
            .map_err(|_| HybridCandidateAdmissionFailure::Evidence)?;
    let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    fsl_package::admit_checked_package_with_catalog(
        package_bytes,
        &evidence,
        &definition_catalog,
        read_limits,
        bounds,
        storage,
    )
    .map_err(|refusal| match refusal.reader_failure {
        Some(reader_failure) => match *reader_failure {
            fsl_package::PackageAdmissionReaderFailure::Stopped(stop) => {
                HybridCandidateAdmissionFailure::Stopped(stop)
            }
            _ => HybridCandidateAdmissionFailure::Admission,
        },
        None => HybridCandidateAdmissionFailure::Admission,
    })?;
    Ok(())
}

/// Candidate inputs and provider controls for [`validate_final_mode_candidate`].
pub struct ValidateFinalModeCandidateRequest<'a> {
    /// The checked graph containing the candidate's hybrid model.
    pub graph: &'a fsl_semantics::check::SourceCheckedGraph,
    /// Emitted candidate package bytes.
    pub package_bytes: &'a [u8],
    /// Model documents supplied to independent package admission.
    pub model_documents: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// Limits used for candidate package admission.
    pub read_limits: fsl_package_base::V2ReadLimits,
    /// The checked hybrid synthesis declaration.
    pub synthesis: &'a fsl_semantics::check::CheckedHybridSynthesis,
    /// The authored model supplying the goal's mode names.
    pub authored_model: &'a HybridForm,
    /// The candidate transition schedule.
    pub schedule: &'a [crate::hybrid_plan_rendering::ScheduledTransition],
    /// The requested hybrid-plan goal.
    pub goal: &'a HybridPlanGoal,
    /// The generated claim to validate.
    pub claim_name: &'a str,
    /// Registered analysis engines used for validation.
    pub engines: &'a crate::analyze::Engines,
    /// The caller's cancellation token.
    pub cancel: &'a filament_exact::Cancel,
    /// Remaining request deadline in milliseconds, when supplied.
    pub remaining_deadline_ms: Option<u64>,
}

/// Independently admit and ask the registered provider to validate a
/// final-mode hybrid-plan candidate.
#[implements("FSpec-FR-819-AC-1")]
pub fn validate_final_mode_candidate(
    request: ValidateFinalModeCandidateRequest<'_>,
) -> Result<FinalModeCandidateValidation, HybridCandidateValidationFailure> {
    let ValidateFinalModeCandidateRequest {
        graph,
        package_bytes,
        model_documents,
        read_limits,
        synthesis,
        authored_model,
        schedule,
        goal,
        claim_name,
        engines,
        cancel,
        remaining_deadline_ms,
    } = request;
    let bounds = filament_exact::Bounds::new(read_limits.value_limits(), cancel.clone());
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        read_limits.read_storage_bytes,
    );
    admit_candidate(
        package_bytes,
        model_documents,
        read_limits,
        &bounds,
        &storage,
    )
    .map_err(|failure| match failure {
        HybridCandidateAdmissionFailure::Stopped(stop) => {
            HybridCandidateValidationFailure::Stopped(stop)
        }
        HybridCandidateAdmissionFailure::Evidence | HybridCandidateAdmissionFailure::Admission => {
            HybridCandidateValidationFailure::Admission
        }
    })?;
    let Some(model) = graph.hybrid_models().get(synthesis.model().get()) else {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    };
    let Some((expected_mode, equal)) = goal_mode(goal) else {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    };
    let Some(expected_name) = authored_model
        .modes
        .get(expected_mode)
        .map(|mode| mode.name.name.as_str())
    else {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    };
    let Some(initial) = model.initial.first() else {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    };
    if model.initial.len() != 1 {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    }
    let mut mode = initial.mode;
    let mut dwells = Vec::with_capacity(schedule.len());
    let mut target_modes = Vec::with_capacity(schedule.len());
    for step in schedule {
        bounds
            .poll()
            .map_err(HybridCandidateValidationFailure::Stopped)?;
        let Some(source_mode) = model.modes.get(mode.get()) else {
            return Ok(FinalModeCandidateValidation::NotApplicable);
        };
        if source_mode.transitions.len() != 1 {
            return Ok(FinalModeCandidateValidation::NotApplicable);
        }
        let Some(transition) = source_mode.transitions.first() else {
            return Ok(FinalModeCandidateValidation::NotApplicable);
        };
        dwells.push(
            Rational::from_parts(
                step.dwell().numerator(),
                step.dwell().denominator(),
                &bounds,
                &storage,
            )
            .map_err(HybridCandidateValidationFailure::Stopped)?,
        );
        target_modes.push(transition.target);
        mode = transition.target;
    }
    let Some(terminal) = model.modes.get(mode.get()) else {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    };
    if (terminal.name.as_str() == expected_name) != equal {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    }
    let mut claim_node = None;
    for site in graph.hybrid_claim_sites() {
        bounds
            .poll()
            .map_err(HybridCandidateValidationFailure::Stopped)?;
        if site.name == claim_name {
            claim_node = Some(site.identity.clone());
            break;
        }
    }
    let Some(claim_node) = claim_node else {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    };
    use fsl_package_base::wire_id::{BoundedWireGraphError, WireGraph};
    let wire = match WireGraph::read_package_bytes_with_identity_bounds(
        package_bytes,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &bounds,
        &storage,
    ) {
        Ok(wire) => wire,
        Err(BoundedWireGraphError::Stop(stop)) => {
            return Err(HybridCandidateValidationFailure::Stopped(stop));
        }
        Err(BoundedWireGraphError::Graph(_)) => {
            return Ok(FinalModeCandidateValidation::NotApplicable);
        }
    };
    let checked_schedule = fsl_replay::HybridPlanSchedule {
        dwells,
        target_modes,
    };
    let provider_request = fsl_replay::HybridPlanSolveRequest {
        graph,
        wire: &wire,
        model,
        synthesis: &claim_node,
        schedule: &checked_schedule,
        goal_mode: mode,
        budget: fsl_replay::SolverBudget::default(),
        options: std::collections::BTreeMap::new(),
        deadline_ms: remaining_deadline_ms,
    };
    let Some(answer) = engines.solve_hybrid_plan(&provider_request, cancel) else {
        return Ok(FinalModeCandidateValidation::Rejected);
    };
    match answer.check_trace_bounds() {
        Err(stop) => return Err(HybridCandidateValidationFailure::Stopped(stop)),
        Ok(Err(trace_error)) => {
            return Err(HybridCandidateValidationFailure::InvalidTrace {
                code: trace_error.code.as_str().to_owned(),
                pointer: trace_error.pointer,
            })
        }
        Ok(Ok(())) => {}
    }
    let certificate_check = match answer.check_exact_certificate(&provider_request) {
        Ok(Ok(())) => true,
        Ok(Err(_)) => false,
        Err(stop) => return Err(HybridCandidateValidationFailure::Stopped(stop)),
    };
    drop(provider_request);
    Ok(
        if answer.verdict == fsl_replay::HybridPlanVerdict::Validated && certificate_check {
            FinalModeCandidateValidation::Validated
        } else {
            FinalModeCandidateValidation::Rejected
        },
    )
}

#[cfg(test)]
mod candidate_admission_tests {
    use super::{admit_candidate, HybridCandidateAdmissionFailure};
    use ix_trace_rs::trace;

    #[trace("FSpec-FR-819-AC-1")]
    #[test]
    fn candidate_admission_rejects_non_package_bytes() {
        let read_limits = fsl_package_base::V2ReadLimits::fixture();
        let bounds =
            filament_exact::Bounds::new(read_limits.value_limits(), filament_exact::Cancel::new());
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            read_limits.read_storage_bytes,
        );
        let failure = admit_candidate(
            b"not a checked package",
            &fsl_semantics::model::intake::ModelPackageInput::default(),
            read_limits,
            &bounds,
            &storage,
        )
        .expect_err("invalid bytes are rejected by checked-package admission");

        assert_eq!(failure, HybridCandidateAdmissionFailure::Admission);
    }
}

/// Why preparation could not produce an exact one-step hybrid candidate.
#[derive(Debug)]
pub(crate) enum ScheduleFailure {
    /// A supported crossing does not lie on the declared dwell grid.
    GridExhausted,
    /// The model or candidate could not be admitted by this producer.
    Unsupported,
    /// Bounded kernel work stopped before the candidate was decided.
    Inconclusive,
    /// The original caller stopped preparation with this cause.
    Cancelled(fsl_replay::CancelCause),
}

/// The rendered names and dwell values for a proved hybrid plan.
#[derive(Debug, Eq, PartialEq)]
pub struct HybridPlanRender {
    /// Initial mode name.
    initial_mode: String,
    /// Goal mode name.
    target_mode: String,
    /// Target operation and its exact dwell.
    steps: Vec<HybridPlanStep>,
}

impl HybridPlanRender {
    /// Consume the render into its mode names and transition list.
    pub fn into_parts(self) -> (String, String, Vec<HybridPlanStep>) {
        (self.initial_mode, self.target_mode, self.steps)
    }
}

/// One checked transition in a rendered hybrid plan.
#[derive(Debug, Eq, PartialEq)]
pub struct HybridPlanStep {
    /// Target operation name.
    operation: String,
    /// Exact dwell before the operation.
    delay: Rational,
}

impl HybridPlanStep {
    /// Consume the step into its operation and exact delay.
    pub fn into_parts(self) -> (String, Rational) {
        (self.operation, self.delay)
    }
}

/// The settled result of hybrid plan adapter execution.
#[derive(Debug)]
pub enum HybridPlanExecution {
    /// The adapter cannot produce an outcome because a capability is absent.
    Unsupported {
        /// The typed unsupported reason, in its result wire form.
        reason: Value,
    },
    /// A plan result and optional rendering for the command outcome writer.
    Plan {
        /// The typed plan search result.
        result: Box<PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>>,
        /// The plan's modes and steps; absent when no plan was proved.
        rendered: Option<HybridPlanRender>,
    },
}

/// An invariant failure while running a checked hybrid plan.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum HybridPlanExecutionFailure {
    /// A checked declaration or model invariant did not hold.
    #[error("{0}")]
    Invariant(&'static str),
    /// The provider returned a trace outside the request's declared bounds.
    #[error("provider trace {code} at {pointer} violates its bounds")]
    InvalidTrace {
        /// The trace-bounds failure code.
        code: String,
        /// Where in the trace the bound was violated.
        pointer: String,
    },
    /// The route stopped while copying a value or reading the provider trace.
    #[error("hybrid plan execution stopped: {0:?}")]
    Stopped(Stop),
}

/// Checked package inputs and execution controls for [`execute_hybrid_plan`].
pub struct ExecuteHybridPlanRequest<'a, 'c> {
    /// The checked package supplying the synthesis model.
    pub package: &'a fsl_package::CheckedPackage,
    /// The checked synthesis declaration being executed.
    pub checked: &'a CheckedSynthesis,
    /// Registered engines available to execute the plan.
    pub engines: &'a crate::analyze::Engines,
    /// The route's evaluation context; its bounds carry the caller's
    /// cancellation.
    pub exec: &'a EvalContext<'c>,
    /// Wire graph supplied for package identities.
    pub wire: &'a fsl_package_base::wire_id::WireGraph,
    /// The selected synthesis declaration's node key.
    pub synthesis_node: &'a filament_exact::NodeKey,
    /// The requested dwell grid.
    pub grid: &'a Rational,
    /// Remaining request deadline in milliseconds, when supplied.
    pub deadline_ms: Option<u64>,
}

/// Run the checked hybrid-plan adapter and return a typed plan result.
#[implements("FR-1021-AC-3", "FR-1021-AC-4", "FR-276-AC-7")]
pub fn execute_hybrid_plan(
    request: ExecuteHybridPlanRequest<'_, '_>,
) -> Result<HybridPlanExecution, HybridPlanExecutionFailure> {
    let ExecuteHybridPlanRequest {
        package,
        checked,
        engines,
        exec,
        wire,
        synthesis_node,
        grid,
        deadline_ms,
    } = request;
    let cancel = exec.bounds().cancel();
    let model_name = checked
        .grammar_name()
        .rsplit("::")
        .next()
        .filter(|name| !name.is_empty())
        .ok_or(HybridPlanExecutionFailure::Invariant(
            "the checked hybrid grammar has no model name",
        ))?;
    let mut selected_model = None;
    for model in package.checker_record().hybrid_models() {
        exec.bounds()
            .poll()
            .map_err(HybridPlanExecutionFailure::Stopped)?;
        if model.name.as_str() == model_name {
            selected_model = Some(model);
            break;
        }
    }
    let model = selected_model.ok_or(HybridPlanExecutionFailure::Invariant(
        "the checked hybrid plan model is missing",
    ))?;
    let Some(goal_name) = checked.hybrid_goal_mode() else {
        return Ok(HybridPlanExecution::Unsupported {
            reason: serde_json::json!({"type": "unsupported_construct", "construct": "hybrid-plan-goal"}),
        });
    };
    let mut selected_goal = None;
    for (index, mode) in model.modes.iter().enumerate() {
        exec.bounds()
            .poll()
            .map_err(HybridPlanExecutionFailure::Stopped)?;
        if mode.name.as_str() == goal_name {
            selected_goal = Some(ModeIndex::new(index));
            break;
        }
    }
    let Some(goal_mode) = selected_goal else {
        return Ok(HybridPlanExecution::Unsupported {
            reason: serde_json::json!({"type": "unsupported_construct", "construct": "hybrid-plan-goal"}),
        });
    };
    let schedule = match one_step_schedule(package.checker_record(), model, goal_mode, grid, cancel)
    {
        Ok(schedule) => schedule,
        Err(ScheduleFailure::GridExhausted) => {
            return Ok(HybridPlanExecution::Plan {
                result: Box::new(empty_plan_result(
                    PlanStatus::Incomplete,
                    Some(crate::plan_search::PlanStopCause::GridExhausted {
                        dwell_grid: Box::new(
                            copy_rational(grid, exec)
                                .map_err(HybridPlanExecutionFailure::Stopped)?,
                        ),
                    }),
                )),
                rendered: None,
            });
        }
        Err(ScheduleFailure::Cancelled(cause)) => {
            return Ok(HybridPlanExecution::Plan {
                result: Box::new(empty_plan_result(
                    PlanStatus::Incomplete,
                    Some(crate::plan_search::PlanStopCause::Cancelled(cause)),
                )),
                rendered: None,
            });
        }
        Err(ScheduleFailure::Unsupported) => {
            return Ok(HybridPlanExecution::Plan {
                result: Box::new(empty_plan_result(PlanStatus::Inconclusive, None)),
                rendered: None,
            });
        }
        Err(ScheduleFailure::Inconclusive) => {
            return Ok(HybridPlanExecution::Plan {
                result: Box::new(empty_plan_result(PlanStatus::Inconclusive, None)),
                rendered: None,
            });
        }
    };
    let provider_request = fsl_replay::HybridPlanSolveRequest {
        graph: package.checker_record(),
        wire,
        model,
        synthesis: synthesis_node,
        schedule: &schedule,
        goal_mode,
        budget: fsl_replay::SolverBudget::default(),
        options: std::collections::BTreeMap::new(),
        deadline_ms,
    };
    let Some(answer) = engines.solve_hybrid_plan(&provider_request, cancel) else {
        return Ok(HybridPlanExecution::Unsupported {
            reason: serde_json::json!({"type": "unavailable-capability", "capability": "hybrid-plan-validation"}),
        });
    };
    match answer.check_trace_bounds() {
        Err(stop) => {
            return Ok(HybridPlanExecution::Plan {
                result: Box::new(empty_plan_result(
                    PlanStatus::Incomplete,
                    Some(crate::plan_source::kernel_cause(stop, exec)),
                )),
                rendered: None,
            })
        }
        Ok(Err(trace_error)) => {
            return Err(HybridPlanExecutionFailure::InvalidTrace {
                code: trace_error.code.as_str().to_owned(),
                pointer: trace_error.pointer,
            })
        }
        Ok(Ok(())) => {}
    }
    if let Err(stop) = exec.bounds().poll() {
        return Ok(HybridPlanExecution::Plan {
            result: Box::new(empty_plan_result(
                PlanStatus::Incomplete,
                Some(crate::plan_source::kernel_cause(stop, exec)),
            )),
            rendered: None,
        });
    }
    let _elapsed = match schedule.elapsed() {
        Ok(Some(elapsed)) => elapsed,
        Ok(None) => {
            return Err(HybridPlanExecutionFailure::Invariant(
                "the hybrid schedule is malformed",
            ))
        }
        Err(stop) => {
            return Ok(HybridPlanExecution::Plan {
                result: Box::new(empty_plan_result(
                    PlanStatus::Incomplete,
                    Some(crate::plan_source::kernel_cause(stop, exec)),
                )),
                rendered: None,
            })
        }
    };
    let validated = match answer.verdict {
        fsl_replay::HybridPlanVerdict::Validated => match answer
            .check_exact_certificate(&provider_request)
        {
            Ok(Ok(())) => true,
            Ok(Err(_)) => false,
            Err(stop) => return Err(HybridPlanExecutionFailure::Stopped(stop)),
        },
        fsl_replay::HybridPlanVerdict::Infeasible
        | fsl_replay::HybridPlanVerdict::Inconclusive
        | fsl_replay::HybridPlanVerdict::Unsupported(_) => false,
    };
    if !validated {
        return Ok(HybridPlanExecution::Plan {
            result: Box::new(empty_plan_result(PlanStatus::Inconclusive, None)),
            rendered: None,
        });
    }
    let initial_mode = model.initial.first().map(|initial| initial.mode).ok_or(
        HybridPlanExecutionFailure::Invariant("the hybrid model has no initial mode"),
    )?;
    let initial_mode = model
        .modes
        .get(initial_mode.get())
        .map(|mode| mode.name.as_str().to_owned())
        .ok_or(HybridPlanExecutionFailure::Invariant(
            "the hybrid model's initial mode is out of range",
        ))?;
    let target_mode = model
        .modes
        .get(goal_mode.get())
        .map(|mode| mode.name.as_str().to_owned())
        .ok_or(HybridPlanExecutionFailure::Invariant(
            "the hybrid plan goal mode is out of range",
        ))?;
    if schedule.dwells.len() != schedule.target_modes.len() {
        return Err(HybridPlanExecutionFailure::Invariant(
            "the hybrid schedule has mismatched dwell and target mode counts",
        ));
    }
    let mut steps = Vec::with_capacity(schedule.dwells.len());
    for (delay, target) in schedule.dwells.iter().zip(&schedule.target_modes) {
        exec.bounds()
            .poll()
            .map_err(HybridPlanExecutionFailure::Stopped)?;
        let operation = model
            .modes
            .get(target.get())
            .map(|mode| mode.name.as_str().to_owned())
            .ok_or(HybridPlanExecutionFailure::Invariant(
                "the hybrid schedule target mode is out of range",
            ))?;
        steps.push(HybridPlanStep {
            operation,
            delay: copy_rational(delay, exec).map_err(HybridPlanExecutionFailure::Stopped)?,
        });
    }
    let length = u64::try_from(schedule.dwells.len()).unwrap_or(u64::MAX);
    let objective = match whole(length, exec) {
        Ok(objective) => objective,
        Err(stop) => {
            return Ok(HybridPlanExecution::Plan {
                result: Box::new(empty_plan_result(
                    PlanStatus::Incomplete,
                    Some(crate::plan_source::kernel_cause(stop, exec)),
                )),
                rendered: None,
            });
        }
    };
    let result = PlanResult {
        status: PlanStatus::Feasible,
        plan: Some(crate::plan_search::ReportedPlan {
            states: Vec::new(),
            scenarios: Vec::new(),
            steps: Vec::new(),
        }),
        objective: Some(objective),
        bound: None,
        certificate: None,
        certified: true,
        explored: PlanExplored {
            states: 1,
            work: 1,
            nan_objectives: 0,
            undefined_objectives: 0,
        },
        cause: None,
        stopped_at: None,
        negative_step: None,
    };
    Ok(HybridPlanExecution::Plan {
        result: Box::new(result),
        rendered: Some(HybridPlanRender {
            initial_mode,
            target_mode,
            steps,
        }),
    })
}

fn empty_plan_result(
    status: PlanStatus,
    cause: Option<crate::plan_search::PlanStopCause<RuleStop, RetainedPlanSemanticIncomplete>>,
) -> PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete> {
    PlanResult {
        status,
        plan: None,
        objective: None,
        bound: None,
        certificate: None,
        certified: false,
        explored: PlanExplored::default(),
        cause,
        stopped_at: None,
        negative_step: None,
    }
}

/// Derive a checked one-step candidate through the hybrid reference provider.
#[implements("FR-1021-AC-3", "FR-1021-AC-4", "FR-276-AC-7")]
pub(crate) fn one_step_schedule(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    model: &fsl_semantics::check::CheckedHybridModel,
    goal: fsl_semantics::check::ModeIndex,
    grid: &Rational,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::HybridPlanSchedule, ScheduleFailure> {
    fsl_hybrid_reference::one_step_schedule(graph, model, goal, grid, cancel).map_err(|failure| {
        match failure {
            fsl_hybrid_reference::ScheduleFailure::GridExhausted => ScheduleFailure::GridExhausted,
            fsl_hybrid_reference::ScheduleFailure::Unsupported => ScheduleFailure::Unsupported,
            fsl_hybrid_reference::ScheduleFailure::Inconclusive => ScheduleFailure::Inconclusive,
            fsl_hybrid_reference::ScheduleFailure::Cancelled(cause) => {
                ScheduleFailure::Cancelled(cause)
            }
        }
    })
}

/// Derive the target mode and equality direction of a checked final-mode goal.
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
pub(crate) fn goal_mode(goal: &HybridPlanGoal) -> Option<(usize, bool)> {
    match goal {
        HybridPlanGoal::FinalMode { mode, equal } => Some((mode.get(), *equal)),
        HybridPlanGoal::Continuous(_) => None,
    }
}

/// Check whether a mode satisfies the checked final-mode goal.
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
pub(crate) fn goal_matches(target: Option<(usize, bool)>, mode: usize) -> bool {
    target.is_some_and(|(target_mode, equal)| (target_mode == mode) == equal)
}

/// Derive a finite dwell horizon from a single transition and exact checked
/// initial value, rate, and invariant bound.
#[implements("FSpec-FR-819-AC-1")]
fn path_dwell_horizon(
    source: &str,
    model: &HybridForm,
    initial_mode: usize,
    path: &[(usize, usize)],
    exec: &EvalContext<'_>,
) -> Result<Option<Rational>, Stop> {
    let [only_step] = path else {
        return Ok(None);
    };
    if only_step.0 != initial_mode {
        return Ok(None);
    }
    let Some(entries) = initial_entries_bounded(source, model, exec)? else {
        return Ok(None);
    };
    if entries.len() != 1 || entries[0].0 != initial_mode {
        return Ok(None);
    }
    let Some(mode) = model.modes.get(initial_mode) else {
        return Ok(None);
    };
    let limits = || form::LiteralLimits {
        bounds: exec.bounds(),
        storage: exec.builder(),
    };
    for equation in &mode.equations {
        exec.bounds().poll()?;
        let variable = equation.variable.name.as_str();
        let Some(initial) = model
            .initial
            .as_ref()
            .and_then(|initial| initial.entries.first())
        else {
            return Ok(None);
        };
        let Some(start) = form::equality_value(&initial.condition, variable, limits())? else {
            return Ok(None);
        };
        let Some(rate) = form::exact_literal(&equation.rate, limits())? else {
            return Ok(None);
        };
        if rate.is_zero() {
            continue;
        }
        let increasing = !rate.numerator().is_negative();
        let Some(bound) = form::invariant_bound(&mode.invariant, variable, increasing, limits())?
        else {
            return Ok(None);
        };
        let duration = if increasing {
            let gap = exact(RationalArithmetic::Subtract(&bound, &start), exec)?;
            exact(RationalArithmetic::Divide(&gap, &rate), exec)?
        } else {
            let gap = exact(RationalArithmetic::Subtract(&start, &bound), exec)?;
            let speed = exact(RationalArithmetic::Negate(&rate), exec)?;
            exact(RationalArithmetic::Divide(&gap, &speed), exec)?
        };
        if !duration.numerator().is_negative() {
            return Ok(Some(duration));
        }
    }
    Ok(None)
}

/// Resolve the checked initial conditions to their source model mode names.
#[implements("FSpec-FR-819-AC-1")]
pub fn initial_entries<'a>(
    source: &'a str,
    model: &'a HybridForm,
    bounds: &filament_exact::Bounds,
) -> Result<Option<Vec<(usize, &'a str)>>, Stop> {
    match &model.initial {
        Some(initial) => {
            let mut entries = Vec::with_capacity(initial.entries.len());
            for entry in &initial.entries {
                bounds.poll()?;
                let Some(mode) = mode_index_with_bounds(model, &entry.mode.name, bounds)? else {
                    return Ok(None);
                };
                let Some(condition) = source_expression(source, &entry.condition) else {
                    return Ok(None);
                };
                entries.push((mode, condition));
            }
            Ok(Some(entries))
        }
        None if model.modes.is_empty() => Ok(None),
        None => {
            bounds.poll()?;
            Ok(Some(vec![(0, "true")]))
        }
    }
}

fn initial_entries_bounded<'a>(
    source: &'a str,
    model: &'a HybridForm,
    exec: &EvalContext<'_>,
) -> Result<Option<Vec<(usize, &'a str)>>, Stop> {
    initial_entries(source, model, exec.bounds())
}

fn mode_index_bounded(
    model: &HybridForm,
    name: &str,
    exec: &EvalContext<'_>,
) -> Result<Option<usize>, Stop> {
    mode_index_with_bounds(model, name, exec.bounds())
}

pub(crate) fn mode_index_with_bounds(
    model: &HybridForm,
    name: &str,
    bounds: &filament_exact::Bounds,
) -> Result<Option<usize>, Stop> {
    for (index, mode) in model.modes.iter().enumerate() {
        bounds.poll()?;
        if mode.name.name == name {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

/// Resolve a checked hybrid mode name to its stable model position.
#[implements("FSpec-FR-819-AC-1")]
pub(crate) fn mode_index(model: &HybridForm, name: &str) -> Option<usize> {
    model.modes.iter().position(|mode| mode.name.name == name)
}

/// Produce a collision-free sequence of generated hybrid identifiers.
#[implements("FSpec-FR-819-AC-1")]
pub(crate) fn fresh_names(
    source: &str,
    bounds: &filament_exact::Bounds,
) -> Result<(String, String, String, String, String), Stop> {
    for suffix in 0_u64.. {
        bounds.poll()?;
        let names = (
            format!("fslPlanClock{suffix}"),
            format!("fslPlanElapsed{suffix}"),
            format!("fslPlanStep{suffix}"),
            format!("fslPlanGoal{suffix}"),
            format!("FslPlanCandidate{suffix}"),
        );
        let mut available = true;
        for name in [&names.0, &names.1, &names.2, &names.3, &names.4] {
            if source_contains_bounded(source, name, bounds)? {
                available = false;
                break;
            }
        }
        if available {
            return Ok(names);
        }
    }
    unreachable!("a fresh generated identifier set exists")
}

/// Produce a collision-free temporal claim name.
#[implements("FSpec-FR-819-AC-1")]
pub fn fresh_claim_name(
    source: &str,
    synthesis_name: &str,
    bounds: &filament_exact::Bounds,
) -> Result<String, Stop> {
    for suffix in 0_u64.. {
        bounds.poll()?;
        let name = format!("FslPlanClaim{suffix}");
        if name != synthesis_name && !source_contains_bounded(source, &name, bounds)? {
            return Ok(name);
        }
    }
    unreachable!("a fresh generated identifier exists")
}

pub(crate) fn source_contains_bounded(
    source: &str,
    needle: &str,
    bounds: &filament_exact::Bounds,
) -> Result<bool, Stop> {
    bounds.poll()?;
    let haystack = source.as_bytes();
    let needle = needle.as_bytes();
    if needle.is_empty() {
        return Ok(true);
    }
    let Some(last) = haystack.len().checked_sub(needle.len()) else {
        return Ok(false);
    };
    for start in 0..=last {
        bounds.poll()?;
        if &haystack[start..start + needle.len()] == needle {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Render an exact rational as a canonical source literal.
#[implements("FSpec-FR-819-AC-1")]
pub(crate) fn rational_text(
    value: &Rational,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<String, Stop> {
    let text = fsl_foundation::identity_text::WireLimits::new(bounds, storage);
    if text.integer_text(value.denominator())? == "1" {
        text.integer_text(value.numerator())
    } else {
        Ok(format!(
            "rational({}, {})",
            text.integer_text(value.numerator())?,
            text.integer_text(value.denominator())?
        ))
    }
}

/// Render a rational as the temporal interval bound used by generated plans.
#[implements("FSpec-FR-819-AC-1")]
pub(crate) fn temporal_interval_bounds(
    value: &Rational,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<String, Stop> {
    let text = fsl_foundation::identity_text::WireLimits::new(bounds, storage);
    if text.integer_text(value.denominator())? == "1" {
        Ok(format!("0, {}", rational_text(value, bounds, storage)?))
    } else {
        Ok(format!(
            "rational(0, 1) s, {} s",
            rational_text(value, bounds, storage)?
        ))
    }
}

/// Return the source text corresponding to a checked expression.
#[implements("FSpec-FR-819-AC-1")]
pub(crate) fn source_expression<'a>(
    source: &'a str,
    expression: &ExpressionForm,
) -> Option<&'a str> {
    let span = expression.spans.span(expression.spans.root())?;
    source.get(span.start..span.end)
}

/// Return the source text corresponding to a checked source span.
#[implements("FSpec-FR-819-AC-1")]
pub(crate) fn source_slice(source: &str, span: fsl_foundation::Span) -> Option<&str> {
    source.get(span.start..span.end)
}

/// Replace the checked model span with generated source while retaining both
/// surrounding source sections.
#[implements("FSpec-FR-819-AC-1")]
pub(crate) fn replace_model(source: &str, model: &HybridForm, generated: &str) -> Option<String> {
    let span = model.span;
    let mut output = String::with_capacity(source.len().saturating_add(generated.len()));
    output.push_str(source.get(..span.start)?);
    output.push_str(generated);
    output.push_str(source.get(span.end..)?);
    Some(output)
}

/// Enumerate positive dwell vectors in stable lexicographic order.
struct DwellVectors {
    values: Vec<u64>,
    total: u64,
    empty_pending: bool,
    done: bool,
}

impl DwellVectors {
    /// Start enumerating positive vectors of `length` summing to `total`.
    #[implements("FR-1011-AC-1")]
    fn new<E>(
        length: usize,
        total: u64,
        mut poll: impl FnMut() -> Result<(), E>,
    ) -> Result<Self, E> {
        poll()?;
        if length == 0 {
            return Ok(Self {
                values: Vec::new(),
                total,
                empty_pending: total == 0,
                done: total != 0,
            });
        }
        let length_u64 = u64::try_from(length).unwrap_or(u64::MAX);
        if total < length_u64 {
            return Ok(Self {
                values: Vec::new(),
                total,
                empty_pending: false,
                done: true,
            });
        }
        let mut values = Vec::with_capacity(length);
        for _ in 0..length {
            poll()?;
            values.push(1);
        }
        values[length - 1] = total - (length_u64 - 1);
        Ok(Self {
            values,
            total,
            empty_pending: false,
            done: false,
        })
    }

    /// Whether one or more vectors remain to be read.
    #[implements("FR-1011-AC-1")]
    fn has_next(&self) -> bool {
        self.empty_pending || !self.done
    }

    #[cfg(test)]
    fn advance(&mut self) -> bool {
        let length = self.values.len();
        for index in (0..length.saturating_sub(1)).rev() {
            let prefix = self.values[..index].iter().copied().sum::<u64>();
            let remaining_slots = u64::try_from(length - index - 1).unwrap_or(u64::MAX);
            let maximum = self.total - prefix - remaining_slots;
            if self.values[index] < maximum {
                self.values[index] += 1;
                let remaining = self.total - self.values[..=index].iter().copied().sum::<u64>();
                self.values[index + 1..].fill(1);
                let last = self.values.len() - 1;
                self.values[last] = remaining - (remaining_slots - 1);
                return true;
            }
        }
        false
    }

    fn next_bounded<E>(
        &mut self,
        mut poll: impl FnMut() -> Result<(), E>,
    ) -> Result<Option<Vec<u64>>, E> {
        if self.empty_pending {
            poll()?;
            self.empty_pending = false;
            self.done = true;
            return Ok(Some(Vec::new()));
        }
        if self.done {
            return Ok(None);
        }
        poll()?;
        let mut values = Vec::with_capacity(self.values.len());
        for value in &self.values {
            poll()?;
            values.push(*value);
        }
        self.done = !self.advance_bounded(&mut poll)?;
        Ok(Some(values))
    }

    fn advance_bounded<E>(&mut self, poll: &mut impl FnMut() -> Result<(), E>) -> Result<bool, E> {
        let length = self.values.len();
        for index in (0..length.saturating_sub(1)).rev() {
            poll()?;
            let mut prefix = 0_u64;
            for value in &self.values[..index] {
                poll()?;
                prefix += *value;
            }
            let remaining_slots = u64::try_from(length - index - 1).unwrap_or(u64::MAX);
            let maximum = self.total - prefix - remaining_slots;
            if self.values[index] < maximum {
                self.values[index] += 1;
                let mut used = 0_u64;
                for value in &self.values[..=index] {
                    poll()?;
                    used += *value;
                }
                let remaining = self.total - used;
                let last = self.values.len() - 1;
                for value in &mut self.values[index + 1..] {
                    poll()?;
                    *value = 1;
                }
                self.values[last] = remaining - (remaining_slots - 1);
                return Ok(true);
            }
        }
        Ok(false)
    }
}

#[cfg(test)]
impl Iterator for DwellVectors {
    type Item = Vec<u64>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.empty_pending {
            self.empty_pending = false;
            self.done = true;
            return Some(Vec::new());
        }
        if self.done {
            return None;
        }
        let current = self.values.clone();
        self.done = !self.advance();
        Some(current)
    }
}

#[cfg(test)]
mod tests {
    use super::DwellVectors;
    use ix_trace_rs::trace;

    #[trace("FR-1011-AC-1", "FSpec-FR-819-AC-1")]
    #[test]
    fn dwell_vectors_are_lazy_and_keep_canonical_composition_order() {
        assert_eq!(
            DwellVectors::new(2, 4, || Ok::<(), ()>(()))
                .expect("the test poll never stops")
                .collect::<Vec<_>>(),
            vec![vec![1, 3], vec![2, 2], vec![3, 1]]
        );
        assert_eq!(
            DwellVectors::new(2, 1, || Ok::<(), ()>(()))
                .expect("the test poll never stops")
                .next(),
            None
        );
        assert_eq!(
            DwellVectors::new(0, 0, || Ok::<(), ()>(()))
                .expect("the test poll never stops")
                .collect::<Vec<_>>(),
            vec![Vec::<u64>::new()]
        );
    }
}
