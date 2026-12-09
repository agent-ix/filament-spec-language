// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked hybrid-plan derivation and source-preserving rendering adapters.

use filament_exact::{Integer, Rational};
use fsl_forms::{BinaryOperator, ExprNode, ExpressionForm, HybridForm};
use fsl_semantics::check::{CheckedHybridModel, CheckedHybridSynthesis, HybridPlanGoal};
use ix_trace_rs::implements;

use crate::plan_search::{PlanLimit, PlanSearchLimits};

/// Why an emitted hybrid candidate did not pass checked-package admission.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum HybridCandidateAdmissionFailure {
    /// Evidence derived from the source model could not be assembled.
    #[error("candidate package evidence could not be assembled")]
    Evidence,
    /// The emitted candidate was refused by checked-package admission.
    #[error("candidate package admission refused the emitted bytes")]
    Admission,
}

/// Why an emitted hybrid candidate could not be validated by an analyzer.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum HybridCandidateValidationFailure {
    /// Candidate bytes failed independent checked-package admission.
    #[error(transparent)]
    Admission(#[from] HybridCandidateAdmissionFailure),
    /// The provider returned a trace that violates the input bounds.
    #[error("provider trace {code} at {pointer} violates its bounds")]
    InvalidTrace { code: String, pointer: String },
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
    /// Candidate paths admitted to the search frontier.
    pub states: u64,
    /// Transitions and dwell assignments examined.
    pub work: u64,
}

/// Why source-derived hybrid plan search stopped before exhausting its space.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HybridCandidateStop {
    /// A caller limit was exhausted.
    Limit { limit: &'static str, value: u64 },
    /// The caller's deadline elapsed.
    Deadline,
    /// The caller cancelled the operation.
    Cancelled(filament_exact::CancelCause),
    /// No finite dwell grid covers the remaining hybrid state space.
    GridExhausted(filament_exact::Rational),
}

/// Result of enumerating hybrid candidates and asking the caller to settle them.
#[derive(Clone, Debug)]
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
    Exhausted { counts: HybridCandidateCounts },
    /// Search stopped at a finite bound.
    Stopped {
        counts: HybridCandidateCounts,
        cause: HybridCandidateStop,
    },
}

struct CandidateMeter {
    counts: HybridCandidateCounts,
    max_states: u64,
    max_work: u64,
    deadline_ms: Option<u64>,
    started: std::time::Instant,
}

impl CandidateMeter {
    fn new(limits: &PlanSearchLimits, deadline_ms: Option<u64>) -> Self {
        Self {
            counts: HybridCandidateCounts::default(),
            max_states: limits.get(PlanLimit::MaxStates),
            max_work: limits.get(PlanLimit::MaxWork),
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

    #[implements("FR-1011-AC-1")]
    fn charge_work(&mut self) -> Result<(), HybridCandidateStop> {
        self.check_deadline()?;
        if self.counts.work >= self.max_work {
            return Err(HybridCandidateStop::Limit {
                limit: "max_work",
                value: self.max_work,
            });
        }
        self.counts.work += 1;
        Ok(())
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

/// Enumerate source-derived paths and dwell assignments, returning the first
/// candidate the command callback proves. Request decoding, candidate
/// compilation and settlement remain owned by the command edge.
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2", "FR-1011-AC-1")]
pub fn search_candidates<T, E>(
    source: &str,
    model: &HybridForm,
    checked_model: &CheckedHybridModel,
    checked_graph: &fsl_semantics::CheckedGraph,
    synthesis: &CheckedHybridSynthesis,
    minimum: u64,
    maximum: u64,
    grid: &filament_exact::Rational,
    limits: &PlanSearchLimits,
    deadline_ms: Option<u64>,
    cancel: &filament_exact::Cancel,
    mut settle: impl FnMut(
        &str,
        &str,
        &[crate::hybrid_plan_rendering::ScheduledTransition],
    ) -> Result<Option<T>, E>,
) -> Result<HybridCandidateSearch<T>, E> {
    let mut meter = CandidateMeter::new(limits, deadline_ms);
    let Some(initial) = initial_entries(source, model).and_then(|entries| {
        let [(mode, _)] = entries.as_slice() else {
            return None;
        };
        Some(*mode)
    }) else {
        return Ok(HybridCandidateSearch::Stopped {
            counts: meter.counts,
            cause: HybridCandidateStop::Limit {
                limit: "max_work",
                value: limits.get(PlanLimit::MaxWork),
            },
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
        if paths.is_empty() {
            break;
        }
        if length >= minimum {
            for state in &paths {
                if let Err(cause) = meter.check_deadline() {
                    return Ok(HybridCandidateSearch::Stopped {
                        counts: meter.counts,
                        cause,
                    });
                }
                let path = &state.path;
                let dwell_horizon = path_dwell_horizon(source, model, initial, path);
                let mut total = 0_u64;
                loop {
                    if let Err(cause) = meter.check_deadline() {
                        return Ok(HybridCandidateSearch::Stopped {
                            counts: meter.counts,
                            cause,
                        });
                    }
                    let total_dwell = grid.mul(&filament_exact::Rational::from_integer(
                        filament_exact::Integer::from(total),
                    ));
                    if dwell_horizon
                        .as_ref()
                        .is_some_and(|maximum| total_dwell > *maximum)
                    {
                        break;
                    }
                    let mut dwell_vectors = DwellVectors::new(path.len(), total);
                    while dwell_vectors.has_next() {
                        if let Err(cause) = meter.charge_work() {
                            return Ok(HybridCandidateSearch::Stopped {
                                counts: meter.counts,
                                cause,
                            });
                        }
                        let Some(dwell_values) = dwell_vectors.next() else {
                            break;
                        };
                        let schedule = path
                            .iter()
                            .zip(&dwell_values)
                            .map(|(&(source_mode, transition), multiplier)| {
                                crate::hybrid_plan_rendering::ScheduledTransition {
                                    source_mode,
                                    transition,
                                    operation: model.modes[source_mode].transitions[transition]
                                        .target
                                        .name
                                        .clone(),
                                    dwell: grid.mul(&filament_exact::Rational::from_integer(
                                        filament_exact::Integer::from(*multiplier),
                                    )),
                                }
                            })
                            .collect::<Vec<_>>();
                        let Some(candidate) = crate::hybrid_plan_rendering::candidate_source(
                            source,
                            model,
                            checked_model,
                            checked_graph,
                            synthesis.form(),
                            &schedule,
                            synthesis.goal(),
                        ) else {
                            continue;
                        };
                        let claim = fresh_claim_name(source, synthesis.name());
                        let value = settle(&candidate, &claim, &schedule)?;
                        if let Err(cause) = meter.check_deadline() {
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
            match expand_candidate_paths(model, &paths, &mut meter) {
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
    if let Some(cause) = cancel.cause() {
        return Ok(HybridCandidateSearch::Stopped {
            counts: meter.counts,
            cause: HybridCandidateStop::Cancelled(cause),
        });
    }
    Ok(HybridCandidateSearch::Exhausted {
        counts: meter.counts,
    })
}

fn expand_candidate_paths(
    model: &HybridForm,
    paths: &[CandidatePathState],
    meter: &mut CandidateMeter,
) -> Result<Vec<CandidatePathState>, HybridCandidateStop> {
    meter.check_deadline()?;
    let mut output = Vec::new();
    for state in paths {
        let Some(current) = model.modes.get(state.mode) else {
            continue;
        };
        for (index, transition) in current.transitions.iter().enumerate() {
            meter.charge_work()?;
            let Some(target) = mode_index(model, &transition.target.name) else {
                continue;
            };
            meter.admit_state()?;
            let mut next = state.path.clone();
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
    read_limits: fsl_package::V2ReadLimits,
) -> Result<(), HybridCandidateAdmissionFailure> {
    let evidence =
        fsl_package::checked_package_evidence(model_documents, &std::collections::BTreeMap::new())
            .map_err(|_| HybridCandidateAdmissionFailure::Evidence)?;
    let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let mut budget = read_limits.native_join_budget();
    fsl_package::admit_checked_package_with_catalog(
        package_bytes,
        &evidence,
        &definition_catalog,
        read_limits,
        &mut budget,
    )
    .map_err(|_| HybridCandidateAdmissionFailure::Admission)?;
    Ok(())
}

/// Independently admit and ask the registered provider to validate a
/// final-mode hybrid-plan candidate.
#[implements("FSpec-FR-819-AC-1")]
pub fn validate_final_mode_candidate(
    graph: &fsl_semantics::CheckedGraph,
    package_bytes: &[u8],
    model_documents: &fsl_semantics::model::intake::ModelPackageInput,
    read_limits: fsl_package::V2ReadLimits,
    synthesis: &fsl_semantics::check::CheckedHybridSynthesis,
    authored_model: &HybridForm,
    schedule: &[crate::hybrid_plan_rendering::ScheduledTransition],
    goal: &HybridPlanGoal,
    claim_name: &str,
    engines: &crate::analyze::Engines,
    cancel: &filament_exact::Cancel,
    remaining_deadline_ms: Option<u64>,
) -> Result<FinalModeCandidateValidation, HybridCandidateValidationFailure> {
    admit_candidate(package_bytes, model_documents, read_limits)?;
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
        let Some(source_mode) = model.modes.get(mode.get()) else {
            return Ok(FinalModeCandidateValidation::NotApplicable);
        };
        if source_mode.transitions.len() != 1 {
            return Ok(FinalModeCandidateValidation::NotApplicable);
        }
        let Some(transition) = source_mode.transitions.first() else {
            return Ok(FinalModeCandidateValidation::NotApplicable);
        };
        dwells.push(step.dwell.clone());
        target_modes.push(transition.target);
        mode = transition.target;
    }
    let Some(terminal) = model.modes.get(mode.get()) else {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    };
    if (terminal.name.as_str() == expected_name) != equal {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    }
    let Some(claim_node) = graph
        .hybrid_claim_sites()
        .iter()
        .find(|site| site.name == claim_name)
        .map(|site| site.identity.clone())
    else {
        return Ok(FinalModeCandidateValidation::NotApplicable);
    };
    let Ok(wire) = fsl_semantics::check::wire_id::WireGraph::read_package_bytes(package_bytes)
    else {
        return Ok(FinalModeCandidateValidation::NotApplicable);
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
    if let Err(trace_error) = answer.check_trace_bounds() {
        return Err(HybridCandidateValidationFailure::InvalidTrace {
            code: trace_error.code.as_str().to_owned(),
            pointer: trace_error.pointer,
        });
    }
    let certificate_check = answer.check_exact_certificate(&provider_request);
    drop(provider_request);
    Ok(
        if answer.verdict == fsl_replay::HybridPlanVerdict::Validated && certificate_check.is_ok() {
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
        let failure = admit_candidate(
            b"not a checked package",
            &fsl_semantics::model::intake::ModelPackageInput::default(),
            fsl_package::V2ReadLimits::fixture(),
        )
        .expect_err("invalid bytes are rejected by checked-package admission");

        assert_eq!(failure, HybridCandidateAdmissionFailure::Admission);
    }
}

/// Why preparation could not produce an exact one-step hybrid candidate.
pub use fsl_hybrid_reference::ScheduleFailure;

/// Derive a checked one-step candidate through the hybrid reference provider.
#[implements("FR-1021-AC-3", "FR-1021-AC-4", "FR-276-AC-7")]
pub fn one_step_schedule(
    graph: &fsl_semantics::CheckedGraph,
    model: &fsl_semantics::check::CheckedHybridModel,
    goal: fsl_semantics::check::ModeIndex,
    grid: &Rational,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::HybridPlanSchedule, ScheduleFailure> {
    fsl_hybrid_reference::one_step_schedule(graph, model, goal, grid, cancel)
}

/// Derive the target mode and equality direction of a checked final-mode goal.
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
pub fn goal_mode(goal: &HybridPlanGoal) -> Option<(usize, bool)> {
    match goal {
        HybridPlanGoal::FinalMode { mode, equal } => Some((mode.get(), *equal)),
        HybridPlanGoal::Continuous(_) => None,
    }
}

/// Check whether a mode satisfies the checked final-mode goal.
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
pub fn goal_matches(target: Option<(usize, bool)>, mode: usize) -> bool {
    target.is_some_and(|(target_mode, equal)| (target_mode == mode) == equal)
}

/// Derive a finite dwell horizon from a single transition and exact checked
/// initial value, rate, and invariant bound.
#[implements("FSpec-FR-819-AC-1")]
pub fn path_dwell_horizon(
    source: &str,
    model: &HybridForm,
    initial_mode: usize,
    path: &[(usize, usize)],
) -> Option<Rational> {
    let [only_step] = path else {
        return None;
    };
    if only_step.0 != initial_mode {
        return None;
    }
    let entries = initial_entries(source, model)?;
    if entries.len() != 1 || entries[0].0 != initial_mode {
        return None;
    }
    let mode = model.modes.get(initial_mode)?;
    for equation in &mode.equations {
        let variable = equation.variable.name.as_str();
        let initial = model.initial.as_ref()?.entries.first()?;
        let start = equality_value(&initial.condition, variable)?;
        let rate = exact_literal(&equation.rate)?;
        let zero = Rational::from_integer(Integer::zero());
        if rate == zero {
            continue;
        }
        let bound = invariant_bound(&mode.invariant, variable, rate > zero)?;
        let duration = if rate > zero {
            bound.sub(&start).div(&rate)?
        } else {
            start.sub(&bound).div(&rate.neg())?
        };
        if duration >= zero {
            return Some(duration);
        }
    }
    None
}

/// Resolve the checked initial conditions to their source model mode names.
#[implements("FSpec-FR-819-AC-1")]
pub fn initial_entries<'a>(
    source: &'a str,
    model: &'a HybridForm,
) -> Option<Vec<(usize, &'a str)>> {
    match &model.initial {
        Some(initial) => initial
            .entries
            .iter()
            .map(|entry| {
                Some((
                    mode_index(model, &entry.mode.name)?,
                    source_expression(source, &entry.condition)?,
                ))
            })
            .collect(),
        None if model.modes.is_empty() => None,
        None => Some(vec![(0, "true")]),
    }
}

/// Resolve a checked hybrid mode name to its stable model position.
#[implements("FSpec-FR-819-AC-1")]
pub fn mode_index(model: &HybridForm, name: &str) -> Option<usize> {
    model.modes.iter().position(|mode| mode.name.name == name)
}

fn equality_value(expression: &ExpressionForm, variable: &str) -> Option<Rational> {
    fn find(root: fsl_forms::ExprRef<'_>, variable: &str) -> Option<Rational> {
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = root.node()
        else {
            return None;
        };
        if *operator == BinaryOperator::And {
            return find(root.at(*left), variable).or_else(|| find(root.at(*right), variable));
        }
        if *operator != BinaryOperator::Equal {
            return None;
        }
        if expression_name(root.at(*left)) == Some(variable) {
            return exact_literal_ref(root.at(*right));
        }
        if expression_name(root.at(*right)) == Some(variable) {
            return exact_literal_ref(root.at(*left));
        }
        None
    }
    find(expression.expression.root(), variable)
}

#[implements("FSpec-FR-819-AC-1")]
fn invariant_bound(expression: &ExpressionForm, variable: &str, upper: bool) -> Option<Rational> {
    fn find(root: fsl_forms::ExprRef<'_>, variable: &str, upper: bool) -> Option<Rational> {
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = root.node()
        else {
            return None;
        };
        if *operator == BinaryOperator::And {
            return find(root.at(*left), variable, upper)
                .or_else(|| find(root.at(*right), variable, upper));
        }
        let accepted = if upper {
            matches!(operator, BinaryOperator::Less | BinaryOperator::LessOrEqual)
        } else {
            matches!(
                operator,
                BinaryOperator::Greater | BinaryOperator::GreaterOrEqual
            )
        };
        if !accepted {
            return None;
        }
        if expression_name(root.at(*left)) == Some(variable) {
            return exact_literal_ref(root.at(*right));
        }
        None
    }
    find(expression.expression.root(), variable, upper)
}

#[implements("FSpec-FR-819-AC-1")]
fn exact_literal(expression: &ExpressionForm) -> Option<Rational> {
    exact_literal_ref(expression.expression.root())
}

#[implements("FSpec-FR-819-AC-1")]
fn exact_literal_ref(expression: fsl_forms::ExprRef<'_>) -> Option<Rational> {
    match expression.node() {
        ExprNode::Integer(value) => Some(Rational::from_integer(value.clone())),
        ExprNode::Rational(numerator, denominator) => {
            Rational::new(numerator.clone(), denominator.clone()).ok()
        }
        ExprNode::Negate(inner) => Some(exact_literal_ref(expression.at(*inner))?.neg()),
        _ => None,
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn expression_name(expression: fsl_forms::ExprRef<'_>) -> Option<&str> {
    match expression.node() {
        ExprNode::Name(name) => Some(name.name.as_str()),
        _ => None,
    }
}

/// Produce a collision-free sequence of generated hybrid identifiers.
#[implements("FSpec-FR-819-AC-1")]
pub fn fresh_names(source: &str) -> (String, String, String, String, String) {
    for suffix in 0_u64.. {
        let names = (
            format!("fslPlanClock{suffix}"),
            format!("fslPlanElapsed{suffix}"),
            format!("fslPlanStep{suffix}"),
            format!("fslPlanGoal{suffix}"),
            format!("FslPlanCandidate{suffix}"),
        );
        if [&names.0, &names.1, &names.2, &names.3, &names.4]
            .into_iter()
            .all(|name| !source.contains(name))
        {
            return names;
        }
    }
    unreachable!("a fresh generated identifier set exists")
}

/// Produce a collision-free temporal claim name.
#[implements("FSpec-FR-819-AC-1")]
pub fn fresh_claim_name(source: &str, synthesis_name: &str) -> String {
    for suffix in 0_u64.. {
        let name = format!("FslPlanClaim{suffix}");
        if name != synthesis_name && !source.contains(&name) {
            return name;
        }
    }
    unreachable!("a fresh generated identifier exists")
}

/// Render an exact rational as a canonical source literal.
#[implements("FSpec-FR-819-AC-1")]
pub fn rational_text(value: &Rational) -> String {
    if value.denominator().to_string() == "1" {
        value.numerator().to_string()
    } else {
        format!("rational({}, {})", value.numerator(), value.denominator())
    }
}

/// Render a rational as the temporal interval bound used by generated plans.
#[implements("FSpec-FR-819-AC-1")]
pub fn temporal_interval_bounds(value: &Rational) -> String {
    if value.denominator().to_string() == "1" {
        format!("0, {}", rational_text(value))
    } else {
        format!("rational(0, 1) s, {} s", rational_text(value))
    }
}

/// Return the source text corresponding to a checked expression.
#[implements("FSpec-FR-819-AC-1")]
pub fn source_expression<'a>(source: &'a str, expression: &ExpressionForm) -> Option<&'a str> {
    let span = expression.spans.span(expression.spans.root())?;
    source.get(span.start..span.end)
}

/// Return the source text corresponding to a checked source span.
#[implements("FSpec-FR-819-AC-1")]
pub fn source_slice(source: &str, span: fsl_foundation::Span) -> Option<&str> {
    source.get(span.start..span.end)
}

/// Replace the checked model span with generated source while retaining both
/// surrounding source sections.
#[implements("FSpec-FR-819-AC-1")]
pub fn replace_model(source: &str, model: &HybridForm, generated: &str) -> Option<String> {
    let span = model.span;
    let mut output = String::with_capacity(source.len().saturating_add(generated.len()));
    output.push_str(source.get(..span.start)?);
    output.push_str(generated);
    output.push_str(source.get(span.end..)?);
    Some(output)
}

/// Enumerate positive dwell vectors in stable lexicographic order.
pub struct DwellVectors {
    values: Vec<u64>,
    total: u64,
    empty_pending: bool,
    done: bool,
}

impl DwellVectors {
    /// Start enumerating positive vectors of `length` summing to `total`.
    #[implements("FR-1011-AC-1")]
    pub fn new(length: usize, total: u64) -> Self {
        if length == 0 {
            return Self {
                values: Vec::new(),
                total,
                empty_pending: total == 0,
                done: total != 0,
            };
        }
        let length_u64 = u64::try_from(length).unwrap_or(u64::MAX);
        if total < length_u64 {
            return Self {
                values: Vec::new(),
                total,
                empty_pending: false,
                done: true,
            };
        }
        let mut values = vec![1; length];
        values[length - 1] = total - (length_u64 - 1);
        Self {
            values,
            total,
            empty_pending: false,
            done: false,
        }
    }

    /// Whether one or more vectors remain to be read.
    #[implements("FR-1011-AC-1")]
    pub fn has_next(&self) -> bool {
        self.empty_pending || !self.done
    }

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
}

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
            DwellVectors::new(2, 4).collect::<Vec<_>>(),
            vec![vec![1, 3], vec![2, 2], vec![3, 1]]
        );
        assert_eq!(DwellVectors::new(2, 1).next(), None);
        assert_eq!(
            DwellVectors::new(0, 0).collect::<Vec<_>>(),
            vec![Vec::<u64>::new()]
        );
    }
}
