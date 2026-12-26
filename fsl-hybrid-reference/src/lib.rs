// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! The first-party reference hybrid provider `fsl-hybrid-reference` (FR-1019,
//! ADR-011 layer H). It implements [`fsl_replay::HybridProvider`], which
//! `fsl-replay-certificate-check` defines and `fsl-replay` re-exports, so this
//! crate sits below `fsl-analyze` with no dependency cycle.
//!
//! The class check answers a model outside the class `Unsupported`, located;
//! `check_options` refuses an option value outside its domain; a model inside
//! the class goes to the flowpipe solver of FR-1019 "Method" (`solver`), whose
//! `proved` answers carry a certificate the solver's own `check_certificate`
//! accepted and whose refutations carry a trace exact replay reproduces or a
//! validated witness (`refute`). The core checks every certificate again.

mod arith;
mod box_arithmetic;
mod model_kernel;
mod numeric;
mod options;
mod refute;
mod solver;
mod wire;

#[cfg(test)]
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::implements;
#[cfg(test)]
use ix_trace_rs::trace;
use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause, Integer, Rational};
use fsl_replay::{
    HybridAnswer, HybridPlanAnswer, HybridPlanCertificate, HybridPlanSolveRequest,
    HybridPlanVerdict, HybridProvider, HybridSolveRequest, HybridVerdict, OptionRefusal,
    SolverCoverage, SolverMethod, SolverOutcome, SolverResult, SolverStop,
};

use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckedHybridModel, ModeIndex};
pub use options::OPTION_DEFAULTS;

/// The provider's backend identity.
pub const BACKEND: &str = "fsl-hybrid-reference";

/// FR-286: this provider produces no diagnostic cause pairs of its own.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[];

/// The published `hybrid.max_solver_steps` default (FR-255).
pub const MAX_SOLVER_STEPS: u64 = 1_000_000;

/// The published `hybrid.max_solver_time` default, in seconds (FR-255).
pub const MAX_SOLVER_TIME: u64 = 60;

/// The reference provider.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReferenceProvider;

impl HybridProvider for ReferenceProvider {
    #[implements("FR-1019-AC-1", "FR-1019-AC-2", "FR-1019-AC-3")]
    fn solve(&self, request: &HybridSolveRequest<'_>, cancel: &Cancel) -> HybridAnswer {
        // Expanding a call is no Picard attempt, so the class check spends
        // none of `hybrid.max_solver_steps`. The solver's original wall-clock
        // window starts after preparation. During classification the original
        // frontend token still governs.
        let mut resources = model_kernel::Resources::new(cancel, None);
        match model_kernel::polynomial_class_gap(request.input, &mut resources) {
            Ok(Some(construct)) => HybridAnswer {
                verdict: HybridVerdict::Unsupported(construct),
                certificate: None,
            },
            Ok(None) => solver::solve(request, cancel),
            // A class check that could not finish (no body for a call)
            // leaves the class unestablished: nothing is proved or refuted.
            Err(model_kernel::Stop::Cancelled(cause)) => solver::cancelled(cause, cancel),
            Err(model_kernel::Stop::Deadline) => solver::stopped(SolverStop::Time),
            Err(model_kernel::Stop::Native(_) | model_kernel::Stop::Bounded(_)) => {
                HybridAnswer::solved(SolverResult {
                    method: SolverMethod::Unclassified,
                    outcome: SolverOutcome::Unknown(None),
                    coverage: SolverCoverage::Inductive,
                })
            }
        }
    }

    #[implements("FR-1021-AC-5", "FR-1021-AC-6")]
    fn solve_plan(
        &self,
        request: &HybridPlanSolveRequest<'_>,
        cancel: &Cancel,
    ) -> HybridPlanAnswer {
        if cancel.poll() || request.schedule.dwells.len() != request.schedule.target_modes.len() {
            return HybridPlanAnswer::inconclusive();
        }
        let mut current = request.model.initial.first().map(|entry| entry.mode.get());
        let Some(mut current) = current.take() else {
            return HybridPlanAnswer::inconclusive();
        };
        let mut transitions = Vec::with_capacity(request.schedule.dwells.len());
        for target in &request.schedule.target_modes {
            let Some(mode) = request.model.modes.get(current) else {
                return HybridPlanAnswer::inconclusive();
            };
            let candidates = mode
                .transitions
                .iter()
                .enumerate()
                .filter(|(_, transition)| transition.target == *target)
                .map(|(index, _)| index)
                .collect::<Vec<_>>();
            let [transition] = candidates.as_slice() else {
                return HybridPlanAnswer::inconclusive();
            };
            transitions.push(*transition);
            current = target.get();
        }
        if current != request.goal_mode.get() {
            return HybridPlanAnswer::inconclusive();
        }
        let answer = HybridPlanAnswer {
            verdict: HybridPlanVerdict::Validated,
            trace: None,
            exact_certificate: Some(HybridPlanCertificate {
                initial_entry: 0,
                transitions,
            }),
        };
        if matches!(answer.check_exact_certificate(request), Ok(Ok(()))) {
            answer
        } else {
            HybridPlanAnswer::inconclusive()
        }
    }

    fn check_options(&self, options: &BTreeMap<String, String>) -> Result<(), OptionRefusal> {
        options::check(options)
    }
}

#[cfg(test)]
mod tests;

/// Why preparation could not produce an exact one-step candidate.
#[derive(Debug)]
pub enum ScheduleFailure {
    /// A supported crossing does not lie on the declared dwell grid.
    GridExhausted,
    /// The model or candidate could not be admitted by this producer.
    Unsupported,
    /// A bounded kernel operation stopped before the candidate was decided.
    Inconclusive,
    /// The original caller stopped preparation with this cause.
    Cancelled(CancelCause),
}

/// Derive an exact one-step candidate through the producer's own model kernel.
/// Preparation retains its two separate reading budgets and starts no deadline.
#[implements("FR-1021-AC-3", "FR-1021-AC-4", "FR-276-AC-7")]
pub fn one_step_schedule(
    graph: &SourceCheckedGraph,
    model: &CheckedHybridModel,
    goal: ModeIndex,
    grid: &Rational,
    cancel: &Cancel,
) -> Result<fsl_replay::HybridPlanSchedule, ScheduleFailure> {
    use fsl_semantics::check::{CompareOp, HybridTerm};

    let mut reader =
        model_kernel::Reader::new(graph, model, cancel, None).map_err(schedule_read_failure)?;
    if reader.initial_entries() != 1 {
        return Err(ScheduleFailure::Unsupported);
    }
    let initial_mode = reader.initial_mode(0);
    let state = schedule_initial_point(&mut reader)?;
    let box_state = state
        .iter()
        .map(|value| -> Result<_, model_kernel::Stop> {
            Ok(fsl_replay::HybridInterval {
                lower: Some(reader.resources().numbers().copy_rational(value)?),
                upper: Some(reader.resources().numbers().copy_rational(value)?),
            })
        })
        .collect::<Result<Vec<_>, _>>()
        .map_err(schedule_read_failure)?;
    let rates = reader
        .rates(initial_mode, &box_state)
        .map_err(schedule_read_failure)?;
    let rates = rates
        .iter()
        .map(|rate| -> Result<Option<Rational>, model_kernel::Stop> {
            match (&rate.lower, &rate.upper) {
                (Some(lower), Some(upper))
                    if reader.resources().numbers().equal(lower, upper)? =>
                {
                    Ok(Some(reader.resources().numbers().copy_rational(lower)?))
                }
                _ => Ok(None),
            }
        })
        .collect::<Result<Vec<_>, _>>()
        .map_err(schedule_read_failure)?
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .ok_or(ScheduleFailure::Unsupported)?;
    let mode = model
        .modes
        .get(initial_mode)
        .ok_or(ScheduleFailure::Unsupported)?;
    let mut candidates = Vec::new();
    let mut exhausted_grid = false;
    let mut unsupported = false;
    for (index, transition) in mode
        .transitions
        .iter()
        .enumerate()
        .filter(|(_, transition)| transition.target == goal)
    {
        let HybridTerm::Compare(operator, left, right) = &transition.guard else {
            unsupported = true;
            continue;
        };
        let (variable, threshold, operator) = match (left.as_ref(), right.as_ref()) {
            (HybridTerm::Variable(variable), HybridTerm::Constant(value)) => {
                (*variable, value, *operator)
            }
            (HybridTerm::Constant(value), HybridTerm::Variable(variable)) => {
                let operator = match operator {
                    CompareOp::Eq => CompareOp::Eq,
                    CompareOp::Ne => CompareOp::Ne,
                    CompareOp::Lt => CompareOp::Gt,
                    CompareOp::Le => CompareOp::Ge,
                    CompareOp::Ge => CompareOp::Le,
                    CompareOp::Gt => CompareOp::Lt,
                };
                (*variable, value, operator)
            }
            _ => {
                unsupported = true;
                continue;
            }
        };
        let slot = variable.get();
        let (Some(start), Some(rate)) = (state.get(slot), rates.get(slot)) else {
            unsupported = true;
            continue;
        };
        let difference = reader
            .resources()
            .numbers()
            .rational_arithmetic(filament_exact::RationalArithmetic::Subtract(
                threshold, start,
            ))
            .map_err(schedule_exact_failure)?;
        let Ok(dwell) = reader
            .resources()
            .numbers()
            .divide_rational(&difference, rate)
        else {
            unsupported = true;
            continue;
        };
        if dwell.numerator().is_negative() {
            unsupported = true;
            continue;
        }
        let crosses = match operator {
            CompareOp::Ge => {
                !rate.numerator().is_negative()
                    && !rate.numerator().is_zero()
                    && reader
                        .resources()
                        .numbers()
                        .compare(start, threshold, filament_exact::OrderingOperator::Less)
                        .map_err(schedule_exact_failure)?
            }
            CompareOp::Le => {
                rate.numerator().is_negative()
                    && reader
                        .resources()
                        .numbers()
                        .compare(start, threshold, filament_exact::OrderingOperator::Greater)
                        .map_err(schedule_exact_failure)?
            }
            CompareOp::Eq => {
                !rate.numerator().is_zero()
                    && !reader
                        .resources()
                        .numbers()
                        .equal(start, threshold)
                        .map_err(schedule_exact_failure)?
            }
            CompareOp::Ne | CompareOp::Lt | CompareOp::Gt => false,
        };
        if !crosses {
            unsupported = true;
            continue;
        }
        let Ok(grid_count) = reader.resources().numbers().divide_rational(&dwell, grid) else {
            unsupported = true;
            continue;
        };
        if grid_count.denominator() != &Integer::from(1_i64) {
            exhausted_grid = true;
            continue;
        }
        candidates.push((index, dwell));
    }
    let [(_transition, dwell)] = candidates.as_slice() else {
        return if candidates.is_empty() && exhausted_grid && !unsupported {
            Err(ScheduleFailure::GridExhausted)
        } else {
            Err(ScheduleFailure::Unsupported)
        };
    };
    Ok(fsl_replay::HybridPlanSchedule {
        dwells: vec![reader
            .resources()
            .numbers()
            .copy_rational(dwell)
            .map_err(schedule_exact_failure)?],
        target_modes: vec![goal],
    })
}

#[implements("FR-1021-AC-4", "FR-276-AC-7")]
fn schedule_read_failure(stop: model_kernel::Stop) -> ScheduleFailure {
    match stop {
        model_kernel::Stop::Cancelled(cause) => ScheduleFailure::Cancelled(cause),
        model_kernel::Stop::Bounded(_) => ScheduleFailure::Inconclusive,
        // Preparation has no solver deadline. Native denials retain priority
        // without consulting a cancellation that might have arrived later.
        model_kernel::Stop::Native(_) | model_kernel::Stop::Deadline => {
            ScheduleFailure::Unsupported
        }
    }
}

fn schedule_exact_failure(stop: filament_exact::Stop) -> ScheduleFailure {
    schedule_read_failure(model_kernel::Stop::from(stop))
}

#[implements("FR-1021-AC-4", "FR-276-AC-7")]
fn schedule_initial_point(
    reader: &mut model_kernel::Reader<'_, '_>,
) -> Result<Vec<Rational>, ScheduleFailure> {
    let initial = reader
        .initial_hull(0)
        .map_err(schedule_read_failure)?
        .ok_or(ScheduleFailure::Unsupported)?;
    if !initial.defined {
        return Err(ScheduleFailure::Unsupported);
    }
    let zero = reader
        .resources()
        .numbers()
        .from_integer(&Integer::zero())
        .map_err(schedule_exact_failure)?;
    let mut point = Vec::with_capacity(initial.hull.len());
    for interval in &initial.hull {
        let contains_zero = match &interval.lower {
            Some(lower) => reader
                .resources()
                .numbers()
                .compare(lower, &zero, filament_exact::OrderingOperator::LessOrEqual)
                .map_err(schedule_exact_failure)?,
            None => true,
        } && match &interval.upper {
            Some(upper) => reader
                .resources()
                .numbers()
                .compare(
                    upper,
                    &zero,
                    filament_exact::OrderingOperator::GreaterOrEqual,
                )
                .map_err(schedule_exact_failure)?,
            None => true,
        };
        let value = if contains_zero {
            &zero
        } else if let Some(lower) = &interval.lower {
            lower
        } else if let Some(upper) = &interval.upper {
            upper
        } else {
            &zero
        };
        point.push(
            reader
                .resources()
                .numbers()
                .copy_rational(value)
                .map_err(schedule_exact_failure)?,
        );
    }
    if reader
        .satisfies_initial(0, &point)
        .map_err(schedule_read_failure)?
    {
        Ok(point)
    } else {
        Err(ScheduleFailure::Unsupported)
    }
}

#[cfg(test)]
fn schedule_test_graph(initial: &str, rate: &str, guard: &str) -> SourceCheckedGraph {
    let source = fsl_foundation::source::SourceIdentity::new("test", "producer-plan");
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Tank using p {{\n\
           initial {{ mode Fill when {{ {initial} }}; }}\n\
           mode Fill invariant {{ true }} flow {{ h' = {rate}; }}\n\
             transition to Drain when {{ {guard} }} reset {{ h = h }};\n\
           mode Drain invariant {{ true }} flow {{ h' = 0; }}\n\
         }}\n"
    );
    let cancel = Cancel::new();
    let context = FixtureContext::new().with_cancel(cancel.clone());
    let limits = fsl_replay::spine::SpineLimits::default();
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = fsl_replay::spine::DependencyInput::default();
    let parsed = fsl_replay::spine::parse(
        &fsl_replay::spine::ParseRequest {
            source: &source,
            path: "producer-plan.native",
            bytes: unit.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("the authored hybrid source parses")
    .into_value();
    let models = fsl_replay::spine::select(
        &parsed,
        &packages,
        limits.model,
        context.bounds(),
        context.storage(),
    )
    .expect("the hybrid source needs no external model")
    .into_value();
    fsl_replay::spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "producer-plan".to_owned(),
            &models,
            &dependencies,
            limits,
            context.bounds(),
            context.storage(),
        ),
    )
    .expect("the authored hybrid model checks")
    .into_value()
    .package()
    .checker_record()
    .checked_copy(context.bounds(), context.storage())
    .expect("checked graph copy fits fixture limits")
}

#[cfg(test)]
#[trace("FR-1021-AC-4")]
#[test]
fn one_step_producer_preserves_exact_crossings_initial_choices_and_grid() {
    let grid = fixture_rational(1, 1);
    for (initial, rate, guard, expected) in [
        ("h <= 10", "1", "h >= 8", 8_i64),
        ("h >= 2 and h <= 10", "2", "8 <= h", 3),
        ("h <= -2", "2", "h >= 4", 3),
        ("h >= 10", "-2", "h <= 4", 3),
    ] {
        let graph = schedule_test_graph(initial, rate, guard);
        let model = &graph.hybrid_models()[0];
        let goal = ModeIndex::new(1);
        let schedule = one_step_schedule(&graph, model, goal, &grid, &Cancel::new())
            .unwrap_or_else(|error| {
                panic!("the producer crossing {initial}; {rate}; {guard}: {error:?}")
            });
        assert_eq!(
            schedule.dwells,
            vec![fixture_rational(expected, 1)],
            "{initial}; {rate}; {guard}"
        );
        assert_eq!(schedule.target_modes, vec![goal]);
        let missed_grid = fixture_rational(expected + 1, 1);
        assert!(matches!(
            one_step_schedule(&graph, model, goal, &missed_grid, &Cancel::new()),
            Err(ScheduleFailure::GridExhausted)
        ));
    }
    let graph = schedule_test_graph("h <= -2", "-2", "h <= -8");
    assert!(
        matches!(
            one_step_schedule(
                &graph,
                &graph.hybrid_models()[0],
                ModeIndex::new(1),
                &grid,
                &Cancel::new()
            ),
            Err(ScheduleFailure::Unsupported)
        ),
        "a raw negated guard constant remains outside the supported fragment"
    );
    let graph = schedule_test_graph("h > 2 and h < 10", "1", "h >= 8");
    assert!(
        matches!(
            one_step_schedule(
                &graph,
                &graph.hybrid_models()[0],
                ModeIndex::new(1),
                &grid,
                &Cancel::new()
            ),
            Err(ScheduleFailure::Unsupported)
        ),
        "an endpoint outside the strict initial condition is not accepted"
    );
}

#[cfg(test)]
#[trace("FR-1021-AC-4", "FR-276-AC-7")]
#[test]
fn one_step_producer_preserves_original_preparation_cancellation() {
    let graph = schedule_test_graph("h <= 10", "1", "h >= 8");
    let grid = fixture_rational(1, 1);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let result = one_step_schedule(
            &graph,
            &graph.hybrid_models()[0],
            ModeIndex::new(1),
            &grid,
            &cancel,
        );
        assert!(matches!(result, Err(ScheduleFailure::Cancelled(actual)) if actual == cause));
        assert_eq!(cancel.tripped(), Some(cause));
    }
}
