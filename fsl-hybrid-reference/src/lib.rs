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
mod options;
mod refute;
mod solver;
mod wire;

use ix_trace_rs::implements;
#[cfg(test)]
use ix_trace_rs::trace;
use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause, Integer, Rational};
use fsl_replay::{
    HybridAnswer, HybridPlanAnswer, HybridPlanCertificate, HybridPlanSolveRequest,
    HybridPlanVerdict, HybridProvider, HybridReplayMeter, HybridSolveRequest, HybridVerdict,
    OptionRefusal, SolverCoverage, SolverMethod, SolverOutcome, SolverResult, SolverStop,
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

/// The work units the class check may spend expanding calls.
const CLASS_WORK_UNITS: u64 = 1_000_000;

/// The reference provider.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReferenceProvider;

impl HybridProvider for ReferenceProvider {
    #[implements("FR-1019-AC-1", "FR-1019-AC-2", "FR-1019-AC-3")]
    fn solve(&self, request: &HybridSolveRequest<'_>, cancel: &Cancel) -> HybridAnswer {
        // Expanding a call is no Picard attempt, so the class check has a
        // bound of its own and spends none of `hybrid.max_solver_steps`.
        let mut meter = HybridReplayMeter::new(CLASS_WORK_UNITS);
        // The solver's original wall-clock window starts after preparation.
        // During classification the original frontend token still governs.
        let mut resources = model_kernel::Resources::new(&mut meter, cancel, None);
        match model_kernel::polynomial_class_gap(request.graph, request.model, &mut resources) {
            Ok(Some(construct)) => HybridAnswer {
                verdict: HybridVerdict::Unsupported(construct),
                certificate: None,
            },
            Ok(None) => solver::solve(request, cancel),
            // A class check that could not finish (its own bound spent, or no
            // body for a call) leaves the class unestablished: nothing is
            // proved or refuted.
            Err(model_kernel::Stop::Cancelled(cause)) => solver::cancelled(cause, cancel),
            Err(model_kernel::Stop::Deadline) => solver::stopped(SolverStop::Time),
            Err(model_kernel::Stop::Native(_)) => HybridAnswer::solved(SolverResult {
                method: SolverMethod::Unclassified,
                outcome: SolverOutcome::Unknown(None),
                coverage: SolverCoverage::Inductive,
            }),
        }
    }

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
        if answer.check_exact_certificate(request).is_ok() {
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

    let mut meter = fsl_replay::HybridReplayMeter::new(100_000);
    let mut reader = model_kernel::Reader::new(graph, model, &mut meter, cancel, None)
        .map_err(schedule_read_failure)?;
    if reader.initial_entries() != 1 {
        return Err(ScheduleFailure::Unsupported);
    }
    let initial_mode = reader.initial_mode(0);
    let state = schedule_initial_point(graph, model, cancel)?;
    let box_state = state
        .iter()
        .cloned()
        .map(|value| fsl_replay::HybridInterval {
            lower: Some(value.clone()),
            upper: Some(value),
        })
        .collect::<Vec<_>>();
    let rates = reader
        .rates(initial_mode, &box_state)
        .map_err(schedule_read_failure)?;
    let rates = rates
        .iter()
        .map(|rate| match (&rate.lower, &rate.upper) {
            (Some(lower), Some(upper)) if lower == upper => Some(lower.clone()),
            _ => None,
        })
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
        let Some(dwell) = threshold.sub(start).div(rate) else {
            unsupported = true;
            continue;
        };
        if dwell.numerator().is_negative() {
            unsupported = true;
            continue;
        }
        let crosses = match operator {
            CompareOp::Ge => {
                !rate.numerator().is_negative() && !rate.numerator().is_zero() && start < threshold
            }
            CompareOp::Le => rate.numerator().is_negative() && start > threshold,
            CompareOp::Eq => !rate.numerator().is_zero() && start != threshold,
            CompareOp::Ne | CompareOp::Lt | CompareOp::Gt => false,
        };
        if !crosses {
            unsupported = true;
            continue;
        }
        let Some(grid_count) = dwell.div(grid) else {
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
        dwells: vec![dwell.clone()],
        target_modes: vec![goal],
    })
}

#[implements("FR-1021-AC-4", "FR-276-AC-7")]
fn schedule_read_failure(stop: model_kernel::Stop) -> ScheduleFailure {
    match stop {
        model_kernel::Stop::Cancelled(cause) => ScheduleFailure::Cancelled(cause),
        // Preparation has no solver deadline. Native denials retain priority
        // without consulting a cancellation that might have arrived later.
        model_kernel::Stop::Native(_) | model_kernel::Stop::Deadline => {
            ScheduleFailure::Unsupported
        }
    }
}

#[implements("FR-1021-AC-4", "FR-276-AC-7")]
fn schedule_initial_point(
    graph: &SourceCheckedGraph,
    model: &CheckedHybridModel,
    cancel: &Cancel,
) -> Result<Vec<Rational>, ScheduleFailure> {
    let mut meter = HybridReplayMeter::new(100_000);
    let mut reader = model_kernel::Reader::new(graph, model, &mut meter, cancel, None)
        .map_err(schedule_read_failure)?;
    let initial = reader
        .initial_hull(0)
        .map_err(schedule_read_failure)?
        .ok_or(ScheduleFailure::Unsupported)?;
    if !initial.defined {
        return Err(ScheduleFailure::Unsupported);
    }
    let zero = Rational::from_integer(Integer::zero());
    let point = initial
        .hull
        .iter()
        .map(|interval| {
            let contains_zero = interval.lower.as_ref().is_none_or(|lower| lower <= &zero)
                && interval.upper.as_ref().is_none_or(|upper| upper >= &zero);
            if contains_zero {
                zero.clone()
            } else if let Some(lower) = &interval.lower {
                lower.clone()
            } else if let Some(upper) = &interval.upper {
                upper.clone()
            } else {
                zero.clone()
            }
        })
        .collect::<Vec<_>>();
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
    let models = fsl_replay::spine::select(&parsed, &packages, limits.model, &cancel)
        .expect("the hybrid source needs no external model")
        .into_value();
    fsl_replay::spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "producer-plan".to_owned(),
            &models,
            &dependencies,
            limits,
            &cancel,
        ),
    )
    .expect("the authored hybrid model checks")
    .into_value()
    .package()
    .checker_record()
    .clone()
}

#[cfg(test)]
#[trace("FR-1021-AC-4")]
#[test]
fn one_step_producer_preserves_exact_crossings_initial_choices_and_grid() {
    let grid = Rational::from_integer(Integer::from(1_i64));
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
            vec![Rational::from_integer(Integer::from(expected))],
            "{initial}; {rate}; {guard}"
        );
        assert_eq!(schedule.target_modes, vec![goal]);
        let missed_grid = Rational::from_integer(Integer::from(expected + 1));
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
    let grid = Rational::from_integer(Integer::from(1_i64));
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

#[cfg(test)]
#[trace("FR-1021-AC-4", "FR-276-AC-7")]
#[test]
fn one_step_producer_stops_at_each_preparation_charge() {
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, OnceLock};

    let graph = schedule_test_graph("h <= 10", "1", "h >= 8");
    let model = &graph.hybrid_models()[0];
    let goal = ModeIndex::new(1);
    let grid = Rational::from_integer(Integer::from(1_i64));
    let counting = Cancel::new();
    let _counting = counting.count_charges();
    one_step_schedule(&graph, model, goal, &grid, &counting)
        .expect("the uncancelled source derives a candidate");
    let total = counting.charges();
    assert!(
        total > 0,
        "the original handle observes preparation charges"
    );
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        for at in 1..=total {
            let slot = Arc::new(OnceLock::<Cancel>::new());
            let weak = Arc::downgrade(&slot);
            let polls = AtomicU32::new(0);
            let cancel = Cancel::observing(move || {
                if polls.fetch_add(1, Ordering::Relaxed) + 1 == at {
                    weak.upgrade()
                        .expect("the run owns the cancellation slot")
                        .get()
                        .expect("the original handle is installed")
                        .cancel(cause);
                }
            });
            slot.set(cancel.clone())
                .expect("the handle is installed once");
            let result = one_step_schedule(&graph, model, goal, &grid, &cancel);
            assert!(
                matches!(result, Err(ScheduleFailure::Cancelled(actual)) if actual == cause),
                "preparation charge {at} of {total}: {result:?}"
            );
            assert_eq!(cancel.tripped(), Some(cause));
        }
    }
}
