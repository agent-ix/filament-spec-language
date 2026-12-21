// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-eval`'s integration tests of temporal and timed evaluation: monitors,
//! automata, fairness, hyper properties, windows and the SMT queries.

#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
#[allow(
    dead_code,
    unused_imports,
    reason = "this binary uses part of the shared support"
)]
pub(crate) mod support;

#[path = "../support/model_simulation_fixtures.rs"]
#[allow(dead_code, reason = "this binary uses part of the shared support")]
mod model_simulation;

mod aggregate_samples;
mod automaton_bounded_each;
mod automaton_kernels;
mod automaton_key;
mod automaton_key_bounded;
mod checked_route_owner;
mod checked_route_trigger;
mod execution_coverage;
mod fairness_kernels;
mod finite_hyper;
mod finite_window;
mod hyper_tuple;
mod mltl_differential;
mod monitor_vs_infinite_trace;
mod observation_owner;
mod package_aggregate_route;
mod property_automata;
mod qualified_bounded_monitor;
mod smt_query;
mod stack_safe_automaton;
mod stack_safe_fairness;
mod stack_safe_smt;
mod stack_safe_temporal;
mod temporal_activation;
mod temporal_aggregate_precedence;
mod temporal_capture_activations;
mod temporal_causes;
mod temporal_evidence;
mod temporal_identity;
mod temporal_laws;
mod temporal_relation;
mod temporal_rulings;
mod temporal_stream;
mod temporal_trace;
mod tick_monitor;
mod timed_measures;
mod timed_recorded_trace;
mod timed_subject;
mod timed_trace;
mod window_aggregates;

/// Bounds over the test route's limits that nothing cancels, shared by every
/// evaluation of this binary that is not about a bound or a cancellation.
fn shared_bounds() -> &'static filament_exact::Bounds {
    static BOUNDS: std::sync::OnceLock<filament_exact::Bounds> = std::sync::OnceLock::new();
    BOUNDS.get_or_init(support::route::bounds)
}

/// A fresh route-root context over the shared bounds and the test route's
/// storage, for one evaluation that is not about a bound.
pub(crate) fn ctx() -> fsl_eval::context::EvalContext<'static> {
    support::route::root(shared_bounds())
}

/// A builder storage budget of the route's size, for one construction.
pub(crate) fn builder() -> filament_exact::StorageBudget {
    support::route::builder(support::route::STORAGE_BYTES)
}

/// The occurrence `ordinal` of `role`, admitted under the route's bounds.
pub(crate) fn origin(role: &str, ordinal: u64) -> filament_exact::Origin {
    let role = filament_exact::Role::construct(role.to_owned(), shared_bounds(), &builder())
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    filament_exact::Origin::construct(role, ordinal, shared_bounds(), &builder())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

/// Exact rational arithmetic, copy and order under the route's bounds, for
/// fixtures: kernel values have no `Clone`, `Ord` or operators.
pub(crate) mod num {
    use std::cmp::Ordering;

    use filament_exact::{
        evaluate_rational_arithmetic, Outcome, Rational, RationalArithmetic, SemanticStop, Stop,
        Undefined,
    };

    fn completed(outcome: Outcome<Rational>) -> Result<Rational, Stop> {
        match outcome {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => Err(stop),
        }
    }

    fn arithmetic(operation: RationalArithmetic<'_>) -> Result<Rational, Stop> {
        completed(evaluate_rational_arithmetic(
            operation,
            None,
            super::shared_bounds(),
            &super::builder(),
        ))
    }

    /// `left * right`.
    pub(crate) fn mul(left: &Rational, right: &Rational) -> Rational {
        arithmetic(RationalArithmetic::Multiply(left, right))
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
    }

    /// `left + right`.
    pub(crate) fn add(left: &Rational, right: &Rational) -> Rational {
        arithmetic(RationalArithmetic::Add(left, right))
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
    }

    /// `left / right`, or `None` for a zero divisor.
    pub(crate) fn div(left: &Rational, right: &Rational) -> Option<Rational> {
        match arithmetic(RationalArithmetic::Divide(left, right)) {
            Ok(value) => Some(value),
            Err(Stop::Semantic(SemanticStop::Undefined(Undefined::DivisionByZero))) => None,
            Err(stop) => std::panic::panic_any(stop),
        }
    }

    /// An admitted copy of `value`.
    pub(crate) fn copy(value: &Rational) -> Rational {
        value
            .checked_copy(super::shared_bounds(), &super::builder())
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
    }

    /// The order of `left` and `right`.
    pub(crate) fn order(left: &Rational, right: &Rational) -> Ordering {
        fsl_eval_kernel::rational_compare(left, right, super::shared_bounds(), &super::builder())
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
    }

    /// `numerator/denominator` spelling of `value`.
    pub(crate) fn text(value: &Rational) -> String {
        crate::support::kernel::rational_text(value)
    }
}

/// `value` held under the route's builder storage.
pub(crate) fn boxed<T>(value: T) -> filament_exact::StorageBox<T> {
    filament_exact::StorageBox::admitted(value, shared_bounds(), &builder())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

/// An admitted copy of a checked temporal clause.
pub(crate) fn clause_copy(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
) -> filament_checked::model::temporal::CheckedTemporalClause {
    clause
        .checked_copy(shared_bounds(), &builder())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

/// A comparable reading of a clock constraint: its place, operator and bound.
pub(crate) fn constraint_view(
    constraint: &fsl_eval_kernel::PlaceConstraint,
) -> (usize, String, String) {
    (
        constraint.place(),
        format!("{:?}", constraint.op()),
        num::text(constraint.bound()),
    )
}

/// A comparable reading of a clock-guarded edge.
pub(crate) type EdgeView = (
    fsl_eval::automaton::StateId,
    Vec<(usize, String, String)>,
    Vec<usize>,
);

/// The comparable reading of `edge`.
pub(crate) fn edge_view(edge: &fsl_eval::automaton::ClockedEdge) -> EdgeView {
    (
        edge.target,
        edge.guard.iter().map(constraint_view).collect(),
        edge.resets.to_vec(),
    )
}

/// An admitted copy of a kernel value.
pub(crate) fn value_copy(value: &filament_exact::Value) -> filament_exact::Value {
    value
        .checked_copy(shared_bounds(), &builder())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
}

/// The comparable reading of a guarded step's constraint parts.
pub(crate) fn parts_view(
    parts: &[Vec<fsl_eval_kernel::PlaceConstraint>],
) -> Vec<Vec<(usize, String, String)>> {
    parts
        .iter()
        .map(|part| part.iter().map(constraint_view).collect())
        .collect()
}
