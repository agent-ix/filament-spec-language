// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own reading of a tuple of closed executions for the first
//! expression with no value, and the state key it names (FR-183 "Undefined
//! evaluation", ADR-023 HV-8). FR-1051 keeps this derivation the producer's:
//! hyper replay re-derives the finding and the key with its own code
//! (`fsl_replay::model_check::hyper_replay`), and neither calls the other's.

use filament_checked::model::hyper::CheckedHyperClause;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::hyper::{
    closed_state_key, horizon, judge_closed_tuple, ClosedExecution, ClosedInputs, ClosedLocus,
    ClosedUndefined, ClosedVerdict,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{ExpansionFailure, StateKey, StateKeyError, TransitionSystem};
use ix_trace_rs::implements;

/// An invariant of the closed reading broke.
fn closed_fault(invariant: &'static str) -> ClosedVerdict {
    ClosedVerdict::Fault(InternalFault::new("hyper-closed", invariant))
}

test_support_public!(pub(super),
/// What reading a tuple of closed executions, or a joint prefix of them, for
/// an expression with no value found (ADR-023 HV-8).
#[derive(Debug)]
enum ClosedRead {
    /// The first expression with no value, in reading order.
    Undefined(Box<ClosedUndefined>),
    /// `μ` is false at a joint step: the tuple is outside the clause's scope.
    Unmatched,
    /// Every expression the tuple reads has a value.
    Clear,
    /// A state could not be expanded for its contract conjunctions.
    Expansion {
        /// The component whose state it was.
        component: usize,
        /// Why.
        stop: ExpansionFailure,
    },
    /// A reading stopped before it found a value.
    Stopped(ClosedVerdict),
}
);

test_support_public!(pub(super),
/// Read `executions`, one per trace variable in quantifier order, for the
/// first expression with no value (ADR-018 UE-4, UE-6; ADR-023 HV-8), in the
/// order FR-183 states: at each
/// joint position in increasing order, the `match` over the step entering it
/// (`μ_U`, then `μ_E`), then the atoms of the body at it, then the contract
/// conjunctions of the states it holds, by component. A contract conjunction
/// of any component, universal or existential, refutes (FR-177). An `align
/// skip` clause reads its `match` and atoms over the visible positions and its
/// contract conjunctions on the unprojected states, each at the visible
/// position it follows. `systems` holds each component's subject. The
/// executions may differ in length: a component that has ended reads false
/// (FR-043) and is expanded no further.
#[implements("FR-173-AC-7")]
fn read_closed_undefined(
    inputs: &ClosedInputs<'_>,
    systems: &[&ModelSystem<'_>],
    executions: &[&ClosedExecution],
    ctx: &mut EvalContext<'_>,
) -> ClosedRead {
    match judge_closed_tuple(inputs, executions, ctx) {
        // A contract at a position before the `match` or atom with no value
        // is read first (UE-4).
        ClosedVerdict::Undefined(found) => {
            return match read_contracts(inputs, systems, executions, Some(found.position), ctx) {
                ClosedRead::Clear => ClosedRead::Undefined(found),
                earlier => earlier,
            };
        }
        ClosedVerdict::UniversalUnmatched | ClosedVerdict::ExistentialUnmatched => {
            return ClosedRead::Unmatched;
        }
        stopped @ (ClosedVerdict::MatchUndetermined { .. }
        | ClosedVerdict::Stopped { .. }
        | ClosedVerdict::Incomplete(_)
        | ClosedVerdict::FamilyIncomplete(_)
        | ClosedVerdict::FamilyIncompleteShared(_)
        | ClosedVerdict::NativeConstruction(_)
        | ClosedVerdict::Fault(_)) => return ClosedRead::Stopped(stopped),
        ClosedVerdict::Holds | ClosedVerdict::Violated { .. } => {}
    }
    read_contracts(inputs, systems, executions, None, ctx)
}
);

/// The visible position each state of `execution` follows: the number of
/// visible steps before it (every step of a clause with no `align skip`).
fn visible_positions(execution: &ClosedExecution) -> Vec<u64> {
    let mut positions = Vec::with_capacity(execution.states.len());
    let mut position = 0_u64;
    positions.push(position);
    for step in &execution.steps {
        if !step.skipped {
            position += 1;
        }
        positions.push(position);
    }
    positions
}

/// The first contract conjunction with no value, by visible position, then
/// component, then state, at the positions before `before` when given;
/// [`ClosedRead::Clear`] when there is none.
fn read_contracts(
    inputs: &ClosedInputs<'_>,
    systems: &[&ModelSystem<'_>],
    executions: &[&ClosedExecution],
    before: Option<u64>,
    ctx: &mut EvalContext<'_>,
) -> ClosedRead {
    let clause = inputs.clause;
    let evaluator_clause = clause;
    let Some(depth) = horizon(evaluator_clause.formula()) else {
        return ClosedRead::Stopped(closed_fault("a-body-has-a-horizon"));
    };
    let limit = before.map_or(depth, |before| before.min(depth));
    let positions: Vec<Vec<u64>> = executions
        .iter()
        .map(|execution| visible_positions(execution))
        .collect();
    let last = positions
        .iter()
        .filter_map(|of| of.last().copied())
        .max()
        .unwrap_or(0);
    for position in 0..=last {
        if position >= limit {
            break;
        }
        for (component, execution) in executions.iter().enumerate() {
            for (index, state) in execution.states.iter().enumerate() {
                if positions[component].get(index) != Some(&position) {
                    continue;
                }
                let Some(system) = systems.get(component) else {
                    return ClosedRead::Stopped(closed_fault("a-component-has-a-system"));
                };
                let expansion = match system.successors(state, ctx) {
                    Ok(expansion) => expansion,
                    Err(stop) => return ClosedRead::Expansion { component, stop },
                };
                if let Some(contract) = expansion
                    .findings
                    .iter()
                    .find_map(fsl_eval::simulation::model::ModelFinding::undefined_contract)
                {
                    return ClosedRead::Undefined(Box::new(ClosedUndefined {
                        position,
                        locus: ClosedLocus::Contract(contract.clause),
                        components: vec![component],
                        transition: contract.guard_of,
                        state: Some(index),
                        cause: contract.cause,
                    }));
                }
            }
        }
    }
    ClosedRead::Clear
}

/// The state key of the state a [`ClosedUndefined`] names in `execution`, the
/// component's execution, which the producer and the replay both spell: the
/// unprojected state of a contract conjunction, otherwise the state at the
/// joint position, read over the visible positions of an `align skip` clause
/// (ADR-023 PA-2). `None` when the execution has no such state.
///
/// # Errors
///
/// [`StateKeyError`] when the state has no canonical key, or a kernel bound
/// stopped its encoding.
#[implements("FR-173-AC-7")]
pub(crate) fn closed_found_state_key(
    system: &ModelSystem<'_>,
    clause: &CheckedHyperClause,
    execution: &ClosedExecution,
    found: &ClosedUndefined,
    ctx: &EvalContext<'_>,
) -> Result<Option<StateKey>, StateKeyError> {
    let Some(index) = found.state else {
        return closed_state_key(system, clause, execution, found.position, ctx);
    };
    let Some(state) = execution.states.get(index) else {
        return Ok(None);
    };
    system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            ctx,
        )
        .map(|(_, key)| Some(key))
}
