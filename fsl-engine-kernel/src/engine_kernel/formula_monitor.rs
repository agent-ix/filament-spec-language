// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reading one letter into FR-126's deterministic monitor of a bounded event,
//! shared by EN-5's product and EN-4's sampled behaviours.

use fsl_eval::automaton::{Atom, AutomatonError, Letter, Monitor, PropertyAutomaton, StateId};
use fsl_eval::probabilistic::{FormulaState, MonitorVerdict};
use fsl_foundation::Span;

/// Why a plan could not advance a state.
#[derive(Debug)]
pub enum PlanFault {
    /// The monitor's automaton refused.
    Automaton(AutomatonError),
    /// FR-204 does not admit this timed bounded measure shape.
    TimedFormShape {
        /// Source location of the unsupported timed measure form.
        span: Span,
    },
    /// The shared measure owner rejected the supplied control.
    Measure(fsl_eval::probabilistic::MeasureError),
    /// A broken invariant of the product.
    Broken(&'static str),
}

impl From<AutomatonError> for PlanFault {
    fn from(error: AutomatonError) -> Self {
        Self::Automaton(error)
    }
}

/// The monitor state after reading one letter: rejecting or settled states
/// are decided.
pub fn read_letter(
    monitor: &mut Monitor<PropertyAutomaton>,
    from: StateId,
    truths: &[bool],
) -> Result<FormulaState, PlanFault> {
    let mut letter = Letter::default();
    for (index, holds) in truths.iter().enumerate() {
        if *holds {
            letter = letter.with(Atom::new(index)?);
        }
    }
    let next = monitor.step(from, letter)?;
    decided(monitor, next)
}

/// `state` as the monitor's decided verdict, when it has one. A rejecting
/// state is the empty subset. A subset with a settled member has nothing left
/// to check on that run, so no letter sequence can reject it.
pub fn decided(
    monitor: &Monitor<PropertyAutomaton>,
    state: StateId,
) -> Result<FormulaState, PlanFault> {
    if monitor.is_rejecting(state)? {
        return Ok(FormulaState::Decided(MonitorVerdict::Reject));
    }
    let members = monitor
        .members(state)
        .ok_or(AutomatonError::UnknownState { state })?;
    for member in members {
        if monitor.automaton().is_settled(*member)? {
            return Ok(FormulaState::Decided(MonitorVerdict::Accept));
        }
    }
    Ok(FormulaState::Running(state))
}
