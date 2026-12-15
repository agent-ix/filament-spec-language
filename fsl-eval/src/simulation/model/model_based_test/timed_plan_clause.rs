// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original timed clause truth over an operation plan's actual stamped states.

use ix_trace_rs::implements;

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::Meter;

use super::plan_clause::ModelTemporalLetters;
use crate::model_subject::ModelInstance;
use crate::simulation::model::{ModelSimState, PreparedClauseLetters};
use crate::temporal::{evaluate_timed_clause, TemporalOutcome, TemporalRefusal, TimedTrace};

/// Read actual plan times and all transient and periodic tail activations.
/// The native plan owner constructs and funds the original stamped trace only
/// after checking its delays and final native quiescence/time divergence.
/// Prepared bindings and instances remain that same owner's native products.
///
/// # Errors
/// Original temporal, checked-call and consuming-use failures are moved into
/// the requesting plan owner's existing error union before letters are dropped.
#[implements("FR-1012-AC-16", "FR-1012-AC-17", "FR-1012-AC-19")]
pub fn read_timed_plan_clause<E>(
    node: &CheckedTemporalClauseNode,
    prepared: &PreparedClauseLetters<'_, '_>,
    instances: &[ModelInstance],
    states: &[ModelSimState],
    trace: &TimedTrace,
    meter: &mut Meter,
) -> Result<TemporalOutcome, E>
where
    E: From<TemporalRefusal> + From<crate::value::TemporalUseFailure>,
{
    if states.is_empty() || states.len() != trace.stamps().len() {
        return Err(E::from(TemporalRefusal::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "plan-policy",
                "timed-plan-retains-original-states-and-stamps",
            ),
        )));
    }
    let mut unsettled = None;
    for instance in instances {
        let mut letters = prepared.reader();
        let mut temporal_letters = ModelTemporalLetters {
            letters: &mut letters,
            instance,
            states,
            node,
            capture_values: Vec::new(),
            selected_activation: None,
            plan_stutter: true,
        };
        let outcome = evaluate_timed_clause(
            node.clause(),
            trace,
            &mut temporal_letters,
            meter,
            |_, _, _, _| {},
        );
        if let Some(original) = letters.take_use_failure() {
            return Err(E::from(crate::value::TemporalUseFailure::Use(original)));
        }
        if let Some(original) = letters.take_call_failure() {
            return Err(E::from(crate::value::TemporalUseFailure::Call(original)));
        }
        let outcome = outcome.map_err(E::from)?;
        match outcome {
            TemporalOutcome::Holds => {}
            TemporalOutcome::Violated { .. }
            | TemporalOutcome::Incomplete(_)
            | TemporalOutcome::FamilyIncomplete(_)
            | TemporalOutcome::FamilyIncompleteShared(_)
            | TemporalOutcome::WindowLimitReached(_)
            | TemporalOutcome::MissingFairnessPremise { .. } => return Ok(outcome),
            other => {
                if unsettled.is_none() {
                    unsettled = Some(other);
                }
            }
        }
    }
    Ok(unsettled.unwrap_or(TemporalOutcome::Holds))
}
