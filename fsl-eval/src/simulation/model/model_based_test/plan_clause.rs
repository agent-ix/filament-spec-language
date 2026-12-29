// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native temporal clause readings for model behaviours and operation plans.

use crate::context::EvalContext;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::Value;
use ix_trace_rs::implements;

use super::{read_temporal_target, ClauseReading, ModelBasedTestError, TemporalTarget};
use crate::simulation::model::{ClauseLetters, ModelSimState, ModelSystem};

/// Read `node` over `states`, which is a prefix of an unknown continuation
/// when `closed` is false and a plan ending in its last state, read with that
/// state repeated forever, when `closed` is true. An open reading is
/// `Violated` only when every continuation violates the clause. Every
/// instance and read draws on the caller's shared context; an empty
/// population holds vacuously.
///
/// # Errors
/// [`ModelBasedTestError`] when an instance cannot be listed or the clause
/// cannot be evaluated.
pub fn read_clause(
    system: &ModelSystem<'_>,
    node: &CheckedTemporalClauseNode,
    states: &[super::ModelSimState],
    closed: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<ClauseReading, ModelBasedTestError> {
    read_temporal_target(system, &TemporalTarget::Source(node), states, closed, ctx)
}

/// Read original prepared policy letters without projecting away native stops.
/// The plan owner admits and retains `instances` and `prepared` under the
/// caller's context; separate evaluations borrow them and keep their own capture storage.
///
/// # Errors
/// The original temporal refusal, including native construction and faults.
#[implements("FR-1012-AC-15", "FR-1012-AC-19")]
pub fn read_prepared_plan_clause<E>(
    prepared: &crate::simulation::model::PreparedClauseLetters<'_, '_>,
    instances: &[crate::model_subject::ModelInstance],
    states: &[ModelSimState],
    closed: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<crate::temporal::TemporalOutcome, E>
where
    E: From<crate::temporal::TemporalRefusal> + From<crate::value::TemporalUseFailure>,
{
    use crate::temporal::TemporalRefusal;
    let Ok(len) = u64::try_from(states.len()) else {
        return Err(E::from(TemporalRefusal::TraceTooLong));
    };
    read_prepared_policy(prepared, instances, states, false, ctx, |letters, ctx| {
        if closed {
            crate::temporal::evaluate_plan_stutter(prepared.clause(), len, letters, ctx)
        } else {
            crate::temporal::evaluate_open_prefix(prepared.clause(), len, letters, ctx)
        }
    })
}

/// Read the producer's original tick policy over its time-stamped plan word.
///
/// # Errors
/// Original timed trace, native instance, use, evaluation or accounting error.
#[implements("FR-1012-AC-23")]
pub fn read_prepared_tick_plan_clause<E>(
    prepared: &crate::simulation::model::PreparedClauseLetters<'_, '_>,
    instances: &[crate::model_subject::ModelInstance],
    states: &[ModelSimState],
    trace: &crate::temporal::TimedTrace,
    ctx: &mut EvalContext<'_>,
) -> Result<crate::temporal::TemporalOutcome, E>
where
    E: From<crate::temporal::TemporalRefusal> + From<crate::value::TemporalUseFailure>,
{
    if states.is_empty() || states.len() != trace.stamps().len() {
        return Err(E::from(crate::temporal::TemporalRefusal::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "plan-policy",
                "tick-plan-retains-original-states-and-stamps",
            ),
        )));
    }
    read_prepared_policy(
        prepared,
        instances,
        states,
        trace.is_lasso(),
        ctx,
        |letters, ctx| {
            crate::temporal::evaluate_timed_clause(
                prepared.clause(),
                trace,
                letters,
                ctx,
                |_, _, _, _| {},
            )
        },
    )
}

fn read_prepared_policy<E>(
    prepared: &crate::simulation::model::PreparedClauseLetters<'_, '_>,
    instances: &[crate::model_subject::ModelInstance],
    states: &[ModelSimState],
    plan_stutter: bool,
    ctx: &mut EvalContext<'_>,
    mut evaluate: impl FnMut(
        &mut ModelTemporalLetters<'_, '_, '_>,
        &mut EvalContext<'_>,
    ) -> Result<
        crate::temporal::TemporalOutcome,
        crate::temporal::TemporalRefusal,
    >,
) -> Result<crate::temporal::TemporalOutcome, E>
where
    E: From<crate::temporal::TemporalRefusal> + From<crate::value::TemporalUseFailure>,
{
    use crate::temporal::TemporalOutcome;
    let mut unsettled = None;
    for instance in instances {
        let mut letters = prepared.reader();
        let mut temporal_letters = ModelTemporalLetters {
            letters: &mut letters,
            instance,
            states,
            capture_values: Vec::new(),
            capture_lease: None,
            selected_activation: None,
            plan_stutter,
        };
        let outcome = evaluate(&mut temporal_letters, ctx);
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

pub(super) struct ModelTemporalLetters<'l, 's, 'a> {
    pub(super) letters: &'l mut ClauseLetters<'s, 'a>,
    pub(super) instance: &'l crate::model_subject::ModelInstance,
    pub(super) states: &'l [ModelSimState],
    /// Capture values fixed at each origin or activating position.
    pub(super) capture_values: Vec<(u64, Vec<Value>)>,
    /// The builder storage held for `capture_values`' slots, grown before
    /// the vector grows and released with it.
    pub(super) capture_lease: Option<filament_exact::StorageLease>,
    /// The on-each activation whose captures subsequent atoms read.
    pub(super) selected_activation: Option<u64>,
    /// Only the plan adapter maps transient/periodic positions to final state.
    pub(super) plan_stutter: bool,
}

impl ModelTemporalLetters<'_, '_, '_> {
    #[implements("FR-1012-AC-17")]
    fn state(
        &self,
        position: crate::temporal::TemporalPosition,
    ) -> Result<&ModelSimState, crate::temporal::LetterStop> {
        let Ok(index) = usize::try_from(position.index()) else {
            return Err(crate::temporal::LetterStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "model-based-test",
                    "temporal-position-fits-trace",
                ),
            ));
        };
        let index = if self.plan_stutter {
            index.min(self.states.len().saturating_sub(1))
        } else {
            index
        };
        self.states.get(index).ok_or_else(|| {
            crate::temporal::LetterStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "model-based-test",
                    "temporal-position-is-in-trace",
                ),
            )
        })
    }
}

impl crate::temporal::TemporalLetters for ModelTemporalLetters<'_, '_, '_> {
    fn atom_class(&self, atom: filament_checked::model::temporal::FormulaNodeId) -> usize {
        self.letters.atom_class(atom)
    }

    #[implements("FSpec-FR-370-AC-23", "FR-1012-AC-18")]
    fn begin_position(
        &mut self,
        position: crate::temporal::TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(), crate::temporal::LetterStop> {
        crate::model_subject::ModelLetters::begin_temporal_position(
            self.letters,
            self.state(position)?,
            position,
            ctx,
        )
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19", "FR-1012-AC-22")]
    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        position: crate::temporal::TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::temporal::AtomReading, crate::temporal::LetterStop> {
        let capture_position = match self.letters.plan_clause().capture_site() {
            filament_checked::model::temporal::CaptureSite::Origin => 0,
            filament_checked::model::temporal::CaptureSite::Never => position.index(),
            filament_checked::model::temporal::CaptureSite::Activations => {
                self.selected_activation.unwrap_or_else(|| position.index())
            }
        };
        let captures = match super::capture_storage::find_capture(
            &self.capture_values,
            capture_position,
            ctx,
        )? {
            Ok(index) => self.capture_values[index].1.as_slice(),
            Err(_) if !self.letters.plan_atom_reads_captures(atom) => &[],
            Err(_) => {
                return Err(crate::temporal::LetterStop::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "model-based-test",
                        "captured-activation-has-retained-values",
                    ),
                ))
            }
        };
        self.letters
            .atom_with_captures(atom, self.instance, self.state(position)?, captures, ctx)
            .map_err(Into::into)
    }

    fn activation(
        &mut self,
        position: crate::temporal::TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::temporal::AtomReading, crate::temporal::LetterStop> {
        crate::model_subject::ModelLetters::activation(
            self.letters,
            self.instance,
            self.state(position)?,
            ctx,
        )
        .map_err(Into::into)
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn captures(
        &mut self,
        position: crate::temporal::TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::temporal::CaptureReading, crate::temporal::LetterStop> {
        let (reading, values) = self
            .letters
            .captures_with_values(self.instance, self.state(position)?, ctx)
            .map_err(crate::temporal::LetterStop::from)?;
        super::capture_storage::retain_capture(
            &mut self.capture_values,
            &mut self.capture_lease,
            position.index(),
            values,
            ctx,
        )?;
        Ok(reading)
    }

    #[implements("FSpec-FR-803-AC-2")]
    fn select_activation(
        &mut self,
        activation: crate::temporal::TemporalPosition,
    ) -> Result<(), crate::temporal::LetterStop> {
        let position = activation.index();
        self.selected_activation = Some(position);
        Ok(())
    }

    fn reads_captures(&self, atom: filament_checked::model::temporal::FormulaNodeId) -> bool {
        self.letters.plan_atom_reads_captures(atom)
    }
}
