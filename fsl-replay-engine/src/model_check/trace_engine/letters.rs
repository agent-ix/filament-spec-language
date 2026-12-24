// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer temporal letters over reconstructed subject states.

use super::prefix::Position;
use super::refused;
use crate::execute::ReplayRefusal;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelInstance, ModelLetters};
use fsl_eval::simulation::SubjectSystem;
use fsl_eval::temporal::{
    AtomReading, CaptureReading, LetterStop, TemporalLetters, TemporalPosition, TemporalTrace,
    UndefinedCause,
};
use fsl_replay_base::model_check::counterexample::{Lasso, TemporalCounterexample, UndefinedLocus};
use fsl_replay_certificate_check::model_check::replay::ModelTraceRefusal;
use ix_trace_rs::implements;

fn position_of(index: usize) -> u64 {
    u64::try_from(index).unwrap_or(u64::MAX)
}

pub(crate) struct ReplayedLetters<'a, S: SubjectSystem> {
    pub(crate) system: &'a S,
    pub(crate) letters: &'a dyn ModelLetters,
    pub(crate) instance: &'a ModelInstance,
    pub(crate) positions: &'a [Position<S::State>],
    /// The steps into the positions after the first.
    pub(crate) prefix:
        &'a [fsl_replay_base::model_check::counterexample::ModelStep<S::TransitionId>],
    /// Whether the step that closes the lasso's loop counts: the last step
    /// of the prefix, which returns to the loop entry, or the terminal
    /// stutter step, which counts.
    pub(crate) loop_edge_counts: bool,
    /// Whether the clause reads protocol step identities, so each reading
    /// is taken at the step into its position.
    pub(crate) reads_steps: bool,
    /// Whether the terminal stutter is a position of its own: a lasso that
    /// stutters at its last state, read for protocol step identities. The
    /// checker reads the stutter step after the last listed step, at the
    /// `none` step position, so the replay appends that position.
    pub(crate) stutter_position: bool,
    /// The first undefined reading of a letter, by position and locus.
    pub(crate) undefined: Option<(u64, UndefinedLocus)>,
}

impl<S: SubjectSystem> ReplayedLetters<'_, S> {
    /// Keep the first undefined reading, which the evaluator reports
    /// without its locus.
    fn note(&mut self, position: TemporalPosition, locus: impl FnOnce() -> UndefinedLocus) {
        if self.undefined.is_none() {
            self.undefined = Some((position.index(), locus()));
        }
    }

    /// The replayed state at the represented `position`, with the letters
    /// set to read protocol step identities at the step into it (FSpec
    /// FR-828 "Values at a position"): the initial position and the terminal
    /// stutter position have none, and every other position is read at its
    /// prefix step.
    #[implements("FSpec-FR-828-AC-3")]
    fn state_at(&self, position: TemporalPosition) -> Result<&Position<S::State>, LetterStop> {
        let index = usize::try_from(position.index()).ok();
        if self.reads_steps {
            let step = index
                .and_then(|index| index.checked_sub(1))
                .and_then(|index| self.prefix.get(index));
            self.letters
                .at_step(self.system.step_position(step.map(|step| &step.transition)));
        }
        let stutter = self.stutter_position && index == Some(self.positions.len());
        index
            .map(|index| if stutter { index - 1 } else { index })
            .and_then(|index| self.positions.get(index))
            .ok_or_else(|| {
                LetterStop::Fault(InternalFault::new(
                    "replay-model-trace",
                    "the-evaluator-reads-a-replayed-position",
                ))
            })
    }

    /// The lasso `lasso` over a prefix of `positions` positions, as the
    /// evaluator reads it, with the terminal stutter position appended when
    /// the letters read it.
    pub(crate) fn trace_of(&self, lasso: &Lasso, closure: bool, positions: usize) -> TemporalTrace {
        let steps = positions.saturating_sub(1);
        let appended = usize::from(self.stutter_position);
        TemporalTrace::Lasso {
            prefix: position_of(lasso.entry + appended),
            loop_len: if lasso.terminal_stutter || closure {
                1
            } else {
                position_of(steps.saturating_sub(lasso.entry))
            },
        }
    }

    /// The replayed position that `index` reads: the terminal stutter
    /// position reads the last state.
    pub(crate) fn replayed_index(&self, index: usize) -> usize {
        if self.stutter_position && index == self.positions.len() {
            index - 1
        } else {
            index
        }
    }
}

impl<S: SubjectSystem> TemporalLetters for ReplayedLetters<'_, S> {
    fn reads_captures(&self, _atom: filament_checked::model::temporal::FormulaNodeId) -> bool {
        false
    }

    fn begin_position(
        &mut self,
        position: TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(), LetterStop> {
        let state = self.state_at(position)?;
        self.letters
            .begin_temporal_position(&self.system.atom_state(&state.state), position, ctx)
    }

    fn counts_step(&self, position: TemporalPosition) -> bool {
        usize::try_from(position.index())
            .ok()
            .and_then(|index| index.checked_sub(1))
            .and_then(|index| self.prefix.get(index))
            .is_none_or(|step| self.system.counts_step(&step.transition))
    }

    fn counts_loop_edge(&self) -> bool {
        self.loop_edge_counts
    }

    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let state = self.state_at(position)?;
        let reading = self.letters.atom(
            atom,
            self.instance,
            &self.system.atom_state(&state.state),
            ctx,
        )?;
        if matches!(&reading, AtomReading::Undefined(cause) if !matches!(cause, UndefinedCause::InsufficientData(_)))
        {
            self.note(position, || {
                UndefinedLocus::Atom(
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                        atom.index(),
                    ),
                )
            });
        }
        Ok(reading)
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let state = self.state_at(position)?;
        let reading =
            self.letters
                .activation(self.instance, &self.system.atom_state(&state.state), ctx)?;
        if matches!(reading, AtomReading::Undefined(_)) {
            self.note(position, || UndefinedLocus::Activation);
        }
        Ok(reading)
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        let state = self.state_at(position)?;
        let reading =
            self.letters
                .captures(self.instance, &self.system.atom_state(&state.state), ctx)?;
        if let CaptureReading::Undefined { capture, .. } = &reading {
            self.note(position, || UndefinedLocus::Capture(capture.clone()));
        }
        Ok(reading)
    }
}

pub(crate) fn replayed_letters<'a, S: SubjectSystem>(
    system: &'a S,
    payload: &'a TemporalCounterexample<S::TransitionId>,
    positions: &'a [Position<S::State>],
    letters: &'a dyn ModelLetters,
) -> Result<ReplayedLetters<'a, S>, ReplayRefusal> {
    let instance = payload
        .over_binding
        .as_ref()
        .ok_or_else(|| refused(ModelTraceRefusal::OverBinding))?;
    let reads_steps = letters.step_reads().reads_any();
    Ok(ReplayedLetters {
        system,
        letters,
        instance,
        positions,
        prefix: &payload.prefix,
        loop_edge_counts: match payload.lasso.as_ref() {
            Some(lasso) if !lasso.terminal_stutter && payload.closure_loop().is_none() => payload
                .prefix
                .last()
                .is_none_or(|step| system.counts_step(&step.transition)),
            Some(_) | None => true,
        },
        reads_steps,
        stutter_position: reads_steps
            && payload
                .lasso
                .as_ref()
                .is_some_and(|lasso| lasso.terminal_stutter),
        undefined: None,
    })
}
