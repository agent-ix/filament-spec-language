// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer temporal letters over reconstructed subject states.

use super::prefix::Position;
use super::refused;
use crate::execute::ReplayRefusal;
use crate::model_check::counterexample::{TemporalCounterexample, UndefinedLocus};
use crate::model_check::replay::ModelTraceRefusal;
use filament_exact::Meter;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::model_subject::{ModelInstance, ModelLetters};
use fsl_eval::simulation::SubjectSystem;
use fsl_eval::temporal::{
    AtomReading, CaptureReading, LetterStop, TemporalLetters, TemporalPosition, UndefinedCause,
};

pub(super) struct ReplayedLetters<'a, S: SubjectSystem> {
    pub(super) system: &'a S,
    pub(super) letters: &'a dyn ModelLetters,
    pub(super) instance: &'a ModelInstance,
    pub(super) positions: &'a [Position<S::State>],
    /// The steps into the positions after the first.
    pub(super) prefix: &'a [crate::ModelStep<S::TransitionId>],
    /// Whether the step that closes the lasso's loop counts: the last step
    /// of the prefix, which returns to the loop entry, or the terminal
    /// stutter step, which counts.
    pub(super) loop_edge_counts: bool,
    /// Whether the clause reads protocol step identities, so each reading
    /// is taken at the step into its position.
    pub(super) reads_steps: bool,
    /// The first undefined reading of a letter, by position and locus.
    pub(super) undefined: Option<(u64, UndefinedLocus)>,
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
    /// FR-828 "Values at a position"): the initial position has none, and
    /// every later position is read at its prefix step.
    fn state_at(&self, position: TemporalPosition) -> Result<&Position<S::State>, LetterStop> {
        if self.reads_steps {
            let index = usize::try_from(position.index()).ok();
            let step = index
                .and_then(|index| index.checked_sub(1))
                .and_then(|index| self.prefix.get(index));
            self.letters
                .at_step(self.system.step_position(step.map(|step| &step.transition)));
        }
        usize::try_from(position.index())
            .ok()
            .and_then(|index| self.positions.get(index))
            .ok_or_else(|| {
                LetterStop::Fault(InternalFault::new(
                    "replay-model-trace",
                    "the-evaluator-reads-a-replayed-position",
                ))
            })
    }
}

impl<S: SubjectSystem> TemporalLetters for ReplayedLetters<'_, S> {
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
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let state = self.state_at(position)?;
        let reading = self.letters.atom(
            atom,
            self.instance,
            &self.system.atom_state(&state.state),
            meter,
        )?;
        if matches!(&reading, AtomReading::Undefined(cause) if !matches!(cause, UndefinedCause::InsufficientData(_)))
        {
            self.note(position, || {
                UndefinedLocus::Atom(fsl_semantics::check::FormulaNodeId::from_arena_index(
                    atom.index(),
                ))
            });
        }
        Ok(reading)
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let state = self.state_at(position)?;
        let reading =
            self.letters
                .activation(self.instance, &self.system.atom_state(&state.state), meter)?;
        if matches!(reading, AtomReading::Undefined(_)) {
            self.note(position, || UndefinedLocus::Activation);
        }
        Ok(reading)
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        meter: &mut Meter,
    ) -> Result<CaptureReading, LetterStop> {
        let state = self.state_at(position)?;
        let reading =
            self.letters
                .captures(self.instance, &self.system.atom_state(&state.state), meter)?;
        if let CaptureReading::Undefined { capture, .. } = &reading {
            self.note(position, || UndefinedLocus::Capture(capture.clone()));
        }
        Ok(reading)
    }
}

pub(super) fn replayed_letters<'a, S: SubjectSystem>(
    system: &'a S,
    payload: &'a TemporalCounterexample<S::TransitionId>,
    positions: &'a [Position<S::State>],
    letters: &'a dyn ModelLetters,
) -> Result<ReplayedLetters<'a, S>, ReplayRefusal> {
    let instance = payload
        .over_binding
        .as_ref()
        .ok_or_else(|| refused(ModelTraceRefusal::OverBinding))?;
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
        reads_steps: letters.step_reads().reads_any(),
        undefined: None,
    })
}
