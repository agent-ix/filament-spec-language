// SPDX-License-Identifier: AGPL-3.0-or-later
//! Required counted letters and fixed capture environments.

use filament_checked::model::temporal::{CaptureSite, CheckedFormula, FormulaNodeId};
use filament_exact::Value;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ClauseSource, PreparedClauseLetters};
use ix_trace_rs::implements;

use super::{
    grow_policy_storage, invariant, native, undefined, visit, Activation, AtomReading, Bounds,
    CaptureReading, ClauseLetters, LetterTruth, ModelInstance, ModelLetters, ModelSimState,
    PlanClock, PlanFormula, RuleStop, TemporalOutcome, TemporalPosition, TemporalRefusal, Truth,
    UndefinedCause, Values,
};

/// A lane's letters, and the position and cause of its first undefined atom.
type LaneWord = (Vec<LetterTruth>, Option<(usize, UndefinedCause)>);

fn origin_horizon(
    formula: &CheckedFormula,
    bounds: &[Bounds],
    exec: &mut EvalContext<'_>,
) -> Result<usize, RuleStop> {
    let mut horizons: Vec<u64> = Vec::new();
    let count = formula.nodes().len();
    grow_policy_storage(&mut horizons, count, exec)?;
    for (index, node) in formula.nodes().iter().enumerate().rev() {
        visit(exec)?;
        let mut operand_horizon = 0;
        for operand in node.operands() {
            let child = horizons
                .get(count - 1 - operand.index())
                .ok_or_else(|| invariant("counted-horizon-operand"))?;
            operand_horizon = operand_horizon.max(*child);
        }
        horizons.push(
            operand_horizon
                .checked_add(bounds[index].upper.unwrap_or_default())
                .ok_or(TemporalRefusal::TraceTooLong)?,
        );
    }
    let horizon = horizons[count - 1 - formula.root().index()];
    Ok(usize::try_from(horizon).unwrap_or(usize::MAX))
}

struct WordReader<'a, 's, 'm> {
    letters: ClauseLetters<'s, 'm>,
    instance: &'a ModelInstance,
    atoms: &'a [FormulaNodeId],
    deferred: u64,
}

#[derive(Default)]
struct StopAt {
    first: Option<(usize, UndefinedCause)>,
}

impl StopAt {
    fn remember(&mut self, position: usize, cause: UndefinedCause) {
        if self.permits(position) {
            self.first = Some((position, cause));
        }
    }

    fn permits(&self, position: usize) -> bool {
        self.first
            .as_ref()
            .is_none_or(|(first, _)| position < *first)
    }
}

impl WordReader<'_, '_, '_> {
    fn read_atoms(
        &self,
        state: &ModelSimState,
        captures: &[Value],
        deferred: bool,
        truth: &mut LetterTruth,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<UndefinedCause>, RuleStop> {
        let mut first = None;
        for (index, &atom) in self.atoms.iter().enumerate() {
            let bit = 1u64 << index;
            if (self.deferred & bit != 0) != deferred {
                continue;
            }
            visit(exec)?;
            match native(
                &self.letters,
                self.letters
                    .atom_under(atom, self.instance, state, captures, exec),
            ) {
                Ok(AtomReading::True) => truth.true_bits |= bit,
                Ok(AtomReading::False) => {}
                Ok(AtomReading::Undefined(cause)) => {
                    first.get_or_insert(cause);
                }
                Err(RuleStop::NativeEvaluation(_)) if first.is_some() => break,
                Err(original) => return Err(original),
            }
        }
        Ok(first)
    }

    fn base_letter(
        &self,
        state: &ModelSimState,
        capture: bool,
        guarded: bool,
        origin_captures: &[Value],
        exec: &mut EvalContext<'_>,
    ) -> Result<Result<BaseLetter, UndefinedCause>, RuleStop> {
        native(&self.letters, self.letters.begin_position(state, exec))?;
        let active = if guarded {
            match native(
                &self.letters,
                self.letters.activation(self.instance, state, exec),
            )? {
                AtomReading::True => true,
                AtomReading::False => false,
                AtomReading::Undefined(cause) => return Ok(Err(cause)),
            }
        } else {
            true
        };
        let captures = if active && capture {
            let (reading, values) = native(
                &self.letters,
                self.letters.capture_values(self.instance, state, exec),
            )?;
            if let CaptureReading::Undefined { cause, .. } = reading {
                return Ok(Err(cause));
            }
            Some(values)
        } else {
            None
        };
        let mut truth = LetterTruth::default();
        match self.read_atoms(
            state,
            captures.as_deref().unwrap_or(origin_captures),
            false,
            &mut truth,
            exec,
        )? {
            Some(cause) => Ok(Err(cause)),
            None => Ok(Ok(BaseLetter {
                active,
                captures,
                truth,
            })),
        }
    }

    fn lane(
        &self,
        states: &[ModelSimState],
        base: &BaseWord,
        captures: &[Value],
        exec: &mut EvalContext<'_>,
    ) -> Result<LaneWord, RuleStop> {
        let mut word = Vec::new();
        grow_policy_storage(&mut word, base.truth.len(), exec)?;
        for (position, (&ordinary, state)) in base.truth.iter().zip(states).enumerate() {
            visit(exec)?;
            let mut truth = ordinary;
            if self.deferred != 0 {
                native(&self.letters, self.letters.begin_position(state, exec))?;
                if let Some(cause) = self.read_atoms(state, captures, true, &mut truth, exec)? {
                    return Ok((word, Some((position, cause))));
                }
            }
            word.push(truth);
        }
        Ok((word, None))
    }
}

struct BaseLetter {
    active: bool,
    captures: Option<Vec<Value>>,
    truth: LetterTruth,
}

#[derive(Default)]
struct BaseWord {
    truth: Vec<LetterTruth>,
    activations: Vec<Option<Vec<Value>>>,
    stop: StopAt,
}

impl BaseWord {
    fn read(
        &mut self,
        reader: &WordReader<'_, '_, '_>,
        states: &[ModelSimState],
        activation: Activation,
        site: CaptureSite,
        exec: &mut EvalContext<'_>,
    ) -> Result<(), RuleStop> {
        let origin = matches!(activation, Activation::Origin);
        for (position, state) in states.iter().enumerate() {
            visit(exec)?;
            let capture =
                site == CaptureSite::Activations || (site == CaptureSite::Origin && position == 0);
            let guarded = matches!(activation, Activation::Each { guarded: true });
            let origin_captures = if origin {
                self.activations
                    .first()
                    .and_then(Option::as_deref)
                    .unwrap_or_default()
            } else {
                &[]
            };
            let letter =
                match reader.base_letter(state, capture, guarded, origin_captures, exec)? {
                    Ok(letter) => letter,
                    Err(cause) => {
                        self.stop.remember(position, cause);
                        break;
                    }
                };
            grow_policy_storage(&mut self.truth, 1, exec)?;
            self.truth.push(letter.truth);
            if !origin || position == 0 {
                grow_policy_storage(&mut self.activations, 1, exec)?;
                self.activations
                    .push(letter.active.then(|| letter.captures.unwrap_or_default()));
            }
        }
        Ok(())
    }

    fn captures(&self, position: usize) -> Option<&[Value]> {
        self.activations
            .get(position.min(self.activations.len().checked_sub(1)?))
            .and_then(Option::as_deref)
    }
}

fn evaluate(
    reader: &WordReader<'_, '_, '_>,
    states: &[ModelSimState],
    formula: &PlanFormula,
    mut base: BaseWord,
    origin: bool,
    closed: bool,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, RuleStop> {
    let last = states.len() as i128 - 1;
    let end = if origin {
        0
    } else if closed {
        formula.stable[formula.lowered.negative.index()]
    } else {
        last
    };
    let mut pending = !closed && !origin;
    for at in 0..=end {
        visit(exec)?;
        let position = usize::try_from(at).map_err(|_| TemporalRefusal::TraceTooLong)?;
        if !base.stop.permits(position) {
            break;
        }
        let Some(captures) = base.captures(position) else {
            continue;
        };
        let lane;
        let letters = if reader.deferred == 0 {
            &base.truth
        } else {
            let stop;
            (lane, stop) = reader.lane(states, &base, captures, exec)?;
            if let Some((position, cause)) = stop {
                base.stop.remember(position, cause);
            }
            &lane
        };
        let result = Values {
            formula,
            clock: PlanClock::Positions,
            last,
            closed,
            letters,
            rows: Vec::new(),
            exec: &*exec,
        }
        .solve(at)?;
        match result {
            Truth::True if base.stop.permits(position) => {
                let at = u64::try_from(at).map_err(|_| TemporalRefusal::TraceTooLong)?;
                return Ok(TemporalOutcome::Violated {
                    at: TemporalPosition::new(at),
                });
            }
            Truth::False => {}
            Truth::Open | Truth::True => pending = true,
        }
    }
    if let Some((position, cause)) = base.stop.first {
        return undefined(position as i128, cause);
    }
    Ok(if pending {
        TemporalOutcome::Pending
    } else {
        TemporalOutcome::Holds
    })
}

#[implements("FR-1012-AC-22")]
pub(super) fn read(
    prepared: &PreparedClauseLetters<'_, '_>,
    instances: &[ModelInstance],
    states: &[ModelSimState],
    formula: &PlanFormula,
    closed: bool,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalOutcome, RuleStop> {
    let clause = prepared.clause();
    let activation = clause.activation();
    let origin = matches!(activation, Activation::Origin);
    let mut extent = states.len();
    let mut deferred = 0;
    if origin {
        let horizon = origin_horizon(clause.formula(), &formula.bounds, exec)?;
        extent = extent.min(horizon.saturating_add(1));
    } else {
        for (index, &atom) in formula.lowered.atoms.iter().enumerate() {
            visit(exec)?;
            let reads_captures = match PreparedClauseLetters::source(prepared) {
                ClauseSource::Source(node) => node.atom_reads_captures(atom),
                ClauseSource::Package { .. } => {
                    PreparedClauseLetters::package_capture_atoms(prepared)
                        .binary_search(&atom.index())
                        .is_ok()
                }
            };
            if reads_captures {
                deferred |= 1u64 << index;
            }
        }
    }
    let mut unsettled = None;
    for instance in instances {
        let reader = WordReader {
            letters: prepared.reader(),
            instance,
            atoms: &formula.lowered.atoms,
            deferred,
        };
        let mut base = BaseWord::default();
        base.read(
            &reader,
            &states[..extent],
            activation,
            clause.capture_site(),
            exec,
        )?;
        match evaluate(&reader, states, formula, base, origin, closed, exec)? {
            outcome @ TemporalOutcome::Violated { .. } => return Ok(outcome),
            TemporalOutcome::Holds => {}
            outcome => {
                unsettled.get_or_insert(outcome);
            }
        }
    }
    Ok(unsettled.unwrap_or(TemporalOutcome::Holds))
}
