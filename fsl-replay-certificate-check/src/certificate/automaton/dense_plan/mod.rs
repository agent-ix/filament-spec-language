// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned dense negation and divergent idle continuation analysis.

mod layout;
mod product;
mod steps;

use super::Letter;
use crate::certificate::plan::timed_regions::PlanZones;

use filament_checked::model::temporal::{Activation, CheckedTemporalClause};
use filament_exact::{Charge, ChargePoint, Integer, Value};
use fsl_eval::automaton::{Atom, PolicyStateError};
use fsl_eval::model_subject::{ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{
    plan_zone::JointClockZone, ClauseLetters, ModelSimState, PreparedClauseLetters,
};
use fsl_eval::temporal::{AtomReading, CaptureReading};
use ix_trace_rs::implements;

use super::plan_word::{native, undefined};
use crate::certificate::{plan::RuleStop, zone::Zone};

pub(in crate::certificate) fn validate(
    clause: &CheckedTemporalClause,
    owner: &mut PlanZones<'_, '_>,
) -> Result<(), RuleStop> {
    layout::compile(clause, owner)?;
    Ok(())
}

#[implements("FR-1012-AC-19", "FR-1012-AC-24")]
pub(in crate::certificate) fn bad_schedules(
    owner: &mut PlanZones<'_, '_>,
    prepared: &PreparedClauseLetters<'_, '_>,
    instance: &ModelInstance,
    states: &[&ModelSimState],
    schedules: &Zone<Integer>,
) -> Result<Vec<Zone<Integer>>, RuleStop> {
    if states.len() != schedules.dim() || states.is_empty() {
        return Err(PolicyStateError::Invalid.into());
    }
    let mut program = layout::compile(prepared.clause(), owner)?;
    let system = owner.system;
    let mut result = Vec::new();
    let bound = owner.add_dense(&program.maximum, &Integer::zero())?;
    for (index, &state) in states.iter().enumerate() {
        if index != 0 && !program.each {
            break;
        }
        owner.visit()?;
        let reader = prepared.reader();
        let mut meter = system.evaluation_meter();
        native(&reader, reader.begin_position(state))?;
        if matches!(
            prepared.clause().activation(),
            Activation::Each { guarded: true }
        ) && !boolean(
            index,
            native(&reader, reader.activation(instance, state, &mut meter))?,
        )? {
            continue;
        }
        let values = if prepared.clause().captures().is_empty() {
            Vec::new()
        } else {
            let (reading, values) =
                native(&reader, reader.capture_values(instance, state, &mut meter))?;
            if let CaptureReading::Undefined { cause, .. } = reading {
                return Err(RuleStop::TemporalOutcome(undefined(index as i128, cause)?));
            }
            values
        };
        drop(meter);
        let letters = word(owner, &program, &reader, instance, states, index, &values)?;
        let initial = program.initial(owner)?;
        let bad =
            product::violating_word(owner, &mut program, initial, &letters, schedules, &bound)?;
        owner.reserve(&mut result, bad.len())?;
        result.extend(bad);
    }
    Ok(result)
}

/// One lane tests one original activation. If it starts at the cut, its gate
/// stays present on idle positions with the same last state and captures.
fn word(
    owner: &mut PlanZones<'_, '_>,
    program: &layout::Program,
    reader: &ClauseLetters<'_, '_>,
    instance: &ModelInstance,
    states: &[&ModelSimState],
    activation: usize,
    captures: &[Value],
) -> Result<Vec<Letter>, RuleStop> {
    let mut letters = Vec::new();
    owner.reserve(&mut letters, states.len())?;
    let gate = program
        .each
        .then(|| Atom::new(program.atoms.len()))
        .transpose()?;
    let mut meter = owner.system.evaluation_meter();
    for (index, &state) in states.iter().enumerate() {
        native(reader, reader.begin_position(state))?;
        let mut letter = Letter::default();
        for (bit, &atom) in program.atoms.iter().enumerate() {
            meter
                .charge(Charge::new(ChargePoint::TemporalVisit))
                .map_err(PolicyStateError::Accounting)?;
            let truth = native(
                reader,
                reader.atom_under(atom, instance, state, captures, &mut meter),
            )?;
            if boolean(index, truth)? {
                letter = letter.with(Atom::new(bit)?);
            }
        }
        if let Some(gate) = gate.filter(|_| index == activation) {
            letter = letter.with(gate);
        }
        letters.push(letter);
    }
    Ok(letters)
}

fn boolean(index: usize, reading: AtomReading) -> Result<bool, RuleStop> {
    match reading {
        AtomReading::True => Ok(true),
        AtomReading::False => Ok(false),
        AtomReading::Undefined(cause) => {
            Err(RuleStop::TemporalOutcome(undefined(index as i128, cause)?))
        }
    }
}
