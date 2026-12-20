// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned dense negation and divergent idle continuation analysis.

mod layout;
mod product;
mod steps;

use super::Letter;
use crate::certificate::plan::timed_regions::PlanZones;

use filament_checked::model::temporal::{Activation, CheckedTemporalClause};
use filament_exact::{Integer, Value};
use fsl_eval::automaton::{Atom, PolicyStateError};
use fsl_eval::context::EvalContext;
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
    owner: &mut PlanZones<'_, '_, '_>,
) -> Result<(), RuleStop> {
    layout::compile(clause, owner)?;
    Ok(())
}

#[implements("FR-1012-AC-19", "FR-1012-AC-24")]
pub(in crate::certificate) fn bad_schedules(
    owner: &mut PlanZones<'_, '_, '_>,
    prepared: &PreparedClauseLetters<'_, '_>,
    instance: &ModelInstance,
    states: &[&ModelSimState],
    schedules: &Zone<Integer>,
    prefix: bool,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<Zone<Integer>>, RuleStop> {
    if states.is_empty()
        || states.len() > schedules.dim()
        || (!prefix && states.len() != schedules.dim())
    {
        return Err(PolicyStateError::Invalid.into());
    }
    let mut program = layout::compile(prepared.clause(), owner)?;
    if prefix {
        for expression in &program.expressions {
            owner.visit()?;
            if let layout::Formula::Future {
                until: false,
                layout,
                ..
            } = expression
            {
                if layout
                    .boundary
                    .as_ref()
                    .is_none_or(|window| window.upper.is_none())
                {
                    return Ok(Vec::new());
                }
            }
        }
    }
    let mut result = Vec::new();
    let bound = (!prefix)
        .then(|| owner.add_dense(&program.maximum, &Integer::zero()))
        .transpose()?;
    for (index, &state) in states.iter().enumerate() {
        if index != 0 && !program.each {
            break;
        }
        owner.visit()?;
        let reader = prepared.reader();
        native(&reader, reader.begin_position(state, exec))?;
        if matches!(
            prepared.clause().activation(),
            Activation::Each { guarded: true }
        ) && !boolean(
            index,
            native(&reader, reader.activation(instance, state, exec))?,
        )? {
            continue;
        }
        let values = if prepared.clause().captures().is_empty() {
            Vec::new()
        } else {
            let (reading, values) = native(&reader, reader.capture_values(instance, state, exec))?;
            if let CaptureReading::Undefined { cause, .. } = reading {
                return Err(RuleStop::TemporalOutcome(undefined(index as i128, cause)?));
            }
            values
        };
        let lane = Lane {
            instance,
            states,
            activation: index,
            captures: &values,
        };
        let letters = word(owner, &program, &reader, &lane, exec)?;
        let initial = program.initial(owner)?;
        let bad = product::violating_word(
            owner,
            &mut program,
            initial,
            &letters,
            schedules,
            bound.as_ref(),
        )?;
        owner.reserve(&mut result, bad.len())?;
        result.extend(bad);
    }
    Ok(result)
}

/// The instance, positions, activation and captures one lane reads its word
/// over.
struct Lane<'l> {
    instance: &'l ModelInstance,
    states: &'l [&'l ModelSimState],
    activation: usize,
    captures: &'l [Value],
}

/// One lane tests one original activation. If it starts at the cut, its gate
/// stays present on idle positions with the same last state and captures.
fn word(
    owner: &mut PlanZones<'_, '_, '_>,
    program: &layout::Program,
    reader: &ClauseLetters<'_, '_>,
    lane: &Lane<'_>,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<Letter>, RuleStop> {
    let Lane {
        instance,
        states,
        activation,
        captures,
    } = *lane;
    let mut letters = Vec::new();
    owner.reserve(&mut letters, states.len())?;
    let gate = program
        .each
        .then(|| Atom::new(program.atoms.len()))
        .transpose()?;
    for (index, &state) in states.iter().enumerate() {
        native(reader, reader.begin_position(state, exec))?;
        let mut letter = Letter::default();
        for (bit, &atom) in program.atoms.iter().enumerate() {
            owner.visit()?;
            let truth = native(
                reader,
                reader.atom_under(atom, instance, state, captures, exec),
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
