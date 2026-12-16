// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original timed clause truth over an operation plan's actual stamped states.

use ix_trace_rs::implements;

use filament_checked::model::temporal::Activation;
use filament_exact::{Meter, Value};

use super::plan_clause::ModelTemporalLetters;
use crate::automaton::{
    grow_policy_storage, Atom, AutomatonError, Letter, PolicyStateError, TimedClaim,
};
use crate::model_subject::{AtomStop, ModelInstance, ModelLetters};
use crate::simulation::model::{ClauseLetters, ModelSimState, PreparedClauseLetters};
use crate::temporal::{
    evaluate_timed_clause, AtomReading, CaptureReading, TemporalOutcome, TemporalPosition,
    TemporalRefusal, TimedTrace, UndefinedCause, UndefinedEvaluation,
};
use crate::value::TemporalUseFailure;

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
            capture_values: Vec::new(),
            selected_activation: None,
            plan_stutter: true,
        };
        let outcome = evaluate_timed_clause(
            prepared.clause(),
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

/// Read the original native word for each actual capture environment of
/// one instance. The final letter is repeated by the caller's timed tail.
/// Each automaton reads the complete prefix with its fixed values, including
/// history before the first position that activates under those values.
///
/// # Errors
///
/// The original letter or use failure, undefined position, native allowance,
/// or timed translation refusal.
#[implements("FR-1012-AC-16", "FR-1012-AC-19", "FSpec-FR-809-AC-2")]
#[implements("FSpec-FR-370-AC-23")]
pub fn timed_plan_negation_words<'state, E>(
    prepared: &PreparedClauseLetters<'_, '_>,
    instance: &ModelInstance,
    states: impl ExactSizeIterator<Item = &'state ModelSimState> + Clone,
    max_states: u64,
    meter: &mut Meter,
) -> Result<Vec<(TimedClaim, Vec<Letter>)>, E>
where
    E: From<AtomStop>
        + From<TemporalUseFailure>
        + From<TemporalOutcome>
        + From<PolicyStateError>
        + From<AutomatonError>,
{
    let clause = prepared.clause();
    let letters = prepared.reader();
    let each = matches!(clause.activation(), Activation::Each { .. });
    let mut environments: Vec<(Vec<Vec<u8>>, Vec<Value>)> = Vec::new();
    let mut activations = Vec::new();
    grow_policy_storage(&mut activations, states.len(), meter)?;
    for (index, state) in states.clone().enumerate() {
        original_letter::<_, E>(&letters, letters.begin_position(state))?;
        let position = TemporalPosition::new(index as u64);
        let active = match clause.activation() {
            Activation::Origin => index == 0,
            Activation::Each { guarded: false } => true,
            Activation::Each { guarded: true } => native_boolean(
                original_letter::<_, E>(&letters, letters.activation(instance, state, meter))?,
                position,
            )?,
        };
        if !active {
            activations.push(None);
            continue;
        }
        let values = if clause.captures().is_empty() {
            Vec::new()
        } else {
            let (reading, values) =
                original_letter::<_, E>(&letters, letters.capture_values(instance, state, meter))?;
            if let CaptureReading::Undefined { cause, .. } = reading {
                return Err(E::from(undefined(position, cause)));
            }
            values
        };
        let mut key = Vec::new();
        grow_policy_storage(&mut key, values.len(), meter)?;
        for value in &values {
            key.push(letters.plan_capture_key(value)?);
        }
        let environment = match environments
            .iter()
            .position(|(existing, _)| existing == &key)
        {
            Some(environment) => environment,
            None => {
                let environment = environments.len();
                grow_policy_storage(&mut environments, 1, meter)?;
                environments.push((key, values));
                environment
            }
        };
        activations.push(Some(environment));
    }

    let mut words = Vec::new();
    grow_policy_storage(&mut words, environments.len(), meter)?;
    for (environment, (_, captures)) in environments.into_iter().enumerate() {
        let negation = if each {
            TimedClaim::with_each_activation_atom(clause, max_states)?
        } else {
            TimedClaim::new(clause, max_states)?
        };
        let mut word = Vec::new();
        grow_policy_storage(&mut word, states.len(), meter)?;
        for (index, state) in states.clone().enumerate() {
            let position = TemporalPosition::new(index as u64);
            let mut letter = Letter::default();
            for (at, &atom) in negation.atoms().iter().enumerate() {
                let reading = original_letter::<_, E>(
                    &letters,
                    letters.atom_under(atom, instance, state, &captures, meter),
                )?;
                if native_boolean(reading, position)? {
                    letter = letter.with(Atom::new(at)?);
                }
            }
            if let Some(gate) = negation
                .when()
                .filter(|_| activations[index] == Some(environment))
            {
                letter = letter.with(gate);
            }
            word.push(letter);
        }
        words.push((negation, word));
    }
    Ok(words)
}

fn original_letter<T, E>(
    letters: &ClauseLetters<'_, '_>,
    reading: Result<T, AtomStop>,
) -> Result<T, E>
where
    E: From<TemporalUseFailure> + From<AtomStop>,
{
    if let Some(original) = letters.take_use_failure() {
        return Err(TemporalUseFailure::Use(original).into());
    }
    if let Some(original) = letters.take_call_failure() {
        return Err(TemporalUseFailure::Call(original).into());
    }
    reading.map_err(E::from)
}

fn native_boolean(
    reading: AtomReading,
    position: TemporalPosition,
) -> Result<bool, TemporalOutcome> {
    match reading {
        AtomReading::True => Ok(true),
        AtomReading::False => Ok(false),
        AtomReading::Undefined(cause) => Err(undefined(position, cause)),
    }
}

fn undefined(at: TemporalPosition, cause: UndefinedCause) -> TemporalOutcome {
    TemporalOutcome::Undefined(UndefinedEvaluation { at, cause })
}
