// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer timed-negation letters on the original model history.

use filament_checked::model::temporal::Activation;
use filament_exact::{Charge, ChargePoint, Meter};
use fsl_eval::automaton::{
    grow_policy_storage, Atom, AutomatonError, Letter, PolicyStateError, TimedClaim,
};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{ClauseLetters, ModelSimState, ModelSystem, PreparedClauseLetters};
use fsl_eval::temporal::{
    AtomReading, CaptureReading, TemporalOutcome, TemporalPosition, UndefinedCause,
    UndefinedEvaluation,
};
use fsl_eval::value::TemporalUseFailure;
use ix_trace_rs::implements;
/// Read the original native word for each actual capture environment of
/// one instance. The final letter is repeated by the caller's timed tail.
/// Each automaton reads the complete prefix with its fixed values, including
/// history before the first position that activates under those values.
///
/// # Errors
///
/// The original letter or use failure, undefined position, native allowance,
/// or timed translation refusal.
#[implements("FR-1012-AC-16", "FR-1012-AC-19", "FR-1012-AC-24", "FSpec-FR-809-AC-2")]
#[implements("FSpec-FR-370-AC-23")]
pub(super) fn timed_plan_negation_words<'state, E>(
    prepared: &PreparedClauseLetters<'_, '_>,
    instance: &ModelInstance,
    states: impl ExactSizeIterator<Item = &'state ModelSimState> + Clone,
    negation: &TimedClaim,
    maximum: u64,
    meter: &mut Meter,
) -> Result<Vec<Vec<Letter>>, E>
where
    E: From<AtomStop>
        + From<TemporalUseFailure>
        + From<TemporalOutcome>
        + From<PolicyStateError>
        + From<AutomatonError>,
{
    let clause = prepared.clause();
    let letters = prepared.reader();
    let mut environments = Vec::new();
    for (index, state) in states.clone().enumerate() {
        meter
            .charge(Charge::new(ChargePoint::TemporalVisit))
            .map_err(PolicyStateError::Accounting)?;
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
        grow_policy_storage(&mut environments, 1, meter)?;
        environments.push((index, values));
    }

    let mut words = Vec::new();
    if !environments.is_empty() && maximum == 0 {
        return Err(AutomatonError::StateLimit { limit: 0 }.into());
    }
    grow_policy_storage(&mut words, environments.len(), meter)?;
    for (activation, captures) in environments {
        let mut word = Vec::new();
        grow_policy_storage(&mut word, states.len(), meter)?;
        for (index, state) in states.clone().enumerate() {
            original_letter::<_, E>(&letters, letters.begin_position(state))?;
            let position = TemporalPosition::new(index as u64);
            let mut letter = Letter::default();
            for (at, &atom) in negation.atoms().iter().enumerate() {
                meter
                    .charge(Charge::new(ChargePoint::TemporalVisit))
                    .map_err(PolicyStateError::Accounting)?;
                let reading = original_letter::<_, E>(
                    &letters,
                    letters.atom_under(atom, instance, state, &captures, meter),
                )?;
                if native_boolean(reading, position)? {
                    letter = letter.with(Atom::new(at)?);
                }
            }
            if let Some(gate) = negation.when().filter(|_| index == activation) {
                letter = letter.with(gate);
            }
            word.push(letter);
        }
        words.push(word);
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

use filament_checked::model::temporal::{CheckedInterval, FormulaNode, TemporalProfile};

use super::{CheckedPlanReader, PlanRules, RuleStop};

impl<'a, T: fsl_eval::value::PlanTerms<'a>> CheckedPlanReader<'a, T> {
    pub(super) fn prepare_timed_policies(&mut self) -> Result<(), RuleStop> {
        if !self
            .policies
            .iter()
            .any(|policy| policy.clause().profile() == TemporalProfile::Timed)
        {
            return Ok(());
        }
        let Some(clock) = self.time_source else {
            return Err(self.policy_stop(PolicyStateError::Invalid));
        };
        let mut meter = self.system.evaluation_meter();
        if let Some(cancel) = meter.cancel() {
            cancel.poll();
            if let Some(cause) = cancel.cause() {
                return Err(RuleStop::Cancelled(cause));
            }
        }
        let epoch = ModelSystem::plan_evaluation_epoch(self.system);
        let limits = *meter.limits();
        if self
            .timed_policies
            .as_ref()
            .is_some_and(|admitted| admitted.epoch == epoch && admitted.limits == limits)
        {
            return Ok(());
        }
        self.timed_policies = None;
        let mut programs = Vec::new();
        grow_policy_storage(&mut programs, self.policies.len(), &mut meter)?;
        for (ordinal, policy) in self.policies.iter().enumerate() {
            meter
                .charge(Charge::new(ChargePoint::TemporalVisit))
                .map_err(PolicyStateError::Accounting)?;
            let clause = policy.clause();
            let program = if clause.profile() == TemporalProfile::Timed {
                super::timed_admission::admit_timed_policy(clause, clock.source(), &mut meter)
                    .map_err(|original| named_timed_form(ordinal, original))?
            } else {
                None
            };
            programs.push(program);
        }
        self.timed_policies = Some(super::PreparedTimedPolicies {
            epoch,
            limits,
            programs,
        });
        Ok(())
    }
    /// Original dense policy endpoints for the producer's exact time scale.
    pub fn dense_policy_bounds(&self) -> impl Iterator<Item = &filament_exact::Rational> {
        self.policies.iter().flat_map(|policy| {
            policy
                .clause()
                .formula()
                .nodes()
                .iter()
                .filter_map(|node| {
                    let interval = match node {
                        FormulaNode::Unary { interval, .. }
                        | FormulaNode::Binary { interval, .. } => interval,
                        _ => return None,
                    };
                    match interval {
                        Some(CheckedInterval::Timed(interval)) => Some(interval),
                        _ => None,
                    }
                })
                .flat_map(|interval| std::iter::once(interval.lower()).chain(interval.upper()))
        })
    }

    /// Whether a selected policy uses the producer's dense product.
    pub fn is_dense_policy(&self, policy: usize) -> bool {
        self.dense_timed_system().is_some()
            && self
                .policies
                .get(policy)
                .is_some_and(|node| node.clause().profile() == TemporalProfile::Timed)
    }

    /// Read the original count of the ordered instances.
    ///
    /// # Errors
    /// Original instance preparation or policy binding failure.
    pub fn dense_policy_instances(&mut self, policy: usize) -> Result<usize, RuleStop> {
        let _ = self.has_empty_policy_instance()?;
        self.policy_instances
            .as_ref()
            .and_then(|instances| instances.get(policy))
            .and_then(Option::as_ref)
            .map(Vec::len)
            .ok_or_else(|| self.policy_stop(PolicyStateError::Invalid))
    }

    /// Read producer automata and native letters for the next original instance.
    ///
    /// # Errors
    /// Original clause preparation, capture, atom, or automaton refusal.
    pub fn dense_policy_words(
        &mut self,
        policy: usize,
        instance: usize,
        states: &[&ModelSimState],
        maximum: u64,
        prefix: bool,
    ) -> Result<(&mut TimedClaim, Vec<Vec<Letter>>), RuleStop> {
        if !self.is_dense_policy(policy) {
            return Err(self.policy_stop(PolicyStateError::Invalid));
        }
        let _ = self.has_empty_policy_instance()?;
        let cached = self
            .policy_instances
            .take()
            .ok_or_else(|| self.policy_stop(PolicyStateError::Invalid))?;
        let result: Result<Vec<Vec<Letter>>, RuleStop> = (|| {
            let instance = cached
                .get(policy)
                .and_then(Option::as_ref)
                .and_then(|instances| instances.get(instance))
                .ok_or_else(|| self.policy_stop(PolicyStateError::Invalid))?;
            let node = self
                .policies
                .get(policy)
                .copied()
                .ok_or_else(|| self.policy_stop(PolicyStateError::Invalid))?;
            let negation = self
                .timed_policies
                .as_ref()
                .and_then(|prepared| prepared.programs.get(policy))
                .and_then(Option::as_ref)
                .ok_or_else(|| self.policy_stop(PolicyStateError::Invalid))?;
            if prefix && !TimedClaim::is_plan_safety(negation) {
                return Ok(Vec::new());
            }
            let letters = self.prepared_policy_letters(policy, node)?;
            let negation = self.timed_policies.as_ref()
                .and_then(|prepared| prepared.programs.get(policy))
                .and_then(Option::as_ref)
                .ok_or_else(|| self.policy_stop(PolicyStateError::Invalid))?;
            let result = timed_plan_negation_words(
                &letters,
                instance,
                states.iter().copied(),
                negation,
                maximum,
                &mut self.system.evaluation_meter(),
            );
            self.policy_letters[policy] = Some(letters);
            match result {
                Err(RuleStop::TemporalOutcome(fsl_eval::temporal::TemporalOutcome::Undefined(_))) if prefix => Ok(Vec::new()),
                result => result,
            }
        })();
        self.policy_instances = Some(cached);
        let words = result?;
        let negation = self
            .timed_policies
            .as_mut()
            .and_then(|prepared| prepared.programs.get_mut(policy))
            .and_then(Option::as_mut)
            .ok_or(RuleStop::NativePolicy(PolicyStateError::Invalid))?;
        Ok((negation, words))
    }
}

fn named_timed_form(ordinal: usize, original: RuleStop) -> RuleStop {
    match original {
        RuleStop::NativePolicy(PolicyStateError::Automaton(
            form @ (AutomatonError::AtomOutOfRange { .. }
            | AutomatonError::PastOverFuture
            | AutomatonError::RepeatedPunctualInterval
            | AutomatonError::ClockLimit { .. }
            | AutomatonError::ProfileNotTranslated { .. }),
        )) => RuleStop::UnsupportedTimedPolicy { ordinal, form },
        other => other,
    }
}
