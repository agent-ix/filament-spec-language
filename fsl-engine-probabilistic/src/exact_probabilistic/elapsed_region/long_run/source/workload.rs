// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Ready shares for automatic PM-2 dispatch.

use super::*;
use crate::exact_probabilistic::item::Fail;
use crate::exact_probabilistic::Q;
use filament_checked::model::task::Workload;
use filament_exact::RationalArithmetic;

/// Normalize the currently enabled remaining due identities against their
/// immutable original Ready operation counts. The supplied slice follows the
/// caller's remaining Schedule order; `None` means currently disabled.
///
/// Lookup retains original native identity/weight ownership. Count admits and
/// converts a strictly positive original count, returning the caller's typed
/// error for zero or overflow. Every scalar operation uses that same caller.
/// The zero fallback repeats the immutable lookup instead of staging metadata.
/// The constants `0` and `1` are admitted against the item.
#[implements("FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
pub(in crate::exact_probabilistic) fn original_ready_probabilities<C, E: From<Fail>>(
    context: &mut C,
    probabilities: &mut [Q],
    mut lookup: impl FnMut(&mut C, usize) -> Result<Option<(Q, usize)>, E>,
    mut count: impl FnMut(&mut C, usize) -> Result<Q, E>,
    mut arithmetic: impl FnMut(&mut C, RationalArithmetic<'_>) -> Result<Q, E>,
    zero: Q,
    one: Q,
) -> Result<(), E> {
    let mut total = zero.clone();
    for (index, probability) in probabilities.iter_mut().enumerate() {
        *probability = match lookup(context, index)? {
            Some((weight, identities)) => {
                let denominator = count(context, identities)?;
                let share = arithmetic(context, RationalArithmetic::Divide(&weight, &denominator))?;
                total = arithmetic(context, RationalArithmetic::Add(&total, &share))?;
                share
            }
            None => zero.clone(),
        };
    }
    if total.is_zero() {
        for (index, probability) in probabilities.iter_mut().enumerate() {
            *probability = match lookup(context, index)? {
                Some((_, identities)) => {
                    let denominator = count(context, identities)?;
                    let share =
                        arithmetic(context, RationalArithmetic::Divide(&one, &denominator))?;
                    total = arithmetic(context, RationalArithmetic::Add(&total, &share))?;
                    share
                }
                None => zero.clone(),
            };
        }
    }
    if !total.is_zero() {
        for probability in probabilities {
            if !probability.is_zero() {
                *probability =
                    arithmetic(context, RationalArithmetic::Divide(probability, &total))?;
            }
        }
    }
    Ok(())
}

impl<'b, 's, 'm, 'a, A, K> Builder<'b, 's, 'm, A, K>
where
    A: FundedProbability<'a>,
    K: FnMut(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    /// Compare exact physical post functions over the whole actual source cell.
    /// Distinct unsaturated ages have the region's strict order; saturated
    /// sources do not establish equality and retain an unavailable premise.
    #[implements("FR-187-AC-3", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub(super) fn workload_same_post(
        &mut self,
        geometry: &Geometry,
        left: &fsl_eval::simulation::model::GuardedStep,
        right: &fsl_eval::simulation::model::GuardedStep,
    ) -> Result<Option<bool>, Error> {
        if !left.task_releases().is_empty() || !right.task_releases().is_empty() {
            return Ok(None);
        }
        let system = self.system;
        let left_key = self.keyed(|ctx| {
            system.state_key_bytes_with_budget(left.post(), IdentityLimits::default(), ctx)
        })?;
        let right_key = self.keyed(|ctx| {
            system.state_key_bytes_with_budget(right.post(), IdentityLimits::default(), ctx)
        })?;
        self.poll()?;
        if left_key != right_key {
            return Ok(Some(false));
        }
        self.reserve(
            geometry
                .region
                .caps()
                .len()
                .saturating_mul(std::mem::size_of::<
                    fsl_replay_base::probability_certificate::region_key::types::ClockPlace,
                >()),
        )?;
        let places = geometry.region.places();
        let timed = self.timed;
        for (slot, place) in timed.places().iter().enumerate() {
            self.poll()?;
            let live = admitted_live(self.timed, place, left.post(), &mut self.admission)?;
            if live != admitted_live(self.timed, place, right.post(), &mut self.admission)? {
                return Ok(Some(false));
            }
            if !live {
                continue;
            }
            let l = left
                .resets()
                .iter()
                .rev()
                .find(|(to, _)| *to == slot)
                .map(|(_, value)| value);
            let r = right
                .resets()
                .iter()
                .rev()
                .find(|(to, _)| *to == slot)
                .map(|(_, value)| value);
            let origin = |step: &fsl_eval::simulation::model::GuardedStep| {
                step.carries()
                    .iter()
                    .rev()
                    .find(|(to, _)| *to == slot)
                    .map_or(slot, |(_, from)| *from)
            };
            let coordinate = |from: usize| {
                geometry
                    .live
                    .iter()
                    .position(|known| *known == from)
                    .and_then(|at| places.get(at))
            };
            let equal = match (l, r) {
                (Some(l), Some(r)) => l == r,
                (None, None) if origin(left) == origin(right) => true,
                (None, None) => match (coordinate(origin(left)), coordinate(origin(right))) {
                    (
                        Some(fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(l)),
                        Some(fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(r)),
                    ) => l == r,
                    (
                        Some(fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open {
                            integer: l,
                            class: lc,
                        }),
                        Some(fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open {
                            integer: r,
                            class: rc,
                        }),
                    ) => l == r && lc == rc,
                    (Some(fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Saturated), _)
                    | (_, Some(fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Saturated))
                    | (None, _)
                    | (_, None) => return Ok(None),
                    _ => false,
                },
                (Some(value), None) | (None, Some(value)) => {
                    let from = if l.is_none() {
                        origin(left)
                    } else {
                        origin(right)
                    };
                    match coordinate(from) {
                        Some(fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(ticks)) => {
                            let factor = self.item().from_integer(&Integer::from(self.scale))?;
                            let scaled =
                                self.arithmetic(RationalArithmetic::Multiply(value, &factor))?;
                            let expected = self.item().from_integer(&Integer::from(*ticks))?;
                            *scaled == *expected
                        }
                        Some(fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open { .. }) => false,
                        Some(fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Saturated) | None => return Ok(None),
                    }
                }
            };
            if !equal {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }

    /// Independent legal proposal times must coincide at the same Ready
    /// valuation. Region/corner multiplicity alone establishes no choice.
    #[implements("FR-204-AC-10", "FR-204-AC-11", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
    pub(super) fn note_workload_delays(
        &mut self,
        ready: usize,
        has_given: bool,
    ) -> Result<(), Error> {
        if matches!(self.claim.scheduler(), ProbScheduler::Every) || self.source.residual_choice {
            return Ok(());
        }
        let windows = self.current_windows(ready)?;
        let model = Rc::clone(&self.source.positions[ready].model);
        let geometry = self.cloned_geometry(ready)?;
        let urgent = admitted_urgent(self.timed, &model, &mut self.admission)?;
        let idle = !has_given && admitted_quiescent(self.timed, &model, &mut self.admission)?;
        for window in windows.iter() {
            self.poll()?;
            if self.given_operation(&window.identity.operation)? {
                continue;
            }
            if idle {
                self.source.residual_choice = true;
                break;
            }
            if urgent {
                continue;
            }
            if law_cell::has_distinct_proposals(
                &geometry,
                &window.regions,
                self.limits.scalar_bits,
                &mut self.admission,
            )? {
                self.source.residual_choice = true;
                return Ok(());
            }
        }
        Ok(())
    }

    #[implements("FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
    fn given_operation(&mut self, operation: &str) -> Result<bool, Error> {
        let system = self.system;
        for declaration in system.input().probabilistic.delays() {
            self.poll()?;
            let named = declaration.operation();
            let text = self.keyed(|ctx| {
                system.operation_text_with_budget(
                    named.declaring(),
                    named.name(),
                    IdentityLimits::default(),
                    ctx,
                )
            })?;
            if text == Some(operation) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The original window inventory fixes each operation's identity count.
    /// Re-reading it at the original Ready is independent of later Tied posts.
    #[implements("FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
    pub(super) fn workload_weights<E>(
        &mut self,
        fire: &ProbabilityProductKey,
        remaining: &[Schedule],
        laws: &[Law<E>],
    ) -> Result<Option<Vec<Q>>, Error> {
        let ProbScheduler::Workload(name) = &self.claim.scheduler() else {
            return Ok(None);
        };
        let system = self.system;
        let workload = system
            .input()
            .probabilistic
            .workload(name)
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        let original = Self::known_id(&self.known, &mut self.admission, fire.as_bytes())?
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        let GeneralLongRunControl::Fire { ready, .. } = &self.source.positions[original].control
        else {
            return Err(ProbabilityDocumentError::MalformedMember("state").into());
        };
        let ready = Self::known_id(&self.known, &mut self.admission, ready.as_bytes())?
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        let windows = self.current_windows(ready)?;
        let mut eligible = Self::retained_buffer(&mut self.admission, windows.len())?;
        for (index, window) in windows.iter().enumerate() {
            self.poll()?;
            let declared = self.given_operation(&window.identity.operation)?;
            let GeneralLongRunControl::Fire { given, .. } =
                &self.source.positions[original].control
            else {
                return Err(ProbabilityDocumentError::MalformedMember("state").into());
            };
            if !declared
                || given
                    .iter()
                    .any(|(schedule, _)| schedule == &window.schedule)
            {
                eligible.push(index);
            }
        }
        self.workload_weights_for(
            workload,
            remaining,
            laws,
            eligible.iter().map(|index| &windows[*index]),
        )
        .map(Some)
    }

    /// Resolve current due shares against the caller's immutable original
    /// eligible windows. Borrowed effect metadata stays in its native query.
    #[implements("FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
    pub(super) fn workload_weights_for<'window, E>(
        &mut self,
        workload: &Workload,
        remaining: &[Schedule],
        laws: &[Law<E>],
        eligible: impl Clone + ExactSizeIterator<Item = &'window planner::Window>,
    ) -> Result<Vec<Q>, Error> {
        let mut weights = Self::retained_buffer(&mut self.admission, remaining.len())?;
        Self::collection_work(&mut self.admission, Some(remaining.len()))?;
        let zero = self.zero.clone();
        weights.resize_with(remaining.len(), || zero.clone());
        let (zero, one) = {
            let item = self.item();
            (item.zero()?, item.one()?)
        };
        original_ready_probabilities(
            self,
            &mut weights,
            |builder, index| {
                builder.poll()?;
                let schedule = remaining
                    .get(index)
                    .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
                let Some(law) = laws.iter().find(|law| &law.schedule == schedule) else {
                    return Ok(None);
                };
                let window = eligible
                    .clone()
                    .find(|window| window.schedule == law.schedule)
                    .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
                builder.poll()?;
                let count = eligible
                    .clone()
                    .filter(|candidate| candidate.identity.operation == window.identity.operation)
                    .count();
                let mut weight = None;
                for (operation, value) in workload.operations() {
                    builder.poll()?;
                    let system = builder.system;
                    let text = builder.keyed(|ctx| {
                        system.operation_text_with_budget(
                            operation.declaring(),
                            operation.name(),
                            IdentityLimits::default(),
                            ctx,
                        )
                    })?;
                    if text == Some(window.identity.operation.as_str()) {
                        weight = Some(builder.item().copy(value)?);
                        break;
                    }
                }
                let weight = weight.ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
                Ok(Some((weight, count)))
            },
            |builder, count| {
                if count == 0 {
                    return Err(ProbabilityDocumentError::ObjectiveMismatch.into());
                }
                let count = Integer::from(
                    u64::try_from(count).map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
                );
                builder
                    .admission
                    .integer(&count)
                    .map_err(|_| Error::Document(builder.admission.denied()))?;
                Ok(builder.item().from_integer(&count)?)
            },
            |builder, operation| builder.arithmetic(operation),
            zero,
            one,
        )?;
        Ok(weights)
    }
}

#[cfg(feature = "test-support")]
#[path = "workload_tests.rs"]
mod tests;

#[cfg(feature = "test-support")]
pub(super) fn run_scenario<
    'model,
    S: crate::exact_probabilistic::private_scenarios::Scenario<'model>,
>(
    name: &str,
    scenario: &mut S,
) -> bool {
    tests::run_scenario(name, scenario)
}
