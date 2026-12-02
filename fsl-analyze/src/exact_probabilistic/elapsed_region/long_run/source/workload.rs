// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Ready shares for automatic PM-2 dispatch.

use super::*;
use filament_exact::RationalArithmetic;

impl<'b, 's, 'm, 'a, K> Builder<'b, 's, 'm, 'a, K>
where
    K: FnMut(
        &Position,
        &mut ProbabilityKeyAdmission<'a>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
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
        let left_key = self
            .system
            .state_key_bytes_with_budget(
                left.post(),
                IdentityLimits::default(),
                &mut self.admission,
                self.cancel,
            )
            .map_err(|error| Error::Document(self.admission.refusal(error)))?;
        let right_key = self
            .system
            .state_key_bytes_with_budget(
                right.post(),
                IdentityLimits::default(),
                &mut self.admission,
                self.cancel,
            )
            .map_err(|error| Error::Document(self.admission.refusal(error)))?;
        self.work(
            u64::try_from(left_key.len().saturating_add(right_key.len())).unwrap_or(u64::MAX),
        )?;
        if left_key != right_key {
            return Ok(Some(false));
        }
        self.reserve(
            geometry
                .region
                .caps()
                .len()
                .saturating_mul(std::mem::size_of::<fsl_replay::ClockPlace>()),
        )?;
        let places = geometry.region.places();
        let timed = self.timed;
        for (slot, place) in timed.places().iter().enumerate() {
            self.work(
                u64::try_from(
                    left.resets()
                        .len()
                        .saturating_add(right.resets().len())
                        .saturating_add(left.carries().len())
                        .saturating_add(right.carries().len())
                        .saturating_add(geometry.live.len())
                        .saturating_add(1),
                )
                .unwrap_or(u64::MAX),
            )?;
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
                        Some(fsl_replay::ClockPlace::Integer(l)),
                        Some(fsl_replay::ClockPlace::Integer(r)),
                    ) => l == r,
                    (
                        Some(fsl_replay::ClockPlace::Open {
                            integer: l,
                            class: lc,
                        }),
                        Some(fsl_replay::ClockPlace::Open {
                            integer: r,
                            class: rc,
                        }),
                    ) => l == r && lc == rc,
                    (Some(fsl_replay::ClockPlace::Saturated), _)
                    | (_, Some(fsl_replay::ClockPlace::Saturated))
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
                        Some(fsl_replay::ClockPlace::Integer(ticks)) => {
                            let factor = Rational::from_integer(Integer::from(self.scale));
                            let scaled =
                                self.arithmetic(RationalArithmetic::Multiply(value, &factor))?;
                            scaled == Rational::from_integer(Integer::from(*ticks))
                        }
                        Some(fsl_replay::ClockPlace::Open { .. }) => false,
                        Some(fsl_replay::ClockPlace::Saturated) | None => return Ok(None),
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
        if matches!(self.claim.scheduler, ProbScheduler::Every) || self.source.residual_choice {
            return Ok(());
        }
        let windows = self.current_windows(ready)?;
        let model = Rc::clone(&self.source.positions[ready].model);
        let geometry = self.cloned_geometry(ready)?;
        let urgent = admitted_urgent(self.timed, &model, &mut self.admission)?;
        let idle = !has_given && admitted_quiescent(self.timed, &model, &mut self.admission)?;
        for window in windows.iter() {
            self.work(1)?;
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
        for declaration in self.system.input().probabilistic.delays() {
            self.work(1)?;
            let named = declaration.operation();
            let text = self
                .system
                .operation_text_with_budget(
                    named.declaring(),
                    named.name(),
                    IdentityLimits::default(),
                    &mut self.admission,
                    self.cancel,
                )
                .map_err(|error| Error::Document(self.admission.refusal(error)))?;
            if text == Some(operation) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The original window inventory fixes each operation's identity count.
    /// Re-reading it at the original Ready is independent of later Tied posts.
    #[implements("FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
    pub(super) fn workload_weights(
        &mut self,
        fire: &ProbabilityProductKey,
        remaining: &[Schedule],
        laws: &[Law],
    ) -> Result<Option<Vec<Rational>>, Error> {
        let ProbScheduler::Workload(name) = &self.claim.scheduler else {
            return Ok(None);
        };
        let workload = self
            .system
            .input()
            .probabilistic
            .workload(name)
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        let original = *self
            .known
            .get(fire.as_bytes())
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        let GeneralLongRunControl::Fire { ready, .. } = &self.source.positions[original].control
        else {
            return Err(ProbabilityDocumentError::MalformedMember("state").into());
        };
        let ready = *self
            .known
            .get(ready.as_bytes())
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        let windows = self.current_windows(ready)?;
        self.reserve(windows.len().saturating_mul(std::mem::size_of::<usize>()))?;
        let mut eligible = Vec::with_capacity(windows.len());
        for (index, window) in windows.iter().enumerate() {
            self.work(1)?;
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
        self.reserve(
            remaining
                .len()
                .saturating_mul(std::mem::size_of::<Rational>()),
        )?;
        let mut weights = Vec::with_capacity(remaining.len());
        let mut total = zero();
        for schedule in remaining {
            self.work(1)?;
            let Some(law) = laws.iter().find(|law| &law.schedule == schedule) else {
                weights.push(zero());
                continue;
            };
            let window = eligible
                .iter()
                .map(|index| &windows[*index])
                .find(|window| window.schedule == law.schedule)
                .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
            self.work(u64::try_from(eligible.len()).unwrap_or(u64::MAX))?;
            let count = eligible
                .iter()
                .filter(|index| windows[**index].identity.operation == window.identity.operation)
                .count();
            if count == 0 {
                return Err(ProbabilityDocumentError::ObjectiveMismatch.into());
            }
            let mut weight = None;
            for (operation, value) in workload.operations() {
                self.work(1)?;
                let text = self
                    .system
                    .operation_text_with_budget(
                        operation.declaring(),
                        operation.name(),
                        IdentityLimits::default(),
                        &mut self.admission,
                        self.cancel,
                    )
                    .map_err(|error| Error::Document(self.admission.refusal(error)))?;
                if text == Some(window.identity.operation.as_str()) {
                    weight = Some(
                        self.system
                            .clone_rational_with_budget(
                                value,
                                IdentityLimits::default(),
                                &mut self.admission,
                                self.cancel,
                            )
                            .map_err(|error| Error::Document(self.admission.refusal(error)))?,
                    );
                    break;
                }
            }
            let weight = weight.ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
            let count = Integer::from(
                u64::try_from(count).map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
            );
            fsl_eval::simulation::model::ModelKeyBudget::integer(&mut self.admission, &count)
                .map_err(|_| Error::Document(self.admission.refusal(ModelKeyError::Denied)))?;
            let count = Rational::from_integer(count);
            let share = self.arithmetic(RationalArithmetic::Divide(&weight, &count))?;
            total = self.arithmetic(RationalArithmetic::Add(&total, &share))?;
            weights.push(share);
        }
        if !total.is_zero() {
            for weight in &mut weights {
                if !weight.is_zero() {
                    *weight = self.arithmetic(RationalArithmetic::Divide(weight, &total))?;
                }
            }
        }
        Ok(Some(weights))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
    #[test]
    fn native_workload_ties_keep_original_ready_shares_and_one_automatic_row() {
        let world = crate::timed_world::general_original_share_world(
            false,
            ">= rational(1, 10)",
            "<= rational(1, 4)",
        );
        let sixth = Rational::new(1_u64.into(), 6_u64.into()).unwrap();
        check_original_shares(world, false, true, [sixth.clone(), sixth]);
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-13")]
    #[test]
    fn native_workload_point_proposals_and_open_free_choices_have_distinct_objectives() {
        let half = Rational::new(1_u64.into(), 2_u64.into()).unwrap();
        check_original_shares(
            crate::timed_world::general_free_share_world(
                false,
                ">= rational(1, 10)",
                "<= rational(3, 4)",
            ),
            false,
            false,
            [half.clone(), half],
        );
        check_original_shares(
            crate::timed_world::general_free_share_world(
                true,
                ">= rational(1, 10)",
                "<= rational(3, 4)",
            ),
            true,
            false,
            [zero(), one()],
        );
    }

    fn check_original_shares(
        world: crate::timed_world::World,
        residual: bool,
        original_shares: bool,
        values: [Rational; 2],
    ) {
        let original = world.system();
        let cancel = Cancel::new();
        let work = filament_exact::WorkScope::new(original.meter_limits());
        let system = original
            .scoped_probability_worker(work.clone(), &cancel)
            .unwrap();
        let timed = TimedSystem::new(&system, "M").unwrap();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Lower")
            .unwrap();
        let instance = system
            .claim_bindings(&claim.over.as_ref().unwrap().value_type)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let reference = world.reference("c");
        let limits = fsl_replay::ExactProbLimits::default();
        let document = ProbabilityDocumentLimits::for_exact(&limits, system.meter_limits());
        let mut meter = work.meter();
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, document.storage_bytes, &cancel);
        let grid =
            super::super::super::grid::derive(&timed, claim, &limits, &cancel, &mut admission)
                .unwrap();
        let source = every_free_native(
            Subject {
                timed: &timed,
                claim,
                instance: Some(instance),
                binding: Some(&reference),
                activation: None,
                grid: &grid,
            },
            document,
            &cancel,
            admission,
        )
        .unwrap();
        assert_eq!(
            source.residual_choice, residual,
            "original proposal freedom determines the objective"
        );
        assert!(
            source.dead.is_empty(),
            "every original source position has its continuation"
        );
        let graph = crate::exact_probabilistic::Graph::new(&source.product).unwrap();
        let third = Rational::new(1_u64.into(), 3_u64.into()).unwrap();
        let mut observed_second_a = false;
        for (at, position) in source.positions.iter().enumerate() {
            if !matches!(
                position.control,
                GeneralLongRunControl::Fire { .. } | GeneralLongRunControl::Tied { .. }
            ) {
                continue;
            }
            assert_eq!(graph.choices[at].len(), 1, "PM-2 dispatch is automatic");
            let GeneralLongRunControl::Tied { remaining, .. } = &position.control else {
                continue;
            };
            if !original_shares || remaining.len() != 2 {
                continue;
            }
            for edge in source.product.outgoing(ProbStateId(at)) {
                let target = &source.positions[edge.to.index()];
                if target
                    .selected
                    .as_ref()
                    .is_some_and(|identity| identity.operation().contains("Call/a\""))
                {
                    assert_eq!(
                        edge.probability, third,
                        "the remaining A share stays 1/4 against B's 1/2"
                    );
                    observed_second_a = true;
                }
            }
        }
        if original_shares {
            assert!(observed_second_a, "the real second A dispatch was checked");
        }
        let accepting = source.accepting_components(&mut meter, &cancel).unwrap();
        let predicate = source
            .product
            .labels
            .iter()
            .map(|labels| labels[0])
            .collect::<Vec<_>>();
        for (objective, value) in [
            crate::exact_probabilistic::UnboundedObjective::Min,
            crate::exact_probabilistic::UnboundedObjective::Max,
        ]
        .into_iter()
        .zip(values)
        {
            let solution = crate::exact_probabilistic::decide_general_delay_long_run_mdp(
                &source.product,
                &predicate,
                &accepting,
                objective,
                &limits,
                &cancel,
                &mut meter,
            )
            .unwrap();
            assert_eq!(
                solution.values[source.product.initial[0].2.index()],
                crate::exact_probabilistic::ExtRational::Finite(value)
            );
        }
    }
}
