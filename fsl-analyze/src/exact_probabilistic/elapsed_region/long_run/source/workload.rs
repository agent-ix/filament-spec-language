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
    /// A physical point window fixes one proposal time. Region/corner
    /// alternatives alone do not introduce an original scheduler choice.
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
        let urgent = self.timed.is_urgent(&model)?;
        let idle = !has_given && self.timed.is_quiescent(&model)?;
        for window in windows {
            self.work(1)?;
            if self.given_operation(&window.identity.operation)? {
                continue;
            }
            if idle || (!urgent && window.regions.len() > 1) {
                self.source.residual_choice = true;
                break;
            }
            if urgent {
                continue;
            }
            for region in window.regions {
                self.reserve(
                    region
                        .caps()
                        .len()
                        .saturating_mul(std::mem::size_of::<fsl_replay::ClockPlace>()),
                )?;
                if !region
                    .places()
                    .iter()
                    .any(|place| matches!(place, fsl_replay::ClockPlace::Integer(_)))
                {
                    self.source.residual_choice = true;
                    return Ok(());
                }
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
        assert!(
            !source.residual_choice,
            "Given laws leave no original scheduler choice"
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
            if remaining.len() != 2 {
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
        assert!(observed_second_a, "the real second A dispatch was checked");
        let accepting = source.accepting_components(&mut meter, &cancel).unwrap();
        let predicate = source
            .product
            .labels
            .iter()
            .map(|labels| labels[0])
            .collect::<Vec<_>>();
        for objective in [
            crate::exact_probabilistic::UnboundedObjective::Min,
            crate::exact_probabilistic::UnboundedObjective::Max,
        ] {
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
                crate::exact_probabilistic::ExtRational::Finite(
                    Rational::new(1_u64.into(), 6_u64.into()).unwrap()
                )
            );
        }
    }
}
