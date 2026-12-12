// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Ready shares for automatic PM-2 dispatch.

use super::*;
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
#[implements("FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
pub(in crate::exact_probabilistic) fn original_ready_probabilities<C, E>(
    context: &mut C,
    probabilities: &mut [Rational],
    mut lookup: impl FnMut(&mut C, usize) -> Result<Option<(Rational, usize)>, E>,
    mut count: impl FnMut(&mut C, usize) -> Result<Rational, E>,
    mut arithmetic: impl FnMut(&mut C, RationalArithmetic<'_>) -> Result<Rational, E>,
) -> Result<(), E> {
    let mut total = zero();
    for (index, probability) in probabilities.iter_mut().enumerate() {
        *probability = match lookup(context, index)? {
            Some((weight, identities)) => {
                let denominator = count(context, identities)?;
                let share = arithmetic(context, RationalArithmetic::Divide(&weight, &denominator))?;
                total = arithmetic(context, RationalArithmetic::Add(&total, &share))?;
                share
            }
            None => zero(),
        };
    }
    if total.is_zero() {
        for (index, probability) in probabilities.iter_mut().enumerate() {
            *probability = match lookup(context, index)? {
                Some((_, identities)) => {
                    let denominator = count(context, identities)?;
                    let share =
                        arithmetic(context, RationalArithmetic::Divide(&one(), &denominator))?;
                    total = arithmetic(context, RationalArithmetic::Add(&total, &share))?;
                    share
                }
                None => zero(),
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
                .saturating_mul(std::mem::size_of::<
                    fsl_replay_base::probability_certificate::region_key::types::ClockPlace,
                >()),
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
                            let factor = Rational::from_integer(Integer::from(self.scale));
                            let scaled =
                                self.arithmetic(RationalArithmetic::Multiply(value, &factor))?;
                            scaled == Rational::from_integer(Integer::from(*ticks))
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
    pub(super) fn workload_weights<E>(
        &mut self,
        fire: &ProbabilityProductKey,
        remaining: &[Schedule],
        laws: &[Law<E>],
    ) -> Result<Option<Vec<Rational>>, Error> {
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
    ) -> Result<Vec<Rational>, Error> {
        let mut weights = Self::retained_buffer(&mut self.admission, remaining.len())?;
        Self::collection_work(&mut self.admission, Some(remaining.len()))?;
        weights.resize_with(remaining.len(), zero);
        original_ready_probabilities(
            self,
            &mut weights,
            |builder, index| {
                builder.work(1)?;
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
                builder.work(u64::try_from(eligible.len()).unwrap_or(u64::MAX))?;
                let count = eligible
                    .clone()
                    .filter(|candidate| candidate.identity.operation == window.identity.operation)
                    .count();
                let mut weight = None;
                for (operation, value) in workload.operations() {
                    builder.work(1)?;
                    let text = builder
                        .system
                        .operation_text_with_budget(
                            operation.declaring(),
                            operation.name(),
                            IdentityLimits::default(),
                            &mut builder.admission,
                            builder.cancel,
                        )
                        .map_err(|error| Error::Document(builder.admission.refusal(error)))?;
                    if text == Some(window.identity.operation.as_str()) {
                        weight = Some(
                            builder
                                .system
                                .clone_rational_with_budget(
                                    value,
                                    IdentityLimits::default(),
                                    &mut builder.admission,
                                    builder.cancel,
                                )
                                .map_err(|error| {
                                    Error::Document(builder.admission.refusal(error))
                                })?,
                        );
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
                fsl_eval::simulation::model::ModelKeyBudget::integer(
                    &mut builder.admission,
                    &count,
                )
                .map_err(|_| Error::Document(builder.admission.refusal(ModelKeyError::Denied)))?;
                Ok(Rational::from_integer(count))
            },
            |builder, operation| builder.arithmetic(operation),
        )?;
        Ok(weights)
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

    fn native_zero_world(outside_positive: bool, toggle: bool) -> crate::timed_world::World {
        crate::timed_world::ready_zero_share_world(outside_positive, toggle)
    }

    fn native_source(world: &crate::timed_world::World, name: &str) -> Source {
        native_source_result(world, name).unwrap()
    }

    fn native_source_result(
        world: &crate::timed_world::World,
        name: &str,
    ) -> Result<Source, Error> {
        let original = world.system();
        let cancel = Cancel::new();
        let work = filament_exact::WorkScope::new(original.meter_limits());
        let system = original
            .scoped_probability_worker(work.clone(), &cancel)
            .unwrap();
        let timed = TimedSystem::new(&system, "M").unwrap();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), name);
        let limits = fsl_replay::ExactProbLimits::default();
        let document = ProbabilityDocumentLimits::for_exact(&limits, system.meter_limits());
        let mut meter = work.meter();
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, document.storage_bytes, &cancel);
        let grid =
            super::super::super::grid::derive(&timed, claim, &limits, &cancel, &mut admission)
                .unwrap();
        let instance = claim.over().map(|over| {
            system
                .claim_bindings(over.1)
                .unwrap()
                .into_instances()
                .pop()
                .expect("the native bound object")
        });
        let reference = claim.over().map(|_| world.reference("c"));
        every_free_native(
            Subject {
                timed: &timed,
                claim,
                instance,
                binding: reference.as_ref(),
                activation: None,
                grid: &grid,
            },
            document,
            &cancel,
            admission,
        )
    }

    fn fraction(numerator: u64, denominator: u64) -> Rational {
        Rational::new(numerator.into(), denominator.into()).unwrap()
    }

    #[trace("FR-204-AC-20", "FR-204-AC-21", "FSpec-FR-725-AC-20")]
    #[test]
    fn a_suppressed_zero_due_never_stages_its_undefined_post_before_the_positive_disabler() {
        let world = crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &["phase"])]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile d = \"filament.value.integer-division.truncating/v1\";\n",
            &format!("{}\n\
                function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
                pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                post BPost using v on M::Call::b {{ self.phase = 2 }}\n\
                delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
                delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
                workload W on M {{ weight Call::a = 1; weight Call::b = 0; }}\n\
                probabilistic Q using inf on M over (c: M::Call) under W on origin {{\
                long_run_fraction holds(quotient(2 - c.phase) >= 0) weighted by delay >= rational(1,2) }}",
                crate::timed_world::DENSE),
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let source = native_source(&world, "Q");
        let fire = source
            .positions
            .iter()
            .position(|position| {
                matches!(
                    &position.control, GeneralLongRunControl::Fire { tie, .. } if tie.len() == 2
                )
            })
            .expect("the original A/B due tie exists");
        let choices = source.product.outgoing(ProbStateId(fire));
        assert_eq!(choices.len(), 1);
        let selected = source.positions[choices[0].to.index()]
            .selected
            .as_ref()
            .unwrap();
        assert!(selected.operation().contains("Call/a"));
        assert_eq!(choices[0].probability, one());
        assert!(
            source
                .positions
                .iter()
                .filter_map(|position| position.selected.as_ref())
                .all(|selected| !selected.operation().contains("Call/b")),
            "zero support creates no Operation; after A, B is genuinely disabled"
        );
        assert!(source
            .product
            .edges
            .iter()
            .all(|edge| !edge.probability.is_zero()));
    }

    fn post_of(source: &Source, operation: ProbStateId) -> ProbStateId {
        let posts = source.product.outgoing(operation);
        assert_eq!(
            posts.len(),
            1,
            "the actual native current draw has one post"
        );
        assert_eq!(posts[0].probability, one());
        posts[0].to
    }

    #[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
    #[test]
    fn native_zero_pm2_keeps_ready_counts_unit_parity_and_b_last_one_sixth() {
        for outside_positive in [false, true] {
            let world = native_zero_world(outside_positive, false);
            let zero_source = native_source(&world, "ZeroLaw");
            let unit_source = native_source(&world, "UnitLaw");
            let mut distributions = Vec::new();
            for source in [&zero_source, &unit_source] {
                let fire = source.positions.iter().position(|position| matches!(
                    &position.control, GeneralLongRunControl::Fire { tie, .. } if tie.len() == 3
                )).expect("the original A0,A1,B0 minimum tie exists");
                assert_eq!(
                    source.enabled[fire]
                        .iter()
                        .any(|identity| identity.operation().contains("Call/later")),
                    outside_positive,
                    "the positive outside-due identity is currently physically enabled",
                );
                let GeneralLongRunControl::Fire { given, .. } = &source.positions[fire].control
                else {
                    unreachable!();
                };
                assert_eq!(
                    given.len(),
                    if outside_positive { 4 } else { 3 },
                    "the original complete Given vector retains the Ready inventory"
                );
                let mut first_a = 0;
                let mut first_b = 0;
                let mut b_last = zero();
                let mut first_probabilities = Vec::new();
                for edge in source.product.outgoing(ProbStateId(fire)) {
                    let selected = source.positions[edge.to.index()].selected.as_ref().unwrap();
                    let is_a = selected.operation().contains("Call/a");
                    assert!(
                        is_a || selected.operation().contains("Call/b"),
                        "positive later is outside the minimum due set"
                    );
                    first_probabilities.push((is_a, edge.probability.clone()));
                    if !is_a {
                        first_b += 1;
                        assert_eq!(edge.probability, fraction(1, 2));
                        continue;
                    }
                    first_a += 1;
                    assert_eq!(edge.probability, fraction(1, 4));
                    let tied = post_of(source, edge.to);
                    let GeneralLongRunControl::Tied { remaining, .. } =
                        &source.positions[tied.index()].control
                    else {
                        panic!("A leaves two original due identities");
                    };
                    assert_eq!(remaining.len(), 2);
                    let mut second_a = 0;
                    let mut second_b = 0;
                    for next in source.product.outgoing(tied) {
                        let selected = source.positions[next.to.index()].selected.as_ref().unwrap();
                        if selected.operation().contains("Call/a") {
                            second_a += 1;
                            assert_eq!(
                                next.probability,
                                fraction(1, 3),
                                "original N_A remains two"
                            );
                            let last = post_of(source, next.to);
                            let final_edges = source.product.outgoing(last);
                            assert_eq!(final_edges.len(), 1);
                            assert!(source.positions[final_edges[0].to.index()]
                                .selected
                                .as_ref()
                                .unwrap()
                                .operation()
                                .contains("Call/b"));
                            assert_eq!(final_edges[0].probability, one());
                            b_last = b_last.add(&edge.probability.mul(&next.probability));
                        } else {
                            second_b += 1;
                            assert!(selected.operation().contains("Call/b"));
                            assert_eq!(next.probability, fraction(2, 3));
                        }
                    }
                    assert_eq!((second_a, second_b), (1, 1));
                }
                assert_eq!((first_a, first_b), (2, 1));
                assert_eq!(b_last, fraction(1, 6));
                first_probabilities.sort();
                distributions.push(first_probabilities);
            }
            assert_eq!(
                distributions[0], distributions[1],
                "all-zero and unit weights agree against the same original Ready counts"
            );
        }
    }

    #[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
    #[test]
    fn native_zero_pm2_tracks_positive_exhaustion_disable_and_reenable() {
        let world = native_zero_world(false, true);
        let source = native_source(&world, "ZeroLaw");
        let fire = source
            .positions
            .iter()
            .position(|position| {
                matches!(
                    &position.control, GeneralLongRunControl::Fire { tie, .. } if tie.len() == 4
                )
            })
            .expect("the original A0,A1,B0,C0 minimum tie exists");
        let mut saw_c = false;
        for edge in source.product.outgoing(ProbStateId(fire)) {
            let selected = source.positions[edge.to.index()].selected.as_ref().unwrap();
            if selected.operation().contains("Call/a") {
                assert_eq!(edge.probability, zero(), "positive due suppresses zero A");
                continue;
            }
            assert_eq!(edge.probability, fraction(1, 2));
            if selected.operation().contains("Call/b") {
                continue;
            }
            assert!(selected.operation().contains("Call/c"));
            saw_c = true;
            let disabled_b = post_of(&source, edge.to);
            let GeneralLongRunControl::Tied { remaining, .. } =
                &source.positions[disabled_b.index()].control
            else {
                panic!("C retains the original due continuation");
            };
            assert_eq!(
                remaining.len(),
                3,
                "disabled B remains original due after C fires"
            );
            let mut enabled_a = 0;
            for next in source.product.outgoing(disabled_b) {
                let selected = source.positions[next.to.index()].selected.as_ref().unwrap();
                assert!(
                    selected.operation().contains("Call/a"),
                    "B is physically disabled"
                );
                assert_eq!(
                    next.probability,
                    fraction(1, 2),
                    "exhausted C and disabled positive B do not suppress zero fallback"
                );
                enabled_a += 1;
                let reenabled_b = post_of(&source, next.to);
                let mut positive_b = 0;
                for after in source.product.outgoing(reenabled_b) {
                    let selected = source.positions[after.to.index()]
                        .selected
                        .as_ref()
                        .unwrap();
                    if selected.operation().contains("Call/a") {
                        assert_eq!(
                            after.probability,
                            zero(),
                            "re-enabled positive B suppresses A again"
                        );
                    } else {
                        assert!(selected.operation().contains("Call/b"));
                        assert_eq!(after.probability, one());
                        positive_b += 1;
                    }
                }
                assert_eq!(positive_b, 1);
            }
            assert_eq!(enabled_a, 2);
        }
        assert!(saw_c, "the actual native disabling post was visited");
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
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Lower");
        let instance = system
            .claim_bindings(&claim.over().unwrap().1)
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
    #[trace("FR-204-AC-20", "FR-187-AC-3", "FR-196-AC-29")]
    #[test]
    fn original_given_workload_completion_suppresses_mixed_zero_before_native_disabling_post() {
        let world = super::super::potential_law_tests::mixed_world_for(
            "Quiet",
            "delay M::Call::a ~ discrete { 1 ms: 1 };\n\
             delay M::Call::b ~ discrete { 1 ms: 1 };\n\
             delay M::Call::c ~ discrete { 1 ms: 1 };\n",
        );
        let source = native_source(&world, "Q");
        let fire = source
            .positions
            .iter()
            .position(|position| {
                matches!(
                    &position.control, GeneralLongRunControl::Fire { given, tie, .. }
                    if given.len() == 3 && tie.len() == 3
                )
            })
            .expect("one original complete three-Given minimum");
        let first = source.product.outgoing(ProbStateId(fire));
        assert_eq!(
            first.len(),
            2,
            "only the two positive original identities stage Operations"
        );
        let a = first
            .iter()
            .find(|edge| {
                source.positions[edge.to.index()]
                    .selected
                    .as_ref()
                    .unwrap()
                    .operation()
                    .contains("Call/a")
            })
            .unwrap();
        assert_eq!(a.probability, fraction(1, 2));
        let after_a = post_of(&source, a.to);
        let GeneralLongRunControl::Tied { remaining, .. } =
            &source.positions[after_a.index()].control
        else {
            panic!("original B and C remain due after the actual A post");
        };
        assert_eq!(remaining.len(), 2);
        assert!(
            !source.enabled[after_a.index()]
                .iter()
                .any(|identity| identity.operation().contains("Call/b")),
            "fairness keeps ALL-positive-draw-complete enabledness, separately from potential PM2 inventory"
        );
        let next = source.product.outgoing(after_a);
        assert_eq!(next.len(), 1);
        assert_eq!(next[0].probability, one());
        assert!(source.positions[next[0].to.index()]
            .selected
            .as_ref()
            .unwrap()
            .operation()
            .contains("Call/c"));
        assert!(
            source
                .positions
                .iter()
                .filter_map(|position| position.selected.as_ref())
                .all(|identity| !identity.operation().contains("Call/b")),
            "zero B never stages a draw before C's genuine disabling post"
        );
    }

    #[trace("FR-204-AC-20", "FR-187-AC-3", "FR-196-AC-29")]
    #[test]
    fn original_given_workload_completion_keeps_a_positive_mixed_draw_refusal() {
        let world = super::super::potential_law_tests::mixed_world_for(
            "W",
            "delay M::Call::a ~ discrete { 1 ms: 1 };\n\
             delay M::Call::b ~ discrete { 1 ms: 1 };\n\
             delay M::Call::c ~ discrete { 1 ms: 1 };\n",
        );
        let error = native_source_result(&world, "Q")
            .err()
            .expect("positive B after A has a missing native post");
        let Error::Product(ProductRefusal::NotMarkov(cause)) = error else {
            panic!("the original selected-law refusal must remain typed");
        };
        assert_eq!(cause.post_states, 0);
        assert!(cause.post_state_examples.is_empty());
        assert!(cause.transition.operation.contains("Call/b"));
        assert_eq!(cause.random.len(), 1);
    }
}
