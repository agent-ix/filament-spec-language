// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native conditioned Given vectors and their immutable committed waits.

use filament_checked::model::probabilistic::DelayDistribution;
use filament_exact::{Integer, Rational, RationalArithmetic};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::ModelRestoreBudget;
use fsl_replay_base::probability_certificate::document::vocabulary::GeneralLongRunControl;
use fsl_replay_base::probability_certificate::region_key::types::ClockPlace;
use fsl_replay_base::probability_certificate::vocabulary::DigitalTail;
use ix_trace_rs::implements;

use super::super::Geometry;
use super::{admitted_urgent, one, zero, Builder, Error, Position, SourceMap};
use crate::exact_probabilistic::region::Region;
use crate::exact_probabilistic::route::FundedProbability;
use crate::exact_probabilistic::{ProbEdge, ProbStateId, ProductAction};

impl<'b, 's, 'm, 'a, A, K> Builder<'b, 's, 'm, A, K>
where
    A: FundedProbability<'a>,
    K: FnMut(
        &Position,
        &mut A,
    ) -> Result<
        fsl_replay_base::product_action::ProbabilityProductKey,
        fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError,
    >,
{
    #[implements("FR-196-AC-31", "FR-204-AC-45")]
    pub(super) fn arithmetic(
        &mut self,
        operation: RationalArithmetic<'_>,
    ) -> Result<Rational, Error> {
        self.work(1)?;
        let bits = filament_exact::rational_arithmetic_bits(operation)
            .to_u64()
            .ok_or(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::KeySizeOverflow)?;
        self.reserve(
            usize::try_from(bits.div_ceil(8))
                .map_err(|_| fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::KeySizeOverflow)?,
        )?;
        let value = match filament_exact::evaluate_rational_arithmetic(
            operation,
            None,
            self.admission.meter(),
        ) {
            filament_exact::Outcome::Completed(value) => value,
            filament_exact::Outcome::Incomplete(error) => {
                self.work(0)?;
                return Err(
                    fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::Accounting(Box::new(error)).into(),
                );
            }
            filament_exact::Outcome::Refused(_) | filament_exact::Outcome::Undefined(_) => {
                return Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::ObjectiveMismatch.into());
            }
        };
        super::super::check_scalar(value.max_part_bits(), self.limits.scalar_bits)?;
        Ok(value)
    }

    /// Integral translation preserves the actual fraction order. Saturation
    /// keeps the original cap; a rounded corner never establishes a guard.
    #[implements("FR-196-AC-31", "FR-922-AC-13", "FR-204-AC-45")]
    fn after_given(
        &mut self,
        at: usize,
        geometry: &Geometry,
        ticks: u64,
    ) -> Result<Option<Geometry>, Error> {
        self.work(1)?;
        let model = std::rc::Rc::clone(&self.source.positions[at].model);
        let physical = self.representative_of(&model, geometry)?;
        let duration = Rational::new(Integer::from(ticks), Integer::from(self.scale))
            .map_err(|_| fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::ObjectiveMismatch)?;
        if self.timed.delay(&physical, &duration)?.is_none() {
            return Ok(None);
        }
        self.reserve_region(&geometry.region)?;
        self.reserve_corners(&geometry.region)?;
        let mut places = Vec::new();
        for (place, cap) in geometry
            .region
            .places()
            .into_iter()
            .zip(geometry.region.caps())
        {
            self.work(1)?;
            let translated = match place {
                ClockPlace::Integer(value) => value.checked_add(ticks).map(ClockPlace::Integer),
                ClockPlace::Open { integer, class } => integer
                    .checked_add(ticks)
                    .map(|integer| ClockPlace::Open { integer, class }),
                ClockPlace::Saturated => Some(ClockPlace::Saturated),
            }
            .ok_or(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::KeySizeOverflow)?;
            let translated = match translated {
                ClockPlace::Integer(value) if value >= *cap => ClockPlace::Saturated,
                ClockPlace::Open { integer, .. } if integer >= cap - 1 => ClockPlace::Saturated,
                other => other,
            };
            Self::reserve_capacity(&mut self.admission, &mut places, 1)?;
            places.push(translated);
        }
        let classes = places
            .iter()
            .filter_map(|place| match place {
                ClockPlace::Open { class, .. } => Some(*class),
                _ => None,
            })
            .collect::<std::collections::BTreeSet<_>>();
        for place in &mut places {
            if let ClockPlace::Open { class, .. } = place {
                *class = u32::try_from(
                    classes.iter().position(|value| value == class).ok_or(
                        fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::MalformedMember("clocks"),
                    )? + 1,
                )
                .map_err(|_| fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::KeySizeOverflow)?;
            }
        }
        let region = Region::of(geometry.region.caps(), &places).ok_or(
            fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::MalformedMember("clocks"),
        )?;
        let mut corner = Vec::new();
        for (value, cap) in geometry.corner.iter().zip(geometry.region.caps()) {
            self.work(1)?;
            let value = value
                .checked_add(ticks)
                .map(|value| value.min(cap - 1))
                .ok_or(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::KeySizeOverflow)?;
            Self::reserve_capacity(&mut self.admission, &mut corner, 1)?;
            corner.push(value);
        }
        if !region.corners().contains(&corner) {
            return Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::MalformedMember("corner").into());
        }
        Ok(Some(Geometry {
            live: Self::copied_scalars(&mut self.admission, &geometry.live)?,
            region,
            corner,
        }))
    }

    #[implements("FR-196-AC-31", "FR-196-AC-29", "FR-204-AC-45")]
    pub(super) fn draw_given(&mut self, at: usize) -> Result<bool, Error> {
        if self.system.input().probabilistic.delays().is_empty() {
            return Ok(false);
        }
        let windows = self.current_windows(at)?;
        let mut racers = Vec::new();
        for window in windows.iter() {
            self.work(1)?;
            let Some(declaration) =
                self.system
                    .input()
                    .probabilistic
                    .delays()
                    .iter()
                    .find(|declaration| {
                        let operation = declaration.operation();
                        self.system
                            .operation_text(operation.declaring().clone(), operation.name())
                            == Some(window.identity.operation.as_str())
                    })
            else {
                continue;
            };
            let DelayDistribution::Discrete(support) = declaration.distribution() else {
                return Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::Unsupported.into());
            };
            let mut eligible = SourceMap::new(true);
            let mut mass = zero();
            for (duration, probability) in support {
                self.work(1)?;
                super::super::check_scalar(probability.max_part_bits(), self.limits.scalar_bits)?;
                if probability <= &zero() {
                    continue;
                }
                let ticks = crate::exact_probabilistic::digital::units(duration, self.scale)
                    .ok_or(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::ObjectiveMismatch)?;
                let geometry = self.cloned_geometry(at)?;
                let Some(after) = self.after_given(at, &geometry, ticks)? else {
                    continue;
                };
                let model = std::rc::Rc::clone(&self.source.positions[at].model);
                if !self
                    .laws_in(&model, &after, self.source.positions[at].phase)?
                    .iter()
                    .any(|law| law.schedule == window.schedule)
                {
                    continue;
                }
                let previous = eligible
                    .remove_by_with(
                        &ticks,
                        &mut self.admission,
                        Self::collection_work,
                        |admission, left, right| {
                            Self::collection_work(admission, Some(1))?;
                            Ok(left.cmp(right))
                        },
                    )?
                    .unwrap_or_else(zero);
                let merged = self.arithmetic(RationalArithmetic::Add(&previous, probability))?;
                eligible.insert_by_with(
                    ticks,
                    merged,
                    &mut self.admission,
                    Self::collection_work,
                    Self::reserve_capacity,
                    |admission, left, right| {
                        Self::collection_work(admission, Some(1))?;
                        Ok(left.cmp(right))
                    },
                )?;
                mass = self.arithmetic(RationalArithmetic::Add(&mass, probability))?;
            }
            if mass.is_zero() {
                continue;
            }
            let mut support = Vec::new();
            eligible.try_for_each_entry_with(
                self,
                |builder, ticks, probability| -> Result<(), Error> {
                    Self::collection_work(&mut builder.admission, Some(1))?;
                    let retained = (
                        ticks,
                        builder.arithmetic(RationalArithmetic::Divide(&probability, &mass))?,
                    );
                    Self::reserve_capacity(&mut builder.admission, &mut support, 1)?;
                    support.push(retained);
                    Ok(())
                },
            )?;
            Self::reserve_capacity(&mut self.admission, &mut racers, 1)?;
            racers.push((window, support));
        }
        let Some((representative, _)) = racers.first() else {
            return Ok(false);
        };
        let representative = representative.identity.clone();
        let mut indices = Self::retained_buffer(&mut self.admission, racers.len())?;
        Self::collection_work(&mut self.admission, Some(racers.len()))?;
        indices.resize(racers.len(), 0);
        loop {
            self.work(1)?;
            let mut given = Vec::new();
            let mut probability = one();
            Self::collection_work(&mut self.admission, Some(racers.len()))?;
            for ((window, support), index) in racers.iter().zip(&indices) {
                let (ticks, weight) = &support[*index];
                let retained = (
                    Self::copy_schedule(&window.schedule, &mut self.admission, self.cancel)?,
                    *ticks,
                );
                Self::reserve_capacity(&mut self.admission, &mut given, 1)?;
                given.push(retained);
                probability =
                    self.arithmetic(RationalArithmetic::Multiply(&probability, weight))?;
            }
            let geometry = self.cloned_geometry(at)?;
            let ready = self.key_at(at)?;
            let target = Position {
                model: std::rc::Rc::clone(&self.source.positions[at].model),
                geometry,
                phase: self.source.positions[at].phase,
                control: GeneralLongRunControl::Given {
                    held: self.source.positions[at].control.held(),
                    ready,
                    given,
                },
                tail: DigitalTail::Running,
                selected: None,
                pending: None,
            };
            self.edge(target, false, |to| ProbEdge {
                from: ProbStateId(at),
                to,
                choice: ProductAction::Identity(representative.clone()),
                action: None,
                draw: None,
                probability,
                elapsed: zero(),
                rewards: Vec::new(),
            })?;
            let mut carry = true;
            for (index, (_, support)) in indices.iter_mut().zip(&racers).rev() {
                *index += 1;
                if *index < support.len() {
                    carry = false;
                    break;
                }
                *index = 0;
            }
            if carry {
                break;
            }
        }
        Ok(true)
    }

    #[implements("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-45")]
    pub(super) fn commit_given(&mut self, at: usize) -> Result<(), Error> {
        self.record_enabled(at)?;
        let original = &self.source.positions[at].control;
        if !matches!(original, GeneralLongRunControl::Given { .. }) {
            return Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::MalformedMember("state").into());
        }
        let GeneralLongRunControl::Given { held, ready, given } = self
            .admission
            .clone_general_control(original, IdentityLimits::default())
            .map_err(|error| Error::Document(self.admission.refusal(error)))?
        else {
            return Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::MalformedMember("state").into());
        };
        let bound = given.iter().map(|(_, delay)| *delay).min().ok_or(
            fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::MalformedMember("state"),
        )?;
        let mut geometry = self.cloned_geometry(at)?;
        let count = geometry.live.len();
        self.reserve_region(&geometry.region)?;
        self.reserve_corners(&geometry.region)?;
        let mut caps = Self::copied_scalars(&mut self.admission, geometry.region.caps())?;
        let cap = bound
            .checked_add(1)
            .ok_or(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::KeySizeOverflow)?;
        Self::reserve_capacity(&mut self.admission, &mut caps, 1)?;
        caps.push(cap);
        let mut origins = Self::retained_buffer(&mut self.admission, count)?;
        Self::collection_work(&mut self.admission, Some(count))?;
        origins.extend((0..count).map(Some));
        Self::reserve_capacity(&mut self.admission, &mut origins, 1)?;
        origins.push(None);
        let (region, corner) = geometry
            .region
            .post_at_corner(&geometry.corner, &caps, &origins, &[(count, 0)])
            .ok_or(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::MalformedMember(
                "clocks",
            ))?;
        geometry.region = region;
        geometry.corner = corner;
        let model = std::rc::Rc::clone(&self.source.positions[at].model);
        let ready_at = Self::known_id(&self.known, &mut self.admission, ready.as_bytes())?.ok_or(
            fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::MalformedMember("state"),
        )?;
        self.reserve_region(&geometry.region)?;
        self.reserve_corners(&geometry.region)?;
        let waiting = geometry.clone();
        let mut complete = false;
        loop {
            self.work(1)?;
            if geometry.region.places().last() == Some(&ClockPlace::Saturated) {
                break;
            }
            let physical = self.representative_of(&model, &geometry)?;
            if self.timed.broken_invariant(&physical)?.is_some() {
                break;
            }
            for tie in self.complete_ties_in(ready_at, &geometry, &given)? {
                self.reserve_region(&geometry.region)?;
                self.reserve_corners(&geometry.region)?;
                let fire = Position {
                    model: std::rc::Rc::clone(&model),
                    geometry: geometry.clone(),
                    phase: self.source.positions[at].phase,
                    control: GeneralLongRunControl::Fire {
                        held,
                        ready: fsl_replay_base::product_action::ProbabilityProductKey::from_canonical_bytes(
                            Self::copy_key_bytes(&mut self.admission, ready.as_bytes())?,
                        ),
                        given: {
                            let mut copied =
                                Self::retained_buffer(&mut self.admission, given.len())?;
                            Self::collection_work(&mut self.admission, Some(given.len()))?;
                            for (schedule, delay) in &given {
                                copied.push((
                                    Self::copy_schedule(
                                        schedule,
                                        &mut self.admission,
                                        self.cancel,
                                    )?,
                                    *delay,
                                ));
                            }
                            copied
                        },
                        tie,
                    },
                    tail: DigitalTail::Running,
                    selected: None,
                    pending: None,
                };
                let fire_at = self.intern(fire)?;
                let fire_key = self.key_at(fire_at)?;
                self.reserve_region(&waiting.region)?;
                self.reserve_corners(&waiting.region)?;
                let target = Position {
                    model: std::rc::Rc::clone(&model),
                    geometry: waiting.clone(),
                    phase: self.source.positions[at].phase,
                    control: GeneralLongRunControl::Wait {
                        held,
                        fire: fire_key,
                    },
                    tail: DigitalTail::Running,
                    selected: None,
                    pending: None,
                };
                let action =
                    ProductAction::PostState(Box::new(self.source.product.states[fire_at].clone()));
                self.edge(target, false, |to| ProbEdge {
                    from: ProbStateId(at),
                    to,
                    choice: action,
                    action: None,
                    draw: None,
                    probability: one(),
                    elapsed: zero(),
                    rewards: Vec::new(),
                })?;
                complete = true;
            }
            if admitted_urgent(self.timed, &model, &mut self.admission)? {
                break;
            }
            self.reserve_region(&geometry.region)?;
            self.reserve_corners(&geometry.region)?;
            if let Some(corner) = geometry.region.unit_corner(&geometry.corner) {
                geometry.corner = corner;
            } else if let Some(region) = geometry.region.successor_at_corner(&geometry.corner) {
                geometry.region = region;
            } else {
                break;
            }
        }
        if complete {
            Ok(())
        } else {
            Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::ObjectiveMismatch.into())
        }
    }

    #[implements("FR-196-AC-28", "FR-196-AC-31", "FR-922-AC-13", "FR-204-AC-45")]
    pub(super) fn wait_given(&mut self, at: usize) -> Result<(), Error> {
        self.record_enabled(at)?;
        let GeneralLongRunControl::Wait { fire, .. } = &self.source.positions[at].control else {
            return Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::MalformedMember("state").into());
        };
        let fire_at = Self::known_id(&self.known, &mut self.admission, fire.as_bytes())?.ok_or(
            fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::MalformedMember("state"),
        )?;
        let current = &self.source.positions[at].geometry;
        let target = &self.source.positions[fire_at].geometry;
        if current.region == target.region && current.corner == target.corner {
            let geometry = self.cloned_geometry(fire_at)?;
            let target = Position {
                model: std::rc::Rc::clone(&self.source.positions[fire_at].model),
                geometry,
                phase: self.source.positions[fire_at].phase,
                control: self
                    .admission
                    .clone_general_control(
                        &self.source.positions[fire_at].control,
                        IdentityLimits::default(),
                    )
                    .map_err(|error| Error::Document(self.admission.refusal(error)))?,
                tail: DigitalTail::Running,
                selected: None,
                pending: None,
            };
            return self.post_action(at, target, zero(), false, None);
        }
        if admitted_urgent(
            self.timed,
            &self.source.positions[at].model,
            &mut self.admission,
        )? {
            return Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::ObjectiveMismatch.into());
        }
        let mut geometry = self.cloned_geometry(at)?;
        let elapsed = if let Some(corner) = geometry.region.unit_corner(&geometry.corner) {
            geometry.corner = corner;
            Rational::new(Integer::from(1_u64), Integer::from(self.scale))
                .map_err(|_| fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::ObjectiveMismatch)?
        } else if let Some(region) = geometry.region.successor_at_corner(&geometry.corner) {
            geometry.region = region;
            zero()
        } else {
            return Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::ObjectiveMismatch.into());
        };
        if geometry.region.places().last() == Some(&ClockPlace::Saturated) {
            return Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::ObjectiveMismatch.into());
        }
        let model = std::rc::Rc::clone(&self.source.positions[at].model);
        let physical = self.representative_of(&model, &geometry)?;
        if self.timed.broken_invariant(&physical)?.is_some() {
            return Err(fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError::ObjectiveMismatch.into());
        }
        let target = Position {
            model,
            geometry,
            phase: self.source.positions[at].phase,
            control: self
                .admission
                .clone_general_control(
                    &self.source.positions[at].control,
                    IdentityLimits::default(),
                )
                .map_err(|error| Error::Document(self.admission.refusal(error)))?,
            tail: DigitalTail::Running,
            selected: None,
            pending: None,
        };
        if elapsed.is_zero() {
            self.post_action(at, target, elapsed, false, None)
        } else {
            self.edge(target, false, |to| ProbEdge {
                from: ProbStateId(at),
                to,
                choice: ProductAction::UnitDelay,
                action: None,
                draw: None,
                probability: one(),
                elapsed,
                rewards: Vec::new(),
            })
        }
    }
}

#[cfg(feature = "test-support")]
pub(super) fn run_scenario<
    'model,
    S: crate::exact_probabilistic::private_scenarios::Scenario<'model>,
>(
    name: &str,
    scenario: &mut S,
) -> bool {
    eligible_map_tests::run_scenario(name, scenario)
}

#[cfg(feature = "test-support")]
#[path = "given_eligible_map_tests.rs"]
mod eligible_map_tests;
