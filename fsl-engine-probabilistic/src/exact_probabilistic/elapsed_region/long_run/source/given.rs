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

#[cfg(test)]
mod eligible_map_tests {
    use super::super::{key, Source};
    use super::*;
    use filament_checked::model::probabilistic::ProbForm;
    use filament_exact::{Cancel, WorkScope};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_eval::simulation::model::{ModelSystem, TimedSystem};
    use fsl_replay::{ProbabilityDocumentLimits, ProbabilityKeyAdmission};
    use ix_trace_rs::trace;

    fn exercise(maximum: u64, all_ineligible: bool) {
        let delays = if all_ineligible {
            "3 ms: 3"
        } else {
            "3 ms: 3, 1 ms: 1, 2 ms: 2"
        };
        let world = crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("a", &["phase"])]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &format!("{}\n\
                pre A using v on M::Call::a {{ self.phase = 0 and self.x >= 1 ms and self.x <= {maximum} ms }}\n\
                post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                time invariant Original when {{ self.phase = 0 }} {{ self.x <= {maximum} ms }}\n\
                delay M::Call::a ~ discrete {{ {delays} }};\n\
                probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                long_run_fraction holds(c.phase = 1) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE),
        );
        let cancel = Cancel::new();
        let work = WorkScope::new(crate::timed_world::METER);
        let system =
            ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel).unwrap();
        let timed = TimedSystem::new(&system, "M").unwrap();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
            panic!("native delay fraction")
        };
        let DelayDistribution::Discrete(rows) =
            system.input().probabilistic.delays()[0].distribution()
        else {
            panic!("native discrete support")
        };
        let order = rows
            .iter()
            .map(|(duration, _)| duration.clone())
            .collect::<Vec<_>>();
        let integer = |value| Rational::from_integer(Integer::from(value));
        assert_eq!(
            order,
            if all_ineligible {
                vec![integer(3_u64)]
            } else {
                vec![integer(3), integer(1), integer(2)]
            },
            "native admission retains written support order"
        );
        let reference = world.reference("c");
        let instance = system
            .claim_bindings(&claim.over().unwrap().1)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let limits = ProbabilityDocumentLimits::for_exact(
            &crate::exact_probabilistic::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = work.meter();
        let mut storage = 23;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let grid = super::super::super::grid::derive(
            &timed,
            claim,
            &crate::exact_probabilistic::ExactProbLimits::default(),
            &cancel,
            &mut admission,
        )
        .unwrap();
        let keys = key::NativeKeys::new(
            &timed,
            (&grid.caps, grid.scale),
            Some(&reference),
            None,
            IdentityLimits::default(),
            &mut admission,
            &cancel,
        )
        .unwrap();
        let source = Source {
            product: super::super::ProbProduct {
                states: Vec::new(),
                kind: super::super::ProductKind::Mdp,
                edges: Vec::new(),
                initial: Vec::new(),
                decided: Vec::new(),
                labels: Vec::new(),
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            },
            positions: Vec::new(),
            enabled: Vec::new(),
            observations: super::super::SourceSet::new(true),
            dead: Vec::new(),
            residual_choice: true,
            physical_locks: Vec::new(),
            continuation: None,
        };
        let mut builder = Builder {
            system: &system,
            timed: &timed,
            predicate,
            claim,
            activation: None,
            binding: Some(&reference),
            instance: Some(instance),
            caps: &grid.caps,
            scale: grid.scale,
            limits,
            cancel: &cancel,
            admission,
            key: |position: &Position, admission: &mut ProbabilityKeyAdmission<'_>| {
                keys.key(&timed, position, admission, &cancel)
            },
            source,
            known: SourceMap::new(true),
            pending: std::collections::VecDeque::new(),
            windows: Vec::new(),
        };
        let mut initials = timed
            .initial_with_budget(IdentityLimits::default(), &mut builder.admission, &cancel)
            .unwrap();
        assert_eq!(initials.len(), 1);
        let initial = initials.remove(0);
        assert!(initial.clocks().values().iter().all(Rational::is_zero));
        let (phase, held) = builder.observe(&initial, None).unwrap();
        let geometry = Geometry {
            live: (0..timed.places().len()).collect(),
            region: Region::of(&grid.caps, &vec![ClockPlace::Integer(0); grid.caps.len()]).unwrap(),
            corner: vec![0; grid.caps.len()],
        };
        let (model, _) = initial.into_parts();
        let root = builder
            .intern(Position {
                model: std::rc::Rc::new(model),
                geometry,
                phase,
                control: GeneralLongRunControl::Ready { held },
                tail: DigitalTail::Running,
                selected: None,
                pending: None,
            })
            .unwrap();
        assert!(builder.source.product.edges.is_empty());
        assert_eq!(builder.source.positions.len(), 1);
        let windows = builder.current_windows(root).unwrap();
        assert_eq!(
            windows.len(),
            1,
            "the native operation has an original legal window"
        );
        assert!(!windows[0].regions.is_empty());
        let has_given = builder.draw_given(root).unwrap();
        assert_eq!(has_given, !all_ineligible);
        let outcomes = builder
            .source
            .product
            .edges
            .iter()
            .filter(|edge| edge.from.index() == root)
            .map(|edge| {
                let GeneralLongRunControl::Given { given, .. } =
                    &builder.source.positions[edge.to.index()].control
                else {
                    panic!("draw_given must retain its native public Given row")
                };
                assert_eq!(given.len(), 1);
                (given[0].1, edge.probability.clone())
            })
            .collect::<Vec<_>>();
        if all_ineligible {
            assert!(outcomes.is_empty());
            assert_eq!(
                builder.source.positions.len(),
                1,
                "no public Given target was fabricated"
            );
        } else if maximum == 2 {
            assert_eq!(
                outcomes,
                vec![
                    (1, Rational::new(1_u64.into(), 3_u64.into()).unwrap()),
                    (2, Rational::new(2_u64.into(), 3_u64.into()).unwrap()),
                ],
                "the excluded 3-ms weight is absent from the actual conditioned normalization"
            );
        } else {
            assert_eq!(
                outcomes,
                vec![
                    (1, Rational::new(1_u64.into(), 6_u64.into()).unwrap()),
                    (2, Rational::new(1_u64.into(), 3_u64.into()).unwrap()),
                    (3, Rational::new(1_u64.into(), 2_u64.into()).unwrap()),
                ],
                "native owned consumption produces ascending ticks despite written 3,1,2 insertion"
            );
        }
    }

    #[trace("FR-196-AC-31", "FR-204-AC-45")]
    #[test]
    fn native_given_scalar_map_orders_unsorted_support_and_conditions_original_mass() {
        exercise(3, false);
        exercise(2, false);
    }

    #[trace("FR-196-AC-31", "FR-204-AC-45")]
    #[test]
    fn all_ineligible_native_given_support_leaves_no_public_given_row() {
        exercise(2, true);
    }
}
