// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole current native race inventory and full-proposal completion.

use filament_exact::Rational;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::ScheduledIdentity;
use fsl_replay::{
    GeneralLongRunControl, ProbabilityDocumentError, ProbabilityKeyAdmission,
    ProbabilityProductKey, Schedule,
};
use fsl_semantics::check::ProbScheduler;
use ix_trace_rs::implements;

use super::super::Geometry;
use super::{admitted_urgent, law_cell, Builder, Error, Law, Position};
use crate::exact_probabilistic::region::Region;

/// Legal proposal regions of one original full Schedule. Each region was
/// derived using all native positive current draws and all feasible posts.
pub(super) struct Window {
    pub(super) identity: ScheduledIdentity,
    pub(super) selected: ModelTransition,
    pub(super) schedule: Schedule,
    pub(super) regions: Vec<Region>,
}

impl<'b, 's, 'm, 'a, K> Builder<'b, 's, 'm, 'a, K>
where
    K: FnMut(
        &Position,
        &mut ProbabilityKeyAdmission<'a>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    /// The original Fire and its due set, including through the public
    /// current-argument intermediate. Never replace Fire by the last post.
    #[implements("FR-196-AC-25", "FR-196-AC-28", "FR-204-AC-45")]
    pub(super) fn due(
        &mut self,
        at: usize,
    ) -> Result<(ProbabilityProductKey, Vec<Schedule>), Error> {
        self.work(1)?;
        let physical = match &self.source.positions[at].control {
            GeneralLongRunControl::Operation { physical_pre, .. } => {
                Self::known_id(&self.known, &mut self.admission, physical_pre.as_bytes())?
                    .ok_or(ProbabilityDocumentError::MalformedMember("state"))?
            }
            GeneralLongRunControl::Fire { .. } | GeneralLongRunControl::Tied { .. } => at,
            _ => return Err(ProbabilityDocumentError::MalformedMember("state").into()),
        };
        if matches!(
            self.source.positions[physical].control,
            GeneralLongRunControl::Fire { .. }
        ) {
            let key = self.key_at(physical)?;
            let GeneralLongRunControl::Fire { tie, .. } = &self.source.positions[physical].control
            else {
                return Err(ProbabilityDocumentError::MalformedMember("state").into());
            };
            let mut copied = Self::retained_buffer(&mut self.admission, tie.len())?;
            Self::collection_work(&mut self.admission, Some(tie.len()))?;
            for schedule in tie {
                copied.push(Self::copy_schedule(
                    schedule,
                    &mut self.admission,
                    self.cancel,
                )?);
            }
            Ok((key, copied))
        } else {
            let GeneralLongRunControl::Tied {
                fire, remaining, ..
            } = &self.source.positions[physical].control
            else {
                return Err(ProbabilityDocumentError::MalformedMember("state").into());
            };
            let fire = ProbabilityProductKey::from_canonical_bytes(Self::copy_key_bytes(
                &mut self.admission,
                fire.as_bytes(),
            )?);
            let mut copied = Self::retained_buffer(&mut self.admission, remaining.len())?;
            Self::collection_work(&mut self.admission, Some(remaining.len()))?;
            for schedule in remaining {
                copied.push(Self::copy_schedule(
                    schedule,
                    &mut self.admission,
                    self.cancel,
                )?);
            }
            Ok((fire, copied))
        }
    }

    /// Discharge a disabled identity in an original tie ordering. Later
    /// identities may still become enabled through another due operation;
    /// skipping this identity is one order choice, not global elimination.
    #[implements("FR-196-AC-25", "FR-196-AC-28", "FR-204-AC-45")]
    pub(super) fn skip_due(
        &mut self,
        at: usize,
        fire: &ProbabilityProductKey,
        remaining: &[Schedule],
        skipped: &Schedule,
    ) -> Result<(), Error> {
        let geometry = self.cloned_geometry(at)?;
        let mut target = Position {
            model: std::rc::Rc::clone(&self.source.positions[at].model),
            geometry,
            phase: self.source.positions[at].phase,
            control: GeneralLongRunControl::Tied {
                held: self.source.positions[at].control.held(),
                fire: ProbabilityProductKey::from_canonical_bytes(Self::copy_key_bytes(
                    &mut self.admission,
                    fire.as_bytes(),
                )?),
                remaining: {
                    Self::collection_work(&mut self.admission, Some(remaining.len()))?;
                    let mut copied = Vec::new();
                    for schedule in remaining.iter().filter(|schedule| *schedule != skipped) {
                        let schedule =
                            Self::copy_schedule(schedule, &mut self.admission, self.cancel)?;
                        Self::reserve_capacity(&mut self.admission, &mut copied, 1)?;
                        copied.push(schedule);
                    }
                    copied
                },
            },
            tail: self.source.positions[at].tail,
            selected: None,
            pending: None,
        };
        if remaining.len() == 1 {
            self.finish_plan(&mut target)?;
        }
        self.post_action(at, target, super::zero(), false, None)
    }

    /// End only after the last original due identity was processed. The
    /// physical projection uses the existing simultaneous region image.
    #[implements("FR-196-AC-28", "FR-196-AC-30", "FR-204-AC-45")]
    pub(super) fn finish_plan(&mut self, position: &mut Position) -> Result<(), Error> {
        let old = &position.geometry;
        let count = old.live.len();
        if old.region.caps().len() != count + 1 {
            return Err(ProbabilityDocumentError::MalformedMember("clocks").into());
        }
        self.reserve_region(&old.region)?;
        self.reserve_corners(&old.region)?;
        let mut origins = Self::retained_buffer(&mut self.admission, count)?;
        Self::collection_work(&mut self.admission, Some(count))?;
        origins.extend((0..count).map(Some));
        let (region, corner) = old
            .region
            .post_at_corner(&old.corner, &old.region.caps()[..count], &origins, &[])
            .ok_or(ProbabilityDocumentError::MalformedMember("clocks"))?;
        position.geometry.region = region;
        position.geometry.corner = corner;
        position.control = GeneralLongRunControl::Ready {
            held: position.control.held(),
        };
        position.selected = None;
        position.pending = None;
        Ok(())
    }

    /// Read the entire original legal-window inventory before choosing any
    /// free proposal. An identity whose window ends before the winner is
    /// still a current racer, and cannot silently disappear from the plan.
    #[implements("FR-196-AC-29", "FR-204-AC-45")]
    pub(super) fn current_windows(
        &mut self,
        ready: usize,
    ) -> Result<std::rc::Rc<Vec<Window>>, Error> {
        self.work(1)?;
        if let Some(windows) = self.windows.get(ready).and_then(Option::as_ref) {
            return Ok(std::rc::Rc::clone(windows));
        }
        if !matches!(
            self.source.positions[ready].control,
            GeneralLongRunControl::Ready { .. }
        ) {
            return Err(ProbabilityDocumentError::MalformedMember("state").into());
        }
        let model = std::rc::Rc::clone(&self.source.positions[ready].model);
        let mut geometry = self.cloned_geometry(ready)?;
        if geometry.region.caps().len() != geometry.live.len() {
            return Err(ProbabilityDocumentError::MalformedMember("clocks").into());
        }
        let urgent = admitted_urgent(self.timed, &model, &mut self.admission)?;
        let mut windows: Vec<Window> = Vec::new();
        loop {
            self.work(1)?;
            let physical = self.representative_of(&model, &geometry)?;
            if self.timed.broken_invariant(&physical)?.is_some() {
                break;
            }
            for law in self.window_laws_in(&model, &geometry, self.source.positions[ready].phase)? {
                self.work(1)?;
                self.reserve_region(&geometry.region)?;
                if let Some(window) = windows
                    .iter_mut()
                    .find(|window| window.schedule == law.schedule)
                {
                    if window.selected != law.selected || window.identity != law.identity {
                        return Err(ProbabilityDocumentError::ObjectiveMismatch.into());
                    }
                    let region = geometry.region.clone();
                    Self::reserve_capacity(&mut self.admission, &mut window.regions, 1)?;
                    window.regions.push(region);
                } else {
                    let region = geometry.region.clone();
                    let mut regions = Vec::new();
                    Self::reserve_capacity(&mut self.admission, &mut regions, 1)?;
                    regions.push(region);
                    let retained = Window {
                        identity: law.identity,
                        selected: law.selected,
                        schedule: law.schedule,
                        regions,
                    };
                    Self::reserve_capacity(&mut self.admission, &mut windows, 1)?;
                    windows.push(retained);
                }
            }
            if urgent {
                break;
            }
            self.reserve_region(&geometry.region)?;
            let next = geometry.region.successor();
            if next == geometry.region {
                break;
            }
            geometry.region = next;
            self.reserve_corners(&geometry.region)?;
            geometry.corner = geometry
                .region
                .corners()
                .into_iter()
                .next()
                .ok_or(ProbabilityDocumentError::MalformedMember("corner"))?;
        }
        self.work(u64::try_from(windows.len().saturating_mul(windows.len())).unwrap_or(u64::MAX))?;
        windows.sort_by(|left, right| left.schedule.as_bytes().cmp(right.schedule.as_bytes()));
        self.reserve(std::mem::size_of::<Vec<Window>>() + 2 * std::mem::size_of::<usize>())?;
        let windows = std::rc::Rc::new(windows);
        self.windows[ready] = Some(std::rc::Rc::clone(&windows));
        Ok(windows)
    }

    /// Every feasible original minimum tie at the actual firing region.
    /// Full free assignments that induce the same complete Fire law produce
    /// one deterministic row choice, never a probabilistic mixture of delays.
    #[implements("FR-196-AC-29", "FR-204-AC-45")]
    pub(super) fn complete_free_ties(&mut self, at: usize) -> Result<Vec<Vec<Schedule>>, Error> {
        let ready_key = self.ready_reference(at)?;
        let ready = Self::known_id(&self.known, &mut self.admission, ready_key.as_bytes())?
            .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        let geometry = self.cloned_geometry(at)?;
        self.complete_ties_in(ready, &geometry, &[])
    }

    /// Given outcomes are public before this whole-assignment choice. An
    /// original Given identity with no conditioned mass is absent, never
    /// silently turned into a free racer.
    #[implements("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-45")]
    pub(super) fn complete_ties_in(
        &mut self,
        ready: usize,
        geometry: &Geometry,
        given: &[(Schedule, u64)],
    ) -> Result<Vec<Vec<Schedule>>, Error> {
        let ready_key = self.key_at(ready)?;
        let original_windows = self.current_windows(ready)?;
        let system = self.system;
        let filtered = original_windows.iter().filter(|window| {
            let declared = system
                .input()
                .probabilistic
                .delays()
                .iter()
                .any(|declaration| {
                    let operation = declaration.operation();
                    system.operation_text(operation.declaring().clone(), operation.name())
                        == Some(window.identity.operation.as_str())
                });
            !declared
                || given
                    .iter()
                    .any(|(schedule, _)| schedule == &window.schedule)
        });
        let mut windows = Vec::new();
        for window in filtered {
            Self::reserve_capacity(&mut self.admission, &mut windows, 1)?;
            windows.push(window);
        }
        if windows.is_empty() {
            return Ok(Vec::new());
        }
        let model = std::rc::Rc::clone(&self.source.positions[ready].model);
        if matches!(self.claim.scheduler, ProbScheduler::Workload(_)) {
            self.potential_laws_in(
                &model,
                geometry,
                self.source.positions[ready].phase,
                |builder, _, actual| {
                    builder.complete_ties_with_laws(
                        ready, geometry, &ready_key, &windows, given, &actual,
                    )
                },
            )
        } else {
            let actual = self.laws_in(&model, geometry, self.source.positions[ready].phase)?;
            self.complete_ties_with_laws(ready, geometry, &ready_key, &windows, given, &actual)
        }
    }

    #[implements("FR-196-AC-29", "FR-196-AC-31", "FR-204-AC-45")]
    fn complete_ties_with_laws<E>(
        &mut self,
        ready: usize,
        geometry: &Geometry,
        ready_key: &ProbabilityProductKey,
        windows: &[&Window],
        given: &[(Schedule, u64)],
        actual: &[Law<E>],
    ) -> Result<Vec<Vec<Schedule>>, Error> {
        let mut tied = Self::retained_buffer(&mut self.admission, windows.len())?;
        Self::collection_work(&mut self.admission, Some(windows.len()))?;
        tied.resize(windows.len(), false);
        let mut result = Vec::new();
        loop {
            self.work(1)?;
            if tied.iter().any(|value| *value)
                && windows.iter().zip(&tied).all(|(window, due)| {
                    !due || actual.iter().any(|law| law.schedule == window.schedule)
                })
            {
                if let Some(tie) =
                    self.complete_assignment(ready, geometry, ready_key, windows, &tied, given)?
                {
                    Self::reserve_capacity(&mut self.admission, &mut result, 1)?;
                    result.push(tie);
                }
            }
            let mut carry = true;
            for value in tied.iter_mut().rev() {
                *value = !*value;
                if *value {
                    carry = false;
                    break;
                }
            }
            if carry {
                break;
            }
        }
        Ok(result)
    }

    #[implements("FR-196-AC-29", "FR-204-AC-45")]
    fn complete_assignment(
        &mut self,
        ready: usize,
        fire_geometry: &Geometry,
        ready_key: &ProbabilityProductKey,
        windows: &[&Window],
        tied: &[bool],
        given: &[(Schedule, u64)],
    ) -> Result<Option<Vec<Schedule>>, Error> {
        let ready_geometry = self.cloned_geometry(ready)?;
        let mut racers = Self::retained_buffer(&mut self.admission, windows.len())?;
        let mut tie = Vec::new();
        for (window, due) in windows.iter().zip(tied) {
            self.work(1)?;
            racers.push(Self::copy_schedule(
                &window.schedule,
                &mut self.admission,
                self.cancel,
            )?);
            if *due {
                let copied =
                    Self::copy_schedule(&window.schedule, &mut self.admission, self.cancel)?;
                Self::reserve_capacity(&mut self.admission, &mut tie, 1)?;
                tie.push(copied);
            }
        }
        let mut indices = Self::retained_buffer(&mut self.admission, windows.len())?;
        Self::collection_work(&mut self.admission, Some(windows.len()))?;
        indices.resize(windows.len(), 0_usize);
        loop {
            self.work(1)?;
            let mut proposals = Self::retained_buffer(&mut self.admission, windows.len())?;
            for ((window, index), due) in windows.iter().zip(&indices).zip(tied) {
                self.work(1)?;
                proposals.push(law_cell::Proposal {
                    schedule: &window.schedule,
                    region: window
                        .regions
                        .get(*index)
                        .ok_or(ProbabilityDocumentError::MalformedMember("state"))?,
                    tied: *due,
                    given: given
                        .iter()
                        .find(|(schedule, _)| schedule == &window.schedule)
                        .map(|(_, ticks)| *ticks),
                });
            }
            let fire = GeneralLongRunControl::Fire {
                held: self.source.positions[ready].control.held(),
                ready: ProbabilityProductKey::from_canonical_bytes(Self::copy_key_bytes(
                    &mut self.admission,
                    ready_key.as_bytes(),
                )?),
                given: {
                    let mut copied = Self::retained_buffer(&mut self.admission, given.len())?;
                    Self::collection_work(&mut self.admission, Some(given.len()))?;
                    for (schedule, delay) in given {
                        copied.push((
                            Self::copy_schedule(schedule, &mut self.admission, self.cancel)?,
                            *delay,
                        ));
                    }
                    copied
                },
                tie: {
                    let mut copied = Self::retained_buffer(&mut self.admission, tie.len())?;
                    Self::collection_work(&mut self.admission, Some(tie.len()))?;
                    for schedule in &tie {
                        copied.push(Self::copy_schedule(
                            schedule,
                            &mut self.admission,
                            self.cancel,
                        )?);
                    }
                    copied
                },
            };
            if let Some(original) = law_cell::strict(
                &ready_geometry,
                fire_geometry,
                &racers,
                &proposals,
                &fire,
                self.limits.scalar_bits,
                &mut self.admission,
            )? {
                self.complete_tied_law_in(ready, fire_geometry, &tie, windows)?;
                if law_cell::finish(
                    &original,
                    &ready_geometry,
                    fire_geometry,
                    fire,
                    self.limits.scalar_bits,
                    &mut self.admission,
                )?
                .is_some()
                {
                    return Ok(Some(tie));
                }
            }
            let mut carry = true;
            for (index, window) in indices.iter_mut().zip(windows).rev() {
                *index += 1;
                if *index < window.regions.len() {
                    carry = false;
                    break;
                }
                *index = 0;
            }
            if carry {
                return Ok(None);
            }
        }
    }

    /// Before closing the strict assignment cell, retain every scheduler
    /// branch or positive original-Ready PM2 branch, every positive current
    /// argument outcome and every feasible post. Reads of P belong to the
    /// later actual post, never this law-completion traversal.
    #[implements("FR-196-AC-25", "FR-196-AC-29", "FR-204-AC-45")]
    #[implements("FR-204-AC-20", "FSpec-FR-725-AC-20")]
    fn complete_tied_law_in(
        &mut self,
        ready: usize,
        geometry: &Geometry,
        tie: &[Schedule],
        windows: &[&Window],
    ) -> Result<(), Error> {
        self.reserve_region(&geometry.region)?;
        self.reserve_corners(&geometry.region)?;
        let geometry = Geometry {
            live: Self::copied_scalars(&mut self.admission, &geometry.live)?,
            region: geometry.region.clone(),
            corner: Self::copied_scalars(&mut self.admission, &geometry.corner)?,
        };
        self.reserve_due(tie)?;
        let initial = Position {
            model: std::rc::Rc::clone(&self.source.positions[ready].model),
            geometry,
            phase: self.source.positions[ready].phase,
            control: GeneralLongRunControl::Ready {
                held: self.source.positions[ready].control.held(),
            },
            tail: self.source.positions[ready].tail,
            selected: None,
            pending: None,
        };
        let mut due = Self::retained_buffer(&mut self.admission, tie.len())?;
        for schedule in tie {
            due.push(Self::copy_schedule(
                schedule,
                &mut self.admission,
                self.cancel,
            )?);
        }
        let mut pending = std::collections::VecDeque::new();
        Self::reserve_queue_capacity(&mut self.admission, &mut pending, 1)?;
        pending.push_back((initial, due));
        while let Some((position, remaining)) = pending.pop_front() {
            self.work(1)?;
            if remaining.is_empty() {
                continue;
            }
            let system = self.system;
            if let ProbScheduler::Workload(name) = &self.claim.scheduler {
                let workload = system
                    .input()
                    .probabilistic
                    .workload(name)
                    .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
                self.potential_laws_in(
                    &position.model,
                    &position.geometry,
                    position.phase,
                    |builder, physical, mut laws| {
                        let weights = builder.workload_weights_for(
                            workload,
                            &remaining,
                            &laws,
                            windows.iter().copied(),
                        )?;
                        for (index, due) in remaining.iter().enumerate() {
                            if weights[index].is_zero() {
                                continue;
                            }
                            let law = laws
                                .iter_mut()
                                .find(|law| &law.schedule == due)
                                .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
                            builder.validate_current_law(physical, &position.geometry, law)?;
                        }
                        builder.queue_tied_law_posts(
                            &position,
                            &remaining,
                            laws,
                            Some(&weights),
                            &mut pending,
                        )
                    },
                )?;
            } else {
                let laws = self.laws_in(&position.model, &position.geometry, position.phase)?;
                self.queue_tied_law_posts(&position, &remaining, laws, None, &mut pending)?;
            }
        }
        Ok(())
    }

    #[implements(
        "FR-196-AC-25",
        "FR-196-AC-29",
        "FR-204-AC-20",
        "FR-204-AC-45",
        "FSpec-FR-725-AC-20"
    )]
    fn queue_tied_law_posts<E>(
        &mut self,
        position: &Position,
        remaining: &[Schedule],
        laws: Vec<Law<E>>,
        weights: Option<&[Rational]>,
        pending: &mut std::collections::VecDeque<(Position, Vec<Schedule>)>,
    ) -> Result<(), Error> {
        if weights.is_none() {
            for due in remaining {
                if laws.iter().any(|law| &law.schedule == due) {
                    continue;
                }
                self.reserve_region(&position.geometry.region)?;
                self.reserve_corners(&position.geometry.region)?;
                self.reserve_due(remaining)?;
                let geometry = Geometry {
                    live: Self::copied_scalars(&mut self.admission, &position.geometry.live)?,
                    region: position.geometry.region.clone(),
                    corner: Self::copied_scalars(&mut self.admission, &position.geometry.corner)?,
                };
                let post = Position {
                    model: std::rc::Rc::clone(&position.model),
                    geometry,
                    phase: position.phase,
                    control: GeneralLongRunControl::Ready {
                        held: position.control.held(),
                    },
                    tail: position.tail,
                    selected: None,
                    pending: None,
                };
                let mut next = Vec::new();
                for schedule in remaining.iter().filter(|schedule| *schedule != due) {
                    let copied = Self::copy_schedule(schedule, &mut self.admission, self.cancel)?;
                    Self::reserve_capacity(&mut self.admission, &mut next, 1)?;
                    next.push(copied);
                }
                Self::reserve_queue_capacity(&mut self.admission, pending, 1)?;
                pending.push_back((post, next));
            }
        }
        for law in laws {
            let Some(index) = remaining
                .iter()
                .position(|schedule| schedule == &law.schedule)
            else {
                continue;
            };
            if weights.is_some_and(|weights| weights[index].is_zero()) {
                continue;
            }
            for draw in law.draws {
                for post in draw.posts {
                    self.work(1)?;
                    self.reserve_due(remaining)?;
                    let mut next = Vec::new();
                    for schedule in remaining
                        .iter()
                        .filter(|schedule| *schedule != &law.schedule)
                    {
                        let copied =
                            Self::copy_schedule(schedule, &mut self.admission, self.cancel)?;
                        Self::reserve_capacity(&mut self.admission, &mut next, 1)?;
                        next.push(copied);
                    }
                    Self::reserve_queue_capacity(&mut self.admission, pending, 1)?;
                    pending.push_back((post, next));
                }
            }
        }
        Ok(())
    }

    /// Visit the complete original due list before constructing its continuation.
    #[implements("FR-204-AC-45")]
    pub(super) fn reserve_due(&mut self, remaining: &[Schedule]) -> Result<(), Error> {
        self.work(u64::try_from(remaining.len()).unwrap_or(u64::MAX))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn reserve_region(&mut self, region: &Region) -> Result<(), Error> {
        let dimensions = region.caps().len();
        self.work(
            u64::try_from(dimensions.saturating_mul(dimensions).saturating_add(1))
                .unwrap_or(u64::MAX),
        )?;
        self.reserve(
            std::mem::size_of::<Region>()
                + dimensions.saturating_mul(
                    2 * std::mem::size_of::<u64>() + 6 * std::mem::size_of::<usize>(),
                ),
        )
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn reserve_corners(&mut self, region: &Region) -> Result<(), Error> {
        let dimensions = region.caps().len();
        self.work(
            u64::try_from(dimensions.saturating_mul(dimensions).saturating_add(1))
                .unwrap_or(u64::MAX),
        )?;
        self.reserve(dimensions.saturating_add(1).saturating_mul(
            std::mem::size_of::<Vec<u64>>() + dimensions.saturating_mul(std::mem::size_of::<u64>()),
        ))
    }
}
