// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent General source reconstruction under the original claim context.

mod activation;
mod approximation;
mod check;
mod continuation;
mod free;
mod given;
mod grid;
mod law_cell;
mod persistent_source;
mod plans;
mod realization;
mod source_locks;
mod undefined_prefix;
mod workload;
mod zero_source;
pub(in crate::probability_certificate) use check::{check, replay};
pub(in crate::probability_certificate) use undefined_prefix::first_free_undefined_race;

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::{Integer, ObjectReference, Rational};
use fsl_eval::simulation::model::{
    ClockValuation, GuardedStep, GuardedSteps, ModelSimState, ScheduledIdentity, TimedState,
    TimedSystem,
};
use fsl_semantics::check::{
    CheckedProbabilisticClaim, ClaimActivation, ProbForm, ProbScheduler, Weighting,
};
use ix_trace_rs::implements;
use num_traits::ToPrimitive;

use crate::probability_certificate::document::reset_long_run;
#[cfg(test)]
use crate::probability_certificate::document::timed;
use crate::probability_certificate::document::timed::region::CheckerRegion;
use crate::probability_certificate::document::ProbabilityDocumentError;
use crate::probability_certificate::document::{
    fairness, long_run as numerical, LongRunPolicyChoice, LongRunProbabilityComponent,
};
use crate::probability_certificate::ProbabilityKeyAdmission;
use crate::{
    ActivationPhase, ClaimClock, ClockPlace, Corner, DigitalTail, GeneralLongRunControl,
    ProbabilityProductKey, ProductAction, RegionClock, RegionKey, Schedule,
};
use crate::{
    ProbabilityCertificateLocus, ProbabilityCertificateRejection, ProbabilityCertificateRule,
};
use filament_semantic_value::fairness::FairnessGranularity;
use law_cell::{unavailable, Budget};

type Error = ProbabilityDocumentError;

/// An actual source region and one closure corner, with only live coordinates.
/// Complete native key encoding restores canonical inactive slots separately.
#[derive(Clone)]
struct Frame {
    state: ModelSimState,
    live_slots: Vec<usize>,
    region: CheckerRegion,
    corner: Vec<u64>,
    /// The current plan's extra live dimension is always last.
    commit: Option<u64>,
}

impl Frame {
    /// Copy each owned frame payload through its original admitted owner.
    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    fn fork(&self, timed: &TimedSystem<'_, '_>, budget: &mut Budget<'_>) -> Result<Self, Error> {
        self.fork_with_state(timed, &self.state, budget)
    }

    /// Copy the same carrier with its retained discrete state source.
    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    fn fork_with_state(
        &self,
        timed: &TimedSystem<'_, '_>,
        state: &ModelSimState,
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        Ok(Self {
            state: budget.state_copy(timed, state)?,
            live_slots: budget.copy_slice(&self.live_slots)?,
            region: budget.region_copy(&self.region)?,
            corner: budget.copy_slice(&self.corner)?,
            commit: self.commit,
        })
    }
    #[implements(
        "FR-204-AC-45",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-14",
        "FSpec-FR-725-AC-16"
    )]
    fn begin_free_wait(
        &self,
        timed: &TimedSystem<'_, '_>,
        caps: &[u64],
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        self.begin_plan(timed, caps, 0, budget)
    }

    #[implements(
        "FR-204-AC-45",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    fn begin_plan(
        &self,
        timed: &TimedSystem<'_, '_>,
        caps: &[u64],
        bound: u64,
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        if self.commit.is_some() {
            return Err(unavailable());
        }
        budget.retain(self.live_slots.len().saturating_add(1).saturating_mul(128))?;
        let mut live_caps = self
            .live_slots
            .iter()
            .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
            .collect::<Result<Vec<_>, _>>()?;
        let mut sources = (0..self.live_slots.len()).map(Some).collect::<Vec<_>>();
        let mut resets = vec![None; self.live_slots.len()];
        live_caps.push(bound.checked_add(1).ok_or_else(unavailable)?);
        sources.push(None);
        resets.push(Some(0));
        let (region, corner) = self
            .region
            .post_image(&self.corner, &live_caps, &sources, &resets)
            .ok_or_else(unavailable)?;
        Ok(Self {
            state: budget.state_copy(timed, &self.state)?,
            live_slots: budget.copy_slice(&self.live_slots)?,
            region,
            corner,
            commit: Some(bound),
        })
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn remove_commit(
        &self,
        timed: &TimedSystem<'_, '_>,
        caps: &[u64],
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        if self.commit.is_none() {
            return Err(unavailable());
        }
        budget.retain(self.live_slots.len().saturating_mul(128))?;
        let live_caps = self
            .live_slots
            .iter()
            .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
            .collect::<Result<Vec<_>, _>>()?;
        let sources = (0..self.live_slots.len()).map(Some).collect::<Vec<_>>();
        let (region, corner) = self
            .region
            .post_image(
                &self.corner,
                &live_caps,
                &sources,
                &vec![None; sources.len()],
            )
            .ok_or_else(unavailable)?;
        Ok(Self {
            state: budget.state_copy(timed, &self.state)?,
            live_slots: budget.copy_slice(&self.live_slots)?,
            region,
            corner,
            commit: None,
        })
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn lawful_region(
        &self,
        timed: &TimedSystem<'_, '_>,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        let point = self.physical(timed, scale, budget)?;
        let bounds = budget.invariants(timed, &self.state)?;
        for bound in bounds {
            budget.work(1)?;
            if !bound.holds(point.clocks()) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A genuine primitive virtual wait; even abstract duration zero needs
    /// a positive physical wait, so urgency excludes both alternatives.
    #[implements("FR-204-AC-45", "FR-921-AC-33", "FR-922-AC-13")]
    fn wait_successor(
        &self,
        timed: &TimedSystem<'_, '_>,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<Option<(Self, Rational)>, Error> {
        if !self.lawful_region(timed, scale, budget)? || budget.urgent(timed, &self.state)? {
            return Ok(None);
        }
        budget.work(self.live_slots.len().saturating_add(1))?;
        let (region, corner, elapsed) = if let Some(corner) = self.region.unit_corner(&self.corner)
        {
            (
                budget.region_copy(&self.region)?,
                corner,
                Rational::new(Integer::from(1_u64), Integer::from(scale))
                    .map_err(|_| unavailable())?,
            )
        } else if let Some(region) = self.region.successor_at_corner(&self.corner) {
            if region == self.region {
                return Ok(None);
            }
            (
                region,
                budget.copy_slice(&self.corner)?,
                Rational::from_integer(Integer::from(0_u64)),
            )
        } else {
            return Ok(None);
        };
        let target = Self {
            state: budget.state_copy(timed, &self.state)?,
            live_slots: budget.copy_slice(&self.live_slots)?,
            region,
            corner,
            commit: self.commit,
        };
        if target.lawful_region(timed, scale, budget)? {
            Ok(Some((target, elapsed)))
        } else {
            Ok(None)
        }
    }
    /// Retain an independently reached physical Ready without replacing its
    /// clock tuple by a region representative. The corner is only geometry.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    fn at_point(
        timed: &TimedSystem<'_, '_>,
        actual: &TimedState,
        caps: &[u64],
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        if scale == 0
            || caps.len() != timed.places().len()
            || actual.clocks().values().len() != caps.len()
            || caps.contains(&0)
        {
            return Err(unavailable());
        }
        let mut live_slots = budget.vector(caps.len())?;
        let mut live_caps = budget.vector(caps.len())?;
        let mut values = budget.vector(caps.len())?;
        for (slot, place) in timed.places().iter().enumerate() {
            budget.work(1)?;
            if budget.live(timed, place, actual.discrete())? {
                let value = actual.clocks().get(slot).ok_or_else(unavailable)?;
                crate::probability_certificate::document::check_scalar(value, budget.limits)?;
                if value.numerator().is_negative() {
                    return Err(unavailable());
                }
                live_slots.push(slot);
                live_caps.push(caps[slot]);
                values.push(budget.rational_copy(timed, value)?);
            }
        }
        let region =
            CheckerRegion::from_valuation(&values, &live_caps, scale).ok_or_else(unavailable)?;
        let mut corner = budget.vector(live_slots.len())?;
        for (place, cap) in region.places().into_iter().zip(&live_caps) {
            budget.work(1)?;
            corner.push(match place {
                ClockPlace::Integer(integer) | ClockPlace::Open { integer, .. } => integer,
                ClockPlace::Saturated => cap.checked_sub(1).ok_or_else(unavailable)?,
            });
        }
        let frame = Self {
            state: budget.state_copy(timed, actual.discrete())?,
            live_slots,
            region,
            corner,
            commit: None,
        };
        plans::authenticate_ready(
            &frame,
            actual,
            &SourceContext::new(timed, caps, scale),
            budget,
        )?;
        Ok(frame)
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn initial(
        timed: &TimedSystem<'_, '_>,
        state: &TimedState,
        caps: &[u64],
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        if timed.places().len() != caps.len() || state.clocks().values().len() != caps.len() {
            return Err(unavailable());
        }
        let mut live_slots = budget.vector(caps.len())?;
        let mut live_caps = budget.vector(caps.len())?;
        let mut values = budget.vector(caps.len())?;
        for (slot, place) in timed.places().iter().enumerate() {
            budget.work(1)?;
            if budget.live(timed, place, state.discrete())? {
                let value = state.clocks().get(slot).ok_or_else(unavailable)?;
                if !value.is_zero() {
                    return Err(unavailable());
                }
                live_slots.push(slot);
                live_caps.push(caps[slot]);
                values.push(budget.rational_copy(timed, value)?);
            }
        }
        let region =
            CheckerRegion::from_valuation(&values, &live_caps, 1).ok_or_else(unavailable)?;
        let mut corner = budget.vector(live_slots.len())?;
        budget.work(live_slots.len())?;
        corner.resize(live_slots.len(), 0);
        Ok(Self {
            state: budget.state_copy(timed, state.discrete())?,
            corner,
            live_slots,
            region,
            commit: None,
        })
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn physical(
        &self,
        timed: &TimedSystem<'_, '_>,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<TimedState, Error> {
        budget.work(self.live_slots.len())?;
        let values = {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            self.region
                .representative_with_budget(scale, &mut admission, budget.cancel)
                .map_err(|error| admission.refusal(error))?
                .ok_or_else(unavailable)?
        };
        let mut clocks = budget.vector(timed.places().len())?;
        let zero = budget.rational_copy(timed, &Rational::from_integer(Integer::from(0_u64)))?;
        budget.work(timed.places().len())?;
        clocks.resize(timed.places().len(), zero);
        for (slot, value) in self.live_slots.iter().zip(values) {
            if !budget.live(
                timed,
                timed.places().get(*slot).ok_or_else(unavailable)?,
                &self.state,
            )? {
                return Err(unavailable());
            }
            *clocks.get_mut(*slot).ok_or_else(unavailable)? = value;
        }
        Ok(TimedState::new(
            budget.state_copy(timed, &self.state)?,
            ClockValuation::new(clocks),
        ))
    }

    /// The source owns both the place identities and the live reindex map.
    /// All old-coordinate selections are completed before reset overrides.
    #[implements("FR-921-AC-33", "FR-922-AC-14", "FR-196-AC-28", "FSpec-FR-725-AC-19")]
    fn post(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        self.post_image(timed, step, caps, scale, false, budget)
    }

    /// The original due set is still being processed. An authored post maps
    /// model coordinates simultaneously while carrying COMMIT unchanged.
    #[implements("FR-921-AC-33", "FR-922-AC-14", "FR-196-AC-28")]
    fn post_committed(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        self.post_image(timed, step, caps, scale, true, budget)
    }

    #[implements(
        "FR-204-AC-45",
        "FR-921-AC-33",
        "FR-922-AC-14",
        "FR-196-AC-28",
        "FSpec-FR-725-AC-19"
    )]
    fn post_image(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
        keep_commit: bool,
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        if caps.len() != timed.places().len() {
            return Err(unavailable());
        }
        budget.retain(caps.len().saturating_mul(128))?;
        let positions = self
            .live_slots
            .iter()
            .enumerate()
            .map(|(index, slot)| (*slot, index))
            .collect::<BTreeMap<_, _>>();
        let mut carried = BTreeMap::new();
        for (to, from) in step.carries() {
            budget.work(1)?;
            if carried.insert(*to, *from).is_some() {
                return Err(unavailable());
            }
        }
        let mut written = BTreeMap::new();
        for (slot, value) in step.resets() {
            budget.work(1)?;
            let value = budget
                .ticks(value, scale)?
                .as_big()
                .to_u64()
                .ok_or_else(unavailable)?;
            written.insert(*slot, value);
        }
        let mut live_slots = Vec::new();
        let mut live_caps = Vec::new();
        let mut sources = Vec::new();
        let mut resets = Vec::new();
        for (slot, place) in timed.places().iter().enumerate() {
            budget.work(1)?;
            if !budget.live(timed, place, step.post())? {
                continue;
            }
            let old_slot = carried.get(&slot).copied().unwrap_or(slot);
            sources.push(positions.get(&old_slot).copied());
            resets.push(written.get(&slot).copied());
            live_slots.push(slot);
            live_caps.push(caps[slot]);
        }
        let commit = if keep_commit {
            let bound = self.commit.ok_or_else(unavailable)?;
            budget.retain(128)?;
            live_caps.push(bound.checked_add(1).ok_or_else(unavailable)?);
            sources.push(Some(self.live_slots.len()));
            resets.push(None);
            Some(bound)
        } else {
            None
        };
        let (region, corner) = self
            .region
            .post_image(&self.corner, &live_caps, &sources, &resets)
            .ok_or_else(unavailable)?;
        Ok(Self {
            state: budget.state_copy(timed, step.post())?,
            live_slots,
            region,
            corner,
            commit,
        })
    }

    /// Encode through the existing complete-key owner, with original bindings
    /// and instance phase; a clock discovery index never becomes an identity.
    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn key(
        &self,
        source: &SourceContext<'_, '_, '_>,
        node: &SourceNode,
        budget: &mut Budget<'_>,
    ) -> Result<ProbabilityProductKey, Error> {
        let SourceContext {
            timed, caps, scale, ..
        } = *source;
        let binding = node.binding.as_ref();
        let activation = node
            .activation
            .as_ref()
            .map(|(instance, phase)| (instance, *phase));
        let control = &node.control;
        let pending = node.pending.as_deref();
        let tail = node.tail;
        use crate::probability_certificate::ProbabilityKeyAdmission;
        if caps.len() != timed.places().len() {
            return Err(unavailable());
        }
        budget.work(caps.len())?;
        let slots = caps.len().checked_add(1).ok_or(Error::KeySizeOverflow)?;
        budget.retain(
            caps.len()
                .checked_mul(std::mem::size_of::<RegionClock>())
                .and_then(|bytes| {
                    slots
                        .checked_mul(
                            std::mem::size_of::<u64>() + std::mem::size_of::<ClockPlace>(),
                        )?
                        .checked_add(bytes)
                })
                .and_then(|bytes| bytes.checked_add(std::mem::size_of::<ClaimClock>()))
                .ok_or(Error::KeySizeOverflow)?,
        )?;
        let discrete = {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            timed
                .system()
                .state_key_bytes_with_budget(
                    &self.state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?
        };
        let mut clock_rows = Vec::with_capacity(caps.len());
        let mut corner_rows = Vec::with_capacity(
            caps.len()
                .saturating_add(usize::from(self.commit.is_some())),
        );
        let places = self.region.places();
        let identities = source.identities(budget, |slot, budget| {
            let source_place = &timed.places()[slot];
            let (place, corner) = if budget.live(timed, source_place, &self.state)? {
                let index = self
                    .live_slots
                    .binary_search(&slot)
                    .map_err(|_| unavailable())?;
                (
                    *places.get(index).ok_or_else(unavailable)?,
                    *self.corner.get(index).ok_or_else(unavailable)?,
                )
            } else {
                (ClockPlace::Integer(0), 0)
            };
            clock_rows.push(RegionClock {
                identity: serde_json::Value::Null,
                cap: caps[slot],
                place,
            });
            corner_rows.push(corner);
            Ok(())
        })?;
        let claim_clocks = match self.commit {
            None => Vec::new(),
            Some(bound) => {
                let index = self.live_slots.len();
                corner_rows.push(*self.corner.get(index).ok_or_else(unavailable)?);
                vec![ClaimClock::Commit {
                    bound,
                    place: *places.get(index).ok_or_else(unavailable)?,
                }]
            }
        };
        let key = RegionKey {
            binding: None,
            discrete: serde_json::Value::Null,
            unit: serde_json::Value::Null,
            scale,
            clocks: clock_rows,
            claim_clocks,
            tail,
            monitor: None,
            accumulator: None,
            pending: None,
            corner: Some(Corner {
                coordinates: corner_rows,
                ticks_per_unit: 1,
            }),
        };
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let mut key = key
            .encode_general_from_canonical_with_budget(
                control,
                pending,
                &discrete,
                identities,
                binding,
                &timed.source().unit_node,
                identity,
                &mut admission,
                budget.cancel,
            )
            .map_err(|error| admission.refusal(error))?;
        if let Some((instance, phase)) = activation {
            key = key
                .with_activation_with_budget(
                    instance,
                    phase,
                    identity,
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?;
        }
        budget.retain(key.as_bytes().len().saturating_mul(4))?;
        Ok(key)
    }
}

#[derive(Clone)]
struct PhysicalDraw<Post = GuardedStep, Probability = Rational, Pending = Vec<u8>> {
    probability: Probability,
    pending: Pending,
    posts: Vec<Post>,
}

impl<Post> PhysicalDraw<Post> {
    #[implements("FR-204-AC-45")]
    fn fork_with<Other>(
        &self,
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_>,
        mut posts: impl FnMut(&[Post], &mut Budget<'_>) -> Result<Vec<Other>, Error>,
    ) -> Result<PhysicalDraw<Other>, Error> {
        budget.work(1)?;
        Ok(PhysicalDraw {
            probability: budget.rational_copy(timed, &self.probability)?,
            pending: budget.copy_slice(&self.pending)?,
            posts: posts(&self.posts, budget)?,
        })
    }
}

#[derive(Clone)]
struct PhysicalChoice<
    Post = GuardedStep,
    ScheduleMetadata = Schedule,
    Identity = ScheduledIdentity,
    Probability = Rational,
    Pending = Vec<u8>,
> {
    schedule: ScheduleMetadata,
    identity: Identity,
    draws: Vec<PhysicalDraw<Post, Probability, Pending>>,
}

impl<Post> PhysicalChoice<Post> {
    #[implements("FR-204-AC-45")]
    fn fork_with<Other>(
        &self,
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_>,
        mut posts: impl FnMut(&[Post], &mut Budget<'_>) -> Result<Vec<Other>, Error>,
    ) -> Result<PhysicalChoice<Other>, Error> {
        budget.work(1)?;
        let schedule = SourceAction::fork_schedule(&self.schedule, budget)?;
        let identity = {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            timed
                .system()
                .clone_scheduled_identity_with_budget(
                    &self.identity,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?
        };
        let mut draws = budget.vector(self.draws.len())?;
        for draw in &self.draws {
            draws.push(draw.fork_with(timed, budget, &mut posts)?);
        }
        Ok(PhysicalChoice {
            schedule,
            identity,
            draws,
        })
    }
}

impl PhysicalChoice {
    #[implements("FR-204-AC-45")]
    fn fork(&self, timed: &TimedSystem<'_, '_>, budget: &mut Budget<'_>) -> Result<Self, Error> {
        self.fork_with(timed, budget, |posts, budget| {
            Payload::fork_posts(posts, timed, budget)
        })
    }
}

#[derive(Clone)]
enum Payload {
    None,
    Fire(Vec<PhysicalChoice>),
    Operation {
        continuation: Option<(ProbabilityProductKey, Vec<Schedule>)>,
        posts: Vec<GuardedStep>,
    },
}

impl Payload {
    #[implements("FR-204-AC-45")]
    fn fork(&self, timed: &TimedSystem<'_, '_>, budget: &mut Budget<'_>) -> Result<Self, Error> {
        budget.work(1)?;
        Ok(match self {
            Self::None => Self::None,
            Self::Fire(choices) => {
                let mut copied = budget.vector(choices.len())?;
                for choice in choices {
                    copied.push(choice.fork(timed, budget)?);
                }
                Self::Fire(copied)
            }
            Self::Operation {
                continuation,
                posts,
            } => Self::Operation {
                continuation: continuation
                    .as_ref()
                    .map(|(fire, remaining)| -> Result<_, Error> {
                        let fire = ProbabilityProductKey::from_canonical_bytes(
                            budget.copy_slice(fire.as_bytes())?,
                        );
                        let mut copied = budget.vector(remaining.len())?;
                        for identity in remaining {
                            copied.push(SourceAction::fork_schedule(identity, budget)?);
                        }
                        Ok((fire, copied))
                    })
                    .transpose()?,
                posts: Self::fork_posts(posts, timed, budget)?,
            },
        })
    }

    #[implements("FR-204-AC-45")]
    fn fork_posts(
        posts: &[GuardedStep],
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_>,
    ) -> Result<Vec<GuardedStep>, Error> {
        let mut copied = budget.vector(posts.len())?;
        for post in posts {
            copied.push(budget.step_copy(timed, post)?);
        }
        Ok(copied)
    }
}

#[derive(Clone)]
struct SourceAction {
    choice: ProductAction,
    successors: Vec<(ProbabilityProductKey, Rational)>,
    elapsed: Rational,
    /// Only physical post edges take operations. Dispatch/draw identities do not.
    taken: Option<Schedule>,
    observed: bool,
}

impl SourceAction {
    /// Preserve the complete action and physical-observation history under
    /// the original caller's byte, scalar and canonical Schedule owners.
    #[implements("FR-204-AC-45")]
    fn fork(&self, timed: &TimedSystem<'_, '_>, budget: &mut Budget<'_>) -> Result<Self, Error> {
        budget.work(1)?;
        let choice = match &self.choice {
            ProductAction::Identity(schedule) => {
                ProductAction::Identity(Self::fork_schedule(schedule, budget)?)
            }
            ProductAction::PostState(key) => ProductAction::PostState(
                ProbabilityProductKey::from_canonical_bytes(budget.copy_slice(key.as_bytes())?),
            ),
            ProductAction::Reset => ProductAction::Reset,
            ProductAction::TerminalStutter => ProductAction::TerminalStutter,
            ProductAction::UnitDelay => ProductAction::UnitDelay,
            ProductAction::EnterIdleDelay => ProductAction::EnterIdleDelay,
            ProductAction::EnterIdleTail => ProductAction::EnterIdleTail,
            ProductAction::IdleDelay => ProductAction::IdleDelay,
            ProductAction::IdleObserve => ProductAction::IdleObserve,
            ProductAction::WorkloadResolve { schedule, delay } => ProductAction::WorkloadResolve {
                schedule: Self::fork_schedule(schedule, budget)?,
                delay: *delay,
            },
            ProductAction::FreeDelays(rows) => {
                let mut copied = budget.vector(rows.len())?;
                for row in rows {
                    budget.work(1)?;
                    copied.push(crate::FreeDelayActionRow {
                        given: Self::fork_delays(&row.given, budget)?,
                        free: Self::fork_delays(&row.free, budget)?,
                    });
                }
                ProductAction::FreeDelays(copied)
            }
        };
        let mut successors = budget.vector(self.successors.len())?;
        for (target, probability) in &self.successors {
            budget.work(1)?;
            successors.push((
                ProbabilityProductKey::from_canonical_bytes(budget.copy_slice(target.as_bytes())?),
                budget.rational_copy(timed, probability)?,
            ));
        }
        Ok(Self {
            choice,
            successors,
            elapsed: budget.rational_copy(timed, &self.elapsed)?,
            taken: self
                .taken
                .as_ref()
                .map(|schedule| Self::fork_schedule(schedule, budget))
                .transpose()?,
            observed: self.observed,
        })
    }

    #[implements("FR-204-AC-45")]
    fn fork_schedule(schedule: &Schedule, budget: &mut Budget<'_>) -> Result<Schedule, Error> {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        Schedule::read_canonical_with_budget(
            schedule.as_bytes(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission,
            budget.cancel,
        )
        .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45")]
    fn fork_delays<D: Copy>(
        delays: &[(Schedule, D)],
        budget: &mut Budget<'_>,
    ) -> Result<Vec<(Schedule, D)>, Error> {
        let mut copied = budget.vector(delays.len())?;
        for (schedule, delay) in delays {
            budget.work(1)?;
            copied.push((Self::fork_schedule(schedule, budget)?, *delay));
        }
        Ok(copied)
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-19")]
    fn deterministic(
        choice: ProductAction,
        target: ProbabilityProductKey,
        elapsed: Rational,
        taken: Option<Schedule>,
        observed: bool,
    ) -> Self {
        Self {
            choice,
            successors: vec![(target, Rational::from_integer(Integer::from(1_u64)))],
            elapsed,
            taken,
            observed,
        }
    }
}

/// Original timed source coordinates shared by plan and race reconstruction.
struct SourceContext<'a, 'm, 's> {
    timed: &'a TimedSystem<'m, 's>,
    caps: &'a [u64],
    scale: u64,
    clock_identities: std::cell::OnceCell<Vec<Vec<u8>>>,
}

impl<'a, 'm, 's> SourceContext<'a, 'm, 's> {
    #[implements("FR-204-AC-45")]
    fn new(timed: &'a TimedSystem<'m, 's>, caps: &'a [u64], scale: u64) -> Self {
        Self {
            timed,
            caps,
            scale,
            clock_identities: std::cell::OnceCell::new(),
        }
    }

    /// Static place metadata is independently reconstructed once, after the
    /// first model-key stage, using the same original source admission.
    #[implements("FR-204-AC-45")]
    fn identities(
        &self,
        budget: &mut Budget<'_>,
        mut visit: impl FnMut(usize, &mut Budget<'_>) -> Result<(), Error>,
    ) -> Result<&[Vec<u8>], Error> {
        budget.work(0)?;
        if let Some(identities) = self.clock_identities.get() {
            for slot in 0..identities.len() {
                visit(slot, budget)?;
            }
            return Ok(identities);
        }
        budget.work(1)?;
        let mut identities = budget.vector(self.caps.len())?;
        for slot in 0..self.caps.len() {
            budget.work(1)?;
            let identity = {
                let mut admission = ProbabilityKeyAdmission::new(
                    budget.meter,
                    budget.storage,
                    budget.limits.storage_bytes,
                    budget.cancel,
                );
                self.timed
                    .clock_place_identity_bytes_with_budget(
                        slot,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &mut admission,
                        budget.cancel,
                    )
                    .map_err(|error| admission.refusal(error))?
            };
            identities.push(identity);
            visit(slot, budget)?;
        }
        budget.work(0)?;
        // Fallible construction above leaves the cell empty on every refusal.
        Ok(self.clock_identities.get_or_init(|| identities))
    }
}

#[derive(Clone)]
struct SourceNode {
    frame: Frame,
    control: GeneralLongRunControl,
    binding: Option<ObjectReference>,
    activation: Option<(ObjectReference, ActivationPhase)>,
    pending: Option<Vec<u8>>,
    tail: DigitalTail,
    payload: Payload,
    actions: Vec<SourceAction>,
}

impl SourceNode {
    /// Fork the complete original node without dropping expansion history.
    #[implements("FR-204-AC-45")]
    fn fork(&self, timed: &TimedSystem<'_, '_>, budget: &mut Budget<'_>) -> Result<Self, Error> {
        let mut copied = self.fork_controls(timed, budget)?;
        copied.payload = self.payload.fork(timed, budget)?;
        copied.actions = budget.vector(self.actions.len())?;
        for action in &self.actions {
            copied.actions.push(action.fork(timed, budget)?);
        }
        Ok(copied)
    }

    /// Fork the original frame and controls for a view that supplies its own
    /// selected actions and does not enumerate expansion payloads.
    #[implements("FR-204-AC-45")]
    fn fork_controls(
        &self,
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        budget.work(1)?;
        let frame = self.frame.fork(timed, budget)?;
        let control = {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            self.control
                .clone_with_budget(
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?
        };
        let binding = self
            .binding
            .as_ref()
            .map(|reference| Self::fork_reference(reference, timed, budget))
            .transpose()?;
        let activation = self
            .activation
            .as_ref()
            .map(|(reference, phase)| {
                Self::fork_reference(reference, timed, budget).map(|reference| (reference, *phase))
            })
            .transpose()?;
        let pending = self
            .pending
            .as_ref()
            .map(|bytes| budget.copy_slice(bytes))
            .transpose()?;
        Ok(Self {
            frame,
            control,
            binding,
            activation,
            pending,
            tail: self.tail,
            payload: Payload::None,
            actions: Vec::new(),
        })
    }

    #[implements("FR-204-AC-45")]
    fn fork_reference(
        reference: &ObjectReference,
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_>,
    ) -> Result<ObjectReference, Error> {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        timed
            .system()
            .clone_reference_with_budget(
                reference,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                budget.cancel,
            )
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-196-AC-31", "FR-921-AC-33")]
    fn selected_action(&self, choice: &ProductAction) -> Result<&SourceAction, Error> {
        self.actions
            .iter()
            .find(|action| &action.choice == choice)
            .ok_or(Error::MalformedMember("policy"))
    }
}

/// The independent graph remains private to Replay. A completed source graph
/// is required before any document row or component can establish a bound.
pub(super) struct SourceGraph {
    nodes: BTreeMap<ProbabilityProductKey, SourceNode>,
    roots: Vec<(u32, ProbabilityProductKey, Option<ObjectReference>)>,
    edges: usize,
    pending_nodes: VecDeque<ProbabilityProductKey>,
    law_cells: BTreeMap<ProbabilityProductKey, law_cell::LawCell>,
    /// Immutable complete Fire inventory for each authenticated original Ready.
    ready_plans: BTreeMap<ProbabilityProductKey, Vec<ProbabilityProductKey>>,
    /// Proven exact-zero suffixes of the complete ORIGINAL causal source.
    /// Phase views may carry these facts but never recompute them.
    zero_time_locks: BTreeSet<ProbabilityProductKey>,
    /// Authenticated original Ready memberships in the model-only source.
    source_locks: BTreeSet<ProbabilityProductKey>,
    /// Original workload free-proposal/idle freedom, independent of abstract corners.
    residual_choice: bool,
    #[cfg(test)]
    key_attempts: usize,
    #[cfg(test)]
    last_key_bytes: usize,
    #[cfg(test)]
    max_key_bytes: usize,
}

struct AcceptingComponent {
    keys: BTreeSet<ProbabilityProductKey>,
}

impl SourceGraph {
    #[implements("FR-921-AC-32", "FR-921-AC-33")]
    fn check_source_keys<'a>(
        &self,
        offered: impl Iterator<Item = &'a ProbabilityProductKey>,
    ) -> Result<(), Error> {
        if !self.nodes.keys().eq(offered) {
            return Err(Error::MalformedMember("values"));
        }
        Ok(())
    }

    /// Qualify the narrow operation-free flow-to-lock case from its original
    /// complete Ready inventory and physical terminal classification. Other
    /// locks remain unavailable until independently established.
    #[implements("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    fn physical_lock_keys(
        &self,
        timed: &TimedSystem<'_, '_>,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<BTreeSet<ProbabilityProductKey>, Error> {
        let mut locks = BTreeSet::new();
        for key in self.zero_time_locks.iter().chain(&self.source_locks) {
            budget.work(1)?;
            budget.retain(key.as_bytes().len().saturating_add(128))?;
            locks.insert(key.clone());
        }
        for (key, node) in &self.nodes {
            budget.work(1)?;
            if !node.actions.is_empty() || locks.contains(key) {
                continue;
            }
            if !self.proven_physical_lock(node, timed, scale, budget)? {
                return Err(unavailable());
            }
            budget.retain(key.as_bytes().len().saturating_add(128))?;
            locks.insert(key.clone());
        }
        Ok(locks)
    }

    /// A sufficient proof of the narrow original operation-free lock case.
    /// False means unestablished, never a complementary numerical payoff.
    #[implements("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    fn proven_physical_lock(
        &self,
        node: &SourceNode,
        timed: &TimedSystem<'_, '_>,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        if !node.actions.is_empty() {
            return Ok(false);
        }
        let GeneralLongRunControl::Free { ready, .. } = &node.control else {
            return Ok(false);
        };
        let original = self.nodes.get(ready).ok_or_else(unavailable)?;
        // Free accounting can pass a mandatory earlier proposal's entire
        // legal window. Such a dead corner is not a complete source race.
        // The registered inventory was rebuilt at the original Ready,
        // before any virtual waiting, and must prove that no race exists.
        if !matches!(original.control, GeneralLongRunControl::Ready { .. })
            || original.binding != node.binding
            || original.activation != node.activation
            || original.control.held() != node.control.held()
            || !self.ready_plans.get(ready).is_some_and(Vec::is_empty)
        {
            return Ok(false);
        }
        let point = original.frame.physical(timed, scale, budget)?;
        budget.work(1)?;
        let terminal = timed
            .terminal_class(&point)
            .map_err(reset_long_run::timed_stop);
        budget.work(0)?;
        if !matches!(
            terminal?,
            fsl_eval::simulation::model::TimedTerminalClass::TimeLock
        ) || (timed.system().operations().is_empty()
            && !timed
                .delay_bound_attained(&point)
                .map_err(reset_long_run::timed_stop)?)
        {
            return Ok(false);
        }
        // Only a fully enumerated Free source position can end a finite
        // physical continuation. Missing draw/dispatch/idle rows are not
        // time-lock evidence.
        if node.tail != DigitalTail::Running
            || !node.frame.lawful_region(timed, scale, budget)?
            || budget.quiescent(timed, &node.frame.state)?
            || node.frame.wait_successor(timed, scale, budget)?.is_some()
            || !enabled_physical_identities(&node.frame, timed, scale, budget)?.is_empty()
        {
            return Ok(false);
        }
        // The original law proves operation-free bounded flow. Retain the
        // local lawful endpoint checks; an unreachable strict invariant
        // boundary is still not fabricated as a terminal state.
        let urgent = budget.urgent(timed, &node.frame.state)?;
        let invariants = budget.invariants(timed, &node.frame.state)?;
        budget.work(invariants.len())?;
        if !urgent && invariants.is_empty() {
            return Ok(false);
        }
        Ok(true)
    }

    /// Check source-complete Bellman bounds and a proper selected routing
    /// toward independently accepting committed components or physical locks.
    /// No selected recurrent behavior defines either target class.
    #[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    fn check_routing(
        &self,
        timed: &TimedSystem<'_, '_>,
        original: &CheckedProbabilisticClaim,
        document: &crate::GeneralLongRunDocument,
        budget: &mut Budget<'_>,
    ) -> Result<Option<ProbabilityCertificateRejection>, Error> {
        if document.conditional.is_some() {
            return Err(Error::MalformedMember("conditional"));
        }
        let certificate = &document.certificate;
        self.check_source_keys(certificate.values.iter().map(|row| &row.state))?;
        if !self
            .nodes
            .iter()
            .filter(|(_, node)| node.control.held())
            .map(|(key, _)| key)
            .eq(certificate.predicate_states.iter())
        {
            return Err(Error::MalformedMember("predicate_states"));
        }
        let minimum =
            match certificate.optimization {
                crate::LongRunOptimization::Minimum
                | crate::LongRunOptimization::WorkloadMinimum => true,
                crate::LongRunOptimization::Maximum
                | crate::LongRunOptimization::WorkloadMaximum => false,
                crate::LongRunOptimization::Workload => {
                    // This label's bound direction comes from the original
                    // comparison, already authenticated by the objective owner.
                    match document.reading {
                        crate::ProbabilityLimitReading::Liminf => true,
                        crate::ProbabilityLimitReading::Limsup => false,
                    }
                }
            };
        let components = self.accepting_components(timed, original, document.scale, budget)?;
        if components.len() != certificate.components.len() {
            return Err(Error::MalformedMember("components"));
        }
        budget.retain(self.nodes.len().saturating_mul(256))?;
        let values = certificate
            .values
            .iter()
            .map(|row| (&row.state, &row.value))
            .collect::<BTreeMap<_, _>>();
        let failed = |state: &ProbabilityProductKey, rule| {
            Some(ProbabilityCertificateRejection {
                rule,
                at: ProbabilityCertificateLocus::ProductState(state.clone()),
            })
        };
        let locks = self.physical_lock_keys(timed, document.scale, budget)?;
        let mut committed = BTreeSet::new();
        for (component, offered) in components.iter().zip(&certificate.components) {
            if let Some(rejection) = self.check_core(component, offered, minimum, budget)? {
                return Ok(Some(rejection));
            }
            let first = component.keys.first().ok_or_else(unavailable)?;
            let value = *values.get(first).ok_or_else(unavailable)?;
            if if minimum {
                value > &offered.value
            } else {
                value < &offered.value
            } {
                return Ok(failed(first, ProbabilityCertificateRule::InequalityFails));
            }
            for key in &component.keys {
                budget.work(1)?;
                if *values.get(key).ok_or_else(unavailable)? != value {
                    return Ok(failed(key, ProbabilityCertificateRule::InequalityFails));
                }
                if value == &offered.value {
                    budget.retain(key.as_bytes().len().saturating_add(128))?;
                    committed.insert(key.clone());
                }
            }
        }
        let transient = self
            .nodes
            .keys()
            .filter(|key| !locks.contains(*key) && !committed.contains(*key))
            .collect::<Vec<_>>();
        if !transient
            .iter()
            .copied()
            .eq(document.policy.iter().map(|row| &row.state))
        {
            return Err(Error::MalformedMember("policy"));
        }
        if !transient
            .iter()
            .copied()
            .eq(document.ranking.iter().map(|row| &row.0))
        {
            return Err(Error::MalformedMember("ranking"));
        }
        budget.retain(transient.len().saturating_mul(256))?;
        let policy = document
            .policy
            .iter()
            .map(|row| (&row.state, &row.choice))
            .collect::<BTreeMap<_, _>>();
        let ranks = document
            .ranking
            .iter()
            .map(|(key, rank)| (key, *rank))
            .collect::<BTreeMap<_, _>>();
        for (key, node) in &self.nodes {
            budget.work(1)?;
            let own = *values.get(key).ok_or_else(unavailable)?;
            if locks.contains(key) {
                if !own.is_zero() {
                    return Ok(failed(key, ProbabilityCertificateRule::InequalityFails));
                }
                continue;
            }
            let selected = if committed.contains(key) {
                None
            } else {
                let choice = *policy.get(key).ok_or(Error::MalformedMember("policy"))?;
                let LongRunPolicyChoice::Deterministic(choice) = choice else {
                    return Err(Error::MalformedMember("policy"));
                };
                node.selected_action(choice)?;
                Some(choice)
            };
            let mut tight = None;
            for action in &node.actions {
                budget.work(1)?;
                let mut expected = Rational::from_integer(Integer::from(0_u64));
                for (target, probability) in &action.successors {
                    budget.work(1)?;
                    let value = *values.get(target).ok_or_else(unavailable)?;
                    let weighted = crate::probability_certificate::document::arithmetic(
                        filament_exact::RationalArithmetic::Multiply(probability, value),
                        budget.meter,
                        budget.cancel,
                    )?;
                    crate::probability_certificate::document::check_scalar(
                        &weighted,
                        budget.limits,
                    )?;
                    expected = crate::probability_certificate::document::arithmetic(
                        filament_exact::RationalArithmetic::Add(&expected, &weighted),
                        budget.meter,
                        budget.cancel,
                    )?;
                    crate::probability_certificate::document::check_scalar(
                        &expected,
                        budget.limits,
                    )?;
                }
                if if minimum {
                    own > &expected
                } else {
                    own < &expected
                } {
                    return Ok(failed(key, ProbabilityCertificateRule::InequalityFails));
                }
                if selected == Some(&action.choice) {
                    if own != &expected {
                        return Ok(failed(key, ProbabilityCertificateRule::InequalityFails));
                    }
                    tight = Some(action);
                }
            }
            if selected.is_none() {
                continue;
            }
            let action = tight.ok_or(Error::MalformedMember("policy"))?;
            let rank = *ranks.get(key).ok_or(Error::MalformedMember("ranking"))?;
            if rank == 0
                || !action.successors.iter().any(|(target, probability)| {
                    probability > &Rational::from_integer(Integer::from(0_u64))
                        && (locks.contains(target)
                            || committed.contains(target)
                            || ranks.get(target).is_some_and(|next| *next < rank))
                })
            {
                return Ok(failed(key, ProbabilityCertificateRule::RankBroken));
            }
        }
        Ok(None)
    }

    /// Source enabledness is rederived on every actual region visited during
    /// waiting as well as at actual positions; dispatch is never a taken step.
    #[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    fn accepting_components(
        &self,
        timed: &TimedSystem<'_, '_>,
        claim: &CheckedProbabilisticClaim,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<Vec<AcceptingComponent>, Error> {
        let keys = self.nodes.keys().collect::<Vec<_>>();
        budget.retain(
            keys.len()
                .saturating_mul(256)
                .saturating_add(self.edges.saturating_mul(32)),
        )?;
        let positions = keys
            .iter()
            .enumerate()
            .map(|(index, key)| (*key, index))
            .collect::<BTreeMap<_, _>>();
        let mut operations = BTreeMap::<Schedule, String>::new();
        let mut nodes = Vec::with_capacity(keys.len());
        for key in &keys {
            budget.work(1)?;
            let node = self.nodes.get(*key).ok_or_else(unavailable)?;
            let choices = enabled_physical_identities(&node.frame, timed, scale, budget)?;
            let mut enabled = Vec::new();
            for (schedule, operation) in choices {
                if let Some(known) = operations.get(&schedule) {
                    if known != &operation {
                        return Err(unavailable());
                    }
                } else {
                    budget.retain(
                        schedule
                            .as_bytes()
                            .len()
                            .saturating_add(operation.len())
                            .saturating_add(128),
                    )?;
                    operations.insert(schedule.clone(), operation);
                }
                if !enabled.contains(&schedule) {
                    enabled.push(schedule);
                }
            }
            let mut actions = Vec::new();
            for action in &node.actions {
                let mut successors = Vec::new();
                for (target, probability) in &action.successors {
                    budget.work(1)?;
                    if probability > &Rational::from_integer(Integer::from(0_u64)) {
                        successors.push(*positions.get(target).ok_or_else(unavailable)?);
                    }
                }
                actions.push(fairness::FairGraphAction {
                    identity: action.taken.clone(),
                    successors,
                });
            }
            nodes.push(fairness::FairGraphState { actions, enabled });
        }
        let mut obligations = Vec::new();
        for constraint in &claim.fairness {
            budget.work(1)?;
            let operation = constraint.operation();
            let operation = timed
                .system()
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or_else(unavailable)?
                .to_owned();
            if constraint.granularity() == FairnessGranularity::Whole {
                obligations.push(fairness::FairObligation {
                    operation,
                    kind: constraint.kind(),
                    whole: true,
                    identity: None,
                });
            } else {
                let mut identities = Vec::new();
                for node in &nodes {
                    for identity in &node.enabled {
                        budget.work(1)?;
                        if operations
                            .get(identity)
                            .is_some_and(|actual| actual == &operation)
                            && !identities.contains(identity)
                        {
                            identities.push(identity.clone());
                        }
                    }
                }
                for identity in identities {
                    obligations.push(fairness::FairObligation {
                        operation: operation.clone(),
                        kind: constraint.kind(),
                        whole: false,
                        identity: Some(identity),
                    });
                }
            }
        }
        let candidates = fairness::reconstructed_components_by(
            &nodes,
            &obligations,
            (0..keys.len()).collect(),
            |schedule, operation| {
                operations
                    .get(schedule)
                    .is_some_and(|actual| actual == operation)
            },
            budget.limits,
            budget.cancel,
            budget.meter,
            budget.storage,
        )?;
        let mut accepting = Vec::new();
        for candidate in candidates {
            let mut elapsed = false;
            let mut observed = false;
            for state in &candidate {
                let node = self.nodes.get(keys[*state]).ok_or_else(unavailable)?;
                for action in &node.actions {
                    budget.work(1)?;
                    if action.successors.iter().all(|(target, _)| {
                        positions
                            .get(target)
                            .is_some_and(|target| candidate.contains(target))
                    }) {
                        elapsed |= action.elapsed > Rational::from_integer(Integer::from(0_u64));
                        observed |= action.observed;
                    }
                }
            }
            if elapsed && observed {
                accepting.push(AcceptingComponent {
                    keys: candidate
                        .into_iter()
                        .map(|index| (*keys[index]).clone())
                        .collect(),
                });
            }
        }
        accepting.sort_by(|left, right| left.keys.first().cmp(&right.keys.first()));
        Ok(accepting)
    }

    /// Derive this delta controller's OWN positive rate before any geometric
    /// error is selected. The cover uses every internal source action.
    #[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    fn controller_rate(
        &self,
        component: &AcceptingComponent,
        delta: &Rational,
        budget: &mut Budget<'_>,
    ) -> Result<Rational, Error> {
        let mut most_actions = 0;
        let mut least_branch = Rational::from_integer(Integer::from(1_u64));
        let mut least_elapsed: Option<Rational> = None;
        for key in &component.keys {
            let node = self.nodes.get(key).ok_or_else(unavailable)?;
            let mut count = 0;
            for action in &node.actions {
                budget.work(1)?;
                if !action
                    .successors
                    .iter()
                    .all(|(target, _)| component.keys.contains(target))
                {
                    continue;
                }
                count += 1;
                for (_, probability) in &action.successors {
                    if probability <= &Rational::from_integer(Integer::from(0_u64)) {
                        return Err(unavailable());
                    }
                    least_branch = least_branch.min(probability.clone());
                }
                if action.elapsed > Rational::from_integer(Integer::from(0_u64)) {
                    least_elapsed = Some(least_elapsed.map_or(action.elapsed.clone(), |value| {
                        value.min(action.elapsed.clone())
                    }));
                }
            }
            if count == 0 {
                return Err(unavailable());
            }
            most_actions = most_actions.max(count);
        }
        numerical::approximation_rate_bound(
            component.keys.len(),
            most_actions,
            &least_branch,
            &least_elapsed.ok_or_else(unavailable)?,
            delta,
            budget.limits,
            budget.cancel,
            budget.meter,
        )
    }

    /// Verify all internal source actions, then the selected tight core and
    /// every recurrent denominator. Fairness/observations belong to the cover.
    #[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    fn check_core(
        &self,
        component: &AcceptingComponent,
        offered: &LongRunProbabilityComponent,
        minimum: bool,
        budget: &mut Budget<'_>,
    ) -> Result<Option<ProbabilityCertificateRejection>, Error> {
        let first = component.keys.first().ok_or_else(unavailable)?;
        let fail = |state: &ProbabilityProductKey| {
            Some(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::InequalityFails,
                at: ProbabilityCertificateLocus::ProductState(state.clone()),
            })
        };
        if !component
            .keys
            .iter()
            .eq(offered.bias.iter().map(|row| &row.state))
        {
            return Err(Error::MalformedMember("components"));
        }
        let policy = offered
            .policy
            .as_deref()
            .ok_or(Error::MissingMember("policy"))?;
        if !component
            .keys
            .iter()
            .eq(policy.iter().map(|row| &row.state))
        {
            return Err(Error::MalformedMember("policy"));
        }
        if offered.gain != offered.value
            || offered.bias.first().is_none_or(|row| !row.value.is_zero())
        {
            return Ok(fail(first));
        }
        let keys = component.keys.iter().collect::<Vec<_>>();
        budget.retain(keys.len().saturating_mul(256))?;
        let positions = keys
            .iter()
            .enumerate()
            .map(|(index, key)| (*key, index))
            .collect::<BTreeMap<_, _>>();
        let bias = offered
            .bias
            .iter()
            .map(|row| (&row.state, &row.value))
            .collect::<BTreeMap<_, _>>();
        let mut chain = Vec::new();
        let mut elapsed = Vec::new();
        for (key, row) in keys.iter().zip(policy) {
            budget.work(1)?;
            let node = self.nodes.get(*key).ok_or_else(unavailable)?;
            let LongRunPolicyChoice::Deterministic(selected) = &row.choice else {
                return Err(Error::MalformedMember("policy"));
            };
            node.selected_action(selected)?;
            let mut chosen = None;
            for action in &node.actions {
                if !action
                    .successors
                    .iter()
                    .all(|(target, _)| component.keys.contains(target))
                {
                    continue;
                }
                let indicator =
                    Rational::from_integer(Integer::from(u64::from(node.control.held())));
                let centered = crate::probability_certificate::document::arithmetic(
                    filament_exact::RationalArithmetic::Subtract(&indicator, &offered.value),
                    budget.meter,
                    budget.cancel,
                )?;
                let mut next = crate::probability_certificate::document::arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&action.elapsed, &centered),
                    budget.meter,
                    budget.cancel,
                )?;
                for (target, probability) in &action.successors {
                    budget.work(1)?;
                    let target = *bias.get(target).ok_or_else(unavailable)?;
                    let weighted = crate::probability_certificate::document::arithmetic(
                        filament_exact::RationalArithmetic::Multiply(probability, target),
                        budget.meter,
                        budget.cancel,
                    )?;
                    crate::probability_certificate::document::check_scalar(
                        &weighted,
                        budget.limits,
                    )?;
                    next = crate::probability_certificate::document::arithmetic(
                        filament_exact::RationalArithmetic::Add(&next, &weighted),
                        budget.meter,
                        budget.cancel,
                    )?;
                    crate::probability_certificate::document::check_scalar(&next, budget.limits)?;
                }
                let own = *bias.get(*key).ok_or_else(unavailable)?;
                if if minimum { &next < own } else { &next > own } {
                    return Ok(fail(key));
                }
                if &action.choice == selected {
                    if &next != own {
                        return Ok(fail(key));
                    }
                    chosen = Some(action);
                }
            }
            let chosen = chosen.ok_or(Error::MalformedMember("policy"))?;
            chain.push(
                chosen
                    .successors
                    .iter()
                    .map(|(target, probability)| {
                        Ok((
                            *positions.get(target).ok_or_else(unavailable)?,
                            probability.clone(),
                        ))
                    })
                    .collect::<Result<Vec<_>, Error>>()?,
            );
            elapsed.push(chosen.elapsed.clone());
        }
        if !numerical::positive_core_elapsed(
            &chain,
            &elapsed,
            budget.limits,
            budget.cancel,
            budget.meter,
            budget.storage,
        )? {
            return Ok(fail(first));
        }
        Ok(None)
    }
    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn admit(
        &mut self,
        source: &SourceContext<'_, '_, '_>,
        node: SourceNode,
        budget: &mut Budget<'_>,
    ) -> Result<ProbabilityProductKey, Error> {
        #[cfg(test)]
        {
            self.key_attempts = self.key_attempts.saturating_add(1);
        }
        let result = node.frame.key(source, &node, budget);
        #[cfg(test)]
        if result.is_err() {
            let (stage, reference_bytes) = match &node.control {
                GeneralLongRunControl::Ready { .. } => ("ready", None),
                GeneralLongRunControl::Free { ready, .. } => ("free", Some(ready.as_bytes().len())),
                GeneralLongRunControl::Given { ready, .. } => {
                    ("given", Some(ready.as_bytes().len()))
                }
                GeneralLongRunControl::Fire { ready, .. } => ("fire", Some(ready.as_bytes().len())),
                GeneralLongRunControl::Wait { fire, .. } => ("wait", Some(fire.as_bytes().len())),
                GeneralLongRunControl::Tied { fire, .. } => ("tied", Some(fire.as_bytes().len())),
                GeneralLongRunControl::Operation { physical_pre, .. } => {
                    ("operation", Some(physical_pre.as_bytes().len()))
                }
            };
            eprintln!("Replay General key failure: attempts={} states={} edges={} stage={} current_key_bytes=unavailable last_key_bytes={} max_key_bytes={} reference_bytes={:?} pending_bytes={}",
                self.key_attempts, self.nodes.len(), self.edges, stage, self.last_key_bytes, self.max_key_bytes,
                reference_bytes, node.pending.as_ref().map_or(0, Vec::len));
        }
        let key = result?;
        #[cfg(test)]
        {
            self.last_key_bytes = key.as_bytes().len();
            self.max_key_bytes = self.max_key_bytes.max(key.as_bytes().len());
        }
        if self.nodes.contains_key(&key) {
            return Ok(key);
        }
        let count = self
            .nodes
            .len()
            .checked_add(1)
            .ok_or(Error::KeySizeOverflow)?;
        if count > budget.limits.states {
            return Err(crate::probability_certificate::document::exceeded(
                crate::probability_certificate::document::ProbabilityDocumentLimit::States,
                u64::try_from(budget.limits.states).unwrap_or(u64::MAX),
                u64::try_from(count).unwrap_or(u64::MAX),
            ));
        }
        budget.retain(
            key.as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<SourceNode>())
                .saturating_add(node.frame.live_slots.len().saturating_mul(192)),
        )?;
        let stored_key =
            ProbabilityProductKey::from_canonical_bytes(budget.copy_slice(key.as_bytes())?);
        let pending_key =
            ProbabilityProductKey::from_canonical_bytes(budget.copy_slice(key.as_bytes())?);
        self.nodes.insert(stored_key, node);
        self.pending_nodes.push_back(pending_key);
        Ok(key)
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn action(
        &mut self,
        key: &ProbabilityProductKey,
        action: SourceAction,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        if let Some(previous) = self
            .nodes
            .get(key)
            .ok_or_else(unavailable)?
            .actions
            .iter()
            .find(|old| old.choice == action.choice)
        {
            if previous.successors == action.successors
                && previous.elapsed == action.elapsed
                && previous.taken == action.taken
                && previous.observed == action.observed
            {
                return Ok(());
            }
            return Err(unavailable());
        }
        self.edges = self
            .edges
            .checked_add(action.successors.len())
            .ok_or(Error::KeySizeOverflow)?;
        if self.edges > budget.limits.edges {
            return Err(crate::probability_certificate::document::exceeded(
                crate::probability_certificate::document::ProbabilityDocumentLimit::Edges,
                u64::try_from(budget.limits.edges).unwrap_or(u64::MAX),
                u64::try_from(self.edges).unwrap_or(u64::MAX),
            ));
        }
        budget.work(action.successors.len())?;
        budget.retain(
            action
                .successors
                .iter()
                .map(|(key, _)| key.as_bytes().len().saturating_add(128))
                .sum::<usize>()
                .saturating_add(std::mem::size_of::<SourceAction>()),
        )?;
        self.nodes
            .get_mut(key)
            .ok_or_else(unavailable)?
            .actions
            .push(action);
        Ok(())
    }
}

/// The original free/Given region source retains both scheduler families and
/// the authored activation context; it never reauthors a claim as Origin.
#[implements(
    "FR-921-AC-33",
    "FR-196-AC-30",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-19"
)]
#[cfg(test)]
fn enumerate_every_free(
    timed_system: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    scale: u64,
    caps: &[u64],
    budget: &mut Budget<'_>,
) -> Result<SourceGraph, Error> {
    if timed::admission::delays_of(timed_system.system(), claim)?
        != fsl_eval::simulation::model::DelayClass::Free
    {
        return Err(unavailable());
    }
    enumerate_every(timed_system, claim, scale, caps, budget)
}

#[implements(
    "FR-921-AC-33",
    "FR-196-AC-28",
    "FR-196-AC-30",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
#[implements("FSpec-FR-421-AC-19")]
fn enumerate_every(
    timed_system: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    scale: u64,
    caps: &[u64],
    budget: &mut Budget<'_>,
) -> Result<SourceGraph, Error> {
    let mut graph = enumerate_stages(timed_system, claim, scale, caps, budget)?;
    free::qualify(&mut graph, timed_system, scale, budget)?;
    graph.zero_time_locks = zero_source::derive(&graph, timed_system, scale, budget)?;
    graph.source_locks = source_locks::derive(&graph, timed_system, claim, scale, caps, budget)?;
    let competing_end =
        check::conditional::has_competing_waiting_end(&graph, timed_system, claim, scale, budget)?;
    graph.residual_choice |= competing_end;
    Ok(graph)
}

/// Reconstruct the complete primitive stages before original-law qualification.
#[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn enumerate_stages(
    timed_system: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    scale: u64,
    caps: &[u64],
    budget: &mut Budget<'_>,
) -> Result<SourceGraph, Error> {
    let ProbForm::LongRunFraction {
        predicate: _,
        weight: Some(Weighting::Delay),
        ..
    } = &claim.form
    else {
        return Err(Error::ObjectiveMismatch);
    };
    if scale == 0 || caps.len() != timed_system.places().len() {
        return Err(unavailable());
    }
    if timed_system.is_free_delay()
        || timed_system.tick_period().is_some()
        || timed_system.source().source != fsl_semantics::check::TimeSourceKind::Dense
    {
        return Err(unavailable());
    }
    let source = SourceContext::new(timed_system, caps, scale);
    let bindings = match &claim.over {
        None => vec![None],
        Some(over) => {
            let filament_exact::ValueType::Reference(object) = &over.value_type else {
                return Err(
                    crate::probability_certificate::ExactProbabilityGraphError::UnsupportedBinding
                        .into(),
                );
            };
            let instances = timed_system
                .system()
                .claim_instances(&over.value_type)
                .map_err(|error| match error {
                    fsl_eval::simulation::model::NoClaimInstances::NotSimulated(error) => {
                        crate::probability_certificate::instance_graph_error(error)
                    }
                    fsl_eval::simulation::model::NoClaimInstances::NoInitialState => {
                        crate::probability_certificate::ExactProbabilityGraphError::NoInitialState
                    }
                    fsl_eval::simulation::model::NoClaimInstances::NoInstance => {
                        crate::probability_certificate::ExactProbabilityGraphError::NoInstance
                    }
                })?;
            budget.retain(instances.as_slice().len().saturating_mul(256))?;
            let mut bindings = Vec::new();
            for instance in instances.as_slice() {
                budget.work(1)?;
                bindings.push(Some(timed_system.system().written_reference(object.clone(), instance).map_err(|_| crate::probability_certificate::ExactProbabilityGraphError::ExpansionRefused)?));
            }
            bindings
        }
    };
    let instances = match &claim.activation {
        ClaimActivation::Origin => vec![None],
        ClaimActivation::Each { value_type, .. } => {
            activation::references(timed_system.system(), value_type, budget)?
                .into_iter()
                .map(|instance| Some((instance, ActivationPhase::Waiting)))
                .collect()
        }
    };
    let mut graph = SourceGraph {
        nodes: BTreeMap::new(),
        roots: Vec::new(),
        edges: 0,
        pending_nodes: VecDeque::new(),
        law_cells: BTreeMap::new(),
        ready_plans: BTreeMap::new(),
        zero_time_locks: BTreeSet::new(),
        source_locks: BTreeSet::new(),
        residual_choice: false,
        #[cfg(test)]
        key_attempts: 0,
        #[cfg(test)]
        last_key_bytes: 0,
        #[cfg(test)]
        max_key_bytes: 0,
    };
    for (position, initial) in budget.initial_states(timed_system)?.into_iter().enumerate() {
        for binding in &bindings {
            for instance in &instances {
                let frame = Frame::initial(timed_system, &initial, caps, budget)?;
                if !frame.lawful_region(timed_system, scale, budget)? {
                    return Err(unavailable());
                }
                let (activation, held) = activation::observation(
                    &frame,
                    timed_system,
                    claim,
                    binding.as_ref(),
                    instance.as_ref(),
                    scale,
                    budget,
                )?;
                let key = graph.admit(
                    &source,
                    SourceNode {
                        frame,
                        control: GeneralLongRunControl::Ready { held },
                        binding: binding.clone(),
                        activation,
                        pending: None,
                        tail: DigitalTail::Running,
                        payload: Payload::None,
                        actions: Vec::new(),
                    },
                    budget,
                )?;
                budget.retain(key.as_bytes().len().saturating_add(256))?;
                graph.roots.push((
                    u32::try_from(position).map_err(|_| Error::KeySizeOverflow)?,
                    key,
                    binding.clone(),
                ));
            }
        }
    }
    if graph.roots.is_empty() {
        return Err(
            crate::probability_certificate::ExactProbabilityGraphError::NoInitialState.into(),
        );
    }
    while let Some(key) = graph.pending_nodes.pop_front() {
        budget.work(1)?;
        let original = graph.nodes.get(&key).ok_or_else(unavailable)?;
        let mut current = original.fork(timed_system, budget)?;
        let held = current.control.held();
        let zero = Rational::from_integer(Integer::from(0_u64));
        match &current.control {
            GeneralLongRunControl::Ready { .. } => {
                if current.tail == DigitalTail::Running {
                    workload::note_choices(&mut graph, &current, claim, &source, budget)?;
                }
                if current.tail == DigitalTail::Running
                    && given::draw_public(&mut graph, &key, &current, &source, budget)?
                {
                    continue;
                }

                let waiting = current.frame.begin_free_wait(timed_system, caps, budget)?;
                let target = graph.admit(
                    &source,
                    SourceNode {
                        frame: waiting,
                        control: GeneralLongRunControl::Free {
                            held,
                            ready: key.clone(),
                        },
                        binding: current.binding.clone(),
                        activation: current.activation.clone(),
                        pending: None,
                        tail: if current.tail == DigitalTail::Running {
                            DigitalTail::Running
                        } else {
                            DigitalTail::IdleReady
                        },
                        payload: Payload::None,
                        actions: Vec::new(),
                    },
                    budget,
                )?;
                // Starting a plan is not a positive physical delay, including
                // a plan for an already selected idle continuation.
                let choice = ProductAction::PostState(target.clone());
                graph.action(
                    &key,
                    SourceAction::deterministic(choice, target, zero.clone(), None, false),
                    budget,
                )?;
                if current.tail == DigitalTail::Running
                    && budget.quiescent(timed_system, &current.frame.state)?
                {
                    let target = graph.admit(
                        &source,
                        SourceNode {
                            frame: current.frame.fork(timed_system, budget)?,
                            control: current.control.clone(),
                            binding: current.binding.clone(),
                            activation: current.activation.clone(),
                            pending: None,
                            tail: DigitalTail::IdleReady,
                            payload: Payload::None,
                            actions: Vec::new(),
                        },
                        budget,
                    )?;
                    graph.action(
                        &key,
                        SourceAction::deterministic(
                            ProductAction::EnterIdleTail,
                            target,
                            zero,
                            None,
                            false,
                        ),
                        budget,
                    )?;
                }
            }
            GeneralLongRunControl::Free { ready, .. } => {
                if let Some((frame, elapsed)) =
                    current.frame.wait_successor(timed_system, scale, budget)?
                {
                    let target = graph.admit(
                        &source,
                        SourceNode {
                            frame,
                            control: current.control.clone(),
                            binding: current.binding.clone(),
                            activation: current.activation.clone(),
                            pending: None,
                            tail: if current.tail == DigitalTail::Running {
                                DigitalTail::Running
                            } else {
                                DigitalTail::IdleDelayed
                            },
                            payload: Payload::None,
                            actions: Vec::new(),
                        },
                        budget,
                    )?;
                    let choice = if elapsed.is_zero() {
                        ProductAction::PostState(target.clone())
                    } else if current.tail == DigitalTail::Running {
                        ProductAction::UnitDelay
                    } else {
                        ProductAction::IdleDelay
                    };
                    graph.action(
                        &key,
                        SourceAction::deterministic(choice, target, elapsed, None, false),
                        budget,
                    )?;
                }
                if current.tail == DigitalTail::Running
                    && budget.quiescent(timed_system, &current.frame.state)?
                {
                    // The wait has made no new position. Selecting the idle
                    // continuation preserves its ORIGINAL Ready and COMMIT;
                    // its first stutter may use that already-positive wait.
                    let target = graph.admit(
                        &source,
                        SourceNode {
                            frame: current.frame.fork(timed_system, budget)?,
                            control: current.control.clone(),
                            binding: current.binding.clone(),
                            activation: current.activation.clone(),
                            pending: None,
                            tail: DigitalTail::IdleDelayed,
                            payload: Payload::None,
                            actions: Vec::new(),
                        },
                        budget,
                    )?;
                    graph.action(
                        &key,
                        SourceAction::deterministic(
                            ProductAction::EnterIdleTail,
                            target,
                            zero.clone(),
                            None,
                            false,
                        ),
                        budget,
                    )?;
                }
                if current.tail == DigitalTail::IdleDelayed {
                    if current.frame.region.places().last() == Some(&ClockPlace::Saturated) {
                        let frame = current.frame.remove_commit(timed_system, caps, budget)?;
                        let (next_activation, held) = activation::observation(
                            &frame,
                            timed_system,
                            claim,
                            current.binding.as_ref(),
                            current.activation.as_ref(),
                            scale,
                            budget,
                        )?;
                        let target = graph.admit(
                            &source,
                            SourceNode {
                                frame,
                                control: GeneralLongRunControl::Ready { held },
                                binding: current.binding.clone(),
                                activation: next_activation,
                                pending: None,
                                tail: DigitalTail::IdleReady,
                                payload: Payload::None,
                                actions: Vec::new(),
                            },
                            budget,
                        )?;
                        graph.action(
                            &key,
                            SourceAction::deterministic(
                                ProductAction::IdleObserve,
                                target,
                                zero,
                                None,
                                true,
                            ),
                            budget,
                        )?;
                    }
                } else if current.tail == DigitalTail::Running {
                    plans::fire_at_current(&mut graph, &key, &current, ready, &source, budget)?;
                }
            }
            GeneralLongRunControl::Fire { .. } => {
                let Payload::Fire(choices) = std::mem::replace(&mut current.payload, Payload::None)
                else {
                    return Err(unavailable());
                };
                given::dispatch(&mut graph, &key, &current, choices, claim, &source, budget)?;
            }
            GeneralLongRunControl::Operation { identity, .. } => {
                let Payload::Operation {
                    continuation,
                    posts,
                } = std::mem::replace(&mut current.payload, Payload::None)
                else {
                    return Err(unavailable());
                };
                for step in posts {
                    let frame = if continuation.is_some() {
                        current
                            .frame
                            .post_committed(timed_system, &step, caps, scale, budget)?
                    } else {
                        current
                            .frame
                            .post(timed_system, &step, caps, scale, budget)?
                    };
                    if !frame.lawful_region(timed_system, scale, budget)? {
                        return Err(unavailable());
                    }
                    let (next_activation, held) = activation::observation(
                        &frame,
                        timed_system,
                        claim,
                        current.binding.as_ref(),
                        current.activation.as_ref(),
                        scale,
                        budget,
                    )?;
                    let control = if let Some((fire, remaining)) = &continuation {
                        if remaining.is_empty() {
                            return Err(unavailable());
                        }
                        GeneralLongRunControl::Tied {
                            held,
                            fire: fire.clone(),
                            remaining: remaining.clone(),
                        }
                    } else {
                        GeneralLongRunControl::Ready { held }
                    };
                    let target = graph.admit(
                        &source,
                        SourceNode {
                            frame,
                            control,
                            binding: current.binding.clone(),
                            activation: next_activation,
                            pending: None,
                            tail: DigitalTail::Running,
                            payload: Payload::None,
                            actions: Vec::new(),
                        },
                        budget,
                    )?;
                    graph.action(
                        &key,
                        SourceAction::deterministic(
                            ProductAction::PostState(target.clone()),
                            target,
                            zero.clone(),
                            Some(identity.as_ref().clone()),
                            true,
                        ),
                        budget,
                    )?;
                }
            }
            GeneralLongRunControl::Given { .. } => {
                given::commit_fixed_race(&mut graph, &key, &current, claim, &source, budget)?
            }
            GeneralLongRunControl::Wait { .. } => {
                given::wait(&mut graph, &key, &current, &source, budget)?
            }
            GeneralLongRunControl::Tied { .. } => {
                given::tied(&mut graph, &key, &current, claim, &source, budget)?
            }
        }
    }
    Ok(graph)
}

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
fn discrete_key(
    timed: &TimedSystem<'_, '_>,
    state: &ModelSimState,
    budget: &mut Budget<'_>,
) -> Result<Vec<u8>, Error> {
    let mut admission = ProbabilityKeyAdmission::new(
        budget.meter,
        budget.storage,
        budget.limits.storage_bytes,
        budget.cancel,
    );
    timed
        .system()
        .state_key_bytes_with_budget(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission,
            budget.cancel,
        )
        .map_err(|error| admission.refusal(error))
}

/// Complete positive current argument draws and every feasible physical post
/// on the ACTUAL ordinary region, including qualified clock selectors.
#[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn physical_choices(
    frame: &Frame,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    let templates = physical_templates(frame, timed, budget)?;
    physical_choices_from_templates(frame, &templates, timed, scale, budget)
}

/// Fairness consumes only the original enabled identities. Qualify every
/// positive draw at this actual point, then move the already owned identities.
/// Physical payloads are discarded without a second copy.
#[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn enabled_physical_identities(
    frame: &Frame,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<Vec<(Schedule, String)>, Error> {
    let expansion = physical_expansion(frame, timed, budget)?;
    let templates =
        physical_templates_with(frame, &expansion.steps, timed, budget, |step, _| Ok(step))?;
    let point = frame.physical(timed, scale, budget)?;
    let mut result = budget.vector(templates.len())?;
    for template in templates {
        let mut complete = true;
        for draw in &template.draws {
            // Do not short-circuit later draws after an empty physical image.
            complete &= qualify_physical_draw(&point, draw, timed, budget, |_, _| Ok(()))?;
        }
        if complete {
            result.push((template.schedule, template.identity.operation));
        }
    }
    Ok(result)
}

/// Qualify a complete original draw at the actual clock point. The visitor
/// retains enabled posts only for consumers that need their physical image.
#[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn qualify_physical_draw<Post: std::borrow::Borrow<GuardedStep>>(
    point: &TimedState,
    draw: &PhysicalDraw<Post>,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
    mut retain: impl FnMut(&GuardedStep, &mut Budget<'_>) -> Result<(), Error>,
) -> Result<bool, Error> {
    let mut enabled_post = false;
    for post in &draw.posts {
        let step: &GuardedStep = std::borrow::Borrow::borrow(post);
        let enabled = {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            timed
                .guarded_step_enabled_with_budget(
                    point,
                    step,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?
                .map_err(reset_long_run::timed_stop)?
        };
        if enabled {
            enabled_post = true;
            retain(step, budget)?;
        }
    }
    Ok(enabled_post)
}

/// The discrete state and original draw law do not change during a race's
/// physical wait. Reuse that complete law while independently qualifying each
/// actual clock point through the existing timed step owner.
#[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn physical_choices_from_templates(
    frame: &Frame,
    templates: &[PhysicalChoice],
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    let point = frame.physical(timed, scale, budget)?;
    physical_choices_at_point(&point, templates, timed, budget)
}

/// Qualify the original complete draw law on a supplied physical fiber.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
fn physical_choices_at_point(
    point: &TimedState,
    templates: &[PhysicalChoice],
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    physical_choices_at_point_with(point, templates, None, timed, budget)
}

/// Discover potential original due identities before selection, retaining
/// mixed positive draw rows so selection cannot turn them into neutral work.
#[implements(
    "FR-196-AC-28",
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-20"
)]
fn potential_physical_choices_at_point(
    point: &TimedState,
    templates: &[PhysicalChoice],
    remaining: &[Schedule],
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    physical_choices_at_point_with(point, templates, Some((remaining, false)), timed, budget)
}

/// Qualify only an explicitly selected Every identity or positive PM2 scope.
/// A suppressed or unselected mixed identity is outside this decision.
#[implements(
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-20"
)]
fn current_physical_choices_at_point(
    point: &TimedState,
    templates: &[PhysicalChoice],
    selected: &[Schedule],
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    physical_choices_at_point_with(point, templates, Some((selected, true)), timed, budget)
}

#[implements(
    "FR-196-AC-28",
    "FR-204-AC-20",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-20"
)]
fn physical_choices_at_point_with(
    point: &TimedState,
    templates: &[PhysicalChoice],
    current: Option<(&[Schedule], bool)>,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    if let Some((scope, _)) = current {
        budget.work(scope.len())?;
        if scope.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err(unavailable());
        }
    }
    let mut result = budget.vector(templates.len())?;
    for template in templates {
        if let Some((scope, _)) = current {
            if scope.binary_search(&template.schedule).is_err() {
                continue;
            }
        }
        let mut complete = true;
        let mut any_post = false;
        let mut draws = budget.vector(template.draws.len())?;
        for draw in &template.draws {
            let mut posts = Vec::new();
            let enabled = qualify_physical_draw(point, draw, timed, budget, |step, budget| {
                // Keep every original qualified physical effect, including
                // reset/carry alternatives with the same post data key.
                budget.reserve_vector(&mut posts, 1)?;
                posts.push(budget.step_copy(timed, step)?);
                Ok(())
            })?;
            if current.is_none() || !draw.probability.is_zero() {
                complete &= enabled;
            }
            any_post |= !draw.probability.is_zero() && enabled;
            draws.push(PhysicalDraw {
                probability: budget.rational_copy(timed, &draw.probability)?,
                pending: budget.copy_slice(&draw.pending)?,
                posts,
            });
        }
        if let Some((_, strict)) = current {
            if !any_post {
                continue;
            }
            if strict && !complete {
                return Err(unavailable());
            }
        }
        if complete || current.is_some() {
            let (identity, schedule) = {
                let mut admission = ProbabilityKeyAdmission::new(
                    budget.meter,
                    budget.storage,
                    budget.limits.storage_bytes,
                    budget.cancel,
                );
                let identity = timed
                    .system()
                    .clone_scheduled_identity_with_budget(
                        &template.identity,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &mut admission,
                        budget.cancel,
                    )
                    .map_err(|error| admission.refusal(error))?;
                let schedule = Schedule::read_canonical_with_budget(
                    template.schedule.as_bytes(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?;
                (identity, schedule)
            };
            result.push(PhysicalChoice {
                schedule,
                identity,
                draws,
            });
        }
    }
    Ok(result)
}

/// Complete original current-draw law before actual clock qualification.
/// Given windows and lawful-cell trees reuse this source owner, retaining
/// disabled guard parts and every physical post effect for later checking.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn physical_templates(
    frame: &Frame,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    let expansion = physical_expansion(frame, timed, budget)?;
    physical_templates_with(frame, &expansion.steps, timed, budget, |step, budget| {
        budget.step_copy(timed, step)
    })
}

/// Original Ready inventory before physical waiting: a currently disabled
/// racer may become enabled at one of its original Given support points.
#[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn physical_template_identities(
    frame: &Frame,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
) -> Result<Vec<(Schedule, String)>, Error> {
    let expansion = physical_expansion(frame, timed, budget)?;
    let templates =
        physical_templates_with(frame, &expansion.steps, timed, budget, |step, _| Ok(step))?;
    let mut result = budget.vector(templates.len())?;
    for template in templates {
        result.push((template.schedule, template.identity.operation));
    }
    Ok(result)
}

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FR-204-AC-45")]
fn physical_expansion(
    frame: &Frame,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
) -> Result<GuardedSteps, Error> {
    let mut expansion = {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        timed
            .guarded_expansion_with_budget(
                &frame.state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                budget.cancel,
            )
            .map_err(|error| admission.refusal(error))?
            .map_err(reset_long_run::timed_stop)?
    };
    if let Some(finding) = expansion.undefined.take() {
        return Err(reset_long_run::timed_stop(timed.undefined_stop(finding)));
    }
    if let Some(finding) = expansion.refused.take() {
        return Err(reset_long_run::refused_finding(&finding, budget.cancel));
    }
    Ok(expansion)
}

/// One original kernel/key/post-matching collector. Availability queries
/// borrow guarded posts; retained histories copy them through their owner.
#[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn physical_templates_with<'steps, Post>(
    frame: &Frame,
    steps: &'steps [GuardedStep],
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_>,
    mut copy_post: impl FnMut(&'steps GuardedStep, &mut Budget<'_>) -> Result<Post, Error>,
) -> Result<Vec<PhysicalChoice<Post>>, Error> {
    let actions = {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        timed
            .actions_with_budget(
                &frame.state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                budget.cancel,
            )
            .map_err(|error| admission.expansion_refusal(error))?
            .map_err(|_| Error::Build(Box::new(crate::ExactProbBuildIssue::UndecidedSuccessor)))?
    };
    budget.retain(steps.len().saturating_mul(384))?;
    let mut keyed_steps = Vec::with_capacity(steps.len());
    for step in steps {
        keyed_steps.push((step, discrete_key(timed, step.post(), budget)?));
    }
    let mut result = Vec::new();
    for action in actions {
        let scheduled = reset_long_run::scheduled_identities_with_budget(
            timed.system(),
            &action,
            steps,
            budget.limits,
            budget.cancel,
            budget.meter,
            budget.storage,
        )?;
        for scheduled in scheduled {
            budget.work(1)?;
            let schedule = schedule_of_transition(timed, &scheduled, budget)?;
            let mut draws = Vec::new();
            let mut mass = Rational::from_integer(Integer::from(0_u64));
            for draw in &action.draws {
                budget.work(1)?;
                crate::probability_certificate::document::check_scalar(
                    &draw.probability,
                    budget.limits,
                )?;
                if draw.probability < Rational::from_integer(Integer::from(0_u64)) {
                    return Err(unavailable());
                }
                if draw.probability.is_zero() {
                    continue;
                }
                if draw.successors.is_empty() {
                    let state = fsl_eval::simulation::StateKey::from_canonical_bytes(discrete_key(
                        timed,
                        &frame.state,
                        budget,
                    )?);
                    budget.retain(
                        std::mem::size_of::<fsl_eval::simulation::model::NotMarkov>()
                            .saturating_add(std::mem::size_of::<crate::ExactProbBuildIssue>()),
                    )?;
                    return Err(Error::Build(Box::new(
                        crate::ExactProbBuildIssue::NotMarkov(Box::new(
                            fsl_eval::simulation::model::NotMarkov {
                                state,
                                transition: action.identity.clone(),
                                drawn_transition: draw.transition.clone(),
                                random: draw.random.clone(),
                                post_states: 0,
                                post_state_examples: Vec::new(),
                            },
                        )),
                    )));
                }
                let pending = {
                    let mut admission = ProbabilityKeyAdmission::new(
                        budget.meter,
                        budget.storage,
                        budget.limits.storage_bytes,
                        budget.cancel,
                    );
                    let bytes = timed
                        .system()
                        .pending_schedule_key_bytes_with_budget(
                            schedule.as_bytes(),
                            &draw.random,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &mut admission,
                            budget.cancel,
                        )
                        .map_err(|error| admission.refusal(error))?;
                    bytes
                };
                let mut posts = Vec::new();
                for (transition, post) in &draw.successors {
                    let expected = discrete_key(timed, post, budget)?;
                    for (step, actual) in &keyed_steps {
                        budget.work(1)?;
                        if actual == &expected
                            && reset_long_run::matches_selected_draw(
                                step.transition(),
                                transition,
                                &scheduled,
                                action.identity.arguments.len(),
                            )
                        {
                            budget.reserve_vector(&mut posts, 1)?;
                            posts.push(copy_post(*step, budget)?);
                        }
                    }
                }
                mass = crate::probability_certificate::document::arithmetic(
                    filament_exact::RationalArithmetic::Add(&mass, &draw.probability),
                    budget.meter,
                    budget.cancel,
                )?;
                crate::probability_certificate::document::check_scalar(&mass, budget.limits)?;
                budget.reserve_vector(&mut draws, 1)?;
                draws.push(PhysicalDraw {
                    probability: draw.probability.clone(),
                    pending,
                    posts,
                });
            }
            if mass != Rational::from_integer(Integer::from(1_u64)) {
                return Err(unavailable());
            }
            budget.reserve_vector(&mut result, 1)?;
            result.push(PhysicalChoice {
                schedule,
                identity: action.identity.clone(),
                draws,
            });
        }
    }
    result.sort_by(|left, right| left.schedule.cmp(&right.schedule));
    if result
        .windows(2)
        .any(|pair| pair[0].schedule == pair[1].schedule)
    {
        return Err(unavailable());
    }
    Ok(result)
}

/// Read the original complete Schedule through its native admitted encoder.
#[implements("FR-196-AC-25", "FR-921-AC-33", "FSpec-FR-725-AC-14")]
fn schedule_of_transition(
    timed: &TimedSystem<'_, '_>,
    scheduled: &filament_semantic_value::model_transition::ModelTransition,
    budget: &mut Budget<'_>,
) -> Result<Schedule, Error> {
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let mut admission = ProbabilityKeyAdmission::new(
        budget.meter,
        budget.storage,
        budget.limits.storage_bytes,
        budget.cancel,
    );
    let encoded = timed
        .system()
        .scheduled_transition_key_bytes_with_budget(
            scheduled,
            identity,
            &mut admission,
            budget.cancel,
        )
        .map_err(|error| admission.refusal(error))?;
    Schedule::read_canonical_with_budget(&encoded, identity, &mut admission, budget.cancel)
        .map_err(|error| admission.refusal(error))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn native_guarded_query_uses_original_spent_prefix_and_cancel_owner() {
        let document = crate::timed_world::document(&["x"], &[("pulse", &[])]);
        let body = format!(
            "{}\n\
            pre Pulse using v on M::Call::pulse {{ true }}\n\
            probabilistic Q using inf on M under every scheduler on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = &world.package.graph().probabilistic_model().claims()[0];
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let frame = Frame::initial(&timed, &initial, &[2], &mut budget).unwrap();
        let expansion = physical_expansion(&frame, &timed, &mut budget).unwrap();
        assert!(!expansion.steps.is_empty());
        let spent = *budget.storage;
        let repeated = physical_expansion(&frame, &timed, &mut budget)
            .expect("the repeated native pulse remains defined");
        assert_eq!(repeated.steps.len(), expansion.steps.len());
        for (original, repeated) in expansion.steps.iter().zip(&repeated.steps) {
            assert_eq!(repeated.transition(), original.transition());
            assert_eq!(repeated.parts(), original.parts());
            assert_eq!(repeated.resets(), original.resets());
            assert_eq!(repeated.carries(), original.carries());
            assert_eq!(repeated.post().reached_by(), original.post().reached_by());
        }
        assert!(
            *budget.storage >= spent,
            "the repeated native query preserves its consumed prefix"
        );
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        cancel.cancel(filament_exact::CancelCause::Deadline);
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            physical_expansion(&frame, &timed, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(
            *budget.storage, spent,
            "the original query cancellation retains its cause and spent prefix"
        );
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn native_undefined_post_candidate_key_keeps_first_storage_stop_and_cancel() {
        let document = crate::timed_world::document(&["x"], &[("pulse", &[])]);
        let body = format!(
            "{}\n\
            function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
            pre Pulse using v on M::Call::pulse {{ true }}\n\
            post Ratio using v on M::Call::pulse {{ quotient(self.phase) > 0 }}\n\
            probabilistic Q using inf on M under every scheduler on origin {{\n\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let profiles = format!(
            "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
            crate::timed_hand_models::PROFILES
        );
        let world = crate::timed_world::world_with_mode(
            &document,
            &profiles,
            &body,
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let system = world.system();
        let claim = &world.package.graph().probabilistic_model().claims()[0];
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let frame = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
        let finding = {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            timed
                .guarded_expansion_with_budget(
                    &frame.state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    budget.cancel,
                )
                .unwrap()
                .unwrap()
        };
        assert!(
            finding.undefined.is_some(),
            "real undefined post reaches the native contract candidate-key writer"
        );
        assert!(finding.refused.is_none());
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        let error = match physical_expansion(&frame, &timed, &mut budget) {
            Err(error) => error,
            Ok(_) => panic!("candidate-key acquisition must stop at its original spent ceiling"),
        };
        assert!(
            matches!(&error, Error::Limit {
            limit: crate::ProbabilityDocumentLimit::StorageBytes, bound, actual
        } if *bound == spent && *actual > spent),
            "native candidate-key first stop: {error:?}"
        );
        assert_eq!(*budget.storage, spent, "denied key buffer is not retained");
        cancel.cancel(filament_exact::CancelCause::Deadline);
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            physical_expansion(&frame, &timed, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(*budget.storage, spent);
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    #[test]
    fn general_actual_ready_frame_keeps_fraction_order_and_original_physical_clocks() {
        let document = crate::timed_world::document(&["x", "y"], &[("reset", &["x"])]);
        let body = format!(
            "{}\
            pre Reset using v on M::Call::reset {{ true }}\n\
            post ResetX using v on M::Call::reset {{ self.x = 0 ms }}\n\
            time invariant BoundX when {{ true }} {{ self.x <= 2 ms }}\n\
            time invariant BoundY when {{ true }} {{ self.y <= 2 ms }}\n\
            probabilistic Law using inf on M under every scheduler on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE,
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = &world.package.graph().probabilistic_model().claims()[0];
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = crate::Cancel::new();
        let limits = crate::ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let fraction = |n, d| Rational::new(Integer::from(n), Integer::from(d)).unwrap();
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let delayed = timed
            .delay(&initial, &fraction(1_u64, 2_u64))
            .unwrap()
            .unwrap();
        let reset = timed.steps(&delayed).unwrap().remove(0).1;
        let actual = timed
            .delay(&reset, &fraction(1_u64, 4_u64))
            .unwrap()
            .unwrap();
        let caps = [3, 3];
        let frame = Frame::at_point(&timed, &actual, &caps, 1, &mut budget).unwrap();
        assert_eq!(actual.clocks().values(), &[fraction(1, 4), fraction(3, 4)]);
        assert_eq!(frame.live_slots, [0, 1]);
        assert_eq!(frame.corner, [0, 0]);
        assert_eq!(frame.commit, None);
        assert_eq!(
            frame.region.places(),
            [
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 2
                },
            ]
        );
        assert!(frame.region.closure_vertices().contains(&frame.corner));
        assert_ne!(
            frame.physical(&timed, 1, &mut budget).unwrap().clocks(),
            actual.clocks(),
            "the region representative is not the actual reached tuple"
        );
        plans::authenticate_ready(
            &frame,
            &actual,
            &SourceContext::new(&timed, &caps, 1),
            &mut budget,
        )
        .unwrap();
        assert!(
            Frame::initial(&timed, &actual, &caps, &mut budget).is_err(),
            "later actual Ready does not masquerade as an initial zero-clock state"
        );
        let saturated = Frame::at_point(&timed, &actual, &[1, 1], 1, &mut budget).unwrap();
        assert_eq!(
            saturated.region.places(),
            [ClockPlace::Saturated, ClockPlace::Saturated]
        );
        assert_eq!(saturated.corner, [0, 0]);
        assert!(Frame::at_point(&timed, &actual, &[3], 1, &mut budget).is_err());
        assert!(Frame::at_point(&timed, &actual, &caps, 0, &mut budget).is_err());
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_actual_ready_frame_retains_original_spent_prefix_and_cancellation() {
        super::super::source_lock::tests::original_source(
            true,
            false,
            |timed, _, limits, cancel, meter, storage| {
                let mut budget = Budget {
                    limits,
                    cancel,
                    meter,
                    storage,
                };
                let initial = budget.initial_states(timed).unwrap().remove(0);
                let quarter = Rational::new(Integer::from(1_u64), Integer::from(4_u64)).unwrap();
                let actual = timed.delay(&initial, &quarter).unwrap().unwrap();
                let frame = Frame::at_point(timed, &actual, &[2], 1, &mut budget).unwrap();
                assert_eq!(
                    frame.region.places(),
                    [ClockPlace::Open {
                        integer: 0,
                        class: 1
                    }]
                );
                let prefix = *budget.storage;
                assert!(prefix > 0);
                budget.limits.storage_bytes = prefix;
                let error = Frame::at_point(timed, &actual, &[2], 1, &mut budget)
                    .err()
                    .unwrap();
                assert!(
                    matches!(error, Error::Limit { limit: crate::probability_certificate::document::ProbabilityDocumentLimit::StorageBytes, bound, actual }
                    if bound == prefix && actual > prefix)
                );
                assert_eq!(*budget.storage, prefix);
                cancel.cancel(filament_exact::CancelCause::Deadline);
                assert!(matches!(
                    Frame::at_point(timed, &actual, &[2], 1, &mut budget),
                    Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
                ));
                assert_eq!(*budget.storage, prefix);
            },
        );
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_fairness_enabledness_requires_every_original_positive_draw() {
        let world = crate::timed_world::general_workload_waiting_lock_with_branch_delay_world(
            1,
            ">= rational(1,4)",
            "<= rational(3,4)",
        );
        let base = world.system();
        let cancel = filament_exact::Cancel::new();
        let work = filament_exact::WorkScope::new(base.meter_limits());
        let system = base
            .scoped_probability_worker(work.clone(), &cancel)
            .unwrap();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Lower")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let limits = crate::ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = work.meter().with_cancel(cancel.clone());
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let frame = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
        let choices = physical_choices(&frame, &timed, grid.scale, &mut budget).unwrap();
        assert_eq!(choices.len(), 1);
        assert_eq!(choices[0].draws.len(), 2);
        assert!(choices[0]
            .draws
            .iter()
            .all(|draw| !draw.probability.is_zero()));
        let identities =
            enabled_physical_identities(&frame, &timed, grid.scale, &mut budget).unwrap();
        assert_eq!(identities.len(), 1);
        assert_eq!(identities[0].0, choices[0].schedule);
        let later = given::after_integral_delay(
            &frame,
            &timed,
            grid.scale,
            grid.scale,
            &grid.caps,
            &mut budget,
        )
        .unwrap()
        .unwrap();
        let point = later.physical(&timed, grid.scale, &mut budget).unwrap();
        assert_eq!(timed.steps(&point).unwrap().len(), 1);
        assert!(physical_choices(&later, &timed, grid.scale, &mut budget)
            .unwrap()
            .is_empty());
        assert!(
            enabled_physical_identities(&later, &timed, grid.scale, &mut budget)
                .unwrap()
                .is_empty(),
            "one feasible draw cannot replace a complete positive law"
        );
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_reused_race_templates_requalify_each_actual_clock_point() {
        let document = crate::timed_world::document(&["x"], &[("tick", &["phase"])]);
        let body = format!(
            "{}\n\
            pre Tick using v on M::Call::tick {{ self.x = 1 ms }}\n\
            post Ticked using v on M::Call::tick {{ true }}\n\
            time invariant PostFilter when {{ self.phase >= 1 }} {{ self.x <= 0 ms }}\n\
            probabilistic Upper using inf on M under every scheduler on origin \
            {{ long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let base = world.system();
        let cancel = filament_exact::Cancel::new();
        let work = filament_exact::WorkScope::new(base.meter_limits());
        let system = base
            .scoped_probability_worker(work.clone(), &cancel)
            .unwrap();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Upper")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let limits = crate::probability_certificate::document::ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = work.meter().with_cancel(cancel.clone());
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let initial = budget.initial_states(&timed).unwrap().remove(0);
        let mut frame = Frame::initial(&timed, &initial, &[2], &mut budget).unwrap();
        let templates = physical_templates(&frame, &timed, &mut budget).unwrap();
        let expansion = physical_expansion(&frame, &timed, &mut budget).unwrap();
        let before = *budget.storage;
        let borrowed =
            physical_templates_with(&frame, &expansion.steps, &timed, &mut budget, |step, _| {
                Ok(step)
            })
            .unwrap();
        let borrowed_bytes = *budget.storage - before;
        let before = *budget.storage;
        let owned = physical_templates_with(
            &frame,
            &expansion.steps,
            &timed,
            &mut budget,
            |step, budget| budget.step_copy(&timed, step),
        )
        .unwrap();
        assert!(
            *budget.storage - before > borrowed_bytes,
            "borrowing original posts avoids their owned copy requests"
        );
        assert_eq!(borrowed.len(), owned.len());
        for (view, copy) in borrowed.iter().zip(&owned) {
            assert_eq!(view.schedule, copy.schedule);
            assert_eq!(view.identity, copy.identity);
            assert_eq!(view.draws.len(), copy.draws.len());
            for (view, copy) in view.draws.iter().zip(&copy.draws) {
                assert_eq!(view.probability, copy.probability);
                assert_eq!(view.pending, copy.pending);
                assert_eq!(view.posts.len(), copy.posts.len());
                for (view, copy) in view.posts.iter().zip(&copy.posts) {
                    assert!(expansion
                        .steps
                        .iter()
                        .any(|original| std::ptr::eq(*view, original)));
                    assert_forked_posts(
                        std::slice::from_ref(*view),
                        std::slice::from_ref(copy),
                        &timed,
                        &mut budget,
                    );
                }
            }
        }
        let inventory = physical_template_identities(&frame, &timed, &mut budget).unwrap();
        assert_eq!(inventory.len(), 1);
        assert_eq!(inventory[0].0, templates[0].schedule);
        assert!(
            enabled_physical_identities(&frame, &timed, 1, &mut budget)
                .unwrap()
                .is_empty(),
            "Ready inventory retains a racer enabled only after waiting"
        );
        assert_eq!(
            templates.len(),
            1,
            "the original law retains the later-enabled racer"
        );
        assert_eq!(
            templates[0].draws[0].posts.len(),
            4,
            "all original data posts precede physical invariant qualification"
        );
        let mut saw_enabled = false;
        let mut saw_disabled = false;
        let mut enabled_point = None;
        for _ in 0..5 {
            let before = *budget.storage;
            let reused =
                physical_choices_from_templates(&frame, &templates, &timed, 1, &mut budget)
                    .unwrap();
            let reused_bytes = *budget.storage - before;
            let before = *budget.storage;
            let rebuilt = physical_choices(&frame, &timed, 1, &mut budget).unwrap();
            let rebuilt_bytes = *budget.storage - before;
            assert!(
                rebuilt_bytes > reused_bytes,
                "fresh reconstruction includes the original paid law expansion"
            );
            let before = *budget.storage;
            let identities = enabled_physical_identities(&frame, &timed, 1, &mut budget).unwrap();
            assert!(
                *budget.storage - before < rebuilt_bytes,
                "fairness does not copy physical payloads it never consumes"
            );
            assert_eq!(identities.len(), rebuilt.len());
            for ((schedule, operation), choice) in identities.iter().zip(&rebuilt) {
                assert_eq!(schedule, &choice.schedule);
                assert_eq!(operation, &choice.identity.operation);
            }
            assert_eq!(reused.len(), rebuilt.len());
            let point = frame.physical(&timed, 1, &mut budget).unwrap();
            let actual = timed.steps(&point).unwrap();
            let retained_posts = reused
                .iter()
                .flat_map(|choice| &choice.draws)
                .map(|draw| draw.posts.len())
                .sum::<usize>();
            assert_eq!(retained_posts, actual.len());
            if !reused.is_empty() {
                assert_eq!(
                    retained_posts, 1,
                    "the three invariant-breaking post states remain excluded"
                );
                enabled_point = Some(point);
            }
            saw_enabled |= !reused.is_empty();
            saw_disabled |= reused.is_empty();
            for (left, right) in reused.iter().zip(&rebuilt) {
                assert_eq!(left.schedule, right.schedule);
                assert_eq!(left.draws.len(), right.draws.len());
                for (left, right) in left.draws.iter().zip(&right.draws) {
                    assert_eq!(left.probability, right.probability);
                    assert_eq!(left.pending, right.pending);
                    assert_eq!(left.posts.len(), right.posts.len());
                    for (left, right) in left.posts.iter().zip(&right.posts) {
                        assert_eq!(left.transition(), right.transition());
                        assert_eq!(left.resets(), right.resets());
                        assert_eq!(left.carries(), right.carries());
                        assert_eq!(
                            discrete_key(&timed, left.post(), &mut budget).unwrap(),
                            discrete_key(&timed, right.post(), &mut budget).unwrap()
                        );
                    }
                }
            }
            let Some((next, _)) = frame.wait_successor(&timed, 1, &mut budget).unwrap() else {
                break;
            };
            frame = next;
        }
        assert!(
            saw_enabled && saw_disabled,
            "reusing the draw law never reuses earlier clock enabledness"
        );
        let point = enabled_point.expect("an enabled original clock point");
        let prefix = *budget.storage;
        let mut admission =
            ProbabilityKeyAdmission::new(budget.meter, budget.storage, prefix, budget.cancel);
        let error = timed
            .guarded_step_enabled_with_budget(
                &point,
                &templates[0].draws[0].posts[0],
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .unwrap_err();
        assert!(matches!(admission.refusal(error), Error::Limit {
            limit: crate::ProbabilityDocumentLimit::StorageBytes, bound, ..
        } if bound == prefix));
        drop(admission);
        assert_eq!(
            *budget.storage, prefix,
            "clock-copy denial precedes allocation and keeps the original spent prefix"
        );
        cancel.cancel(filament_exact::CancelCause::Deadline);
        let mut admission =
            ProbabilityKeyAdmission::new(budget.meter, budget.storage, prefix, budget.cancel);
        let error = timed
            .guarded_step_enabled_with_budget(
                &point,
                &templates[0].draws[0].posts[0],
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .unwrap_err();
        assert!(matches!(
            admission.refusal(error),
            Error::Cancelled(filament_exact::CancelCause::Deadline)
        ));
    }

    fn original_node_copy_source(
        cancel: &crate::Cancel,
        check: impl FnOnce(&SourceGraph, &SourceContext<'_, '_, '_>, &mut Budget<'_>),
    ) {
        let world = crate::timed_world::general_original_share_world(
            true,
            ">= rational(1,10)",
            "<= rational(1,4)",
        );
        let base = world.system();
        let work = filament_exact::WorkScope::new(base.meter_limits());
        let system = base
            .scoped_probability_worker(work.clone(), cancel)
            .unwrap();
        let original = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Lower")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &original.subject).unwrap();
        let limits = crate::ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = work.meter().with_cancel(cancel.clone());
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
        let graph = enumerate_every(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
        check(
            &graph,
            &SourceContext::new(&timed, &grid.caps, grid.scale),
            &mut budget,
        );
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_template_buffer_growth_preserves_spent_prefix_and_full_requested_capacity() {
        let cancel = crate::Cancel::new();
        original_node_copy_source(&cancel, |_, _, budget| {
            let mut values = budget.vector(2).unwrap();
            values.extend([11_u64, 17]);
            let original = values.as_ptr();
            let prefix = *budget.storage;
            let additional = values.capacity() - values.len() + 1;
            let target = values
                .capacity()
                .checked_mul(2)
                .unwrap()
                .max(values.len() + additional);
            let requested = u64::try_from(target * std::mem::size_of::<u64>()).unwrap();
            budget.limits.storage_bytes = prefix + requested - 1;
            let error = budget.reserve_vector(&mut values, additional).unwrap_err();
            assert!(matches!(error, Error::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes,
                bound,
                ..
            } if bound == prefix + requested - 1));
            assert_eq!(values, [11, 17]);
            assert_eq!(values.as_ptr(), original);
            assert_eq!(*budget.storage, prefix);
            budget.limits.storage_bytes = prefix + requested;
            budget.reserve_vector(&mut values, additional).unwrap();
            values.push(23);
            assert_eq!(values, [11, 17, 23]);
            assert_eq!(
                *budget.storage,
                prefix + requested,
                "the full requested replacement is paid without refunding the old buffer"
            );
            cancel.cancel(crate::CancelCause::Deadline);
            budget.limits.storage_bytes = *budget.storage;
            let error = budget.reserve_vector(&mut values, 0).unwrap_err();
            assert!(matches!(
                error,
                Error::Cancelled(crate::CancelCause::Deadline)
            ));
            assert_eq!(values, [11, 17, 23]);
            assert_eq!(*budget.storage, prefix + requested);
        });
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33")]
    #[test]
    fn general_source_clock_cache_preserves_distinct_and_known_whole_keys() {
        let cancel = crate::Cancel::new();
        original_node_copy_source(&cancel, |graph, source, budget| {
            assert!(!source.caps.is_empty());
            assert!(source.clock_identities.get().is_none());
            assert!(
                graph.nodes.len() > 2,
                "distinct original controls and frames"
            );
            for (key, node) in graph.nodes.iter().take(8) {
                let cached = node.frame.key(source, node, budget).unwrap();
                assert_eq!(&cached, key);
                let fresh = SourceContext::new(source.timed, source.caps, source.scale);
                assert_eq!(node.frame.key(&fresh, node, budget).unwrap(), cached);
                assert_eq!(node.frame.key(source, node, budget).unwrap(), cached);
                assert!(
                    graph.nodes.contains_key(&cached),
                    "known whole-key membership"
                );
            }
            let (key, node) = graph.nodes.first_key_value().unwrap();
            let before = *budget.storage;
            assert_eq!(&node.frame.key(source, node, budget).unwrap(), key);
            let warm_bytes = *budget.storage - before;
            let before = *budget.storage;
            let fresh = SourceContext::new(source.timed, source.caps, source.scale);
            assert_eq!(&node.frame.key(&fresh, node, budget).unwrap(), key);
            assert!(
                *budget.storage - before > warm_bytes,
                "fresh metadata reconstruction is a separate original request"
            );
            let original_bound = budget.limits.storage_bytes;
            budget.limits.storage_bytes = *budget.storage + warm_bytes;
            assert_eq!(&node.frame.key(source, node, budget).unwrap(), key);
            budget.limits.storage_bytes = *budget.storage + warm_bytes;
            let fresh = SourceContext::new(source.timed, source.caps, source.scale);
            assert!(matches!(
                node.frame.key(&fresh, node, budget),
                Err(Error::Limit {
                    limit: crate::ProbabilityDocumentLimit::StorageBytes,
                    ..
                })
            ));
            budget.limits.storage_bytes = original_bound;
            let identities = source
                .identities(budget, |_, budget| budget.work(1))
                .unwrap();
            let pointer = identities.as_ptr();
            let prefix = *budget.storage;
            budget.limits.storage_bytes = prefix;
            assert_eq!(
                source
                    .identities(budget, |_, budget| budget.work(1))
                    .unwrap()
                    .as_ptr(),
                pointer
            );
            assert_eq!(
                *budget.storage, prefix,
                "a warm metadata borrow has no new allocation"
            );
        });
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_source_clock_cache_retains_spent_storage_work_and_precancel() {
        use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind};
        for case in 0..4 {
            let cancel = crate::Cancel::new();
            original_node_copy_source(&cancel, |_, source, budget| {
                budget.retain(17).unwrap();
                let prefix = *budget.storage;
                assert!(prefix > 17);
                if case == 0 {
                    budget.limits.storage_bytes = prefix;
                }
                if case == 3 {
                    let descriptors = std::alloc::Layout::array::<Vec<u8>>(source.caps.len())
                        .unwrap()
                        .size();
                    budget.limits.storage_bytes = prefix + u64::try_from(descriptors).unwrap();
                }
                if case == 1 {
                    let remaining = budget.limits.accounting.work_units
                        - budget.meter.consumed(LimitKind::WorkUnits);
                    budget
                        .meter
                        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
                        .unwrap();
                }
                if case == 2 {
                    cancel.cancel(CancelCause::Deadline);
                }
                let bound = budget.limits.storage_bytes;
                let error = source
                    .identities(budget, |_, budget| budget.work(1))
                    .unwrap_err();
                match (case, error) {
                    (
                        0 | 3,
                        Error::Limit {
                            limit: crate::ProbabilityDocumentLimit::StorageBytes,
                            bound: actual_bound,
                            ..
                        },
                    ) => assert_eq!(actual_bound, bound),
                    (1, Error::Accounting(record)) => {
                        assert_eq!(record.limit_kind, LimitKind::WorkUnits)
                    }
                    (2, Error::Cancelled(CancelCause::Deadline)) => (),
                    (_, error) => panic!("the original metadata refusal survives: {error:?}"),
                }
                assert!(source.clock_identities.get().is_none());
                if case == 3 {
                    assert_eq!(
                        *budget.storage, bound,
                        "the outer descriptors were paid; identity encoding then refused"
                    );
                    assert!(*budget.storage > prefix);
                } else {
                    assert_eq!(
                        *budget.storage, prefix,
                        "denial precedes the cache allocation"
                    );
                }
            });
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_source_clock_cache_stops_a_slot_visit_before_the_next_identity() {
        let world = crate::timed_world::world(
            &crate::timed_world::document(&["x", "y"], &[("pulse", &[])]),
            crate::timed_hand_models::PROFILES,
            &format!(
                "{}\n\
                pre Pulse using v on M::Call::pulse {{ false }}\n\
                probabilistic Q using inf on M under every scheduler on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
                crate::timed_world::DENSE
            ),
        );
        let base = world.system();
        let work = filament_exact::WorkScope::new(base.meter_limits());
        let cancel = crate::Cancel::new();
        let system = base
            .scoped_probability_worker(work.clone(), &cancel)
            .unwrap();
        let original = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &original.subject).unwrap();
        let limits = crate::ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = work.meter().with_cancel(cancel.clone());
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
        assert_eq!(grid.caps.len(), 2, "two actual timed places");
        {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            timed
                .clock_place_identity_bytes_with_budget(
                    0,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    &cancel,
                )
                .unwrap();
        }
        let before = *budget.storage;
        {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            timed
                .clock_place_identity_bytes_with_budget(
                    0,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    &cancel,
                )
                .unwrap();
        }
        let first_identity = *budget.storage - before;
        assert!(first_identity > 0);
        let descriptors = std::alloc::Layout::array::<Vec<u8>>(grid.caps.len())
            .unwrap()
            .size();
        let prefix = *budget.storage;
        budget.limits.storage_bytes = prefix + first_identity + u64::try_from(descriptors).unwrap();
        let source = SourceContext::new(&timed, &grid.caps, grid.scale);
        let mut visited = Vec::new();
        let error = source
            .identities(&mut budget, |slot, _| {
                visited.push(slot);
                Err(Error::MalformedMember("clock-cache-slot-visit"))
            })
            .unwrap_err();
        assert!(
            matches!(error, Error::MalformedMember("clock-cache-slot-visit")),
            "the earlier visit wins before a second native identity request can exhaust storage"
        );
        assert_eq!(visited, vec![0]);
        assert!(source.clock_identities.get().is_none());
        assert!(*budget.storage > prefix && *budget.storage <= budget.limits.storage_bytes);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_source_clock_cache_keeps_late_cancel_uninstalled_without_refund() {
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        use std::sync::{Arc, OnceLock, Weak};
        let armed = Arc::new(AtomicBool::new(false));
        let polls = Arc::new(AtomicUsize::new(0));
        let stop_at = Arc::new(AtomicUsize::new(usize::MAX));
        let token = Arc::new(OnceLock::<Weak<crate::Cancel>>::new());
        let cancel = Arc::new(crate::Cancel::observing({
            let armed = armed.clone();
            let polls = polls.clone();
            let stop_at = stop_at.clone();
            let token = token.clone();
            move || {
                if armed.load(Ordering::SeqCst)
                    && polls.fetch_add(1, Ordering::SeqCst) == stop_at.load(Ordering::SeqCst)
                {
                    token
                        .get()
                        .unwrap()
                        .upgrade()
                        .unwrap()
                        .cancel(filament_exact::CancelCause::Deadline);
                }
            }
        }));
        token.set(Arc::downgrade(&cancel)).unwrap();
        original_node_copy_source(&cancel, |_, source, budget| {
            let prefix = *budget.storage;
            armed.store(true, Ordering::SeqCst);
            source
                .identities(budget, |_, budget| budget.work(1))
                .unwrap();
            armed.store(false, Ordering::SeqCst);
            let total_polls = polls.swap(0, Ordering::SeqCst);
            assert!(total_polls > 2 && *budget.storage > prefix);
            let fresh = SourceContext::new(source.timed, source.caps, source.scale);
            let prefix = *budget.storage;
            stop_at.store(total_polls - 1, Ordering::SeqCst);
            armed.store(true, Ordering::SeqCst);
            assert!(matches!(
                fresh.identities(budget, |_, budget| budget.work(1)),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
            ));
            armed.store(false, Ordering::SeqCst);
            assert!(fresh.clock_identities.get().is_none());
            assert!(
                *budget.storage > prefix,
                "earlier admitted requests stay consumed"
            );
        });
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_source_clock_cache_does_not_precede_a_refused_model_key() {
        let cancel = crate::Cancel::new();
        original_node_copy_source(&cancel, |graph, source, budget| {
            let node = graph.nodes.values().next().unwrap();
            let mut frame = node.frame.fork(source.timed, budget).unwrap();
            let mut state = frame.state.state().clone();
            let objects = state.populations.values_mut().next().unwrap();
            let object = std::sync::Arc::make_mut(objects)
                .values_mut()
                .next()
                .unwrap();
            let field = std::sync::Arc::make_mut(object)
                .fields
                .values_mut()
                .next()
                .unwrap();
            *field = filament_exact::Value::UnavailableSequenceOccurrence;
            frame.state = source.timed.system().pre_state(
                state,
                fsl_semantics::model::observation::SelectedAnchor {
                    kind: fsl_semantics::model::observation::AnchorKind::Initialization,
                    name: "unencodable-key-copy-control".to_owned(),
                },
            );
            let expected = discrete_key(source.timed, &frame.state, budget).unwrap_err();
            assert!(matches!(
                expected,
                Error::KeyEncoding(_) | Error::Unsupported
            ));
            let error = frame.key(source, node, budget).unwrap_err();
            assert_eq!(
                std::mem::discriminant(&error),
                std::mem::discriminant(&expected)
            );
            assert!(
                source.clock_identities.get().is_none(),
                "the original model-key failure occurs before metadata construction"
            );
        });
    }

    fn assert_forked_posts(
        source: &[GuardedStep],
        copied: &[GuardedStep],
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_>,
    ) {
        assert_eq!(copied.len(), source.len());
        for (source, copied) in source.iter().zip(copied) {
            assert_eq!(copied.transition(), source.transition());
            assert_eq!(copied.receiver(), source.receiver());
            assert_eq!(copied.operation(), source.operation());
            assert_eq!(copied.parts(), source.parts());
            assert_eq!(copied.resets(), source.resets());
            assert_eq!(copied.carries(), source.carries());
            assert_eq!(copied.guards(), source.guards());
            assert_eq!(copied.task_releases(), source.task_releases());
            assert_eq!(copied.post().anchor(), source.post().anchor());
            assert_eq!(copied.post().reached_by(), source.post().reached_by());
            assert_eq!(
                discrete_key(timed, copied.post(), budget).unwrap(),
                discrete_key(timed, source.post(), budget).unwrap()
            );
        }
    }

    fn assert_forked_node(
        source: &SourceNode,
        copied: &SourceNode,
        context: &SourceContext<'_, '_, '_>,
        budget: &mut Budget<'_>,
    ) {
        assert_eq!(copied.control, source.control);
        assert_eq!(copied.binding, source.binding);
        assert_eq!(copied.activation, source.activation);
        assert_eq!(copied.pending, source.pending);
        assert_eq!(copied.tail, source.tail);
        assert_eq!(copied.frame.live_slots, source.frame.live_slots);
        assert_eq!(copied.frame.region, source.frame.region);
        assert_eq!(copied.frame.corner, source.frame.corner);
        assert_eq!(copied.frame.commit, source.frame.commit);
        assert_eq!(copied.frame.state.anchor(), source.frame.state.anchor());
        assert_eq!(
            copied.frame.state.reached_by(),
            source.frame.state.reached_by()
        );
        assert_eq!(
            copied.frame.key(context, copied, budget).unwrap(),
            source.frame.key(context, source, budget).unwrap()
        );
        assert_eq!(copied.actions.len(), source.actions.len());
        for (source, copied) in source.actions.iter().zip(&copied.actions) {
            assert_eq!(copied.choice, source.choice);
            assert_eq!(copied.successors, source.successors);
            assert_eq!(copied.elapsed, source.elapsed);
            assert_eq!(copied.taken, source.taken);
            assert_eq!(copied.observed, source.observed);
        }
        match (&source.payload, &copied.payload) {
            (Payload::None, Payload::None) => {}
            (Payload::Fire(source), Payload::Fire(copied)) => {
                assert_eq!(copied.len(), source.len());
                for (source, copied) in source.iter().zip(copied) {
                    assert_eq!(copied.schedule, source.schedule);
                    assert_eq!(copied.identity, source.identity);
                    assert_eq!(copied.draws.len(), source.draws.len());
                    for (source, copied) in source.draws.iter().zip(&copied.draws) {
                        assert_eq!(copied.probability, source.probability);
                        assert_eq!(copied.pending, source.pending);
                        assert_forked_posts(&source.posts, &copied.posts, context.timed, budget);
                    }
                }
            }
            (
                Payload::Operation {
                    continuation: source,
                    posts: source_posts,
                },
                Payload::Operation {
                    continuation: copied,
                    posts: copied_posts,
                },
            ) => {
                assert_eq!(copied, source);
                assert_forked_posts(source_posts, copied_posts, context.timed, budget);
            }
            _ => panic!("copy changed the original expansion payload variant"),
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_source_control_fork_retains_all_stages_and_the_original_key() {
        let cancel = crate::Cancel::new();
        original_node_copy_source(&cancel, |graph, context, budget| {
            let mut seen = [false; 7];
            for node in graph.nodes.values() {
                let stage = match &node.control {
                    GeneralLongRunControl::Ready { .. } => 0,
                    GeneralLongRunControl::Free { .. } => 1,
                    GeneralLongRunControl::Given { .. } => 2,
                    GeneralLongRunControl::Fire { .. } => 3,
                    GeneralLongRunControl::Wait { .. } => 4,
                    GeneralLongRunControl::Tied { .. } => 5,
                    GeneralLongRunControl::Operation { .. } => 6,
                };
                if seen[stage] {
                    continue;
                }
                let copied = node.fork_controls(context.timed, budget).unwrap();
                assert_eq!(copied.control, node.control);
                assert_eq!(copied.binding, node.binding);
                assert_eq!(copied.activation, node.activation);
                assert_eq!(copied.pending, node.pending);
                assert_eq!(copied.tail, node.tail);
                assert!(matches!(copied.payload, Payload::None));
                assert!(copied.actions.is_empty());
                assert_eq!(copied.frame.state.anchor(), node.frame.state.anchor());
                assert_eq!(
                    copied.frame.state.reached_by(),
                    node.frame.state.reached_by()
                );
                assert_eq!(
                    copied.frame.key(context, &copied, budget).unwrap(),
                    node.frame.key(context, node, budget).unwrap(),
                );
                seen[stage] = true;
            }
            assert!(seen.into_iter().all(|present| present));
            assert!(graph.nodes.values().any(|node| matches!(
                &node.payload, Payload::Operation { posts, .. } if !posts.is_empty()
            ) && node.binding.is_some()
                && node.activation.is_some()
                && node.pending.is_some()));
        });
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_source_control_fork_funds_fields_after_the_original_frame_and_first_deadline() {
        use filament_exact::CancelCause;
        let cancel = crate::Cancel::new();
        original_node_copy_source(&cancel, |graph, context, budget| {
            let node = graph
                .nodes
                .values()
                .find(|node| {
                    matches!(
                        &node.payload, Payload::Operation { posts, .. } if !posts.is_empty()
                    ) && node.binding.is_some()
                        && node.activation.is_some()
                        && node.pending.is_some()
                })
                .unwrap();
            let prefix = *budget.storage;
            let frame = node.frame.fork(context.timed, budget).unwrap();
            let frame_bytes = *budget.storage - prefix;
            assert!(frame_bytes > 0);
            drop(frame);
            let spent = *budget.storage;
            let bound = spent + frame_bytes;
            budget.limits.storage_bytes = bound;
            assert!(
                matches!(node.fork_controls(context.timed, budget), Err(Error::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes, bound: actual_bound, actual,
            }) if actual_bound == bound && actual > bound)
            );
            assert_eq!(
                *budget.storage, bound,
                "the original frame fits before control retention stops"
            );
            assert!(!node.pending.as_ref().unwrap().is_empty());
            assert!(matches!(&node.payload, Payload::Operation { posts, .. } if !posts.is_empty()));
            budget.cancel.cancel(CancelCause::Deadline);
            budget.cancel.cancel(CancelCause::Requested);
            assert!(matches!(
                node.fork_controls(context.timed, budget),
                Err(Error::Cancelled(CancelCause::Deadline))
            ));
            assert_eq!(*budget.storage, bound);
        });
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_source_node_fork_preserves_controls_payloads_and_complete_history() {
        let cancel = crate::Cancel::new();
        original_node_copy_source(&cancel, |graph, context, budget| {
            let mut seen = [false; 7];
            for node in graph.nodes.values() {
                let stage = match &node.control {
                    GeneralLongRunControl::Ready { .. } => 0,
                    GeneralLongRunControl::Free { .. } => 1,
                    GeneralLongRunControl::Given { .. } => 2,
                    GeneralLongRunControl::Fire { .. } => 3,
                    GeneralLongRunControl::Wait { .. } => 4,
                    GeneralLongRunControl::Tied { .. } => 5,
                    GeneralLongRunControl::Operation { .. } => 6,
                };
                if !seen[stage] {
                    let copied = node.fork(context.timed, budget).unwrap();
                    assert_forked_node(node, &copied, context, budget);
                    seen[stage] = true;
                }
            }
            assert!(
                seen.into_iter().all(|present| present),
                "all seven real control shapes are reached"
            );
            let fire = graph.nodes.values().find(|node| matches!(&node.payload,
                Payload::Fire(choices) if !choices.is_empty() && choices.iter().any(|choice|
                    !choice.identity.arguments.is_empty() && choice.draws.iter().any(|draw| !draw.posts.is_empty())))).unwrap();
            assert_forked_node(
                fire,
                &fire.fork(context.timed, budget).unwrap(),
                context,
                budget,
            );
            let operation = graph
                .nodes
                .values()
                .find(|node| {
                    matches!(&node.payload,
                Payload::Operation { continuation: Some((_, remaining)), posts }
                    if !remaining.is_empty() && !posts.is_empty())
                })
                .unwrap();
            assert!(
                operation.binding.is_some()
                    && operation.activation.is_some()
                    && operation.pending.is_some()
            );
            assert_forked_node(
                operation,
                &operation.fork(context.timed, budget).unwrap(),
                context,
                budget,
            );
        });
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_source_node_fork_keeps_original_spent_prefix_denial_and_late_cancel() {
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        use std::sync::{Arc, OnceLock, Weak};
        let armed = Arc::new(AtomicBool::new(false));
        let polls = Arc::new(AtomicUsize::new(0));
        let stop_at = Arc::new(AtomicUsize::new(usize::MAX));
        let token = Arc::new(OnceLock::<Weak<crate::Cancel>>::new());
        let cancel = Arc::new(crate::Cancel::observing({
            let armed = armed.clone();
            let polls = polls.clone();
            let stop_at = stop_at.clone();
            let token = token.clone();
            move || {
                if armed.load(Ordering::SeqCst)
                    && polls.fetch_add(1, Ordering::SeqCst) == stop_at.load(Ordering::SeqCst)
                {
                    token
                        .get()
                        .unwrap()
                        .upgrade()
                        .unwrap()
                        .cancel(filament_exact::CancelCause::Deadline);
                }
            }
        }));
        token.set(Arc::downgrade(&cancel)).unwrap();
        original_node_copy_source(&cancel, |graph, context, budget| {
            let node = graph
                .nodes
                .values()
                .find(|node| {
                    matches!(&node.payload,
                Payload::Operation { continuation: Some((_, remaining)), posts }
                    if !remaining.is_empty() && !posts.is_empty())
                })
                .unwrap();
            budget.work(7).unwrap();
            let original_ceiling = budget.limits.storage_bytes;
            let prefix = *budget.storage;
            assert!(prefix > 0);
            armed.store(true, Ordering::SeqCst);
            let copied = node.fork(context.timed, budget).unwrap();
            armed.store(false, Ordering::SeqCst);
            let copy_polls = polls.load(Ordering::SeqCst);
            let copy_bytes = *budget.storage - prefix;
            assert!(copy_polls > 1 && copy_bytes > 0);
            assert_forked_node(node, &copied, context, budget);
            let spent = *budget.storage;
            budget.limits.storage_bytes = spent + copy_bytes - 1;
            assert!(matches!(node.fork(context.timed, budget),
                Err(Error::Limit { limit: crate::ProbabilityDocumentLimit::StorageBytes, bound, actual })
                    if bound == spent + copy_bytes - 1 && actual == spent + copy_bytes));
            assert!(*budget.storage >= spent && *budget.storage < spent + copy_bytes);
            let exact_ceiling = *budget.storage + copy_bytes;
            assert!(exact_ceiling <= original_ceiling);
            budget.limits.storage_bytes = exact_ceiling;
            node.fork(context.timed, budget).unwrap();
            assert_eq!(*budget.storage, exact_ceiling);
            let spent = *budget.storage;
            budget.limits.storage_bytes = spent;
            assert!(matches!(
                node.fork(context.timed, budget),
                Err(Error::Limit {
                    limit: crate::ProbabilityDocumentLimit::StorageBytes,
                    ..
                })
            ));
            assert_eq!(
                *budget.storage, spent,
                "first denial precedes every owned copy allocation"
            );
            budget.limits.storage_bytes = original_ceiling;
            polls.store(0, Ordering::SeqCst);
            stop_at.store(copy_polls / 2, Ordering::SeqCst);
            armed.store(true, Ordering::SeqCst);
            assert!(matches!(
                node.fork(context.timed, budget),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
            ));
            assert!(
                *budget.storage > spent,
                "late cancellation keeps already-paid fields"
            );
            let spent = *budget.storage;
            budget.limits.storage_bytes = spent;
            cancel.cancel(filament_exact::CancelCause::Requested);
            assert!(matches!(
                node.fork(context.timed, budget),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
            ));
            assert_eq!(
                *budget.storage, spent,
                "the first cancellation precedes further copies and the ceiling"
            );
            assert_eq!(node.control, copied.control);
            assert_eq!(node.pending, copied.pending);
        });
    }

    fn original_action_copy_source(
        cancel: &crate::Cancel,
        check: impl FnOnce(&TimedSystem<'_, '_>, SourceAction, &mut Budget<'_>),
    ) {
        let world =
            crate::timed_world::general_waiting_lock_world(">= rational(3,4)", "<= rational(3,4)");
        let system = world.system();
        let original = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Lower")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &original.subject).unwrap();
        let limits = crate::ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = limits.accounting_meter(cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
        let graph = enumerate_every(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
        let action = graph
            .nodes
            .into_values()
            .flat_map(|node| node.actions)
            .find(|action| action.observed && action.taken.is_some())
            .unwrap();
        assert!(matches!(action.choice, ProductAction::PostState(_)));
        check(&timed, action, &mut budget);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_source_action_fork_preserves_owned_fields_and_original_spent_prefix() {
        let cancel = crate::Cancel::new();
        original_action_copy_source(&cancel, |timed, action, budget| {
            let schedule = action.taken.as_ref().unwrap();
            let key = &action.successors[0].0;
            let choices = [
                ProductAction::Identity(schedule.clone()),
                ProductAction::PostState(key.clone()),
                ProductAction::Reset,
                ProductAction::TerminalStutter,
                ProductAction::UnitDelay,
                ProductAction::EnterIdleDelay,
                ProductAction::EnterIdleTail,
                ProductAction::IdleDelay,
                ProductAction::IdleObserve,
                ProductAction::WorkloadResolve {
                    schedule: schedule.clone(),
                    delay: 7,
                },
                ProductAction::FreeDelays(vec![crate::FreeDelayActionRow {
                    given: vec![(schedule.clone(), 3)],
                    free: vec![(schedule.clone(), crate::FreeDelay::Tick(5))],
                }]),
                ProductAction::FreeDelays(vec![crate::FreeDelayActionRow {
                    given: vec![(schedule.clone(), 3)],
                    free: vec![(
                        schedule.clone(),
                        crate::FreeDelay::Class(crate::ClassDelta { steps: 2, rank: 1 }),
                    )],
                }]),
            ];
            for choice in choices {
                let source = SourceAction {
                    choice,
                    successors: action.successors.clone(),
                    elapsed: action.elapsed.clone(),
                    taken: action.taken.clone(),
                    observed: action.observed,
                };
                let copied = source.fork(timed, budget).unwrap();
                assert_eq!(copied.choice, source.choice);
                assert_eq!(copied.successors, source.successors);
                assert_eq!(copied.elapsed, source.elapsed);
                assert_eq!(copied.taken, source.taken);
                assert_eq!(copied.observed, source.observed);
            }
            budget.work(7).unwrap();
            let prefix = *budget.storage;
            assert!(prefix > 0);
            let original_ceiling = budget.limits.storage_bytes;
            let copied = action.fork(timed, budget).unwrap();
            let copy_bytes = *budget.storage - prefix;
            assert!(copy_bytes > 0);
            let spent = *budget.storage;
            budget.limits.storage_bytes = spent + copy_bytes - 1;
            assert!(
                matches!(action.fork(timed, budget),
                Err(Error::Limit { limit: crate::ProbabilityDocumentLimit::StorageBytes, bound, actual })
                    if bound == spent + copy_bytes - 1 && actual == spent + copy_bytes),
                "the final native request uses the already consumed original prefix"
            );
            assert!(*budget.storage >= spent && *budget.storage < spent + copy_bytes);
            assert_eq!(action.successors, copied.successors);
            assert_eq!(action.taken, copied.taken);
            let exact_ceiling = *budget.storage + copy_bytes;
            assert!(exact_ceiling <= original_ceiling);
            budget.limits.storage_bytes = exact_ceiling;
            action.fork(timed, budget).unwrap();
            assert_eq!(*budget.storage, exact_ceiling);
            let spent = *budget.storage;
            cancel.cancel(filament_exact::CancelCause::Requested);
            assert!(matches!(
                action.fork(timed, budget),
                Err(Error::Cancelled(filament_exact::CancelCause::Requested))
            ));
            assert_eq!(
                *budget.storage, spent,
                "pre-cancel precedes the storage ceiling"
            );
        });
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn general_source_action_fork_keeps_first_denial_and_late_cancel() {
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        use std::sync::{Arc, OnceLock};
        let armed = Arc::new(AtomicBool::new(false));
        let polls = Arc::new(AtomicUsize::new(0));
        let token = Arc::new(OnceLock::<std::sync::Weak<crate::Cancel>>::new());
        let cancel = Arc::new(crate::Cancel::observing({
            let armed = armed.clone();
            let polls = polls.clone();
            let token = token.clone();
            move || {
                if armed.load(Ordering::SeqCst) && polls.fetch_add(1, Ordering::SeqCst) == 11 {
                    token
                        .get()
                        .unwrap()
                        .upgrade()
                        .unwrap()
                        .cancel(filament_exact::CancelCause::Deadline);
                }
            }
        }));
        token.set(Arc::downgrade(&cancel)).unwrap();
        original_action_copy_source(&cancel, |timed, action, budget| {
            let original_ceiling = budget.limits.storage_bytes;
            let spent = *budget.storage;
            budget.limits.storage_bytes = spent;
            armed.store(true, Ordering::SeqCst);
            assert!(
                matches!(
                    action.fork(timed, budget),
                    Err(Error::Limit {
                        limit: crate::ProbabilityDocumentLimit::StorageBytes,
                        ..
                    })
                ),
                "the first byte request fails before the later Schedule parser"
            );
            assert_eq!(*budget.storage, spent);
            assert!(polls.load(Ordering::SeqCst) < 12);
            assert_eq!(
                cancel.cause(),
                None,
                "denial stops before the later callback"
            );
            armed.store(false, Ordering::SeqCst);
            polls.store(0, Ordering::SeqCst);
            budget.limits.storage_bytes = original_ceiling;
            armed.store(true, Ordering::SeqCst);
            assert!(matches!(
                action.fork(timed, budget),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
            ));
            assert!(
                *budget.storage > spent,
                "late cancellation retains prior paid stages"
            );
            let after_cancel = *budget.storage;
            cancel.cancel(filament_exact::CancelCause::Requested);
            assert!(matches!(
                action.fork(timed, budget),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
            ));
            assert_eq!(
                *budget.storage, after_cancel,
                "the first cause prevents every subsequent field copy"
            );
        });
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33")]
    #[test]
    fn general_frame_fork_retains_original_spent_prefix_and_denial_cause() {
        super::super::source_lock::tests::original_source(
            false,
            false,
            |timed, _original, limits, cancel, meter, storage| {
                let mut budget = Budget {
                    limits,
                    cancel,
                    meter,
                    storage,
                };
                let initial = budget
                    .initial_states(timed)
                    .unwrap()
                    .into_iter()
                    .next()
                    .unwrap();
                let frame = Frame::initial(timed, &initial, &[2], &mut budget)
                    .unwrap()
                    .begin_plan(timed, &[2], 1, &mut budget)
                    .unwrap();
                budget.work(7).unwrap();
                let prefix = *budget.storage;
                assert!(prefix > 0);
                let copied = frame.fork(timed, &mut budget).unwrap();
                let copy_bytes = *budget.storage - prefix;
                assert_eq!(copied.live_slots, frame.live_slots);
                assert_eq!(copied.region, frame.region);
                assert_eq!(copied.corner, frame.corner);
                assert_eq!(copied.commit, frame.commit);
                let copied_key = {
                    let mut admission = ProbabilityKeyAdmission::new(
                        budget.meter,
                        budget.storage,
                        budget.limits.storage_bytes,
                        cancel,
                    );
                    timed
                        .system()
                        .state_key_bytes_with_budget(
                            &copied.state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &mut admission,
                            cancel,
                        )
                        .map_err(|error| admission.refusal(error))
                        .unwrap()
                };
                let original_key = {
                    let mut admission = ProbabilityKeyAdmission::new(
                        budget.meter,
                        budget.storage,
                        budget.limits.storage_bytes,
                        cancel,
                    );
                    timed
                        .system()
                        .state_key_bytes_with_budget(
                            &frame.state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &mut admission,
                            cancel,
                        )
                        .map_err(|error| admission.refusal(error))
                        .unwrap()
                };
                assert_eq!(copied_key, original_key);
                let spent = *budget.storage;
                let final_corner_bytes =
                    u64::try_from(frame.corner.len() * std::mem::size_of::<u64>()).unwrap();
                assert!(copy_bytes >= final_corner_bytes && final_corner_bytes > 0);
                budget.limits.storage_bytes = spent + copy_bytes - 1;
                let error = frame.fork(timed, &mut budget).err().unwrap();
                assert!(
                    matches!(error,
                    Error::Limit { limit: crate::probability_certificate::document::ProbabilityDocumentLimit::StorageBytes, bound, actual }
                        if bound == spent + copy_bytes - 1 && actual == spent + copy_bytes),
                    "the repeated copy uses the original consumed prefix and exact native denial"
                );
                assert_eq!(*budget.storage, spent + copy_bytes - final_corner_bytes,
                    "the final corner allocation is denied before growth, retaining prior paid stages");
                // Continue from the consumed denied prefix; never rewind the
                // original storage or scalar meter to arrange an exact fit.
                let exact_ceiling = *budget.storage + copy_bytes;
                assert!(exact_ceiling <= limits.storage_bytes);
                budget.limits.storage_bytes = exact_ceiling;
                frame.fork(timed, &mut budget).unwrap();
                assert_eq!(*budget.storage, exact_ceiling);
                let denied_prefix = *budget.storage;
                cancel.cancel(filament_exact::CancelCause::Deadline);
                let error = frame.fork(timed, &mut budget).err().unwrap();
                assert!(matches!(
                    error,
                    Error::Cancelled(filament_exact::CancelCause::Deadline)
                ));
                assert_eq!(
                    *budget.storage, denied_prefix,
                    "an earlier original cancellation is not replaced by the storage ceiling"
                );
            },
        );
    }

    #[trace(
        "FR-921-AC-33",
        "FR-196-AC-30",
        "FR-924-AC-10",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18",
        "FSpec-FR-725-AC-19"
    )]
    #[test]
    fn general_every_free_source_graph_rereads_clock_p_on_noop_and_qualified_idle_observations() {
        let document = crate::timed_world::document(&["x"], &[("read", &[])]);
        let body = format!(
            "{}\
            pre ReadReady using v on M::Call::read {{ self.x > 0 ms }}\n\
            post ReadSame using v on M::Call::read {{ true }}\n\
            probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1, 2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Upper")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        assert_eq!(timed.places().len(), 1);
        let cancel = filament_exact::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.states = 2048;
        limits.edges = 16384;
        limits.storage_bytes = 256_000_000;
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let graph = enumerate_every_free(&timed, claim, 1, &[2], &mut budget).unwrap();
        assert_eq!(graph.roots.len(), 1);
        let indexed = graph
            .ready_plans
            .values()
            .flatten()
            .collect::<BTreeSet<_>>();
        assert!(
            indexed.iter().copied().eq(graph.law_cells.keys()),
            "the immutable Ready inventory retains every authenticated Fire law exactly once"
        );
        for (ready, fires) in &graph.ready_plans {
            for fire in fires {
                let GeneralLongRunControl::Fire {
                    ready: original,
                    given,
                    tie,
                    ..
                } = &graph.nodes[fire].control
                else {
                    panic!("authenticated Fire")
                };
                assert_eq!(original, ready);
                assert!(given.is_empty() && !tie.is_empty());
            }
        }
        let mut noop_changes = 0;
        let mut idle_changes = 0;
        let mut held_wait = false;
        let mut idle_starts = 0;
        let mut idle_waits = 0;
        for (key, node) in &graph.nodes {
            if matches!(node.control, GeneralLongRunControl::Operation { .. }) {
                assert!(node.pending.is_some());
            }
            if matches!(node.control, GeneralLongRunControl::Free { .. })
                && node.tail == DigitalTail::Running
            {
                assert!(node.actions.iter().any(|action| action.choice == ProductAction::EnterIdleTail),
                    "quiescent free waits retain their lawful idle continuation without inventing a position");
            }
            for action in &node.actions {
                if matches!(
                    action.choice,
                    ProductAction::UnitDelay | ProductAction::IdleDelay
                ) {
                    assert!(action.elapsed > Rational::from_integer(Integer::from(0_u64)));
                    assert_eq!(
                        action.choice == ProductAction::UnitDelay,
                        node.tail == DigitalTail::Running
                    );
                }
                if matches!(node.control, GeneralLongRunControl::Ready { .. })
                    && node.tail == DigitalTail::IdleReady
                {
                    assert!(matches!(action.choice, ProductAction::PostState(_)));
                    assert!(action.elapsed.is_zero());
                }
                for (target, probability) in &action.successors {
                    assert!(probability > &Rational::from_integer(Integer::from(0_u64)));
                    let after = graph.nodes.get(target).unwrap();
                    if matches!(node.control, GeneralLongRunControl::Ready { .. })
                        && node.tail == DigitalTail::IdleReady
                    {
                        assert!(matches!(after.control, GeneralLongRunControl::Free { .. }));
                        assert_eq!(
                            after.tail,
                            DigitalTail::IdleReady,
                            "starting an idle plan is not its first physical wait"
                        );
                        assert_eq!(after.frame.commit, Some(0));
                        assert_eq!(
                            after.frame.region.places().last(),
                            Some(&ClockPlace::Integer(0))
                        );
                        assert!(!action.observed && action.taken.is_none());
                        assert_eq!(node.control.held(), after.control.held());
                        idle_starts += 1;
                    }
                    if matches!(node.control, GeneralLongRunControl::Free { .. })
                        && node.tail != DigitalTail::Running
                        && matches!(
                            action.choice,
                            ProductAction::PostState(_) | ProductAction::IdleDelay
                        )
                    {
                        assert!(
                            matches!(after.control, GeneralLongRunControl::Free { .. }),
                            "an idle plan never takes an authored operation"
                        );
                        assert_eq!(after.tail, DigitalTail::IdleDelayed);
                        assert!(!action.observed && action.taken.is_none());
                        assert_eq!(node.control.held(), after.control.held());
                        idle_waits += 1;
                    }
                    if node.control.held() && !after.control.held() {
                        if action.taken.is_some() {
                            assert!(action.observed);
                            noop_changes += 1;
                        }
                        if action.choice == ProductAction::IdleObserve {
                            assert!(action.observed);
                            idle_changes += 1;
                        }
                    }
                    if action.choice == ProductAction::UnitDelay {
                        assert!(!action.observed);
                        assert!(action.taken.is_none());
                        assert_eq!(node.control.held(), after.control.held());
                        held_wait |= node.control.held()
                            && target == key
                            && action.elapsed > Rational::from_integer(Integer::from(0_u64));
                    }
                }
            }
        }
        assert!(
            noop_changes > 0,
            "an actual no-op after x>1 must reread the original clock predicate"
        );
        assert!(
            idle_starts > 0 && idle_waits > 0,
            "the original idle source executes both plan start and positive physical waiting"
        );
        assert!(
            idle_changes > 0,
            "qualified idle stutters must reread P after advancing x"
        );
        assert!(
            held_wait,
            "the graph retains virtual waits for separate observation/progress acceptance"
        );
        let continuation = continuation::classify(&graph, &mut budget).unwrap();
        assert!(
            !continuation.no_observing_stay.is_empty(),
            "virtual wait-only cores remain separate from physical progress"
        );
        let components = graph
            .accepting_components(&timed, claim, 1, &mut budget)
            .unwrap();
        assert!(!components.is_empty());
        assert!(
            graph
                .physical_lock_keys(&timed, 1, &mut budget)
                .unwrap()
                .is_empty(),
            "quiescent continuations are never invented physical locks"
        );
        for component in &components {
            assert!(
                component
                    .keys
                    .iter()
                    .all(|key| !graph.nodes[key].control.held()),
                "the irreversible clock predicate has no accepting true wait-only stay"
            );
            let (target, stay) = component
                .keys
                .iter()
                .find_map(|key| {
                    graph.nodes[key]
                        .actions
                        .iter()
                        .find(|action| {
                            action.elapsed > Rational::from_integer(Integer::from(0_u64))
                                && action.successors.iter().all(|(next, _)| next == key)
                        })
                        .map(|action| (key.clone(), action.choice.clone()))
                })
                .expect("the saturated false source has a positive virtual wait core");
            let mut distances = BTreeMap::from([(target.clone(), 0_usize)]);
            loop {
                let mut additions = Vec::new();
                for key in &component.keys {
                    if distances.contains_key(key) {
                        continue;
                    }
                    let distance = graph.nodes[key]
                        .actions
                        .iter()
                        .filter(|action| {
                            action
                                .successors
                                .iter()
                                .all(|(next, _)| component.keys.contains(next))
                        })
                        .flat_map(|action| action.successors.iter())
                        .filter_map(|(next, _)| distances.get(next))
                        .min()
                        .map(|distance| distance + 1);
                    if let Some(distance) = distance {
                        additions.push((key.clone(), distance));
                    }
                }
                if additions.is_empty() {
                    break;
                }
                distances.extend(additions);
            }
            assert_eq!(distances.len(), component.keys.len());
            let mut policy = Vec::new();
            let mut bias = Vec::new();
            for key in &component.keys {
                let choice = if key == &target {
                    stay.clone()
                } else {
                    graph.nodes[key]
                        .actions
                        .iter()
                        .find(|action| {
                            action
                                .successors
                                .iter()
                                .all(|(next, _)| component.keys.contains(next))
                                && action
                                    .successors
                                    .iter()
                                    .any(|(next, _)| distances[next] < distances[key])
                        })
                        .unwrap()
                        .choice
                        .clone()
                };
                policy.push(crate::LongRunPolicyRow {
                    state: key.clone(),
                    choice: LongRunPolicyChoice::Deterministic(choice),
                });
                bias.push(crate::ExactProbabilityValue {
                    state: key.clone(),
                    value: Rational::from_integer(Integer::from(0_u64)),
                });
            }
            let mut offered = LongRunProbabilityComponent {
                value: Rational::from_integer(Integer::from(0_u64)),
                gain: Rational::from_integer(Integer::from(0_u64)),
                bias,
                policy: Some(policy),
            };
            assert_eq!(
                graph
                    .check_core(component, &offered, false, &mut budget)
                    .unwrap(),
                None
            );
            assert!(
                graph
                    .controller_rate(
                        component,
                        &Rational::new(Integer::from(1_u64), Integer::from(2_u64)).unwrap(),
                        &mut budget
                    )
                    .unwrap()
                    > Rational::from_integer(Integer::from(0_u64))
            );
            let delta = Rational::new(Integer::from(1_u64), Integer::from(2_u64)).unwrap();
            let finite =
                approximation::construct(&graph, component, &offered, false, &delta, &mut budget)
                    .unwrap()
                    .unwrap();
            assert!(finite.rate > Rational::from_integer(Integer::from(0_u64)));
            assert_eq!(finite.chain.len(), component.keys.len());
            assert_eq!(finite.policy.len(), component.keys.len());
            assert_eq!(finite.elapsed.len(), component.keys.len());
            let epsilon = Rational::new(Integer::from(1_u64), Integer::from(4_u64)).unwrap();
            let mut controller = realization::controller(
                &graph,
                component,
                &offered,
                false,
                realization::Accuracy {
                    delta: &delta,
                    epsilon: &epsilon,
                },
                1,
                &mut budget,
            )
            .unwrap()
            .unwrap();
            assert_eq!(controller.finite.policy, finite.policy);
            // A strict physical proposal below one retains the closure endpoint
            // at one, but specialization must restore its original strict law.
            let region = CheckerRegion::from_places(&[], &[]).unwrap();
            let (mut cell, _) =
                law_cell::LawCell::new(&region, &[], &[], 0, 1, &mut budget).unwrap();
            cell.minimum(&[0], &mut budget).unwrap();
            assert!(cell
                .commit_region(
                    ClockPlace::Open {
                        integer: 0,
                        class: 1
                    },
                    1,
                    &mut budget
                )
                .unwrap());
            let whole = |value| Rational::from_integer(Integer::from(value));
            let endpoint = [whole(0_u64), whole(1_u64), whole(2_u64), whole(2_u64)];
            for _ in 0..2 {
                let assignment = controller
                    .assignment(&cell, &endpoint, &[whole(1_u64)], &mut budget)
                    .unwrap()
                    .unwrap();
                assert_eq!(
                    assignment[1],
                    whole(1_u64),
                    "the known source anchor stays fixed"
                );
                assert!(
                    assignment[2] > whole(1_u64) && assignment[2] < whole(2_u64),
                    "a rounded endpoint must become a strictly positive proposal below one"
                );
                assert_eq!(
                    assignment[2], assignment[3],
                    "the original sole winner survives specialization"
                );
            }
            let invalid = [whole(0_u64), whole(1_u64), whole(3_u64), whole(3_u64)];
            assert!(
                controller
                    .assignment(&cell, &invalid, &[whole(1_u64)], &mut budget)
                    .unwrap()
                    .is_none(),
                "an endpoint outside the source closure is refused"
            );
            offered.value = Rational::from_integer(Integer::from(1_u64));
            offered.gain = offered.value.clone();
            assert!(
                graph
                    .check_core(component, &offered, true, &mut budget)
                    .unwrap()
                    .is_some(),
                "a positive elapsed false core cannot establish gain one"
            );
        }
    }
    #[trace(
        "FR-204-AC-44",
        "FR-196-AC-29",
        "FR-921-AC-33",
        "FR-924-AC-10",
        "FSpec-FR-725-AC-16"
    )]
    #[test]
    fn general_lock_requires_an_empty_original_race_inventory() {
        use fsl_eval::simulation::model::TimedTerminalClass;

        for (guard, operation_free) in [("self.x > 3 ms", true), ("self.x = 1 ms", false)] {
            let document = crate::timed_world::document(&["x"], &[("tick", &["x"])]);
            let body = format!(
                "{}\
                pre TickReady using v on M::Call::tick {{ {guard} }}\n\
                post Ticked using v on M::Call::tick {{ self.x = 0 ms }}\n\
                time invariant Bounded when {{ true }} {{ self.x <= 2 ms }}\n\
                probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
                {{ long_run_fraction holds(true) weighted by delay <= rational(1, 2) }}\n",
                crate::timed_world::DENSE
            );
            let world =
                crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
            let system = world.system();
            let claim = world
                .package
                .graph()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name == "Upper")
                .unwrap();
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let cancel = filament_exact::Cancel::new();
            let mut limits = crate::probability_certificate::document::tests::limits();
            limits.states = 16384;
            limits.edges = 65536;
            limits.storage_bytes = 512_000_000;
            limits.accounting = system.meter_limits();
            let mut meter = limits.accounting_meter(&cancel);
            let mut storage = 0;
            let mut budget = Budget {
                limits,
                cancel: &cancel,
                meter: &mut meter,
                storage: &mut storage,
            };
            let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
            let mut graph =
                enumerate_stages(&timed, claim, grid.scale, &grid.caps, &mut budget).unwrap();
            let (dead_key, dead) = graph
                .nodes
                .iter()
                .find(|(_, node)| {
                    node.actions.is_empty()
                        && node.tail == DigitalTail::Running
                        && matches!(node.control, GeneralLongRunControl::Free { .. })
                })
                .expect("the virtual free-wait graph reaches the bounded x=2 corner");
            let dead_key = dead_key.clone();
            let GeneralLongRunControl::Free { ready, .. } = &dead.control else {
                unreachable!()
            };
            let ready = ready.clone();
            assert!(
                dead.control.held(),
                "the true predicate cannot make the lock payoff one"
            );
            assert!(dead
                .frame
                .wait_successor(&timed, grid.scale, &mut budget)
                .unwrap()
                .is_none());
            assert!(
                physical_choices(&dead.frame, &timed, grid.scale, &mut budget)
                    .unwrap()
                    .is_empty()
            );
            assert!(!timed.is_quiescent(&dead.frame.state).unwrap());
            let current_point = dead
                .frame
                .physical(&timed, grid.scale, &mut budget)
                .unwrap();
            assert_eq!(
                timed.terminal_class(&current_point).unwrap(),
                TimedTerminalClass::TimeLock,
                "the later corner's physical deadness alone cannot authenticate original flow"
            );
            let original_point = graph.nodes[&ready]
                .frame
                .physical(&timed, grid.scale, &mut budget)
                .unwrap();
            let original_class = timed.terminal_class(&original_point).unwrap();
            if operation_free {
                assert!(graph.ready_plans[&ready].is_empty());
                assert_eq!(original_class, TimedTerminalClass::TimeLock);
                let locks = graph
                    .physical_lock_keys(&timed, grid.scale, &mut budget)
                    .unwrap();
                assert!(
                    locks.contains(&dead_key),
                    "the independently established operation-free flow retains lock payoff zero"
                );
                let count = graph.nodes.len();
                free::qualify(&mut graph, &timed, grid.scale, &mut budget).unwrap();
                assert_eq!(
                    graph.nodes.len(),
                    count,
                    "lawful operation-free prefixes are retained"
                );
                assert!(graph.nodes.contains_key(&dead_key));
                graph.ready_plans.remove(&ready);
                assert!(
                    graph
                        .physical_lock_keys(&timed, grid.scale, &mut budget)
                        .is_err(),
                    "a missing source inventory is not proof that it is empty"
                );
            } else {
                assert!(
                    !graph.ready_plans[&ready].is_empty(),
                    "the original race must fire at x=1"
                );
                assert_eq!(original_class, TimedTerminalClass::NotTerminal);
                assert!(graph.physical_lock_keys(&timed, grid.scale, &mut budget).is_err(),
                    "passing the mandatory proposal window does not create a payoff-zero source choice");
                let actual = graph
                    .nodes
                    .iter()
                    .filter(|(_, node)| !matches!(node.control, GeneralLongRunControl::Free { .. }))
                    .map(|(key, _)| key.clone())
                    .collect::<Vec<_>>();
                let fires = graph.ready_plans[&ready].clone();
                let first = fires
                    .first()
                    .expect("the complete original race has a Fire")
                    .clone();
                let law = graph.law_cells.remove(&first).unwrap();
                assert!(free::qualify(&mut graph, &timed, grid.scale, &mut budget).is_err(),
                    "a canonical Fire without its independently reconstructed whole-law cell is not a lawful finish");
                graph.law_cells.insert(first, law);
                free::qualify(&mut graph, &timed, grid.scale, &mut budget).unwrap();
                assert!(
                    !graph.nodes.contains_key(&dead_key),
                    "an expired prefix cannot complete the original proposal law"
                );
                assert!(
                    actual.iter().all(|key| graph.nodes.contains_key(key)),
                    "actual and committed stages survive lawful-prefix qualification"
                );
                assert_eq!(
                    graph.ready_plans[&ready], fires,
                    "the complete original race inventory is unchanged"
                );
                assert!(
                    graph
                        .physical_lock_keys(&timed, grid.scale, &mut budget)
                        .unwrap()
                        .is_empty(),
                    "pruning invalid accounting prefixes creates no lock payoff"
                );
            }
        }
    }

    #[trace("FR-875-AC-9", "FR-875-AC-10", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_source_activation_reads_original_instance_only_at_actual_positions() {
        let document =
            crate::timed_world::document(&["x"], &[("raise", &["late"]), ("lower", &["late"])]);
        let body = format!(
            "{}\
        pre RaiseReady using v on M::Call::raise {{ not self.late and self.x > 0 ms }}\n\
        post Raised using v on M::Call::raise {{ self.late = true }}\n\
        pre LowerReady using v on M::Call::lower {{ self.late and self.x > 0 ms }}\n\
        post Lowered using v on M::Call::lower {{ self.late = false }}\n\
        probabilistic Each using inf on M over (c: M::Call) under every scheduler \
        on each (q: M::Call) when (q.late) {{ \
        long_run_fraction holds(q.late and c.x <= 1 ms) weighted by delay <= rational(1, 2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Each")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = filament_exact::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.states = 16384;
        limits.edges = 65536;
        limits.storage_bytes = 512_000_000;
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let graph = enumerate_every_free(&timed, claim, 1, &[2], &mut budget).unwrap();
        let mut activated_true = false;
        let mut active_false = false;
        for (_, key, _) in &graph.roots {
            assert_eq!(
                graph.nodes[key].activation.as_ref().unwrap().1,
                ActivationPhase::Waiting
            );
            assert!(!graph.nodes[key].control.held());
        }
        for node in graph.nodes.values() {
            let (instance, phase) = node.activation.as_ref().unwrap();
            if *phase == ActivationPhase::Waiting {
                assert!(!node.control.held());
            }
            for action in &node.actions {
                for (target, _) in &action.successors {
                    let after = &graph.nodes[target];
                    let (after_instance, after_phase) = after.activation.as_ref().unwrap();
                    assert_eq!(instance, after_instance);
                    if *phase == ActivationPhase::Active {
                        assert_eq!(*after_phase, ActivationPhase::Active);
                    }
                    if !action.observed {
                        assert_eq!(phase, after_phase);
                        assert_eq!(node.control.held(), after.control.held());
                    }
                    if *phase == ActivationPhase::Waiting && *after_phase == ActivationPhase::Active
                    {
                        assert!(action.observed);
                        assert!(
                            action.taken.is_some(),
                            "the data guard cannot activate on idle alone"
                        );
                        activated_true |= after.control.held();
                    }
                    active_false |= action.observed
                        && *phase == ActivationPhase::Active
                        && *after_phase == ActivationPhase::Active
                        && !after.control.held();
                }
            }
        }
        assert!(
            activated_true,
            "first activation samples clock-P with the original q binding"
        );
        assert!(
            active_false,
            "losing the guard later does not deactivate the instance"
        );
    }

    #[trace(
        "FR-196-AC-31",
        "FR-921-AC-32",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    #[test]
    fn general_given_source_publishes_whole_vectors_then_waits_and_keeps_original_due_ties() {
        let document = crate::timed_world::document(&["x"], &[("a", &[]), ("b", &[])]);
        let body = format!(
            "{}\
        pre AReady using v on M::Call::a {{ true }}\n\
        post ASame using v on M::Call::a {{ true }}\n\
        pre BReady using v on M::Call::b {{ true }}\n\
        post BSame using v on M::Call::b {{ true }}\n\
        delay M::Call::a ~ discrete {{ 1 ms: 1, 2 ms: 1 }};\n\
        delay M::Call::b ~ discrete {{ 1 ms: 1, 2 ms: 1 }};\n\
        probabilistic Given using inf on M over (c: M::Call) under every scheduler on origin {{ \
        long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1, 2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Given")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = filament_exact::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.states = 16384;
        limits.edges = 65536;
        limits.storage_bytes = 512_000_000;
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let reconstructed_grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
        assert_eq!(reconstructed_grid.scale, 1);
        assert_eq!(reconstructed_grid.caps, vec![2]);
        let graph = enumerate_every(&timed, claim, 1, &[2], &mut budget).unwrap();
        let root = &graph.nodes[&graph.roots[0].1];
        assert_eq!(root.actions.len(), 1);
        let automatic = &root.actions[0];
        assert!(!automatic.observed && automatic.taken.is_none());
        assert_eq!(automatic.successors.len(), 4);
        let mut vectors = BTreeSet::new();
        for (target, probability) in &automatic.successors {
            assert_eq!(
                probability,
                &Rational::new(Integer::from(1_u64), Integer::from(4_u64)).unwrap()
            );
            let GeneralLongRunControl::Given { ready, given, .. } = &graph.nodes[target].control
            else {
                panic!("public full Given vector");
            };
            assert_eq!(ready, &graph.roots[0].1);
            assert_eq!(given.len(), 2);
            assert!(given[0].0 < given[1].0);
            assert_eq!(
                automatic.choice,
                ProductAction::Identity(given[0].0.clone())
            );
            vectors.insert(given.iter().map(|(_, delay)| *delay).collect::<Vec<_>>());
        }
        assert_eq!(
            vectors,
            BTreeSet::from([vec![1, 1], vec![1, 2], vec![2, 1], vec![2, 2]])
        );
        let mut racers =
            given::conditioned_racers(&root.frame, &timed, 1, &[2], &mut budget).unwrap();
        let mut ordered = BTreeMap::new();
        given::public_vectors(&racers, &mut budget, |vector, probability, _| {
            ordered.insert(vector, probability);
            Ok(())
        })
        .unwrap();
        racers.reverse();
        let mut reordered = BTreeMap::new();
        given::public_vectors(&racers, &mut budget, |vector, probability, _| {
            reordered.insert(vector, probability);
            Ok(())
        })
        .unwrap();
        assert_eq!(
            ordered, reordered,
            "original racer traversal order cannot alter canonical G or its joint law"
        );
        let actual_given = &automatic.successors[0].0;
        let given_node = &graph.nodes[actual_given];
        let GeneralLongRunControl::Given { given, .. } = &given_node.control else {
            unreachable!()
        };
        for alias in [
            ProductAction::Identity(given[1].0.clone()),
            ProductAction::PostState(actual_given.clone()),
        ] {
            assert!(matches!(root.selected_action(&alias), Err(Error::MalformedMember("policy"))),
                "another representative or a vector-selecting alias is not the original automatic row");
        }
        let mut forged_control = given_node.control.clone();
        let GeneralLongRunControl::Given { given, .. } = &mut forged_control else {
            unreachable!()
        };
        given[0].1 = 3;
        let forged_law = given_node
            .frame
            .key(
                &SourceContext::new(&timed, &[2], 1),
                &SourceNode {
                    control: forged_control,
                    ..given_node.clone()
                },
                &mut budget,
            )
            .unwrap();
        {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                limits.storage_bytes,
                &cancel,
            );
            assert!(GeneralLongRunControl::from_key_with_budget(
                &forged_law,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                &cancel
            )
            .is_ok());
        }
        let mut offered = graph
            .nodes
            .keys()
            .filter(|key| *key != actual_given)
            .collect::<Vec<_>>();
        offered.push(&forged_law);
        offered.sort();
        assert!(matches!(graph.check_source_keys(offered.into_iter()), Err(Error::MalformedMember("values"))),
            "a structurally valid unsampled Given3 cannot replace the independently reconstructed law");
        let foreign_document = crate::timed_world::document(&["y"], &[("a", &[]), ("b", &[])]);
        let foreign_body = body.replace("c.x", "c.y");
        let foreign_world = crate::timed_world::world_with_source_identity(
            &foreign_document,
            crate::timed_hand_models::PROFILES,
            &foreign_body,
            "general-foreign-clock",
        );
        let foreign_system = foreign_world.system();
        let foreign_claim = foreign_world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Given")
            .unwrap();
        let foreign_timed =
            TimedSystem::for_subject(&foreign_system, &foreign_claim.subject).unwrap();
        let initial = foreign_timed
            .initial()
            .expect("the foreign timed initial states construct")
            .remove(0);
        let foreign_frame = Frame::initial(&foreign_timed, &initial, &[2], &mut budget).unwrap();
        let foreign_binding = activation::references(
            &foreign_system,
            &foreign_claim.over.as_ref().unwrap().value_type,
            &mut budget,
        )
        .unwrap()
        .remove(0);
        let (_, foreign_held) = activation::observation(
            &foreign_frame,
            &foreign_timed,
            foreign_claim,
            Some(&foreign_binding),
            None,
            1,
            &mut budget,
        )
        .unwrap();
        let foreign_key = foreign_frame
            .key(
                &SourceContext::new(&foreign_timed, &[2], 1),
                &SourceNode {
                    frame: foreign_frame.clone(),
                    binding: Some(foreign_binding.clone()),
                    activation: None,
                    control: GeneralLongRunControl::Ready { held: foreign_held },
                    pending: None,
                    tail: DigitalTail::Running,
                    payload: Payload::None,
                    actions: Vec::new(),
                },
                &mut budget,
            )
            .unwrap();
        {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                limits.storage_bytes,
                &cancel,
            );
            assert!(GeneralLongRunControl::from_key_with_budget(
                &foreign_key,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                &cancel
            )
            .is_ok());
        }
        assert!(!graph.nodes.contains_key(&foreign_key));
        let mut offered = graph.nodes.keys().collect::<Vec<_>>();
        offered.push(&foreign_key);
        offered.sort();
        assert!(matches!(graph.check_source_keys(offered.into_iter()), Err(Error::MalformedMember("values"))),
            "a canonical native clock key from a foreign subject does not prove original source membership");
        let mut tied_posts = 0;
        for node in graph.nodes.values() {
            match &node.control {
                GeneralLongRunControl::Ready { .. } => {
                    assert!(
                        node.actions
                            .iter()
                            .all(|action| action.choice != ProductAction::EnterIdleTail),
                        "eligible Given races forbid even an undrawn idle escape"
                    );
                }
                GeneralLongRunControl::Wait { fire, .. } => {
                    assert!(node.frame.commit.is_some());
                    assert!(node.actions.iter().all(|action| !action.observed
                        && action.taken.is_none()
                        && !matches!(
                            action.choice,
                            ProductAction::Identity(_)
                                | ProductAction::EnterIdleTail
                                | ProductAction::IdleDelay
                                | ProductAction::IdleObserve
                        )));
                    for action in &node.actions {
                        for (target, _) in &action.successors {
                            match &graph.nodes[target].control {
                                GeneralLongRunControl::Wait { fire: same, .. } => {
                                    assert_eq!(same, fire)
                                }
                                GeneralLongRunControl::Fire { .. } => assert_eq!(target, fire),
                                _ => panic!("a committed wait retains its immutable original Fire"),
                            }
                        }
                    }
                }
                GeneralLongRunControl::Tied {
                    fire, remaining, ..
                } => {
                    assert!(
                        node.frame.commit.is_some(),
                        "the original plan survives until every original due identity is processed"
                    );
                    assert_eq!(remaining.len(), 1);
                    let GeneralLongRunControl::Fire { tie, .. } = &graph.nodes[fire].control else {
                        panic!("original Fire");
                    };
                    assert_eq!(tie.len(), 2);
                    assert!(tie.binary_search(&remaining[0]).is_ok());
                    tied_posts += 1;
                }
                GeneralLongRunControl::Operation { .. } => {
                    assert!(
                        node.pending.is_some(),
                        "empty current draws remain actual drawn nodes"
                    );
                    assert!(node
                        .actions
                        .iter()
                        .all(|action| action.observed && action.taken.is_some()));
                }
                _ => {}
            }
        }
        assert!(
            tied_posts > 0,
            "ties retain a second original due operation after the first actual post"
        );
    }
    #[trace("FR-921-AC-31", "FR-922-AC-8", "FSpec-FR-725-AC-19")]
    #[test]
    fn general_grid_keeps_reset_and_given_denominators_out_of_constraint_caps() {
        let document = crate::timed_world::document(&["x"], &[("read", &["x"])]);
        let body = format!(
            "{}\
            unit us : Time = rational(1, 1000000) * s;\n\
            pre Ready using v on M::Call::read {{ self.x > 0 ms }}\n\
            post Reset using v on M::Call::read {{ self.x = 4500 us }}\n\
            delay M::Call::read ~ discrete {{ 750 us: 1 }};\n\
            probabilistic Grid using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1, 2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Grid")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = filament_exact::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
        assert_eq!(
            grid.scale, 4,
            "9/2 reset and 3/4 Given support both remain on the original LCD"
        );
        assert_eq!(
            grid.caps,
            vec![5],
            "only the largest compared constant1 seeds x's cap at scale4"
        );
    }
}
