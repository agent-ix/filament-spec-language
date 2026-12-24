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

use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::Weighting;
use filament_exact::{Integer, ObjectReference, Rational};
use fsl_eval::simulation::model::{
    ClockValuation, GuardedStep, GuardedSteps, ModelSimState, ScheduledIdentity, TimedState,
    TimedSystem,
};
use ix_trace_rs::implements;

use crate::probability_certificate::document::activated_product_key_with_budget;
use crate::probability_certificate::document::general_long_run::NativeGeneralLongRunControl;
use crate::probability_certificate::document::reset_long_run;
#[cfg(test)]
use crate::probability_certificate::document::timed;
use crate::probability_certificate::document::timed::region::CheckerRegion;
use crate::probability_certificate::document::ProbabilityDocumentError;
use crate::probability_certificate::document::{
    fairness, long_run as numerical, LongRunPolicyChoice, LongRunProbabilityComponent,
};
use crate::probability_certificate::region_key::NativeRegionKey;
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

use crate::probability_certificate::document::refutation::copy_scheduled;
use crate::probability_certificate::document::timed::timed_stop_error;
use crate::probability_certificate::positive;
use crate::probability_certificate::ProbabilityCheck;

type Error = ProbabilityDocumentError;

/// Whether the clock constraint `atom` holds at `clocks`, under the check's
/// bounds.
fn holds(
    atom: &fsl_eval::simulation::model::PlaceConstraint,
    clocks: &ClockValuation,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, Error> {
    meter.kernel(atom.holds(clocks, meter.bounds(), meter.storage()))
}

/// Whether every atom of one constraint part holds at `clocks`.
fn all_hold(
    part: &[fsl_eval::simulation::model::PlaceConstraint],
    clocks: &ClockValuation,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, Error> {
    for atom in part {
        if !holds(atom, clocks, meter)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `ticks / scale`; a zero scale has no physical unit.
fn fraction(ticks: u64, scale: u64, meter: &ProbabilityCheck<'_>) -> Result<Rational, Error> {
    if scale == 0 {
        return Err(unavailable());
    }
    meter.ratio(&Integer::from(ticks), &Integer::from(scale))
}

/// A bounded copy of drawn random values, under the check.
fn copy_values(
    values: &[filament_exact::Value],
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<filament_exact::Value>, Error> {
    let mut copied = Vec::new();
    meter.kernel(crate::certificate::exact_ops::growth(
        &mut copied,
        values.len(),
        meter,
    ))?;
    for value in values {
        copied.push(meter.kernel(value.checked_copy(meter.bounds(), meter.storage()))?);
    }
    Ok(copied)
}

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
    fn fork(
        &self,
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Self, Error> {
        self.fork_with_state(timed, &self.state, budget)
    }

    /// Copy the same carrier with its retained discrete state source.
    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    fn fork_with_state(
        &self,
        timed: &TimedSystem<'_, '_>,
        state: &ModelSimState,
        budget: &mut Budget<'_, '_>,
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
        budget: &mut Budget<'_, '_>,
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
        budget: &mut Budget<'_, '_>,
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
        budget: &mut Budget<'_, '_>,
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
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        let point = self.physical(timed, scale, budget)?;
        let bounds = budget.invariants(timed, &self.state)?;
        for bound in bounds {
            budget.work(1)?;
            if !holds(&bound, point.clocks(), budget.meter)? {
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
        budget: &mut Budget<'_, '_>,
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
                fraction(1, scale, budget.meter)?,
            )
        } else if let Some(region) = self.region.successor_at_corner(&self.corner) {
            if region == self.region {
                return Ok(None);
            }
            (
                region,
                budget.copy_slice(&self.corner)?,
                budget.meter.integer(0)?,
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
    #[cfg(test)]
    fn at_point(
        timed: &TimedSystem<'_, '_>,
        actual: &TimedState,
        caps: &[u64],
        scale: u64,
        budget: &mut Budget<'_, '_>,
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
                values.push(budget.rational_copy(value)?);
            }
        }
        let region = CheckerRegion::from_valuation(&values, &live_caps, scale, budget.meter)?
            .ok_or_else(unavailable)?;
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
        budget: &mut Budget<'_, '_>,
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
                values.push(budget.rational_copy(value)?);
            }
        }
        let region = CheckerRegion::from_valuation(&values, &live_caps, 1, budget.meter)?
            .ok_or_else(unavailable)?;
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
        budget: &mut Budget<'_, '_>,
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
                .representative_with_budget(scale, &admission.meter().ctx())
                .map_err(|error| admission.refusal(error))?
                .ok_or_else(unavailable)?
        };
        let mut clocks = budget.vector(timed.places().len())?;
        budget.work(timed.places().len())?;
        for _ in 0..timed.places().len() {
            clocks.push(budget.meter.integer(0)?);
        }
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
            ClockValuation::new(clocks, budget.meter.bounds(), budget.meter.storage())
                .map_err(|stop| budget.meter.stop_error(stop))?,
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
        budget: &mut Budget<'_, '_>,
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
        budget: &mut Budget<'_, '_>,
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
        budget: &mut Budget<'_, '_>,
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
        budget: &mut Budget<'_, '_>,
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
                    &admission.meter().ctx(),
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
                timed.source().unit_node(),
                identity,
                &admission.meter().ctx(),
            )
            .map_err(|error| admission.refusal(error))?;
        if let Some((instance, phase)) = activation {
            key = activated_product_key_with_budget(
                &key,
                instance,
                phase,
                identity,
                &admission.meter().ctx(),
            )
            .map_err(|error| admission.refusal(error))?;
        }
        budget.retain(key.as_bytes().len().saturating_mul(4))?;
        Ok(key)
    }
}

struct PhysicalDraw<Post = GuardedStep, Probability = Rational, Pending = Vec<u8>> {
    probability: Probability,
    pending: Pending,
    posts: Vec<Post>,
}

impl<Post> PhysicalDraw<Post> {
    #[implements("FR-204-AC-45")]
    fn fork_with<Other>(
        &self,
        budget: &mut Budget<'_, '_>,
        mut posts: impl FnMut(&[Post], &mut Budget<'_, '_>) -> Result<Vec<Other>, Error>,
    ) -> Result<PhysicalDraw<Other>, Error> {
        budget.work(1)?;
        Ok(PhysicalDraw {
            probability: budget.rational_copy(&self.probability)?,
            pending: budget.copy_slice(&self.pending)?,
            posts: posts(&self.posts, budget)?,
        })
    }
}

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
        budget: &mut Budget<'_, '_>,
        mut posts: impl FnMut(&[Post], &mut Budget<'_, '_>) -> Result<Vec<Other>, Error>,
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
                    &admission.meter().ctx(),
                )
                .map_err(|error| admission.refusal(error))?
        };
        let mut draws = budget.vector(self.draws.len())?;
        for draw in &self.draws {
            draws.push(draw.fork_with(budget, &mut posts)?);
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
    fn fork(
        &self,
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Self, Error> {
        self.fork_with(timed, budget, |posts, budget| {
            Payload::fork_posts(posts, timed, budget)
        })
    }
}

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
    fn fork(
        &self,
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Self, Error> {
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
        budget: &mut Budget<'_, '_>,
    ) -> Result<Vec<GuardedStep>, Error> {
        let mut copied = budget.vector(posts.len())?;
        for post in posts {
            copied.push(budget.step_copy(timed, post)?);
        }
        Ok(copied)
    }
}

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
    fn fork(&self, budget: &mut Budget<'_, '_>) -> Result<Self, Error> {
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
                budget.rational_copy(probability)?,
            ));
        }
        Ok(Self {
            choice,
            successors,
            elapsed: budget.rational_copy(&self.elapsed)?,
            taken: self
                .taken
                .as_ref()
                .map(|schedule| Self::fork_schedule(schedule, budget))
                .transpose()?,
            observed: self.observed,
        })
    }

    #[implements("FR-204-AC-45")]
    fn fork_schedule(schedule: &Schedule, budget: &mut Budget<'_, '_>) -> Result<Schedule, Error> {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        Schedule::read_canonical_with_budget(
            schedule.as_bytes(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            admission.meter().bounds(),
            admission.meter().storage(),
        )
        .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45")]
    fn fork_delays<D: Copy>(
        delays: &[(Schedule, D)],
        budget: &mut Budget<'_, '_>,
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
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Self, Error> {
        Ok(Self {
            choice,
            successors: vec![(target, meter.integer(1)?)],
            elapsed,
            taken,
            observed,
        })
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
        budget: &mut Budget<'_, '_>,
        mut visit: impl FnMut(usize, &mut Budget<'_, '_>) -> Result<(), Error>,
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
                        &admission.meter().ctx(),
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
    fn fork(
        &self,
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Self, Error> {
        let mut copied = self.fork_controls(timed, budget)?;
        copied.payload = self.payload.fork(timed, budget)?;
        copied.actions = budget.vector(self.actions.len())?;
        for action in &self.actions {
            copied.actions.push(action.fork(budget)?);
        }
        Ok(copied)
    }

    /// Fork the original frame and controls for a view that supplies its own
    /// selected actions and does not enumerate expansion payloads.
    #[implements("FR-204-AC-45")]
    fn fork_controls(
        &self,
        timed: &TimedSystem<'_, '_>,
        budget: &mut Budget<'_, '_>,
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
                    &admission.meter().ctx(),
                )
                .map_err(|error| admission.refusal(error))?
        };
        let binding = self
            .binding
            .as_ref()
            .map(|reference| Self::fork_reference(reference, budget))
            .transpose()?;
        let activation = self
            .activation
            .as_ref()
            .map(|(reference, phase)| {
                Self::fork_reference(reference, budget).map(|reference| (reference, *phase))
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
        budget: &mut Budget<'_, '_>,
    ) -> Result<ObjectReference, Error> {
        budget.work(1)?;
        budget.retain(std::mem::size_of::<ObjectReference>())?;
        Ok(reference.clone())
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
        budget: &mut Budget<'_, '_>,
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
        budget: &mut Budget<'_, '_>,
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
        let lock = timed
            .time_lock_attained(&point, &mut budget.meter.ctx_mut())
            .map_err(|stop| timed_stop_error(budget.meter, stop));
        budget.work(0)?;
        if lock? != Some(true) {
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
        Ok(urgent || !invariants.is_empty())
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
        budget: &mut Budget<'_, '_>,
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
                budget.meter.gt(value, &offered.value)?
            } else {
                budget.meter.lt(value, &offered.value)?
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
                let mut expected = budget.meter.integer(0)?;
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
                    budget.meter.gt(own, &expected)?
                } else {
                    budget.meter.lt(own, &expected)?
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
                    positive(probability)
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
        budget: &mut Budget<'_, '_>,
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
                    if budget.meter.gt(probability, &budget.meter.integer(0)?)? {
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
        for constraint in claim.fairness() {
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
                        elapsed |= budget
                            .meter
                            .gt(&action.elapsed, &budget.meter.integer(0)?)?;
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
        budget: &mut Budget<'_, '_>,
    ) -> Result<Rational, Error> {
        let mut most_actions = 0;
        let mut least_branch = budget.meter.integer(1)?;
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
                    if !positive(probability) {
                        return Err(unavailable());
                    }
                    least_branch = budget.meter.min(&least_branch, probability)?;
                }
                if positive(&action.elapsed) {
                    least_elapsed = Some(match least_elapsed {
                        Some(value) => budget.meter.min(&value, &action.elapsed)?,
                        None => budget.meter.copy(&action.elapsed)?,
                    });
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
        budget: &mut Budget<'_, '_>,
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
                let indicator = budget
                    .meter
                    .from_integer(&Integer::from(u64::from(node.control.held())))?;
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
                if if minimum {
                    budget.meter.lt(&next, own)?
                } else {
                    budget.meter.gt(&next, own)?
                } {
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
                            budget.meter.copy(probability)?,
                        ))
                    })
                    .collect::<Result<Vec<_>, Error>>()?,
            );
            elapsed.push(budget.meter.copy(&chosen.elapsed)?);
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
        budget: &mut Budget<'_, '_>,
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
        budget: &mut Budget<'_, '_>,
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
    budget: &mut Budget<'_, '_>,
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
    budget: &mut Budget<'_, '_>,
) -> Result<SourceGraph, Error> {
    let mut graph = enumerate_stages(timed_system, claim, scale, caps, budget)?;
    free::qualify_every(&mut graph, timed_system, claim, scale, caps, budget)?;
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
    budget: &mut Budget<'_, '_>,
) -> Result<SourceGraph, Error> {
    let ProbForm::LongRunFraction {
        predicate: _,
        weight: Some(Weighting::Delay),
        ..
    } = &claim.form()
    else {
        return Err(Error::ObjectiveMismatch);
    };
    if scale == 0 || caps.len() != timed_system.places().len() {
        return Err(unavailable());
    }
    if timed_system.is_free_delay()
        || timed_system.tick_period().is_some()
        || *timed_system.source().source()
            != filament_checked::model::temporal::TimeSourceKind::Dense
    {
        return Err(unavailable());
    }
    let source = SourceContext::new(timed_system, caps, scale);
    let bindings = match &claim.over() {
        None => vec![None],
        Some(over) => {
            let filament_exact::ValueType::Reference(object) = over.1 else {
                return Err(
                    crate::probability_certificate::ExactProbabilityGraphError::UnsupportedBinding
                        .into(),
                );
            };
            let instances = timed_system
                .system()
                .claim_instances(over.1, budget.meter.bounds(), budget.meter.storage())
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
                let reference = timed_system
                    .system()
                    .written_reference(
                        object.clone(),
                        instance,
                        budget.meter.bounds(),
                        budget.meter.storage(),
                    )
                    .map_err(|stop| budget.meter.stop_record_error(stop))?
                    .map_err(|_| {
                        crate::probability_certificate::ExactProbabilityGraphError::ExpansionRefused
                    })?;
                bindings.push(Some(reference));
            }
            bindings
        }
    };
    let instances = match claim.activation().value_type() {
        None => vec![None],
        Some(value_type) => activation::references(timed_system.system(), value_type, budget)?
            .into_iter()
            .map(|instance| Some((instance, ActivationPhase::Waiting)))
            .collect(),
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
        let zero = budget.meter.integer(0)?;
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
                    SourceAction::deterministic(
                        choice,
                        target,
                        budget.meter.copy(&zero)?,
                        None,
                        false,
                        budget.meter,
                    )?,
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
                            budget.meter,
                        )?,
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
                        SourceAction::deterministic(
                            choice,
                            target,
                            elapsed,
                            None,
                            false,
                            budget.meter,
                        )?,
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
                            budget.meter.copy(&zero)?,
                            None,
                            false,
                            budget.meter,
                        )?,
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
                                budget.meter,
                            )?,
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
                            budget.meter.copy(&zero)?,
                            Some(identity.as_ref().clone()),
                            true,
                            budget.meter,
                        )?,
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
    budget: &mut Budget<'_, '_>,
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
            &admission.meter().ctx(),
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
    budget: &mut Budget<'_, '_>,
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
    budget: &mut Budget<'_, '_>,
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
    budget: &mut Budget<'_, '_>,
    mut retain: impl FnMut(&GuardedStep, &mut Budget<'_, '_>) -> Result<(), Error>,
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
                    &mut admission.meter().ctx_mut(),
                )
                .map_err(|error| admission.refusal(error))?
                .map_err(|stop| timed_stop_error(budget.meter, stop))?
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
    budget: &mut Budget<'_, '_>,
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
    budget: &mut Budget<'_, '_>,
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
    budget: &mut Budget<'_, '_>,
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
#[cfg(test)]
fn current_physical_choices_at_point(
    point: &TimedState,
    templates: &[PhysicalChoice],
    selected: &[Schedule],
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_, '_>,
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
    budget: &mut Budget<'_, '_>,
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
                probability: budget.rational_copy(&draw.probability)?,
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
                        &admission.meter().ctx(),
                    )
                    .map_err(|error| admission.refusal(error))?;
                let schedule = Schedule::read_canonical_with_budget(
                    template.schedule.as_bytes(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    admission.meter().bounds(),
                    admission.meter().storage(),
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
    budget: &mut Budget<'_, '_>,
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
    budget: &mut Budget<'_, '_>,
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
    budget: &mut Budget<'_, '_>,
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
                &mut admission.meter().ctx_mut(),
            )
            .map_err(|error| admission.refusal(error))?
            .map_err(|stop| timed_stop_error(budget.meter, stop))?
    };
    if let Some(finding) = expansion.undefined.take() {
        return Err(timed_stop_error(
            budget.meter,
            timed.undefined_stop(finding, &budget.meter.ctx()),
        ));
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
    budget: &mut Budget<'_, '_>,
    mut copy_post: impl FnMut(&'steps GuardedStep, &mut Budget<'_, '_>) -> Result<Post, Error>,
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
                &mut admission.meter().ctx_mut(),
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
            let mut mass = budget.meter.integer(0)?;
            for draw in &action.draws {
                budget.work(1)?;
                crate::probability_certificate::document::check_scalar(
                    &draw.probability,
                    budget.limits,
                )?;
                if budget
                    .meter
                    .lt(&draw.probability, &budget.meter.integer(0)?)?
                {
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
                                transition: copy_scheduled(&action.identity, budget.meter)?,
                                drawn_transition: draw.transition.clone(),
                                random: copy_values(&draw.random, budget.meter)?,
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
                            &admission.meter().ctx(),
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
                            posts.push(copy_post(step, budget)?);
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
                    probability: budget.meter.copy(&draw.probability)?,
                    pending,
                    posts,
                });
            }
            if mass != budget.meter.integer(1)? {
                return Err(unavailable());
            }
            budget.reserve_vector(&mut result, 1)?;
            result.push(PhysicalChoice {
                schedule,
                identity: copy_scheduled(&action.identity, budget.meter)?,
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
    budget: &mut Budget<'_, '_>,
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
        .scheduled_transition_key_bytes_with_budget(scheduled, identity, &admission.meter().ctx())
        .map_err(|error| admission.refusal(error))?;
    Schedule::read_canonical_with_budget(
        &encoded,
        identity,
        admission.meter().bounds(),
        admission.meter().storage(),
    )
    .map_err(|error| admission.refusal(error))
}

#[cfg(test)]
mod owner_bound;
#[cfg(test)]
mod tests;
