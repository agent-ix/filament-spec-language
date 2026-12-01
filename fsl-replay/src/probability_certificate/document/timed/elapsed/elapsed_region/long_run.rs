// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent General source reconstruction under the original claim context.

mod law_cell;

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{Integer, ObjectReference, Rational};
use fsl_eval::simulation::model::{
    ClockValuation, GuardedStep, ModelSimState, PredicateReading, TimedState, TimedSystem,
};
use fsl_semantics::check::CheckedPredicate;
use ix_trace_rs::implements;
use num_traits::ToPrimitive;
use serde_json::Value;

use crate::probability_certificate::document::timed::region::CheckerRegion;
use crate::probability_certificate::document::{
    ProbabilityDocumentError, ProbabilityDocumentIoLimits,
};
use crate::{
    ActivationPhase, ClaimClock, ClockPlace, Corner, DigitalTail, GeneralLongRunControl,
    ProbabilityProductKey, RegionClock, RegionKey,
};
use law_cell::{unavailable, Budget};

type Error = ProbabilityDocumentError;

/// An actual source region and one closure corner, with only live coordinates.
/// Complete native key encoding restores canonical inactive slots separately.
struct Frame {
    state: ModelSimState,
    live_slots: Vec<usize>,
    region: CheckerRegion,
    corner: Vec<u64>,
    /// The current plan's extra live dimension is always last.
    commit: Option<u64>,
}

impl Frame {
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn initial(
        timed: &TimedSystem<'_, '_>,
        state: &TimedState,
        caps: &[u64],
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        if timed.places().len() != caps.len() || state.clocks().values().len() != caps.len() {
            return Err(unavailable());
        }
        let mut live_slots = Vec::new();
        let mut live_caps = Vec::new();
        let mut values = Vec::new();
        for (slot, place) in timed.places().iter().enumerate() {
            budget.work(1)?;
            if timed.live(place, state.discrete()) {
                let value = state.clocks().get(slot).ok_or_else(unavailable)?;
                if !value.is_zero() {
                    return Err(unavailable());
                }
                live_slots.push(slot);
                live_caps.push(caps[slot]);
                values.push(value.clone());
            }
        }
        budget.retain(live_slots.len().saturating_mul(192))?;
        let region =
            CheckerRegion::from_valuation(&values, &live_caps, 1).ok_or_else(unavailable)?;
        Ok(Self {
            state: state.discrete().clone(),
            corner: vec![0; live_slots.len()],
            live_slots,
            region,
            commit: None,
        })
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn physical(
        &self,
        timed: &TimedSystem<'_, '_>,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<TimedState, Error> {
        budget.work(self.live_slots.len())?;
        budget.retain(
            timed
                .places()
                .len()
                .saturating_add(1)
                .saturating_mul(std::mem::size_of::<Rational>()),
        )?;
        let values = self.region.representative(scale).ok_or_else(unavailable)?;
        let mut clocks = vec![Rational::from_integer(Integer::from(0_u64)); timed.places().len()];
        for (slot, value) in self.live_slots.iter().zip(&values) {
            if !timed.live(
                timed.places().get(*slot).ok_or_else(unavailable)?,
                &self.state,
            ) {
                return Err(unavailable());
            }
            *clocks.get_mut(*slot).ok_or_else(unavailable)? = value.clone();
        }
        Ok(TimedState::new(
            self.state.clone(),
            ClockValuation::new(clocks),
        ))
    }

    /// Every actual operation, including a data/clock no-op, samples P again.
    /// Waiting/accounting/draw stages call no observation reader.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-19")]
    fn observe(
        &self,
        timed: &TimedSystem<'_, '_>,
        predicate: &CheckedPredicate,
        binding: Option<&ObjectReference>,
        active: bool,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        if !active {
            return Ok(false);
        }
        budget.work(1)?;
        let point = self.physical(timed, scale, budget)?;
        let readings = timed
            .claim_readings(&point, &[(predicate, binding)])
            .map_err(|stop| Error::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop))))?;
        let [reading] = readings.as_slice() else {
            return Err(unavailable());
        };
        match reading.at(point.clocks()) {
            PredicateReading::True => Ok(true),
            PredicateReading::False => Ok(false),
            PredicateReading::Undefined { cause, .. } => Err(Error::UndefinedPredicate(cause)),
            PredicateReading::Refused(outcome) => Err(Error::Build(Box::new(
                crate::ExactProbBuildIssue::Predicate(outcome),
            ))),
        }
    }

    /// The source owns both the place identities and the live reindex map.
    /// All old-coordinate selections are completed before reset overrides.
    #[implements("FR-921-AC-33", "FR-922-AC-14", "FSpec-FR-725-AC-19")]
    fn post(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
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
            if !timed.live(place, step.post()) {
                continue;
            }
            let old_slot = carried.get(&slot).copied().unwrap_or(slot);
            sources.push(positions.get(&old_slot).copied());
            resets.push(written.get(&slot).copied());
            live_slots.push(slot);
            live_caps.push(caps[slot]);
        }
        let (region, corner) = self
            .region
            .post_image(&self.corner, &live_caps, &sources, &resets)
            .ok_or_else(unavailable)?;
        Ok(Self {
            state: step.post().clone(),
            live_slots,
            region,
            corner,
            commit: None,
        })
    }

    /// Encode through the existing complete-key owner, with original bindings
    /// and instance phase; a clock discovery index never becomes an identity.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn key(
        &self,
        timed: &TimedSystem<'_, '_>,
        caps: &[u64],
        scale: u64,
        binding: Option<&ObjectReference>,
        activation: Option<(&ObjectReference, ActivationPhase)>,
        control: &GeneralLongRunControl,
        pending: Option<Value>,
        tail: DigitalTail,
        budget: &mut Budget<'_>,
    ) -> Result<ProbabilityProductKey, Error> {
        use crate::probability_certificate::ProbabilityKeyAdmission;
        if caps.len() != timed.places().len() {
            return Err(unavailable());
        }
        budget.work(caps.len())?;
        budget.retain(caps.len().saturating_mul(1024))?;
        let discrete = {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            let bytes = timed
                .system()
                .state_key_bytes_with_budget(
                    &self.state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?;
            serde_json::from_slice(&bytes).map_err(|_| Error::Malformed)?
        };
        let mut clock_rows = Vec::with_capacity(caps.len());
        let mut corner_rows = Vec::with_capacity(
            caps.len()
                .saturating_add(usize::from(self.commit.is_some())),
        );
        let mut identities = BTreeSet::new();
        let places = self.region.places();
        for (slot, source_place) in timed.places().iter().enumerate() {
            let identity = timed.clock_place_identity(slot).ok_or_else(unavailable)?;
            if !identities.insert(identity.clone()) {
                return Err(unavailable());
            }
            let identity = serde_json::from_str(&identity).map_err(|_| Error::Malformed)?;
            let (place, corner) = if timed.live(source_place, &self.state) {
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
                identity,
                cap: caps[slot],
                place,
            });
            corner_rows.push(corner);
        }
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
        let binding = binding
            .map(|reference| {
                let bytes = fsl_eval::simulation::model::reference_canonical_text(reference)
                    .map_err(|_| unavailable())?;
                serde_json::from_str(&bytes).map_err(|_| Error::Malformed)
            })
            .transpose()?;
        let mut key = RegionKey {
            binding,
            discrete,
            unit: serde_json::to_value((
                "declared",
                fsl_foundation::node_wire::NodeId(timed.source().unit_node.clone()),
            ))
            .map_err(|_| Error::Malformed)?,
            scale,
            clocks: clock_rows,
            claim_clocks,
            tail,
            monitor: Some(control.to_json()?),
            accumulator: None,
            pending,
            corner: Some(Corner {
                coordinates: corner_rows,
                ticks_per_unit: 1,
            }),
        }
        .encode()
        .map_err(Error::Graph)?;
        if let Some((instance, phase)) = activation {
            key = key.with_activation(
                instance,
                phase,
                ProbabilityDocumentIoLimits {
                    bytes: budget.limits.bytes,
                    storage_bytes: budget.limits.storage_bytes,
                },
                budget.cancel,
            )?;
        }
        budget.retain(key.as_bytes().len().saturating_mul(4))?;
        Ok(key)
    }
}
