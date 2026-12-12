// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native source metadata for the existing General region-key owner.

use filament_exact::{Cancel, IntegerDecimalBudget, ObjectReference, Reservation};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyError, TimedSystem};
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;
use fsl_replay_base::probability_certificate::region_key::types::RegionKey;
use fsl_replay_base::probability_certificate::region_key::types::{
    ClaimClock, ClockPlace, Corner, RegionClock,
};
use fsl_replay_base::product_action::ProbabilityProductKey;
use ix_trace_rs::implements;

use super::Position;
use crate::exact_probabilistic::route::{FundedProbability, ProbabilityFunding};

/// Original checked clock identities, retained once for all source frames.
pub(super) struct NativeKeys<'a> {
    caps: &'a [u64],
    scale: u64,
    identities: Vec<Vec<u8>>,
    binding: Option<&'a ObjectReference>,
    activation: Option<&'a ObjectReference>,
    identity_limits: IdentityLimits,
}

impl<'a> NativeKeys<'a> {
    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    pub(super) fn new<'fund>(
        timed: &TimedSystem<'_, '_>,
        (caps, scale): (&'a [u64], u64),
        binding: Option<&'a ObjectReference>,
        activation: Option<&'a ObjectReference>,
        identity_limits: IdentityLimits,
        budget: &mut impl ProbabilityFunding<'fund>,
        cancel: &Cancel,
    ) -> Result<Self, ProbabilityDocumentError> {
        if caps.len() != timed.places().len() || scale == 0 {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        let bytes = caps
            .len()
            .checked_mul(std::mem::size_of::<Vec<u8>>())
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        budget
            .reserve(bytes)
            .map_err(|_| budget.refusal(ModelKeyError::Denied))?;
        let mut identities = Vec::with_capacity(caps.len());
        for place in 0..caps.len() {
            identities.push(
                timed
                    .clock_place_identity_bytes_with_budget(place, identity_limits, budget, cancel)
                    .map_err(|error| budget.refusal(error))?,
            );
        }
        Ok(Self {
            caps,
            scale,
            identities,
            binding,
            activation,
            identity_limits,
        })
    }

    /// Only geometry comes from the producer. Metadata is encoded by its
    /// original native owner under the same caller admission as the key.
    #[implements("FR-196-AC-28", "FR-204-AC-45", "FR-922-AC-14")]
    pub(super) fn key<'fund>(
        &self,
        timed: &TimedSystem<'_, '_>,
        position: &Position,
        budget: &mut impl FundedProbability<'fund>,
        cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        let count = self.caps.len();
        let dimensions = count
            .checked_add(1)
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        let bytes = count
            .checked_mul(std::mem::size_of::<RegionClock>())
            .and_then(|value| {
                dimensions
                    .checked_mul(std::mem::size_of::<u64>() + std::mem::size_of::<ClockPlace>())?
                    .checked_add(value)
            })
            .and_then(|value| std::mem::size_of::<ClaimClock>().checked_add(value))
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        budget
            .reserve(bytes)
            .map_err(|_| budget.refusal(ModelKeyError::Denied))?;
        let work = dimensions
            .checked_mul(dimensions)
            .and_then(|value| u64::try_from(value).ok())
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        budget
            .work(work)
            .map_err(|_| budget.refusal(ModelKeyError::Denied))?;
        let places = position.geometry.region.places();
        let live = &position.geometry.live;
        if places.len() != position.geometry.corner.len()
            || !(places.len() == live.len() || places.len() == live.len() + 1)
        {
            return Err(ProbabilityDocumentError::MalformedMember("clocks"));
        }
        let mut clocks = Vec::with_capacity(count);
        let mut coordinates = Vec::with_capacity(dimensions);
        for (global, cap) in self.caps.iter().copied().enumerate() {
            let (place, corner) = match live.iter().position(|at| *at == global) {
                Some(local) => (places[local], position.geometry.corner[local]),
                None => (ClockPlace::Integer(0), 0),
            };
            clocks.push(RegionClock {
                identity: serde_json::Value::Null,
                cap,
                place,
            });
            coordinates.push(corner);
        }
        let mut claim_clocks = Vec::with_capacity(1);
        if places.len() > live.len() {
            let bound = position
                .geometry
                .region
                .caps()
                .get(live.len())
                .and_then(|cap| cap.checked_sub(1))
                .ok_or(ProbabilityDocumentError::MalformedMember("clocks"))?;
            claim_clocks.push(ClaimClock::Commit {
                bound,
                place: places[live.len()],
            });
            coordinates.push(position.geometry.corner[live.len()]);
        }
        let key = RegionKey {
            binding: None,
            discrete: serde_json::Value::Null,
            unit: serde_json::Value::Null,
            scale: self.scale,
            clocks,
            claim_clocks,
            tail: position.tail,
            monitor: None,
            accumulator: None,
            pending: None,
            corner: Some(Corner {
                coordinates,
                ticks_per_unit: 1,
            }),
        };
        let model = timed
            .system()
            .state_key_bytes_with_budget(&position.model, self.identity_limits, budget, cancel)
            .map_err(|error| budget.refusal(error))?;
        let key = budget
            .general_region_key(
                &key,
                &position.control,
                position.pending.as_ref().map(|(_, bytes)| bytes.as_slice()),
                &model,
                &self.identities,
                self.binding,
                &timed.source().unit_node(),
                self.identity_limits,
            )
            .map_err(|error| budget.refusal(error))?;
        match (self.activation, position.phase) {
            (Some(instance), Some(phase)) => budget
                .activated_product_key(&key, instance, phase, self.identity_limits, cancel)
                .map_err(|error| budget.refusal(error)),
            (None, None) => Ok(key),
            _ => Err(ProbabilityDocumentError::ObjectiveMismatch),
        }
    }
}
