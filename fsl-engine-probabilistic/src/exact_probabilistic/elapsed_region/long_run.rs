// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-law cells for the producer's General elapsed region construction.
//!
//! Clock regions and difference-bound arithmetic stay in their existing owners.
//! Native source Fire controls retain the original race law, including ties
//! that a rounded corner does not preserve as literal endpoint ties.

use crate::exact_probabilistic::route::ProbabilityFunding;
use filament_exact::{IntegerDecimalBudget, Reservation};
use fsl_eval::simulation::model::{GuardedStep, ModelKeyError, TimedSystem};
use fsl_replay_base::probability_certificate::document::vocabulary::{
    ProbabilityDocumentError, ProbabilityDocumentLimit,
};
use ix_trace_rs::implements;
use num_bigint::BigInt;

use super::super::super::region::Region;
use crate::zone_check::dbm::{Bound, Dbm};

#[path = "long_run/source.rs"]
mod source;

#[path = "long_run/grid.rs"]
mod grid;

pub use grid::derive as derive_grid;
pub use grid::Grid;
pub(in crate::exact_probabilistic) use source::original_ready_probabilities;
pub use source::{
    collection_work as source_collection_work, every_free_native,
    reserve_capacity as reserve_source_capacity, support_predecessors, Error as SourceError,
    Source, Subject as SourceSubject,
};

/// The current live source coordinates, followed by COMMIT while a plan is
/// active. Absent slots remain part of the complete wire key, but are never
/// fed to the region successor as advancing zero clocks.
#[derive(Clone)]
pub(super) struct Geometry {
    pub(super) live: Vec<usize>,
    pub(super) region: Region,
    pub(super) corner: Vec<u64>,
}

impl Geometry {
    /// Apply the qualified physical operation to the old live family. The
    /// region owner derives the simultaneous image; no concrete corner is
    /// substituted for the actual pre-operation clocks.
    #[implements("FR-922-AC-14", "FR-204-AC-43", "FR-196-AC-29")]
    pub(super) fn post<'fund>(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
        admission: &mut impl ProbabilityFunding<'fund>,
    ) -> Result<Option<Self>, ProbabilityDocumentError> {
        self.post_image(timed, step, caps, scale, false, admission)
    }

    /// Same original post map while an original tie is still being processed.
    /// COMMIT is carried unchanged; an authored operation cannot reset it.
    #[implements("FR-922-AC-14", "FR-196-AC-28", "FR-204-AC-43")]
    pub(super) fn post_committed<'fund>(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
        admission: &mut impl ProbabilityFunding<'fund>,
    ) -> Result<Option<Self>, ProbabilityDocumentError> {
        self.post_image(timed, step, caps, scale, true, admission)
    }

    #[implements("FR-922-AC-14", "FR-196-AC-28", "FR-204-AC-43")]
    fn post_image<'fund>(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
        keep_commit: bool,
        admission: &mut impl ProbabilityFunding<'fund>,
    ) -> Result<Option<Self>, ProbabilityDocumentError> {
        let count = timed.places().len();
        let dimensions = count
            .checked_add(1)
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        if count != caps.len() || scale == 0 || self.corner.len() > dimensions {
            return Err(ProbabilityDocumentError::MalformedMember("clocks"));
        }
        let comparisons = count
            .checked_add(step.carries().len())
            .and_then(|value| value.checked_add(step.resets().len()))
            .and_then(|value| value.checked_mul(count))
            .and_then(|value| {
                dimensions
                    .checked_mul(dimensions)?
                    .checked_mul(8)?
                    .checked_add(value)
            })
            .and_then(|value| u64::try_from(value).ok())
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        admission
            .work(comparisons)
            .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
        // Both old and new closure vertex families are materialized by the
        // region owner, as are its target partition and temporary slot maps.
        let bytes = dimensions
            .checked_mul(dimensions)
            .and_then(|cells| cells.checked_mul(2 * std::mem::size_of::<u64>()))
            .and_then(|value| {
                dimensions
                    .checked_mul(
                        std::mem::size_of::<Region>()
                            + 6 * std::mem::size_of::<usize>()
                            + 4 * std::mem::size_of::<u64>()
                            + 3 * std::mem::size_of::<fsl_replay_base::probability_certificate::region_key::types::ClockPlace>()
                            + std::mem::size_of::<Option<usize>>(),
                    )?
                    .checked_add(value)
            })
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        admission
            .reserve(bytes)
            .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
        let mut live = Vec::new();
        let mut target_caps = Vec::new();
        let mut origins = Vec::new();
        let mut resets = Vec::new();
        for (global, place) in timed.places().iter().enumerate() {
            admission
                .work(1)
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            let cancel = admission.cancel();
            if !timed
                .live_with_budget(
                    place,
                    step.post(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    admission,
                    cancel,
                )
                .map_err(|error| admission.refusal(error))?
            {
                continue;
            }
            let target = live.len();
            live.push(global);
            target_caps.push(caps[global]);
            let old = step
                .carries()
                .iter()
                .rev()
                .find(|(to, _)| *to == global)
                .map_or(global, |(_, from)| *from);
            origins.push(self.live.iter().position(|source| *source == old));
            if let Some((_, value)) = step.resets().iter().rev().find(|(at, _)| *at == global) {
                let Some(value) = super::super::units(value, scale) else {
                    return Err(ProbabilityDocumentError::ObjectiveMismatch);
                };
                resets.push((target, value));
            }
        }
        if keep_commit {
            if self.region.caps().len() != self.live.len() + 1 {
                return Err(ProbabilityDocumentError::MalformedMember("clocks"));
            }
            target_caps.push(self.region.caps()[self.live.len()]);
            origins.push(Some(self.live.len()));
        }
        let Some((region, corner)) =
            self.region
                .post_at_corner(&self.corner, &target_caps, &origins, &resets)
        else {
            return Ok(None);
        };
        Ok(Some(Self {
            live,
            region,
            corner,
        }))
    }
}

/// A nonempty original source-law cell's closed bounds.
pub(super) struct LawCell {
    pub(super) bounds: Dbm,
}

/// Intersect one actual region with a timestamp-difference source cell.
/// An age is `now-origin`; the caller's common integral origin shift makes
/// these timestamps nonnegative. Only independently irrelevant saturated
/// coordinates may lack an origin. A corner is deliberately not an input.
#[implements("FR-196-AC-29", "FR-204-AC-45")]
pub(super) fn intersect_actual_region<'fund>(
    cell: &mut Dbm,
    region: &Region,
    now: usize,
    origins: &[Option<usize>],
    scalar_bits: u64,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<(), ProbabilityDocumentError> {
    if origins.len() != region.caps().len() || now >= cell.dim() {
        return Err(ProbabilityDocumentError::MalformedMember("state"));
    }
    let bytes = origins
        .len()
        .checked_mul(std::mem::size_of::<
            fsl_replay_base::probability_certificate::region_key::types::ClockPlace,
        >())
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    admission
        .reserve(bytes)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    let places = region.places();
    for (at, (place, origin)) in places.iter().zip(origins).enumerate() {
        let Some(origin) = *origin else {
            if !matches!(
                place,
                fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Saturated
            ) {
                return Err(ProbabilityDocumentError::MalformedMember("clocks"));
            }
            continue;
        };
        let mut bound = |left, right, value: Bound| {
            intersect_bound(cell, left, right, value, scalar_bits, admission)
        };
        match *place {
            fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(
                value,
            ) => {
                let value = BigInt::from(value);
                bound(now, origin, Bound::le(value.clone()))?;
                bound(origin, now, Bound::le(-value))?;
            }
            fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open {
                integer,
                ..
            } => {
                let lower = BigInt::from(integer);
                bound(origin, now, Bound::lt(-&lower))?;
                bound(now, origin, Bound::lt(lower + 1))?;
            }
            fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Saturated => {
                let maximum = region.caps()[at]
                    .checked_sub(1)
                    .ok_or(ProbabilityDocumentError::MalformedMember("clocks"))?;
                bound(origin, now, Bound::lt(-BigInt::from(maximum)))?;
            }
        }
    }
    for (left, place) in places.iter().enumerate() {
        let fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open {
            integer: a,
            class: rank_a,
        } = *place
        else {
            continue;
        };
        let a_origin = origins[left].ok_or(ProbabilityDocumentError::Malformed)?;
        for (right, place) in places.iter().enumerate().skip(left + 1) {
            let fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open {
                integer: b,
                class: rank_b,
            } = *place
            else {
                continue;
            };
            let b_origin = origins[right].ok_or(ProbabilityDocumentError::Malformed)?;
            let difference = BigInt::from(a) - BigInt::from(b);
            match rank_a.cmp(&rank_b) {
                std::cmp::Ordering::Less => intersect_bound(
                    cell,
                    b_origin,
                    a_origin,
                    Bound::lt(difference),
                    scalar_bits,
                    admission,
                )?,
                std::cmp::Ordering::Greater => intersect_bound(
                    cell,
                    a_origin,
                    b_origin,
                    Bound::lt(-difference),
                    scalar_bits,
                    admission,
                )?,
                std::cmp::Ordering::Equal => {
                    intersect_bound(
                        cell,
                        b_origin,
                        a_origin,
                        Bound::le(difference.clone()),
                        scalar_bits,
                        admission,
                    )?;
                    intersect_bound(
                        cell,
                        a_origin,
                        b_origin,
                        Bound::le(-difference),
                        scalar_bits,
                        admission,
                    )?;
                }
            }
        }
    }
    Ok(())
}

#[implements("FR-196-AC-29", "FR-204-AC-45")]
pub(super) fn intersect_bound<'fund>(
    cell: &mut Dbm,
    left: usize,
    right: usize,
    bound: Bound,
    scalar_bits: u64,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<(), ProbabilityDocumentError> {
    // Incremental DBM closure inspects a quadratic number of entries. Its
    // canonical output is scanned before another scalar is admitted.
    let work = cell
        .dim()
        .checked_mul(cell.dim())
        .and_then(|value| value.checked_mul(3))
        .and_then(|value| value.checked_add(1))
        .and_then(|value| u64::try_from(value).ok())
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    admission
        .work(work)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    if let Bound::Finite { value, .. } = &bound {
        check_scalar(value.bits(), scalar_bits)?;
    }
    cell.constrain(left, right, bound)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("state"))?;
    for row in 0..cell.dim() {
        for column in 0..cell.dim() {
            if let Bound::Finite { value, .. } = cell
                .bound(row, column)
                .map_err(|_| ProbabilityDocumentError::MalformedMember("state"))?
            {
                check_scalar(value.bits(), scalar_bits)?;
            }
        }
    }
    Ok(())
}

/// Close only an already nonempty strict source cell. The caller derives all
/// original guards, proposal windows and complete draw/post law before this
/// operation; neither the closure nor its corner establishes those premises.
#[implements("FR-196-AC-29", "FR-203-AC-29", "FR-204-AC-45")]
pub(super) fn close_law_cell<'fund>(
    original: &Dbm,
    scalar_bits: u64,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<Option<LawCell>, ProbabilityDocumentError> {
    admission
        .work(1)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    if original.is_empty() {
        return Ok(None);
    }
    let dimension = original.dim();
    let bytes =
        Dbm::buffer_storage_bytes(dimension).ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    admission
        .reserve(bytes)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    let closed = original.closed_nonempty(|bound| -> Result<(), ProbabilityDocumentError> {
        admission
            .work(1)
            .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
        if let Bound::Finite { value, .. } = bound {
            check_scalar(value.bits(), scalar_bits)?;
        }
        let bytes = bound
            .copy_storage_bytes()
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        admission
            .reserve(bytes)
            .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
        Ok(())
    })?;
    Ok(closed.map(|bounds| LawCell { bounds }))
}

#[implements("FR-196-AC-29", "FR-204-AC-45")]
fn check_scalar(actual: u64, bound: u64) -> Result<(), ProbabilityDocumentError> {
    if actual > bound {
        Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::RationalBits,
            bound,
            actual,
        })
    } else {
        Ok(())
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
    tests::run_scenario(name, scenario) || source::run_scenario(name, scenario)
}

#[cfg(feature = "test-support")]
#[path = "long_run_tests.rs"]
mod tests;
