// SPDX-License-Identifier: AGPL-3.0-or-later
//! Joint feasibility of every current proposal before endpoint closure.

use crate::exact_probabilistic::route::ProbabilityFunding;
use filament_exact::{IntegerDecimalBudget, Reservation};
use fsl_eval::simulation::model::ModelKeyError;
#[cfg(test)]
use fsl_replay::ProbabilityKeyAdmission;
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;
use fsl_replay_base::probability_certificate::region_key::types::ClockPlace;
use fsl_replay_base::product_action::Schedule;
use ix_trace_rs::implements;
use num_bigint::BigInt;

use super::super::{close_law_cell, intersect_actual_region, intersect_bound, Geometry, LawCell};
use crate::exact_probabilistic::region::Region;
use crate::zone_check::dbm::{Bound, Dbm};

/// One identity's whole legal proposal region. The native source planner
/// supplies one entry for every current racing Schedule, including losers.
/// A `given` value is an original LCD-scaled delay, before any closure.
pub(super) struct Proposal<'a> {
    pub(super) schedule: &'a Schedule,
    pub(super) region: &'a Region,
    pub(super) tied: bool,
    pub(super) given: Option<u64>,
}

/// Two independent legal proposal times share the same original Ready
/// valuation. Only equality throughout every nonempty joint cell establishes
/// uniqueness; disjoint Ready domains introduce no scheduler choice.
#[implements("FR-204-AC-10", "FR-204-AC-11", "FR-204-AC-45")]
pub(super) fn has_distinct_proposals<'fund>(
    ready: &Geometry,
    windows: &[Region],
    scalar_bits: u64,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<bool, ProbabilityDocumentError> {
    let count = ready.live.len();
    if ready.region.caps().len() != count {
        return Err(ProbabilityDocumentError::MalformedMember("clocks"));
    }
    let first = count
        .checked_add(2)
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    let second = first
        .checked_add(1)
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    let dimensions = second
        .checked_add(1)
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    for (index, left) in windows.iter().enumerate() {
        for right in &windows[index..] {
            reserve_relation(dimensions, count + 1, admission)?;
            let mut origins = Vec::with_capacity(count + 1);
            origins.extend((0..count).map(|at| Some(at + 2)));
            let mut joint = Dbm::universe(dimensions);
            intersect_actual_region(
                &mut joint,
                &ready.region,
                1,
                &origins,
                scalar_bits,
                admission,
            )?;
            for now in [first, second] {
                intersect_bound(
                    &mut joint,
                    1,
                    now,
                    Bound::le(0.into()),
                    scalar_bits,
                    admission,
                )?;
            }
            intersect_proposal_region(
                &mut joint,
                left,
                first,
                1,
                &mut origins,
                scalar_bits,
                admission,
            )?;
            intersect_proposal_region(
                &mut joint,
                right,
                second,
                1,
                &mut origins,
                scalar_bits,
                admission,
            )?;
            if joint.is_empty() {
                continue;
            }
            admission
                .work(2)
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            let equal = [(first, second), (second, first)]
                .into_iter()
                .all(|(from, to)| {
                    matches!(joint.bound(from, to), Ok(Bound::Finite { value, strict: false })
                    if value.sign() == num_bigint::Sign::NoSign)
                });
            if !equal {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

#[implements("FR-196-AC-29", "FR-204-AC-45")]
fn reserve_relation<'fund>(
    dimensions: usize,
    origins: usize,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<(), ProbabilityDocumentError> {
    let bytes = Dbm::buffer_storage_bytes(dimensions)
        .and_then(|matrix| {
            origins
                .checked_mul(std::mem::size_of::<Option<usize>>())?
                .checked_add(matrix)
        })
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    admission
        .work(u64::try_from(dimensions).unwrap_or(u64::MAX))
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    admission
        .reserve(bytes)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))
}

/// Establish one joint strict assignment cell. The original source and all
/// proposal regions use the same unchanged physical origin family. COMMIT,
/// when present, has the source timestamp as its origin.
///
/// `racers` is the complete native current-law inventory, in Schedule order;
/// the proposal list must cover it exactly. Individual feasible winners do
/// not establish that a legal proposal exists for each loser.
#[implements("FR-196-AC-29", "FR-204-AC-45")]
pub(super) fn strict<'fund, 's>(
    (ready, fire_geometry): (&Geometry, &Geometry),
    racers: impl Clone + ExactSizeIterator<Item = &'s Schedule>,
    proposals: &[Proposal<'_>],
    given: &[(Schedule, u64)],
    tie: &[&Schedule],
    scalar_bits: u64,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<Option<Dbm>, ProbabilityDocumentError> {
    let count = ready.live.len();
    let winner = count
        .checked_add(proposals.len())
        .and_then(|value| value.checked_add(2))
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    let dimensions = winner
        .checked_add(1)
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    // The initial matrix and origin indices are constructed here. Closure
    // and endpoint copies admit their own actual buffers when requested.
    reserve_relation(dimensions, count + 1, admission)?;
    if ready.region.caps().len() != count
        || ready.corner.len() != count
        || fire_geometry.live != ready.live
        || racers.len() != proposals.len()
        || proposals.is_empty()
        || tie.is_empty()
        || !racers
            .clone()
            .zip(racers.clone().skip(1))
            .all(|(left, right)| left.as_bytes() < right.as_bytes())
    {
        return Err(ProbabilityDocumentError::MalformedMember("state"));
    }
    let mut expected_given = given.iter();
    let mut expected_tie = tie.iter().copied();
    for (racer, proposal) in racers.zip(proposals) {
        admission
            .work(1)
            .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
        if racer != proposal.schedule {
            return Err(ProbabilityDocumentError::MalformedMember("schedule"));
        }
        if let Some(delay) = proposal.given {
            if !expected_given
                .next()
                .is_some_and(|(schedule, value)| schedule == racer && *value == delay)
            {
                return Err(ProbabilityDocumentError::MalformedMember("state"));
            }
        }
        if proposal.tied && expected_tie.next() != Some(racer) {
            return Err(ProbabilityDocumentError::MalformedMember("state"));
        }
    }
    if expected_given.next().is_some() || expected_tie.next().is_some() {
        return Err(ProbabilityDocumentError::MalformedMember("state"));
    }
    // No absolute timestamp is fixed: a common translation makes every
    // physical origin nonnegative without excluding saturated source ages.
    let source_now = 1;
    let mut origins = Vec::with_capacity(count + 1);
    origins.extend((0..count).map(|at| Some(at + 2)));
    let mut original = Dbm::universe(dimensions);
    intersect_actual_region(
        &mut original,
        &ready.region,
        source_now,
        &origins,
        scalar_bits,
        admission,
    )?;
    intersect_bound(
        &mut original,
        source_now,
        winner,
        Bound::le(0.into()),
        scalar_bits,
        admission,
    )?;
    for (index, proposal) in proposals.iter().enumerate() {
        let now = count + 2 + index;
        intersect_bound(
            &mut original,
            source_now,
            now,
            Bound::le(0.into()),
            scalar_bits,
            admission,
        )?;
        // Membership of the original minimum is fixed strictly before
        // closure. A rounded loser cannot become an original tie.
        intersect_bound(
            &mut original,
            winner,
            now,
            if proposal.tied {
                Bound::le(0.into())
            } else {
                Bound::lt(0.into())
            },
            scalar_bits,
            admission,
        )?;
        if proposal.tied {
            intersect_bound(
                &mut original,
                now,
                winner,
                Bound::le(0.into()),
                scalar_bits,
                admission,
            )?;
        }
        if let Some(delay) = proposal.given {
            intersect_bound(
                &mut original,
                now,
                source_now,
                Bound::le(BigInt::from(delay)),
                scalar_bits,
                admission,
            )?;
            intersect_bound(
                &mut original,
                source_now,
                now,
                Bound::le(-BigInt::from(delay)),
                scalar_bits,
                admission,
            )?;
        }
        intersect_proposal_region(
            &mut original,
            proposal.region,
            now,
            source_now,
            &mut origins,
            scalar_bits,
            admission,
        )?;
    }
    intersect_proposal_region(
        &mut original,
        &fire_geometry.region,
        winner,
        source_now,
        &mut origins,
        scalar_bits,
        admission,
    )?;
    Ok((!original.is_empty()).then_some(original))
}

/// Endpoint admission follows the complete native ordered argument/post law
/// check. The caller must run that check on every branch before this call.
#[implements("FR-196-AC-29", "FR-204-AC-45")]
pub(super) fn finish<'fund>(
    original: &Dbm,
    ready: &Geometry,
    fire_geometry: &Geometry,
    scalar_bits: u64,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<Option<LawCell>, ProbabilityDocumentError> {
    let count = ready.live.len();
    let source_now = 1;
    let winner = original
        .dim()
        .checked_sub(1)
        .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
    let bytes = count
        .checked_add(1)
        .and_then(|count| count.checked_mul(std::mem::size_of::<Option<usize>>()))
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    admission
        .reserve(bytes)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    let mut origins = Vec::with_capacity(count + 1);
    origins.extend((0..count).map(|at| Some(at + 2)));
    let Some(mut closed) = close_law_cell(original, scalar_bits, admission)? else {
        return Ok(None);
    };
    // Corners are constraints on the already established closure only.
    // SAT coordinates are clipped to cap-1 by the region owner; they are
    // not equalities on the original unbounded physical ages.
    intersect_corner(
        &mut closed.bounds,
        &ready.region,
        &ready.corner,
        source_now,
        &origins[..count],
        scalar_bits,
        admission,
    )?;
    if fire_geometry.region.caps().len() == count + 1 {
        origins.push(Some(source_now));
    }
    intersect_corner(
        &mut closed.bounds,
        &fire_geometry.region,
        &fire_geometry.corner,
        winner,
        &origins,
        scalar_bits,
        admission,
    )?;
    Ok((!closed.bounds.is_empty()).then_some(closed))
}

#[implements("FR-196-AC-29", "FR-204-AC-45")]
fn intersect_proposal_region<'fund>(
    cell: &mut Dbm,
    region: &Region,
    now: usize,
    source_now: usize,
    origins: &mut Vec<Option<usize>>,
    scalar_bits: u64,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<(), ProbabilityDocumentError> {
    let physical = origins.len();
    if region.caps().len() == physical + 1 {
        origins.push(Some(source_now));
    } else if region.caps().len() != physical {
        return Err(ProbabilityDocumentError::MalformedMember("clocks"));
    }
    let result = intersect_actual_region(cell, region, now, origins, scalar_bits, admission);
    origins.truncate(physical);
    result
}

#[implements("FR-196-AC-29", "FR-204-AC-45")]
fn intersect_corner<'fund>(
    cell: &mut Dbm,
    region: &Region,
    corner: &[u64],
    now: usize,
    origins: &[Option<usize>],
    scalar_bits: u64,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<(), ProbabilityDocumentError> {
    if corner.len() != origins.len() || corner.len() != region.caps().len() {
        return Err(ProbabilityDocumentError::MalformedMember("clocks"));
    }
    admission
        .work(u64::try_from(corner.len().saturating_mul(corner.len())).unwrap_or(u64::MAX))
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    let corner_bytes = corner
        .len()
        .checked_add(1)
        .and_then(|count| count.checked_mul(corner.len()))
        .and_then(|count| count.checked_mul(std::mem::size_of::<u64>()))
        .and_then(|bytes| {
            corner
                .len()
                .checked_add(1)?
                .checked_mul(std::mem::size_of::<Vec<u64>>())?
                .checked_add(bytes)
        })
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    admission
        .reserve(corner_bytes)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    // The source geometry came from the existing region owner. Check its
    // canonical corner family rather than admitting arbitrary endpoint data.
    if !region.corners().iter().any(|candidate| candidate == corner) {
        return Err(ProbabilityDocumentError::MalformedMember("corner"));
    }
    for ((place, value), origin) in region.places().iter().zip(corner).zip(origins) {
        if matches!(place, ClockPlace::Saturated) {
            continue;
        }
        let origin = origin.ok_or(ProbabilityDocumentError::MalformedMember("clocks"))?;
        intersect_bound(
            cell,
            now,
            origin,
            Bound::le(BigInt::from(*value)),
            scalar_bits,
            admission,
        )?;
        intersect_bound(
            cell,
            origin,
            now,
            Bound::le(-BigInt::from(*value)),
            scalar_bits,
            admission,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Cancel;
    use ix_trace_rs::trace;

    #[trace("FR-204-AC-10", "FR-204-AC-45")]
    #[test]
    fn general_native_proposal_relation_does_not_allocate_its_configured_scalar_ceiling() {
        let ready = Geometry {
            live: vec![0],
            region: Region::of(&[2], &[fsl_replay::ClockPlace::Integer(0)]).unwrap(),
            corner: vec![0],
        };
        let windows = [Region::of(&[2], &[fsl_replay::ClockPlace::Integer(1)]).unwrap()];
        let mut retained = None;
        for scalar_bits in [64, 1 << 20] {
            let cancel = Cancel::new();
            let mut meter =
                crate::exact_probabilistic::unbounded::default_refinement_meter(&cancel);
            let mut storage = 91;
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, 4096, &cancel);
            assert!(
                !has_distinct_proposals(&ready, &windows, scalar_bits, &mut admission).unwrap()
            );
            drop(admission);
            if let Some(previous) = retained {
                assert_eq!(storage, previous);
            }
            retained = Some(storage);
        }
    }
}
