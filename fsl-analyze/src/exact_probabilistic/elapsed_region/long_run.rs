// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-law cells for the producer's General elapsed region construction.
//!
//! Clock regions and difference-bound arithmetic stay in their existing owners.
//! A cell's immutable Fire control records its original race law, including ties
//! that a rounded corner does not preserve as literal endpoint ties.

use filament_exact::{IntegerDecimalBudget, Reservation};
use fsl_eval::simulation::model::{GuardedStep, ModelKeyError, TimedSystem};
use fsl_replay::{
    GeneralLongRunControl, ProbabilityDocumentError, ProbabilityDocumentLimit,
    ProbabilityKeyAdmission,
};
use ix_trace_rs::implements;
use num_bigint::BigInt;

use super::super::super::region::Region;
use crate::zone_check::{Bound, Dbm};

#[path = "long_run/source.rs"]
mod source;

#[path = "long_run/grid.rs"]
mod grid;

pub(crate) use grid::derive as derive_grid;
pub(crate) use grid::Grid;
pub(in crate::exact_probabilistic) use source::original_ready_probabilities;
pub(crate) use source::{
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
    pub(super) fn post(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<Option<Self>, ProbabilityDocumentError> {
        self.post_image(timed, step, caps, scale, false, admission)
    }

    /// Same original post map while an original tie is still being processed.
    /// COMMIT is carried unchanged; an authored operation cannot reset it.
    #[implements("FR-922-AC-14", "FR-196-AC-28", "FR-204-AC-43")]
    pub(super) fn post_committed(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<Option<Self>, ProbabilityDocumentError> {
        self.post_image(timed, step, caps, scale, true, admission)
    }

    #[implements("FR-922-AC-14", "FR-196-AC-28", "FR-204-AC-43")]
    fn post_image(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
        keep_commit: bool,
        admission: &mut ProbabilityKeyAdmission<'_>,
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
                            + 3 * std::mem::size_of::<fsl_replay::ClockPlace>()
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

/// A nonempty original source-law cell's closure, retaining its source label.
pub(super) struct LawCell {
    pub(super) bounds: Dbm,
    #[cfg(test)]
    pub(super) fire: GeneralLongRunControl,
}

/// Intersect one actual region with a timestamp-difference source cell.
/// An age is `now-origin`; the caller's common integral origin shift makes
/// these timestamps nonnegative. Only independently irrelevant saturated
/// coordinates may lack an origin. A corner is deliberately not an input.
#[implements("FR-196-AC-29", "FR-204-AC-45")]
pub(super) fn intersect_actual_region(
    cell: &mut Dbm,
    region: &Region,
    now: usize,
    origins: &[Option<usize>],
    scalar_bits: u64,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<(), ProbabilityDocumentError> {
    if origins.len() != region.caps().len() || now >= cell.dim() {
        return Err(ProbabilityDocumentError::MalformedMember("state"));
    }
    let bytes = origins
        .len()
        .checked_mul(std::mem::size_of::<fsl_replay::ClockPlace>())
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    admission
        .reserve(bytes)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    let places = region.places();
    for (at, (place, origin)) in places.iter().zip(origins).enumerate() {
        let Some(origin) = *origin else {
            if !matches!(place, fsl_replay::ClockPlace::Saturated) {
                return Err(ProbabilityDocumentError::MalformedMember("clocks"));
            }
            continue;
        };
        let mut bound = |left, right, value: Bound| {
            intersect_bound(cell, left, right, value, scalar_bits, admission)
        };
        match *place {
            fsl_replay::ClockPlace::Integer(value) => {
                let value = BigInt::from(value);
                bound(now, origin, Bound::le(value.clone()))?;
                bound(origin, now, Bound::le(-value))?;
            }
            fsl_replay::ClockPlace::Open { integer, .. } => {
                let lower = BigInt::from(integer);
                bound(origin, now, Bound::lt(-&lower))?;
                bound(now, origin, Bound::lt(lower + 1))?;
            }
            fsl_replay::ClockPlace::Saturated => {
                let maximum = region.caps()[at]
                    .checked_sub(1)
                    .ok_or(ProbabilityDocumentError::MalformedMember("clocks"))?;
                bound(origin, now, Bound::lt(-BigInt::from(maximum)))?;
            }
        }
    }
    for (left, place) in places.iter().enumerate() {
        let fsl_replay::ClockPlace::Open {
            integer: a,
            class: rank_a,
        } = *place
        else {
            continue;
        };
        let a_origin = origins[left].ok_or(ProbabilityDocumentError::Malformed)?;
        for (right, place) in places.iter().enumerate().skip(left + 1) {
            let fsl_replay::ClockPlace::Open {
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
pub(super) fn intersect_bound(
    cell: &mut Dbm,
    left: usize,
    right: usize,
    bound: Bound,
    scalar_bits: u64,
    admission: &mut ProbabilityKeyAdmission<'_>,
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
pub(super) fn close_law_cell(
    original: &Dbm,
    fire: GeneralLongRunControl,
    scalar_bits: u64,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<Option<LawCell>, ProbabilityDocumentError> {
    admission
        .work(1)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    if original.is_empty() {
        return Ok(None);
    }
    if !matches!(fire, GeneralLongRunControl::Fire { .. }) {
        return Err(ProbabilityDocumentError::MalformedMember("state"));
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
    Ok(closed.map(|bounds| LawCell {
        bounds,
        #[cfg(test)]
        fire,
    }))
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

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{
        Cancel, EffectiveId, NodeKey, ObjectId, ObjectReference, OriginalDeclarationKey,
        PathSegment, UniverseId,
    };
    use fsl_replay::{DigitalTail, RegionKey, Schedule};
    use ix_trace_rs::trace;
    use serde_json::json;

    fn fire() -> GeneralLongRunControl {
        let unit = NodeKey::new("fixture", vec![PathSegment::Text("ms".into())], 0)
            .expect("unit identity");
        let ready = RegionKey {
            binding: None,
            discrete: serde_json::from_slice(include_bytes!(
                "../../../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
            ))
            .expect("original model key vector"),
            unit: json!([
                "declared",
                fsl_foundation::node_wire::node_key_to_json(&unit).unwrap()
            ]),
            scale: 1,
            clocks: Vec::new(),
            claim_clocks: Vec::new(),
            tail: DigitalTail::Running,
            monitor: Some(
                GeneralLongRunControl::Ready { held: true }
                    .to_json()
                    .unwrap()
                    .into(),
            ),
            accumulator: None,
            pending: None,
            corner: Some(fsl_replay::Corner {
                coordinates: Vec::new(),
                ticks_per_unit: 1,
            }),
        }
        .encode()
        .expect("complete original ready key");
        let receiver = ObjectReference::new(
            UniverseId::new(unit),
            EffectiveId::new(None, OriginalDeclarationKey::new("fixture", "receiver")),
            ObjectId::new("receiver").unwrap(),
        );
        let receiver: serde_json::Value = serde_json::from_str(
            &fsl_eval::simulation::model::reference_canonical_text(&receiver).unwrap(),
        )
        .unwrap();
        let schedule = |name| {
            Schedule::read_canonical(
                &serde_json::to_vec(&json!([{"package":"fixture","node":name},receiver,[]]))
                    .unwrap(),
            )
            .expect("existing Schedule owner")
        };
        GeneralLongRunControl::Fire {
            held: true,
            ready,
            given: vec![(schedule("G"), 1)],
            tie: vec![schedule("F")],
        }
    }

    fn close(original: &Dbm) -> Option<LawCell> {
        let cancel = Cancel::new();
        let mut meter = crate::exact_probabilistic::unbounded::default_refinement_meter(&cancel);
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
        close_law_cell(original, fire(), 64, &mut admission).expect("admitted cell arithmetic")
    }

    #[trace("FR-196-AC-29")]
    #[test]
    fn general_actual_region_typing_precedes_endpoint_closure() {
        use fsl_replay::ClockPlace;
        let source = Region::of(
            &[2, 2],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 2,
                },
            ],
        )
        .unwrap();
        let cancel = Cancel::new();
        let mut meter = crate::exact_probabilistic::unbounded::default_refinement_meter(&cancel);
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
        // Variables are 0, M-x, M-y, source-now=M=1, fire-now.
        let mut root = Dbm::universe(5);
        intersect_bound(&mut root, 3, 0, Bound::le(1.into()), 64, &mut admission).unwrap();
        intersect_bound(&mut root, 0, 3, Bound::le((-1).into()), 64, &mut admission).unwrap();
        intersect_bound(&mut root, 3, 4, Bound::le(0.into()), 64, &mut admission).unwrap();
        intersect_actual_region(
            &mut root,
            &source,
            3,
            &[Some(1), Some(2)],
            64,
            &mut admission,
        )
        .unwrap();
        assert!(!root.is_empty());
        let simultaneous =
            Region::of(&[2, 2], &[ClockPlace::Integer(1), ClockPlace::Integer(1)]).unwrap();
        let mut impossible = root.clone();
        intersect_actual_region(
            &mut impossible,
            &simultaneous,
            4,
            &[Some(1), Some(2)],
            64,
            &mut admission,
        )
        .unwrap();
        assert!(
            impossible.is_empty(),
            "a common closed corner is not a reachable actual region"
        );
        assert!(close_law_cell(&impossible, fire(), 64, &mut admission)
            .unwrap()
            .is_none());
        let first_boundary = Region::of(
            &[2, 2],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Integer(1),
            ],
        )
        .unwrap();
        intersect_actual_region(
            &mut root,
            &first_boundary,
            4,
            &[Some(1), Some(2)],
            64,
            &mut admission,
        )
        .unwrap();
        assert!(
            !root.is_empty(),
            "the actual first clock boundary remains feasible"
        );
        assert!(close_law_cell(&root, fire(), 64, &mut admission)
            .unwrap()
            .is_some());
    }

    #[trace("FR-196-AC-29", "FR-204-AC-45")]
    #[test]
    fn general_actual_region_retains_the_callers_prior_storage_charge() {
        let region = Region::of(&[2], &[fsl_replay::ClockPlace::Integer(0)]).unwrap();
        let cancel = Cancel::new();
        let mut meter = crate::exact_probabilistic::unbounded::default_refinement_meter(&cancel);
        let mut storage = 64;
        let mut cell = Dbm::universe(2);
        let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 64, &cancel);
        assert!(matches!(
            intersect_actual_region(&mut cell, &region, 0, &[Some(1)], 64, &mut admission),
            Err(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound: 64, actual }) if actual > 64
        ));
        assert_eq!(storage, 64);
        assert!(!cell.is_empty());
    }

    #[trace("FR-196-AC-29")]
    #[test]
    fn general_law_closure_does_not_invent_a_simultaneous_guard() {
        // p=M-x and q=M-y retain x<y as q-p<0. Requiring both
        // m-p=1 and m-q=1 contradicts that strict original relation.
        let mut cell = Dbm::universe(4);
        cell.constrain(2, 1, Bound::lt(0.into())).unwrap();
        for origin in [1, 2] {
            cell.constrain(3, origin, Bound::le(1.into())).unwrap();
            cell.constrain(origin, 3, Bound::le((-1).into())).unwrap();
        }
        assert!(cell.is_empty());
        assert!(
            close(&cell).is_none(),
            "an empty strict cell has no legal closure edge"
        );
    }

    #[trace("FR-196-AC-29")]
    #[test]
    fn general_law_closure_keeps_a_strict_free_winner_when_rounding_merges_delays() {
        let mut cell = Dbm::universe(2);
        cell.constrain(0, 1, Bound::lt(0.into())).unwrap();
        cell.constrain(1, 0, Bound::lt(1.into())).unwrap();
        assert!(!cell.is_empty());
        let closed = close(&cell).expect("the original interval is nonempty");
        assert_eq!(closed.bounds.bound(1, 0).unwrap(), &Bound::le(1.into()));
        assert_eq!(closed.bounds.bound(0, 1).unwrap(), &Bound::le(0.into()));
        let GeneralLongRunControl::Fire { given, tie, .. } = closed.fire else {
            panic!("the original source law stays a Fire label");
        };
        assert_eq!(given.len(), 1);
        assert_eq!(given[0].1, 1);
        assert_eq!(tie.len(), 1);
        assert_ne!(
            tie[0], given[0].0,
            "closure cannot recompute a literal endpoint tie"
        );
    }

    #[trace("FR-196-AC-29", "FR-204-AC-45")]
    #[test]
    fn general_native_law_closure_copies_actual_bounds_from_the_original_prefix() {
        let mut original = Dbm::universe(2);
        let large = (BigInt::from(1u8) << 200usize) + BigInt::from(17u8);
        original.constrain(1, 0, Bound::lt(large.clone())).unwrap();
        let expected = original
            .closed_nonempty(|_| Ok::<_, ()>(()))
            .unwrap()
            .unwrap();
        // One 201-bit bound is copied. The pinned native BigInt uses four
        // u64 digits on 64-bit targets and seven u32 digits otherwise.
        let limb_bytes = if cfg!(target_pointer_width = "64") {
            32
        } else {
            28
        };
        let requested = (4 * std::mem::size_of::<Bound>() + limb_bytes) as u64;
        let spent = 137;
        for scalar_bits in [256, 1 << 20] {
            let cancel = Cancel::new();
            let mut meter =
                crate::exact_probabilistic::unbounded::default_refinement_meter(&cancel);
            let mut storage = spent;
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, spent + requested, &cancel);
            let closed = close_law_cell(&original, fire(), scalar_bits, &mut admission)
                .unwrap()
                .unwrap();
            assert_eq!(closed.bounds, expected);
            assert_eq!(
                closed.bounds.bound(1, 0).unwrap(),
                &Bound::le(large.clone())
            );
            assert_eq!(
                storage,
                spent + requested,
                "an unused scalar ceiling is not allocated storage"
            );
        }
        let cancel = Cancel::new();
        let mut meter = crate::exact_probabilistic::unbounded::default_refinement_meter(&cancel);
        let mut storage = spent;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, spent + requested - 1, &cancel);
        assert!(
            matches!(close_law_cell(&original, fire(), 256, &mut admission),
            Err(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, actual })
            if bound == spent + requested - 1 && actual == spent + requested)
        );
        drop(admission);
        assert_eq!(
            storage,
            spent + (4 * std::mem::size_of::<Bound>()) as u64,
            "denying the bound copy retains the matrix's consumed prefix"
        );
        cancel.cancel(filament_exact::CancelCause::Deadline);
        let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 0, &cancel);
        assert!(matches!(
            close_law_cell(&original, fire(), 256, &mut admission),
            Err(ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        ));
    }
}
