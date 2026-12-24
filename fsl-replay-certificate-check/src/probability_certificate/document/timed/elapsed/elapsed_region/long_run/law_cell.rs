// SPDX-License-Identifier: AGPL-3.0-or-later
//! General elapsed graph law cells use original clocks and retain the minimum label through closure.

#[cfg(test)]
mod causal_assignment;

use crate::probability_certificate::ProbabilityCheck;
use std::collections::BTreeSet;

use filament_checked::model::task::ClockOp;
use filament_exact::{Cancel, Integer, Rational};
use fsl_eval::simulation::model::{ClockValuation, GuardedStep, PlaceConstraint, TimedSystem};
use ix_trace_rs::implements;

use crate::certificate::zone::{Zone, ZoneError};
use crate::probability_certificate::document::timed::region::CheckerRegion;
use crate::probability_certificate::document::{
    ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityDocumentLimits,
};
use crate::{ClockPlace, ProbabilityProductKey};

type Error = ProbabilityDocumentError;

pub(super) fn unavailable() -> Error {
    Error::Build(Box::new(crate::ExactProbBuildIssue::RegionNotBuilt(
        fsl_eval::simulation::model::RegionCause::DelayWeightedFraction,
    )))
}

fn zone_error(_: ZoneError) -> Error {
    unavailable()
}

/// No budget is restarted at a cell, draw, post, region or graph boundary.
pub(super) struct Budget<'a, 'c> {
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) cancel: &'a Cancel,
    pub(super) meter: &'a ProbabilityCheck<'c>,
    pub(super) storage: &'a mut u64,
}

impl Budget<'_, '_> {
    pub(super) fn work(&mut self, amount: usize) -> Result<(), Error> {
        crate::probability_certificate::document::timed::charge_work(
            self.meter,
            self.cancel,
            u64::try_from(amount).unwrap_or(u64::MAX),
        )
    }

    pub(super) fn retain(&mut self, bytes: usize) -> Result<(), Error> {
        crate::probability_certificate::document::timed::reserve_storage(
            self.storage,
            bytes,
            self.limits,
        )
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn initial_states(
        &mut self,
        timed: &TimedSystem<'_, '_>,
    ) -> Result<Vec<fsl_eval::simulation::model::TimedState>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        timed
            .initial_with_budget(
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &admission.meter().ctx(),
            )
            .map_err(|error| admission.expansion_refusal(error))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn state_copy(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        state: &fsl_eval::simulation::model::ModelSimState,
    ) -> Result<fsl_eval::simulation::model::ModelSimState, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        timed
            .system()
            .clone_state_with_budget(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &admission.meter().ctx(),
            )
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn rational_copy(&mut self, value: &Rational) -> Result<Rational, Error> {
        self.meter.copy(value)
    }

    /// `-value`, under the check's bounds.
    pub(super) fn negate(&self, value: &Integer) -> Result<Integer, Error> {
        self.meter
            .integer_arithmetic(filament_exact::IntegerArithmetic::Negate(value))
    }

    /// `left + right`, under the check's bounds.
    pub(super) fn plus(&self, left: &Integer, right: &Integer) -> Result<Integer, Error> {
        self.meter
            .integer_arithmetic(filament_exact::IntegerArithmetic::Add(left, right))
    }

    /// `left - right`, under the check's bounds.
    pub(super) fn minus(&self, left: &Integer, right: &Integer) -> Result<Integer, Error> {
        self.meter
            .integer_arithmetic(filament_exact::IntegerArithmetic::Subtract(left, right))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn step_copy(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
    ) -> Result<GuardedStep, Error> {
        self.work(1)?;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        timed
            .clone_guarded_step_with_budget(
                step,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &admission.meter().ctx(),
            )
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn region_copy(&mut self, region: &CheckerRegion) -> Result<CheckerRegion, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let copy = region
            .clone_with_budget(&admission.meter().ctx())
            .map_err(|error| admission.refusal(error))?;
        self.retain(copy.retained_bytes())?;
        Ok(copy)
    }

    #[implements("FR-204-AC-45")]
    fn zone_copy(&mut self, zone: &Zone) -> Result<Zone, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let copy = zone
            .clone_with_budget(admission.meter())
            .map_err(|error| admission.refusal(error))?;
        self.retain(copy.retained_bytes())?;
        Ok(copy)
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn constrain(
        &mut self,
        zone: &mut Zone,
        left: usize,
        right: usize,
        value: &Integer,
        strict: bool,
    ) -> Result<(), Error> {
        use fsl_eval::simulation::model::ModelKeyError;
        const SHAPE: &str = "zone shape";
        self.work(1)?;
        self.integer(value)?;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        const DENIED: &str = "zone copy storage";
        let meter = admission.meter();
        let result = zone.constrain_with(
            left,
            right,
            (value, strict),
            // The copy the closure step reads is charged only when one is made.
            |zone| {
                admission
                    .reserve(zone.retained_bytes())
                    .map_err(|_| ModelKeyError::Unsupported(DENIED))?;
                zone.clone_with_budget(meter)
            },
            |_| ModelKeyError::Unsupported(SHAPE),
            meter,
        );
        result.map_err(|error| match error {
            ModelKeyError::Unsupported(SHAPE) => unavailable(),
            ModelKeyError::Unsupported(DENIED) => admission.denied(),
            other => admission.refusal(other),
        })
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn universe(&mut self, dim: usize) -> Result<Zone, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let zone = Zone::universe_with_budget(dim, admission.meter())
            .map_err(|error| admission.refusal(error))?;
        self.retain(zone.retained_bytes())?;
        Ok(zone)
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn universe_with_source_origins(
        &mut self,
        dim: usize,
        source_end: usize,
    ) -> Result<Zone, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let zone =
            Zone::universe_with_signed_origins_with_budget(dim, source_end, admission.meter())
                .map_err(|error| admission.refusal(error))?;
        self.retain(zone.retained_bytes())?;
        Ok(zone)
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn reindex(&mut self, zone: &Zone, clocks: &[usize]) -> Result<Zone, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let zone = zone
            .reindex_with_budget(clocks, admission.meter())
            .map_err(|error| admission.refusal(error))?
            .map_err(zone_error)?;
        self.retain(zone.retained_bytes())?;
        Ok(zone)
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn closed_hull(&mut self, zone: &Zone) -> Result<Option<Zone>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let hull = zone
            .nonempty_closed_hull(admission.meter())
            .map_err(|error| admission.refusal(error))?;
        if let Some(hull) = &hull {
            self.retain(hull.retained_bytes())?;
        }
        Ok(hull)
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn bound(
        &mut self,
        zone: &Zone,
        left: usize,
        right: usize,
    ) -> Result<Option<(Integer, bool)>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        zone.bound_with_budget(left, right, admission.meter())
            .map_err(|error| admission.refusal(error))?
            .map_err(zone_error)
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn vector<T>(&mut self, capacity: usize) -> Result<Vec<T>, Error> {
        crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        )
        .vector(capacity)
    }

    /// Grow through the same requested-capacity owner before retaining a new
    /// record. Prior buffers remain charged to this original caller.
    #[implements("FR-204-AC-45")]
    pub(super) fn reserve_vector<T>(
        &mut self,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), Error> {
        self.work(0)?;
        let needed = values
            .len()
            .checked_add(additional)
            .ok_or(Error::KeySizeOverflow)?;
        if needed <= values.capacity() {
            return Ok(());
        }
        let target = values
            .capacity()
            .checked_mul(2)
            .unwrap_or(needed)
            .max(needed);
        self.work(values.len())?;
        let mut enlarged = self.vector(target)?;
        enlarged.append(values);
        *values = enlarged;
        Ok(())
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn copy_slice<T: Copy>(&mut self, source: &[T]) -> Result<Vec<T>, Error> {
        crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        )
        .copy_slice(source)
    }

    /// Copy existing canonical key octets through the original byte owner.
    #[implements("FR-204-AC-45")]
    pub(super) fn key_copy(
        &mut self,
        key: &ProbabilityProductKey,
    ) -> Result<ProbabilityProductKey, Error> {
        let bytes = self.copy_slice::<u8>(key.as_bytes())?;
        Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn invariants(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        state: &fsl_eval::simulation::model::ModelSimState,
    ) -> Result<Vec<PlaceConstraint>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        timed
            .invariants_with_budget(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission.meter().ctx_mut(),
            )
            .map_err(|error| admission.refusal(error))?
            .map_err(|stop| {
                crate::probability_certificate::document::timed::timed_stop_error(self.meter, stop)
            })
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn urgent(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        state: &fsl_eval::simulation::model::ModelSimState,
    ) -> Result<bool, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        timed
            .is_urgent_with_budget(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission.meter().ctx_mut(),
            )
            .map_err(|error| admission.refusal(error))?
            .map_err(|stop| {
                crate::probability_certificate::document::timed::timed_stop_error(self.meter, stop)
            })
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn quiescent(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        state: &fsl_eval::simulation::model::ModelSimState,
    ) -> Result<bool, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        timed
            .is_quiescent_with_budget(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission.meter().ctx_mut(),
            )
            .map_err(|error| admission.refusal(error))?
            .map_err(|stop| {
                crate::probability_certificate::document::timed::timed_stop_error(self.meter, stop)
            })
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn live(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        place: &fsl_eval::simulation::model::ClockPlace,
        state: &fsl_eval::simulation::model::ModelSimState,
    ) -> Result<bool, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        timed
            .live_with_budget(
                place,
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &admission.meter().ctx(),
            )
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn live_places(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        state: &fsl_eval::simulation::model::ModelSimState,
    ) -> Result<Vec<bool>, Error> {
        let len = timed.places().len();
        self.retain(
            len.checked_mul(std::mem::size_of::<bool>())
                .ok_or(Error::KeySizeOverflow)?,
        )?;
        let mut live = Vec::new();
        live.try_reserve_exact(len).map_err(|_| {
            Error::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: len,
            })
        })?;
        for place in timed.places() {
            live.push(self.live(timed, place, state)?);
        }
        Ok(live)
    }

    fn integer(&self, value: &Integer) -> Result<(), Error> {
        if value.magnitude_bits() > self.limits.scalar_bits {
            return Err(crate::probability_certificate::document::exceeded(
                ProbabilityDocumentLimit::RationalBits,
                self.limits.scalar_bits,
                value.magnitude_bits(),
            ));
        }
        Ok(())
    }

    pub(super) fn ticks(&mut self, physical: &Rational, scale: u64) -> Result<Integer, Error> {
        let scaled = crate::probability_certificate::document::arithmetic(
            filament_exact::RationalArithmetic::Multiply(
                physical,
                &self.meter.from_integer(&Integer::from(scale))?,
            ),
            self.meter,
            self.cancel,
        )?;
        crate::probability_certificate::document::check_scalar(&scaled, self.limits)?;
        if !scaled.is_integer() {
            return Err(unavailable());
        }
        self.meter.copy_integer(scaled.numerator())
    }
}

/// A current age before the race, or after zero-time tied operations.
/// Fixed values are integral on the independently established full LCD.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum Age {
    /// The current object does not hold this authenticated clock place.
    Inactive,
    /// At event timestamp t, the age is t minus this old origin coordinate.
    Origin(usize),
    /// An integral source reset at the current physical event.
    Fixed(Integer),
    /// The exact age is forgotten only after comparison/carry cap closure.
    Above(Integer),
}

impl Age {
    #[implements("FR-204-AC-45")]
    fn fork(&self, budget: &mut Budget<'_, '_>) -> Result<Self, Error> {
        budget.work(1)?;
        Ok(match self {
            Self::Inactive => Self::Inactive,
            Self::Origin(origin) => Self::Origin(*origin),
            Self::Fixed(value) => Self::Fixed(Self::copy_integer(value, budget)?),
            Self::Above(value) => Self::Above(Self::copy_integer(value, budget)?),
        })
    }

    #[implements("FR-204-AC-45")]
    fn copy_integer(value: &Integer, budget: &mut Budget<'_, '_>) -> Result<Integer, Error> {
        budget.integer(value)?;
        budget.meter.copy_integer(value)
    }
}

/// One nonnegative-clock DBM. Old origins and all proposal timestamps use
/// the same finite shift. It is never exposed as producer-supplied evidence.
pub(super) struct LawCell {
    relation: Zone,
    shift: u64,
    proposals: Vec<usize>,
    winner: usize,
    /// Original complete minimum set, not a tie inferred after closure.
    original_tie: Vec<usize>,
    /// Immutable all-slot mapping from the original Ready, before any post.
    source_ages: Vec<Age>,
}

struct FractionOrigin {
    origin: usize,
    offset: Integer,
    integer: u64,
    class: u32,
}

impl LawCell {
    /// Build the complete source-region relation, before imposing proposals.
    /// `places` is the original ALL-slot clock order; inactive slots remain
    /// absent from live geometry and have no advancing origin coordinate.
    #[implements(
        "FR-204-AC-45",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    pub(super) fn new(
        region: &CheckerRegion,
        live_slots: &[usize],
        caps: &[u64],
        slot_count: usize,
        racers: usize,
        budget: &mut Budget<'_, '_>,
    ) -> Result<(Self, Vec<Age>), Error> {
        Self::new_with_origins(region, live_slots, caps, slot_count, racers, false, budget)
    }

    /// Preserve every native source identity for actual-fiber checks. The
    /// caller still authenticates Ready and intersects its exact source tuple.
    #[implements(
        "FR-204-AC-45",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    pub(super) fn new_for_actual_ready(
        region: &CheckerRegion,
        live_slots: &[usize],
        caps: &[u64],
        slot_count: usize,
        racers: usize,
        budget: &mut Budget<'_, '_>,
    ) -> Result<(Self, Vec<Age>), Error> {
        Self::new_with_origins(region, live_slots, caps, slot_count, racers, true, budget)
    }

    #[implements(
        "FR-204-AC-45",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    fn new_with_origins(
        region: &CheckerRegion,
        live_slots: &[usize],
        caps: &[u64],
        slot_count: usize,
        racers: usize,
        preserve_saturated: bool,
        budget: &mut Budget<'_, '_>,
    ) -> Result<(Self, Vec<Age>), Error> {
        budget.work(caps.len())?;
        budget.retain(caps.len().saturating_mul(128))?;
        let places = region.places();
        if live_slots.len() != places.len()
            || caps.len() != places.len()
            || CheckerRegion::from_places(caps, &places).as_ref() != Some(region)
            || caps.contains(&0)
        {
            return Err(unavailable());
        }
        let mut slots = BTreeSet::new();
        for slot in live_slots {
            budget.work(1)?;
            if *slot >= slot_count || !slots.insert(*slot) {
                return Err(unavailable());
            }
        }
        let shift = caps.iter().copied().max().unwrap_or(1);
        let unsaturated = places
            .iter()
            .filter(|place| preserve_saturated || **place != ClockPlace::Saturated)
            .count();
        let first_proposal = unsaturated.checked_add(1).ok_or(Error::KeySizeOverflow)?;
        let winner = first_proposal
            .checked_add(racers)
            .ok_or(Error::KeySizeOverflow)?;
        let dim = winner.checked_add(1).ok_or(Error::KeySizeOverflow)?;
        budget.retain(slot_count.saturating_mul(std::mem::size_of::<Age>()))?;
        budget.retain(racers.saturating_mul(std::mem::size_of::<usize>()))?;
        let mut cell = Self {
            relation: if preserve_saturated {
                budget.universe_with_source_origins(dim, first_proposal)?
            } else {
                budget.universe(dim)?
            },
            shift,
            proposals: (first_proposal..winner).collect(),
            winner,
            original_tie: Vec::new(),
            source_ages: Vec::new(),
        };
        let mut ages = budget.vector(slot_count)?;
        ages.resize_with(slot_count, || Age::Inactive);
        let mut next = 1;
        for ((slot, place), cap) in live_slots.iter().zip(&places).zip(caps) {
            budget.work(1)?;
            let age = match *place {
                ClockPlace::Saturated if preserve_saturated => {
                    let origin = next;
                    next += 1;
                    let upper = shift.checked_sub(cap - 1).ok_or_else(unavailable)?;
                    cell.bound(origin, 0, &Integer::from(upper), true, budget)?;
                    Age::Origin(origin)
                }
                ClockPlace::Saturated => Age::Above(Integer::from(cap - 1)),
                ClockPlace::Integer(integer) => {
                    let origin = next;
                    next += 1;
                    let value = shift.checked_sub(integer).ok_or_else(unavailable)?;
                    cell.equal_constant(origin, &Integer::from(value), budget)?;
                    Age::Origin(origin)
                }
                ClockPlace::Open { integer, .. } => {
                    let origin = next;
                    next += 1;
                    let upper = shift.checked_sub(integer).ok_or_else(unavailable)?;
                    let lower = upper.checked_sub(1).ok_or_else(unavailable)?;
                    cell.bound(origin, 0, &Integer::from(upper), true, budget)?;
                    cell.bound(
                        0,
                        origin,
                        &budget.negate(&Integer::from(lower))?,
                        true,
                        budget,
                    )?;
                    Age::Origin(origin)
                }
            };
            *ages.get_mut(*slot).ok_or_else(unavailable)? = age;
        }
        for (left, left_place) in places.iter().enumerate() {
            let ClockPlace::Open {
                integer: li,
                class: lc,
            } = left_place
            else {
                continue;
            };
            let left_origin = match ages.get(live_slots[left]) {
                Some(Age::Origin(origin)) => *origin,
                _ => return Err(unavailable()),
            };
            for (right, right_place) in places.iter().enumerate().skip(left + 1) {
                let ClockPlace::Open {
                    integer: ri,
                    class: rc,
                } = right_place
                else {
                    continue;
                };
                let right_origin = match ages.get(live_slots[right]) {
                    Some(Age::Origin(origin)) => *origin,
                    _ => return Err(unavailable()),
                };
                cell.fraction_order(
                    &FractionOrigin {
                        origin: left_origin,
                        offset: Integer::from(0_u64),
                        integer: *li,
                        class: *lc,
                    },
                    &FractionOrigin {
                        origin: right_origin,
                        offset: Integer::from(0_u64),
                        integer: *ri,
                        class: *rc,
                    },
                    budget,
                )?;
            }
        }
        let shift_value = budget.negate(&Integer::from(shift))?;
        cell.bound(0, winner, &shift_value, false, budget)?;
        for proposal in cell.proposals.clone() {
            cell.bound(0, proposal, &shift_value, false, budget)?;
        }
        cell.source_ages = Self::fork_ages(&ages, budget)?;
        Ok((cell, ages))
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn bound(
        &mut self,
        left: usize,
        right: usize,
        value: &Integer,
        strict: bool,
        budget: &mut Budget<'_, '_>,
    ) -> Result<(), Error> {
        budget.constrain(&mut self.relation, left, right, value, strict)
    }

    fn equal_constant(
        &mut self,
        clock: usize,
        value: &Integer,
        budget: &mut Budget<'_, '_>,
    ) -> Result<(), Error> {
        self.bound(clock, 0, value, false, budget)?;
        self.bound(0, clock, &budget.negate(value)?, false, budget)
    }

    fn fraction_order(
        &mut self,
        left: &FractionOrigin,
        right: &FractionOrigin,
        budget: &mut Budget<'_, '_>,
    ) -> Result<(), Error> {
        let value = budget.minus(
            &budget.plus(
                &budget.minus(&Integer::from(left.integer), &Integer::from(right.integer))?,
                &left.offset,
            )?,
            &right.offset,
        )?;
        match left.class.cmp(&right.class) {
            std::cmp::Ordering::Less => self.bound(right.origin, left.origin, &value, true, budget),
            std::cmp::Ordering::Greater => self.bound(
                left.origin,
                right.origin,
                &budget.negate(&value)?,
                true,
                budget,
            ),
            std::cmp::Ordering::Equal => {
                self.bound(right.origin, left.origin, &value, false, budget)?;
                self.bound(
                    left.origin,
                    right.origin,
                    &budget.negate(&value)?,
                    false,
                    budget,
                )
            }
        }
    }

    /// Intersect the WHOLE physical pre-fire ordinary region, including the
    /// joint fraction order of model ages and the original plan's COMMIT.
    /// No closure corner is used as a source guard witness.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    pub(super) fn prefire_region(
        &mut self,
        target: &CheckerRegion,
        live_slots: &[usize],
        live_caps: &[u64],
        ages: &[Age],
        commit_bound: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        self.region_at(
            None,
            target,
            live_slots,
            live_caps,
            ages,
            commit_bound,
            budget,
        )
    }

    /// Restrict the same complete source relation at the winner or one original
    /// proposal timestamp, retaining every model/timer fractional ordering.
    #[allow(
        clippy::too_many_arguments,
        reason = "The existing source region combines its native geometry, ages, timestamp and caller."
    )]
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    pub(super) fn region_at(
        &mut self,
        racer: Option<usize>,
        target: &CheckerRegion,
        live_slots: &[usize],
        live_caps: &[u64],
        ages: &[Age],
        timer_bound: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        let timestamp = match racer {
            Some(racer) => *self.proposals.get(racer).ok_or_else(unavailable)?,
            None => self.winner,
        };
        let count = live_slots
            .len()
            .checked_add(1)
            .ok_or(Error::KeySizeOverflow)?;
        if live_caps.len() != count {
            return Err(unavailable());
        }
        budget.work(count)?;
        budget.retain(count.saturating_mul(192))?;
        let places = target.places();
        if places.len() != count
            || CheckerRegion::from_places(live_caps, &places).as_ref() != Some(target)
            || live_caps.last().copied() != timer_bound.checked_add(1)
        {
            return Err(unavailable());
        }
        let mut fractions = Vec::new();
        for (coordinate, (place, cap)) in places.iter().zip(live_caps).enumerate() {
            let (age, offset) = if coordinate == live_slots.len() {
                (Age::Origin(0), Integer::from(self.shift))
            } else {
                (
                    ages.get(*live_slots.get(coordinate).ok_or_else(unavailable)?)
                        .ok_or_else(unavailable)?
                        .fork(budget)?,
                    Integer::from(0_u64),
                )
            };
            let (integer, class) = match *place {
                ClockPlace::Integer(value) => {
                    if !self.age_constraint(
                        timestamp,
                        &age,
                        ClockOp::Equal,
                        &budget.plus(&Integer::from(value), &offset)?,
                        budget,
                    )? {
                        return Ok(false);
                    }
                    (value, 0)
                }
                ClockPlace::Open { integer, class } => {
                    let lower = budget.plus(&Integer::from(integer), &offset)?;
                    if !self.age_constraint(timestamp, &age, ClockOp::Greater, &lower, budget)?
                        || !self.age_constraint(
                            timestamp,
                            &age,
                            ClockOp::Less,
                            &budget.plus(&lower, &Integer::from(1_u64))?,
                            budget,
                        )?
                    {
                        return Ok(false);
                    }
                    (integer, class)
                }
                ClockPlace::Saturated => {
                    if !self.age_constraint(
                        timestamp,
                        &age,
                        ClockOp::Greater,
                        &budget.plus(
                            &Integer::from(cap.checked_sub(1).ok_or_else(unavailable)?),
                            &offset,
                        )?,
                        budget,
                    )? {
                        return Ok(false);
                    }
                    continue;
                }
            };
            if class > 0 {
                let Age::Origin(origin) = age else {
                    return Err(unavailable());
                };
                fractions.push(FractionOrigin {
                    origin,
                    offset,
                    integer,
                    class,
                });
            }
        }
        for (left, first) in fractions.iter().enumerate() {
            for second in fractions.iter().skip(left + 1) {
                self.fraction_order(first, second, budget)?;
            }
        }
        Ok(!self.relation.is_empty())
    }

    /// Conjoin a joint proposal relation without changing the original minimum
    /// label. Equal closure endpoints do not relax a strict supplied order.
    #[implements(
        "FR-204-AC-11",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    #[cfg(test)]
    pub(super) fn proposal_order(
        &mut self,
        left: usize,
        right: usize,
        ordering: std::cmp::Ordering,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        let left = *self.proposals.get(left).ok_or_else(unavailable)?;
        let right = *self.proposals.get(right).ok_or_else(unavailable)?;
        let op = match ordering {
            std::cmp::Ordering::Less => ClockOp::Less,
            std::cmp::Ordering::Equal => ClockOp::Equal,
            std::cmp::Ordering::Greater => ClockOp::Greater,
        };
        self.comparison(left, right, op, &Integer::from(0_u64), budget)?;
        Ok(!self.relation.is_empty())
    }

    /// Test both proposal choices against the SAME original origins. Empty
    /// overlaps are irrelevant; every nonempty overlap must force equality.
    #[implements("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
    pub(super) fn same_unique_proposal(
        &self,
        other: &Self,
        racer: usize,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        if self.shift != other.shift
            || self.proposals != other.proposals
            || self.proposals.len() != 1
            || racer != 0
        {
            return Err(unavailable());
        }
        let proposal = self.proposals[0];
        // windows() never constrains winner beyond its original lower bound.
        // Reusing that existing free coordinate keeps a second independent
        // proposal; original source coordinates keep their identities.
        let second = self.winner;
        if second != proposal + 1 || self.relation.dim() != second + 1 {
            return Err(unavailable());
        }
        budget.retain(
            self.relation
                .dim()
                .saturating_mul(std::mem::size_of::<usize>()),
        )?;
        let mut swap = (0..self.relation.dim()).collect::<Vec<_>>();
        swap.swap(proposal, second);
        let other = budget.reindex(&other.relation, &swap)?;
        let mut combined = self.fork(budget)?;
        for left in 0..other.dim() {
            for right in 0..other.dim() {
                budget.work(1)?;
                if let Some((value, strict)) = budget.bound(&other, left, right)? {
                    combined.bound(left, right, &value, strict, budget)?;
                }
            }
        }
        if combined.relation.is_empty() {
            return Ok(true);
        }
        let zero = Integer::from(0_u64);
        Ok(budget.bound(&combined.relation, proposal, second)?
            == Some((budget.meter.copy_integer(&zero)?, false))
            && budget.bound(&combined.relation, second, proposal)? == Some((zero, false)))
    }

    /// The entire public vector is fixed before a free assignment cell is selected.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    pub(super) fn given(
        &mut self,
        racer: usize,
        ticks: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<(), Error> {
        let timestamp = budget.plus(&Integer::from(self.shift), &Integer::from(ticks))?;
        let proposal = *self.proposals.get(racer).ok_or_else(unavailable)?;
        self.equal_constant(proposal, &timestamp, budget)
    }

    /// Keep every original identity, including nonwinning proposals. Equal
    /// rounded endpoints never cause this label to be recomputed.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    pub(super) fn minimum(
        &mut self,
        tied: &[usize],
        budget: &mut Budget<'_, '_>,
    ) -> Result<(), Error> {
        if !self.original_tie.is_empty()
            || tied.is_empty()
            || tied.windows(2).any(|pair| pair[0] >= pair[1])
            || tied.iter().any(|racer| *racer >= self.proposals.len())
        {
            return Err(unavailable());
        }
        budget.retain(tied.len().saturating_mul(std::mem::size_of::<usize>()))?;
        self.original_tie = tied.to_vec();
        for (racer, proposal) in self.proposals.clone().into_iter().enumerate() {
            if tied.binary_search(&racer).is_ok() {
                self.bound(proposal, self.winner, &Integer::from(0_u64), false, budget)?;
                self.bound(self.winner, proposal, &Integer::from(0_u64), false, budget)?;
            } else {
                self.bound(self.winner, proposal, &Integer::from(0_u64), true, budget)?;
            }
        }
        Ok(())
    }

    fn comparison(
        &mut self,
        left: usize,
        right: usize,
        op: ClockOp,
        value: &Integer,
        budget: &mut Budget<'_, '_>,
    ) -> Result<(), Error> {
        match op {
            ClockOp::Less => self.bound(left, right, value, true, budget),
            ClockOp::LessOrEqual => self.bound(left, right, value, false, budget),
            ClockOp::Greater => self.bound(right, left, &budget.negate(value)?, true, budget),
            ClockOp::GreaterOrEqual => {
                self.bound(right, left, &budget.negate(value)?, false, budget)
            }
            ClockOp::Equal => {
                self.bound(left, right, value, false, budget)?;
                self.bound(right, left, &budget.negate(value)?, false, budget)
            }
        }
    }

    fn age_constraint(
        &mut self,
        timestamp: usize,
        age: &Age,
        op: ClockOp,
        value: &Integer,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        match age {
            Age::Origin(origin) => {
                self.comparison(timestamp, *origin, op, value, budget)?;
                Ok(!self.relation.is_empty())
            }
            Age::Fixed(age) => Ok(compare(age, op, value)),
            Age::Above(lower) if value <= lower => {
                Ok(matches!(op, ClockOp::Greater | ClockOp::GreaterOrEqual))
            }
            Age::Above(_) | Age::Inactive => Err(unavailable()),
        }
    }

    /// Read actual source guard/post-invariant atoms, never corner enabledness.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub(super) fn constraints(
        &mut self,
        racer: Option<usize>,
        ages: &[Age],
        constraints: &[PlaceConstraint],
        scale: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        let timestamp = self.timestamp(racer)?;
        for constraint in constraints {
            if !self.constraint_at(timestamp, ages, constraint, constraint.op(), scale, budget)? {
                return Ok(false);
            }
        }
        Ok(!self.relation.is_empty())
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn timestamp(&self, racer: Option<usize>) -> Result<usize, Error> {
        match racer {
            Some(racer) => self.proposals.get(racer).copied().ok_or_else(unavailable),
            None => Ok(self.winner),
        }
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn constraint_at(
        &mut self,
        timestamp: usize,
        ages: &[Age],
        atom: &PlaceConstraint,
        op: ClockOp,
        scale: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        budget.work(1)?;
        let age = ages.get(atom.place()).ok_or_else(unavailable)?;
        let value = budget.ticks(atom.bound(), scale)?;
        self.age_constraint(timestamp, age, op, &value, budget)
    }

    /// COMMIT remains in live geometry, including a Free-only winner whose
    /// closure reaches the least Given endpoint.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[cfg(test)]
    pub(super) fn commit_region(
        &mut self,
        place: ClockPlace,
        bound: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        let origin = budget.meter.copy_integer(&Integer::from(self.shift))?;
        match place {
            ClockPlace::Integer(value) => {
                let endpoint = budget.plus(&origin, &Integer::from(value))?;
                self.equal_constant(self.winner, &endpoint, budget)?
            }
            ClockPlace::Open { integer, .. } => {
                let next = budget.plus(&Integer::from(integer), &Integer::from(1_u64))?;
                let upper = budget.plus(&origin, &next)?;
                self.bound(self.winner, 0, &upper, true, budget)?;
                let lower = budget.plus(&origin, &Integer::from(integer))?;
                let lower = budget.negate(&lower)?;
                self.bound(0, self.winner, &lower, true, budget)?;
            }
            ClockPlace::Saturated => {
                let lower = budget.plus(&origin, &Integer::from(bound))?;
                let lower = budget.negate(&lower)?;
                self.bound(0, self.winner, &lower, true, budget)?;
            }
        }
        Ok(!self.relation.is_empty())
    }

    /// Partition on one original guard/post atom. Equality's false side has
    /// two disjoint strict cells; no branch is relaxed to recover feasibility.
    /// The source tree supplies EVERY atom before it reads the resulting law.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FR-204-AC-45")]
    #[cfg(test)]
    pub(super) fn split_atom(
        &self,
        racer: Option<usize>,
        ages: &[Age],
        atom: &PlaceConstraint,
        scale: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Vec<(bool, Self)>, Error> {
        let mut original = self;
        Self::split_atom_with(
            &mut original,
            racer,
            ages,
            atom,
            scale,
            budget,
            |cell, _, budget| cell.fork(budget),
        )
    }

    /// Consume an original cell into its final partition; independent sibling
    /// relations still fork through the same native owner.
    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub(super) fn split_atom_owned(
        self,
        racer: Option<usize>,
        ages: &[Age],
        atom: &PlaceConstraint,
        scale: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Vec<(bool, Self)>, Error> {
        let mut original = Some(self);
        Self::split_atom_with(
            &mut original,
            racer,
            ages,
            atom,
            scale,
            budget,
            |original, last, budget| {
                if last {
                    original.take().ok_or_else(unavailable)
                } else {
                    original.as_ref().ok_or_else(unavailable)?.fork(budget)
                }
            },
        )
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn split_atom_with<C>(
        context: &mut C,
        racer: Option<usize>,
        ages: &[Age],
        atom: &PlaceConstraint,
        scale: u64,
        budget: &mut Budget<'_, '_>,
        mut branch: impl FnMut(&mut C, bool, &mut Budget<'_, '_>) -> Result<Self, Error>,
    ) -> Result<Vec<(bool, Self)>, Error> {
        let negative: &[ClockOp] = match atom.op() {
            ClockOp::Less => &[ClockOp::GreaterOrEqual],
            ClockOp::LessOrEqual => &[ClockOp::Greater],
            ClockOp::Greater => &[ClockOp::LessOrEqual],
            ClockOp::GreaterOrEqual => &[ClockOp::Less],
            ClockOp::Equal => &[ClockOp::Less, ClockOp::Greater],
        };
        let mut result = budget.vector(negative.len() + 1)?;
        for (index, (truth, op)) in std::iter::once((true, atom.op()))
            .chain(negative.iter().map(|op| (false, *op)))
            .enumerate()
        {
            let mut branch = branch(context, index == negative.len(), budget)?;
            let timestamp = branch.timestamp(racer)?;
            if branch.constraint_at(timestamp, ages, atom, op, scale, budget)? {
                result.push((truth, branch));
            }
        }
        Ok(result)
    }

    /// Partition equality of native clock images at the same event. Forgotten
    /// saturated values need source provenance; their equality is not inferred.
    #[implements(
        "FR-204-AC-20",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-18",
        "FSpec-FR-725-AC-20",
        "FR-204-AC-45"
    )]
    #[cfg(test)]
    pub(super) fn split_age_equality(
        &self,
        left: &Age,
        right: &Age,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Vec<(bool, Self)>, Error> {
        let mut result = budget.vector(3)?;
        for (truth, op) in [
            (true, ClockOp::Equal),
            (false, ClockOp::Less),
            (false, ClockOp::Greater),
        ] {
            budget.work(1)?;
            let mut branch = self.fork(budget)?;
            let holds = branch.age_comparison(left, right, op, budget)?;
            if holds {
                result.push((truth, branch));
            }
        }
        Ok(result)
    }

    /// Intersect only the native equality side required by post equivalence.
    /// Enabledness partitions retain their complete false sides separately.
    #[implements(
        "FR-204-AC-45",
        "FR-204-AC-20",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-18",
        "FSpec-FR-725-AC-20"
    )]
    pub(super) fn constrain_age_equality(
        &mut self,
        left: &Age,
        right: &Age,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        budget.work(1)?;
        self.age_comparison(left, right, ClockOp::Equal, budget)
    }

    #[implements(
        "FR-204-AC-45",
        "FR-204-AC-20",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-18",
        "FSpec-FR-725-AC-20"
    )]
    fn age_comparison(
        &mut self,
        left: &Age,
        right: &Age,
        op: ClockOp,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        match (left, right) {
            (Age::Origin(left), Age::Origin(right)) => {
                self.comparison(*right, *left, op, &Integer::from(0_u64), budget)?;
                Ok(!self.relation.is_empty())
            }
            (Age::Origin(_), Age::Fixed(value)) => {
                self.age_constraint(self.winner, left, op, value, budget)
            }
            (Age::Fixed(value), Age::Origin(_)) => {
                let reverse = match op {
                    ClockOp::Less => ClockOp::Greater,
                    ClockOp::Equal => ClockOp::Equal,
                    ClockOp::Greater => ClockOp::Less,
                    ClockOp::LessOrEqual | ClockOp::GreaterOrEqual => return Err(unavailable()),
                };
                self.age_constraint(self.winner, right, reverse, value, budget)
            }
            (Age::Fixed(left), Age::Fixed(right)) => Ok(compare(left, op, right)),
            (Age::Above(_) | Age::Inactive, _) | (_, Age::Above(_) | Age::Inactive) => {
                Err(unavailable())
            }
        }
    }

    /// Closure is available only after every whole strict source condition
    /// has been conjoined. This creates no probability law or new minimum set.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    pub(super) fn close_lawful(
        &self,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Option<ClosedCell>, Error> {
        budget.work(1)?;
        if self.relation.is_empty() || self.original_tie.is_empty() {
            return Ok(None);
        }
        let dim = self.relation.dim();
        let Some(relation) = budget.closed_hull(&self.relation)? else {
            return Ok(None);
        };
        for left in 0..dim {
            for right in 0..dim {
                let entry = budget.bound(&relation, left, right)?;
                if let Some((bound, _)) = &entry {
                    budget.integer(bound)?;
                }
            }
        }
        budget.retain(
            self.original_tie
                .len()
                .saturating_mul(std::mem::size_of::<usize>()),
        )?;
        Ok(Some(ClosedCell {
            relation,
            #[cfg(test)]
            original_tie: self.original_tie.clone(),
        }))
    }

    // Insert in the existing LawCell impl.
    /// Check whole-source-region feasibility by exact DBM projection, rather
    /// than treating one concrete representative as an availability witness.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    pub(super) fn covers_ready(
        &self,
        region: &CheckerRegion,
        live_slots: &[usize],
        live_caps: &[u64],
        slot_count: usize,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        if self.relation.is_empty() {
            return Ok(false);
        }
        let (source, _) = Self::new(
            region,
            live_slots,
            live_caps,
            slot_count,
            self.proposals.len(),
            budget,
        )?;
        let dim = self.proposals.first().copied().unwrap_or(self.winner);
        let source_dim = source.proposals.first().copied().unwrap_or(source.winner);
        if self.shift != source.shift || dim != source_dim {
            return Err(unavailable());
        }
        budget.retain(dim.saturating_mul(std::mem::size_of::<usize>()))?;
        let origins = (0..dim).collect::<Vec<_>>();
        let actual = budget.reindex(&self.relation, &origins)?;
        let whole = budget.reindex(&source.relation, &origins)?;
        budget.work(dim.saturating_mul(dim))?;
        actual.includes(&whole).map_err(zone_error)
    }

    /// Fix only the original Ready origins in the strict source relation.
    /// The winner and every proposal remain existential, including before a
    /// minimum has been selected. The caller authenticates the same original
    /// model, slot/presence family and physical-unit grid used by this cell.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18", "FR-204-AC-45")]
    pub(super) fn contains_ready(
        &self,
        ready: &ClockValuation,
        scale: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        self.contains_ready_projection(ready, None, scale, budget)
    }

    /// Exact fiber membership in this canonical STRICT original relation.
    /// Old origins and winner are fixed jointly; every other proposal stays
    /// existential. Canonical DBM projection retains precisely the bounds
    /// between fixed coordinates, including their strictness.
    ///
    /// The caller authenticates the original slot/presence family and supplies
    /// the same physical-unit grid scale used to construct the source law.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18", "FR-204-AC-45")]
    pub(super) fn contains_ready_fire(
        &self,
        ready: &ClockValuation,
        elapsed: &Rational,
        scale: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        self.contains_ready_projection(ready, Some(elapsed), scale, budget)
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18", "FR-204-AC-45")]
    fn contains_ready_projection(
        &self,
        ready: &ClockValuation,
        elapsed: Option<&Rational>,
        scale: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        let Some(fixed) = self.ready_projection(ready, elapsed, scale, budget)? else {
            return Ok(false);
        };
        self.contains_projection_bounds(&fixed, budget)
    }

    /// Derive the existing fixed Ready coordinates once for a causal episode.
    /// Reuse is confined to this cell lineage's immutable source mapping,
    /// original physical Ready clocks and scale, never a later post frame.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18", "FR-204-AC-45")]
    pub(super) fn ready_projection(
        &self,
        ready: &ClockValuation,
        elapsed: Option<&Rational>,
        scale: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Option<Vec<(usize, Rational)>>, Error> {
        budget.work(1)?;
        if self.relation.is_empty()
            || (elapsed.is_some() && self.original_tie.is_empty())
            || scale == 0
        {
            return Ok(None);
        }
        if ready.values().len() != self.source_ages.len() {
            return Err(unavailable());
        }
        if let Some(elapsed) = elapsed {
            crate::probability_certificate::document::check_scalar(elapsed, budget.limits)?;
            if elapsed.numerator().is_negative() {
                return Ok(None);
            }
        }
        let first_proposal = self.proposals.first().copied().unwrap_or(self.winner);
        let capacity = first_proposal
            .checked_add(usize::from(elapsed.is_some()))
            .ok_or(Error::KeySizeOverflow)?;
        let zero = budget.meter.integer(0)?;
        let scale = budget.meter.from_integer(&Integer::from(scale))?;
        let shift = budget.meter.from_integer(&Integer::from(self.shift))?;
        crate::probability_certificate::document::check_scalar(&scale, budget.limits)?;
        crate::probability_certificate::document::check_scalar(&shift, budget.limits)?;
        let mut fixed = budget.vector(capacity)?;
        fixed.push((0, zero));
        let mut fixed_origins = 0;
        for (age, value) in self.source_ages.iter().zip(ready.values()) {
            budget.work(1)?;
            if matches!(age, Age::Inactive) {
                continue;
            }
            crate::probability_certificate::document::check_scalar(value, budget.limits)?;
            if value.numerator().is_negative() {
                return Ok(None);
            }
            let scaled = Self::membership_arithmetic(
                filament_exact::RationalArithmetic::Multiply(value, &scale),
                budget,
            )?;
            match age {
                Age::Origin(origin) => {
                    if *origin == 0 || *origin >= first_proposal {
                        return Err(unavailable());
                    }
                    let value = Self::membership_arithmetic(
                        filament_exact::RationalArithmetic::Subtract(&shift, &scaled),
                        budget,
                    )?;
                    fixed.push((*origin, value));
                    fixed_origins += 1;
                }
                Age::Above(lower) => {
                    let lower = budget
                        .meter
                        .from_integer(&Age::copy_integer(lower, budget)?)?;
                    let difference = Self::membership_arithmetic(
                        filament_exact::RationalArithmetic::Subtract(&scaled, &lower),
                        budget,
                    )?;
                    if difference.numerator().is_negative() || difference.is_zero() {
                        return Ok(None);
                    }
                }
                // Only the original Ready mapping is retained here; tied
                // operation ages are carried in their separate original Vec.
                Age::Fixed(_) | Age::Inactive => return Err(unavailable()),
            }
        }
        if fixed_origins != first_proposal - 1 {
            return Err(unavailable());
        }
        if let Some(elapsed) = elapsed {
            let elapsed = Self::membership_arithmetic(
                filament_exact::RationalArithmetic::Multiply(elapsed, &scale),
                budget,
            )?;
            let winner = Self::membership_arithmetic(
                filament_exact::RationalArithmetic::Add(&shift, &elapsed),
                budget,
            )?;
            fixed.push((self.winner, winner));
        }
        Ok(Some(fixed))
    }

    /// Check a current strict relation against its own episode's fixed Ready
    /// coordinates. All relation-specific bounds are read again for each cell.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18", "FR-204-AC-45")]
    pub(super) fn contains_ready_with_projection(
        &self,
        fixed: &[(usize, Rational)],
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        budget.work(1)?;
        if self.relation.is_empty() {
            return Ok(false);
        }
        self.contains_projection_bounds(fixed, budget)
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18", "FR-204-AC-45")]
    fn contains_projection_bounds(
        &self,
        fixed: &[(usize, Rational)],
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        for (left, left_value) in fixed {
            for (right, right_value) in fixed {
                budget.work(1)?;
                let Some((bound, strict)) = budget.bound(&self.relation, *left, *right)? else {
                    continue;
                };
                let difference = Self::membership_arithmetic(
                    filament_exact::RationalArithmetic::Subtract(left_value, right_value),
                    budget,
                )?;
                let bound = budget.meter.from_integer(&bound)?;
                let slack = Self::membership_arithmetic(
                    filament_exact::RationalArithmetic::Subtract(&difference, &bound),
                    budget,
                )?;
                if (!slack.numerator().is_negative() && !slack.is_zero())
                    || (strict && slack.is_zero())
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn membership_arithmetic(
        operation: filament_exact::RationalArithmetic<'_>,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Rational, Error> {
        let value = crate::probability_certificate::document::arithmetic(
            operation,
            budget.meter,
            budget.cancel,
        )?;
        crate::probability_certificate::document::check_scalar(&value, budget.limits)?;
        Ok(value)
    }

    /// Preserve the zero-only first-race premise, then use the same joint
    /// membership owner. A later Ready is never relabelled as initial.
    #[implements("FR-196-AC-30", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
    pub(super) fn contains_initial_fire(
        &self,
        elapsed: &Rational,
        scale: u64,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        budget.work(1)?;
        if self.relation.is_empty() || self.original_tie.is_empty() || scale == 0 {
            return Ok(false);
        }
        let shift = Integer::from(self.shift);
        let negative_shift = budget.negate(&shift)?;
        let first_proposal = self.proposals.first().copied().unwrap_or(self.winner);
        for origin in 1..first_proposal {
            let upper = budget.bound(&self.relation, origin, 0)?;
            let lower = budget.bound(&self.relation, 0, origin)?;
            if !matches!(upper, Some((value, false)) if value == shift)
                || !matches!(lower, Some((value, false)) if value == negative_shift)
            {
                return Err(unavailable());
            }
        }
        budget.work(self.source_ages.len())?;
        if self
            .source_ages
            .iter()
            .any(|age| matches!(age, Age::Above(_) | Age::Fixed(_)))
        {
            return Err(unavailable());
        }
        crate::probability_certificate::document::check_scalar(elapsed, budget.limits)?;
        if elapsed.numerator().is_negative() {
            return Ok(false);
        }
        let mut zero = budget.vector(self.source_ages.len())?;
        budget.work(self.source_ages.len())?;
        for _ in 0..self.source_ages.len() {
            zero.push(budget.meter.integer(0)?);
        }
        self.contains_ready_fire(
            &ClockValuation::new(zero, budget.meter.bounds(), budget.meter.storage())
                .map_err(|stop| budget.meter.stop_error(stop))?,
            elapsed,
            scale,
            budget,
        )
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn fork_ages(ages: &[Age], budget: &mut Budget<'_, '_>) -> Result<Vec<Age>, Error> {
        let mut copied = budget.vector(ages.len())?;
        for age in ages {
            copied.push(age.fork(budget)?);
        }
        Ok(copied)
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    #[cfg(test)]
    pub(super) fn realize_assignment(
        &self,
        endpoint: &[Rational],
        known: &[Rational],
        old_error: &Rational,
        eta: &Rational,
        budget: &mut Budget<'_, '_>,
    ) -> Result<Option<Vec<Rational>>, Error> {
        causal_assignment::assignment(self, endpoint, known, old_error, eta, budget)
    }
}

pub(super) struct ClosedCell {
    pub(super) relation: Zone,
    #[cfg(test)]
    pub(super) original_tie: Vec<usize>,
}

fn compare(left: &Integer, op: ClockOp, right: &Integer) -> bool {
    match op {
        ClockOp::Less => left < right,
        ClockOp::LessOrEqual => left <= right,
        ClockOp::Equal => left == right,
        ClockOp::GreaterOrEqual => left >= right,
        ClockOp::Greater => left > right,
    }
}

/// Apply authenticated old-age carries simultaneously, then integral reset
/// overrides. No original operation or current draw is erased by this map.
#[implements(
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-19",
    "FR-204-AC-45"
)]
pub(super) fn post_ages(
    timed: &TimedSystem<'_, '_>,
    pre_live: &[bool],
    before: &[Age],
    step: &GuardedStep,
    scale: u64,
    budget: &mut Budget<'_, '_>,
) -> Result<Vec<Age>, Error> {
    if pre_live.len() != before.len() || timed.places().len() != before.len() {
        return Err(unavailable());
    }
    let mut after = LawCell::fork_ages(before, budget)?;
    let mut assigned = BTreeSet::new();
    for (to, from) in step.carries() {
        budget.work(1)?;
        let source = before.get(*from).ok_or_else(unavailable)?;
        if matches!(source, Age::Inactive) || !assigned.insert(*to) {
            return Err(unavailable());
        }
        *after.get_mut(*to).ok_or_else(unavailable)? = source.fork(budget)?;
    }
    for (place, reset) in step.resets() {
        budget.work(1)?;
        let reset = budget.ticks(reset, scale)?;
        if reset.is_negative() {
            return Err(unavailable());
        }
        *after.get_mut(*place).ok_or_else(unavailable)? = Age::Fixed(reset);
        assigned.insert(*place);
    }
    for (index, place) in timed.places().iter().enumerate() {
        budget.work(1)?;
        let slot = after.get_mut(index).ok_or_else(unavailable)?;
        if !budget.live(timed, place, step.post())? {
            *slot = Age::Inactive;
        } else if (!pre_live[index] && !assigned.contains(&index)) || matches!(slot, Age::Inactive)
        {
            return Err(unavailable());
        }
    }
    Ok(after)
}

impl LawCell {
    // Methods for the existing independent LawCell owner.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FR-204-AC-45")]
    pub(super) fn fork(&self, budget: &mut Budget<'_, '_>) -> Result<Self, Error> {
        Ok(Self {
            relation: budget.zone_copy(&self.relation)?,
            shift: self.shift,
            proposals: budget.copy_slice(&self.proposals)?,
            winner: self.winner,
            original_tie: budget.copy_slice(&self.original_tie)?,
            source_ages: Self::fork_ages(&self.source_ages, budget)?,
        })
    }

    /// Authenticate the actual model corner image. A saturated free COMMIT
    /// coordinate is normalized to zero and does not erase accumulated virtual
    /// elapsed: the finite controller supplies that count before physical wait.
    #[implements(
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18",
        "FR-204-AC-45"
    )]
    pub(super) fn operation_corners(
        &self,
        ages: &[Age],
        ready: &super::Frame,
        destination: &super::Frame,
        deadline: bool,
        budget: &mut Budget<'_, '_>,
    ) -> Result<bool, Error> {
        let live_slots = &ready.live_slots;
        let before = &ready.corner;
        let after = &destination.corner;
        let target = destination.region.places();

        if before.len() != live_slots.len()
            || after.len() != live_slots.len().saturating_add(1)
            || target.len() != after.len()
        {
            return Err(unavailable());
        }
        let Some(mut closed) = self.close_lawful(budget)? else {
            return Ok(false);
        };
        for (index, (slot, coordinate)) in live_slots.iter().zip(before).enumerate() {
            if let Age::Origin(origin) = ages.get(*slot).ok_or_else(unavailable)? {
                let value =
                    budget.minus(&Integer::from(self.shift), &Integer::from(*coordinate))?;
                budget.integer(&value)?;
                budget.constrain(&mut closed.relation, *origin, 0, &value, false)?;
                budget.constrain(
                    &mut closed.relation,
                    0,
                    *origin,
                    &budget.negate(&value)?,
                    false,
                )?;
                if target[index] != ClockPlace::Saturated {
                    let image = Integer::from(after[index]);
                    budget.constrain(&mut closed.relation, self.winner, *origin, &image, false)?;
                    budget.constrain(
                        &mut closed.relation,
                        *origin,
                        self.winner,
                        &budget.negate(&image)?,
                        false,
                    )?;
                }
            } else if !matches!(ages.get(*slot), Some(Age::Above(_)))
                || target[index] != ClockPlace::Saturated
            {
                return Err(unavailable());
            }
        }
        if deadline || target.last() != Some(&ClockPlace::Saturated) {
            let value = budget.plus(
                &Integer::from(self.shift),
                &Integer::from(*after.last().ok_or_else(unavailable)?),
            )?;
            budget.integer(&value)?;
            budget.constrain(&mut closed.relation, self.winner, 0, &value, false)?;
            budget.constrain(
                &mut closed.relation,
                0,
                self.winner,
                &budget.negate(&value)?,
                false,
            )?;
        }
        Ok(!closed.relation.is_empty())
    }
}

#[cfg(test)]
#[path = "law_cell/tests.rs"]
mod tests;
