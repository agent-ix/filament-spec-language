// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent original-clock law cells for the General elapsed graph.
//! Strict feasibility precedes closure; the original minimum label survives it.

#[cfg(test)]
mod causal_assignment;

use std::collections::BTreeSet;

use filament_exact::{Cancel, Integer, Meter, Rational};
use fsl_eval::simulation::model::{
    ClockOp, ClockValuation, GuardedStep, PlaceConstraint, TimedSystem,
};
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
pub(super) struct Budget<'a> {
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) cancel: &'a Cancel,
    pub(super) meter: &'a mut Meter,
    pub(super) storage: &'a mut u64,
}

impl Budget<'_> {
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
                &mut admission,
                self.cancel,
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
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn rational_copy(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        value: &Rational,
    ) -> Result<Rational, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        timed
            .system()
            .clone_rational_with_budget(
                value,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.refusal(error))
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
                &mut admission,
                self.cancel,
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
        region
            .clone_with_budget(&mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45")]
    fn zone_copy(&mut self, zone: &Zone) -> Result<Zone, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        zone.clone_with_budget(&mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))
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
        self.work(1)?;
        self.integer(value)?;
        zone.constrain_with(
            left,
            right,
            value,
            strict,
            |zone| self.zone_copy(zone),
            zone_error,
        )
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn universe(&mut self, dim: usize) -> Result<Zone, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        Zone::universe_with_budget(dim, &mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))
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
        Zone::universe_with_signed_origins_with_budget(dim, source_end, &mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn reindex(&mut self, zone: &Zone, clocks: &[usize]) -> Result<Zone, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        zone.reindex_with_budget(clocks, &mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))?
            .map_err(zone_error)
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn closed_hull(&mut self, zone: &Zone) -> Result<Option<Zone>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        zone.nonempty_closed_hull(&mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))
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
        zone.bound_with_budget(left, right, &mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))?
            .map_err(zone_error)
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn vector<T>(&mut self, capacity: usize) -> Result<Vec<T>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let scope = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission,
            self.cancel,
        );
        let result = scope.vector(capacity);
        drop(scope);
        result.map_err(|error| admission.refusal(error))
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
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let scope = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission,
            self.cancel,
        );
        let result = (|| {
            scope.work(source.len())?;
            let mut output = scope.vector(source.len())?;
            output.extend_from_slice(source);
            Ok(output)
        })();
        drop(scope);
        result.map_err(|error| admission.refusal(error))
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
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.refusal(error))?
            .map_err(super::reset_long_run::timed_stop)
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
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.refusal(error))?
            .map_err(super::reset_long_run::timed_stop)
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
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.refusal(error))?
            .map_err(super::reset_long_run::timed_stop)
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
                &mut admission,
                self.cancel,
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
            Error::KeyEncoding(fsl_eval::simulation::EncodingRefusal::Allocation { requested: len })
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
                &Rational::from_integer(Integer::from(scale)),
            ),
            self.meter,
            self.cancel,
        )?;
        crate::probability_certificate::document::check_scalar(&scaled, self.limits)?;
        if scaled.denominator() != &Integer::from(1_u64) {
            return Err(unavailable());
        }
        Ok(scaled.numerator().clone())
    }
}

/// A current age before the race, or after zero-time tied operations.
/// Fixed values are integral on the independently established full LCD.
#[derive(Clone, Debug, Eq, PartialEq)]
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
    fn fork(&self, budget: &mut Budget<'_>) -> Result<Self, Error> {
        budget.work(1)?;
        Ok(match self {
            Self::Inactive => Self::Inactive,
            Self::Origin(origin) => Self::Origin(*origin),
            Self::Fixed(value) => Self::Fixed(Self::copy_integer(value, budget)?),
            Self::Above(value) => Self::Above(Self::copy_integer(value, budget)?),
        })
    }

    #[implements("FR-204-AC-45")]
    fn copy_integer(value: &Integer, budget: &mut Budget<'_>) -> Result<Integer, Error> {
        use fsl_eval::simulation::model::ModelKeyError;
        budget.integer(value)?;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        let scope = crate::probability_certificate::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission,
            budget.cancel,
        );
        let result = (|| {
            scope.integer(value)?;
            let footprint = value.copy_footprint();
            scope.work(
                footprint
                    .limbs
                    .checked_add(1)
                    .ok_or(ModelKeyError::SizeOverflow)?,
            )?;
            scope.reserve(footprint.bytes)?;
            value.try_clone().map_err(|error| match error {
                filament_exact::IntegerCopyError::Allocation { requested } => {
                    ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation {
                        requested,
                    })
                }
            })
        })();
        drop(scope);
        result.map_err(|error| admission.refusal(error))
    }
}

/// One nonnegative-clock DBM. Old origins and all proposal timestamps use
/// the same finite shift. It is never exposed as producer-supplied evidence.
#[derive(Clone)]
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        let mut ages = vec![Age::Inactive; slot_count];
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
                    cell.bound(0, origin, &Integer::from(lower).neg(), true, budget)?;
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
        let shift_value = Integer::from(shift).neg();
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
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        budget.constrain(&mut self.relation, left, right, value, strict)
    }

    fn equal_constant(
        &mut self,
        clock: usize,
        value: &Integer,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        self.bound(clock, 0, value, false, budget)?;
        self.bound(0, clock, &value.neg(), false, budget)
    }

    fn fraction_order(
        &mut self,
        left: &FractionOrigin,
        right: &FractionOrigin,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        let value = Integer::from(left.integer)
            .sub(&Integer::from(right.integer))
            .add(&left.offset)
            .sub(&right.offset);
        match left.class.cmp(&right.class) {
            std::cmp::Ordering::Less => self.bound(right.origin, left.origin, &value, true, budget),
            std::cmp::Ordering::Greater => {
                self.bound(left.origin, right.origin, &value.neg(), true, budget)
            }
            std::cmp::Ordering::Equal => {
                self.bound(right.origin, left.origin, &value, false, budget)?;
                self.bound(left.origin, right.origin, &value.neg(), false, budget)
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
                        .clone(),
                    Integer::from(0_u64),
                )
            };
            let (integer, class) = match *place {
                ClockPlace::Integer(value) => {
                    if !self.age_constraint(
                        timestamp,
                        &age,
                        ClockOp::Equal,
                        &Integer::from(value).add(&offset),
                        budget,
                    )? {
                        return Ok(false);
                    }
                    (value, 0)
                }
                ClockPlace::Open { integer, class } => {
                    let lower = Integer::from(integer).add(&offset);
                    if !self.age_constraint(timestamp, &age, ClockOp::Greater, &lower, budget)?
                        || !self.age_constraint(
                            timestamp,
                            &age,
                            ClockOp::Less,
                            &lower.add(&Integer::from(1_u64)),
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
                        &Integer::from(cap.checked_sub(1).ok_or_else(unavailable)?).add(&offset),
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
    pub(super) fn proposal_order(
        &mut self,
        left: usize,
        right: usize,
        ordering: std::cmp::Ordering,
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        Ok(
            budget.bound(&combined.relation, proposal, second)? == Some((zero.clone(), false))
                && budget.bound(&combined.relation, second, proposal)? == Some((zero, false)),
        )
    }

    /// The entire public vector is fixed before a free assignment cell is selected.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    pub(super) fn given(
        &mut self,
        racer: usize,
        ticks: u64,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        let timestamp = Integer::from(self.shift).add(&Integer::from(ticks));
        let proposal = *self.proposals.get(racer).ok_or_else(unavailable)?;
        self.equal_constant(proposal, &timestamp, budget)
    }

    /// Keep every original identity, including nonwinning proposals. Equal
    /// rounded endpoints never cause this label to be recomputed.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    pub(super) fn minimum(&mut self, tied: &[usize], budget: &mut Budget<'_>) -> Result<(), Error> {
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
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        match op {
            ClockOp::Less => self.bound(left, right, value, true, budget),
            ClockOp::LessOrEqual => self.bound(left, right, value, false, budget),
            ClockOp::Greater => self.bound(right, left, &value.neg(), true, budget),
            ClockOp::GreaterOrEqual => self.bound(right, left, &value.neg(), false, budget),
            ClockOp::Equal => {
                self.bound(left, right, value, false, budget)?;
                self.bound(right, left, &value.neg(), false, budget)
            }
        }
    }

    fn age_constraint(
        &mut self,
        timestamp: usize,
        age: &Age,
        op: ClockOp,
        value: &Integer,
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        let origin = Integer::from(self.shift);
        match place {
            ClockPlace::Integer(value) => {
                self.equal_constant(self.winner, &origin.add(&Integer::from(value)), budget)?
            }
            ClockPlace::Open { integer, .. } => {
                self.bound(
                    self.winner,
                    0,
                    &origin.add(&Integer::from(integer).add(&Integer::from(1_u64))),
                    true,
                    budget,
                )?;
                self.bound(
                    0,
                    self.winner,
                    &origin.add(&Integer::from(integer)).neg(),
                    true,
                    budget,
                )?;
            }
            ClockPlace::Saturated => self.bound(
                0,
                self.winner,
                &origin.add(&Integer::from(bound)).neg(),
                true,
                budget,
            )?,
        }
        Ok(!self.relation.is_empty())
    }

    /// Partition on one original guard/post atom. Equality's false side has
    /// two disjoint strict cells; no branch is relaxed to recover feasibility.
    /// The source tree supplies EVERY atom before it reads the resulting law.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FR-204-AC-45")]
    pub(super) fn split_atom(
        &self,
        racer: Option<usize>,
        ages: &[Age],
        atom: &PlaceConstraint,
        scale: u64,
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
        mut branch: impl FnMut(&mut C, bool, &mut Budget<'_>) -> Result<Self, Error>,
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
    pub(super) fn split_age_equality(
        &self,
        left: &Age,
        right: &Age,
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        self.contains_ready_projection(ready, Some(elapsed), scale, budget)
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-18", "FR-204-AC-45")]
    fn contains_ready_projection(
        &self,
        ready: &ClockValuation,
        elapsed: Option<&Rational>,
        scale: u64,
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
        let zero = Rational::from_integer(Integer::from(0_u64));
        let scale = Rational::from_integer(Integer::from(scale));
        let shift = Rational::from_integer(Integer::from(self.shift));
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
                    let lower = Rational::from_integer(Age::copy_integer(lower, budget)?);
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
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
                let bound = Rational::from_integer(bound);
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
        budget: &mut Budget<'_>,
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
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        budget.work(1)?;
        if self.relation.is_empty() || self.original_tie.is_empty() || scale == 0 {
            return Ok(false);
        }
        let shift = Integer::from(self.shift);
        let negative_shift = shift.neg();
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
        zero.resize(
            self.source_ages.len(),
            Rational::from_integer(Integer::from(0_u64)),
        );
        self.contains_ready_fire(&ClockValuation::new(zero), elapsed, scale, budget)
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn fork_ages(ages: &[Age], budget: &mut Budget<'_>) -> Result<Vec<Age>, Error> {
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
        budget: &mut Budget<'_>,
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
    budget: &mut Budget<'_>,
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
    pub(super) fn fork(&self, budget: &mut Budget<'_>) -> Result<Self, Error> {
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
        budget: &mut Budget<'_>,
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
                let value = Integer::from(self.shift).sub(&Integer::from(*coordinate));
                budget.integer(&value)?;
                budget.constrain(&mut closed.relation, *origin, 0, &value, false)?;
                budget.constrain(&mut closed.relation, 0, *origin, &value.neg(), false)?;
                if target[index] != ClockPlace::Saturated {
                    let image = Integer::from(after[index]);
                    budget.constrain(&mut closed.relation, self.winner, *origin, &image, false)?;
                    budget.constrain(
                        &mut closed.relation,
                        *origin,
                        self.winner,
                        &image.neg(),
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
            let value = Integer::from(self.shift)
                .add(&Integer::from(*after.last().ok_or_else(unavailable)?));
            budget.integer(&value)?;
            budget.constrain(&mut closed.relation, self.winner, 0, &value, false)?;
            budget.constrain(&mut closed.relation, 0, self.winner, &value.neg(), false)?;
        }
        Ok(!closed.relation.is_empty())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn fraction(numerator: i64, denominator: u64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator)).unwrap()
    }

    fn assert_marginals(cell: &LawCell, fixed: &[(usize, Rational)], budget: &mut Budget<'_>) {
        for (coordinate, value) in fixed {
            for (left, right, value) in [
                (*coordinate, 0, value.clone()),
                (0, *coordinate, value.neg()),
            ] {
                if let Some((bound, strict)) = budget.bound(&cell.relation, left, right).unwrap() {
                    let bound = Rational::from_integer(bound);
                    assert!(
                        if strict {
                            value < bound
                        } else {
                            value <= bound
                        },
                        "the independent coordinate interval admits the chosen point"
                    );
                }
            }
        }
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn reused_ready_coordinates_keep_strict_cross_origin_and_saturated_branch_membership() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let cases = [
            (
                vec![
                    ClockPlace::Open {
                        integer: 0,
                        class: 1,
                    },
                    ClockPlace::Open {
                        integer: 0,
                        class: 2,
                    },
                ],
                vec![
                    (
                        ClockValuation::new(vec![fraction(1, 4), fraction(3, 4)]),
                        Some(false),
                    ),
                    (
                        ClockValuation::new(vec![fraction(3, 4), fraction(1, 4)]),
                        None,
                    ),
                ],
                false,
            ),
            (
                vec![ClockPlace::Saturated, ClockPlace::Saturated],
                vec![
                    (
                        ClockValuation::new(vec![fraction(1001, 4), fraction(1001, 4)]),
                        Some(true),
                    ),
                    (
                        ClockValuation::new(vec![fraction(1001, 4), fraction(1003, 4)]),
                        Some(false),
                    ),
                    (
                        ClockValuation::new(vec![fraction(1003, 4), fraction(1001, 4)]),
                        Some(false),
                    ),
                ],
                true,
            ),
        ];
        for (places, points, saturated) in cases {
            let region = CheckerRegion::from_places(&[2, 2], &places).unwrap();
            let (mut cell, ages) =
                LawCell::new_for_actual_ready(&region, &[0, 1], &[2, 2], 2, 1, &mut budget)
                    .unwrap();
            cell.minimum(&[0], &mut budget).unwrap();
            let branches = cell
                .split_age_equality(&ages[0], &ages[1], &mut budget)
                .unwrap();
            if saturated {
                assert_eq!(branches.len(), 3);
            }
            for (ready, expected) in points {
                let fixed = cell
                    .ready_projection(&ready, None, 1, &mut budget)
                    .unwrap()
                    .unwrap();
                assert_eq!(
                    fixed.len(),
                    3,
                    "zero and both original source origins remain fixed"
                );
                if saturated {
                    assert!(
                        fixed
                            .iter()
                            .skip(1)
                            .all(|(_, value)| value.numerator().is_negative()),
                        "large native saturated ages retain negative origins without clamping"
                    );
                }
                let mut matching = Vec::new();
                for (truth, branch) in &branches {
                    let ordinary = branch.contains_ready(&ready, 1, &mut budget).unwrap();
                    let reused = branch
                        .contains_ready_with_projection(&fixed, &mut budget)
                        .unwrap();
                    assert_eq!(reused, ordinary);
                    if reused {
                        matching.push(*truth);
                    }
                }
                assert_eq!(matching, expected.into_iter().collect::<Vec<_>>(),
                    "the same fixed Ready must still satisfy EACH current strict cross-origin relation");
            }
        }
        let saturated = CheckerRegion::from_places(&[2], &[ClockPlace::Saturated]).unwrap();
        let (mut legacy, _) = LawCell::new(&saturated, &[0], &[2], 1, 1, &mut budget).unwrap();
        legacy.minimum(&[0], &mut budget).unwrap();
        let boundary = ClockValuation::new(vec![fraction(1, 1)]);
        assert!(
            legacy
                .ready_projection(&boundary, None, 1, &mut budget)
                .unwrap()
                .is_none(),
            "the legacy Above mapping keeps the strict saturation boundary"
        );
        let above = ClockValuation::new(vec![fraction(3, 2)]);
        let fixed = legacy
            .ready_projection(&above, None, 1, &mut budget)
            .unwrap()
            .unwrap();
        assert_eq!(
            fixed.len(),
            1,
            "a forgotten Above value does not acquire a source origin"
        );
        assert!(legacy.contains_ready(&above, 1, &mut budget).unwrap());
        assert!(legacy
            .contains_ready_with_projection(&fixed, &mut budget)
            .unwrap());
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn reused_ready_owner_preserves_original_vector_denial_empty_cell_and_cancel() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(&[2], &[ClockPlace::Integer(0)]).unwrap();
        let (mut cell, _) =
            LawCell::new_for_actual_ready(&region, &[0], &[2], 1, 1, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let ready = ClockValuation::new(vec![fraction(0, 1)]);
        let fixed = cell
            .ready_projection(&ready, None, 1, &mut budget)
            .unwrap()
            .unwrap();
        let mut empty = cell.fork(&mut budget).unwrap();
        empty
            .bound(0, 0, &Integer::from(-1_i64), false, &mut budget)
            .unwrap();
        assert!(empty.relation.is_empty());
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        let bytes =
            u64::try_from(cell.proposals[0] * std::mem::size_of::<(usize, Rational)>()).unwrap();
        assert!(
            matches!(cell.ready_projection(&ready, None, 1, &mut budget),
            Err(Error::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, actual })
                if bound == spent && actual == spent + bytes)
        );
        assert_eq!(
            *budget.storage, spent,
            "the original fixed-coordinate vector stops before allocation"
        );
        assert!(!empty
            .contains_ready_with_projection(&fixed, &mut budget)
            .unwrap());
        assert_eq!(*budget.storage, spent);
        cancel.cancel(filament_exact::CancelCause::Deadline);
        cancel.cancel(filament_exact::CancelCause::Requested);
        for branch in [&cell, &empty] {
            assert!(matches!(
                branch.contains_ready_with_projection(&fixed, &mut budget),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
            ));
        }
        assert!(matches!(
            cell.ready_projection(&ready, None, 1, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(*budget.storage, spent);
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn consumed_native_atom_keeps_every_strict_partition_and_final_original_storage() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
        let (mut cell, ages) = LawCell::new(&region, &[0], &[3], 1, 1, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let atom = PlaceConstraint::new(
            0,
            fsl_eval::simulation::model::evaluator_clock_op(
                filament_checked::model::task::ClockOp::Equal,
            ),
            fraction(1, 1),
        );
        let borrowed = cell.split_atom(None, &ages, &atom, 1, &mut budget).unwrap();
        let proposals = cell.proposals.as_ptr();
        let source_ages = cell.source_ages.as_ptr();
        let consumed = cell
            .split_atom_owned(None, &ages, &atom, 1, &mut budget)
            .unwrap();
        assert_eq!(consumed.len(), 3);
        assert_eq!(
            consumed.iter().map(|(truth, _)| *truth).collect::<Vec<_>>(),
            vec![true, false, false]
        );
        assert_eq!(consumed[2].1.proposals.as_ptr(), proposals);
        assert_eq!(consumed[2].1.source_ages.as_ptr(), source_ages);
        let ready = ClockValuation::new(vec![fraction(0, 1)]);
        for elapsed in [
            fraction(0, 1),
            fraction(1, 2),
            fraction(1, 1),
            fraction(3, 2),
            fraction(2, 1),
        ] {
            let mut old_matches = Vec::new();
            let mut new_matches = Vec::new();
            for ((old_truth, old), (new_truth, new)) in borrowed.iter().zip(&consumed) {
                let old_holds = old
                    .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                    .unwrap();
                let new_holds = new
                    .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                    .unwrap();
                assert_eq!(new_holds, old_holds);
                if old_holds {
                    old_matches.push(*old_truth);
                }
                if new_holds {
                    new_matches.push(*new_truth);
                }
            }
            assert_eq!(old_matches, vec![elapsed == fraction(1, 1)]);
            assert_eq!(
                new_matches, old_matches,
                "consumption cannot omit either strict false side"
            );
        }
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn consumed_native_atom_preserves_spent_prefix_and_first_denial_before_cancel() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
        let (mut cell, ages) = LawCell::new(&region, &[0], &[3], 1, 1, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let cancelled = cell.fork(&mut budget).unwrap();
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        let bytes = u64::try_from(3 * std::mem::size_of::<(bool, LawCell)>()).unwrap();
        let atom = PlaceConstraint::new(
            0,
            fsl_eval::simulation::model::evaluator_clock_op(
                filament_checked::model::task::ClockOp::Equal,
            ),
            fraction(1, 1),
        );
        assert!(
            matches!(cell.split_atom_owned(None, &ages, &atom, 1, &mut budget),
            Err(Error::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, actual })
                if bound == spent && actual == spent + bytes)
        );
        assert_eq!(
            *budget.storage, spent,
            "result-vector refusal precedes any branch acquisition"
        );
        cancel.cancel(filament_exact::CancelCause::Deadline);
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            cancelled.split_atom_owned(None, &ages, &atom, 1, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(*budget.storage, spent);
    }

    #[trace("FR-204-AC-45", "FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
    #[test]
    fn native_truth_only_age_intersection_matches_full_partition_without_false_branch_storage() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
        let (mut cell, ages) = LawCell::new(&region, &[0], &[3], 1, 1, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let fixed = Age::Fixed(Integer::from(1_u64));
        let all = cell
            .split_age_equality(&ages[0], &fixed, &mut budget)
            .unwrap();
        assert_eq!(all.len(), 3);
        let mut equal = cell.fork(&mut budget).unwrap();
        assert!(equal
            .constrain_age_equality(&ages[0], &fixed, &mut budget)
            .unwrap());
        let ready = ClockValuation::new(vec![fraction(0, 1)]);
        for elapsed in [fraction(1, 2), fraction(1, 1), fraction(3, 2)] {
            let expected = all.iter().filter(|(truth, _)| *truth).any(|(_, branch)| {
                branch
                    .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                    .unwrap()
            });
            assert_eq!(
                equal
                    .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                    .unwrap(),
                expected
            );
            assert_eq!(expected, elapsed == fraction(1, 1));
        }
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        assert!(cell
            .constrain_age_equality(&ages[0], &ages[0], &mut budget)
            .unwrap());
        assert_eq!(
            *budget.storage, spent,
            "entailed equality acquires no discarded false partitions"
        );
        assert!(matches!(
            cell.split_age_equality(&ages[0], &ages[0], &mut budget),
            Err(Error::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        assert!(
            cell.constrain_age_equality(&Age::Above(Integer::from(2_u64)), &ages[0], &mut budget)
                .is_err(),
            "forgotten saturation cannot be promoted to equality"
        );
        cancel.cancel(filament_exact::CancelCause::Deadline);
        assert!(matches!(
            cell.constrain_age_equality(&ages[0], &ages[0], &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(*budget.storage, spent);
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn original_ready_projection_keeps_the_winner_existential_before_minimum() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(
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
        let (mut cell, _) = LawCell::new(&region, &[0, 1], &[2, 2], 2, 2, &mut budget).unwrap();
        let ready = ClockValuation::new(vec![fraction(1, 4), fraction(3, 4)]);
        let reversed = ClockValuation::new(vec![fraction(3, 4), fraction(1, 4)]);
        assert!(cell.original_tie.is_empty());
        assert!(cell.contains_ready(&ready, 1, &mut budget).unwrap());
        assert!(!cell.contains_ready(&reversed, 1, &mut budget).unwrap());
        assert!(
            !cell
                .contains_ready_fire(&ready, &fraction(1, 2), 1, &mut budget)
                .unwrap(),
            "a fixed fire still requires an original minimum"
        );
        cell.minimum(&[0], &mut budget).unwrap();
        cell.bound(
            0,
            cell.winner,
            &Integer::from(cell.shift).neg(),
            true,
            &mut budget,
        )
        .unwrap();
        cell.bound(
            cell.winner,
            0,
            &Integer::from(cell.shift + 1),
            true,
            &mut budget,
        )
        .unwrap();
        assert!(cell.contains_ready(&ready, 1, &mut budget).unwrap());
        assert!(cell
            .contains_ready_fire(&ready, &fraction(1, 2), 1, &mut budget)
            .unwrap());
        for elapsed in [fraction(0, 1), fraction(1, 1)] {
            assert!(!cell
                .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                .unwrap());
        }
        assert!(
            cell.contains_ready(&ready, 1, &mut budget).unwrap(),
            "an incompatible supplied firing time cannot remove an existential source fiber"
        );
        assert!(
            !cell.contains_ready(&reversed, 1, &mut budget).unwrap(),
            "source origins remain fixed jointly even while firing is existential"
        );
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn original_ready_projection_retains_spent_prefix_and_first_cancellation() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 29;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(
            &[2],
            &[ClockPlace::Open {
                integer: 0,
                class: 1,
            }],
        )
        .unwrap();
        let (cell, _) = LawCell::new(&region, &[0], &[2], 1, 1, &mut budget).unwrap();
        let ready = ClockValuation::new(vec![fraction(1, 4)]);
        let prefix = *budget.storage;
        assert!(cell.contains_ready(&ready, 1, &mut budget).unwrap());
        let bytes = *budget.storage - prefix;
        assert!(bytes > 0 && prefix > 29);
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent + bytes - 1;
        assert!(matches!(
            cell.contains_ready(&ready, 1, &mut budget),
            Err(Error::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        assert_eq!(*budget.storage, spent);
        budget.limits.storage_bytes = spent + bytes;
        assert!(cell.contains_ready(&ready, 1, &mut budget).unwrap());
        assert_eq!(*budget.storage, spent + bytes);
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        cancel.cancel(filament_exact::CancelCause::Deadline);
        assert!(matches!(
            cell.contains_ready(&ready, 1, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            cell.contains_ready(&ready, 1, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(*budget.storage, spent);
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn original_ready_fire_membership_checks_joint_strict_origin_and_winner_constraints() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(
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
        let (mut cell, ages) = LawCell::new(&region, &[0, 1], &[2, 2], 2, 2, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let (Age::Origin(left), Age::Origin(right)) = (&ages[0], &ages[1]) else {
            panic!("real source origins");
        };
        let valid = ClockValuation::new(vec![fraction(1, 4), fraction(3, 4)]);
        assert!(cell
            .contains_ready_fire(&valid, &fraction(1, 2), 1, &mut budget)
            .unwrap());
        let swapped = ClockValuation::new(vec![fraction(3, 4), fraction(1, 4)]);
        assert_marginals(
            &cell,
            &[
                (*left, fraction(5, 4)),
                (*right, fraction(7, 4)),
                (cell.winner, fraction(5, 2)),
            ],
            &mut budget,
        );
        assert!(
            !cell
                .contains_ready_fire(&swapped, &fraction(1, 2), 1, &mut budget)
                .unwrap(),
            "opposite source fraction order fails only the joint origin relation"
        );
        // The fired age of the first clock is strictly below 1. Its source
        // and winning-time intervals separately still admit the boundary.
        cell.bound(cell.winner, *left, &Integer::from(1_u64), true, &mut budget)
            .unwrap();
        assert!(cell
            .contains_ready_fire(&valid, &fraction(1, 2), 1, &mut budget)
            .unwrap());
        assert_marginals(
            &cell,
            &[
                (*left, fraction(7, 4)),
                (*right, fraction(5, 4)),
                (cell.winner, fraction(11, 4)),
            ],
            &mut budget,
        );
        assert!(
            !cell
                .contains_ready_fire(&valid, &fraction(3, 4), 1, &mut budget)
                .unwrap(),
            "strict origin/winner equality is not admitted through closure or separate intervals"
        );
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-18", "FR-204-AC-45")]
    #[test]
    fn original_ready_fire_membership_retains_nonintegral_source_mapping_and_scale() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(
            &[4, 4],
            &[
                ClockPlace::Integer(1),
                ClockPlace::Open {
                    integer: 2,
                    class: 1,
                },
            ],
        )
        .unwrap();
        let (mut cell, mut ages) =
            LawCell::new(&region, &[0, 1], &[4, 4], 2, 2, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        ages[0] = Age::Inactive;
        ages[1] = Age::Fixed(Integer::from(77_u64));
        let actual = ClockValuation::new(vec![fraction(1, 2), fraction(5, 4)]);
        assert!(
            cell.contains_ready_fire(&actual, &fraction(1, 8), 2, &mut budget)
                .unwrap(),
            "later Ready and fire times need not be integral in physical or scaled units"
        );
        assert!(
            !cell
                .contains_ready_fire(
                    &ClockValuation::new(vec![fraction(3, 4), fraction(5, 4)]),
                    &fraction(1, 8),
                    2,
                    &mut budget
                )
                .unwrap(),
            "the exact original point equality is retained"
        );
        let (mut reordered, _) =
            LawCell::new(&region, &[1, 0], &[4, 4], 2, 2, &mut budget).unwrap();
        reordered.minimum(&[0], &mut budget).unwrap();
        assert!(
            reordered
                .contains_ready_fire(
                    &ClockValuation::new(vec![fraction(5, 4), fraction(1, 2)]),
                    &fraction(1, 8),
                    2,
                    &mut budget,
                )
                .unwrap(),
            "native live order is retained independently of all-slot order"
        );
        let copied = cell.fork(&mut budget).unwrap();
        assert_eq!(copied.source_ages, cell.source_ages);
        assert!(copied
            .contains_ready_fire(&actual, &fraction(1, 8), 2, &mut budget)
            .unwrap());
        assert!(
            cell.contains_initial_fire(&fraction(1, 8), 2, &mut budget)
                .is_err(),
            "a later Ready remains outside the initial wrapper"
        );
        assert!(!cell
            .contains_ready_fire(&actual, &fraction(1, 8), 0, &mut budget)
            .unwrap());
        assert!(cell
            .contains_ready_fire(
                &ClockValuation::new(vec![fraction(1, 2)]),
                &fraction(1, 8),
                2,
                &mut budget
            )
            .is_err());
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn original_ready_fire_membership_ignores_absent_slots_and_keeps_strict_saturation() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region =
            CheckerRegion::from_places(&[3, 2], &[ClockPlace::Integer(0), ClockPlace::Saturated])
                .unwrap();
        let (mut cell, _) = LawCell::new(&region, &[1, 3], &[3, 2], 4, 1, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        assert_eq!(
            cell.source_ages,
            vec![
                Age::Inactive,
                Age::Origin(1),
                Age::Inactive,
                Age::Above(Integer::from(1_u64))
            ]
        );
        let actual = ClockValuation::new(vec![
            fraction(99, 1),
            fraction(0, 1),
            fraction(-7, 1),
            fraction(3, 2),
        ]);
        assert!(
            cell.contains_ready_fire(&actual, &fraction(1, 3), 1, &mut budget)
                .unwrap(),
            "absent native slots create no advancing origin and SAT retains its actual inequality"
        );
        assert!(
            !cell
                .contains_ready_fire(
                    &ClockValuation::new(vec![
                        fraction(99, 1),
                        fraction(0, 1),
                        fraction(-7, 1),
                        fraction(1, 1),
                    ]),
                    &fraction(1, 3),
                    1,
                    &mut budget
                )
                .unwrap(),
            "the saturation threshold itself is not saturated"
        );
        assert!(
            !cell
                .contains_ready_fire(
                    &ClockValuation::new(vec![
                        fraction(99, 1),
                        fraction(1, 1),
                        fraction(-7, 1),
                        fraction(3, 2),
                    ]),
                    &fraction(1, 3),
                    1,
                    &mut budget
                )
                .unwrap(),
            "the live slot is not a compacted or absent slot"
        );
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn original_initial_fire_wrapper_matches_the_joint_zero_point_owner() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region =
            CheckerRegion::from_places(&[3, 3], &[ClockPlace::Integer(0), ClockPlace::Integer(0)])
                .unwrap();
        let (mut cell, _) = LawCell::new(&region, &[0, 2], &[3, 3], 3, 2, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        cell.bound(
            0,
            cell.winner,
            &Integer::from(cell.shift).neg(),
            true,
            &mut budget,
        )
        .unwrap();
        cell.bound(
            cell.winner,
            0,
            &Integer::from(cell.shift + 1),
            true,
            &mut budget,
        )
        .unwrap();
        let point = ClockValuation::new(vec![fraction(0, 1), fraction(99, 1), fraction(0, 1)]);
        for (delay, accepted) in [
            (fraction(0, 1), false),
            (fraction(1, 2), true),
            (fraction(1, 1), false),
        ] {
            assert_eq!(
                cell.contains_ready_fire(&point, &delay, 1, &mut budget)
                    .unwrap(),
                accepted
            );
            assert_eq!(
                cell.contains_initial_fire(&delay, 1, &mut budget).unwrap(),
                accepted,
                "the zero-point wrapper keeps the same strict and existential law"
            );
        }
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn original_ready_fire_membership_retains_spent_prefix_and_first_native_stops() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 17;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(
            &[2],
            &[ClockPlace::Open {
                integer: 0,
                class: 1,
            }],
        )
        .unwrap();
        let (mut cell, _) = LawCell::new(&region, &[0], &[2], 1, 2, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        budget.work(7).unwrap();
        let ready = ClockValuation::new(vec![fraction(1, 4)]);
        let delay = fraction(1, 2);
        let prefix = *budget.storage;
        assert!(prefix > 17);
        assert!(cell
            .contains_ready_fire(&ready, &delay, 1, &mut budget)
            .unwrap());
        let bytes = *budget.storage - prefix;
        assert!(bytes > 0);
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent + bytes - 1;
        assert!(
            matches!(cell.contains_ready_fire(&ready, &delay, 1, &mut budget),
            Err(Error::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, actual })
                if bound == spent + bytes - 1 && actual == spent + bytes)
        );
        assert_eq!(
            *budget.storage, spent,
            "the point buffer is denied before any growth"
        );
        budget.limits.storage_bytes = spent + bytes;
        assert!(cell
            .contains_ready_fire(&ready, &delay, 1, &mut budget)
            .unwrap());
        assert_eq!(*budget.storage, spent + bytes);
        let original_bits = budget.limits.scalar_bits;
        budget.limits.scalar_bits = 1;
        let spent = *budget.storage;
        assert!(matches!(
            cell.contains_ready_fire(&ready, &delay, 1, &mut budget),
            Err(Error::Limit {
                limit: ProbabilityDocumentLimit::RationalBits,
                bound: 1,
                ..
            })
        ));
        assert_eq!(
            *budget.storage, spent,
            "input representation refusal precedes staging"
        );
        budget.limits.scalar_bits = original_bits;
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            cell.contains_ready_fire(&ready, &delay, 1, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Requested))
        ));
        assert_eq!(*budget.storage, spent);
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn original_ready_fire_membership_preserves_late_cancellation_after_paid_staging() {
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        use std::sync::{Arc, OnceLock, Weak};
        let armed = Arc::new(AtomicBool::new(false));
        let polls = Arc::new(AtomicUsize::new(0));
        let stop_at = Arc::new(AtomicUsize::new(usize::MAX));
        let token = Arc::new(OnceLock::<Weak<Cancel>>::new());
        let cancel = Arc::new(Cancel::observing({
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
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(
            &[2],
            &[ClockPlace::Open {
                integer: 0,
                class: 1,
            }],
        )
        .unwrap();
        let (mut cell, _) = LawCell::new(&region, &[0], &[2], 1, 1, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let ready = ClockValuation::new(vec![fraction(1, 4)]);
        armed.store(true, Ordering::SeqCst);
        assert!(cell
            .contains_ready_fire(&ready, &fraction(1, 2), 1, &mut budget)
            .unwrap());
        armed.store(false, Ordering::SeqCst);
        let paid_polls = polls.load(Ordering::SeqCst);
        assert!(paid_polls > 1);
        let spent = *budget.storage;
        polls.store(0, Ordering::SeqCst);
        stop_at.store(paid_polls / 2, Ordering::SeqCst);
        armed.store(true, Ordering::SeqCst);
        assert!(matches!(
            cell.contains_ready_fire(&ready, &fraction(1, 2), 1, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert!(
            *budget.storage > spent,
            "the already-paid point buffer is not refunded"
        );
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            cell.contains_ready_fire(&ready, &fraction(1, 2), 1, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(
            *budget.storage, spent,
            "original cancellation remains ahead of the ceiling"
        );
    }

    #[trace("FR-196-AC-30", "FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn original_fire_membership_preserves_strict_rational_time_and_existential_proposals() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let ready = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
        let (mut cell, _) = LawCell::new(&ready, &[0], &[3], 1, 2, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        cell.bound(
            0,
            cell.winner,
            &Integer::from(cell.shift).neg(),
            true,
            &mut budget,
        )
        .unwrap();
        cell.bound(
            cell.winner,
            0,
            &Integer::from(cell.shift + 1),
            true,
            &mut budget,
        )
        .unwrap();
        assert!(
            cell.contains_initial_fire(
                &Rational::new(Integer::from(1_u64), Integer::from(2_u64)).unwrap(),
                1,
                &mut budget
            )
            .unwrap(),
            "the second proposal remains existentially later than the rational winner"
        );
        for endpoint in [0_u64, 1_u64] {
            assert!(
                !cell
                    .contains_initial_fire(
                        &Rational::from_integer(Integer::from(endpoint)),
                        1,
                        &mut budget
                    )
                    .unwrap(),
                "strict source boundaries are not replaced by their closure"
            );
        }
        let later = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(1)]).unwrap();
        let (mut later, _) = LawCell::new(&later, &[0], &[3], 1, 1, &mut budget).unwrap();
        later.minimum(&[0], &mut budget).unwrap();
        assert!(
            later
                .contains_initial_fire(
                    &Rational::from_integer(Integer::from(1_u64)),
                    1,
                    &mut budget
                )
                .is_err(),
            "a later Ready point is not silently substituted for the original zero point"
        );
    }

    #[trace("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_law_cell_bounds_fund_only_the_copy_the_constraint_uses() {
        let cancel = Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.scalar_bits = 65_536;
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let relation = Zone::universe(2);
        let array = u64::try_from(4 * std::mem::size_of::<Option<Integer>>()).unwrap();
        let mut cell = LawCell {
            relation,
            shift: 0,
            proposals: vec![1],
            winner: 1,
            original_tie: vec![1],
            source_ages: Vec::new(),
        };
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        // Nonnegativity already implies 0-x <= 0; no matrix copy occurs.
        budget.limits.storage_bytes = *budget.storage;
        cell.bound(0, 1, &Integer::from(0_u64), false, &mut budget)
            .unwrap();
        assert_eq!(*budget.storage, 23);
        let original = cell.relation.clone();
        budget.limits.storage_bytes = *budget.storage + array - 1;
        assert!(matches!(
            cell.bound(1, 0, &Integer::from(2_u64), false, &mut budget),
            Err(Error::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        assert_eq!(*budget.storage, 23);
        assert_eq!(cell.relation, original);
        budget.limits.storage_bytes += 1;
        cell.bound(1, 0, &Integer::from(2_u64), false, &mut budget)
            .unwrap();
        assert_eq!(
            *budget.storage,
            23 + array,
            "inline cells do not allocate the configured 65536-bit maximum"
        );
        let closed = cell.relation.clone();
        // Repeating the same bound remains a no-copy operation at a spent ceiling.
        cell.bound(1, 0, &Integer::from(2_u64), false, &mut budget)
            .unwrap();
        assert_eq!(*budget.storage, 23 + array);
        budget.limits.storage_bytes = *budget.storage;
        budget
            .constrain(&mut cell.relation, 1, 0, &Integer::from(2_u64), false)
            .unwrap();
        assert_eq!(
            *budget.storage,
            23 + array,
            "corner constraints reuse the same actual-copy owner"
        );
        let fork_bytes = array + 2 * u64::try_from(std::mem::size_of::<usize>()).unwrap();
        budget.limits.storage_bytes = *budget.storage + fork_bytes;
        let fork = cell.fork(&mut budget).unwrap();
        assert_eq!(fork.relation, closed);
        assert_eq!(fork.proposals, cell.proposals);
        assert_eq!(fork.original_tie, cell.original_tie);
        assert_eq!(*budget.storage, 23 + array + fork_bytes);
        cancel.cancel(filament_exact::CancelCause::Deadline);
        assert!(matches!(
            cell.bound(1, 0, &Integer::from(2_u64), false, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(cell.relation, closed);
    }

    #[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
    #[test]
    fn general_workload_two_proposals_share_original_origins_and_distinguish_open_windows() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(
            &[2, 2],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
            ],
        )
        .unwrap();
        let (base, ages) = LawCell::new(&region, &[0, 1], &[2, 2], 2, 1, &mut budget).unwrap();
        let (Age::Origin(left), Age::Origin(right)) = (&ages[0], &ages[1]) else {
            panic!("original live origins");
        };
        let mut a = base.fork(&mut budget).unwrap();
        let q = a.proposals[0];
        a.bound(q, *left, &Integer::from(1_u64), false, &mut budget)
            .unwrap();
        a.bound(*left, q, &Integer::from(-1_i64), false, &mut budget)
            .unwrap();
        let mut b = base.fork(&mut budget).unwrap();
        b.bound(q, *right, &Integer::from(1_u64), false, &mut budget)
            .unwrap();
        b.bound(*right, q, &Integer::from(-1_i64), false, &mut budget)
            .unwrap();
        assert!(
            a.same_unique_proposal(&b, 0, &mut budget).unwrap(),
            "different origin names denote the same exact point throughout this source region"
        );
        let mut another = base.fork(&mut budget).unwrap();
        another.given(0, 1, &mut budget).unwrap();
        assert!(
            !a.same_unique_proposal(&another, 0, &mut budget).unwrap(),
            "distinct lawful point windows are residual choices"
        );
        assert!(
            !base.same_unique_proposal(&base, 0, &mut budget).unwrap(),
            "an interval is not made deterministic by a shared rounded corner"
        );
        let mut empty = base.fork(&mut budget).unwrap();
        empty
            .bound(*left, 0, &Integer::from(0_u64), false, &mut budget)
            .unwrap();
        assert!(
            empty
                .same_unique_proposal(&another, 0, &mut budget)
                .unwrap(),
            "empty same-Ready intersections contribute no alternative"
        );
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-18")]
    #[test]
    fn general_law_cell_strict_free_winner_keeps_its_original_law_at_a_rounded_given_endpoint() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(&[], &[]).unwrap();
        let (mut cell, ages) = LawCell::new(&region, &[], &[], 0, 2, &mut budget).unwrap();
        assert!(ages.is_empty());
        cell.given(0, 1, &mut budget).unwrap();
        cell.minimum(&[1], &mut budget).unwrap();
        // The free proposal is strictly positive and below the fixed Given1.
        let free = cell.proposals[1];
        cell.bound(0, free, &Integer::from(cell.shift).neg(), true, &mut budget)
            .unwrap();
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
        let closed = cell.close_lawful(&mut budget).unwrap().unwrap();
        assert_eq!(closed.original_tie, vec![1]);
        let mut endpoint = closed.relation;
        let one = Integer::from(cell.shift + 1);
        endpoint.constrain(free, 0, &one, false).unwrap();
        endpoint.constrain(0, free, &one.neg(), false).unwrap();
        assert!(
            !endpoint.is_empty(),
            "the same numerical endpoint can contain the original strict winner"
        );
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_law_cell_contradictory_whole_strict_cells_do_not_acquire_closure_edges() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region = CheckerRegion::from_places(&[], &[]).unwrap();
        let (mut cell, _) = LawCell::new(&region, &[], &[], 0, 2, &mut budget).unwrap();
        cell.given(0, 1, &mut budget).unwrap();
        cell.given(1, 1, &mut budget).unwrap();
        cell.minimum(&[1], &mut budget).unwrap();
        assert!(cell.close_lawful(&mut budget).unwrap().is_none());
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-14", "FSpec-FR-725-AC-18")]
    #[test]
    fn general_law_cell_prefire_region_authenticates_joint_model_commit_fraction_order() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let source = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
        let (mut cell, ages) = LawCell::new(&source, &[0], &[3], 1, 2, &mut budget).unwrap();
        cell.given(0, 1, &mut budget).unwrap();
        cell.minimum(&[1], &mut budget).unwrap();
        let honest = CheckerRegion::from_places(
            &[3, 2],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
            ],
        )
        .unwrap();
        let forged = CheckerRegion::from_places(
            &[3, 2],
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
        let mut altered = cell.clone();
        assert!(cell
            .prefire_region(&honest, &[0], &[3, 2], &ages, 1, &mut budget)
            .unwrap());
        assert!(!altered
            .prefire_region(&forged, &[0], &[3, 2], &ages, 1, &mut budget)
            .unwrap());
    }

    #[trace(
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18",
        "FR-204-AC-20"
    )]
    #[test]
    fn actual_saturated_source_origins_preserve_values_larger_than_shift() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let region =
            CheckerRegion::from_places(&[2, 2], &[ClockPlace::Saturated, ClockPlace::Saturated])
                .unwrap();
        let (_, old) = LawCell::new(&region, &[0, 1], &[2, 2], 2, 1, &mut budget).unwrap();
        assert!(old.iter().all(|age| matches!(age, Age::Above(_))));
        let (mut cell, ages) =
            LawCell::new_for_actual_ready(&region, &[0, 1], &[2, 2], 2, 1, &mut budget).unwrap();
        assert!(ages.iter().all(|age| matches!(age, Age::Origin(_))));
        cell.minimum(&[0], &mut budget).unwrap();
        let equal = ClockValuation::new(vec![fraction(1001, 4), fraction(1001, 4)]);
        let distinct = ClockValuation::new(vec![fraction(1001, 4), fraction(1003, 4)]);
        assert!(cell.contains_ready(&equal, 1, &mut budget).unwrap());
        assert!(
            cell.contains_ready(&distinct, 1, &mut budget).unwrap(),
            "both origins are negative; saturation cannot clamp either actual age"
        );
        let split = cell
            .split_age_equality(&ages[0], &ages[1], &mut budget)
            .unwrap();
        for (ready, expected) in [(&equal, true), (&distinct, false)] {
            let mut matches = Vec::new();
            for (truth, branch) in &split {
                if branch
                    .contains_ready_fire(ready, &fraction(7, 4), 1, &mut budget)
                    .unwrap()
                {
                    matches.push(*truth);
                }
            }
            assert_eq!(matches, vec![expected], "old saturated source identities keep their exact native value equality at a later event");
        }
        let reset = Age::Fixed(Integer::from(0_u64));
        let mut legal = 0;
        for (truth, branch) in cell
            .split_age_equality(&ages[0], &reset, &mut budget)
            .unwrap()
        {
            if branch.contains_ready(&distinct, 1, &mut budget).unwrap() {
                legal += 1;
                assert!(
                    !truth,
                    "a nonnegative wait cannot equate a large carried source age with reset0"
                );
            }
        }
        assert_eq!(legal, 1);
    }

    #[trace(
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18",
        "FR-204-AC-20"
    )]
    #[test]
    fn symbolic_native_age_equality_partitions_one_joint_source_and_winner() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let source = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
        let (mut cell, ages) = LawCell::new(&source, &[0], &[3], 1, 1, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let branches = cell
            .split_age_equality(&ages[0], &Age::Fixed(Integer::from(1_u64)), &mut budget)
            .unwrap();
        assert_eq!(branches.len(), 3);
        let ready = ClockValuation::new(vec![fraction(0, 1)]);
        for elapsed in [
            fraction(0, 1),
            fraction(1, 2),
            fraction(1, 1),
            fraction(3, 2),
            fraction(2, 1),
        ] {
            let mut matches = Vec::new();
            for (truth, branch) in &branches {
                if branch
                    .contains_ready_fire(&ready, &elapsed, 1, &mut budget)
                    .unwrap()
                {
                    matches.push(*truth);
                }
            }
            assert_eq!(
                matches,
                vec![elapsed == fraction(1, 1)],
                "strict inequality sides cannot overlap equality"
            );
        }
        assert!(
            cell.split_age_equality(&Age::Above(Integer::from(2_u64)), &ages[0], &mut budget)
                .is_err(),
            "a forgotten saturated value cannot acquire an equality witness"
        );
        let spent = *budget.storage;
        cancel.cancel(filament_exact::CancelCause::Deadline);
        budget.limits.storage_bytes = spent;
        assert!(matches!(
            cell.split_age_equality(&ages[0], &ages[0], &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        let atom = PlaceConstraint::new(
            0,
            fsl_eval::simulation::model::evaluator_clock_op(
                filament_checked::model::task::ClockOp::Equal,
            ),
            fraction(1, 1),
        );
        assert!(matches!(
            cell.split_atom(None, &ages, &atom, 1, &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            cell.split_age_equality(&ages[0], &ages[0], &mut budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(*budget.storage, spent);
    }

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_law_cell_original_equality_atom_has_disjoint_complete_strict_branches() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let source = CheckerRegion::from_places(&[5], &[ClockPlace::Integer(0)]).unwrap();
        let (mut cell, ages) = LawCell::new(&source, &[0], &[5], 1, 2, &mut budget).unwrap();
        cell.given(0, 4, &mut budget).unwrap();
        cell.minimum(&[1], &mut budget).unwrap();
        let atom = PlaceConstraint::new(
            0,
            fsl_eval::simulation::model::evaluator_clock_op(
                filament_checked::model::task::ClockOp::Equal,
            ),
            Rational::from_integer(Integer::from(1_u64)),
        );
        let branches = cell.split_atom(None, &ages, &atom, 2, &mut budget).unwrap();
        assert_eq!(
            branches.len(),
            3,
            "x=1, x<1 and x>1 all have lawful waits before Given2"
        );
        for ticks in 0..=4_u64 {
            let mut matches = 0;
            for (truth, branch) in &branches {
                let mut point = branch.clone();
                point
                    .equal_constant(
                        point.winner,
                        &Integer::from(point.shift + ticks),
                        &mut budget,
                    )
                    .unwrap();
                if !point.relation.is_empty() {
                    matches += 1;
                    assert_eq!(*truth, ticks == 2);
                }
            }
            assert_eq!(
                matches,
                usize::from(ticks < 4),
                "original strict minimum at tick {ticks}"
            );
        }
    }
    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    #[test]
    fn general_causal_assignment_preserves_the_original_law_on_both_sides_of_one_rounded_endpoint()
    {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let source = CheckerRegion::from_places(&[], &[]).unwrap();
        let zero = Rational::from_integer(Integer::from(0_u64));
        let one = Rational::from_integer(Integer::from(1_u64));
        let two = Rational::from_integer(Integer::from(2_u64));
        let eta = Rational::new(Integer::from(1_u64), Integer::from(16_u64)).unwrap();
        // No model ages: [0, absolute plan anchor, Given1, free proposal, winner].
        let endpoint = vec![
            zero.clone(),
            one.clone(),
            two.clone(),
            two.clone(),
            two.clone(),
        ];
        for (original, free_wins) in [(vec![1_usize], true), (vec![0_usize], false)] {
            let (mut cell, _) = LawCell::new(&source, &[], &[], 0, 2, &mut budget).unwrap();
            cell.given(0, 1, &mut budget).unwrap();
            cell.minimum(&original, &mut budget).unwrap();
            assert!(cell
                .covers_ready(&source, &[], &[], 0, &mut budget)
                .unwrap());
            let result = cell
                .realize_assignment(
                    &endpoint,
                    std::slice::from_ref(&one),
                    &zero,
                    &eta,
                    &mut budget,
                )
                .unwrap()
                .unwrap();
            assert_eq!(result[1], one);
            assert_eq!(
                result[2], two,
                "current Given draw is fixed, never perturbed or redrawn"
            );
            if free_wins {
                assert!(result[3] < result[2]);
                assert_eq!(result[4], result[3]);
            } else {
                assert!(result[3] > result[2]);
                assert_eq!(result[4], result[2]);
            }
            assert_eq!(
                cell.original_tie, original,
                "equal rounded endpoints never manufacture a tie"
            );
            for (value, rounded) in result.iter().zip(&endpoint) {
                assert!(value.sub(rounded) <= eta && rounded.sub(value) <= eta);
            }
        }
    }
    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    #[test]
    fn original_proposal_region_uses_its_own_timestamp_and_preserves_the_minimum() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let source = CheckerRegion::from_places(&[4], &[ClockPlace::Integer(0)]).unwrap();
        let (mut cell, ages) = LawCell::new(&source, &[0], &[4], 1, 2, &mut budget).unwrap();
        cell.given(0, 1, &mut budget).unwrap();
        cell.given(1, 2, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let later =
            CheckerRegion::from_places(&[4, 4], &[ClockPlace::Integer(2), ClockPlace::Integer(2)])
                .unwrap();
        let mut winner = cell.fork(&mut budget).unwrap();
        assert!(
            !winner
                .prefire_region(&later, &[0], &[4, 4], &ages, 3, &mut budget)
                .unwrap(),
            "the original winner is at 1, not the later proposal at 2"
        );
        assert!(cell
            .region_at(Some(1), &later, &[0], &[4, 4], &ages, 3, &mut budget)
            .unwrap());
        assert_eq!(
            cell.original_tie,
            [0],
            "observing a nonwinner never recomputes the minimum"
        );
        assert!(cell.close_lawful(&mut budget).unwrap().is_some());
        assert!(cell
            .region_at(Some(2), &later, &[0], &[4, 4], &ages, 3, &mut budget)
            .is_err());
        assert!(
            cell.region_at(Some(1), &later, &[0], &[4, 4], &ages, 2, &mut budget)
                .is_err(),
            "an invented smaller timer cap is not native region metadata"
        );
    }

    #[trace("FR-204-AC-11", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn original_proposal_region_keeps_joint_model_timer_ranks_and_strict_open_ends() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let source = CheckerRegion::from_places(&[3], &[ClockPlace::Integer(0)]).unwrap();
        let (mut cell, ages) = LawCell::new(&source, &[0], &[3], 1, 2, &mut budget).unwrap();
        cell.given(0, 0, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let honest = CheckerRegion::from_places(
            &[3, 3],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
                ClockPlace::Open {
                    integer: 0,
                    class: 1,
                },
            ],
        )
        .unwrap();
        let forged = CheckerRegion::from_places(
            &[3, 3],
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
        let mut altered = cell.fork(&mut budget).unwrap();
        assert!(
            !altered
                .region_at(Some(1), &forged, &[0], &[3, 3], &ages, 2, &mut budget)
                .unwrap(),
            "the same original zero model clock and timer cannot acquire different fractions"
        );
        assert!(cell
            .region_at(Some(1), &honest, &[0], &[3, 3], &ages, 2, &mut budget)
            .unwrap());
        assert!(cell.close_lawful(&mut budget).unwrap().is_some());
        cell.given(1, 0, &mut budget).unwrap();
        assert!(
            cell.close_lawful(&mut budget).unwrap().is_none(),
            "the common closure endpoint 0 is not a lawful actual proposal in (0,1)"
        );
    }

    #[trace(
        "FR-204-AC-11",
        "FR-921-AC-33",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-18"
    )]
    #[test]
    fn joint_proposal_order_restricts_the_same_strict_cell_before_closure() {
        use std::cmp::Ordering;
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let source = CheckerRegion::from_places(&[], &[]).unwrap();
        let (mut cell, ages) = LawCell::new(&source, &[], &[], 0, 3, &mut budget).unwrap();
        cell.given(0, 0, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        let open = CheckerRegion::from_places(
            &[2],
            &[ClockPlace::Open {
                integer: 0,
                class: 1,
            }],
        )
        .unwrap();
        for racer in [1, 2] {
            assert!(cell
                .region_at(Some(racer), &open, &[], &[2], &ages, 1, &mut budget)
                .unwrap());
        }
        let mut equal = cell.fork(&mut budget).unwrap();
        assert!(equal
            .proposal_order(1, 2, Ordering::Equal, &mut budget)
            .unwrap());
        assert!(!equal
            .proposal_order(1, 2, Ordering::Greater, &mut budget)
            .unwrap());
        assert!(cell
            .proposal_order(1, 2, Ordering::Less, &mut budget)
            .unwrap());
        let mut closed = cell.close_lawful(&mut budget).unwrap().unwrap();
        let left = cell.proposals[1];
        let right = cell.proposals[2];
        budget
            .constrain(
                &mut closed.relation,
                left,
                right,
                &Integer::from(0_u64),
                false,
            )
            .unwrap();
        budget
            .constrain(
                &mut closed.relation,
                right,
                left,
                &Integer::from(0_u64),
                false,
            )
            .unwrap();
        let origin = Integer::from(cell.shift);
        for proposal in [left, right] {
            budget
                .constrain(&mut closed.relation, proposal, 0, &origin, false)
                .unwrap();
            budget
                .constrain(&mut closed.relation, 0, proposal, &origin.neg(), false)
                .unwrap();
        }
        assert!(
            !closed.relation.is_empty(),
            "the native closed DBM admits the shared zero-delay corner"
        );
        assert_eq!(closed.original_tie, [0]);
        assert_eq!(cell.original_tie, [0]);
        assert!(
            !cell
                .proposal_order(1, 2, Ordering::Equal, &mut budget)
                .unwrap(),
            "that closure equality cannot satisfy the original strict joint assignment"
        );
        assert!(cell
            .proposal_order(3, 1, Ordering::Less, &mut budget)
            .is_err());
    }
    #[trace("FR-204-AC-45", "FR-202-AC-8")]
    #[test]
    fn native_class_successor_callbacks_keep_one_paid_budget_prefix_before_append_denial() {
        use std::cell::RefCell;
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 23;
        let budget = RefCell::new(Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        });
        let source = CheckerRegion::from_places(&[2], &[ClockPlace::Integer(0)])
            .unwrap()
            .with_race_clock(2)
            .unwrap();
        let mut chain = Vec::new();
        let result = crate::probability_certificate::document::timed::run::class_row_successors(
            source,
            1,
            1,
            0,
            &mut chain,
            || budget.borrow_mut().work(1),
            |region| {
                let mut budget = budget.borrow_mut();
                let bound = budget.limits.storage_bytes;
                let cancel = budget.cancel;
                let Budget { meter, storage, .. } = &mut *budget;
                let mut admission =
                    crate::ProbabilityKeyAdmission::new(meter, storage, bound, cancel);
                region
                    .successor_with_budget(&mut admission, cancel)
                    .map_err(|error| admission.refusal(error))
            },
            |chain, region| {
                let mut budget = budget.borrow_mut();
                budget.limits.storage_bytes = *budget.storage;
                budget.reserve_vector(chain, 1)?;
                chain.push(region);
                Ok(())
            },
        );
        assert!(matches!(
            result,
            Err(Error::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        assert!(
            chain.is_empty() && chain.capacity() == 0,
            "append refuses before allocating the native chain"
        );
        assert!(
            *budget.borrow().storage > 23,
            "the original admitted native successor remains paid, without a fresh ledger or refund"
        );
    }
}
