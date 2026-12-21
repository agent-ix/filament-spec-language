// SPDX-License-Identifier: AGPL-3.0-or-later
//! The values of a bounded-solver proof basis (FR-193): the method and
//! outcome a provider reports and the horizon and coverage of its result.

use crate::hybrid_replay::HybridTrace;
use filament_exact::Rational;
use fsl_semantics::check::{CheckedHybridClaim, HybridClock, HybridHorizon};
use serde::ser::SerializeStruct;
use serde::{Serialize, Serializer};
use std::collections::BTreeSet;

pub use crate::proof_result::bound_dimension::BoundDimension;

/// A non-negative time horizon, an exact rational number of seconds.
#[derive(Debug, Eq, Hash, PartialEq)]
pub struct SolverHorizon(Box<HorizonParts>);

/// A horizon's seconds and their canonical decimal spellings, made under the
/// constructing route's bounds so the basis writes without a second bounded
/// pass.
#[derive(Debug, Eq, Hash, PartialEq)]
struct HorizonParts {
    seconds: Rational,
    numerator: String,
    denominator: String,
}

/// Why a horizon was not constructed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NegativeHorizon {
    /// A negative horizon was offered.
    Negative,
    /// The caller's bounds stopped spelling the horizon.
    Stopped(filament_exact::Stop),
}

impl SolverHorizon {
    /// `seconds` as a horizon, spelled under the caller's bounds; a negative
    /// number is refused.
    ///
    /// # Errors
    /// [`NegativeHorizon::Negative`], or the stop spelling the parts raised.
    pub fn new(
        seconds: Rational,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, NegativeHorizon> {
        if seconds.numerator().is_negative() {
            return Err(NegativeHorizon::Negative);
        }
        let spell = |value: &filament_exact::Integer| {
            value
                .to_decimal_text(bounds, storage)
                .map(|text| text.as_str().to_owned())
                .map_err(NegativeHorizon::Stopped)
        };
        Ok(Self(Box::new(HorizonParts {
            numerator: spell(seconds.numerator())?,
            denominator: spell(seconds.denominator())?,
            seconds,
        })))
    }

    /// The horizon in seconds.
    pub const fn seconds(&self) -> &Rational {
        &self.0.seconds
    }

    /// A copy under the caller's bounds and storage.
    ///
    /// # Errors
    /// The kernel stop copying the seconds raised.
    pub fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self(Box::new(HorizonParts {
            seconds: self.0.seconds.checked_copy(bounds, storage)?,
            numerator: self.0.numerator.clone(),
            denominator: self.0.denominator.clone(),
        })))
    }
}

impl Serialize for SolverHorizon {
    /// FR-250's `ExactRational` wire: decimal-string components, so a
    /// numerator beyond 2^53 keeps its precision for JSON consumers.
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut object = serializer.serialize_struct("SolverHorizon", 2)?;
        object.serialize_field("numerator", &self.0.numerator)?;
        object.serialize_field("denominator", &self.0.denominator)?;
        object.end()
    }
}

/// The kind of method a provider ran. FSL decides soundness from the kind
/// (FSpec FR-193), never from a provider's say-so.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SolverMethod {
    /// A δ-complete solver: its `unsat` is sound for bounded unreachability.
    DeltaComplete,
    /// A flowpipe computed with outward rounding: its enclosure is sound.
    FlowpipeOutwardRounded,
    /// A flowpipe without outward rounding: no result of it is sound.
    FlowpipeUnrounded,
    /// An inductive enclosure proves every time and jump count.
    InductiveEnclosure,
    /// A method outside FSpec FR-193's classified solver methods.
    Unclassified,
}

impl SolverMethod {
    /// The method's wire spelling in a `bounded-solver` basis.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DeltaComplete => "delta-complete",
            Self::FlowpipeOutwardRounded => "flowpipe-outward-rounded",
            Self::FlowpipeUnrounded => "flowpipe-unrounded",
            Self::InductiveEnclosure => "inductive-enclosure",
            Self::Unclassified => "unclassified",
        }
    }
}

impl Serialize for SolverMethod {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

/// The budget that stopped a solver. A time stop carries no seconds, so a
/// stored record never depends on the requested limit.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SolverStop {
    /// The wall-clock budget ran out: settles `incomplete`, `timed-out`.
    Time,
    /// The step budget ran out after this many steps: settles `incomplete`,
    /// `limit-reached` naming `max_solver_steps`.
    Steps(u64),
}

/// A provider's outcome (FR-250 Inputs). The outcomes that report a possible
/// violation carry the path the solver reports to it, if any.
#[derive(Debug, Eq, PartialEq)]
pub enum SolverOutcome {
    /// The unsafe set is unreachable.
    Unsat,
    /// A δ-satisfying point exists: a possible violation, not a witness.
    DeltaSat(Option<Box<HybridTrace>>),
    /// A flowpipe enclosure is disjoint from the unsafe set.
    EnclosureDisjoint,
    /// A flowpipe enclosure meets the unsafe set.
    EnclosureMeetsUnsafe(Option<Box<HybridTrace>>),
    /// The solver could not decide.
    Unknown(Option<Box<HybridTrace>>),
    /// The model has no initial state; no behavior establishes a proof.
    NoInitialState,
    /// A budget stopped the solver.
    Stopped(SolverStop),
}

impl SolverOutcome {
    /// The path to the possible violation the solver reported, if any.
    pub fn trace(&self) -> Option<&HybridTrace> {
        match self {
            Self::DeltaSat(trace) | Self::EnclosureMeetsUnsafe(trace) | Self::Unknown(trace) => {
                trace.as_deref()
            }
            Self::Unsat | Self::EnclosureDisjoint | Self::NoInitialState | Self::Stopped(_) => None,
        }
    }
}

/// The clock and horizon of the checked hybrid claim whose proof is being
/// settled. A missing horizon names an unbounded claim.
#[derive(Debug, Eq, PartialEq)]
pub enum ClaimHorizon {
    /// A duration in exact seconds under `model-time`.
    ModelTime(Option<SolverHorizon>),
    /// A count of positions under `model-steps`, never converted to seconds.
    ModelSteps(Option<u64>),
}

impl ClaimHorizon {
    /// The clock and horizon of `claim`, as S3 recorded them (FR-447
    /// "Horizon"); coverage is decided from nothing else. A horizon whose
    /// kind does not fit the clock, which S3 never records, reads as
    /// unbounded, which no bounded proof covers. The horizon is copied and
    /// spelled under the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop copying or spelling the horizon raised.
    pub fn of(
        claim: &CheckedHybridClaim,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(match (claim.clock, &claim.horizon) {
            (HybridClock::ModelTime, Some(HybridHorizon::Seconds(seconds))) => {
                let seconds = seconds.checked_copy(bounds, storage)?;
                match SolverHorizon::new(seconds, bounds, storage) {
                    Ok(horizon) => Self::ModelTime(Some(horizon)),
                    Err(NegativeHorizon::Negative) => Self::ModelTime(None),
                    Err(NegativeHorizon::Stopped(stop)) => return Err(stop),
                }
            }
            (HybridClock::ModelSteps, Some(HybridHorizon::Positions(positions))) => {
                Self::ModelSteps(Some(*positions))
            }
            (HybridClock::ModelSteps, _) => Self::ModelSteps(None),
            (HybridClock::ModelTime, _) => Self::ModelTime(None),
        })
    }
}

/// The part of a hybrid behavior a solver result established (FR-250).
#[derive(Debug, Eq, Hash, PartialEq)]
pub enum SolverCoverage {
    /// A finite time and jump bound, with the dimensions established complete.
    Bounded {
        /// The covered duration in exact seconds.
        horizon: SolverHorizon,
        /// The covered jump count.
        jumps: u64,
        /// Completeness established by the provider.
        exhaustive: BTreeSet<BoundDimension>,
    },
    /// Every time and every jump count.
    Inductive,
}
