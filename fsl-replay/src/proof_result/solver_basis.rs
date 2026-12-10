// SPDX-License-Identifier: AGPL-3.0-or-later
//! The values of a bounded-solver proof basis (FR-193): the method and
//! outcome a provider reports and the horizon and coverage of its result.

use crate::hybrid_replay::HybridTrace;
use filament_exact::Rational;
use fsl_semantics::check::{CheckedHybridClaim, HybridClock, HybridHorizon};
use serde::ser::SerializeStruct;
use serde::{Serialize, Serializer};
use std::collections::BTreeSet;

/// The dimension of a bounded solver result established complete.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum BoundDimension {
    /// Every behavior's jumps through the given time are within `jumps`.
    Time,
    /// Every behavior's first `jumps` jumps occur within `horizon`.
    Jumps,
}

/// A non-negative time horizon, an exact rational number of seconds.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct SolverHorizon(Rational);

/// A negative horizon was offered.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NegativeHorizon;

impl SolverHorizon {
    /// `seconds` as a horizon; a negative number is refused.
    pub fn new(seconds: Rational) -> Result<Self, NegativeHorizon> {
        if seconds.numerator().is_negative() {
            Err(NegativeHorizon)
        } else {
            Ok(Self(seconds))
        }
    }

    /// The horizon in seconds.
    pub(crate) const fn seconds(&self) -> &Rational {
        &self.0
    }
}

impl Serialize for SolverHorizon {
    /// FR-250's `ExactRational` wire: decimal-string components, so a
    /// numerator beyond 2^53 keeps its precision for JSON consumers.
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut object = serializer.serialize_struct("SolverHorizon", 2)?;
        object.serialize_field("numerator", &self.0.numerator().to_string())?;
        object.serialize_field("denominator", &self.0.denominator().to_string())?;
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

    /// Whether the method, outcome and coverage form a sound proof triple.
    pub fn is_sound_for(self, outcome: &SolverOutcome, coverage: &SolverCoverage) -> bool {
        matches!(
            (self, outcome, coverage),
            (
                Self::DeltaComplete,
                SolverOutcome::Unsat,
                SolverCoverage::Bounded { .. }
            ) | (
                Self::FlowpipeOutwardRounded,
                SolverOutcome::EnclosureDisjoint,
                SolverCoverage::Bounded { .. }
            ) | (
                Self::InductiveEnclosure,
                SolverOutcome::EnclosureDisjoint,
                SolverCoverage::Inductive
            )
        )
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
#[derive(Clone, Debug, Eq, PartialEq)]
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
#[derive(Clone, Debug, Eq, PartialEq)]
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
    /// unbounded, which no bounded proof covers.
    pub fn of(claim: &CheckedHybridClaim) -> Self {
        match (claim.clock, &claim.horizon) {
            (HybridClock::ModelTime, Some(HybridHorizon::Seconds(seconds))) => {
                Self::ModelTime(SolverHorizon::new(seconds.clone()).ok())
            }
            (HybridClock::ModelSteps, Some(HybridHorizon::Positions(positions))) => {
                Self::ModelSteps(Some(*positions))
            }
            (HybridClock::ModelSteps, _) => Self::ModelSteps(None),
            (HybridClock::ModelTime, _) => Self::ModelTime(None),
        }
    }
}

/// The part of a hybrid behavior a solver result established (FR-250).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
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

impl SolverCoverage {
    /// Whether this coverage includes every state a claim can read.
    pub fn covers(&self, claim: &ClaimHorizon) -> bool {
        match (self, claim) {
            (Self::Inductive, _) => true,
            (
                Self::Bounded {
                    horizon,
                    exhaustive,
                    ..
                },
                ClaimHorizon::ModelTime(Some(required)),
            ) => {
                horizon.seconds() >= required.seconds()
                    && exhaustive.contains(&BoundDimension::Time)
            }
            (
                Self::Bounded {
                    jumps, exhaustive, ..
                },
                ClaimHorizon::ModelSteps(Some(required)),
            ) => {
                *jumps >= *required
                    && (*required == 0 || exhaustive.contains(&BoundDimension::Jumps))
            }
            (
                Self::Bounded { .. },
                ClaimHorizon::ModelTime(None) | ClaimHorizon::ModelSteps(None),
            ) => false,
        }
    }
}
