// SPDX-License-Identifier: AGPL-3.0-or-later
//! The claim forms, analysis kinds and bound sides a proof result names.

use crate::product_action::ProductAction;
use filament_exact::Rational;
use serde::Serialize;

/// The claim form a target selects (FSpec FR-485 "Forms").
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ContractForm {
    /// An invariant clause: `initial-state` and `preservation`.
    Invariant,
    /// A `pre` or `post` clause.
    Clause,
    /// An operation's frame.
    Frame,
    /// A step relation every execution of which is bound.
    StepRelation,
    /// A refinement's per-step simulation obligation.
    Simulation,
}

impl ContractForm {
    /// The form's wire spelling (FSpec FR-485 "Forms").
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Invariant => "invariant",
            Self::Clause => "clause",
            Self::Frame => "frame",
            Self::StepRelation => "step-relation",
            Self::Simulation => "simulation",
        }
    }
}

/// Why the arm does not decide an item (FSpec FR-483 `unsupported`, whose
/// `detail.reason` names it).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ContractCheckUnsupported {
    /// The item's operation has an implementation binding, and the arm
    /// holds no implementation engine (FR-485 "Clause", "Frame").
    NoImplementationEngine,
    /// A `frame` item whose operation has no implementation binding: the
    /// contract relation assumes the frame (FR-485 "Frame"); or a
    /// `simulation` item over a refinement that declares a hidden field, a
    /// history field or an `any` row, which has no per-step reading
    /// (FR-485 "Simulation", FR-485-AC-14).
    NoContractLevelReading,
    /// The model's pre-states hold a relationship extent, which the arm does
    /// not range over.
    RelationshipState,
    /// The model holds a clock member, which has no value domain here.
    ClockMember,
    /// A field of the model has no finite domain.
    FieldDomain,
}

impl ContractCheckUnsupported {
    /// The reason's wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoImplementationEngine => "no-implementation-engine",
            Self::NoContractLevelReading => "no-contract-level-reading",
            Self::RelationshipState => "relationship-state-not-enumerable",
            Self::ClockMember => "clock-member-not-enumerable",
            Self::FieldDomain => "field-domain-not-enumerable",
        }
    }
}

/// The claim form a target selects (FSpec FR-484 "Forms").
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ClaimForm {
    /// A Boolean clause: a `Boolean` function declaration's own occurrence.
    Clause,
    /// A scalar operation application of a function body.
    ScalarOperation,
}

impl ClaimForm {
    /// The form's wire spelling (FSpec FR-484 "Forms").
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Clause => "clause",
            Self::ScalarOperation => "scalar-operation",
        }
    }
}

/// ADR-026 RT-7's analysis, FSpec FR-419's spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ClosedFormAnalysis {
    /// Fixed-priority response-time analysis.
    #[serde(rename = "fixed-priority")]
    FixedPriorityRta,
    /// The EDF processor-demand test with Quick Processor-demand Analysis.
    #[serde(rename = "edf")]
    EdfQpa,
    /// AMC-rtb.
    #[serde(rename = "amc-rtb")]
    AmcRtb,
}

/// Whether the certified initial value satisfies the checked claim's bound.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilityBoundSide {
    /// The value satisfies an authored `>=` bound.
    AtLeast,
    /// The value satisfies an authored `<=` bound.
    AtMost,
}

/// The side of the violating quantity a subsystem certificate bounds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SubsystemBoundKind {
    /// `x <= F(x)`: a lower bound on the violating quantity.
    Lower,
    /// `F(y) <= y` with a properness ranking: an upper bound on the value.
    Upper,
}

/// Internal operations on [`SubsystemBoundKind`] used by higher replay layers.
#[doc(hidden)]
pub trait SubsystemBoundKindExt: Sized {
    fn as_str(&self) -> &'static str;
}

impl SubsystemBoundKindExt for SubsystemBoundKind {
    fn as_str(&self) -> &'static str {
        match self {
            Self::Lower => "lower",
            Self::Upper => "upper",
        }
    }
}

/// One scheduler choice at a product state.
#[derive(Clone, Debug, PartialEq)]
pub enum ProbabilisticSchedulerChoice {
    /// A deterministic product action.
    Deterministic(ProductAction),
    /// An exact-rational distribution over product actions.
    Randomized(Vec<(ProductAction, Rational)>),
}
