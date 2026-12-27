// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared progress values used by the evaluator and replay spine.

extern crate alloc;

use alloc::{boxed::Box, string::String};

/// The whole binding one progress assertion is made under (FR-502 Inputs).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct LedgerBinding {
    /// The checked package's name.
    pub package: String,
    /// The checked clause identity.
    pub clause: filament_exact::NodeKey,
    /// The occurrence of the declaration.
    pub occurrence: u64,
    /// The clock binding name.
    pub clock: String,
    /// The selected profile identity.
    pub profile: String,
}

/// Whether the input is complete, and through which tick.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProgressCompleteness {
    /// Every observation stamped at or before `through` has been supplied.
    Complete {
        /// The last tick the assertion covers.
        through: u64,
    },
    /// No completeness is asserted.
    Incomplete,
}

/// The closure of a decision scope or of the surrounding execution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProgressClosure {
    /// Nothing more will be added.
    Closed,
    /// More may still be added.
    Open,
}

/// One position of an admitted trace, by identity and stamp.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ObservedPosition {
    /// The position's identity: the identity of its admitted observation.
    pub identity: String,
    /// The position's stamp: its tick, or its coordinate under event-position and fixed-sample.
    pub stamp: u64,
    /// FR-993 content fingerprint; `None` for every other position.
    pub fingerprint: Option<String>,
}

/// The progress a trace asserts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProgressAssertion {
    /// The watermark `W`.
    pub watermark: u64,
    /// The completeness assertion.
    pub completeness: ProgressCompleteness,
    /// The decision scope's closure.
    pub scope: ProgressClosure,
    /// The surrounding execution's closure.
    pub execution: ProgressClosure,
}

impl ProgressAssertion {
    /// Logical input bytes for the watermark, completeness and closure fields.
    pub const fn input_payload_bytes(self) -> usize {
        let through = match self.completeness {
            ProgressCompleteness::Complete { .. } => 8,
            ProgressCompleteness::Incomplete => 0,
        };
        8 + 1 + through + 1 + 1
    }
}

/// The dimension an assertion contradicts (FR-502 Outputs).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContradictedDimension {
    /// A watermark below the retained one.
    Watermark,
    /// A completeness assertion that retreats from the retained one, or a position the retained assertion did not cover.
    Completeness,
    /// A closure that reopens.
    Closure,
}

/// One side of a progress contradiction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProgressValue {
    /// A watermark.
    Watermark(u64),
    /// A completeness assertion.
    Completeness(ProgressCompleteness),
    /// The decision scope's closure.
    DecisionScope(ProgressClosure),
    /// The surrounding execution's closure.
    SurroundingExecution(ProgressClosure),
    /// A position the retained completeness assertion did not cover.
    Position(Box<ObservedPosition>),
    /// Covered history whose original observation can no longer be compared.
    MonitorBoundary {
        /// The binding's checked package identity.
        package: String,
        /// The binding's declaration occurrence.
        occurrence: u64,
        /// The binding's temporal profile.
        profile: String,
        /// The first absolute position whose identity could still be retained.
        first_position: u64,
    },
}

/// An assertion that contradicts the retained progress (FR-502 Outputs).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProgressContradiction {
    /// The contradicted dimension.
    pub dimension: ContradictedDimension,
    /// The binding's clock name.
    pub clock: String,
    /// The retained value.
    pub retained: ProgressValue,
    /// The asserted value.
    pub asserted: ProgressValue,
}
