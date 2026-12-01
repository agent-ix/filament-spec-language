// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-322 "Clock-reading predicate expression": the declared order of
//! the `clock_constraint` members of one `clock_predicate` part.
//!
//! The checker lists a part's constraints in this order when it keys the
//! `clock_predicate` a claim names, and the package writer sorts them with
//! the same key, so both write one node id. The order is the place path (each
//! step by its kind, then its payload), then the comparison by its rank, then
//! the bound as a number; the member key of FR-322 reads the same values.

use filament_exact::Rational;

/// The maximum of a slot step: a bounded maximum sorts below `unbounded`.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SlotMaximum {
    /// A declared maximum.
    Bounded(Rational),
    /// No declared maximum.
    Unbounded,
}

/// One step of a place path, ordered by its kind (field, tuple, union, slot)
/// and then its payload.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ClockStepOrder {
    /// A record field, by name.
    Field(Box<str>),
    /// A tuple position.
    Tuple(Rational),
    /// A union case, by name.
    Union(Box<str>),
    /// A collection slot.
    Slot {
        /// The collection kind's wire spelling.
        collection: Box<str>,
        /// The fewest elements the collection holds.
        minimum: Rational,
        /// The most elements it holds.
        maximum: SlotMaximum,
    },
}

/// The order key of one place-kind `clock_constraint`.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ClockConstraintOrder {
    path: Vec<ClockStepOrder>,
    comparison: u64,
    bound: Rational,
}

impl ClockConstraintOrder {
    /// The key of a constraint over the place `path`, comparing with the
    /// operator of rank `comparison` (`<`, `<=`, `=`, `>=`, `>` are 0 to 4)
    /// against `bound`.
    #[must_use]
    pub fn new(path: Vec<ClockStepOrder>, comparison: u64, bound: Rational) -> Self {
        Self {
            path,
            comparison,
            bound,
        }
    }
}
