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
use ix_trace_rs::implements;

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

/// The order of two parts of a `clock_predicate`, each given as its key nodes:
/// the predicate node, then the constraint nodes in their listed order. The
/// parts compare their key nodes in turn, and a part that is a proper prefix of
/// the other sorts first. The checker orders the parts it keys with this, and
/// the package writer orders the parts it writes with it, so both list them
/// alike.
#[implements("FR-254-AC-14")]
#[must_use]
pub fn clock_part_order<K: Ord>(left: &[K], right: &[K]) -> std::cmp::Ordering {
    left.cmp(right)
}

#[cfg(test)]
mod tests {
    use super::clock_part_order;
    use ix_trace_rs::trace;
    use std::cmp::Ordering;

    /// A part is compared by its key nodes in turn, a prefix first.
    #[trace("FR-254-AC-14")]
    #[test]
    fn parts_compare_their_key_nodes_in_turn_and_a_prefix_first() {
        assert_eq!(clock_part_order(&[1, 2], &[1, 3]), Ordering::Less);
        assert_eq!(clock_part_order(&[2], &[1, 9, 9]), Ordering::Greater);
        assert_eq!(clock_part_order(&[1], &[1, 2]), Ordering::Less);
        assert_eq!(clock_part_order(&[1, 2], &[1, 2]), Ordering::Equal);
    }
}
