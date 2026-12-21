// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-322 "Clock-reading predicate expression": the declared order of
//! the `clock_constraint` members of one `clock_predicate` part.
//!
//! The checker lists a part's constraints in this order when it keys the
//! `clock_predicate` a claim names, and the package writer sorts them with
//! the same key, so both write one node id. The order is the place path (each
//! step by its kind, then its payload), then the comparison by its rank, then
//! the bound as a number; the member key of FR-322 reads the same values.

use std::cmp::Ordering;

use filament_exact::{Bounds, Rational, Stop, StorageBudget};
use ix_trace_rs::implements;

use super::exact_ops::Exact;

/// The maximum of a slot step: a bounded maximum sorts below `unbounded`.
#[derive(Debug)]
pub enum SlotMaximum {
    /// A declared maximum.
    Bounded(Rational),
    /// No declared maximum.
    Unbounded,
}

/// One step of a place path, ordered by its kind (field, tuple, union, slot)
/// and then its payload.
#[derive(Debug)]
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
#[derive(Debug)]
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

    /// The order of `self` and `other`: the place paths step by step, a
    /// prefix first, then the comparison rank, then the bound. Every number
    /// is ordered under `bounds` and `storage`; a stop propagates.
    #[implements("FR-254-AC-14")]
    pub fn compare(
        &self,
        other: &Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Ordering, Stop> {
        let exact = Exact::new(bounds, storage);
        for (left, right) in self.path.iter().zip(&other.path) {
            bounds.poll()?;
            let order = step_order(left, right, exact)?;
            if order.is_ne() {
                return Ok(order);
            }
        }
        Ok(self
            .path
            .len()
            .cmp(&other.path.len())
            .then(self.comparison.cmp(&other.comparison))
            .then(rational_order(&self.bound, &other.bound, exact)?))
    }
}

/// Sort `items` in place into ascending [`ClockConstraintOrder::compare`]
/// order, equal keys by their payload. Each item is placed by a binary
/// search over the items before it; a stop propagates and leaves `items` in
/// some permutation.
#[implements("FR-254-AC-14")]
pub fn sort_clock_constraints<T: Ord>(
    items: &mut [(ClockConstraintOrder, T)],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), Stop> {
    for next in 1..items.len() {
        bounds.poll()?;
        let (mut low, mut high) = (0, next);
        while low < high {
            bounds.poll()?;
            let middle = low + (high - low) / 2;
            let order = items[next]
                .0
                .compare(&items[middle].0, bounds, storage)?
                .then_with(|| items[next].1.cmp(&items[middle].1));
            if order.is_lt() {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        let mut at = next;
        while at > low {
            bounds.poll()?;
            items.swap(at - 1, at);
            at -= 1;
        }
    }
    Ok(())
}

fn rational_order(left: &Rational, right: &Rational, exact: Exact<'_>) -> Result<Ordering, Stop> {
    Ok(if exact.rational_less(left, right)? {
        Ordering::Less
    } else if exact.rational_less(right, left)? {
        Ordering::Greater
    } else {
        Ordering::Equal
    })
}

fn step_order(
    left: &ClockStepOrder,
    right: &ClockStepOrder,
    exact: Exact<'_>,
) -> Result<Ordering, Stop> {
    let rank = |step: &ClockStepOrder| match step {
        ClockStepOrder::Field(_) => 0u8,
        ClockStepOrder::Tuple(_) => 1,
        ClockStepOrder::Union(_) => 2,
        ClockStepOrder::Slot { .. } => 3,
    };
    Ok(match (left, right) {
        (ClockStepOrder::Field(left), ClockStepOrder::Field(right))
        | (ClockStepOrder::Union(left), ClockStepOrder::Union(right)) => left.cmp(right),
        (ClockStepOrder::Tuple(left), ClockStepOrder::Tuple(right)) => {
            rational_order(left, right, exact)?
        }
        (
            ClockStepOrder::Slot {
                collection: left_collection,
                minimum: left_minimum,
                maximum: left_maximum,
            },
            ClockStepOrder::Slot {
                collection: right_collection,
                minimum: right_minimum,
                maximum: right_maximum,
            },
        ) => {
            let collection = left_collection.cmp(right_collection);
            if collection.is_ne() {
                return Ok(collection);
            }
            let minimum = rational_order(left_minimum, right_minimum, exact)?;
            if minimum.is_ne() {
                return Ok(minimum);
            }
            match (left_maximum, right_maximum) {
                (SlotMaximum::Bounded(left), SlotMaximum::Bounded(right)) => {
                    rational_order(left, right, exact)?
                }
                (SlotMaximum::Bounded(_), SlotMaximum::Unbounded) => Ordering::Less,
                (SlotMaximum::Unbounded, SlotMaximum::Bounded(_)) => Ordering::Greater,
                (SlotMaximum::Unbounded, SlotMaximum::Unbounded) => Ordering::Equal,
            }
        }
        _ => rank(left).cmp(&rank(right)),
    })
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
