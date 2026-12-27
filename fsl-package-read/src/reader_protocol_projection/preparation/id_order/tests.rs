// SPDX-License-Identifier: AGPL-3.0-or-later
//! Row order, group lookup and comparison growth of the identity order.
use super::*;
use ix_trace_rs::trace;
use std::convert::Infallible;

/// Counts comparisons; its room is unmetered.
#[derive(Default)]
struct Counted(u64);

impl OrderFunding for Counted {
    type Error = Infallible;
    fn work(&mut self) -> Result<(), Infallible> {
        self.0 += 1;
        Ok(())
    }
    fn compare(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<Ordering, Infallible> {
        self.0 += 1;
        Ok(left.cmp(right))
    }
    fn positions(&mut self, rows: usize) -> Result<Positions, Infallible> {
        Ok(Positions {
            rows: Vec::with_capacity(rows),
            _held: None,
        })
    }
}

#[trace("NFR-011-AC-5", "FR-752-AC-26")]
#[test]
fn ranked_order_is_stable_and_charges_each_sort_comparison() {
    let ranks = [3, 1, 2, 1, 3, 0];
    let expected = [5, 1, 3, 2, 0, 4];
    let mut funding = Counted::default();
    let order = IdOrder::new_by_rank(ranks.len(), |row| ranks[row], &mut funding)
        .expect("the local rank order is admitted");

    assert_eq!(
        (0..ranks.len())
            .map(|place| order.row(place))
            .collect::<Vec<_>>(),
        expected
    );
    assert!(funding.0 > 0, "rank comparisons are charged to the caller");
}

fn id(ordinal: u64) -> CheckedNodeId {
    CheckedNodeId {
        package: "p".into(),
        path: vec![CheckedNodePathSegment::Name("n".into())],
        ordinal,
    }
}

fn ids(ordinals: impl IntoIterator<Item = u64>) -> Vec<CheckedNodeId> {
    ordinals.into_iter().map(id).collect()
}

/// Every row once, in an order that is neither ascending nor descending.
fn scattered(rows: u64) -> Vec<CheckedNodeId> {
    // 7919 is a prime above every factor of the row counts used here.
    ids((0..rows).map(|row| row * 7919 % rows))
}

#[trace("NFR-011-AC-5")]
#[test]
fn a_group_holds_the_rows_of_its_id_in_row_order() {
    for rows in [
        ids([]),
        ids([4]),
        ids([1, 2, 3, 4, 5]),
        ids([5, 4, 3, 2, 1]),
        ids([3, 1, 3, 2, 3, 1, 2]),
        ids([2, 2, 2]),
        scattered(1_000),
    ] {
        let id_at = |row: usize| &rows[row];
        let mut funding = Counted::default();
        let Ok(order) = IdOrder::new(rows.len(), id_at, &mut funding);
        for wanted in ids(0..8) {
            let Ok(places) = order.group(&wanted, id_at, &mut funding);
            let found: Vec<usize> = places.map(|place| order.row(place)).collect();
            let expected: Vec<usize> = (0..rows.len()).filter(|&row| rows[row] == wanted).collect();
            assert_eq!(found, expected, "the rows of {wanted:?} in {rows:?}");
        }
    }
}

/// The comparisons to order `rows` and then look every one of them up.
fn comparisons(rows: &[CheckedNodeId]) -> u64 {
    let id_at = |row: usize| &rows[row];
    let mut funding = Counted::default();
    let Ok(order) = IdOrder::new(rows.len(), id_at, &mut funding);
    for wanted in rows {
        let Ok(places) = order.group(wanted, id_at, &mut funding);
        assert!(!places.is_empty());
    }
    funding.0
}

#[trace("NFR-011-AC-5")]
#[test]
fn ordering_and_finding_every_row_does_not_grow_with_the_square_of_the_rows() {
    for shape in [
        |rows: u64| ids(0..rows),
        |rows: u64| ids((0..rows).rev()),
        |rows: u64| ids((0..rows).map(|_| 7)),
        scattered,
    ] {
        let (once, twice) = (comparisons(&shape(1_000)), comparisons(&shape(2_000)));
        assert!(once > 0);
        assert!(twice < once * 5 / 2, "{once} comparisons became {twice}");
    }
}

#[trace("NFR-011-AC-5")]
#[test]
fn a_nested_id_is_found_through_the_given_comparison_and_a_flat_one_is_not() {
    let mut nested = id(1);
    nested
        .path
        .push(CheckedNodePathSegment::Node(std::sync::Arc::new(id(0))));
    let table = BTreeMap::from([(id(1), "flat"), (nested.clone(), "nested")]);
    let mut compared = 0;
    let mut find = |wanted: &CheckedNodeId| {
        let Ok(found) = table_value(&table, wanted, |key| {
            compared += 1;
            Ok::<_, Infallible>(key == wanted)
        });
        (found.copied(), compared)
    };
    assert_eq!(find(&id(1)), (Some("flat"), 0));
    assert_eq!(find(&id(2)), (None, 0));
    let (found, compared) = find(&nested);
    assert_eq!(found, Some("nested"));
    assert!(compared > 0);
}
