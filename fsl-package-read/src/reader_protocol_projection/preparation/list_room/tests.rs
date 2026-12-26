// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted bytes, refusal and growth of a projection's lists.
use super::super::caller::PreparationCaller;
use super::super::map_funding::MapFunding;
use super::*;
use filament_exact::{Bounds, StorageBudget, StorageClass};
use ix_trace_rs::trace;

const WIDTH: usize = std::mem::size_of::<u64>();

/// The capacity a list reaches under `storage` when it is filled until it
/// holds `entries` or room is refused. No step allocates more than is admitted.
fn filled(entries: usize, bounds: &Bounds, storage: &StorageBudget) -> usize {
    let caller = PreparationCaller::borrowing(bounds, storage);
    let mut list: Vec<u64> = Vec::new();
    while list.len() < entries && MapFunding::Diagnostic(&caller).room(&mut list).is_ok() {
        list.push(0);
        assert_eq!((list.capacity() * WIDTH) as u64, storage.live());
    }
    assert_eq!(list.len() < entries, caller.take_failure().is_some());
    list.capacity()
}

#[trace("NFR-130-AC-1", "FR-226-AC-13")]
#[test]
fn a_list_never_holds_more_than_its_owner_admitted() {
    let (bounds, storage) = crate::term_scan::deep::limits();
    assert_eq!(filled(1_000, &bounds, &storage), 1_024);
    for (admitted, reached) in [
        (0, 0),
        (3, 0),
        (4, 4),
        (7, 4),
        (1_024, 1_024),
        (1_025, 1_024),
    ] {
        let storage = StorageBudget::new(StorageClass::Workspace, (admitted * WIDTH) as u64);
        assert_eq!(filled(2_000, &bounds, &storage), reached, "{admitted}");
    }
}

#[trace("NFR-011-AC-5")]
#[test]
fn filling_a_list_copies_each_entry_a_bounded_number_of_times() {
    for entries in [1_000_usize, 2_000, 4_000] {
        let (mut list, mut copied) = (Vec::new(), 0);
        for entry in 0..entries {
            let held = list.len();
            let Ok(grown) = list_room(&mut list, |_| {
                copied += held;
                Ok::<_, std::convert::Infallible>(())
            });
            grown.expect("the allocator has room");
            list.push(entry);
        }
        assert!(copied < 2 * entries, "{entries} entries copied {copied}");
    }
}
