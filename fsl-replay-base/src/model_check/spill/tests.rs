// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use ix_trace_rs::trace;

#[test]
#[trace("TC-3245", "FR-126-AC-34", "FR-126-AC-35")]
fn shared_minimum_is_charged_before_use_and_reservations_live_until_drop() {
    let bytes = Resident::minimum();
    let short = Resident::new(Some(bytes - 1));
    assert!(!short.fits(0));
    assert!(short.try_reserve(0).is_none());
    for ceiling in [bytes, bytes + 1, 1024] {
        let owner = Resident::new(Some(ceiling));
        let rest = ceiling - bytes;
        let held = owner.try_reserve(rest).unwrap();
        assert!(owner.try_reserve(1).is_none());
        assert!(owner.try_reserve(u64::MAX).is_none());
        drop(held);
        assert!(owner.fits(rest));
        assert_eq!(owner.peak(), ceiling);
    }
}

#[test]
#[trace("TC-3245", "FR-126-AC-34", "NFR-139-AC-3")]
fn unbounded_breadth_first_storage_never_creates_scratch() {
    let mut scratch = None;
    let mut seen = SeenSet::new();
    let mut queue = Frontier::new(None);
    for handle in 0usize..100 {
        seen.insert(&handle.to_le_bytes(), handle, None, &mut scratch)
            .unwrap();
        queue.push_back(handle, &mut scratch).unwrap();
    }
    for handle in 0usize..100 {
        assert_eq!(seen.get(&handle.to_le_bytes()).unwrap(), Some(handle));
        assert_eq!(queue.pop_front().unwrap(), Some(handle));
    }
    assert!(scratch.is_none());
}

#[test]
#[cfg(feature = "test-support")]
#[trace("TC-3245", "FR-126-AC-35")]
fn failed_journal_verification_preserves_the_first_error_and_closes_the_file() {
    let mut scratch = None;
    let mut journal = Journal::new(&mut scratch).unwrap();
    journal.append(b"key").unwrap();
    assert_eq!(
        journal.read_at(u64::MAX, &mut [0]).unwrap_err(),
        Journal::invalid()
    );
    inject_failure_once("frontier", "verify");
    let error = journal.close().unwrap_err();
    assert_eq!(
        (error.store, error.operation, error.segment),
        ("frontier", "verify", Some(1))
    );
    assert_eq!(journal.append(b"late").unwrap_err(), Journal::invalid());
    scratch.as_mut().unwrap().remove().unwrap();
}

#[test]
#[trace("TC-3245", "FR-126-AC-34")]
fn journal_and_both_stores_stream_long_keys_across_resizes_and_reverse_walks() {
    let journal_bytes = std::mem::size_of::<Journal>() as u64;
    let minimum = Resident::minimum() + journal_bytes;
    assert!(!Resident::new(Some(minimum - 1)).fits(journal_bytes));
    for ceiling in [minimum, minimum + 1, 1024] {
        let owner = Resident::new(Some(ceiling));
        let _journal = owner.try_reserve(journal_bytes).unwrap();
        let mut scratch = None;
        let mut queue = Frontier::new(Some(ceiling));
        let mut seen = SeenSet::new();
        let mut journal = Journal::new(&mut scratch).unwrap();
        let key = vec![42; 8193];
        journal.append(&key).unwrap();
        let len = journal.len();
        seen.insert_range(&journal, 0, len, 0, &mut scratch)
            .unwrap();
        journal.append(&key).unwrap();
        assert_eq!(seen.get_range(&journal, len, len).unwrap(), Some(0));
        assert!(journal.matches(len, &key).unwrap());
        journal.truncate(2 * len - 1).unwrap();
        journal.append(&[43]).unwrap();
        assert_eq!(seen.get_range(&journal, len, len).unwrap(), None);
        assert!(!journal.matches(len, &key).unwrap());
        for id in 1usize..513 {
            journal.append(&id.to_le_bytes()).unwrap();
            seen.insert(&id.to_le_bytes(), id, Some(ceiling), &mut scratch)
                .unwrap();
            queue.push_back(id, &mut scratch).unwrap();
        }
        assert_eq!(seen.memory.capacity(), 0);
        assert_eq!(queue.memory.capacity(), 0);
        assert_eq!(seen.get(&key).unwrap(), Some(0));
        for id in 1usize..513 {
            assert_eq!(queue.peek_at(0).unwrap(), Some(id));
            assert_eq!(queue.pop_front().unwrap(), Some(id));
            assert_eq!(seen.get(&id.to_le_bytes()).unwrap(), Some(id));
            let mut ordinal = [0; size_of::<usize>()];
            let top = journal.len() - ordinal.len() as u64;
            journal.read_at(top, &mut ordinal).unwrap();
            assert_eq!(usize::from_le_bytes(ordinal), 513 - id);
            journal.truncate(top).unwrap();
        }
        assert_eq!(owner.peak(), minimum);
        journal.close().unwrap();
        seen.close().unwrap();
        queue.close().unwrap();
        scratch.as_mut().unwrap().remove().unwrap();
    }
}

#[test]
#[trace("FR-126-AC-34", "FR-126-AC-35", "TC-3245")]
fn colliding_index_records_do_not_coalesce_distinct_keys_under_staging_pressure() {
    let ceiling = Resident::minimum() + 32;
    let owner = Resident::new(Some(ceiling));
    let staging = owner.try_reserve(32).expect("staging fits exactly");
    assert!(owner.try_reserve(1).is_none());
    let mut scratch = None;
    let mut seen = SeenSet::new();
    let mut queue = Frontier::new(Some(ceiling));
    seen.spill(&mut scratch).unwrap();

    // Force a full digest collision without having to discover two natural
    // FNV-1a collisions. The lookup must compare the actual key bytes before
    // deciding that the second identity is already known.
    let query = b"second";
    let hash = Identity::Bytes(query).hash().unwrap();
    let offset = append_seen_key(
        seen.key_segment.as_mut().unwrap(),
        Identity::Bytes(b"first!"),
        0,
    )
    .unwrap();
    place_seen_index(
        seen.index_segment.as_mut().unwrap(),
        seen.slots,
        1,
        hash,
        offset,
        0,
        6,
    )
    .unwrap();
    seen.entries = 1;
    assert_eq!(seen.get(query).unwrap(), None);
    seen.insert(query, 1, Some(ceiling), &mut scratch).unwrap();
    queue.push_back(1, &mut scratch).unwrap();
    for handle in 2usize..150 {
        seen.insert(&handle.to_le_bytes(), handle, Some(ceiling), &mut scratch)
            .unwrap();
        queue.push_back(handle, &mut scratch).unwrap();
    }
    assert!(seen.slots > INITIAL_SEEN_SLOTS);
    assert_eq!(seen.get(query).unwrap(), Some(1));
    for handle in 1usize..150 {
        assert_eq!(queue.pop_front().unwrap(), Some(handle));
        if handle > 1 {
            assert_eq!(seen.get(&handle.to_le_bytes()).unwrap(), Some(handle));
        }
    }
    assert_eq!(seen.memory.capacity(), 0);
    assert_eq!(queue.memory.capacity(), 0);
    assert_eq!(owner.peak(), ceiling);
    drop(staging);
    assert!(owner.fits(32));
    seen.close().unwrap();
    queue.close().unwrap();
    scratch.as_mut().unwrap().remove().unwrap();
}

#[test]
#[cfg(feature = "test-support")]
#[trace("FR-126-AC-35", "TC-3245")]
fn failed_index_replacement_does_not_publish_the_new_index() {
    let ceiling = Resident::minimum();
    let mut scratch = None;
    let mut seen = SeenSet::new();
    let before_resize = (INITIAL_SEEN_SLOTS * 7 / 10) as usize;
    for handle in 0..before_resize {
        seen.insert(&handle.to_le_bytes(), handle, Some(ceiling), &mut scratch)
            .unwrap();
    }
    inject_failure_once("seen-set", "write");
    let error = seen
        .insert(
            &before_resize.to_le_bytes(),
            before_resize,
            Some(ceiling),
            &mut scratch,
        )
        .unwrap_err();
    assert_eq!(
        (error.store, error.operation, error.segment),
        ("seen-set", "write", Some(2))
    );
    assert_eq!(seen.entries, before_resize as u64);
    assert_eq!(seen.slots, INITIAL_SEEN_SLOTS);
    assert_eq!(seen.next_index_segment, 2);
    assert_eq!(seen.get(&before_resize.to_le_bytes()).unwrap(), None);
    for handle in 0..before_resize {
        assert_eq!(seen.get(&handle.to_le_bytes()).unwrap(), Some(handle));
    }
    seen.close().unwrap();
    scratch.as_mut().unwrap().remove().unwrap();
}
