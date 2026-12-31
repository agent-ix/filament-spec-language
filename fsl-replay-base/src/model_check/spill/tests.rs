// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use fsl_eval_kernel::exact_key_index::ExactKeyBackend;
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
#[trace("FR-1097-AC-8", "FR-126-AC-34")]
fn spill_memory_backend_uses_shared_exact_index_for_full_collision_checks() {
    let fingerprint = fsl_eval_kernel::exact_key_index::ExactKeyFingerprint::exact_key_fingerprint(
        b"left".as_slice(),
    );
    let keys = b"leftright".to_vec();
    let ranges = [
        MemorySeenKey {
            offset: 0,
            len: 4,
            index: 11,
            fingerprint,
        },
        MemorySeenKey {
            offset: 4,
            len: 5,
            index: 22,
            fingerprint,
        },
    ];
    let mut index = ExactKeyIndex::sparse();
    for (handle, bytes) in [(0, b"left".as_slice()), (1, b"right".as_slice())] {
        let query = MemoryQuery { bytes, fingerprint };
        assert!(index
            .try_insert_by(
                &query,
                handle,
                |candidate| ranges.get(candidate),
                |stored, query| {
                    Ok::<_, Infallible>(
                        stored.fingerprint == query.fingerprint
                            && memory_key_matches(&keys, stored, query),
                    )
                },
            )
            .unwrap());
    }
    for (handle, bytes) in [(0, b"left".as_slice()), (1, b"right".as_slice())] {
        let query = MemoryQuery { bytes, fingerprint };
        assert_eq!(
            index
                .get_by(
                    &query,
                    |candidate| ranges.get(candidate),
                    |stored, query| {
                        Ok::<_, Infallible>(
                            stored.fingerprint == query.fingerprint
                                && memory_key_matches(&keys, stored, query),
                        )
                    },
                )
                .unwrap(),
            Some(handle),
            "the shared spill-memory index must resolve exact bytes after a fingerprint collision"
        );
    }
}

#[test]
#[trace("FR-1097-AC-8", "FR-126-AC-34", "FR-126-AC-35")]
fn many_spilled_key_ranges_share_one_open_segment_handle() {
    let mut backend = SeenSetBackend::<Vec<u8>>::new(Some(0));
    const KEYS: usize = 4_096;
    for handle in 0..KEYS {
        let mut key = Vec::with_capacity(1_024);
        key.extend_from_slice(&handle.to_le_bytes());
        key.resize(1_024, (handle % 251) as u8);
        backend.insert(key, handle).unwrap();
    }
    let ranges = (0..KEYS)
        .map(|handle| backend.retained_file_range(handle).unwrap().unwrap())
        .collect::<Vec<_>>();
    assert!(ranges
        .iter()
        .all(|range| Arc::ptr_eq(&ranges[0].0, &range.0)));
    assert_eq!(Arc::strong_count(&ranges[0].0), KEYS + 1);
    assert_eq!(ranges[0].2, 1_024);
    assert_eq!(ranges[KEYS - 1].2, 1_024);
    backend.close().unwrap();
}

#[test]
#[trace("FR-1097-AC-8", "FR-126-AC-34")]
fn c2_seen_backend_preserves_chunked_exact_reads_in_memory_and_spill_modes() {
    struct Split<'a>(&'a [&'a [u8]]);

    impl ExactKeyView for Split<'_> {
        fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
        where
            V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
        {
            for chunk in self.0 {
                visitor(chunk)?;
            }
            Ok(())
        }

        fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
            self.0.iter().try_fold(0_u64, |len, chunk| {
                len.checked_add(u64::try_from(chunk.len()).map_err(|_| ExactKeyAccessError::Read)?)
                    .ok_or(ExactKeyAccessError::Read)
            })
        }
    }

    for ceiling in [None, Some(0)] {
        let mut backend = SeenSetBackend::<Vec<u8>>::new(ceiling);
        backend.insert(b"retained key".to_vec(), 0).unwrap();
        let query = Split(&[b"retained", b" ", b"key"]);
        assert_eq!(backend.lookup(&query).unwrap(), Some(0));
        let mut stored = Vec::new();
        backend
            .visit_key(0, &mut |chunk| {
                stored.extend_from_slice(chunk);
                Ok(())
            })
            .unwrap();
        assert_eq!(stored, b"retained key");
        assert_eq!(backend.lookup(&b"retained ke"[..]).unwrap(), None);
        backend.close().unwrap();
    }
}

#[test]
#[trace("FR-1097-AC-8", "FR-126-AC-34", "FR-126-AC-35")]
fn spilled_seen_membership_reads_identity_chunks_larger_than_the_io_buffer() {
    let key = (0..1_335).map(|index| (index % 251) as u8).collect::<Vec<_>>();
    for ceiling in [None, Some(0)] {
        let mut backend = SeenSetBackend::<Vec<u8>>::new(ceiling);
        backend.insert(key.clone(), 17).unwrap();
        assert_eq!(backend.lookup(key.as_slice()).unwrap(), Some(17));
        backend.close().unwrap();
    }
}

#[test]
#[trace("FR-126-AC-34", "FR-126-AC-35")]
fn spilled_seen_membership_keeps_nonordinal_handles_across_resize() {
    let mut scratch = None;
    let mut seen = SeenSet::new();
    let handles = (0_usize..96)
        .map(|index| 1_000_000 + index * 37)
        .collect::<Vec<_>>();
    for (index, handle) in handles.iter().copied().enumerate() {
        seen.insert(&index.to_le_bytes(), handle, Some(0), &mut scratch)
            .unwrap();
    }
    assert!(seen.next_index_segment > 3, "the disk index was resized");
    for (index, handle) in handles.iter().copied().enumerate() {
        assert_eq!(seen.get(&index.to_le_bytes()).unwrap(), Some(handle));
    }
    seen.close().unwrap();
    scratch.as_mut().unwrap().remove().unwrap();
}

#[cfg(feature = "test-support")]
#[test]
#[trace("FR-1097-AC-8", "FR-126-AC-34")]
fn c2_seen_backend_write_failure_leaves_the_handle_unpublished() {
    let mut backend = SeenSetBackend::<Vec<u8>>::new(Some(0));
    inject_failure_once("seen-set", "write");
    assert_eq!(
        backend.insert(b"candidate".to_vec(), 0),
        Err(ExactKeyAccessError::Storage(error))
            if error.store == "seen-set" && error.operation == "write"
    );
    assert_eq!(backend.len(), 0);
    assert_eq!(backend.lookup(&b"candidate"[..]).unwrap(), None);
    backend.close().unwrap();
}

#[cfg(feature = "test-support")]
#[test]
#[trace("FR-1097-AC-8", "FR-126-AC-34", "FR-126-AC-35")]
fn failed_spill_flush_rolls_back_key_handle_and_index_for_retry() {
    let mut backend = SeenSetBackend::<Vec<u8>>::new(Some(0));
    backend.insert(b"prefix".to_vec(), 0).unwrap();
    inject_failure_once("seen-set", "flush");
    assert!(matches!(
        backend.insert(b"rejected".to_vec(), 1),
        Err(ExactKeyAccessError::Storage(error))
            if error.store == "seen-set" && error.operation == "flush"
    ));
    assert_eq!(backend.len(), 1);
    assert_eq!(backend.lookup(&b"prefix"[..]).unwrap(), Some(0));
    assert_eq!(backend.lookup(&b"rejected"[..]).unwrap(), None);
    backend.insert(b"accepted".to_vec(), 1).unwrap();
    assert_eq!(backend.lookup(&b"prefix"[..]).unwrap(), Some(0));
    assert_eq!(backend.lookup(&b"rejected"[..]).unwrap(), None);
    assert_eq!(backend.lookup(&b"accepted"[..]).unwrap(), Some(1));
    for (handle, expected) in [(0, &b"prefix"[..]), (1, &b"accepted"[..])] {
        let mut stored = Vec::new();
        backend
            .visit_key(handle, &mut |chunk| {
                stored.extend_from_slice(chunk);
                Ok(())
            })
            .unwrap();
        assert_eq!(stored, expected);
    }
    backend.close().unwrap();
}

#[cfg(feature = "test-support")]
#[test]
#[trace("FR-126-AC-34", "FR-126-AC-35")]
fn late_disk_handle_reads_directly_after_index_replacement() {
    let mut scratch = None;
    let mut seen = SeenSet::new();
    for handle in 0..100_usize {
        let key = handle.to_le_bytes();
        seen.insert(&key, handle, Some(1024), &mut scratch).unwrap();
    }
    assert!(seen.next_index_segment > 3, "the disk index was replaced");
    let key = 99_usize.to_le_bytes();
    assert_eq!(
        seen.with_key(99, |view| view.visit_chunks(&mut |chunk| {
            assert_eq!(chunk, key);
            Ok(())
        }))
        .unwrap(),
        Ok(())
    );
    seen.close().unwrap();
    scratch.as_mut().unwrap().remove().unwrap();
}

#[test]
#[trace("FR-126-AC-34", "FR-126-AC-35")]
fn frontier_and_seen_growth_preflight_replacement_capacity() {
    let mut frontier = Frontier::new(None);
    let mut scratch = None;
    let setup = Resident::capacity_owner(u64::MAX);
    assert!(frontier.reserve_memory_push(&setup).unwrap());
    frontier.push_back(0, &mut scratch).unwrap();
    while frontier.memory.len() < frontier.memory.capacity() {
        let next = frontier.memory.len();
        frontier.push_back(next, &mut scratch).unwrap();
    }
    let old_frontier_capacity = frontier.memory.capacity();
    let old_frontier_bytes = old_frontier_capacity * size_of::<usize>();
    let replacement_frontier_capacity = old_frontier_capacity
        .saturating_mul(2)
        .max(frontier.memory.len().saturating_add(1));
    let frontier_ceiling = u64::try_from(
        old_frontier_bytes
            .saturating_add(replacement_frontier_capacity * size_of::<usize>())
            .saturating_sub(1),
    )
    .unwrap();
    let frontier_owner = Resident::capacity_owner(frontier_ceiling);
    assert!(frontier_owner.reserve_capacity(old_frontier_bytes as u64));
    assert!(!frontier.reserve_memory_push(&frontier_owner).unwrap());
    assert_eq!(frontier.memory.capacity(), old_frontier_capacity);
    assert_eq!(frontier.pop_front().unwrap(), Some(0));

    let mut seen = SeenSet::new();
    seen.insert(&0usize.to_le_bytes(), 0, None, &mut scratch)
        .unwrap();
    while seen.memory.ranges.len() < seen.memory.index.capacity() / 2 {
        let index = seen.memory.ranges.len();
        seen.insert(&index.to_le_bytes(), index, None, &mut scratch)
            .unwrap();
    }
    let old_seen_slots = seen.memory.index.capacity();
    let old_seen_bytes = seen.memory.index.retained_capacity_bytes()
        + seen.memory.ranges.capacity() * size_of::<MemorySeenKey>()
        + seen.memory.keys.capacity();
    let replacement_seen_slots = seen.memory.index.planned_capacity_for(1).unwrap();
    assert!(replacement_seen_slots > old_seen_slots);
    let replacement_seen_bytes = seen
        .memory
        .index
        .planned_sparse_replacement_bytes(1)
        .unwrap();
    let seen_ceiling = u64::try_from(
        old_seen_bytes
            .saturating_add(replacement_seen_bytes)
            .saturating_sub(1),
    )
    .unwrap();
    let seen_owner = Resident::capacity_owner(seen_ceiling);
    assert!(seen_owner.reserve_capacity(old_seen_bytes as u64));
    assert!(!seen.reserve_memory_insert(1, &seen_owner).unwrap());
    assert_eq!(seen.memory.index.capacity(), old_seen_slots);
    assert_eq!(seen.get(&0usize.to_le_bytes()).unwrap(), Some(0));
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
#[cfg(feature = "test-support")]
#[trace("FR-126-AC-34", "FR-126-AC-35")]
fn failed_staged_frontier_push_does_not_publish_a_queue_entry() {
    let mut scratch = None;
    let mut queue = Frontier::new(Some(Resident::minimum()));
    inject_failure_once("frontier", "write");
    assert!(queue.prepare_push_back(7, &mut scratch).is_err());
    assert_eq!(queue.pop_front().unwrap(), None);
    queue.push_back(7, &mut scratch).unwrap();
    assert_eq!(queue.pop_front().unwrap(), Some(7));
    queue.close().unwrap();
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
        assert_eq!(seen.memory.index.capacity(), 0);
        assert_eq!(seen.memory.ranges.capacity(), 0);
        assert_eq!(seen.memory.keys.capacity(), 0);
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
#[trace("TC-3245", "FR-126-AC-34")]
fn colliding_index_records_do_not_coalesce_distinct_keys() {
    let mut scratch = None;
    let mut seen = SeenSet::new();
    seen.spill(&mut scratch).unwrap();

    // Plant a record for a different key under the query's full hash, so the
    // lookup must compare the key bytes before it reports the key as known.
    let query = b"second";
    let hash = Identity::<[u8]>::Bytes(query).hash().unwrap();
    let offset = append_seen_key(
        seen.key_segment_writer.as_mut().unwrap(),
        &Identity::<[u8]>::Bytes(b"first!"),
        0,
    )
    .unwrap();
    seen.handle_segment
        .as_mut()
        .unwrap()
        .write_all(&offset.to_le_bytes())
        .unwrap();
    place_seen_index(
        seen.index_segment.as_mut().unwrap(),
        seen.slots,
        2,
        hash,
        offset,
        0,
        6,
    )
    .unwrap();
    seen.entries = 1;
    assert_eq!(seen.get(query).unwrap(), None);
    seen.insert(query, 1, Some(1024), &mut scratch).unwrap();
    assert_eq!(seen.get(query).unwrap(), Some(1));
    assert_eq!(seen.get(b"first!").unwrap(), None);
    seen.close().unwrap();
    scratch.as_mut().unwrap().remove().unwrap();
}

#[test]
#[cfg(feature = "test-support")]
#[trace("TC-3245", "FR-126-AC-35")]
fn failed_index_replacement_does_not_publish_the_new_index() {
    let mut scratch = None;
    let mut seen = SeenSet::new();
    let before_resize = (INITIAL_SEEN_SLOTS * 7 / 10) as usize;
    for handle in 0..before_resize {
        seen.insert(&handle.to_le_bytes(), handle, Some(1024), &mut scratch)
            .unwrap();
    }
    inject_failure_once("seen-set", "write");
    let error = seen
        .insert(
            &before_resize.to_le_bytes(),
            before_resize,
            Some(1024),
            &mut scratch,
        )
        .unwrap_err();
    assert_eq!(
        (error.store, error.operation, error.segment),
        ("seen-set", "write", Some(3))
    );
    assert_eq!(seen.entries, before_resize as u64);
    assert_eq!(seen.slots, INITIAL_SEEN_SLOTS);
    assert_eq!(seen.next_index_segment, 3);
    assert_eq!(seen.get(&before_resize.to_le_bytes()).unwrap(), None);
    for handle in 0..before_resize {
        assert_eq!(seen.get(&handle.to_le_bytes()).unwrap(), Some(handle));
    }
    seen.close().unwrap();
    scratch.as_mut().unwrap().remove().unwrap();
}
