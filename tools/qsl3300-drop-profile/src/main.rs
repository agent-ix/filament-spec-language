// SPDX-License-Identifier: AGPL-3.0-or-later
//! An allocation-profile test crate: a counting global allocator tracks live
//! heap bytes, and its test checks that requirement path conditions retained
//! by a requirement map grow linearly with path depth (FR-062-AC-13).
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

struct LiveByteAllocator;

static LIVE_BYTES: AtomicU64 = AtomicU64::new(0);

// SAFETY: A process-global allocator is required because safe Rust exposes no
// live-allocation counter. This wrapper forwards each layout and pointer to
// System unchanged and tracks requested bytes with atomics; it never inspects
// or reuses pointers.
unsafe impl GlobalAlloc for LiveByteAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: layout is forwarded unchanged to the system allocator.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            LIVE_BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        LIVE_BYTES.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: pointer and layout are the pair returned by System.
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: pointer and layout are the pair returned by System.
        let resized = unsafe { System.realloc(pointer, layout, new_size) };
        if !resized.is_null() {
            let old_size = layout.size() as u64;
            let new_size = new_size as u64;
            if new_size >= old_size {
                LIVE_BYTES.fetch_add(new_size - old_size, Ordering::Relaxed);
            } else {
                LIVE_BYTES.fetch_sub(old_size - new_size, Ordering::Relaxed);
            }
        }
        resized
    }
}

#[global_allocator]
static ALLOCATOR: LiveByteAllocator = LiveByteAllocator;

fn main() {}

#[cfg(test)]
mod tests {
    use std::sync::atomic::Ordering;

    use filament_checked::model::capability::Capability;
    use filament_exact::{NodeKey, Origin, PathSegment, Role};
    use fsl_semantics::check::{PathGuard, RequirementMap, RequirementRecord};
    use fsl_semantics::family::{ClaimExtent, Requirements};
    use ix_trace_rs::trace;

    use super::LIVE_BYTES;

    fn retained_map(depth: usize) -> (u64, RequirementMap) {
        let guards: Vec<_> = (0..depth)
            .map(|index| {
                let node = NodeKey::new(
                    "p",
                    vec![PathSegment::Text(format!("guard-{index}"))],
                    index as u64,
                )
                .unwrap();
                PathGuard::new(
                    filament_semantic_value::provenance::OccurrenceKey::new(
                        node,
                        Origin::new(Role::new("expression"), 0),
                    ),
                    index % 2 == 0,
                )
            })
            .collect();
        let keys: Vec<_> = (0..depth / 4)
            .map(|index| {
                let node = NodeKey::new(
                    "p",
                    vec![PathSegment::Text(format!("record-{index}"))],
                    index as u64,
                )
                .unwrap();
                filament_semantic_value::provenance::OccurrenceKey::new(
                    node,
                    Origin::new(Role::new("claim"), 0),
                )
            })
            .collect();
        let result_node = NodeKey::new("p", vec![PathSegment::Text("bool".into())], 0).unwrap();

        let before = LIVE_BYTES.load(Ordering::Relaxed);
        let map: RequirementMap = keys
            .iter()
            .cloned()
            .enumerate()
            .map(|(index, key)| {
                let path_condition = guards[..index * 4].to_vec();
                let record = RequirementRecord::model_claim(
                    Requirements::new(Capability::ValueValidity, ClaimExtent::Bounded),
                    result_node.clone(),
                )
                .with_path_condition(path_condition);
                (key, record)
            })
            .collect();
        let after = LIVE_BYTES.load(Ordering::Relaxed);
        (after.saturating_sub(before), map)
    }

    /// FR-062-AC-13: retained requirement path prefixes must be shared.
    #[trace("FR-062-AC-13")]
    #[test]
    fn retained_path_condition_bytes_scale_linearly() {
        let (smaller, _small_map) = retained_map(512);
        let (larger, _large_map) = retained_map(1_024);
        assert!(
            larger * 10 <= smaller * 32,
            "doubling the path depth grew retained bytes from {smaller} to {larger}"
        );
    }
}
