// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional successful source expansions owned by one task product.

use ix_trace_rs::implements;
use std::sync::{Arc, Mutex};

use fsl_foundation::cache::BoundedCache;

use fsl_semantics::model::observation::SelectedAnchor;

use super::{GuardedStep, GuardedSteps};
use crate::simulation::model::{retained, ModelSimState, ModelSystem};
use crate::simulation::StateKey;
use fsl_semantics::model::object_environment::{ReferenceOriginIndices, ReferenceOriginWrites};

/// The exact original immutable input roots, retained only AFTER the same
/// optional cache admission as the result. Holding the mask Arc also forces
/// later native COW writes to split from this cached input allocation.
struct Custody {
    indices: ReferenceOriginIndices,
    writes: Option<Arc<ReferenceOriginWrites>>,
}

type Anchored = (Option<SelectedAnchor>, Option<Custody>, Arc<Cached>);

#[implements("FR-226-AC-9", "FR-249-AC-8")]
fn same_custody(held: Option<&Custody>, state: &ModelSimState) -> bool {
    match (held, state.origin_custody()) {
        (None, None) => true,
        (Some(held), Some((indices, writes))) => {
            held.indices.shares_storage_with(indices)
                && match (held.writes.as_ref(), writes) {
                    (None, None) => true,
                    (Some(left), Some(right)) => Arc::ptr_eq(left, right),
                    (None, Some(_)) | (Some(_), None) => false,
                }
        }
        (None, Some(_)) | (Some(_), None) => false,
    }
}

pub(super) struct Cached {
    pub(super) steps: GuardedSteps,
    pub(super) candidates: u64,
}

/// One state key's rows, with the payload bytes they reserve together.
type Rows = (Vec<Anchored>, u64);

/// Successful guarded expansions by state key, an optional cache on the run's
/// cache owner (`storage.cache_bytes`).
pub(super) struct GuardedMemo {
    entries: Mutex<BoundedCache<StateKey, Rows>>,
    #[cfg(feature = "test-support")]
    pub(super) computed: std::sync::atomic::AtomicU64,
}

impl GuardedMemo {
    /// An empty memo reserving against `owner`.
    pub(super) fn new(owner: filament_exact::StorageBudget) -> Self {
        Self {
            entries: Mutex::new(BoundedCache::new(owner)),
            #[cfg(feature = "test-support")]
            computed: std::sync::atomic::AtomicU64::new(0),
        }
    }

    /// The remembered expansion of `state`. The caller polls cancellation
    /// before the lookup and before each candidate a hit charges.
    #[implements("FR-226-AC-9", "FR-249-AC-8")]
    pub(super) fn find(
        &self,
        key: &StateKey,
        anchor: Option<&SelectedAnchor>,
        state: &ModelSimState,
    ) -> Option<Arc<Cached>> {
        let entries = self.entries.lock().expect("task-source memo lock");
        let (rows, _) = entries.get(key, None).ok().flatten()?;
        rows.iter()
            .find(|(held, custody, _)| {
                held.as_ref() == anchor && same_custody(custody.as_ref(), state)
            })
            .map(|(_, _, value)| Arc::clone(value))
    }

    /// Remember `steps` as the expansion of `state` when the run's cache
    /// owner admits it with its post states' keys; otherwise the next read
    /// expands again.
    #[implements("FR-277-AC-1")]
    #[implements("FR-226-AC-9")]
    #[implements("FR-255-AC-75")]
    pub(super) fn retain(
        &self,
        system: &ModelSystem<'_>,
        key: &StateKey,
        anchor: Option<&SelectedAnchor>,
        state: &ModelSimState,
        steps: &GuardedSteps,
        candidates: u64,
    ) {
        let held = |rows: &Vec<Anchored>| {
            rows.iter().any(|(held, custody, _)| {
                held.as_ref() == anchor && same_custody(custody.as_ref(), state)
            })
        };
        if self.find(key, anchor, state).is_some() {
            return;
        }
        // A prepared key is also reachable through application-state clones,
        // so each post key is published with its own reservation before the
        // entry that names it.
        for step in &steps.steps {
            if system.optional_source_key(&step.post).is_none() {
                return;
            }
        }
        let Some(bytes) = row_bytes(key, anchor, state, steps) else {
            return;
        };
        let mut entries = self.entries.lock().expect("task-source memo lock");
        // A new key's bytes are held a second time by the cache's order map.
        let (mut rows, payload) = entries.remove(key).unwrap_or_else(|| {
            let key_bytes = u64::try_from(key.as_bytes().len()).unwrap_or(u64::MAX);
            (Vec::new(), key_bytes)
        });
        if held(&rows) {
            entries.insert(key.clone(), (rows, payload), payload);
            return;
        }
        if rows.try_reserve_exact(1).is_err() {
            return;
        }
        rows.push((
            anchor.cloned(),
            state.origin_custody().map(|(indices, writes)| Custody {
                indices: indices.clone(),
                writes: writes.cloned(),
            }),
            Arc::new(Cached {
                steps: steps.clone(),
                candidates,
            }),
        ));
        let payload = payload.saturating_add(bytes);
        entries.insert(key.clone(), (rows, payload), payload);
    }

    #[cfg(feature = "test-support")]
    pub(super) fn len(&self) -> usize {
        self.entries
            .lock()
            .expect("task-source memo lock")
            .values()
            .map(|(rows, _)| rows.len())
            .sum()
    }
}

#[implements("FR-277-AC-1")]
fn row_bytes(
    key: &StateKey,
    anchor: Option<&SelectedAnchor>,
    state: &ModelSimState,
    steps: &GuardedSteps,
) -> Option<u64> {
    let bytes =
        retained_bytes(key, anchor, state, steps)?.checked_add(std::mem::size_of::<Anchored>())?;
    u64::try_from(bytes).ok()
}

#[implements("FR-277-AC-1")]
fn retained_bytes(
    key: &StateKey,
    anchor: Option<&SelectedAnchor>,
    state: &ModelSimState,
    steps: &GuardedSteps,
) -> Option<usize> {
    let mut bytes = std::mem::size_of::<Cached>()
        .saturating_add(4 * std::mem::size_of::<usize>())
        .saturating_add(std::mem::align_of::<std::sync::atomic::AtomicUsize>() - 1)
        .saturating_add(retained::map::<StateKey, Vec<Anchored>>(1))
        .saturating_add(key.as_bytes().len())
        .saturating_add(anchor.map_or(0, |anchor| anchor.name.capacity()))
        .saturating_add(retained::vector(&steps.steps))
        .saturating_add(match state.origin_custody() {
            Some((indices, writes)) => retained::origin_custody(indices, writes)?,
            None => 0,
        });
    for step in &steps.steps {
        bytes = bytes.saturating_add(step_bytes(step)?);
    }
    (bytes != usize::MAX).then_some(bytes)
}

#[implements("FR-277-AC-1")]
fn step_bytes(step: &GuardedStep) -> Option<usize> {
    let mut bytes = std::mem::size_of::<GuardedStep>()
        .saturating_add(retained::transition(&step.transition))
        .saturating_add(retained::reference(&step.receiver))
        .saturating_add(step.operation.capacity())
        .saturating_add(step.post.retained_bytes()?)
        .saturating_add(retained::vector(&step.parts))
        .saturating_add(retained::vector(&step.resets))
        .saturating_add(retained::vector(&step.carries))
        .saturating_add(retained::vector(&step.guards))
        .saturating_add(retained::vector(&step.task_releases));
    for part in &step.parts {
        bytes = bytes.saturating_add(retained::vector(part));
        for constraint in part {
            bytes = bytes.saturating_add(retained::rational(constraint.bound()));
        }
    }
    for (_, value) in &step.resets {
        bytes = bytes.saturating_add(retained::rational(value));
    }
    for guard in &step.guards {
        bytes = bytes.saturating_add(guard.capacity());
    }
    for release in &step.task_releases {
        bytes = bytes
            .saturating_add(release.taskset.capacity())
            .saturating_add(release.task.capacity())
            .saturating_add(retained::declaration(&release.operation));
    }
    (bytes != usize::MAX).then_some(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-226-AC-9", "FR-277-AC-1")]
    #[test]
    fn source_and_strict_bare_cache_custody_uses_original_roots_and_preserves_cow_masks() {
        crate::simulation::model::origin_custody_tests::fixture(|source, bare| {
            for system in [&source, &bare] {
                let original = &system.initial_base[0];
                let (indices, writes) = original
                    .origin_custody()
                    .expect("actual authenticated initial reader product");
                assert!(writes.is_none());
                let held = Custody {
                    indices: indices.clone(),
                    writes: writes.cloned(),
                };
                assert!(same_custody(Some(&held), original));
                assert!(same_custody(Some(&held), &original.clone()));
                let plain = ModelSimState::anchored(
                    original.state().clone(),
                    original.anchor().expect("actual anchor").clone(),
                );
                assert!(
                    !same_custody(Some(&held), &plain),
                    "equal state data confers no origin authority"
                );
                let (population, objects) = original
                    .state()
                    .populations
                    .iter()
                    .next()
                    .expect("actual population");
                let object = objects.get("c1").expect("original declared holder");
                let (field, value) = object
                    .fields
                    .iter()
                    .find(|(_, value)| matches!(value, filament_exact::Value::Reference(_)))
                    .expect("actual admitted reference field");
                let mut changed = original.clone();
                changed
                    .write_field(population, "c1", field, Some(value.clone()))
                    .expect("actual SAME-value write");
                assert_eq!(
                    system
                        .state_key_of(original.state())
                        .expect("original semantic key"),
                    system
                        .state_key_of(changed.state())
                        .expect("equal semantic key")
                );
                assert!(
                    !same_custody(Some(&held), &changed),
                    "actual write mask changes only metadata cache discrimination"
                );
                let (new_indices, new_writes) = changed
                    .origin_custody()
                    .expect("unchanged roots plus exact native mask");
                assert!(indices.shares_storage_with(new_indices));
                let new_writes = new_writes.expect("one actual native write");
                assert!(
                    retained::origin_custody(new_indices, Some(new_writes))
                        .expect("actual private physical layout")
                        > retained::origin_custody(indices, None)
                            .expect("original roots physical layout")
                );
                let weak = Arc::downgrade(new_writes);
                let held_written = Custody {
                    indices: new_indices.clone(),
                    writes: Some(Arc::clone(new_writes)),
                };
                assert!(same_custody(Some(&held_written), &changed));
                changed
                    .write_field(population, "c1", field, Some(value.clone()))
                    .expect("later native write after cache keeps original mask");
                assert!(
                    !same_custody(Some(&held_written), &changed),
                    "actual cached strong mask handle forces native COW"
                );
                assert!(weak.upgrade().is_some());
                drop(held_written);
                assert!(weak.upgrade().is_none(), "old mask is released after its actual retained owner drops; COW result uses another allocation");
            }
        });
    }

    #[trace("FR-277-AC-1", "FR-255-AC-75")]
    #[test]
    fn dropping_the_task_memo_releases_its_stored_result() {
        let owner = fsl_foundation::cache::cache_owner(1 << 20);
        let memo = GuardedMemo::new(owner.clone());
        let cached = Arc::new(Cached {
            steps: GuardedSteps {
                steps: Vec::new(),
                undefined: None,
                refused: None,
            },
            candidates: 0,
        });
        let weak = Arc::downgrade(&cached);
        let payload = 64;
        let admission = memo.entries.lock().expect("memo lock").insert(
            StateKey::default(),
            (vec![(None, None, cached)], payload),
            payload,
        );
        assert!(matches!(
            admission,
            fsl_foundation::cache::Admission::Cached { .. }
        ));
        assert!(weak.upgrade().is_some());
        assert!(owner.live() >= payload);
        drop(memo);
        assert!(
            weak.upgrade().is_none(),
            "no stored expansion escapes the owner"
        );
        assert_eq!(owner.live(), 0, "the memo's bytes return to the owner");
    }
}
