// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional successful source expansions owned by one task product.

use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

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

#[derive(Default)]
pub(super) struct GuardedMemo {
    entries: Mutex<BTreeMap<StateKey, Vec<Anchored>>>,
    #[cfg(feature = "test-support")]
    pub(super) computed: std::sync::atomic::AtomicU64,
}

impl GuardedMemo {
    #[implements("FR-226-AC-9", "FR-249-AC-8")]
    pub(super) fn find(
        &self,
        key: &StateKey,
        anchor: Option<&SelectedAnchor>,
        state: &ModelSimState,
    ) -> Option<Arc<Cached>> {
        self.entries
            .lock()
            .expect("task-source memo lock")
            .get(key)?
            .iter()
            .find(|(held, custody, _)| {
                held.as_ref() == anchor && same_custody(custody.as_ref(), state)
            })
            .map(|(_, _, value)| Arc::clone(value))
    }

    #[implements("FR-277-AC-1")]
    #[implements("FR-226-AC-9")]
    pub(super) fn retain(
        &self,
        system: &ModelSystem<'_>,
        key: &StateKey,
        state: &ModelSimState,
        steps: &GuardedSteps,
        candidates: u64,
        ctx: &crate::context::EvalContext<'_>,
    ) -> Result<(), filament_exact::Stop> {
        let anchor = state.anchor();
        let base = {
            let entries = self.entries.lock().expect("task-source memo lock");
            if entries.get(key).is_some_and(|rows| {
                rows.iter().any(|(held, custody, _)| {
                    held.as_ref() == anchor && same_custody(custody.as_ref(), state)
                })
            }) {
                return Ok(());
            }
            entry_units(
                entries.get(key).map_or(0, Vec::capacity),
                key,
                anchor,
                state,
                steps,
                ctx,
            )?
        };
        let Some(mut admitted) = base else {
            return Ok(());
        };
        if !system.try_retain_model_result(admitted) {
            return Ok(());
        }
        // A prepared key is also reachable through application-state clones.
        // Admit its storage before publishing it into the shared OnceLock,
        // even when subsequent memo insertion is declined.
        for step in &steps.steps {
            let Some((_, units)) = system.optional_source_key(&step.post, ctx)? else {
                return Ok(());
            };
            let Some(total) = admitted.checked_add(units) else {
                return Ok(());
            };
            admitted = total;
        }
        let mut entries = self.entries.lock().expect("task-source memo lock");
        if entries.get(key).is_some_and(|rows| {
            rows.iter().any(|(held, custody, _)| {
                held.as_ref() == anchor && same_custody(custody.as_ref(), state)
            })
        }) {
            return Ok(());
        }
        // Other callers can have populated shared keys or inserted anchor
        // rows during preparation. Recount and admit the current delta.
        let Some(required) = entry_units(
            entries.get(key).map_or(0, Vec::capacity),
            key,
            anchor,
            state,
            steps,
            ctx,
        )?
        else {
            return Ok(());
        };
        if !system.try_retain_model_result(required.saturating_sub(admitted)) {
            return Ok(());
        }
        let rows = entries.entry(key.clone()).or_default();
        if rows.try_reserve_exact(1).is_err() {
            return Ok(());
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
        Ok(())
    }

    #[cfg(feature = "test-support")]
    pub(super) fn len(&self) -> usize {
        self.entries
            .lock()
            .expect("task-source memo lock")
            .values()
            .map(Vec::len)
            .sum()
    }
}

#[implements("FR-277-AC-1")]
fn entry_units(
    rows: usize,
    key: &StateKey,
    anchor: Option<&SelectedAnchor>,
    state: &ModelSimState,
    steps: &GuardedSteps,
    ctx: &crate::context::EvalContext<'_>,
) -> Result<Option<u64>, filament_exact::Stop> {
    let Some(bytes) = retained_bytes(key, anchor, state, steps, ctx)? else {
        return Ok(None);
    };
    let total = rows
        .checked_add(1)
        .and_then(|rows| rows.checked_mul(std::mem::size_of::<Anchored>()))
        .and_then(|rows| bytes.checked_add(rows));
    Ok(total.and_then(|total| u64::try_from(total).ok()))
}

#[implements("FR-277-AC-1")]
fn retained_bytes(
    key: &StateKey,
    anchor: Option<&SelectedAnchor>,
    state: &ModelSimState,
    steps: &GuardedSteps,
    ctx: &crate::context::EvalContext<'_>,
) -> Result<Option<usize>, filament_exact::Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let custody = match state.origin_custody() {
        Some((indices, writes)) => retained::origin_custody(indices, writes, bounds, storage)?,
        None => Some(0),
    };
    let Some(custody) = custody else {
        return Ok(None);
    };
    let mut bytes = std::mem::size_of::<Cached>()
        .saturating_add(4 * std::mem::size_of::<usize>())
        .saturating_add(std::mem::align_of::<std::sync::atomic::AtomicUsize>() - 1)
        .saturating_add(retained::map::<StateKey, Vec<Anchored>>(1))
        .saturating_add(key.as_bytes().len())
        .saturating_add(anchor.map_or(0, |anchor| anchor.name.capacity()))
        .saturating_add(retained::vector(&steps.steps))
        .saturating_add(custody);
    for step in &steps.steps {
        let Some(step) = step_bytes(step, ctx)? else {
            return Ok(None);
        };
        bytes = bytes.saturating_add(step);
    }
    Ok((bytes != usize::MAX).then_some(bytes))
}

#[implements("FR-277-AC-1")]
fn step_bytes(
    step: &GuardedStep,
    ctx: &crate::context::EvalContext<'_>,
) -> Result<Option<usize>, filament_exact::Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let Some(post) = step.post.retained_bytes(bounds, storage)? else {
        return Ok(None);
    };
    let mut bytes = std::mem::size_of::<GuardedStep>()
        .saturating_add(retained::transition(&step.transition))
        .saturating_add(retained::reference(&step.receiver, bounds, storage)?)
        .saturating_add(step.operation.capacity())
        .saturating_add(post)
        .saturating_add(retained::vector(&step.parts))
        .saturating_add(retained::vector(&step.resets))
        .saturating_add(retained::vector(&step.carries))
        .saturating_add(retained::vector(&step.guards))
        .saturating_add(retained::vector(&step.task_releases));
    for part in &step.parts {
        bytes = bytes.saturating_add(retained::vector(part));
        for constraint in part {
            bytes = bytes.saturating_add(retained::rational(constraint.bound(), bounds, storage)?);
        }
    }
    for (_, value) in &step.resets {
        bytes = bytes.saturating_add(retained::rational(value, bounds, storage)?);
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
    Ok((bytes != usize::MAX).then_some(bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-226-AC-9", "FR-277-AC-1")]
    #[test]
    fn source_and_strict_bare_cache_custody_uses_original_roots_and_preserves_cow_masks() {
        crate::simulation::model::origin_custody_tests::fixture(|source, bare| {
            let bounds = crate::simulation::test_route::bounds();
            let ctx = crate::simulation::test_route::root(&bounds);
            let ctx = &ctx;
            let held_value = |value: &filament_exact::Value| {
                Some(
                    filament_exact::StorageBox::admitted(
                        crate::test_support::copy(value),
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .expect("the test route holds one field value"),
                )
            };
            let layout = |indices: &_, writes: Option<&Arc<_>>| {
                retained::origin_custody(indices, writes, ctx.bounds(), ctx.builder())
                    .expect("ample bounds")
                    .expect("a measured physical layout")
            };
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
                    .write_field(population, "c1", field, held_value(value))
                    .expect("actual SAME-value write");
                assert_eq!(
                    system
                        .state_key_of(original.state(), ctx)
                        .expect("original semantic key"),
                    system
                        .state_key_of(changed.state(), ctx)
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
                    layout(new_indices, Some(new_writes)) > layout(indices, None),
                    "the private write mask adds to the original roots' physical layout"
                );
                let weak = Arc::downgrade(new_writes);
                let held_written = Custody {
                    indices: new_indices.clone(),
                    writes: Some(Arc::clone(new_writes)),
                };
                assert!(same_custody(Some(&held_written), &changed));
                changed
                    .write_field(population, "c1", field, held_value(value))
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

    #[trace("FR-277-AC-1")]
    #[test]
    fn dropping_the_task_memo_releases_its_stored_result() {
        let memo = GuardedMemo::default();
        let cached = Arc::new(Cached {
            steps: GuardedSteps {
                steps: Vec::new(),
                undefined: None,
                refused: None,
            },
            candidates: 0,
        });
        let weak = Arc::downgrade(&cached);
        memo.entries
            .lock()
            .expect("memo lock")
            .insert(StateKey::default(), vec![(None, None, cached)]);
        assert!(weak.upgrade().is_some());
        drop(memo);
        assert!(
            weak.upgrade().is_none(),
            "no stored expansion escapes the owner"
        );
    }
}
