// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional successful source expansions owned by one task product.

use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use fsl_semantics::model::observation::SelectedAnchor;

use super::{GuardedStep, GuardedSteps};
use crate::simulation::model::{retained, ModelSystem};
use crate::simulation::StateKey;

type Anchored = (Option<SelectedAnchor>, Arc<Cached>);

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
    pub(super) fn find(
        &self,
        key: &StateKey,
        anchor: Option<&SelectedAnchor>,
    ) -> Option<Arc<Cached>> {
        self.entries
            .lock()
            .expect("task-source memo lock")
            .get(key)?
            .iter()
            .find(|(held, _)| held.as_ref() == anchor)
            .map(|(_, value)| Arc::clone(value))
    }

    #[implements("FR-277-AC-1")]
    pub(super) fn retain(
        &self,
        system: &ModelSystem<'_>,
        key: &StateKey,
        anchor: Option<&SelectedAnchor>,
        steps: &GuardedSteps,
        candidates: u64,
    ) {
        let base = {
            let entries = self.entries.lock().expect("task-source memo lock");
            if entries
                .get(key)
                .is_some_and(|rows| rows.iter().any(|(held, _)| held.as_ref() == anchor))
            {
                return;
            }
            entry_units(
                entries.get(key).map_or(0, Vec::capacity),
                key,
                anchor,
                steps,
            )
        };
        let Some(mut admitted) = base else {
            return;
        };
        if !system.try_retain_model_result(admitted) {
            return;
        }
        // A prepared key is also reachable through application-state clones.
        // Admit its storage before publishing it into the shared OnceLock,
        // even when subsequent memo insertion is declined.
        for step in &steps.steps {
            let Some((_, units)) = system.optional_source_key(&step.post) else {
                return;
            };
            let Some(total) = admitted.checked_add(units) else {
                return;
            };
            admitted = total;
        }
        let mut entries = self.entries.lock().expect("task-source memo lock");
        if entries
            .get(key)
            .is_some_and(|rows| rows.iter().any(|(held, _)| held.as_ref() == anchor))
        {
            return;
        }
        // Other callers can have populated shared keys or inserted anchor
        // rows during preparation. Recount and admit the current delta.
        let Some(required) = entry_units(
            entries.get(key).map_or(0, Vec::capacity),
            key,
            anchor,
            steps,
        ) else {
            return;
        };
        if !system.try_retain_model_result(required.saturating_sub(admitted)) {
            return;
        }
        let rows = entries.entry(key.clone()).or_default();
        if rows.try_reserve_exact(1).is_err() {
            return;
        }
        rows.push((
            anchor.cloned(),
            Arc::new(Cached {
                steps: steps.clone(),
                candidates,
            }),
        ));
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

fn entry_units(
    rows: usize,
    key: &StateKey,
    anchor: Option<&SelectedAnchor>,
    steps: &GuardedSteps,
) -> Option<u64> {
    let bytes = retained_bytes(key, anchor, steps)?.checked_add(
        rows.checked_add(1)?
            .checked_mul(std::mem::size_of::<Anchored>())?,
    )?;
    u64::try_from(bytes).ok()
}

fn retained_bytes(
    key: &StateKey,
    anchor: Option<&SelectedAnchor>,
    steps: &GuardedSteps,
) -> Option<usize> {
    let mut bytes = std::mem::size_of::<Cached>()
        .saturating_add(4 * std::mem::size_of::<usize>())
        .saturating_add(std::mem::align_of::<std::sync::atomic::AtomicUsize>() - 1)
        .saturating_add(retained::map::<StateKey, Vec<Anchored>>(1))
        .saturating_add(key.as_bytes().len())
        .saturating_add(anchor.map_or(0, |anchor| anchor.name.capacity()))
        .saturating_add(retained::vector(&steps.steps));
    for step in &steps.steps {
        bytes = bytes.saturating_add(step_bytes(step)?);
    }
    (bytes != usize::MAX).then_some(bytes)
}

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
            bytes = bytes.saturating_add(retained::rational(&constraint.bound));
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
            .insert(StateKey::default(), vec![(None, cached)]);
        assert!(weak.upgrade().is_some());
        drop(memo);
        assert!(
            weak.upgrade().is_none(),
            "no stored expansion escapes the owner"
        );
    }
}
