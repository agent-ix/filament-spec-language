// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded, caller-backed worker output for the FR-101 parallel explorer.

use ix_trace_rs::implements;

use super::subject::{CheckedParallelSubject, ParallelAction, ParallelRule};

const HEADER_BYTES: usize = size_of::<u32>();
const RECORD_BYTES: usize = 2 * size_of::<u32>();

pub(super) fn slot_bytes(rules: usize) -> Option<usize> {
    u32::try_from(rules).ok()?;
    rules.checked_mul(RECORD_BYTES)?.checked_add(HEADER_BYTES)
}

/// Borrowed, already physically backed storage for the run's job slots.
pub struct ParallelWorkspace<'a> {
    pub(super) buffer: &'a mut [u8],
}

impl<'a> ParallelWorkspace<'a> {
    /// Borrow a buffer exclusively for staging. Previous contents are ignored.
    #[must_use]
    pub const fn from_buffer(buffer: &'a mut [u8]) -> Self {
        Self { buffer }
    }
}

fn word(input: &[u8]) -> u32 {
    u32::from_le_bytes(input.try_into().expect("a staging word has four bytes"))
}

/// The fixed record format is a match count and then rule index/target pairs.
/// A rule index references its checked effect list, in effect order. The worker
/// computes the target and the coordinator never reevaluates the rule or guard.
fn write_slot(subject: &CheckedParallelSubject, state: u32, slot: &mut [u8]) {
    let (header, records) = slot.split_at_mut(HEADER_BYTES);
    let mut records = records.chunks_exact_mut(RECORD_BYTES);
    let mut count = 0u32;
    for (index, rule) in subject.rules.iter().enumerate() {
        if !rule.from.contains(&state) {
            continue;
        }
        let record = records.next().expect("the slot covers every rule once");
        let (number, target) = record.split_at_mut(HEADER_BYTES);
        let index = u32::try_from(index).expect("the admitted rule count fits a staging word");
        number.copy_from_slice(&index.to_le_bytes());
        let value = rule
            .action
            .target(state)
            .map(|target| u32::try_from(target).expect("admitted targets are in the state domain"))
            .unwrap_or_default();
        target.copy_from_slice(&value.to_le_bytes());
        count += 1;
        if matches!(rule.action, ParallelAction::Stop(_)) {
            break;
        }
    }
    header.copy_from_slice(&count.to_le_bytes());
}

pub(super) fn recorded_rules<'a>(
    subject: &'a CheckedParallelSubject,
    slot: &'a [u8],
) -> impl Iterator<Item = (&'a ParallelRule, u32)> {
    let (header, records) = slot.split_at(HEADER_BYTES);
    records
        .chunks_exact(RECORD_BYTES)
        .take(word(header) as usize)
        .map(move |record| {
            let (index, target) = record.split_at(HEADER_BYTES);
            (&subject.rules[word(index) as usize], word(target))
        })
}

/// Stage the already-admitted breadth-first prefix, keeping the first slot
/// for the calling thread. A failed optional thread simply ends the prefix.
#[implements("FR-101-AC-16", "FR-101-AC-17", "FR-101-AC-25")]
pub(super) fn stage_batch(
    subject: &CheckedParallelSubject,
    states: impl Iterator<Item = u32>,
    bytes: &mut [u8],
) -> usize {
    #[cfg(test)]
    let observer = tests::OBSERVER.with(|value| value.borrow().clone());
    let started = stage_with(
        states.zip(bytes.chunks_exact_mut(subject.slot_bytes)),
        |state, slot| {
            #[cfg(test)]
            if let Some(observer) = &observer {
                observer.start(state);
            }
            write_slot(subject, state, slot);
            #[cfg(test)]
            if let Some(observer) = &observer {
                observer.complete(state);
            }
        },
    );
    #[cfg(test)]
    if let Some(observer) = &observer {
        observer.reserve(started * subject.slot_bytes);
    }
    started
}

fn stage_with<'a>(
    mut jobs: impl Iterator<Item = (u32, &'a mut [u8])>,
    stage: impl Fn(u32, &mut [u8]) + Sync,
) -> usize {
    let Some((head, first)) = jobs.next() else {
        return 0;
    };
    std::thread::scope(|scope| {
        let mut started = 1;
        for (state, slot) in jobs {
            let stage = &stage;
            if std::thread::Builder::new()
                .spawn_scoped(scope, move || stage(state, slot))
                .is_err()
            {
                break;
            }
            started += 1;
        }
        stage(head, first);
        started
    })
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Condvar, Mutex};
    use std::time::Duration;

    use filament_exact::{NodeKey, ValueType};
    use filament_semantic_value::declaration::TypeEnvironment;
    use ix_trace_rs::trace;

    use super::*;
    use crate::simulation::parallel::{explore_request_parallel, ParallelDescription};
    use crate::simulation::test_route;
    use crate::simulation::{ExplorationLimits, Limit, Outcome, StateKey};

    #[derive(Default)]
    pub(super) struct Observer {
        starts: Mutex<Vec<u32>>,
        completed: Mutex<Vec<u32>>,
        progress: Condvar,
        peak_bytes: AtomicUsize,
    }

    thread_local! {
        pub(super) static OBSERVER: RefCell<Option<Arc<Observer>>> = const { RefCell::new(None) };
    }

    impl Observer {
        pub(super) fn start(&self, state: u32) {
            self.starts.lock().expect("test starts").push(state);
            if state == 1 {
                let completed = self.completed.lock().expect("test completions");
                let (_completed, timeout) = self
                    .progress
                    .wait_timeout_while(completed, Duration::from_secs(5), |completed| {
                        !completed.contains(&2)
                    })
                    .expect("test staging completes");
                assert!(!timeout.timed_out(), "later job completes first");
            }
        }

        pub(super) fn complete(&self, state: u32) {
            self.completed.lock().expect("test completions").push(state);
            self.progress.notify_all();
        }

        pub(super) fn reserve(&self, bytes: usize) {
            self.peak_bytes.fetch_max(bytes, Ordering::Relaxed);
        }
    }

    #[test]
    #[trace("TC-1417", "FR-101-AC-16", "FR-101-AC-17", "FR-101-AC-25")]
    fn bounded_public_route_settles_in_order_when_the_later_slot_finishes_first() {
        let observer = Arc::new(Observer::default());
        let mut rules: Vec<_> = (1..=4)
            .map(|id| ParallelRule {
                id,
                from: 0..=0,
                effects: vec![],
                action: ParallelAction::Assign {
                    state: id,
                    finding: Some(id),
                },
            })
            .collect();
        rules.push(ParallelRule {
            id: 5,
            from: 1..=1,
            effects: vec![],
            action: ParallelAction::Add {
                delta: 4,
                finding: Some(5),
            },
        });
        let subject = CheckedParallelSubject::admit(ParallelDescription {
            last_state: 5,
            initial: vec![0],
            rules,
        })
        .expect("checked finite rules");
        let mut bytes = vec![0; subject.workspace_bytes_per_slot() * 4];
        let mut workspace = ParallelWorkspace::from_buffer(&mut bytes);
        let _ = OBSERVER.with(|slot| slot.replace(Some(observer.clone())));
        let bounds = test_route::bounds();
        let result = explore_request_parallel(
            &subject,
            &[] as &[(NodeKey, &ValueType)],
            &TypeEnvironment::default(),
            100,
            ExplorationLimits::default().with_max_states(5),
            None,
            4,
            &mut workspace,
            || false,
            &mut test_route::root(&bounds),
        );
        let _ = OBSERVER.with(|slot| slot.replace(None));
        let result = result.expect("canonical search result");
        assert_eq!(
            observer.peak_bytes.load(Ordering::Relaxed),
            subject.workspace_bytes_per_slot() * 4
        );
        let completed = observer.completed.lock().expect("test completion order");
        assert_eq!(completed.first(), Some(&0));
        let position = |state| {
            completed
                .iter()
                .position(|value| *value == state)
                .expect("completed slot")
        };
        assert!(position(2) < position(1));
        let mut starts = observer.starts.lock().expect("test starts").clone();
        starts.sort_unstable();
        assert_eq!(
            starts,
            [0, 1, 2, 3, 4],
            "only the current and three later starts"
        );
        let Outcome::Bounded {
            frontier,
            limit,
            stats,
        } = result.exploration.outcome
        else {
            panic!("the earlier state's new successor hits the state limit");
        };
        assert_eq!(limit, Limit::States(5));
        assert_eq!(stats.states, 5);
        assert_eq!(
            frontier,
            ["1", "2", "3", "4", "5"]
                .map(|key| StateKey::from_canonical_bytes(key.as_bytes().to_vec()))
        );
        assert_eq!(result.exploration.findings.len(), 1);
    }

    #[test]
    #[trace("TC-1417", "FR-101-AC-24")]
    fn checked_slot_sizing_refuses_unrepresentable_rule_counts() {
        assert_eq!(slot_bytes(usize::MAX), None);
        assert_eq!(slot_bytes(0), Some(HEADER_BYTES));
    }
}
