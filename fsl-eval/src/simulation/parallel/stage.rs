// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded, caller-backed worker output for the FR-101 parallel explorer.

use ix_trace_rs::implements;

use super::subject::{CheckedParallelSubject, ParallelAction, ParallelRule};

const JOB_BYTES: usize = size_of::<u32>();
const HEADER_BYTES: usize = JOB_BYTES + size_of::<u32>();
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

/// The slot starts with its job state, then a match count and rule/target pairs.
/// A rule index references the checked rule in the admitted subject. The
/// worker computes the target and the coordinator never reevaluates the guard.
fn write_slot(subject: &CheckedParallelSubject, slot: &mut [u8]) {
    let (job, result) = slot.split_at_mut(JOB_BYTES);
    let state = word(job);
    let (count_bytes, records) = result.split_at_mut(HEADER_BYTES - JOB_BYTES);
    let mut records = records.chunks_exact_mut(RECORD_BYTES);
    let mut count = 0u32;
    for (index, rule) in subject.rules.iter().enumerate() {
        if !rule.from.contains(&state) {
            continue;
        }
        let record = records.next().expect("the slot covers every rule once");
        let (number, target) = record.split_at_mut(JOB_BYTES);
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
    count_bytes.copy_from_slice(&count.to_le_bytes());
}

pub(super) fn recorded_state(slot: &[u8]) -> u32 {
    word(&slot[..JOB_BYTES])
}

pub(super) fn recorded_rules<'a>(
    subject: &'a CheckedParallelSubject,
    slot: &'a [u8],
) -> impl Iterator<Item = (&'a ParallelRule, u32)> {
    let (header, records) = slot.split_at(HEADER_BYTES);
    records
        .chunks_exact(RECORD_BYTES)
        .take(word(&header[JOB_BYTES..]) as usize)
        .map(move |record| {
            let (index, target) = record.split_at(JOB_BYTES);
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
    stage_with(
        states.zip(bytes.chunks_exact_mut(subject.slot_bytes)),
        |slot| {
            #[cfg(test)]
            if let Some(observer) = &observer {
                observer.start(recorded_state(slot));
            }
            write_slot(subject, slot);
            #[cfg(test)]
            if let Some(observer) = &observer {
                observer.complete(recorded_state(slot));
            }
        },
        #[cfg(test)]
        observer.as_deref(),
    )
}

fn stage_with<'a>(
    jobs: impl Iterator<Item = (u32, &'a mut [u8])>,
    stage: impl Fn(&mut [u8]) + Sync,
    #[cfg(test)] observer: Option<&tests::Observer>,
) -> usize {
    let mut jobs = jobs.peekable();
    let Some((head, first)) = jobs.next() else {
        return 0;
    };
    first[..JOB_BYTES].copy_from_slice(&head.to_le_bytes());
    #[cfg(test)]
    if let Some(observer) = observer {
        observer.reserve(first.len());
    }
    if jobs.peek().is_none() {
        stage(first);
        return 1;
    }
    std::thread::scope(|scope| {
        let mut started = 1;
        #[cfg(test)]
        let mut reserved = first.len();
        for (state, slot) in jobs {
            slot[..JOB_BYTES].copy_from_slice(&state.to_le_bytes());
            #[cfg(test)]
            if let Some(observer) = observer {
                observer.reserve(reserved + slot.len());
                if observer.decline_optional_launch(started - 1) {
                    break;
                }
                reserved += slot.len();
            }
            let stage = &stage;
            if std::thread::Builder::new()
                .spawn_scoped(scope, move || stage(slot))
                .is_err()
            {
                break;
            }
            started += 1;
        }
        #[cfg(test)]
        if let Some(observer) = observer {
            observer.launched(started - 1);
        }
        stage(first);
        started
    })
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Condvar, Mutex};
    use std::time::Duration;

    use filament_exact::{Cancel, NodeKey, ValueType};
    use filament_semantic_value::catalog::CatalogCode;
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
        peak_workers: AtomicUsize,
        force_completion_order: bool,
        max_optional_launches: Option<usize>,
    }

    thread_local! {
        pub(super) static OBSERVER: RefCell<Option<Arc<Observer>>> = const { RefCell::new(None) };
    }

    impl Observer {
        pub(super) fn start(&self, state: u32) {
            self.starts.lock().expect("test starts").push(state);
            if self.force_completion_order && state == 1 {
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

        pub(super) fn launched(&self, workers: usize) {
            self.peak_workers.fetch_max(workers, Ordering::Relaxed);
        }

        pub(super) fn decline_optional_launch(&self, launched: usize) -> bool {
            self.max_optional_launches
                .is_some_and(|limit| launched >= limit)
        }
    }

    #[test]
    #[trace("TC-1417", "FR-101-AC-16", "FR-101-AC-17", "FR-101-AC-25")]
    fn bounded_public_route_settles_in_order_when_the_later_slot_finishes_first() {
        let observer = Arc::new(Observer {
            force_completion_order: true,
            ..Observer::default()
        });
        let mut rules: Vec<_> = (1..=4)
            .map(|id| ParallelRule {
                id,
                from: 0..=0,
                action: ParallelAction::Assign {
                    state: id,
                    finding: Some(id),
                },
            })
            .collect();
        rules.push(ParallelRule {
            id: 5,
            from: 1..=1,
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
        assert_eq!(observer.peak_workers.load(Ordering::Relaxed), 3);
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
        } = result.outcome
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
        assert_eq!(result.findings.len(), 1);
    }

    #[test]
    #[trace("TC-1417", "FR-101-AC-24")]
    fn checked_slot_sizing_refuses_unrepresentable_rule_counts() {
        assert_eq!(slot_bytes(usize::MAX), None);
        assert_eq!(slot_bytes(0), Some(HEADER_BYTES));
    }

    #[test]
    #[trace("TC-1417", "FR-101-AC-25")]
    fn optional_launch_decline_keeps_the_single_slot_result() {
        let subject = CheckedParallelSubject::admit(ParallelDescription {
            last_state: 2,
            initial: vec![0, 1, 2],
            rules: vec![ParallelRule {
                id: 1,
                from: 0..=2,
                action: ParallelAction::Add {
                    delta: 0,
                    finding: Some(1),
                },
            }],
        })
        .expect("checked finite rules");
        let slot_bytes = subject.workspace_bytes_per_slot();
        let run = |slots| {
            let mut buffer = vec![0; slot_bytes * slots];
            let bounds = test_route::bounds();
            let mut ctx = test_route::root(&bounds);
            let result = explore_request_parallel(
                &subject,
                &[] as &[(NodeKey, &ValueType)],
                &TypeEnvironment::default(),
                100,
                ExplorationLimits::default(),
                None,
                4,
                &mut ParallelWorkspace::from_buffer(&mut buffer),
                || false,
                &mut ctx,
            )
            .expect("the caller slot always runs");
            result
        };
        let reference = run(1);
        let observer = Arc::new(Observer {
            max_optional_launches: Some(0),
            ..Observer::default()
        });
        let _ = OBSERVER.with(|slot| slot.replace(Some(observer.clone())));
        let declined = run(4);
        let _ = OBSERVER.with(|slot| slot.replace(None));
        assert_eq!(declined.outcome, reference.outcome);
        assert_eq!(declined.findings.len(), 3);
        for (actual, expected) in declined.findings.iter().zip(&reference.findings) {
            assert_eq!(actual.state, expected.state);
            assert_eq!(actual.depth, expected.depth);
            assert_eq!(&*actual.findings, &*expected.findings);
        }
        assert_eq!(observer.peak_workers.load(Ordering::Relaxed), 0);
        assert_eq!(observer.peak_bytes.load(Ordering::Relaxed), 2 * slot_bytes);
        assert_eq!(*observer.starts.lock().expect("started states"), [0, 1, 2]);
    }

    #[test]
    #[trace("FR-101-AC-26")]
    fn context_deadline_is_reported_with_the_deadline_cause() {
        let subject = CheckedParallelSubject::admit(ParallelDescription {
            last_state: 0,
            initial: vec![0],
            rules: Vec::new(),
        })
        .expect("checked finite subject");
        let cancel = Cancel::new().with_deadline(|| true);
        let bounds = filament_exact::Bounds::new(crate::simulation::test_route::limits(), cancel.clone());
        let mut ctx = test_route::root(&bounds);
        let mut buffer = vec![0; subject.workspace_bytes_per_slot()];
        let result = explore_request_parallel(
            &subject,
            &[] as &[(NodeKey, &ValueType)],
            &TypeEnvironment::default(),
            100,
            ExplorationLimits::default(),
            None,
            1,
            &mut ParallelWorkspace::from_buffer(&mut buffer),
            || false,
            &mut ctx,
        )
        .expect("deadline is a typed outcome");
        let Outcome::Cancelled { cause, stats, frontier } = result.outcome else {
            panic!("deadline must stop before exploration");
        };
        assert_eq!(cause, CatalogCode::new("cancelled", "deadline"));
        assert_eq!(stats.states, 1);
        assert_eq!(stats.transitions, 0);
        assert_eq!(frontier, [StateKey::from_canonical_bytes(b"0".to_vec())]);
    }
}
