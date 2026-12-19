// SPDX-License-Identifier: AGPL-3.0-or-later
//! The execution context of one route: shared value bounds, the route's search
//! counters, the one diagnostic step counter, the position it reports in a
//! stop, and the storage owner.
//!
//! An [`Exec`] is created only at a route root, by [`Exec::route_root`]. Every
//! nested evaluator loop, call and resume borrows it as `&Exec`, so there is
//! exactly one step counter per execution. The counter lives in a [`Cell`] and
//! needs no `&mut`.
//!
//! Rule S1: the step count is diagnostic. It is numbered from 1, has no
//! default limit, is not compared between builds and is not stored in any
//! identity. Its one use besides display is stop-at-step reproduction on the
//! same build ([`Exec::stop_at_step`]).

use alloc::{boxed::Box, collections::BTreeMap};
use core::cell::{Cell, RefCell};

use filament_exact::{Bounds, CancelCause, Needed, Stop, StorageBudget};
use ix_trace_rs::implements;

use crate::stop_record::{
    NotAStop, RoutePosition, StopCause, StopNeeded, StopRecord, StopSource, StopUnit,
    LIVE_FRAMES_SETTING,
};

/// The route's byte owner and the setting a storage stop at it names.
#[derive(Clone, Debug)]
pub struct StorageOwner {
    budget: StorageBudget,
    setting: &'static str,
}

impl StorageOwner {
    /// Pair a live byte budget with the `storage.*` setting that raises it.
    #[must_use]
    pub const fn new(budget: StorageBudget, setting: &'static str) -> Self {
        Self { budget, setting }
    }

    /// The kernel byte budget operations reserve against.
    #[must_use]
    pub const fn budget(&self) -> &StorageBudget {
        &self.budget
    }

    /// The setting a stop at this owner names.
    #[must_use]
    pub const fn setting(&self) -> &'static str {
        self.setting
    }
}

/// A stop injected before dispatch N (rule R6).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Injection {
    step: u64,
    cause: CancelCause,
}

/// The execution context of one route. There is no `Default`: a context exists
/// only where a route starts.
#[derive(Debug)]
pub struct Exec<'bounds> {
    bounds: &'bounds Bounds,
    storage: StorageOwner,
    steps: Cell<u64>,
    injection: Option<Injection>,
    searches: RefCell<BTreeMap<&'static str, u64>>,
    position: Cell<Option<RoutePosition>>,
}

impl<'bounds> Exec<'bounds> {
    /// Create the context of a route root. Nested work borrows it.
    #[must_use]
    pub fn route_root(bounds: &'bounds Bounds, storage: StorageOwner) -> Self {
        Self {
            bounds,
            storage,
            steps: Cell::new(0),
            injection: None,
            searches: RefCell::new(BTreeMap::new()),
            position: Cell::new(None),
        }
    }

    /// Reproduce a stop: dispatch number `step` (from 1) stops with `cause`
    /// before its effects. Offered only on a route that is single-threaded or
    /// deterministic by construction.
    #[must_use]
    #[implements("FR-277-AC-17")]
    pub const fn stop_at_step(mut self, step: u64, cause: CancelCause) -> Self {
        self.injection = Some(Injection { step, cause });
        self
    }

    /// The value bounds, shared by borrow.
    #[must_use]
    pub const fn bounds(&self) -> &'bounds Bounds {
        self.bounds
    }

    /// The route's storage owner.
    #[must_use]
    pub const fn storage(&self) -> &StorageOwner {
        &self.storage
    }

    /// Steps dispatched so far. Diagnostic only (rule S1).
    #[must_use]
    pub fn steps(&self) -> u64 {
        self.steps.get()
    }

    /// Record the route's own search position for any later stop.
    pub fn set_position(&self, position: RoutePosition) {
        self.position.set(Some(position));
    }

    /// Admit the next dispatch: poll cancellation, number the step from 1 and
    /// apply an injected stop before the step's effects.
    ///
    /// # Errors
    ///
    /// Returns the stop record when the step was injected or the shared handle
    /// was cancelled; the step is then not taken.
    #[implements("FR-277-AC-17", "FR-620-AC-6")]
    pub fn dispatch(&self, source: &dyn StopSource) -> Result<u64, Box<StopRecord>> {
        let step = self.steps.get().saturating_add(1);
        self.steps.set(step);
        if let Some(injection) = self.injection.filter(|injection| injection.step == step) {
            return Err(self.finish(StopRecord::interruption(injection.cause), source));
        }
        self.poll(source)?;
        Ok(step)
    }

    /// Poll cancellation without taking a step: tail calls and cache hits (R7).
    ///
    /// # Errors
    ///
    /// Returns a `cancelled` or `deadline` record carrying the observed cause.
    pub fn poll(&self, source: &dyn StopSource) -> Result<(), Box<StopRecord>> {
        let cancel = self.bounds.cancel();
        if cancel.poll() {
            if let Some(cause) = cancel.cause() {
                return Err(self.finish(StopRecord::interruption(cause), source));
            }
        }
        Ok(())
    }

    /// Admit one discrete visit counted under `setting` against `bound`.
    /// The count is checked before the visit, so a refused visit is not taken.
    ///
    /// # Errors
    ///
    /// Returns a `search-limit` record whose `needed` is the denied count.
    #[implements("FR-255-AC-1")]
    pub fn visit(
        &self,
        setting: &'static str,
        bound: u64,
        source: &dyn StopSource,
    ) -> Result<(), Box<StopRecord>> {
        let mut searches = self.searches.borrow_mut();
        let count = searches.entry(setting).or_insert(0);
        let next = count.saturating_add(1);
        if next > bound {
            drop(searches);
            let needed = StopNeeded {
                amount: Needed::Exact(next),
                unit: StopUnit::Count,
            };
            let record = StopRecord::limit(StopCause::SearchLimit, setting, bound, needed);
            return Err(self.finish(record, source));
        }
        *count = next;
        Ok(())
    }

    /// The live-frame bound was reached: `needed` frames against `bound`.
    pub fn live_frames_exceeded(
        &self,
        bound: u64,
        needed: u64,
        source: &dyn StopSource,
    ) -> Box<StopRecord> {
        let needed = StopNeeded {
            amount: Needed::Exact(needed),
            unit: StopUnit::Frames,
        };
        let record = StopRecord::limit(StopCause::LiveFrames, LIVE_FRAMES_SETTING, bound, needed);
        self.finish(record, source)
    }

    /// A supplied input-byte bound was reached.
    pub fn input_limit_exceeded(
        &self,
        setting: &'static str,
        bound: u64,
        needed: Needed,
        source: &dyn StopSource,
    ) -> Box<StopRecord> {
        let needed = StopNeeded {
            amount: needed,
            unit: StopUnit::Bytes,
        };
        let record = StopRecord::limit(StopCause::InputLimit, setting, bound, needed);
        self.finish(record, source)
    }

    /// The common record for a kernel stop, filled with this context's
    /// location, stack, position and steps.
    ///
    /// # Errors
    ///
    /// Returns [`NotAStop`] for a semantic refusal or a physical allocation or
    /// capacity failure, which have their own outcomes.
    pub fn stop_record(
        &self,
        stop: Stop,
        source: &dyn StopSource,
    ) -> Result<Box<StopRecord>, NotAStop> {
        StopRecord::from_kernel(stop, self.storage.setting)
            .map(|record| self.finish(record, source))
    }

    fn finish(&self, mut record: StopRecord, source: &dyn StopSource) -> Box<StopRecord> {
        record.location = source.location();
        record.call_stack = source.call_stack();
        record.position = self.position.get();
        record.steps = Some(self.steps.get());
        Box::new(record)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stop_record::{CallFrame, NoSource, StopClass};
    use alloc::{string::String, vec, vec::Vec};
    use filament_exact::{
        Cancel, LimitKind, PhysicalStop, SemanticStop, StorageClass, ValueLimits,
    };
    use ix_trace_rs::trace;

    fn bounds(cancel: Cancel) -> Bounds {
        Bounds::new(
            ValueLimits {
                integer_bits: 64,
                decimal_digits: 64,
                scale_expansion: 64,
                text_input_bytes: 64,
                text_scalars: 64,
                normalized_scalars: 64,
                unit_edges: 8,
                value_occurrences: 64,
            },
            cancel,
        )
    }

    fn owner() -> StorageOwner {
        StorageOwner::new(
            StorageBudget::new(StorageClass::Builder, 16),
            "storage.builder_bytes",
        )
    }

    struct Frames;

    impl StopSource for Frames {
        fn location(&self) -> Option<filament_exact::Location> {
            None
        }

        fn call_stack(&self) -> Vec<CallFrame> {
            vec![CallFrame {
                callee: String::from("outer"),
                location: None,
            }]
        }
    }

    /// A trivial counter loop: `n` dispatches, each adding its step number.
    fn run(exec: &Exec<'_>, n: u64) -> Result<u64, Box<StopRecord>> {
        let mut total = 0;
        for _ in 0..n {
            total += exec.dispatch(&Frames)?;
        }
        Ok(total)
    }

    #[test]
    #[trace("FR-277-AC-17")]
    fn stop_at_step_injects_before_that_dispatch_and_reproduces() {
        let bounds = bounds(Cancel::new());
        let first = Exec::route_root(&bounds, owner()).stop_at_step(4, CancelCause::Deadline);
        let stop = run(&first, 10).expect_err("injected stop");
        assert_eq!(stop.cause, StopCause::Deadline);
        assert_eq!(stop.steps, Some(4));
        assert_eq!(stop.call_stack.len(), 1);
        // Steps 1..=3 took effect, dispatch 4's effects did not.
        let again = Exec::route_root(&bounds, owner()).stop_at_step(4, CancelCause::Deadline);
        assert_eq!(run(&again, 3), Ok(6));
        assert_eq!(*run(&again, 10).expect_err("same stop"), *stop);
    }

    #[test]
    #[trace("FR-277-AC-17")]
    fn nested_loops_share_one_counter_numbered_from_one() {
        let bounds = bounds(Cancel::new());
        let exec = Exec::route_root(&bounds, owner());
        let inner = |exec: &Exec<'_>| exec.dispatch(&NoSource);
        assert_eq!(exec.dispatch(&NoSource), Ok(1));
        assert_eq!(inner(&exec), Ok(2));
        assert_eq!(exec.steps(), 2);
    }

    #[test]
    #[trace("FR-620-AC-6", "FR-286-AC-5")]
    fn deadline_and_cancel_are_their_own_causes_and_never_verdicts() {
        for (cause, expected) in [
            (CancelCause::Deadline, StopCause::Deadline),
            (CancelCause::Requested, StopCause::Cancelled),
        ] {
            let cancel = Cancel::new();
            let bounds = bounds(cancel.clone());
            let exec = Exec::route_root(&bounds, owner());
            assert_eq!(exec.dispatch(&NoSource), Ok(1));
            cancel.cancel(cause);
            let stop = exec.dispatch(&NoSource).expect_err("cancelled");
            assert_eq!(stop.cause, expected);
            assert_eq!(stop.cause.class(), StopClass::Interrupted);
            assert_eq!(stop.bound, None);
            assert_eq!(stop.needed, None);
            assert_eq!(exec.poll(&NoSource).expect_err("still").cause, expected);
        }
        for cause in StopCause::ALL {
            let interrupted = matches!(cause, StopCause::Deadline | StopCause::Cancelled);
            assert_eq!(cause.class() == StopClass::Interrupted, interrupted);
        }
    }

    #[test]
    #[trace("FR-255-AC-1", "FR-286-AC-5")]
    fn every_kernel_stop_variant_maps_to_a_record_or_is_returned() {
        let bounds = bounds(Cancel::new());
        let exec = Exec::route_root(&bounds, owner());
        exec.set_position(RoutePosition {
            kind: "state",
            index: 7,
        });
        let value = exec
            .stop_record(
                Stop::ValueLimit {
                    limit: LimitKind::IntegerBits,
                    bound: 64,
                    needed: Needed::AtLeast(65),
                },
                &Frames,
            )
            .expect("record");
        assert_eq!(value.cause, StopCause::ValueLimit);
        assert_eq!(value.setting, Some("value.integer_bits"));
        assert_eq!(value.bound, Some(64));
        assert_eq!(
            value.needed,
            Some(StopNeeded {
                amount: Needed::AtLeast(65),
                unit: StopUnit::Bits
            })
        );
        assert_eq!(value.position.map(|p| p.index), Some(7));

        let live = exec
            .stop_record(
                Stop::ValueLimit {
                    limit: LimitKind::LiveOccurrences,
                    bound: 2,
                    needed: Needed::Exact(3),
                },
                &NoSource,
            )
            .expect("record");
        assert_eq!(live.cause, StopCause::LiveFrames);
        assert_eq!(live.setting, Some("evaluation.live_occurrences"));

        let storage = exec
            .stop_record(
                Stop::Physical(PhysicalStop::WorkspaceLimit {
                    class: StorageClass::Builder,
                    bound: 16,
                    requested: Needed::Unrepresentable,
                }),
                &NoSource,
            )
            .expect("record");
        assert_eq!(storage.cause, StopCause::StorageLimit);
        assert_eq!(storage.setting, Some("storage.builder_bytes"));
        assert_eq!(storage.needed.map(|n| n.unit), Some(StopUnit::Bytes));

        let cancelled = exec
            .stop_record(
                Stop::Cancelled {
                    cause: CancelCause::Deadline,
                },
                &NoSource,
            )
            .expect("record");
        assert_eq!(cancelled.cause, StopCause::Deadline);

        for other in [
            Stop::Semantic(SemanticStop::IntegerSpelling),
            Stop::Physical(PhysicalStop::Allocation { requested_bytes: 8 }),
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }),
        ] {
            assert_eq!(
                exec.stop_record(other.clone(), &NoSource),
                Err(NotAStop(other))
            );
        }
    }

    #[test]
    #[trace("FR-255-AC-1")]
    fn search_visits_stop_before_the_denied_visit() {
        let bounds = bounds(Cancel::new());
        let exec = Exec::route_root(&bounds, owner());
        assert!(exec.visit("model_check.max_states", 2, &NoSource).is_ok());
        assert!(exec.visit("model_check.max_states", 2, &NoSource).is_ok());
        let stop = exec
            .visit("model_check.max_states", 2, &NoSource)
            .expect_err("third visit");
        assert_eq!(stop.cause, StopCause::SearchLimit);
        assert_eq!(stop.bound, Some(2));
        assert_eq!(stop.needed.map(|n| n.amount), Some(Needed::Exact(3)));
        assert!(exec.visit("model_check.max_edges", 2, &NoSource).is_ok());
    }

    #[test]
    #[trace("FR-286-AC-5")]
    fn steps_never_enter_stop_equality() {
        let mut left = StopRecord::interruption(CancelCause::Requested);
        let mut right = left.clone();
        left.steps = Some(3);
        right.steps = Some(900);
        assert_eq!(left, right);
    }

    #[test]
    #[trace("FR-286-AC-5")]
    fn cause_spellings_round_trip() {
        for cause in StopCause::ALL {
            assert_eq!(StopCause::from_code(cause.as_str()), Some(cause));
        }
        assert_eq!(StopCause::from_code("work-limit"), None);
    }
}
