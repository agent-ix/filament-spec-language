// SPDX-License-Identifier: AGPL-3.0-or-later
//! The route-level context of one execution: shared value bounds, the route's
//! keyed search counters, the position it reports in a stop, and the storage
//! owner.
//!
//! An [`Exec`] is created only at a route root, by [`Exec::route_root`]; nested
//! work borrows it. The evaluation context proper (step counter, frame stack,
//! stop-at-step injection) belongs to the evaluator's own `Exec`; a route root
//! builds both over the same [`Bounds`], and the evaluator's stop converts to
//! the portable [`StopRecord`], whose `steps` is diagnostic only (rule S1: never
//! compared, stored in an identity or defaulted).

use alloc::{boxed::Box, collections::BTreeMap};
use core::cell::{Cell, RefCell};

use filament_exact::{Bounds, Needed, Stop, StorageBudget};
use ix_trace_rs::implements;

use crate::stop_record::{
    NotAStop, RoutePosition, StopCause, StopNeeded, StopRecord, StopUnit, LIVE_FRAMES_SETTING,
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

/// The execution context of one route. There is no `Default`: a context exists
/// only where a route starts.
#[derive(Debug)]
pub struct Exec<'bounds> {
    bounds: &'bounds Bounds,
    storage: StorageOwner,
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
            searches: RefCell::new(BTreeMap::new()),
            position: Cell::new(None),
        }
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

    /// Record the route's own search position for any later stop.
    pub fn set_position(&self, position: RoutePosition) {
        self.position.set(Some(position));
    }

    /// Poll cancellation: tail calls and cache hits (R7).
    ///
    /// # Errors
    ///
    /// Returns a `cancelled` or `deadline` record carrying the observed cause.
    pub fn poll(&self) -> Result<(), Box<StopRecord>> {
        let cancel = self.bounds.cancel();
        if cancel.poll() {
            if let Some(cause) = cancel.cause() {
                return Err(self.finish(StopRecord::interruption(cause)));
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
    pub fn visit(&self, setting: &'static str, bound: u64) -> Result<(), Box<StopRecord>> {
        let mut searches = self.searches.borrow_mut();
        let count = searches.entry(setting).or_insert(0);
        let next = count.saturating_add(1);
        if next > bound {
            drop(searches);
            let record = StopRecord::search_limit(setting, bound, u128::from(next));
            return Err(self.finish(record));
        }
        *count = next;
        Ok(())
    }

    /// The live-frame bound was reached: `needed` frames against `bound`.
    pub fn live_frames_exceeded(&self, bound: u64, needed: u64) -> Box<StopRecord> {
        let needed = StopNeeded {
            amount: Needed::Exact(needed),
            unit: StopUnit::Frames,
        };
        let record = StopRecord::limit(StopCause::LiveFrames, LIVE_FRAMES_SETTING, bound, needed)
            .expect("live-frames is a bound cause with a constant setting");
        self.finish(record)
    }

    /// A supplied input-byte bound was reached.
    pub fn input_limit_exceeded(
        &self,
        setting: &'static str,
        bound: u64,
        needed: Needed,
    ) -> Box<StopRecord> {
        let needed = StopNeeded {
            amount: needed,
            unit: StopUnit::Bytes,
        };
        let record = StopRecord::limit(StopCause::InputLimit, setting, bound, needed)
            .expect("input-limit is a bound cause and every route setting is named");
        self.finish(record)
    }

    /// Build a common record for a configured route limit, preserving this
    /// context's current position.
    pub fn limit_exceeded(
        &self,
        cause: StopCause,
        setting: &'static str,
        bound: u64,
        needed: StopNeeded,
    ) -> Box<StopRecord> {
        self.finish(
            StopRecord::limit(cause, setting, bound, needed)
                .expect("a route limit is a bound cause with a named setting"),
        )
    }

    /// The common record for a kernel stop, filled with this context's
    /// position.
    ///
    /// # Errors
    ///
    /// Returns [`NotAStop`] for a semantic refusal or a physical allocation or
    /// capacity failure, which have their own outcomes.
    pub fn stop_record(&self, stop: Stop) -> Result<Box<StopRecord>, NotAStop> {
        StopRecord::from_kernel(stop, self.storage.setting).map(|record| self.finish(record))
    }

    /// Record a storage stop from an independently bounded owner while
    /// preserving this route's position.
    pub fn stop_record_with_storage_setting(
        &self,
        stop: Stop,
        setting: &'static str,
    ) -> Result<Box<StopRecord>, NotAStop> {
        StopRecord::from_kernel(stop, setting).map(|record| self.finish(record))
    }

    /// Adopt a record built below this route: a stop at a kernel storage class
    /// names this route's storage setting, any other setting is kept, and
    /// every stop takes the route's position.
    pub fn adopt_record(&self, mut record: StopRecord) -> Box<StopRecord> {
        if matches!(
            record.setting,
            Some(
                "storage.workspace_bytes"
                    | "storage.builder_bytes"
                    | "storage.session_bytes"
                    | "storage.retained_bytes"
                    | "storage.cache_bytes"
            )
        ) {
            record.setting = Some(self.storage.setting);
        }
        self.finish(record)
    }

    fn finish(&self, mut record: StopRecord) -> Box<StopRecord> {
        record.position = self.position.get();
        Box::new(record)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stop_record::StopClass;

    use filament_exact::{
        Cancel, CancelCause, LimitKind, PhysicalStop, SemanticStop, StorageClass, ValueLimits,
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
            assert_eq!(exec.poll(), Ok(()));
            cancel.cancel(cause);
            let stop = exec.poll().expect_err("cancelled");
            assert_eq!(stop.cause, expected);
            assert_eq!(stop.cause.class(), StopClass::Interrupted);
            assert_eq!(stop.bound, None);
            assert_eq!(stop.needed, None);
            assert_eq!(exec.poll().expect_err("still").cause, expected);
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
            .stop_record(Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound: 64,
                needed: Needed::AtLeast(65),
            })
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
            .stop_record(Stop::ValueLimit {
                limit: LimitKind::LiveOccurrences,
                bound: 2,
                needed: Needed::Exact(3),
            })
            .expect("record");
        assert_eq!(live.cause, StopCause::LiveFrames);
        assert_eq!(live.setting, Some("evaluation.live_occurrences"));

        let storage = exec
            .stop_record(Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Builder,
                bound: 16,
                requested: Needed::Unrepresentable,
            }))
            .expect("record");
        assert_eq!(storage.cause, StopCause::StorageLimit);
        assert_eq!(storage.setting, Some("storage.builder_bytes"));
        assert_eq!(storage.needed.map(|n| n.unit), Some(StopUnit::Bytes));

        let cancelled = exec
            .stop_record(Stop::Cancelled {
                cause: CancelCause::Deadline,
            })
            .expect("record");
        assert_eq!(cancelled.cause, StopCause::Deadline);

        assert!(matches!(
            exec.stop_record(Stop::Semantic(SemanticStop::IntegerSpelling)),
            Err(NotAStop(Stop::Semantic(SemanticStop::IntegerSpelling)))
        ));
        assert!(matches!(
            exec.stop_record(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: 8
            })),
            Err(NotAStop(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: 8
            })))
        ));
        assert!(matches!(
            exec.stop_record(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            })),
            Err(NotAStop(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            })))
        ));
    }

    #[test]
    #[trace("FR-255-AC-1")]
    fn search_visits_stop_before_the_denied_visit() {
        let bounds = bounds(Cancel::new());
        let exec = Exec::route_root(&bounds, owner());
        assert!(exec.visit("model_check.max_states", 2).is_ok());
        assert!(exec.visit("model_check.max_states", 2).is_ok());
        let stop = exec
            .visit("model_check.max_states", 2)
            .expect_err("third visit");
        assert_eq!(stop.cause, StopCause::SearchLimit);
        assert_eq!(stop.bound, Some(2));
        assert_eq!(stop.needed.map(|n| n.amount), Some(Needed::Exact(3)));
        assert!(exec.visit("model_check.max_edges", 2).is_ok());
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
