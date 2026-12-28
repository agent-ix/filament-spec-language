// SPDX-License-Identifier: AGPL-3.0-or-later
//! The execution context of one evaluation route.
//!
//! An [`EvalContext`] is created once, where a route starts, by
//! [`EvalContext::route_root`]. Everything below the root borrows it: a helper
//! that only needs the shared limits and a storage owner takes `&EvalContext`,
//! and the evaluator's task loop, which advances the step counter and the frame
//! stack, takes `&mut EvalContext`. No function below a route root builds an
//! execution context of its own, and none takes the bounds, a storage budget or
//! a counter as separate parameters when it already has the context.
//!
//! # What the context holds
//!
//! * The evaluator's own `filament_eval::Exec`: the immutable bounds, the
//!   builder and pending storage budgets, the one step counter, the frame
//!   stack and the optional stop-at-step request. There is exactly one counter
//!   and one frame stack per execution; every evaluator loop (expression
//!   tasks, the bare machine, the simulation and temporal walks) and every
//!   nested call advances the same ones through [`EvalContext::begin_dispatch`],
//!   [`EvalContext::push_frame`] and [`EvalContext::pop_frame`].
//! * The route-level remainder, `fsl_foundation::Exec`: keyed search counters,
//!   the route position a stop reports, and the storage owner whose setting a
//!   storage stop names.
//!
//! # Passing it on
//!
//! * A kernel operation takes `ctx.bounds()` and `ctx.builder()` (or
//!   `ctx.pending()` for suspended work and pending operands).
//! * A refusal that stops the route is turned into the portable stop record by
//!   [`EvalContext::portable_stop`], filling the location, call stack and step
//!   count from the evaluator's own stop record.
//! * The step count is diagnostic only: it is never compared, stored in an
//!   identity or defaulted. A cancel or deadline stop is never a verdict.
//!
//! # Reproducing a stop
//!
//! [`EvalContext::stopping_at`] makes dispatch `N` report a stop of a given
//! cancellation cause before any effect of that dispatch, so a recorded stop
//! replays on the same build.

use std::boxed::Box;
use std::string::String;
use std::vec::Vec;

use filament_checked::node::CheckedNode;
use filament_eval::origins::{CheckedOrigins, OriginScope};
use filament_eval::{
    Evaluation, Exec, FamilyOutcome, FrameRecord, StopAtStep, StopRecord as EvalStopRecord,
    StorageLimits,
};
use filament_exact::{
    Bounds, Cancel, Location, NodeKey, Origin, Outcome, PhysicalStop, Stop, StorageBudget,
    StorageClass,
};
use filament_semantic_value::location::ExpressionLocation;
use fsl_foundation::exec::{Exec as RouteExec, StorageOwner};
use fsl_foundation::setting::DEFAULT_LIVE_OCCURRENCES;
use fsl_foundation::stop_record::{CallFrame, NotAStop, RoutePosition, StopRecord};
use ix_trace_rs::implements;

/// The `storage.*` settings a storage stop of each owner names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StorageSettings {
    /// The setting that raises the builder byte bound.
    pub builder: &'static str,
    /// The setting that raises the pending byte bound.
    pub pending: &'static str,
}

/// The storage-setting labels used by an owner-aware route root.
pub const ROUTE_STORAGE_SETTINGS: StorageSettings = StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.session_bytes",
};

/// Located nodes carry their own checked location, so the evaluator's stops
/// never resolve one through the origin tables.
struct NoOrigins;

impl CheckedOrigins for NoOrigins {
    fn at(&self, _: OriginScope, _: &ExpressionLocation) -> &[(NodeKey, Origin)] {
        &[]
    }

    fn node_key(&self, _: OriginScope, _: CheckedNode<'_>) -> Option<&NodeKey> {
        None
    }
}

static NO_ORIGINS: NoOrigins = NoOrigins;

/// The label of a call frame that has no callee, an expression root's frame.
pub const EXPRESSION_FRAME: &str = "<expression>";

/// The label of a call frame whose callee spelling did not fit the bounds or
/// was interrupted while rendering. The stop being reported is kept as it is.
pub const UNRENDERED_FRAME: &str = "<unrendered>";

/// The execution context of one route. There is no `Default` and no `Clone`: a
/// context exists only where a route starts, and its counter and frame stack
/// are owned exactly once.
pub struct EvalContext<'b> {
    eval: Exec<'b>,
    route: RouteExec<'b>,
    settings: StorageSettings,
    live_occurrences: u64,
    finite_window_probe: Option<&'b std::cell::Cell<Option<crate::temporal::FiniteWindowProbe>>>,
    stop_at_step: bool,
    dispatch_count: u64,
}

impl<'b> EvalContext<'b> {
    /// Create the context of a route root over `bounds`. The two storage
    /// owners are bounded by `storage`, and a stop at either names the
    /// matching setting of `settings`.
    #[must_use]
    pub fn route_root(
        bounds: &'b Bounds,
        storage: StorageLimits,
        settings: StorageSettings,
    ) -> Self {
        let eval = Exec::new(bounds, &NO_ORIGINS, storage);
        let owner = StorageOwner::new(eval.builder().clone(), settings.builder);
        Self {
            route: RouteExec::route_root(bounds, owner),
            eval,
            settings,
            live_occurrences: DEFAULT_LIVE_OCCURRENCES,
            finite_window_probe: None,
            stop_at_step: false,
            dispatch_count: 0,
        }
    }

    /// Create a route root using the caller's bounds and existing
    /// builder-storage ledger.
    ///
    /// Builder operations, pending-frame accounting, and the route's storage
    /// owner all clone the same `StorageBudget`, so every charge contributes
    /// to the one caller-owned ledger. No storage budget is created here.
    #[must_use]
    pub fn route_root_with_owner(
        bounds: &'b Bounds,
        storage: filament_exact::StorageBudget,
    ) -> Self {
        let eval = Exec::new_with_storage(bounds, &NO_ORIGINS, storage.clone());
        let owner = StorageOwner::new(storage, ROUTE_STORAGE_SETTINGS.builder);
        Self {
            route: RouteExec::route_root(bounds, owner),
            eval,
            settings: ROUTE_STORAGE_SETTINGS,
            live_occurrences: DEFAULT_LIVE_OCCURRENCES,
            finite_window_probe: None,
            stop_at_step: false,
            dispatch_count: 0,
        }
    }

    /// Run `body` over a context that borrows the evaluator's `exec` of an
    /// enclosing session instead of creating a root: the counter, frame stack
    /// and budgets stay the session's, so a nested evaluation shares them. The
    /// route-level remainder is empty for the duration (no search counters
    /// cross a session boundary). `exec` is restored when `body` returns.
    pub fn lend<R>(
        exec: &mut Exec<'b>,
        settings: StorageSettings,
        live_occurrences: u64,
        body: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let bounds = exec.bounds();
        let placeholder = Exec::new(bounds, &NO_ORIGINS, StorageLimits::default());
        let eval = std::mem::replace(exec, placeholder);
        let owner = StorageOwner::new(eval.builder().clone(), settings.builder);
        let mut ctx = Self {
            route: RouteExec::route_root(bounds, owner),
            eval,
            settings,
            live_occurrences,
            finite_window_probe: None,
            stop_at_step: true,
            dispatch_count: 0,
        };
        let result = body(&mut ctx);
        *exec = ctx.eval;
        result
    }

    /// The resolved bound for independent sessions started by this route.
    #[must_use]
    pub const fn live_occurrences(&self) -> u64 {
        self.live_occurrences
    }

    /// Retain an optional scratch projection from one ordinary finite-window evaluation.
    #[must_use]
    pub fn with_finite_window_probe(
        mut self,
        capture: Option<&'b std::cell::Cell<Option<crate::temporal::FiniteWindowProbe>>>,
    ) -> Self {
        self.finite_window_probe = capture;
        self
    }

    pub(crate) fn finite_window_probe(
        &self,
    ) -> Option<&std::cell::Cell<Option<crate::temporal::FiniteWindowProbe>>> {
        self.finite_window_probe
    }

    /// Session limits for an independent entry started under this context.
    #[must_use]
    pub const fn session_limits(&self) -> filament_eval::SessionLimits {
        filament_eval::SessionLimits {
            live_occurrences: self.live_occurrences,
            held: 0,
            held_frames: 0,
        }
    }

    /// Configure an evaluation route without replacing its storage or cancellation owner.
    #[must_use]
    #[implements("FR-255-AC-81")]
    pub fn with_live_occurrences(mut self, bound: u64) -> Self {
        self.live_occurrences = bound;
        self
    }

    /// Run one operation under a resolved session ceiling, restoring the caller's ceiling on return.
    #[implements("FR-255-AC-81")]
    pub fn under_live_occurrences<T>(&mut self, bound: u64, run: impl FnOnce(&mut Self) -> T) -> T {
        let previous = core::mem::replace(&mut self.live_occurrences, bound);
        let result = run(self);
        self.live_occurrences = previous;
        result
    }

    /// The evaluator's own context, for entries that take it directly.
    pub fn exec_mut(&mut self) -> &mut Exec<'b> {
        &mut self.eval
    }

    /// The exact evaluator execution owner shared by this route context.
    #[must_use]
    pub const fn execution(&self) -> &Exec<'b> {
        &self.eval
    }

    /// Stop before the dispatch `stop_at` names, as a cancellation observed
    /// there would.
    #[must_use]
    pub fn stopping_at(mut self, stop_at: StopAtStep) -> Self {
        self.eval = self.eval.stopping_at(stop_at);
        self.stop_at_step = true;
        self
    }

    /// Whether route dispatches are subject to an injected stop-at-step.
    pub(crate) const fn has_stop_at_step(&self) -> bool {
        self.stop_at_step
    }

    /// The count of successful evaluator dispatches through this context.
    pub(crate) const fn dispatch_count(&self) -> u64 {
        self.dispatch_count
    }

    /// Replay route-owned evaluator charges from a retained expansion.
    pub(crate) fn replay_dispatches(&mut self, count: u64) -> Result<(), Stop> {
        for _ in 0..count {
            self.begin_dispatch()?;
        }
        Ok(())
    }

    /// The immutable value limits and cancellation handle.
    #[must_use]
    pub const fn bounds(&self) -> &'b Bounds {
        self.eval.bounds()
    }

    /// The budget kernel operations reserve construction storage from.
    #[must_use]
    pub const fn builder(&self) -> &StorageBudget {
        self.eval.builder()
    }

    /// The budget of suspended frames, pending operands and loss lists.
    #[must_use]
    pub const fn pending(&self) -> &StorageBudget {
        self.eval.pending()
    }

    /// The route-level remainder: search counters, position and storage owner.
    #[must_use]
    pub const fn route(&self) -> &RouteExec<'b> {
        &self.route
    }

    /// Record the route's own search position for any later stop.
    pub fn set_position(&self, position: RoutePosition) {
        self.route.set_position(position);
    }

    /// Begin the next evaluator dispatch and return its number, counted from 1.
    /// The stop-at-step request and the cancellation poll are observed here,
    /// before any effect of the dispatch.
    ///
    /// # Errors
    ///
    /// Returns the cancellation stop observed at this dispatch.
    pub fn begin_dispatch(&mut self) -> Result<u64, Stop> {
        let dispatch = self.eval.begin_dispatch()?;
        self.dispatch_count = self.dispatch_count.saturating_add(1);
        Ok(dispatch)
    }

    /// Open a call frame, as the evaluator enters a function body.
    pub fn push_frame(&mut self, record: FrameRecord) {
        self.eval.push_frame(record);
    }

    /// Close the innermost call frame.
    pub fn pop_frame(&mut self) {
        self.eval.pop_frame();
    }

    /// The number of open call frames.
    #[must_use]
    pub fn frame_height(&self) -> usize {
        self.eval.frame_height()
    }

    /// The evaluator's record of a stop arising now, located at `location`.
    #[must_use]
    pub fn stop_record(&self, stop: Option<&Stop>, location: Option<Location>) -> EvalStopRecord {
        self.eval.stop_record(stop, location)
    }

    /// Adopt a record an expansion built below this context, naming this
    /// route's storage setting and position.
    #[must_use]
    pub fn adopt_record(&self, record: StopRecord) -> Box<StopRecord> {
        let pending = record.setting == Some("storage.session_bytes");
        let mut record = self.route.adopt_record(record);
        if pending {
            record.setting = Some(self.settings.pending);
        }
        record
    }

    /// Poll cancellation where no dispatch is taken: tail calls and cache hits.
    ///
    /// # Errors
    ///
    /// Returns the portable `cancelled` or `deadline` record.
    pub fn poll(&self) -> Result<(), Box<StopRecord>> {
        self.route.poll()
    }

    /// The portable record of a kernel `stop` that arose at the evaluator
    /// record `at`: the cause, setting, bound and needed from the stop, the
    /// location, call stack (outermost first) and diagnostic step count from
    /// `at`, and the route position.
    ///
    /// # Errors
    ///
    /// Returns [`NotAStop`] for a semantic refusal or a physical allocation or
    /// capacity failure, which have their own outcomes.
    pub fn portable_stop(
        &self,
        stop: Stop,
        at: Option<&EvalStopRecord>,
    ) -> Result<Box<StopRecord>, NotAStop> {
        let pending = matches!(
            &stop,
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Pending,
                ..
            })
        );
        let mut record = self.route.stop_record(stop)?;
        if pending {
            record.setting = Some(self.settings.pending);
        }
        if let Some(at) = at {
            record.location.clone_from(&at.location);
            // Names are rendered under the same limits but a live handle: a
            // cancelled stop must still say where it was.
            let rendering = Bounds::new(*self.bounds().limits(), Cancel::new());
            record.call_stack = call_stack(&at.frames, &rendering, self.builder());
            record.steps = Some(at.steps);
        }
        Ok(record)
    }

    /// The portable record of a non-completed `evaluation` that stopped on a
    /// value, storage or live-frame bound or on an interruption, with the
    /// evaluator's own record of where it stopped. `None` for a completed
    /// evaluation, a family-owned result, or a semantic or physical refusal,
    /// which have their own outcomes.
    #[must_use]
    pub fn portable_stop_of(&self, evaluation: &Evaluation) -> Option<Box<StopRecord>> {
        let FamilyOutcome::Evaluated(Outcome::Stopped(stop)) = &evaluation.outcome else {
            return None;
        };
        self.portable_stop(stop.clone(), evaluation.stop.as_deref())
            .ok()
    }
}

/// The call stack of a stop, outermost first, from the evaluator's frames,
/// which list the innermost first.
fn call_stack(frames: &[FrameRecord], bounds: &Bounds, storage: &StorageBudget) -> Vec<CallFrame> {
    frames
        .iter()
        .rev()
        .map(|frame| CallFrame {
            callee: frame.callee.as_ref().map_or_else(
                || String::from(EXPRESSION_FRAME),
                |callee| {
                    callee.to_identity_text(bounds, storage).map_or_else(
                        |_| String::from(UNRENDERED_FRAME),
                        |text| text.as_str().to_owned(),
                    )
                },
            ),
            location: frame.site.clone(),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::num::NonZeroU64;

    use filament_exact::{Cancel, CancelCause, Stop, ValueLimits};
    use fsl_foundation::stop_record::StopCause;
    use ix_trace_rs::trace;

    const SETTINGS: StorageSettings = StorageSettings {
        builder: "storage.builder_bytes",
        pending: "storage.session_bytes",
    };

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

    fn limits() -> StorageLimits {
        StorageLimits {
            pending_bytes: 1024,
            builder_bytes: 1024,
        }
    }

    /// Run `dispatches` dispatches under `frames` open frames and return the
    /// portable record of the stop the last one reports.
    fn stop_after(
        ctx: &mut EvalContext<'_>,
        frames: usize,
        dispatches: u64,
    ) -> Option<Box<StopRecord>> {
        for _ in 0..frames {
            ctx.push_frame(FrameRecord {
                callee: None,
                site: None,
            });
        }
        for _ in 0..dispatches {
            if let Err(stop) = ctx.begin_dispatch() {
                let at = ctx.stop_record(None, None);
                return Some(ctx.portable_stop(stop, Some(&at)).expect("a stop"));
            }
        }
        None
    }

    #[test]
    #[trace("FR-286-AC-5")]
    fn a_stop_under_a_tripped_handle_still_names_its_callees() {
        let cancel = Cancel::new();
        let bounds = bounds(cancel.clone());
        let mut ctx = EvalContext::route_root(&bounds, limits(), SETTINGS);
        ctx.push_frame(FrameRecord {
            callee: Some(fsl_replay_base::test_support::fixture_node(1)),
            site: None,
        });
        ctx.begin_dispatch().expect("the evaluation is under way");
        cancel.cancel(CancelCause::Requested);
        let stop = ctx.begin_dispatch().expect_err("the handle is cancelled");
        let at = ctx.stop_record(None, None);
        let record = ctx.portable_stop(stop, Some(&at)).expect("a stop");
        assert_eq!(record.cause, StopCause::Cancelled);
        assert_eq!(record.call_stack.len(), 1);
        assert_ne!(record.call_stack[0].callee, UNRENDERED_FRAME);
        assert_ne!(record.call_stack[0].callee, EXPRESSION_FRAME);
    }

    #[test]
    #[trace("FR-286-AC-5", "FR-620-AC-6")]
    fn a_deadline_stop_reports_its_call_stack_and_steps_and_replays_at_its_step() {
        let cancel = Cancel::new();
        let bounds = bounds(cancel.clone());
        let mut live = EvalContext::route_root(&bounds, limits(), SETTINGS);
        assert!(stop_after(&mut live, 2, 4).is_none());
        cancel.cancel(CancelCause::Deadline);
        let recorded = stop_after(&mut live, 0, 1).expect("deadline stop");
        assert_eq!(recorded.cause, StopCause::Deadline);
        assert_eq!(recorded.call_stack.len(), 2);
        assert_eq!(recorded.call_stack[0].callee, EXPRESSION_FRAME);
        assert_eq!(recorded.steps, Some(5));

        let fresh = Bounds::new(*bounds.limits(), Cancel::new());
        let step = NonZeroU64::new(recorded.steps.expect("steps")).expect("numbered from 1");
        let mut replay =
            EvalContext::route_root(&fresh, limits(), SETTINGS).stopping_at(StopAtStep {
                step,
                cause: CancelCause::Deadline,
            });
        let reproduced = stop_after(&mut replay, 2, 5).expect("reproduced");
        assert_eq!(reproduced, recorded);
        assert_eq!(reproduced.steps, recorded.steps);
    }

    #[test]
    #[trace("FR-286-AC-5")]
    fn a_pending_storage_stop_names_the_pending_setting() {
        let bounds = bounds(Cancel::new());
        let ctx = EvalContext::route_root(&bounds, limits(), SETTINGS);
        let stop = ctx.pending().reserve(2048).expect_err("over the bound");
        let record = ctx.portable_stop(stop, None).expect("a stop");
        assert_eq!(record.cause, StopCause::StorageLimit);
        assert_eq!(record.setting, Some(SETTINGS.pending));
        let stop = ctx.builder().reserve(2048).expect_err("over the bound");
        let record = ctx.portable_stop(stop, None).expect("a stop");
        assert_eq!(record.setting, Some(SETTINGS.builder));
        assert_eq!(ctx.pending().bound(), 1024);
    }

    #[test]
    #[trace("FR-255-AC-8")]
    fn a_caller_storage_budget_is_shared_by_builder_pending_and_route_owners() {
        let bounds = bounds(Cancel::new());
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 100);
        let ctx = EvalContext::route_root_with_owner(&bounds, storage.clone());

        let builder = ctx.builder().reserve(40).expect("builder reserves");
        let pending = ctx
            .pending()
            .reserve(40)
            .expect("pending shares the ledger");
        let route_stop = ctx
            .route()
            .storage()
            .budget()
            .reserve(21)
            .expect_err("route storage shares the same ledger");

        assert!(matches!(route_stop, Stop::Physical(_)));
        assert_eq!(storage.live(), 80);
        drop((builder, pending));
        assert_eq!(storage.live(), 0);
    }

    #[test]
    #[trace("FR-286-AC-5")]
    fn an_evaluation_that_stopped_converts_and_a_completed_one_does_not() {
        let bounds = bounds(Cancel::new());
        let mut ctx =
            EvalContext::route_root(&bounds, limits(), SETTINGS).stopping_at(StopAtStep {
                step: NonZeroU64::new(2).expect("nonzero"),
                cause: CancelCause::Requested,
            });
        ctx.push_frame(FrameRecord {
            callee: None,
            site: None,
        });
        ctx.begin_dispatch().expect("first dispatch");
        let stop = ctx
            .begin_dispatch()
            .expect_err("stop at the second dispatch");
        let evaluation = |outcome| Evaluation {
            outcome,
            location: None,
            losses: Vec::new(),
            stop: None,
            peak_live_occurrences: 0,
        };
        let mut stopped = evaluation(FamilyOutcome::Evaluated(Outcome::Stopped(stop)));
        stopped.stop = Some(Box::new(ctx.stop_record(None, None)));
        let record = ctx
            .portable_stop_of(&stopped)
            .expect("a stopped evaluation");
        assert_eq!(record.cause, StopCause::Cancelled);
        assert_eq!(record.steps, Some(2));
        assert_eq!(record.call_stack.len(), 1);
        let completed = evaluation(FamilyOutcome::Evaluated(Outcome::Completed(
            filament_exact::Value::Boolean(true),
        )));
        assert!(ctx.portable_stop_of(&completed).is_none());
    }
}
