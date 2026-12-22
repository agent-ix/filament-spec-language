// SPDX-License-Identifier: AGPL-3.0-or-later
//! One temporal visit is one dispatch of the evaluation's step counter.
//!
//! The temporal loop shares the evaluator's single counter, frame stack and
//! cancellation poll through the [`EvalContext`] it is handed: a visit of an
//! operator node at a position, an atom read, and a position scan each begin
//! one dispatch. No visit is priced and none is refused for the work it has
//! done; the only stops a visit reports are a cancellation, a deadline and the
//! reproduce-at-step request, each of them an interruption and never a verdict.

use filament_exact::{PhysicalStop, Stop};
use fsl_foundation::stop_record::StopRecord;

use crate::context::EvalContext;

/// Begin the next dispatch of the shared step counter.
///
/// # Errors
///
/// The portable stop record of the cancellation, deadline or stop-at-step
/// request observed at this dispatch, located where the counter stands.
pub(crate) fn visit(ctx: &mut EvalContext<'_>) -> Result<(), Box<StopRecord>> {
    match ctx.begin_dispatch() {
        Ok(_) => Ok(()),
        Err(stop) => Err(interruption(ctx, stop)),
    }
}

/// Poll cancellation where no dispatch is taken.
///
/// # Errors
///
/// The portable `cancelled` or `deadline` record.
pub(crate) fn poll(ctx: &EvalContext<'_>) -> Result<(), Box<StopRecord>> {
    ctx.poll()
}

/// The portable record of the interruption a dispatch reported.
fn interruption(ctx: &EvalContext<'_>, stop: Stop) -> Box<StopRecord> {
    let at = ctx
        .stop_record(stop.clone(), None)
        .expect("a dispatch reports a portable stop");
    ctx.portable_stop(stop, Some(&at))
        .expect("a dispatch reports only a cancellation, which is a portable stop")
}

/// The portable record of a kernel `stop` that arose at this point of the
/// evaluation.
///
/// # Errors
///
/// The `stop` itself, unchanged, when it is a semantic refusal or a physical
/// allocation or capacity failure, which have their own outcomes.
pub(crate) fn portable(ctx: &EvalContext<'_>, stop: Stop) -> Result<Box<StopRecord>, Stop> {
    let at = ctx
        .stop_record(stop.clone(), None)
        .ok_or_else(|| stop.clone())?;
    ctx.portable_stop(stop, Some(&at))
        .map_err(|rejected| rejected.0)
}

/// What a kernel stop is to the temporal evaluator.
pub(crate) enum Kernel {
    /// A value, storage or live-frame bound or an interruption: the portable
    /// stop record.
    Record(Box<StopRecord>),
    /// The allocator refused, or the size is not representable: the requested
    /// bytes, as far as they are known.
    Allocation(usize),
    /// A semantic refusal of the operation itself: on operands the evaluator
    /// admitted, a broken invariant, which every reader reports as a fault.
    Refused,
}

/// Read a kernel `stop` that arose at this point of the evaluation.
pub(crate) fn kernel(ctx: &EvalContext<'_>, stop: Stop) -> Kernel {
    match portable(ctx, stop) {
        Ok(record) => Kernel::Record(record),
        Err(Stop::Physical(PhysicalStop::Allocation { requested_bytes })) => {
            Kernel::Allocation(requested_bytes)
        }
        Err(Stop::Physical(PhysicalStop::Capacity { .. })) => Kernel::Allocation(usize::MAX),
        Err(_) => Kernel::Refused,
    }
}

/// The refusal a kernel `stop` that arose while building a trace is: a stop
/// at a bound or an interruption is its portable record, a refused
/// allocation its encoding refusal.
pub(crate) fn refusal(ctx: &EvalContext<'_>, stop: Stop) -> super::TemporalRefusal {
    match kernel(ctx, stop) {
        Kernel::Record(record) => super::TemporalRefusal::Stopped(record),
        Kernel::Allocation(requested) => super::TemporalRefusal::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        ),
        Kernel::Refused => super::TemporalRefusal::Fault(super::plan::fault(
            "kernel-operation-refused-an-admitted-operand",
        )),
    }
}
