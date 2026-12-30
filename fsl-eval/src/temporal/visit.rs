// SPDX-License-Identifier: AGPL-3.0-or-later
//! Temporal visit boundaries keep the evaluator's diagnostic dispatch count
//! and check cancellation without imposing per-operation accounting.

use filament_exact::{PhysicalStop, Stop};
use fsl_foundation::stop_record::StopRecord;

use crate::context::EvalContext;

/// Record a diagnostic visit and check cancellation at this loop boundary.
///
/// # Errors
///
/// The portable stop record of the cancellation or deadline observed here.
pub(crate) fn visit(ctx: &mut EvalContext<'_>) -> Result<(), Box<StopRecord>> {
    let dispatch = ctx.begin_dispatch().expect("diagnostic dispatch count");
    if dispatch % 256 == 0 {
        ctx.bounds()
            .poll()
            .map_err(|stop| interruption(ctx, stop))?;
    }
    Ok(())
}

/// Poll cancellation where no dispatch is taken.
///
/// # Errors
///
/// The portable `cancelled` or `deadline` record.
pub(crate) fn poll(ctx: &EvalContext<'_>) -> Result<(), Box<StopRecord>> {
    ctx.poll()
}

/// The portable record of the interruption a boundary poll reported.
fn interruption(ctx: &EvalContext<'_>, stop: Stop) -> Box<StopRecord> {
    let at = ctx.stop_record(None, None);
    ctx.portable_stop(stop, Some(&at))
        .expect("a boundary poll reports only a cancellation, which is a portable stop")
}

/// The portable record of a kernel `stop` that arose at this point of the
/// evaluation.
///
/// # Errors
///
/// The `stop` itself, unchanged, when it is a semantic refusal or a physical
/// allocation or capacity failure, which have their own outcomes.
pub(crate) fn portable(ctx: &EvalContext<'_>, stop: Stop) -> Result<Box<StopRecord>, Stop> {
    let at = ctx.stop_record(None, None);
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
