// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact tick-word preparation under the bounds and storage of one execution
//! context: the unrolled stamps of a timed lasso and the table of node
//! values. Each derived table reserves the bytes it holds from the context's
//! pending owner for as long as it lives, and each repeated stamp is one
//! dispatch of the context's step counter.

use filament_checked::model::temporal::{CheckedFormula, CheckedInterval, FormulaNode};
use filament_exact::{PhysicalStop, Rational, Stop as KernelStop, StorageLease};
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;

use super::{Stop, TemporalRefusal, TimedLoop, TimedTrace, Tri};
use crate::context::EvalContext;
use crate::temporal::numbers::Numbers;
use crate::temporal::visit::{self, Kernel};

fn too_long() -> Stop {
    Stop::Refused(TemporalRefusal::TraceTooLong)
}

/// The stop a kernel `stop` that arose here is.
pub(super) fn kernel(ctx: &EvalContext<'_>, stop: KernelStop) -> Stop {
    match visit::kernel(ctx, stop) {
        Kernel::Record(record) => Stop::Incomplete(record),
        Kernel::Allocation(requested) => {
            Stop::Refused(TemporalRefusal::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        }
        Kernel::Refused => Stop::Refused(TemporalRefusal::Fault(crate::temporal::plan::fault(
            "kernel-operation-refused-an-admitted-operand",
        ))),
    }
}

/// Reserve the bytes of `count` values of `T` from the pending owner.
fn reserve<T>(ctx: &EvalContext<'_>, count: usize) -> Result<StorageLease, Stop> {
    let bytes = count
        .checked_mul(std::mem::size_of::<T>())
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or_else(|| {
            kernel(
                ctx,
                KernelStop::Physical(PhysicalStop::Allocation {
                    requested_bytes: usize::MAX,
                }),
            )
        })?;
    ctx.pending()
        .reserve(bytes)
        .map_err(|stop| kernel(ctx, stop))
}

/// A vector of `capacity` slots whose bytes are reserved before it is
/// allocated.
fn buffer<T>(capacity: usize, ctx: &EvalContext<'_>) -> Result<(Vec<T>, StorageLease), Stop> {
    let lease = reserve::<T>(ctx, capacity)?;
    let mut result = Vec::new();
    result.try_reserve_exact(capacity).map_err(|_| {
        kernel(
            ctx,
            KernelStop::Physical(PhysicalStop::Allocation {
                requested_bytes: capacity.saturating_mul(std::mem::size_of::<T>()),
            }),
        )
    })?;
    Ok((result, lease))
}

/// The number of whole delays in `ratio`.
fn periods(ratio: &Rational, numbers: &Numbers<'_>, ctx: &EvalContext<'_>) -> Result<u64, Stop> {
    numbers
        .floor(ratio)
        .map_err(|stop| kernel(ctx, stop))?
        .to_u64()
        .ok_or_else(too_long)
}

/// The stamps of an unrolled lasso, with the reservation of their storage.
pub(super) struct Unrolled {
    pub(super) stamps: Vec<Rational>,
    _lease: StorageLease,
}

fn stamps(
    trace: &TimedTrace,
    looping: &TimedLoop,
    copies: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<Unrolled, Stop> {
    let repeats = &trace.stamps[looping.start..];
    let count = copies
        .checked_mul(repeats.len())
        .and_then(|extra| trace.stamps.len().checked_add(extra))
        .ok_or_else(too_long)?;
    let (mut result, lease) = buffer::<Rational>(count, ctx)?;
    for stamp in &trace.stamps {
        let copy = Numbers::of(ctx)
            .copy(stamp)
            .map_err(|stop| kernel(ctx, stop))?;
        result.push(copy);
    }
    let mut shift = Numbers::of(ctx).zero().map_err(|stop| kernel(ctx, stop))?;
    for _ in 0..copies {
        shift = Numbers::of(ctx)
            .add(&shift, &looping.delay)
            .map_err(|stop| kernel(ctx, stop))?;
        for stamp in repeats {
            visit::visit(ctx)?;
            let shifted = Numbers::of(ctx)
                .add(stamp, &shift)
                .map_err(|stop| kernel(ctx, stop))?;
            result.push(shifted);
        }
    }
    Ok(Unrolled {
        stamps: result,
        _lease: lease,
    })
}

/// How many times a lasso's loop is repeated for every node's value to be
/// the same on every later repetition: `floor(sum of finite upper bounds /
/// delay) + #temporal nodes + 3` (ADR-026 CT-3).
fn repeat_count(
    looping: &TimedLoop,
    formula: &CheckedFormula,
    ctx: &mut EvalContext<'_>,
) -> Result<usize, Stop> {
    let mut reach = Numbers::of(ctx).zero().map_err(|stop| kernel(ctx, stop))?;
    let mut temporal = 0_usize;
    for node in formula.nodes() {
        visit::visit(ctx)?;
        if let FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } = node {
            temporal += 1;
            if let Some(CheckedInterval::Timed(interval)) = interval {
                let bound = interval.upper().unwrap_or(interval.lower());
                reach = Numbers::of(ctx)
                    .add(&reach, bound)
                    .map_err(|stop| kernel(ctx, stop))?;
            }
        }
    }
    let numbers = Numbers::of(ctx);
    let ratio = numbers
        .div(&reach, &looping.delay)
        .map_err(|stop| kernel(ctx, stop))?
        .ok_or_else(too_long)?;
    usize::try_from(periods(&ratio, &numbers, ctx)?)
        .map_err(|_| too_long())?
        .checked_add(temporal)
        .and_then(|copies| copies.checked_add(3))
        .ok_or_else(too_long)
}

/// The number of positions of `trace`'s lasso once unrolled.
pub(super) fn position_count(
    trace: &TimedTrace,
    looping: &TimedLoop,
    formula: &CheckedFormula,
    ctx: &mut EvalContext<'_>,
) -> Result<usize, Stop> {
    let copies = repeat_count(looping, formula, ctx)?;
    let represented = trace.stamps.len();
    copies
        .checked_mul(represented - looping.start)
        .and_then(|extra| represented.checked_add(extra))
        .ok_or_else(too_long)
}

/// The stamps of `trace`'s lasso with its loop repeated until every node's
/// value is the same on every later repetition (ADR-026 CT-3), each
/// repetition adding the loop's total delay to the stamps of its positions.
///
/// Why that suffices: a future node reads its operands at later positions
/// and is periodic wherever they are, so it moves the point from which a
/// value repeats by no repetition. A past node with window upper bound `b`
/// reads back at most `b` ms, that is `ceil(b / D)` repetitions, and one
/// more for the repetition it sits in, so it moves the point from which its
/// value repeats by at most `ceil(b / D) + 1` repetitions past its operands'.
/// Along any nesting chain these add to at most `sum(b) / D + #temporal`
/// plus one for the prefix, which `floor(..) + #temporal + 3` covers with
/// two to spare, so every node, the root included, repeats in the last copy.
#[implements("FR-1011-AC-2", "FR-1012-AC-23")]
pub(super) fn unroll(
    trace: &TimedTrace,
    looping: &TimedLoop,
    formula: &CheckedFormula,
    ctx: &mut EvalContext<'_>,
) -> Result<Unrolled, Stop> {
    let copies = repeat_count(looping, formula, ctx)?;
    stamps(trace, looping, copies, ctx)
}

/// The value of each formula node at each position, with the reservation of
/// its storage.
pub(super) struct Table {
    pub(super) rows: Vec<Vec<Tri>>,
    _leases: (StorageLease, StorageLease),
}

/// The reservation of the storage of the table [`table`] builds, for a carried
/// evaluation that keeps its rows between calls: a call is charged for the
/// whole table it reads from, as a call over the whole trace is.
pub(super) fn reserve_table(
    nodes: usize,
    positions: usize,
    ctx: &EvalContext<'_>,
) -> Result<(StorageLease, StorageLease), Stop> {
    let rows = reserve::<Vec<Tri>>(ctx, nodes)?;
    let cells = nodes.checked_mul(positions).ok_or_else(too_long)?;
    Ok((rows, reserve::<Tri>(ctx, cells)?))
}

/// The value table of `nodes` formula nodes over `positions` positions, every
/// value unknown.
pub(super) fn table(
    nodes: usize,
    positions: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<Table, Stop> {
    let (mut rows, rows_lease) = buffer::<Vec<Tri>>(nodes, ctx)?;
    let cells = nodes.checked_mul(positions).ok_or_else(too_long)?;
    let lease = reserve::<Tri>(ctx, cells)?;
    for _ in 0..nodes {
        visit::visit(ctx)?;
        let mut row = Vec::new();
        row.try_reserve_exact(positions).map_err(|_| {
            kernel(
                ctx,
                KernelStop::Physical(PhysicalStop::Allocation {
                    requested_bytes: positions,
                }),
            )
        })?;
        row.resize(positions, Tri::Unknown);
        rows.push(row);
    }
    Ok(Table {
        rows,
        _leases: (rows_lease, lease),
    })
}
