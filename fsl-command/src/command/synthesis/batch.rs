// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered batch proposals for an admitted scalar synthesis predicate.

use filament_exact::{Bounds, Cancel, Value};
use fsl_eval::context::EvalContext;
use fsl_eval::execution::PrepareLimits;
use fsl_jit::PreparedFiniteSynthesis;
use fsl_package::CheckedPackage;
use ix_trace_rs::implements;

use super::SearchLimits;

const BATCH_ROWS: usize = 512;
const CPU_WORKERS: usize = 4;
// The prepared entry admits at most 32 straight-line scalar nodes. Native
// candidate evaluation may need one root frame, pending scalar operands and
// small exact integer construction buffers. Leave headroom on each of the
// actual owners before a proposal bypasses that evaluation.
const NATIVE_HEADROOM: u64 = 64 * 1024;

/// Explicit finite-synthesis backend selected by a Rust caller.
#[derive(Clone, Copy, Debug)]
pub enum FiniteSynthesisBackend {
    /// Compile the admitted checked predicate and evaluate proposal batches on CPU.
    CompiledCpu,
    /// Exercise the batch contract without changing the request format.
    #[cfg(feature = "test-support")]
    Test(FiniteSynthesisFault),
}

/// Deliberate perturbations of a complete compiled CPU batch.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug)]
pub enum FiniteSynthesisFault {
    /// Deliver the complete result in reverse order.
    Reverse,
    /// Omit one required result.
    MissingRow,
    /// Report an in-domain value as satisfying even when it does not.
    FalsePositive(i64),
}

/// Work of the compiled provider on the current test thread.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Default)]
pub struct FiniteSynthesisWork {
    /// Shared lowering and machine-code preparation wall time.
    pub preparation: std::time::Duration,
    /// Dispatch, join and batch result admission wall time.
    pub batches: std::time::Duration,
    /// Complete admitted Boolean replies, including any speculative suffix.
    pub rows: usize,
}

#[cfg(feature = "test-support")]
thread_local! {
    static WORK: std::cell::Cell<FiniteSynthesisWork> =
        std::cell::Cell::new(FiniteSynthesisWork::default());
}

/// Read and reset the current thread's compiled synthesis work.
#[cfg(feature = "test-support")]
pub fn take_finite_synthesis_work() -> FiniteSynthesisWork {
    WORK.take()
}

#[cfg(feature = "test-support")]
fn observe(change: impl FnOnce(&mut FiniteSynthesisWork)) {
    let mut work = WORK.get();
    change(&mut work);
    WORK.set(work);
}

#[derive(Clone, Copy, Debug)]
struct Row {
    ordinal: usize,
    holds: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BatchFailure {
    Incomplete,
    InvalidOrdinal,
    Duplicate,
}

/// Proposals are cached only for one validated window. The ordinary
/// enumerator still copies and advances exact Integers and commits each row.
pub(super) struct CandidateBatch<'p> {
    predicate: PreparedFiniteSynthesis<'p>,
    backend: FiniteSynthesisBackend,
    high: i64,
    start: i64,
    complete: Vec<bool>,
    declined: bool,
}

impl<'p> CandidateBatch<'p> {
    pub(super) fn prepare(
        backend: FiniteSynthesisBackend,
        package: &'p CheckedPackage,
        declaration: &str,
        limits: &SearchLimits,
        ctx: &EvalContext<'_>,
    ) -> Option<Self> {
        if limits.stop_before(0, 0).is_some() || !admitted_context(ctx) {
            return None;
        }
        #[cfg(feature = "test-support")]
        let started = std::time::Instant::now();
        let predicate = PreparedFiniteSynthesis::prepare(
            package,
            declaration,
            &PrepareLimits::DEFAULT,
            ctx.bounds().cancel(),
        )
        .ok()??;
        #[cfg(feature = "test-support")]
        observe(|work| work.preparation += started.elapsed());
        let upper = *predicate.domain().end();
        let low = *predicate.domain().start();
        let allowance = limits
            .max_candidates
            .unwrap_or(super::DEFAULT_MAX_CANDIDATES)
            .min(limits.max_steps.unwrap_or(super::DEFAULT_MAX_WORK));
        let high = (i128::from(low) + i128::from(allowance) - 1).min(i128::from(upper));
        Some(Self {
            predicate,
            backend,
            high: i64::try_from(high).ok()?,
            start: low,
            complete: Vec::new(),
            declined: false,
        })
    }

    #[implements("FR-1082-AC-1", "FR-1082-AC-2")]
    pub(super) fn propose(&mut self, candidate: &Value, ctx: &EvalContext<'_>) -> Option<bool> {
        // Cancellation is settled by the same owner at the current native
        // candidate, including if it arrived during speculative work.
        if self.declined || !admitted_context(ctx) || ctx.bounds().cancel().cause().is_some() {
            return None;
        }
        let Value::Integer(candidate) = candidate else {
            return None;
        };
        let candidate = self.predicate.candidate_word(candidate)?;
        if let Some(holds) = self.slot(candidate) {
            return Some(holds);
        }
        if candidate < *self.predicate.domain().start() || candidate > self.high {
            return None;
        }
        let width = (i128::from(self.high) - i128::from(candidate) + 1).min(BATCH_ROWS as i128);
        let width = usize::try_from(width).ok()?;
        #[cfg(feature = "test-support")]
        let started = std::time::Instant::now();
        let rows = evaluate_window(&self.predicate, candidate, width, ctx.bounds());
        let rows = match self.backend {
            FiniteSynthesisBackend::CompiledCpu => rows,
            #[cfg(feature = "test-support")]
            FiniteSynthesisBackend::Test(fault) => rows.map(|mut rows| {
                disturb(&mut rows, candidate, fault);
                rows
            }),
        };
        if ctx.bounds().cancel().cause().is_some() {
            return None;
        }
        match rows.and_then(|rows| validate(rows, width)) {
            Ok(complete) => {
                #[cfg(feature = "test-support")]
                observe(|work| {
                    work.batches += started.elapsed();
                    work.rows += complete.len();
                });
                self.start = candidate;
                self.complete = complete;
                self.slot(candidate)
            }
            Err(_) => {
                self.declined = true;
                self.complete.clear();
                None
            }
        }
    }

    fn slot(&self, candidate: i64) -> Option<bool> {
        let offset = usize::try_from(i128::from(candidate) - i128::from(self.start)).ok()?;
        self.complete.get(offset).copied()
    }
}

fn admitted_context(ctx: &EvalContext<'_>) -> bool {
    let spare = |budget: &filament_exact::StorageBudget| {
        budget.bound().saturating_sub(budget.live()) >= NATIVE_HEADROOM
    };
    *ctx.bounds().limits() == fsl_replay_base::limits::default_value_limits()
        && ctx.live_occurrences() >= 128
        && spare(ctx.pending())
        && spare(ctx.builder())
}

fn evaluate_window(
    predicate: &PreparedFiniteSynthesis<'_>,
    first: i64,
    count: usize,
    bounds: &Bounds,
) -> Result<Vec<Row>, BatchFailure> {
    let cancel = bounds.cancel();
    let values = *bounds.limits();
    // Worker-local scratch serves speculative rows. Only the host polls
    // the caller-owned token or changes the request's evaluator context.
    let evaluate = |range: std::ops::Range<usize>| {
        let bounds = Bounds::new(values, Cancel::new());
        let mut ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        range
            .map(|ordinal| {
                if cancel.cause().is_some() {
                    return Err(BatchFailure::Incomplete);
                }
                let offset = i64::try_from(ordinal).map_err(|_| BatchFailure::InvalidOrdinal)?;
                let candidate = first
                    .checked_add(offset)
                    .ok_or(BatchFailure::InvalidOrdinal)?;
                let holds = predicate
                    .propose(candidate, &mut ctx)
                    .ok_or(BatchFailure::Incomplete)?;
                Ok(Row { ordinal, holds })
            })
            .collect::<Result<Vec<_>, _>>()
    };
    if count < CPU_WORKERS * 16 {
        return evaluate(0..count);
    }
    std::thread::scope(|scope| {
        let width = count.div_ceil(CPU_WORKERS);
        let mut jobs = Vec::with_capacity(CPU_WORKERS);
        for start in (width..count).step_by(width) {
            let end = (start + width).min(count);
            let evaluate = &evaluate;
            let worker = std::thread::Builder::new()
                .spawn_scoped(scope, move || evaluate(start..end))
                .map_err(|_| BatchFailure::Incomplete)?;
            jobs.push(worker);
        }
        let mut rows = evaluate(0..width);
        for job in jobs {
            let completed = job
                .join()
                .map_err(|_| BatchFailure::Incomplete)
                .and_then(|rows| rows);
            rows = rows.and_then(|mut rows| {
                rows.append(&mut completed?);
                Ok(rows)
            });
        }
        rows
    })
}

fn validate(rows: Vec<Row>, count: usize) -> Result<Vec<bool>, BatchFailure> {
    if rows.len() != count {
        return Err(BatchFailure::Incomplete);
    }
    let mut ordered = vec![None; count];
    for row in rows {
        let slot = ordered
            .get_mut(row.ordinal)
            .ok_or(BatchFailure::InvalidOrdinal)?;
        if slot.replace(row.holds).is_some() {
            return Err(BatchFailure::Duplicate);
        }
    }
    ordered
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .ok_or(BatchFailure::Incomplete)
}

#[cfg(feature = "test-support")]
fn disturb(rows: &mut Vec<Row>, first: i64, fault: FiniteSynthesisFault) {
    match fault {
        FiniteSynthesisFault::Reverse => rows.reverse(),
        FiniteSynthesisFault::MissingRow => {
            rows.pop();
        }
        FiniteSynthesisFault::FalsePositive(value) => {
            let offset = i128::from(value) - i128::from(first);
            if let Ok(ordinal) = usize::try_from(offset) {
                if let Some(row) = rows.iter_mut().find(|row| row.ordinal == ordinal) {
                    row.holds = true;
                }
            }
        }
    }
}
