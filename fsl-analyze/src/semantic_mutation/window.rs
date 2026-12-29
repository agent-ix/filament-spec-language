// SPDX-License-Identifier: AGPL-3.0-or-later
//! Coordinator-local window providers with native campaign settlement.

use std::ops::Range;
use std::sync::Arc;
use std::sync::mpsc::RecvTimeoutError;
use std::time::Duration;

use filament_exact::{Bounds, Cancel, CancelCause, StorageBudget, StorageClass};
use fsl_engine_mutation::{
    Calls, Cell, DomainColumnDecline, PreparedDomainColumn, ValueObservation, WorkerTeam,
};
use fsl_eval::execution::{ExecutionBackend, PrepareFailure, PrepareLimits, PreparedEntries};
use ix_trace_rs::implements;

use super::budget::{CANCEL_RELAY_STACK_BYTES, WorkBudget};
use super::{
    BoundedCampaign, CallBudget, CampaignRefusal, CampaignReport, CampaignResources, CampaignStop,
    Domain, Predicate,
};

/// One already admitted window for a single checked predicate.
pub struct MutationWindow {
    /// The exact comparison domain.
    pub domain: Domain,
    /// Ascending absolute ordinals in the domain.
    pub ordinals: Range<usize>,
}

/// Work the provider can attest for an attempted window.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WindowProgress {
    /// The step did not happen.
    None,
    /// The step completed for every admitted row.
    All,
    /// The provider cannot attest whether the step happened.
    Unknown,
}

/// Why an accelerated window or its preparation failed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WindowFault {
    /// Backend preparation failed after coverage admission.
    Preparation,
    /// The checked lowering stopped under the caller's preparation allowance.
    Prepare(PrepareFailure),
    /// The admitted dispatch failed operationally.
    Dispatch,
    /// A cancelled preparation or dispatch.
    Cancelled(CancelCause),
    /// The full result length differs from the admitted length.
    Length {
        /// Rows admitted for this window.
        expected: usize,
        /// Words returned by the provider.
        actual: usize,
    },
    /// A result word was outside the Boolean representation.
    Word {
        /// Offset of the malformed word within the window.
        offset: usize,
    },
    /// A completed proposal disagreed with independent native evaluation.
    Disagreement {
        /// Absolute ordinal of the first differing proposal.
        ordinal: usize,
    },
}

/// A whole accelerator window or its typed failure and actual work evidence.
pub struct WindowReply {
    /// Whether the provider submitted this window.
    pub submission: WindowProgress,
    /// Whether the provider knows all rows executed.
    pub execution: WindowProgress,
    /// A Boolean word for each admitted row, in order, or a typed failure.
    pub result: Result<Vec<u32>, WindowFault>,
}

/// A prepared entry owned by the calling coordinator thread.
pub trait PreparedMutationWindows {
    /// Propose the entire bounded window. The coordinator validates it before use.
    fn propose(&mut self, window: MutationWindow, cancel: &Cancel) -> WindowReply;
}

/// A linked preparation provider. Prepared entries stay on the coordinator.
pub trait MutationWindowProvider {
    /// One prepared checked predicate.
    type Prepared: PreparedMutationWindows;

    /// Attempt to prepare a checked entry. `None` declines before dispatch,
    /// and admits the ordinary compiled CPU fallback under its own allowance.
    fn prepare(
        &mut self,
        predicate: Predicate<'_>,
        domain: Domain,
        width: usize,
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Option<Self::Prepared>, WindowFault>;
}

/// Run bounded proposals through an explicitly supplied coordinator-local
/// provider. The linked CPU backend handles declined preparation.
///
/// # Errors
/// Returns native campaign admission failures. A launched failure is retained
/// at its canonical window in the resulting report.
#[implements("FR-1075-AC-1", "FR-1075-AC-2")]
pub fn run_bounded_with_windows<'p, B, W>(
    request: BoundedCampaign<'p>,
    cpu: &B,
    provider: &mut W,
    resources: CampaignResources<'_>,
) -> Result<CampaignReport<'p>, CampaignRefusal>
where
    B: ExecutionBackend,
    B::Prepared<'p>: Sync,
    W: MutationWindowProvider,
{
    super::assess::run(
        request,
        &mut Accelerated {
            cpu: Cpu(cpu),
            provider,
            allowed: false,
        },
        resources,
        true,
    )
}

/// Whether the optional prepared integer column ran or the ordinary CPU route
/// was retained.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DomainColumnRoute {
    /// The caller supplied no isolated optional-candidate storage owner.
    FallbackNoWorkspace,
    /// Optional preparation declined; ordinary campaign admission was used.
    Fallback(DomainColumnDecline),
    /// The column was prepared but the campaign stopped before reading it.
    PreparedButUnused {
        /// Number of prepared exact input rows.
        rows: usize,
        /// Bytes reserved from the isolated owner.
        reserved_bytes: u64,
    },
    /// The column supplied one or more candidate calls to the ordinary
    /// native comparison and witness settlement path.
    Used {
        /// Number of prepared exact input rows.
        rows: usize,
        /// Bytes reserved from the isolated owner.
        reserved_bytes: u64,
        /// Candidate call rows read from the prepared column.
        column_call_rows: usize,
    },
    /// A partially covered campaign used both the column and ordinary path.
    PartiallyUsed {
        /// Number of prepared exact input rows.
        rows: usize,
        /// Bytes reserved from the isolated owner.
        reserved_bytes: u64,
        /// Candidate calls sourced from the prepared column.
        column_call_rows: usize,
        /// Candidate calls using ordinary domain projection.
        fallback_call_rows: usize,
    },
}

/// Report plus the explicit prepared-column route receipt.
pub struct DomainColumnCampaign<'p> {
    /// Native-settled campaign report.
    pub report: CampaignReport<'p>,
    /// Whether the optional candidate ran or fell back.
    pub route: DomainColumnRoute,
}

/// Run an explicit CPU prepared-domain-column candidate.
///
/// The optional input column reserves only from `workspace`, a separate
/// caller-owned storage budget. Declining that reservation falls back to the
/// ordinary `run_bounded` route without changing its report/scratch budget.
/// Every candidate cell still uses the same `PreparedEntries` invocation and
/// `CallBudget`; `assess` independently compares it with the Interpreter and
/// replays any retained witness.
pub fn run_bounded_with_domain_column<'p, B>(
    request: BoundedCampaign<'p>,
    cpu: &B,
    workspace_bytes: Option<u64>,
    resources: CampaignResources<'_>,
) -> Result<DomainColumnCampaign<'p>, CampaignRefusal>
where
    B: ExecutionBackend,
    B::Prepared<'p>: Sync,
{
    let mut backend = DomainColumnCpu {
        backend: cpu,
        workspace_bytes,
        workspace: None,
        column: None,
        route: DomainColumnRoute::FallbackNoWorkspace,
    };
    let report = super::assess::run(request, &mut backend, resources, false)?;
    let route = backend.route();
    Ok(DomainColumnCampaign { report, route })
}

pub(super) trait Screening<'p> {
    type Prepared: ScreeningWindow<'p>;

    fn allow_provider(&mut self, _allowed: bool) {}

    /// Initialize optional candidate storage after ordinary campaign shape,
    /// domain, report and scratch admission has succeeded.
    fn after_admission(&mut self, _domain: Domain, _rows: usize, _bounds: &Bounds) {}

    fn prepare(
        &mut self,
        entry: CheckedEntry<'p>,
        work: &mut WorkBudget,
        bounds: &Bounds,
    ) -> Result<Self::Prepared, CampaignStop>;
}

pub(super) struct CheckedEntry<'p> {
    pub predicate: Predicate<'p>,
    pub domain: Domain,
    pub width: usize,
    pub original_resident: bool,
}

pub(super) trait ScreeningWindow<'p> {
    fn fill(
        &mut self,
        input: WindowInput<'_, 'p>,
        output: &mut [Option<Cell>],
        work: &mut WorkBudget,
    ) -> ScreeningResult;
}

pub(super) struct WindowInput<'a, 'p> {
    pub team: &'a WorkerTeam,
    pub predicate: Predicate<'p>,
    pub call: CallBudget,
    pub bounds: &'a Bounds,
    pub window: MutationWindow,
}

pub(super) enum ScreeningResult {
    Cpu,
    Accelerator(Result<(), CampaignStop>),
}

pub(super) struct Cpu<'a, B>(pub &'a B);

impl<'p, B> Screening<'p> for Cpu<'_, B>
where
    B: ExecutionBackend,
    B::Prepared<'p>: Sync,
{
    type Prepared = CpuWindow<B::Prepared<'p>>;

    fn prepare(
        &mut self,
        entry: CheckedEntry<'p>,
        work: &mut WorkBudget,
        bounds: &Bounds,
    ) -> Result<Self::Prepared, CampaignStop> {
        let ceiling = work.prepare(entry.original_resident)?;
        let candidate_cancel = Cancel::new();
        let candidate_bounds = Bounds::new(bounds.limits().clone(), candidate_cancel.clone());
        let prepared = with_parent_cancel(bounds.cancel(), &candidate_cancel, || {
            entry.predicate.prepare(self.0, &ceiling, &candidate_bounds)
        })?;
        if let Some(cause) = bounds.cancel().cause() {
            return Err(CampaignStop::Cancelled(cause));
        }
        prepared.map(CpuWindow).map_err(CampaignStop::Prepare)
    }
}

pub(super) struct CpuWindow<P>(P);

impl<'p, P: PreparedEntries + Sync> ScreeningWindow<'p> for CpuWindow<P> {
    fn fill(
        &mut self,
        input: WindowInput<'_, 'p>,
        output: &mut [Option<Cell>],
        work: &mut WorkBudget,
    ) -> ScreeningResult {
        let calls = Calls {
            predicate: input.predicate,
            prepared: &self.0,
            budget: input.call,
            bounds: input.bounds,
        };
        input.team.fill(output, |offset| {
            Some(calls.row(input.window.domain, input.window.ordinals.start + offset))
        });
        work.work.attempted += output.len();
        work.work.executed += output.len();
        ScreeningResult::Cpu
    }
}

struct DomainColumnCpu<'a, B> {
    backend: &'a B,
    workspace_bytes: Option<u64>,
    workspace: Option<StorageBudget>,
    column: Option<Arc<PreparedDomainColumn>>,
    route: DomainColumnRoute,
}

struct DomainColumnWindow<P> {
    prepared: P,
    column: Option<Arc<PreparedDomainColumn>>,
}

impl<B> DomainColumnCpu<'_, B> {
    fn route(&self) -> DomainColumnRoute {
        let Some(column) = &self.column else {
            return self.route;
        };
        let rows = column.len();
        let reserved_bytes = column.reserved_bytes();
        let (column_call_rows, fallback_call_rows) = column.call_rows();
        if let Some(workspace) = &self.workspace {
            debug_assert_eq!(workspace.live(), reserved_bytes);
        }
        if column_call_rows == 0 && fallback_call_rows == 0 {
            DomainColumnRoute::PreparedButUnused {
                rows,
                reserved_bytes,
            }
        } else if column_call_rows != 0 && fallback_call_rows != 0 {
            DomainColumnRoute::PartiallyUsed {
                rows,
                reserved_bytes,
                column_call_rows,
                fallback_call_rows,
            }
        } else if column_call_rows != 0 {
            DomainColumnRoute::Used {
                rows,
                reserved_bytes,
                column_call_rows,
            }
        } else {
            DomainColumnRoute::Fallback(DomainColumnDecline::Domain)
        }
    }
}

impl<'a, 'p, B> Screening<'p> for DomainColumnCpu<'a, B>
where
    B: ExecutionBackend,
    B::Prepared<'p>: Sync,
{
    type Prepared = DomainColumnWindow<B::Prepared<'p>>;

    fn prepare(
        &mut self,
        entry: CheckedEntry<'p>,
        work: &mut WorkBudget,
        bounds: &Bounds,
    ) -> Result<Self::Prepared, CampaignStop> {
        let prepared = Cpu(self.backend).prepare(entry, work, bounds)?;
        Ok(DomainColumnWindow {
            prepared: prepared.0,
            column: self.column.clone(),
        })
    }

    fn after_admission(&mut self, domain: Domain, rows: usize, bounds: &Bounds) {
        if bounds.cancel().cause().is_some() {
            self.route = DomainColumnRoute::Fallback(DomainColumnDecline::Cancelled);
            return;
        }
        let Some(workspace_bytes) = self.workspace_bytes else {
            self.route = DomainColumnRoute::FallbackNoWorkspace;
            return;
        };
        let workspace = StorageBudget::new(StorageClass::Retained, workspace_bytes);
        let column = match PreparedDomainColumn::prepare(domain, &workspace, bounds.cancel()) {
            Ok(column) if column.len() == rows => column,
            Ok(_) => {
                self.route = DomainColumnRoute::Fallback(DomainColumnDecline::Domain);
                return;
            }
            Err(reason) => {
                self.route = DomainColumnRoute::Fallback(reason);
                return;
            }
        };
        self.route = DomainColumnRoute::PreparedButUnused {
            rows: column.len(),
            reserved_bytes: column.reserved_bytes(),
        };
        self.workspace = Some(workspace);
        self.column = Some(Arc::new(column));
    }
}

impl<'p, P: PreparedEntries + Sync> ScreeningWindow<'p> for DomainColumnWindow<P> {
    fn fill(
        &mut self,
        input: WindowInput<'_, 'p>,
        output: &mut [Option<Cell>],
        work: &mut WorkBudget,
    ) -> ScreeningResult {
        let calls = Calls {
            predicate: input.predicate,
            prepared: &self.prepared,
            budget: input.call,
            bounds: input.bounds,
        };
        let domain = input.window.domain;
        let first = input.window.ordinals.start;
        let end = input.window.ordinals.end;
        let selected_column = self
            .column
            .as_ref()
            .filter(|column| column.covers(domain, first, end));
        input.team.fill(output, |offset| {
            let ordinal = first + offset;
            Some(match selected_column {
                Some(column) => match column.input(domain, ordinal) {
                    Some(value) => {
                        column.record_call(true);
                        calls.integer(value)
                    }
                    None => {
                        column.record_call(false);
                        calls.row(domain, ordinal)
                    }
                },
                None => {
                    if let Some(column) = self.column.as_deref() {
                        column.record_call(false);
                    }
                    calls.row(domain, ordinal)
                }
            })
        });
        work.work.attempted += output.len();
        work.work.executed += output.len();
        ScreeningResult::Cpu
    }
}

struct Accelerated<'a, B, W> {
    cpu: Cpu<'a, B>,
    provider: &'a mut W,
    allowed: bool,
}

enum Prepared<C, W> {
    Cpu(C),
    Window(W),
}

impl<'p, B, W> Screening<'p> for Accelerated<'_, B, W>
where
    B: ExecutionBackend,
    B::Prepared<'p>: Sync,
    W: MutationWindowProvider,
{
    type Prepared = Prepared<CpuWindow<B::Prepared<'p>>, W::Prepared>;

    fn allow_provider(&mut self, allowed: bool) {
        self.allowed = allowed;
    }

    fn prepare(
        &mut self,
        entry: CheckedEntry<'p>,
        work: &mut WorkBudget,
        bounds: &Bounds,
    ) -> Result<Self::Prepared, CampaignStop> {
        let Some(ceiling) = self
            .allowed
            .then(|| work.provider_prepare(entry.original_resident))
            .flatten()
        else {
            return self.cpu.prepare(entry, work, bounds).map(Prepared::Cpu);
        };
        let candidate_cancel = Cancel::new();
        let prepared = with_parent_cancel(bounds.cancel(), &candidate_cancel, || {
            self.provider.prepare(
                entry.predicate,
                entry.domain,
                entry.width,
                &ceiling,
                &candidate_cancel,
            )
        })?;
        if let Some(cause) = bounds.cancel().cause() {
            return Err(CampaignStop::Cancelled(cause));
        }
        match prepared {
            Ok(Some(window)) => Ok(Prepared::Window(window)),
            Ok(None) | Err(WindowFault::Prepare(PrepareFailure::Limit(_))) => {
                self.cpu.prepare(entry, work, bounds).map(Prepared::Cpu)
            }
            Err(fault) => Err(window_stop(fault)),
        }
    }
}

impl<'p, C: ScreeningWindow<'p>, W: PreparedMutationWindows> ScreeningWindow<'p>
    for Prepared<C, W>
{
    fn fill(
        &mut self,
        input: WindowInput<'_, 'p>,
        output: &mut [Option<Cell>],
        work: &mut WorkBudget,
    ) -> ScreeningResult {
        match self {
            Self::Cpu(cpu) => cpu.fill(input, output, work),
            Self::Window(provider) => {
                let candidate_cancel = input.bounds.cancel();
                let reply = provider.propose(input.window, candidate_cancel);
                let n = output.len();
                work.work.attempted += n;
                match reply.submission {
                    WindowProgress::All => work.work.submitted += n,
                    WindowProgress::Unknown => work.work.submission_unknown += n,
                    WindowProgress::None => {}
                }
                match reply.execution {
                    WindowProgress::All => {
                        work.work.executed += n;
                        work.work.accelerated += n;
                    }
                    WindowProgress::Unknown => work.work.execution_unknown += n,
                    WindowProgress::None => {}
                }
                let result = reply.result.and_then(|words| {
                    validate_window(n, &words)?;
                    for (slot, word) in output.iter_mut().zip(words) {
                        *slot = Some(Ok(ValueObservation::Boolean(word != 0)));
                    }
                    Ok(())
                });
                ScreeningResult::Accelerator(result.map_err(window_stop))
            }
        }
    }
}

/// Relay caller cancellation into one speculative candidate operation without
/// polling the caller's handle from candidate workers.
#[implements("FR-1075-AC-1", "FR-1075-AC-2")]
pub(super) fn with_parent_cancel<T>(
    parent: &Cancel,
    candidate: &Cancel,
    work: impl FnOnce() -> T,
) -> Result<T, CampaignStop> {
    if let Some(cause) = parent.cause() {
        candidate.cancel(cause);
        return Ok(work());
    }
    std::thread::scope(|scope| {
        let (done, pending) = std::sync::mpsc::channel::<()>();
        let relay = std::thread::Builder::new()
            .name("qsl-cancel-relay".to_owned())
            .stack_size(CANCEL_RELAY_STACK_BYTES)
            .spawn_scoped(scope, move || {
                loop {
                    if let Some(cause) = parent.cause() {
                        candidate.cancel(cause);
                        break;
                    }
                    match pending.recv_timeout(Duration::from_millis(1)) {
                        Err(RecvTimeoutError::Timeout) => {}
                        _ => break,
                    }
                }
            })
            .map_err(|_| CampaignStop::Workers)?;
        let result = work();
        drop(done);
        if let Some(cause) = parent.cause() {
            candidate.cancel(cause);
        }
        relay.join().map_err(|_| CampaignStop::Workers)?;
        Ok(result)
    })
}

fn window_stop(fault: WindowFault) -> CampaignStop {
    match fault {
        WindowFault::Cancelled(cause) => CampaignStop::Cancelled(cause),
        WindowFault::Prepare(cause) => CampaignStop::Prepare(cause),
        fault => CampaignStop::Window(fault),
    }
}

#[implements("FR-1075-AC-1", "FR-1075-AC-2")]
fn validate_window(expected: usize, words: &[u32]) -> Result<(), WindowFault> {
    if words.len() != expected {
        return Err(WindowFault::Length {
            expected,
            actual: words.len(),
        });
    }
    if let Some(offset) = words.iter().position(|word| *word > 1) {
        return Err(WindowFault::Word { offset });
    }
    Ok(())
}
