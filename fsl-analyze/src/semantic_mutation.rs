// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native assessment of a bounded semantic mutation campaign (FR-1075).

mod assess;
mod budget;
mod window;

pub use window::{
    DomainColumnCampaign, DomainColumnRoute, MutationWindow, MutationWindowProvider,
    PreparedMutationWindows, WindowFault, WindowProgress, WindowReply,
    run_bounded_with_domain_column, run_bounded_with_windows,
};

use filament_exact::{Bounds, CancelCause, Location, NodeKey, Stop, StorageBudget, StorageLease};
use fsl_engine_mutation::{CellStop, ValueObservation};
use fsl_eval::execution::{ExecutionBackend, PrepareFailure, PrepareLimits};

pub use fsl_engine_mutation::{CallBudget, Domain, DomainColumnDecline, Predicate};

/// Source change submitted for a freshly checked mutant.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MutationOperator {
    /// Change a comparison operator.
    Comparison,
    /// Replace a literal.
    Literal,
}

/// A separately checked variant of the original predicate.
pub struct Mutant<'p> {
    /// Stable campaign identity, in ascending comparison order.
    pub id: u64,
    /// Kind of the authored change.
    pub operator: MutationOperator,
    /// Occurrence selected for the change in the original.
    pub occurrence: &'p Location,
    /// Exact independently checked function for this mutant.
    pub predicate: Predicate<'p>,
}

/// One independently authored oracle value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FixedCase {
    /// Input ordinal in the admitted ascending domain.
    pub ordinal: usize,
    /// Oracle result, fixed before any backend runs.
    pub expected: bool,
}

/// A finite campaign whose checked inputs are borrowed until reporting ends.
pub struct BoundedCampaign<'p> {
    /// Original checked obligation.
    pub original: Predicate<'p>,
    /// Complete comparison domain as declared by the checked obligations.
    pub domain: Domain,
    /// Mutants supplied in strictly increasing ID order.
    pub mutants: &'p [Mutant<'p>],
    /// Independently frozen, strictly ascending oracle rows.
    pub fixed: &'p [FixedCase],
}

/// Deterministic campaign-wide ceilings. The window size and worker
/// allowance are independent of the selected execution width.
#[derive(Clone, Copy, Debug)]
pub struct CampaignLimits {
    /// Maximum checked mutants supplied.
    pub mutants: usize,
    /// Maximum values in the complete domain.
    pub rows: usize,
    /// Maximum fixed-suite inputs.
    pub fixed_rows: usize,
    /// Maximum calls to the proposing backend, including the original.
    pub proposals: usize,
    /// Maximum independent interpreter calls including replay.
    pub native_calls: usize,
    /// Compile steps reserved cumulatively across preparation attempts.
    pub compile_steps: u64,
    /// Live machine code reservation across original and active mutant.
    pub code_bytes: u64,
    /// Preparation allowance debited for each attempted compilation.
    pub prepare: PrepareLimits,
    /// Maximum canonical slots per dispatch.
    pub window_rows: usize,
    /// Maximum campaign worker count, including the one-worker route.
    pub worker_limit: usize,
    /// Maximum evaluation work and storage for each invocation.
    pub call: CallBudget,
}

/// Running controls and the storage owner used before campaign allocation.
pub struct CampaignResources<'a> {
    /// Shared value bounds and cancellation handle.
    pub bounds: &'a Bounds,
    /// Aggregate live storage budget for the campaign and its report.
    pub storage: &'a StorageBudget,
    /// Logical work and allocation limits.
    pub limits: CampaignLimits,
    /// Selected width. Width one executes the same work serially.
    pub workers: usize,
}

/// Campaign refusals before a usable comparison scope is available.
#[derive(Debug)]
pub enum CampaignRefusal {
    /// Domain does not fit the row limit or cannot be represented.
    Domain,
    /// Invalid worker/window limit or too many mutants or fixed inputs.
    Shape,
    /// Mutant identities are duplicated or out of order.
    MutantOrder,
    /// Fixed-suite inputs are out of order, duplicated or outside the domain.
    FixedScope,
    /// The original entry is outside the supported checked signature.
    OriginalSignature,
    /// An allocation would be unrepresentable or the allocator refused it.
    Allocation,
    /// The lifetime aggregate storage budget refused a reservation.
    Storage(Stop),
    /// The bounded worker team could not be started.
    Workers,
}

/// Why an admitted route could not finish a comparison or claim.
#[derive(Debug, Eq, PartialEq)]
pub enum CampaignStop {
    /// Cumulative compilation budget would be exceeded.
    CompileSteps,
    /// Resident preparation would exceed the live code allowance.
    CodeBytes,
    /// No more proposal calls may be admitted.
    ProposalCalls,
    /// No more independent native calls may be admitted.
    NativeCalls,
    /// The linked backend could not prepare this entry.
    Prepare(PrepareFailure),
    /// The completed window must be discarded after asynchronous cancellation.
    Cancelled(CancelCause),
    /// One admitted cell could not be assessed.
    Cell(CellStop),
    /// The proposing result disagreed with independent interpretation.
    Disagreement,
    /// The prepared window provider failed to supply valid evidence.
    Window(WindowFault),
    /// The bounded cancellation relay could not start its worker thread.
    Workers,
}

/// A stop and its first uncommitted input, if the failure reached the domain.
#[derive(Debug, Eq, PartialEq)]
pub struct ScopedStop {
    /// Canonical ordinal for a row stop.
    pub ordinal: Option<usize>,
    /// Typed cause.
    pub cause: CampaignStop,
}

/// A confirmed directional or definedness difference.
#[derive(Debug, Eq, PartialEq)]
pub struct Witness {
    /// Canonical input ordinal.
    pub ordinal: usize,
    /// Exact input recovered from the domain.
    pub input: i64,
    /// Original native result, replayed independently.
    pub original: ValueObservation,
    /// Mutant native result, replayed independently.
    pub mutant: ValueObservation,
}

/// First replayed witness of each kind in one specified scope.
#[derive(Debug, Default, Eq, PartialEq)]
pub struct Witnesses {
    /// Original accepts, mutant rejects.
    pub original_only: Option<Witness>,
    /// Mutant accepts, original rejects.
    pub mutant_only: Option<Witness>,
    /// Exactly one side is defined.
    pub definedness: Option<Witness>,
}

impl Witnesses {
    fn any(&self) -> bool {
        self.original_only.is_some() || self.mutant_only.is_some() || self.definedness.is_some()
    }
}

/// What independent evidence establishes about one mutant.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Disposition {
    /// Full equal comparable coverage.
    Equivalent,
    /// Strict subset of the original's accepting inputs.
    Stronger,
    /// Strict superset of the original's accepting inputs.
    Weaker,
    /// Opposite comparable distinctions are confirmed.
    Incomparable,
    /// A comparable distinction is confirmed with inclusion unresolved.
    Distinguishable,
    /// A definedness difference is confirmed with no comparable distinction.
    DefinednessDifference,
    /// The checked predicate is outside the admitted campaign signature.
    Unsupported,
    /// No distinction or complete claim could be established.
    Unresolved,
}

/// Independent status of the fixed oracle over its own declared rows.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SuiteDisposition {
    /// At least one fixed-oracle discrepancy was confirmed by native replay.
    Detected,
    /// The native fixed suite completed with no detection.
    Missed,
    /// The original did not meet the independently supplied oracle.
    OracleMismatch,
    /// The fixed rows were not all independently checked.
    Incomplete,
}

/// Native-backed comparison and fixed-test results for a single mutant.
#[derive(Debug, Eq, PartialEq)]
pub struct MutantReport<'p> {
    /// Stable authored mutant identity.
    pub id: u64,
    /// Kind and selected original occurrence of the change.
    pub operator: MutationOperator,
    /// Original occurrence at which the source change was designated.
    pub occurrence: &'p Location,
    /// Checked mutant identity after signature admission.
    pub checked: Option<&'p NodeKey>,
    /// Verified semantic status.
    pub disposition: Disposition,
    /// Confirmed candidates from the domain, by distinction direction.
    pub semantic: Witnesses,
    /// Confirmed candidates from the fixed suite, independently reduced.
    pub fixed: Witnesses,
    /// Number of independently verified fixed rows.
    pub fixed_rows: usize,
    /// Fixed-suite status independent of the semantic status.
    pub suite: SuiteDisposition,
    /// Length of the jointly validated domain prefix.
    pub verified_rows: usize,
    /// Why a longer domain prefix could not be settled.
    pub stop: Option<ScopedStop>,
}

/// Logical work and actual speculative calls, reported separately.
#[derive(Debug, Default, Eq, PartialEq)]
pub struct CampaignWork {
    /// Possible proposal calls over the full original and all mutants.
    pub possible: usize,
    /// Calls admitted in bounded proposal windows.
    pub admitted: usize,
    /// Rows given to a proposal provider, including unsuccessful attempts.
    pub attempted: usize,
    /// Accelerator rows known to have been submitted.
    pub submitted: usize,
    /// Rows whose accelerator submission status is unknown.
    pub submission_unknown: usize,
    /// Proposal calls executed, including uncommitted rows.
    pub executed: usize,
    /// Accelerator rows known to have executed.
    pub accelerated: usize,
    /// Rows whose accelerator execution status is unknown.
    pub execution_unknown: usize,
    /// Proposal calls committed after independent comparison.
    pub committed: usize,
    /// All independent native calls, including speculative work and replay.
    pub native_calls: usize,
    /// Attempted preparations, including failed attempts.
    pub preparations: usize,
    /// Optional provider preparations admitted independently of CPU work.
    pub provider_preparations: usize,
}

/// Native-backed diagnostic report. This is not a terminal record.
#[derive(Debug)]
pub struct CampaignReport<'p> {
    /// Exact original checked function.
    pub original: &'p NodeKey,
    /// Ordered, inclusive domain shared by all comparisons.
    pub domain: Domain,
    /// Independently checked original prefix.
    pub original_rows: usize,
    /// Why the original prefix ended early, if it did.
    pub original_stop: Option<ScopedStop>,
    /// One report per supplied mutant, in admission order.
    pub mutants: Vec<MutantReport<'p>>,
    /// Number of eligible mutants with a replay-confirmed difference.
    pub distinguishable: usize,
    /// Number of those mutants detected by the independently frozen suite.
    pub detected: usize,
    /// Optional sensitivity fraction, preserving the exact counts.
    pub sensitivity: Option<(usize, usize)>,
    /// Actual and logical work.
    pub work: CampaignWork,
    _storage: StorageLease,
}

/// Assess an admitted source-checked finite campaign.
///
/// The backend is a linked implementation trusted to honor execution
/// resource limits. Its outcomes are proposals even when it declares JIT.
/// Native interpretation establishes comparison and replay evidence.
///
/// # Errors
/// Invalid campaign shape, an unsupported original signature, or failure
/// admitting bounded storage and the worker team.
pub fn run_bounded<'p, B>(
    request: BoundedCampaign<'p>,
    backend: &B,
    resources: CampaignResources<'_>,
) -> Result<CampaignReport<'p>, CampaignRefusal>
where
    B: ExecutionBackend,
    B::Prepared<'p>: Sync,
{
    assess::run(request, &mut window::Cpu(backend), resources, false)
}
