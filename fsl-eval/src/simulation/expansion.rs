// SPDX-License-Identifier: AGPL-3.0-or-later
//! What one expansion of one state returns, and the findings the engine
//! records from it (FR-101).

use crate::simulation::key::StateKey;
use filament_exact::{LimitKind, PhysicalStop, Stop, StorageClass};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::category_of;
use fsl_foundation::NonEmptyVec;
use ix_trace_rs::implements;

/// One expanded state's successors and findings, as a `TransitionSystem`
/// returns them. The engine orders `successors` itself (FR-101-AC-1) and
/// keeps `findings` in the order given.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Expansion<T, S, F> {
    /// Every enabled transition and its post-state, in any order.
    pub successors: Vec<(T, S)>,
    /// What the system found at this state, in its own order.
    pub findings: Vec<F>,
}

/// A `TransitionSystem` could not expand a state: exploration ends with
/// `Outcome::Stopped` and sampling with `StopReason::Stopped` at that state
/// (FR-101-AC-12, FR-101-AC-14).
///
/// A stop a kernel operation raised keeps that kernel [`Stop`] in `kernel`, so
/// every caller that turns the expansion stop into its own failure can report
/// it as the stop it is, never as a fault or a verdict.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpansionStop {
    /// Why the expansion stopped, e.g.
    /// `resource_exhausted`/`insufficient-next-charge`.
    pub cause: CatalogCode,
    /// The caller-raisable budget the expansion ran out of, when one did:
    /// a model check names it in its stopped outcome (FR-126).
    pub limit: Option<ExpansionLimit>,
    /// Bytes of the original physically refused native allocation, if any.
    /// This is measured failure data, never a configured bound or counter.
    pub allocation_requested: Option<usize>,
    /// The kernel stop the expansion stopped with, when a kernel operation
    /// raised it. `cause`, `limit` and `allocation_requested` are derived from
    /// it; this keeps the stop itself.
    pub kernel: Option<Box<Stop>>,
}

impl From<Stop> for ExpansionStop {
    /// See [`ExpansionStop::from_stop`].
    fn from(stop: Stop) -> Self {
        Self::from_stop(stop)
    }
}

impl ExpansionStop {
    /// The original ordinary physical failure as the shared admission record.
    /// No configured limit, allowance or verdict counter is introduced.
    #[implements("FR-1040-AC-13", "FR-262-AC-14")]
    pub fn allocation_record(&self) -> Option<fsl_semantics::model::observation::AdmissionRecord> {
        self.allocation_requested
            .map(fsl_semantics::model::observation::allocation_failed_record)
    }

    /// Preserve an original physical allocation failure without a limit.
    #[implements("FR-1040-AC-13", "FR-262-AC-14")]
    pub const fn allocation(requested: usize) -> Self {
        Self {
            cause: fsl_foundation::diagnostic::ALLOCATION_FAILED,
            limit: None,
            allocation_requested: Some(requested),
            kernel: None,
        }
    }

    /// The expansion stop a kernel stop ends an evaluation with, carrying the
    /// stop itself. A cancellation or deadline is the run's `cancelled`
    /// cause, never a verdict; a value limit or live storage bound names what
    /// ran out; a physical allocation failure keeps its measured size; a
    /// semantic stop has the broken-invariant cause, and its carried stop is
    /// still reported as a stop.
    #[must_use]
    pub fn from_stop(stop: Stop) -> Self {
        let derived = match &stop {
            Stop::Cancelled { .. } => super::explore::CANCELLED_STOP,
            Stop::ValueLimit { limit, .. } => Self {
                cause: super::model::EXHAUSTED,
                limit: Some(ExpansionLimit::ValueLimit(*limit)),
                allocation_requested: None,
                kernel: None,
            },
            Stop::Physical(PhysicalStop::WorkspaceLimit { class, .. }) => Self {
                cause: super::model::EXHAUSTED,
                limit: Some(ExpansionLimit::Storage(*class)),
                allocation_requested: None,
                kernel: None,
            },
            Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => {
                Self::allocation(*requested_bytes)
            }
            Stop::Physical(PhysicalStop::Capacity { .. }) => Self::allocation(usize::MAX),
            Stop::Semantic(_) => Self {
                cause: super::model::BROKEN,
                limit: None,
                allocation_requested: None,
                kernel: None,
            },
        };
        Self {
            kernel: Some(Box::new(stop)),
            ..derived
        }
    }

    /// The kernel stop this expansion stop carries, if a kernel operation
    /// raised it.
    #[must_use]
    pub fn kernel_stop(&self) -> Option<&Stop> {
        self.kernel.as_deref()
    }

    /// The carried kernel stop, or this expansion stop when it carries none.
    ///
    /// # Errors
    ///
    /// Returns `self` unchanged when no kernel stop is carried.
    pub fn into_kernel_stop(self) -> Result<Stop, Self> {
        match self.kernel {
            Some(stop) => Ok(*stop),
            None => Err(self),
        }
    }

    /// Whether an invariant of the system broke (ADR-013 O-17
    /// `internal-failure`), rather than a budget or input stopping it. A
    /// carried kernel stop is a stop, never an internal failure.
    pub fn is_internal_failure(&self) -> bool {
        self.kernel.is_none() && category_of(&self.cause) == Some(Category::InternalFailure)
    }
}

/// A caller-raisable budget of one expansion (FR-120): what
/// `resource_exhausted`/`insufficient-next-charge` ran out of.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExpansionLimit {
    /// A clause evaluation was refused by a value limit.
    ValueLimit(LimitKind),
    /// A clause evaluation exhausted a live storage bound.
    Storage(StorageClass),
    /// The expansion reached `max_candidates`.
    MaxCandidates,
}

impl ExpansionLimit {
    /// The limit's name in a `limit-reached` cause.
    #[must_use]
    pub fn limit_name(self) -> &'static str {
        match self {
            Self::ValueLimit(kind) => kind.as_str(),
            Self::Storage(class) => storage_limit_name(class),
            Self::MaxCandidates => "max_candidates",
        }
    }
}

/// The `storage.*` setting a stop at the live byte bound of `class` names.
const fn storage_limit_name(class: StorageClass) -> &'static str {
    match class {
        StorageClass::Workspace => "storage.workspace_bytes",
        StorageClass::Builder => "storage.builder_bytes",
        StorageClass::Pending => "storage.pending_bytes",
        StorageClass::Retained => "storage.retained_bytes",
        StorageClass::Cache => "storage.cache_bytes",
    }
}

/// The findings of one expanded state (FR-101-AC-13).
#[derive(Clone, Debug)]
pub struct StateFindings<F> {
    /// The state's RFC 8785 canonical key.
    pub state: StateKey,
    /// The state's breadth-first depth in an exploration, or its step index
    /// in a sampled trace.
    pub depth: usize,
    /// The findings, in the order the system returned them; never empty.
    pub findings: NonEmptyVec<F>,
}
