// SPDX-License-Identifier: AGPL-3.0-or-later
//! What one expansion of one state returns, and the findings the engine
//! records from it (FR-101).

use crate::simulation::{key::StateKey, NativeKernelProviderFailure};
use filament_exact::{CancelCause, LimitKind, PhysicalStop, Stop, StorageClass};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::category_of;
use fsl_foundation::stop_record::StopRecord;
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

/// Why a transition system could not expand a state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExpansionFailure {
    /// A caller bound, deadline or cancellation stopped expansion.
    Stopped(StopRecord),
    /// An ordinary native allocation failed, with its measured byte request.
    Allocation { requested_bytes: usize },
    /// Generated predicate execution failed with an original provider cause.
    NativePredicateProvider(NativeKernelProviderFailure),
    /// A semantic or physical invariant fault stopped expansion.
    Fault(CatalogCode),
}

/// The failure's catalog code, never its variant's debug form.
impl core::fmt::Display for ExpansionFailure {
    #[implements("FR-120-AC-6")]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let code = self.catalog_code();
        write!(f, "{}/{}", code.code(), code.cause())
    }
}

impl From<Stop> for ExpansionFailure {
    /// See [`ExpansionFailure::from_stop`].
    fn from(stop: Stop) -> Self {
        Self::from_stop(stop)
    }
}

impl From<StopRecord> for ExpansionFailure {
    fn from(record: StopRecord) -> Self {
        Self::Stopped(record)
    }
}

impl ExpansionFailure {
    /// A semantic or physical invariant fault.
    pub const fn fault(code: CatalogCode) -> Self {
        Self::Fault(code)
    }

    /// Preserve a native allocation failure and its measured request.
    pub const fn allocation(requested_bytes: usize) -> Self {
        Self::Allocation { requested_bytes }
    }

    /// Preserve the native allocation request in the shared admission record.
    pub fn allocation_record(&self) -> Option<fsl_semantics::model::observation::AdmissionRecord> {
        match self {
            Self::Allocation { requested_bytes } => Some(
                fsl_semantics::model::observation::allocation_failed_record(*requested_bytes),
            ),
            _ => None,
        }
    }

    /// The native allocation request, only for the allocation outcome.
    #[must_use]
    pub const fn allocation_requested(&self) -> Option<usize> {
        match self {
            Self::Allocation { requested_bytes } => Some(*requested_bytes),
            Self::Stopped(_) | Self::NativePredicateProvider(_) | Self::Fault(_) => None,
        }
    }

    /// The named search or value/storage bound, derived from the canonical
    /// FR-286 record.
    #[must_use]
    pub fn limit(&self) -> Option<ExpansionLimit> {
        let Self::Stopped(record) = self else {
            return None;
        };
        let setting = record.setting?;
        if setting == "expansion.max_candidates" {
            return Some(ExpansionLimit::MaxCandidates);
        }
        // The kernel's live-occurrence limit records as `LiveFrames`.
        if matches!(
            record.cause,
            fsl_foundation::stop_record::StopCause::ValueLimit
                | fsl_foundation::stop_record::StopCause::LiveFrames
        ) {
            return LIMIT_KINDS
                .into_iter()
                .find(|kind| fsl_foundation::stop_record::limit_setting(*kind) == setting)
                .map(ExpansionLimit::ValueLimit);
        }
        if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit {
            return STORAGE_CLASSES
                .into_iter()
                .find(|class| fsl_foundation::stop_record::storage_setting(*class) == setting)
                .map(ExpansionLimit::Storage);
        }
        None
    }

    /// Classify a kernel stop without duplicating its public diagnostics.
    #[must_use]
    pub fn from_stop(stop: Stop) -> Self {
        if matches!(&stop, Stop::Physical(PhysicalStop::Capacity { .. })) {
            return Self::Allocation {
                requested_bytes: usize::MAX,
            };
        }
        let setting = match &stop {
            Stop::ValueLimit { limit, .. } => fsl_foundation::stop_record::limit_setting(*limit),
            Stop::Physical(PhysicalStop::WorkspaceLimit { class, .. }) => {
                fsl_foundation::stop_record::storage_setting(*class)
            }
            _ => fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes.name(),
        };
        match StopRecord::from_kernel(stop, setting) {
            Ok(record) => Self::Stopped(record),
            Err(fsl_foundation::stop_record::NotAStop(Stop::Physical(
                PhysicalStop::Allocation { requested_bytes },
            ))) => Self::Allocation { requested_bytes },
            Err(_) => Self::Fault(super::model::BROKEN),
        }
    }

    pub fn stop_record(&self) -> Option<&StopRecord> {
        match self {
            Self::Stopped(record) => Some(record),
            Self::Allocation { .. } | Self::NativePredicateProvider(_) | Self::Fault(_) => None,
        }
    }

    pub fn catalog_code(&self) -> CatalogCode {
        match self {
            Self::Stopped(record) => stopped_code(record),
            Self::Allocation { .. } => fsl_foundation::diagnostic::ALLOCATION_FAILED,
            // Provider allocation failures have no measured byte request.
            // The legacy diagnostic cannot represent them as ALLOCATION_FAILED.
            Self::NativePredicateProvider(_) => super::model::BROKEN,
            Self::Fault(code) => *code,
        }
    }

    pub fn is_internal_failure(&self) -> bool {
        match self {
            Self::Fault(code) => category_of(code) == Some(Category::InternalFailure),
            Self::NativePredicateProvider(_) => true,
            Self::Stopped(_) | Self::Allocation { .. } => false,
        }
    }
}

/// The catalog code of a stop. A reached `prepare` limit is a stage limit
/// naming its setting (FR-286-AC-45).
fn stopped_code(record: &StopRecord) -> CatalogCode {
    use fsl_foundation::stop_record::StopCause;
    let prepare = [
        filament_eval::PrepareSetting::CompileWorkUnits.name(),
        filament_eval::PrepareSetting::CodeBytes.name(),
    ]
    .into_iter()
    .find(|name| record.setting == Some(name));
    if let Some(setting) = prepare {
        return CatalogCode::new("stage_limit_exceeded", setting);
    }
    match record.cause {
        StopCause::ValueLimit
        | StopCause::StorageLimit
        | StopCause::SearchLimit
        | StopCause::LiveFrames
        | StopCause::InputLimit => super::model::EXHAUSTED,
        StopCause::Deadline | StopCause::Cancelled => {
            CatalogCode::new("cancelled", "caller-cancelled")
        }
    }
}

/// The kernel stop `record` was built from: the inverse of
/// [`ExpansionFailure::from_stop`] over the value, storage and interruption
/// stops. A search, input or preparation record has no kernel stop.
pub fn kernel_stop(record: &StopRecord) -> Option<Stop> {
    use fsl_foundation::stop_record::StopCause;
    match record.cause {
        StopCause::Cancelled => Some(Stop::Cancelled {
            cause: CancelCause::Requested,
        }),
        StopCause::Deadline => Some(Stop::Cancelled {
            cause: CancelCause::Deadline,
        }),
        StopCause::ValueLimit | StopCause::LiveFrames => Some(Stop::ValueLimit {
            limit: LIMIT_KINDS.into_iter().find(|kind| {
                record.setting == Some(fsl_foundation::stop_record::limit_setting(*kind))
            })?,
            bound: record.bound?,
            needed: record.needed?.amount,
        }),
        StopCause::StorageLimit => Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: STORAGE_CLASSES.into_iter().find(|class| {
                record.setting == Some(fsl_foundation::stop_record::storage_setting(*class))
            })?,
            bound: record.bound?,
            requested: record.needed?.amount,
        })),
        StopCause::SearchLimit | StopCause::InputLimit => None,
    }
}

const LIMIT_KINDS: [LimitKind; 9] = [
    LimitKind::IntegerBits,
    LimitKind::DecimalDigits,
    LimitKind::ScaleExpansion,
    LimitKind::TextInputBytes,
    LimitKind::TextScalars,
    LimitKind::NormalizedScalars,
    LimitKind::UnitEdges,
    LimitKind::ValueOccurrences,
    LimitKind::LiveOccurrences,
];

const STORAGE_CLASSES: [StorageClass; 5] = [
    StorageClass::Workspace,
    StorageClass::Builder,
    StorageClass::Pending,
    StorageClass::Retained,
    StorageClass::Cache,
];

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
            Self::Storage(class) => fsl_foundation::stop_record::storage_setting(class),
            Self::MaxCandidates => "max_candidates",
        }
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
