// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native diagnostic stops, shared below evaluation and replay.

use super::super::BudgetStop;
use crate::diagnostic::RefusalRecord;
use alloc::collections::BTreeMap;
use alloc::{boxed::Box, string::String};
use filament_exact::{Incomplete, LimitKind, Meter, Refusal, Undefined};
use filament_semantic_value::admission::AdmissionRecord;
use filament_semantic_value::catalog::{CatalogCode, InternalFault, UndefinedRecord};
use ix_trace_rs::implements;

/// Why a required producer context could not be supplied.
///
/// These are availability facts, never substitutes for native charge denials,
/// refusals, undefined evaluations or exhaustive false constraints.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DiagnosticContextUnavailable {
    /// The required dependency has not been visited in this context.
    DependencyUnvisited,
    /// The required producer frame is unavailable.
    RequiredProducerContextUnavailable,
}

/// The original typed cause that stopped a diagnostic frontier (FR-226).
///
/// Evaluation and replay use this leaf-owned carrier rather than exposing
/// evaluator-owned causes through their public result boundary. Native records
/// move unchanged, including admission paths, kernel causes, named fault data
/// and undefined payloads. This type defines no wire encoding. The owning
/// conversion must retain the evaluation point separately when one is known.
#[derive(Debug)]
#[must_use = "retain the native stop with the incomplete diagnostic stream"]
#[implements("FR-226-AC-13")]
pub enum DiagnosticStop {
    /// The original allowance denial or cancellation, including its owner data.
    Budget(BudgetStop),
    /// A kernel denial with the actual active cap, including injected denials.
    KernelAccounting {
        /// The original native record, without rewriting its `limit` member.
        record: Box<Incomplete>,
        /// The actual configured cap of the meter/session that denied the charge.
        configured_limit: u64,
    },
    /// A catalogued refusal with its original named fields and source locus.
    Refused(Box<RefusalRecord>),
    /// A kernel refusal with its original structured target and reason.
    KernelRefused(Refusal),
    /// A family refusal, including whether its catalog provides named fields.
    FamilyRefused {
        /// The actual family-owned catalog pair.
        code: CatalogCode,
        /// The actual catalog fields; absence is not a fabricated empty map.
        fields: Option<BTreeMap<&'static str, String>>,
    },
    /// Native caller-funded family fields moved from their original owner.
    /// None and Some(empty) retain their native distinction without a map copy.
    ProjectedFamilyRefused {
        /// The original family's allocation-free catalog pair.
        code: CatalogCode,
        /// The original native controlled projection, moved without copying.
        fields: Option<Box<filament_semantic_value::catalog::projection::ProjectedFields>>,
    },
    /// Owner-funded fields for an original semantic-incomplete cause.
    ProjectedFamilyIncomplete {
        /// The original source location prepared under this owner.
        location: Box<crate::expression_location_wire::ExpressionLocationWire>,
        /// The complete original path prepared under this owner.
        value_path: Box<crate::runtime_value_path_wire::RuntimeValuePathWire>,
        /// The original family's allocation-free catalog pair.
        code: CatalogCode,
        /// The original native controlled projection, borrowed by consumers.
        fields: Option<Box<filament_semantic_value::catalog::projection::ProjectedFields>>,
        /// The original unavailable source occurrence, if present.
        occurrence_index: Option<Box<usize>>,
        /// Original source retained for typed value-path access.
        source: Box<dyn filament_semantic_value::incomplete::IncompleteCoded>,
    },
    /// A refused admission with its original ordered path and kernel cause.
    AdmissionRefused(Box<AdmissionRecord>),
    /// Admission lacked required evidence; this is not a refusal or a fault.
    AdmissionIncomplete(Box<AdmissionRecord>),
    /// An original native allocator refusal, without a configured limit.
    Allocation {
        /// The exact requested reservation, retained without formatting it.
        requested: usize,
    },
    /// A representable SDK storage request was denied, retaining its original
    /// amount and Bytes/AdditionalElements unit. No byte conversion is made.
    StorageAllocation(filament_semantic_value::declaration::StorageRequest),
    /// The SDK's original capacity/representation failure for this request.
    /// This is not allocator denial or a caller limit.
    StorageCapacity(filament_semantic_value::declaration::StorageRequest),
    /// The original native structural/value-copy failure. Its impossible
    /// policy arm is never fabricated; allocator and capacity remain distinct.
    IdentityCopy(filament_exact::IdentityCopyError<core::convert::Infallible>),
    /// Original reservation arithmetic could not be represented.
    SizeOverflow,
    /// The original raw identity-input limit, including its actual setting,
    /// bound and u128 required count. This is not diagnostic work/retention
    /// exhaustion. The owning wire boundary supports IdentityInputBytes.
    NativeLimit(crate::diagnostic::LimitExceeded),
    /// The original caller transition refusal, including its actual constructor
    /// site and closed native cause. No JSON is reparsed to recover these data.
    Transition(filament_semantic_value::model_transition::InvalidModelTransition),
    /// The original transition-identity refusal. This native carrier has no
    /// constructor site, so projection must not invent one.
    TransitionIdentity(Box<filament_semantic_value::semantic_node::IdentityRefusal>),
    /// A native invariant fault, retaining stage, invariant and typed payloads.
    Fault(InternalFault),
    /// A kernel undefined value, retaining the original closed reason.
    KernelUndefined(Undefined),
    /// A family undefined value, retaining every catalog-owned payload field.
    FamilyUndefined(UndefinedRecord),
    /// The native controlled undefined product, moved with its original reason.
    ProjectedFamilyUndefined(
        filament_semantic_value::catalog::projection::ProjectedUndefinedRecord,
    ),
    /// A native catalog-only stop with no more specific original record.
    Stopped(CatalogCode),
    /// A native completed value was not Boolean; it was not Boolean false.
    NonBoolean,
    /// A required context is unavailable, rather than exhaustively empty.
    ContextUnavailable(DiagnosticContextUnavailable),
}


impl From<BudgetStop> for DiagnosticStop {
    #[implements("FR-226-AC-13")]
    fn from(stop: BudgetStop) -> Self {
        Self::Budget(stop)
    }
}

impl From<crate::diagnostic::DiagnosticFrameError> for DiagnosticStop {
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn from(stop: crate::diagnostic::DiagnosticFrameError) -> Self {
        match stop {
            crate::diagnostic::DiagnosticFrameError::Budget(original) => Self::Budget(original),
            crate::diagnostic::DiagnosticFrameError::Allocation { requested } => {
                Self::Allocation { requested }
            }
            crate::diagnostic::DiagnosticFrameError::SizeOverflow => Self::SizeOverflow,
            crate::diagnostic::DiagnosticFrameError::Fault(original) => Self::Fault(original),
        }
    }
}

/// The actual native cap that governed this incomplete record. An injected
/// denial's raw `limit` is preserved separately; it does not replace the cap.
/// LiveOccurrences is session policy rather than a scalar setting.
#[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
pub fn diagnostic_configured_limit(meter: &Meter, record: &Incomplete) -> u64 {
    let limits = meter.limits();
    match record.limit_kind {
        LimitKind::IntegerBits => limits.integer_bits,
        LimitKind::DecimalDigits => limits.decimal_digits,
        LimitKind::ScaleExpansion => limits.scale_expansion,
        LimitKind::TextInputBytes => limits.text_input_bytes,
        LimitKind::TextScalars => limits.text_scalars,
        LimitKind::NormalizedScalars => limits.normalized_scalars,
        LimitKind::UnitEdges => limits.unit_edges,
        LimitKind::ValueOccurrences => limits.value_occurrences,
        LimitKind::WorkUnits => limits.work_units,
        LimitKind::ResultUnits => limits.result_units,
        LimitKind::ProjectionBytes => limits.projection_bytes,
        // This is an evaluation-session policy, not a scalar grant.
        LimitKind::LiveOccurrences => record.limit,
    }
}
