// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native diagnostic stops, shared below evaluation and replay.

use super::super::BudgetStop;
use crate::diagnostic::RefusalRecord;
use filament_exact::Undefined;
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
#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use = "retain the native stop with the incomplete diagnostic stream"]
#[implements("FR-226-AC-13")]
pub enum DiagnosticStop {
    /// The original allowance denial or cancellation, including its owner data.
    Budget(BudgetStop),
    /// A catalogued refusal with its original named fields and source locus.
    Refused(RefusalRecord),
    /// A refused admission with its original ordered path and kernel cause.
    AdmissionRefused(AdmissionRecord),
    /// Admission lacked required evidence; this is not a refusal or a fault.
    AdmissionIncomplete(AdmissionRecord),
    /// A native invariant fault, retaining stage, invariant and typed payloads.
    Fault(InternalFault),
    /// A kernel undefined value, retaining the original closed reason.
    KernelUndefined(Undefined),
    /// A family undefined value, retaining every catalog-owned payload field.
    FamilyUndefined(UndefinedRecord),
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
