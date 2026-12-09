// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native protocol data shared by source and admitted-package evaluation.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use filament_exact::{NodeKey, Value};
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

use crate::budget::DiagnosticStop;
use crate::diagnostic::CatalogCode;

/// The actual caller frame supplied to one native protocol expression.
///
/// Origin metadata accompanies values; this record authenticates nothing.
/// Slot identities and unavailability come from the admitted program and its
/// producer data, never from matching reference values or populations.
pub struct ProtocolFrame<Origins> {
    /// Values in the program's native local-slot order.
    pub frame: Vec<Option<Value>>,
    /// The existing native reference-origin metadata beside each root value.
    pub reference_origins: Vec<Origins>,
    /// Explicit unavailable roots, consulted only when the expression reads one.
    pub unavailable: BTreeMap<usize, (NodeKey, CatalogCode)>,
    /// The actual admitted binder identity of each caller slot.
    pub binder_slots: BTreeMap<usize, NodeKey>,
}

/// One original native evaluation, before Boolean or value adapters erase data.
///
/// Completing an expression says nothing about warning-frontier completion.
/// Consumers must fund any additional retention of these values and origins.
/// This is native data, with no private wire encoding or evaluator-owned field.
#[derive(Debug)]
#[implements("FR-226-AC-16")]
// `Stopped` carries the original public typed cause inline; boxing it would
// change every producer and consumer of this evaluator result.
#[allow(clippy::large_enum_variant)]
pub enum DiagnosticEvaluation<Origins> {
    /// The actual value and the origins propagated by that same evaluation.
    Completed {
        /// The native value, without a copy or identity change.
        value: Value,
        /// Original native origins; no origin is inferred for an unseeded value.
        origins: Origins,
    },
    /// A typed native stop, distinct from a completed Boolean false.
    Stopped {
        /// The original structured cause, before any Boolean adapter.
        cause: DiagnosticStop,
        /// The actual semantic expression position, when the evaluator has one.
        location: Option<ExpressionLocation>,
        /// The actual checked occurrence, when admitted point data supplies one.
        locus: Option<OccurrenceKey>,
    },
    /// The ORIGINAL native family-owned refusal cause by move.
    /// Catalog payload projection is separate; no getter/record clone runs
    /// after the native stop merely to finalize this original result.
    FamilyRefused {
        /// The same native box returned by the family.
        cause: Box<dyn filament_semantic_value::catalog::CatalogCoded>,
        /// The detecting native expression position, if present.
        location: Option<ExpressionLocation>,
        /// The already-prepared genuine native occurrence, if present.
        locus: Option<OccurrenceKey>,
    },
    /// The ORIGINAL native family-owned undefined cause by move.
    /// Catalog payload projection is separate; no getter/record clone runs
    /// after the native stop merely to finalize this original result.
    FamilyUndefined {
        /// The same native box returned by the family.
        cause: Box<dyn filament_semantic_value::catalog::UndefinedCoded>,
        /// The detecting native expression position, if present.
        location: Option<ExpressionLocation>,
        /// The already-prepared genuine native occurrence, if present.
        locus: Option<OccurrenceKey>,
    },
    /// The ORIGINAL native family-owned semantic incomplete cause by move.
    /// Catalog payload projection is separate; no getter/record clone runs
    /// after the native stop merely to finalize this original result.
    FamilyIncomplete {
        /// The same native box returned by the family.
        cause: Box<dyn filament_semantic_value::incomplete::IncompleteCoded>,
        /// The detecting native expression position, if present.
        location: Option<ExpressionLocation>,
        /// The already-prepared genuine native occurrence, if present.
        locus: Option<OccurrenceKey>,
    },
    /// A lazy read reached an explicitly unavailable caller source.
    ///
    /// The producer resolves this against its actual dependency state; an
    /// exhaustive empty producer is distinct from an unvisited dependency.
    Unavailable {
        /// The actual native local slot that detected this unavailable read.
        /// The supplying producer can resolve its existing state directly;
        /// no key search or charged projection runs after the native stop.
        slot: usize,
        /// The original supplied binder, not an inferred dependency.
        binder: NodeKey,
        /// The original supplied unavailability code.
        cause: CatalogCode,
        /// The native read position, if present in the admitted expression.
        location: Option<ExpressionLocation>,
    },
}

/// The original refusal of trusted native protocol-frame preparation.
///
/// This carrier is shared below the evaluator and its model consumers. It
/// retains native data without rendering a diagnostic, identifying an external
/// argument or replacing storage exhaustion with an invariant fault.
#[derive(Clone, Debug, Eq, PartialEq)]
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub enum DiagnosticFrameError {
    /// The unchanged request-owned retained-storage, work or cancellation stop.
    Budget(crate::budget::BudgetStop),
    /// A representable reservation was refused by the native allocator.
    Allocation {
        /// The exact requested byte count of that reservation.
        requested: usize,
    },
    /// Reservation or traversal arithmetic cannot be represented.
    SizeOverflow,
    /// The actual native invariant and its typed payloads.
    Fault(filament_semantic_value::catalog::InternalFault),
}
