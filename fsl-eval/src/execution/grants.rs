// SPDX-License-Identifier: AGPL-3.0-or-later
//! Successor execution checkpoints whose work is defined by FSL.

use filament_exact::accounting_v2::{
    AdmissionResult, Cursor, EventDescriptor, EventKind, EventLocus, GrantRequest, SizeIncrement,
};
use filament_exact::LimitKind;
use ix_trace_rs::implements;

/// Fund the reached checked application on the caller's execution cursor.
/// The scheduler checks live occurrences after this grant and before binding.
///
/// # Errors
/// Exact's typed refusal of the grant.
#[implements("FR-262-AC-17")]
pub fn grant_application(
    cursor: &mut Cursor<'_>,
    site: EventLocus,
    next_pending: EventDescriptor,
) -> Result<(), AdmissionResult> {
    grant_unit(
        cursor,
        EventKind::FunctionCall,
        site,
        next_pending,
        Vec::new(),
    )
}

/// Admit linked candidate size and a unit of dispatch work in that order.
/// The selected application has its own grant. When the reference scan
/// exceeds its ordinary envelope, its bulk grants also precede selection.
///
/// # Errors
/// Exact's typed refusal of the grant.
#[implements("FR-262-AC-17")]
pub fn grant_dispatch(
    cursor: &mut Cursor<'_>,
    site: EventLocus,
    next_pending: EventDescriptor,
    candidate_count: u64,
) -> Result<(), AdmissionResult> {
    grant_unit(
        cursor,
        EventKind::Dispatch,
        site,
        next_pending,
        vec![SizeIncrement {
            kind: LimitKind::ValueOccurrences,
            amount: candidate_count,
        }],
    )
}

/// Fund the reached input occurrence of a checked collection traversal.
/// Constructor and traversal hooks for one occurrence share this grant.
///
/// # Errors
/// Exact's typed refusal of the grant.
#[implements("FR-046-AC-10")]
pub fn grant_visit(
    cursor: &mut Cursor<'_>,
    site: EventLocus,
    next_pending: EventDescriptor,
) -> Result<(), AdmissionResult> {
    grant_unit(
        cursor,
        EventKind::CollectionVisit,
        site,
        next_pending,
        Vec::new(),
    )
}

pub(super) fn grant_unit(
    cursor: &mut Cursor<'_>,
    kind: EventKind,
    site: EventLocus,
    next_pending: EventDescriptor,
    sizes: Vec<SizeIncrement>,
) -> Result<(), AdmissionResult> {
    let stream_ordinal = cursor.pending().stream_ordinal;
    let result = cursor.grant(GrantRequest {
        event: EventDescriptor {
            kind,
            stream_ordinal,
            phase_block: None,
            locus: site,
        },
        next_pending,
        work: 1,
        results: 0,
        projection: 0,
        sizes,
    });
    match result {
        AdmissionResult::Granted(_) => Ok(()),
        stop @ (AdmissionResult::Denied(_)
        | AdmissionResult::Cancelled(_)
        | AdmissionResult::Invalid(_)) => Err(stop),
    }
}
