// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared caller authority for diagnostic applicability and cumulative usage.

use ix_trace_rs::implements;

/// One actual dispatch/settlement fact, in the caller's established settlement order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[implements("FR-100-AC-8", "FSpec-FR-331-AC-81")]
pub struct DiagnosticItemContext {
    /// The item's actual request index; indices do not establish settlement order.
    pub request_index: crate::RequestIndex,
    /// Whether the supported selected route requires this producer.
    pub applicable: bool,
    /// Whether a disposition, rather than a backend result, settled the item.
    pub disposition_settled: bool,
}

/// Actual caller grant and route facts required for contextual diagnostic reading.
#[derive(Clone, Copy, Debug)]
#[implements("FR-100-AC-8", "FSpec-FR-331-AC-81")]
pub struct DiagnosticReadContext<'a> {
    /// The explicit request-wide grant, if this request supplied one.
    pub grant: Option<&'a super::DiagnosticGrant>,
    /// Actual settled items, in actual settlement order, with no inferred sorting.
    pub items: &'a [DiagnosticItemContext],
}
