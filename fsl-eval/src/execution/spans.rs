// SPDX-License-Identifier: AGPL-3.0-or-later
//! Partition the reached scalar entries of a checked body into paid spans.

use filament_exact::accounting_v2::{
    AdmissionResult, Cursor, EventDescriptor, EventKind, EventLocus,
};
use fsl_foundation::budget::SearchPolicy;
use ix_trace_rs::implements;

/// Tracks span boundaries in one checked body.
///
/// The evaluator feeds scalar entries in checked order before folding, and
/// ends a span at its reached control, call and traversal boundaries. This
/// cursor stores checked positions and a span width. The caller owns the
/// logical grant, global ordinal and cancellation descriptor.
pub struct CheckedSpanCursor<L> {
    first: Option<L>,
    remaining: u8,
}

impl CheckedSpanCursor<EventLocus> {
    /// Admit a scalar entry through the caller's selected Exact cursor.
    ///
    /// The evaluator gives the fixed cancellation descriptor before beginning
    /// the span. Entries in an already admitted span do not need a new grant.
    ///
    /// # Errors
    /// Exact's typed refusal if the entry needs a fresh span grant.
    pub fn enter_with_grant(
        &mut self,
        cursor: &mut Cursor<'_>,
        entry: &EventLocus,
        next_pending: impl FnOnce() -> EventDescriptor,
    ) -> Result<(), AdmissionResult> {
        self.enter(entry, |site| {
            super::grants::grant_unit(
                cursor,
                EventKind::Span,
                site.clone(),
                next_pending(),
                Vec::new(),
            )
        })
    }
}

impl<L> CheckedSpanCursor<L> {
    const MAX_ENTRIES: u8 = 64;

    /// Start tracking an expression or callable's spans for the selected
    /// accounting policy. The first span uses the checked body root.
    pub fn for_body(policy: SearchPolicy, root: L) -> Option<Self> {
        match policy {
            SearchPolicy::V1 => None,
            SearchPolicy::Successor => Some(Self {
                first: Some(root),
                remaining: 0,
            }),
        }
    }

    /// Admit the next reached scalar entry before taking its effect.
    ///
    /// A new span requests one grant. The first span uses the body root;
    /// subsequent spans use the entry that reaches the boundary. A denial
    /// leaves the span cursor at the first unpaid entry.
    ///
    /// # Errors
    /// The caller's stop if it cannot grant the new span.
    #[implements("FR-262-AC-16")]
    pub fn enter<E>(
        &mut self,
        entry: &L,
        grant: impl FnOnce(&L) -> Result<(), E>,
    ) -> Result<(), E> {
        if self.remaining == 0 {
            grant(self.first.as_ref().unwrap_or(entry))?;
            self.first = None;
            self.remaining = Self::MAX_ENTRIES;
        }
        self.remaining -= 1;
        Ok(())
    }

    /// End the current span before a checked branch decision, call or
    /// traversal. Resume feeds the first reached entry of the continuation.
    pub fn end(&mut self) {
        self.remaining = 0;
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    #[test]
    #[trace("FR-262-AC-16")]
    fn span_sixty_five_needs_a_grant_at_its_own_entry() {
        let mut spans = CheckedSpanCursor::for_body(SearchPolicy::Successor, 0).expect("v2 spans");
        let mut paid = Vec::new();
        for entry in 1..=64 {
            spans
                .enter(&entry, |site| {
                    paid.push(*site);
                    Ok::<(), ()>(())
                })
                .expect("the first span fits");
        }
        assert_eq!(paid, [0]);
        assert_eq!(spans.enter(&65, |site| Err(*site)), Err(65));
        spans
            .enter(&65, |site| {
                paid.push(*site);
                Ok::<(), ()>(())
            })
            .expect("the second span now fits");
        assert_eq!(paid, [0, 65]);
    }

    #[test]
    #[trace("FR-262-AC-16")]
    fn selected_continuation_begins_a_span_at_its_first_entry() {
        assert!(CheckedSpanCursor::for_body(SearchPolicy::V1, 0).is_none());

        let mut spans = CheckedSpanCursor::for_body(SearchPolicy::Successor, 0).expect("v2 spans");
        let mut entries = Vec::new();
        spans
            .enter(&1, |site| {
                entries.push(*site);
                Ok::<(), ()>(())
            })
            .expect("the condition fits");
        spans.end();

        let result = spans.enter(&20, |site| Err(*site));
        assert_eq!(result, Err(20));
        assert_eq!(entries, [0]);
    }
}
