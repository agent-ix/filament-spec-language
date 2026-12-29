// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded native expansion over caller-owned packed row storage.

pub use fsl_eval_kernel::model_rows::{ModelRowArena, ModelRowError, ModelRowId};
use ix_trace_rs::implements;

use super::native_expansion::{
    range_stop, NativeExpansionError, NativeExpansionOrdinal, NativeExpansionPageState,
    NativeExpansionProviderStop, NativeExpansionRangeStop, NativeExpansionSession,
    NativeExpansionSessionPage, NativeKernelProviderFailure, NativeParentPreflightResult,
};
use super::native_ir::{
    NativeIrExportError, NativePackedLayoutView, NativePackedLayoutViewError, NativePackedRowError,
    NativeParentOrdinal, NativeParentRangeError, NativeRowOrdinal,
};
use super::{ModelSystem, NativeExpansionParent};
use crate::context::EvalContext;

/// One caller-owned packed model row in an ordered native parent stream.
#[derive(Clone, Copy, Debug)]
pub struct NativeStoredParentRow<'a> {
    /// Stable identity of this parent in the caller's ordered stream.
    pub ordinal: NativeParentOrdinal,
    /// Row handle owned by the accompanying [`ModelRowArena`].
    pub row: &'a ModelRowId,
}

/// Error while starting the next stored-parent session.
#[derive(Clone, Debug)]
pub enum NativeStoredParentStartError {
    /// The row handle did not belong to this arena or is no longer live.
    RowStorage {
        /// Parent whose row could not be read.
        parent: NativeParentOrdinal,
        /// Exact storage error returned by the shared row arena.
        error: ModelRowError,
    },
    /// A stored row did not match the bound packed-layout ABI.
    PackedRow {
        /// Parent whose packed row did not validate.
        parent: NativeParentOrdinal,
        /// Exact logical length, row stride, or padding failure.
        error: NativePackedRowError,
    },
    /// The provider returned its original typed stop for this parent.
    Expansion(NativeExpansionRangeStop),
    /// A prior session was dropped before it completed. Reopening it would
    /// enumerate the parent a second time, so this range remains closed.
    ActiveCursorWasDropped,
    /// The range already reached a terminal stop or key refusal.
    Terminal(NativeExpansionPageState),
}

/// Failure while binding a stored-parent range to one checked model layout.
#[derive(Debug)]
pub enum NativeStoredParentRangeBuildError<E> {
    /// The caller's parent ordinals were not strictly increasing.
    ParentOrder(NativeParentRangeError),
    /// The checked model's native layout export stopped or refused.
    Layout(NativeIrExportError<E>),
    /// The exported owner layout could not form the stable packed descriptor.
    PackedView(NativePackedLayoutViewError),
}

/// Result of starting the next stored parent.
pub enum NativeStoredParentSessionStart<'session, 'range, 'model> {
    /// One parent is ready for bounded page production.
    Ready(NativeStoredParentSession<'session, 'range, 'model>),
    /// No parent cursor was opened because the invariant prelude did not fit.
    Paused {
        /// Minimum output bytes required by the invariant prelude.
        required_output_bytes: u64,
        /// Minimum scratch bytes required by the invariant prelude.
        required_scratch_bytes: u64,
    },
    /// Every parent in the caller-owned range completed.
    Complete,
}

/// Ordered parent handles backed by one exact row-arena owner.
///
/// This range borrows the caller's row handles and never builds a second
/// `Vec<Vec<u8>>`. Only the active parent is borrowed for preflight; candidate
/// enumeration then proceeds through the installed native provider cursor.
pub struct NativeStoredParentRange<'rows, 'model> {
    system: &'rows ModelSystem<'model>,
    arena: &'rows ModelRowArena,
    layout: NativePackedLayoutView,
    rows: &'rows [NativeStoredParentRow<'rows>],
    parent_index: usize,
    global_base: NativeRowOrdinal,
    active: bool,
    terminal: Option<NativeStoredParentStartError>,
}

impl<'rows, 'model> NativeStoredParentRange<'rows, 'model> {
    /// Bind an ordered stored-parent range to one exact prepared model.
    ///
    /// The authoritative packed view is derived once from `system`, then
    /// retained by the range. Row ownership and padded-row shape are checked
    /// as each parent starts.
    pub fn new<E>(
        system: &'rows ModelSystem<'model>,
        arena: &'rows ModelRowArena,
        rows: &'rows [NativeStoredParentRow<'rows>],
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
        global_base: NativeRowOrdinal,
    ) -> Result<Self, NativeStoredParentRangeBuildError<E>> {
        if rows
            .windows(2)
            .any(|pair| pair[0].ordinal >= pair[1].ordinal)
        {
            return Err(NativeStoredParentRangeBuildError::ParentOrder(
                NativeParentRangeError::RowsNotStrictlyIncreasing,
            ));
        }
        let layout = system
            .native_state_layout(ctx, meter)
            .map_err(NativeStoredParentRangeBuildError::Layout)?
            .packed_view()
            .map_err(NativeStoredParentRangeBuildError::PackedView)?;
        Ok(Self {
            system,
            arena,
            layout,
            rows,
            parent_index: 0,
            global_base,
            active: false,
            terminal: None,
        })
    }

    /// Start the next parent using the installed provider and one retained
    /// candidate cursor. The row arena owner check happens before preflight;
    /// the provider's bounded preflight controls the one-parent scratch copy.
    #[implements("FR-1070-AC-1")]
    pub fn start_next_parent<'session>(
        &'session mut self,
        ctx: &'session mut EvalContext<'_>,
        invariant_output_bytes: u64,
        invariant_scratch_bytes: u64,
    ) -> Result<NativeStoredParentSessionStart<'session, 'rows, 'model>, NativeStoredParentStartError>
    {
        if let Some(terminal) = &self.terminal {
            return Err(terminal.clone());
        }
        if self.active {
            return Err(self.record_error(NativeStoredParentStartError::ActiveCursorWasDropped));
        }
        let Some(parent) = self.rows.get(self.parent_index) else {
            return Ok(NativeStoredParentSessionStart::Complete);
        };
        let parent_ordinal = parent.ordinal;
        let row = parent.row;
        let global_base = self.global_base;
        let arena = self.arena;
        let layout = &self.layout;
        let system = self.system;
        let result = arena
            .with_row(row, |packed_state| {
                layout.validate_padded_row(packed_state)?;
                Ok::<_, NativePackedRowError>(system.native_parent_preflight(
                    parent_ordinal,
                    global_base,
                    NativeExpansionParent::Packed(&packed_state[..layout.logical_byte_len]),
                    ctx,
                    invariant_output_bytes,
                    invariant_scratch_bytes,
                ))
            })
            .map_err(|error| {
                self.record_error(NativeStoredParentStartError::RowStorage {
                    parent: parent_ordinal,
                    error,
                })
            })?;
        let result = result.map_err(|error| {
            self.record_error(NativeStoredParentStartError::PackedRow {
                parent: parent_ordinal,
                error,
            })
        })?;
        let preflight = match result {
            None => {
                let error = NativeStoredParentStartError::Expansion(range_stop(
                    parent_ordinal,
                    global_base.0,
                    NativeExpansionError::Provider(NativeExpansionProviderStop {
                        ordinal: NativeExpansionOrdinal(0),
                        failure: NativeKernelProviderFailure::Backend,
                    }),
                ));
                return Err(self.record_error(error));
            }
            Some(Err(stop)) => {
                return Err(self.record_error(NativeStoredParentStartError::Expansion(
                    range_stop(parent_ordinal, global_base.0, stop),
                )));
            }
            Some(Ok(NativeParentPreflightResult::Paused {
                required_output_bytes,
                required_scratch_bytes,
            })) => {
                return Ok(NativeStoredParentSessionStart::Paused {
                    required_output_bytes,
                    required_scratch_bytes,
                });
            }
            Some(Ok(NativeParentPreflightResult::Ready(preflight))) => preflight,
        };
        let cursor_result =
            system.native_expansion_cursor(parent_ordinal, global_base, &preflight, ctx);
        let cursor = match cursor_result {
            None => {
                let error = NativeStoredParentStartError::Expansion(range_stop(
                    parent_ordinal,
                    global_base.0,
                    NativeExpansionError::Provider(NativeExpansionProviderStop {
                        ordinal: NativeExpansionOrdinal(0),
                        failure: NativeKernelProviderFailure::Backend,
                    }),
                ));
                return Err(self.record_error(error));
            }
            Some(Err(stop)) => {
                return Err(self.record_error(NativeStoredParentStartError::Expansion(stop)));
            }
            Some(Ok(cursor)) => cursor,
        };
        let Some(session) = NativeExpansionSession::new(cursor, preflight) else {
            let error = NativeStoredParentStartError::Expansion(range_stop(
                parent_ordinal,
                global_base.0,
                NativeExpansionError::Provider(NativeExpansionProviderStop {
                    ordinal: NativeExpansionOrdinal(0),
                    failure: NativeKernelProviderFailure::MalformedOutput,
                }),
            ));
            return Err(self.record_error(error));
        };
        self.active = true;
        Ok(NativeStoredParentSessionStart::Ready(
            NativeStoredParentSession {
                range: self,
                session,
                completed: false,
            },
        ))
    }

    /// Global ordinal at which the next completed parent will begin.
    #[must_use]
    pub const fn next_global_ordinal(&self) -> NativeRowOrdinal {
        self.global_base
    }

    /// Whether every parent completed successfully.
    #[must_use]
    pub fn is_complete(&self) -> bool {
        self.parent_index == self.rows.len() && self.terminal.is_none() && !self.active
    }

    fn record_error(
        &mut self,
        error: NativeStoredParentStartError,
    ) -> NativeStoredParentStartError {
        self.terminal = Some(error.clone());
        error
    }
}

/// Bounded page producer for one active stored parent.
pub struct NativeStoredParentSession<'session, 'range, 'model> {
    range: &'session mut NativeStoredParentRange<'range, 'model>,
    session: NativeExpansionSession<'session>,
    completed: bool,
}

impl NativeStoredParentSession<'_, '_, '_> {
    /// Produce one bounded ordered page from the existing provider cursor.
    /// Parent and global positions advance only when this page is `Complete`.
    pub fn next_page(
        &mut self,
        max_rows: usize,
        max_output_bytes: u64,
        max_scratch_bytes: u64,
    ) -> NativeExpansionSessionPage {
        let page = self
            .session
            .next_page(max_rows, max_output_bytes, max_scratch_bytes);
        if self.completed {
            return page;
        }
        match &page.state {
            NativeExpansionPageState::Complete => {
                self.range.global_base = page.next_global_ordinal;
                self.range.parent_index = self.range.parent_index.saturating_add(1);
                self.range.active = false;
                self.completed = true;
            }
            NativeExpansionPageState::CompleteWithKeyError(_)
            | NativeExpansionPageState::Stopped(_) => {
                self.range.terminal = Some(match &page.state {
                    NativeExpansionPageState::Stopped(stop) => {
                        NativeStoredParentStartError::Expansion(stop.clone())
                    }
                    terminal => NativeStoredParentStartError::Terminal(terminal.clone()),
                });
                self.range.active = false;
                self.completed = true;
            }
            NativeExpansionPageState::More | NativeExpansionPageState::Paused { .. } => {}
        }
        page
    }
}
