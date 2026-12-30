// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded native expansion over caller-owned packed row storage.

pub use fsl_eval_kernel::model_rows::{ModelRowArena, ModelRowError, ModelRowId};
use ix_trace_rs::implements;

use super::native_expansion::{
    range_stop, NativeCandidateOriginDelta, NativeExpansionCandidate,
    NativeExpansionCandidateDisposition, NativeExpansionError, NativeExpansionOrdinal,
    NativeExpansionPageEvent, NativeExpansionPageState, NativeExpansionProviderStop,
    NativeExpansionRangeStop, NativeExpansionSession, NativeExpansionSessionPage,
    NativeKernelProviderFailure, NativeParentPreflightResult, NativeTransitionKeyError,
    NativeTransitionKeyOutcome,
};
use super::native_ir::{
    NativeInvariantOutcome, NativeIrExportError, NativePackedLayoutViewError,
    NativePackedRowError, NativePackedRowShape, NativeParentOrdinal, NativeParentRangeError,
    NativeRowOrdinal, NativeStateLayout, NativeValueDomain,
};
use super::{
    ModelSimState, ModelSystem, NativeExpansionParent, NativeKeyProjection, NativePostKeyOutcome,
};
use crate::context::EvalContext;
use fsl_semantics::model::object_environment::{ReferenceOriginIndices, ReferenceOriginWrites};
mod adoption;
pub use adoption::{NativeAdoptionError, NativeCandidateId};

use std::alloc::Layout;
use std::ops::Deref;
use std::sync::Arc;

/// One caller-owned packed model row in an ordered native parent stream.
#[derive(Clone, Debug)]
pub struct NativeStoredParentRow {
    /// Stable identity of this parent in the caller's ordered stream.
    ordinal: NativeParentOrdinal,
    owner: Arc<()>,
    /// Row handle owned by the accompanying [`ModelRowArena`].
    row: ModelRowId,
    origin_custody: Option<triomphe::Arc<NativeStoredParentOriginCustody>>,
}

/// Exact native provenance roots paired with one owner-validated packed row.
///
/// This sidecar is absent for reference-free states. It holds the original
/// indices and exact write mask; it does not encode source occurrences or
/// derive provenance from packed values.
#[derive(Debug)]
pub struct NativeStoredParentOriginCustody {
    owner: Arc<()>,
    parent: NativeParentOrdinal,
    row: ModelRowId,
    indices: ReferenceOriginIndices,
    writes: Option<Arc<ReferenceOriginWrites>>,
}

impl NativeStoredParentOriginCustody {
    /// Parent whose packed row was paired with these exact origin roots.
    #[must_use]
    pub const fn parent(&self) -> NativeParentOrdinal {
        self.parent
    }

    /// Original native reference-origin indices for this parent.
    #[must_use]
    pub fn indices(&self) -> &ReferenceOriginIndices {
        &self.indices
    }

    /// Exact native per-field write/shadow mask, when present.
    #[must_use]
    pub fn writes(&self) -> Option<&Arc<ReferenceOriginWrites>> {
        self.writes.as_ref()
    }
}

impl NativeStoredParentRow {
    /// Position assigned by the ordered parent owner.
    #[must_use]
    pub const fn ordinal(&self) -> NativeParentOrdinal {
        self.ordinal
    }

    /// Inject a raw handle for malformed-row and provider fixture controls.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn product_test_raw(
        system: &ModelSystem<'_>,
        ordinal: NativeParentOrdinal,
        row: &ModelRowId,
    ) -> Self {
        Self {
            owner: system.observation_owner.clone(),
            ordinal,
            row: row.clone(),
            origin_custody: None,
        }
    }

    /// Pack and insert this exact model state into `arena`, retaining its
    /// origin custody, if any. The sidecar and row identity are created in the
    /// same operation; arbitrary existing equal-byte rows cannot be paired
    /// with a different state's origins.
    pub fn from_model_state<E>(
        ordinal: NativeParentOrdinal,
        arena: &ModelRowArena,
        system: &ModelSystem<'_>,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Self, NativeStoredParentOriginError<E>> {
        if !state.admitted_by(&system.observation_owner) {
            return Err(NativeStoredParentOriginError::ModelMismatch);
        }
        let checked_layout = system
            .native_state_layout(ctx, meter)
            .map_err(NativeStoredParentOriginError::Layout)?;
        let layout = checked_layout
            .packed_view()
            .map_err(NativeStoredParentOriginError::PackedView)?;
        let packed = system
            .pack_state(state, ctx)
            .map_err(NativeStoredParentOriginError::Pack)?
            .ok_or(NativeStoredParentOriginError::UnpackableState)?;
        let row = packed
            .with_row_bytes(|bytes| {
                let logical = bytes.get(..layout.logical_byte_len).ok_or(
                    NativeStoredParentOriginError::PackedRow(NativePackedRowError::LogicalLength {
                        expected: layout.logical_byte_len,
                        actual: bytes.len(),
                    }),
                )?;
                let padded = layout
                    .pad_logical_row(logical)
                    .map_err(NativeStoredParentOriginError::PackedRow)?;
                arena
                    .intern(&padded)
                    .map_err(NativeStoredParentOriginError::RowStorage)
            })
            .map_err(NativeStoredParentOriginError::PackedRowStorage)??;
        let origin_custody = if !layout_has_reference_fields(&checked_layout) {
            None
        } else if let Some((indices, writes)) = state.origin_custody() {
            let indices = indices.clone();
            let writes = writes.cloned();
            let requested = origin_sidecar_allocation_bytes();
            Some(
                triomphe::Arc::try_new(NativeStoredParentOriginCustody {
                    owner: system.observation_owner.clone(),
                    parent: ordinal,
                    row: row.clone(),
                    indices,
                    writes,
                })
                .map_err(|_| {
                    NativeStoredParentOriginError::OriginStorage(
                        crate::simulation::ExpansionFailure::allocation(requested),
                    )
                })?,
            )
        } else {
            None
        };
        Ok(Self {
            owner: system.observation_owner.clone(),
            ordinal,
            row,
            origin_custody,
        })
    }

    /// Owner-validated packed row in this exact row arena.
    #[must_use]
    pub const fn row(&self) -> &ModelRowId {
        &self.row
    }
}

/// Failure while pairing a stored row with native provenance custody.
#[derive(Debug)]
pub enum NativeStoredParentOriginError<E> {
    /// The state was never admitted by this prepared model.
    ModelMismatch,
    /// Exporting the exact system-owned checked state layout stopped.
    Layout(NativeIrExportError<E>),
    /// The checked layout could not form its packed descriptor.
    PackedView(NativePackedLayoutViewError),
    /// Packing the state stopped or refused under the supplied evaluation context.
    Pack(crate::simulation::ExpansionFailure),
    /// The state has no admitted finite packed layout.
    UnpackableState,
    /// The state-owned packed row could not be borrowed.
    PackedRowStorage(ModelRowError),
    /// The logical native state row could not be padded to its checked ABI.
    PackedRow(NativePackedRowError),
    /// Interning the newly packed state row into the supplied arena failed.
    RowStorage(ModelRowError),
    /// The one sidecar allocation failed.
    OriginStorage(crate::simulation::ExpansionFailure),
}

fn origin_sidecar_allocation_bytes() -> usize {
    shared_allocation_bytes::<NativeStoredParentOriginCustody>()
}

fn shared_allocation_bytes<T>() -> usize {
    Layout::new::<std::sync::atomic::AtomicUsize>()
        .extend(Layout::new::<T>())
        .map(|(layout, _)| layout.pad_to_align().size())
        .unwrap_or(usize::MAX)
}

fn layout_has_reference_fields(layout: &NativeStateLayout) -> bool {
    fn domain_has_references(domain: &NativeValueDomain) -> bool {
        match domain {
            NativeValueDomain::Reference { .. } => true,
            NativeValueDomain::Optional { inner, .. } => domain_has_references(inner),
            _ => false,
        }
    }

    layout
        .objects
        .iter()
        .flat_map(|object| &object.variants)
        .flat_map(|variant| &variant.fields)
        .any(|field| domain_has_references(&field.domain))
}

fn candidate_global_ordinal(
    base: NativeRowOrdinal,
    local: NativeExpansionOrdinal,
) -> Option<NativeRowOrdinal> {
    base.0.checked_add(local.0).map(NativeRowOrdinal)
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
    /// The private origin sidecar no longer names this exact parent row pair.
    OriginCustodyMismatch {
        /// Parent whose row/sidecar pairing failed.
        parent: NativeParentOrdinal,
    },
    /// Parent belongs to another prepared model even if the layout is identical.
    ModelMismatch {
        /// Rejected parent in the input stream.
        parent: NativeParentOrdinal,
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
    /// The checked layout's row dimensions could not be represented.
    PackedShape(NativePackedLayoutViewError),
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
    layout: NativePackedRowShape,
    rows: &'rows [NativeStoredParentRow],
    parent_index: usize,
    global_base: NativeRowOrdinal,
    active: bool,
    terminal: Option<NativeStoredParentStartError>,
}

impl<'rows, 'model> NativeStoredParentRange<'rows, 'model> {
    /// Bind an ordered stored-parent range to one exact prepared model.
    ///
    /// Only allocation-free packed row dimensions are retained. The full
    /// shared identity descriptor is built lazily by an explicitly requested
    /// verifier under its own caller-owned meter.
    pub fn new<E>(
        system: &'rows ModelSystem<'model>,
        arena: &'rows ModelRowArena,
        rows: &'rows [NativeStoredParentRow],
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
            .packed_row_shape()
            .map_err(NativeStoredParentRangeBuildError::PackedShape)?;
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
        self.start_next_parent_inner(ctx, None, invariant_output_bytes, invariant_scratch_bytes)
    }

    /// Start the next parent with one bounded observer callback for selected
    /// checked precondition/postcondition clauses. The stored row arena and
    /// provider cursor remain the sole owners of packed bytes and ordinals.
    pub fn start_next_parent_with_observer<'session>(
        &'session mut self,
        ctx: &'session mut EvalContext<'_>,
        observer: &'session mut dyn crate::simulation::NativeCandidatePhaseObserver,
        invariant_output_bytes: u64,
        invariant_scratch_bytes: u64,
    ) -> Result<NativeStoredParentSessionStart<'session, 'rows, 'model>, NativeStoredParentStartError>
    {
        self.start_next_parent_inner(
            ctx,
            Some(observer),
            invariant_output_bytes,
            invariant_scratch_bytes,
        )
    }

    fn start_next_parent_inner<'session>(
        &'session mut self,
        ctx: &'session mut EvalContext<'_>,
        observer: Option<&'session mut dyn crate::simulation::NativeCandidatePhaseObserver>,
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
        if !Arc::ptr_eq(&parent.owner, &self.system.observation_owner) {
            return Err(
                self.record_error(NativeStoredParentStartError::ModelMismatch {
                    parent: parent_ordinal,
                }),
            );
        }
        let row = &parent.row;
        let origin_custody = parent.origin_custody.clone();
        if let Some(custody) = &parent.origin_custody {
            if custody.parent != parent_ordinal
                || &custody.row != row
                || !Arc::ptr_eq(&custody.owner, &self.system.observation_owner)
            {
                return Err(self.record_error(
                    NativeStoredParentStartError::OriginCustodyMismatch {
                        parent: parent_ordinal,
                    },
                ));
            }
        }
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
                    NativeExpansionParent::Packed(&packed_state[..layout.logical_byte_len()]),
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
                return Err(self.record_error(NativeStoredParentStartError::Expansion(stop)));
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
        let cursor_result = match observer {
            Some(observer) => system.native_expansion_cursor_with_observer(
                parent_ordinal,
                global_base,
                &preflight,
                ctx,
                observer,
            ),
            None => system.native_expansion_cursor(parent_ordinal, global_base, &preflight, ctx),
        };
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
                return Err(self.record_error(NativeStoredParentStartError::Expansion(
                    range_stop(parent_ordinal, global_base.0, stop),
                )));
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
                source_row: row.clone(),
                range: self,
                session,
                global_base,
                origin_custody,
                completed: false,
                pending_pages: Vec::new(),
                pending_rows: 0,
                pending_output_bytes: 0,
                pending_scratch_bytes: 0,
                collect_terminal_error: None,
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
    source_row: ModelRowId,
    range: &'session mut NativeStoredParentRange<'range, 'model>,
    session: NativeExpansionSession<'session>,
    global_base: NativeRowOrdinal,
    origin_custody: Option<triomphe::Arc<NativeStoredParentOriginCustody>>,
    completed: bool,
    pending_pages: Vec<NativeStoredParentSessionPage>,
    pending_rows: usize,
    pending_output_bytes: u64,
    pending_scratch_bytes: u64,
    collect_terminal_error: Option<NativeStoredParentCollectError>,
}

/// All bounded pages for one parent, retained until its provider cursor completes.
/// A stopped parent never produces this value, so callers cannot publish a
/// partial parent's discoveries accidentally.
#[derive(Debug)]
pub struct NativeCompletedStoredParent {
    pages: Vec<NativeStoredParentSessionPage>,
    rows: usize,
    output_bytes: u64,
    scratch_bytes: u64,
}

/// Failure while settling one completed parent's successor keys in original order.
#[derive(Debug)]
pub enum NativeCompletedSuccessorError<E> {
    /// The emitted transition key was refused before the post-state key ran.
    TransitionRefused(fsl_foundation::diagnostic::EncodingRefusal),
    /// Transition-key construction stopped under the original model context.
    TransitionStop(NativeExpansionError),
    /// The post-state key was outside its admitted encoding domain or size.
    PostKeyRefused(fsl_foundation::diagnostic::EncodingRefusal),
    /// Post-state key construction stopped under the original model context.
    PostKeyStop(crate::simulation::StateKeyError),
    /// The page no longer validates the candidate against its owner/context.
    Page(NativeAdoptionError),
    /// Candidate events were not strictly ordered by global ordinal.
    CandidateOrder {
        previous: NativeRowOrdinal,
        next: NativeRowOrdinal,
    },
    /// The caller's discovery/adoption callback failed.
    Consumer(E),
}

impl NativeCompletedStoredParent {
    /// Pages in the provider's original order. Candidate references remain
    /// bound to these live pages for post-key projection and adoption.
    #[must_use]
    pub fn pages(&self) -> &[NativeStoredParentSessionPage] {
        &self.pages
    }

    /// Number of retained invariant and candidate event rows.
    #[must_use]
    pub const fn rows(&self) -> usize {
        self.rows
    }

    /// Sum of producer-reported output bytes for the retained pages.
    #[must_use]
    pub const fn output_bytes(&self) -> u64 {
        self.output_bytes
    }

    /// Sum of producer-reported scratch bytes for the completed parent.
    #[must_use]
    pub const fn scratch_bytes(&self) -> u64 {
        self.scratch_bytes
    }

    /// Resolve successful successor keys in original candidate order. For
    /// each row, the transition identity settles before its projected
    /// post-state key. The callback runs only after complete expansion and
    /// while the originating page remains alive, so it can perform borrowed
    /// membership and owner-checked adoption without replaying the cursor.
    #[implements("FR-1097-AC-9")]
    pub fn settle_successor_keys<E>(
        &self,
        system: &ModelSystem<'_>,
        ctx: &EvalContext<'_>,
        mut visit_invariant: impl FnMut(
            &NativeStoredParentSessionPage,
            &NativeInvariantOutcome,
        ) -> Result<(), E>,
        mut visit: impl FnMut(
            &NativeStoredParentSessionPage,
            &NativeExpansionCandidate,
            Arc<[u8]>,
            NativeKeyProjection,
        ) -> Result<(), E>,
    ) -> Result<(), NativeCompletedSuccessorError<E>> {
        for page in &self.pages {
            for event in &page.events {
                if let NativeExpansionPageEvent::Invariant(outcome) = event {
                    visit_invariant(page, outcome)
                        .map_err(NativeCompletedSuccessorError::Consumer)?;
                }
            }
        }
        let mut previous = None;
        for page in &self.pages {
            for event in &page.events {
                let NativeExpansionPageEvent::Candidate(candidate) = event else {
                    continue;
                };
                if let Some(ordinal) = previous {
                    if ordinal >= candidate.global_ordinal {
                        return Err(NativeCompletedSuccessorError::CandidateOrder {
                            previous: ordinal,
                            next: candidate.global_ordinal,
                        });
                    }
                }
                previous = Some(candidate.global_ordinal);
                if candidate.disposition != NativeExpansionCandidateDisposition::Successor {
                    continue;
                }
                let transition_key = match candidate.transition_key.as_ref() {
                    Some(NativeTransitionKeyOutcome::Encoded(bytes)) => Arc::clone(bytes),
                    Some(NativeTransitionKeyOutcome::Refused(refusal)) => {
                        return Err(NativeCompletedSuccessorError::TransitionRefused(
                            refusal.clone(),
                        ));
                    }
                    Some(NativeTransitionKeyOutcome::DeferredStop(stop)) => {
                        return Err(NativeCompletedSuccessorError::TransitionStop(stop.clone()));
                    }
                    None => system
                        .native_transition_key_for_candidate(candidate, ctx)
                        .map_err(|error| match error {
                            NativeTransitionKeyError::Encoding(refusal) => {
                                NativeCompletedSuccessorError::TransitionRefused(refusal)
                            }
                            NativeTransitionKeyError::Stop(stop) => {
                                NativeCompletedSuccessorError::TransitionStop(stop)
                            }
                        })?,
                };
                let post_key = match page
                    .post_key(system, candidate, ctx)
                    .map_err(NativeCompletedSuccessorError::Page)?
                {
                    NativePostKeyOutcome::Encoded(key) | NativePostKeyOutcome::Projected(key) => {
                        key
                    }
                    NativePostKeyOutcome::Refused(refusal) => {
                        return Err(NativeCompletedSuccessorError::PostKeyRefused(refusal));
                    }
                    NativePostKeyOutcome::DeferredStop(stop) => {
                        return Err(NativeCompletedSuccessorError::PostKeyStop(stop));
                    }
                };
                visit(page, candidate, transition_key, post_key)
                    .map_err(NativeCompletedSuccessorError::Consumer)?;
            }
        }
        Ok(())
    }
}

/// Result of asking a stored-parent cursor to reach a page boundary or completion.
#[derive(Debug)]
pub enum NativeStoredParentCollect {
    /// Every event page for this parent is retained and may now be settled.
    Complete(NativeCompletedStoredParent),
    /// The next candidate was not advanced; retry with these page allowances.
    Paused {
        /// Minimum row allowance for the next event.
        required_rows: usize,
        /// Minimum output-byte allowance for the next event.
        required_output_bytes: u64,
        /// Minimum scratch-byte allowance for the next event.
        required_scratch_bytes: u64,
    },
}

/// Failure while retaining all pages for an atomic parent commit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeStoredParentCollectError {
    /// The producer stopped; all previously retained pages were discarded.
    Stopped(NativeExpansionRangeStop),
    /// The total row cap would be exceeded.
    RowLimit { limit: usize, requested: usize },
    /// The total output-byte cap would be exceeded.
    OutputLimit { limit: u64, requested: u64 },
    /// The total scratch-byte cap would be exceeded.
    ScratchLimit { limit: u64, requested: u64 },
    /// Page bookkeeping could not be allocated.
    Allocation,
    /// This session already returned its completed parent pages.
    AlreadyCompleted,
}

/// One bounded stored-parent page and its optional exact parent origin roots.
///
/// The sidecar is carried once per page rather than copied into every
/// candidate event. The existing candidate `writes` list is the ordered
/// per-field delta for each event. Reference-free parents carry `None`.
#[derive(Debug)]
pub struct NativeStoredParentSessionPage {
    model: Option<Arc<super::native_ir::NativeModelIr>>,
    source_row: ModelRowId,
    owner: Arc<()>,
    shape: NativePackedRowShape,
    session_id: u64,
    page: NativeExpansionSessionPage,
    global_base: NativeRowOrdinal,
    origin_custody: Option<triomphe::Arc<NativeStoredParentOriginCustody>>,
}

/// Ordered native origin deltas for one stored-parent event page.
#[derive(Debug)]
pub struct NativeCandidateOriginDeltaPage {
    session_id: u64,
    page_index: u128,
    parent: NativeParentOrdinal,
    deltas: Vec<NativeCandidateOriginDelta>,
}

impl NativeCandidateOriginDeltaPage {
    /// Parent identity shared by all candidate origin deltas in this page.
    #[must_use]
    pub const fn parent(&self) -> NativeParentOrdinal {
        self.parent
    }

    /// One exact origin delta per reference-bearing candidate write event.
    #[must_use]
    pub fn deltas(&self) -> &[NativeCandidateOriginDelta] {
        &self.deltas
    }
}

/// Failure while exporting producer-owned candidate origin deltas.
#[derive(Debug)]
pub enum NativeCandidateOriginDeltaPageError<E> {
    /// Re-export of the actual bound model stopped.
    ModelExport(NativeIrExportError<E>),
    /// The bound model no longer has a finite native representation.
    MissingModel,
    /// The page and its parent sidecar disagree.
    ParentMismatch,
    /// A candidate did not carry the actual bound checked model/layout.
    CandidateModelMismatch(NativeRowOrdinal),
    /// Candidate ordinals were duplicated or reordered within this page.
    CandidateOrdinalOrder(NativeRowOrdinal),
    /// The exact parent base plus local ordinal overflows the global domain.
    CandidateGlobalOrdinalOverflow(NativeExpansionOrdinal),
    /// A candidate ordinal falls beyond the page cursor's next local position.
    CandidateOrdinalOutsidePage(NativeExpansionOrdinal),
    /// A candidate's range-global ordinal does not equal base plus local ordinal.
    CandidateGlobalOrdinalMismatch {
        /// Parent-local candidate occurrence.
        local: NativeExpansionOrdinal,
        /// Global ordinal implied by the page cursor.
        expected: NativeRowOrdinal,
        /// Global ordinal carried by the candidate.
        actual: NativeRowOrdinal,
    },
    /// A write-bearing successor did not produce its native origin delta.
    MissingDelta(NativeRowOrdinal),
    /// Delta construction or allocation failed.
    Storage(crate::simulation::ExpansionFailure),
}

impl NativeStoredParentSessionPage {
    /// Parent origin sidecar shared by all candidate events on this page.
    #[must_use]
    pub fn origin_custody(&self) -> Option<&NativeStoredParentOriginCustody> {
        self.origin_custody.as_deref()
    }

    /// Compute one checked native origin delta for each reference-bearing
    /// successor candidate on this page. The installed IR owner is checked
    /// before any private layout selectors are used. Pages without parent
    /// custody return `None` without allocating delta storage.
    pub fn candidate_origin_deltas<E>(
        &self,
        system: &ModelSystem<'_>,
        ctx: &EvalContext<'_>,
        _meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<NativeCandidateOriginDeltaPage>, NativeCandidateOriginDeltaPageError<E>>
    {
        let Some(custody) = self.origin_custody.as_ref() else {
            return Ok(None);
        };
        if custody.parent != self.page.parent
            || !Arc::ptr_eq(&self.owner, &system.observation_owner)
        {
            return Err(NativeCandidateOriginDeltaPageError::ParentMismatch);
        }
        let mut delta_count = 0_usize;
        let mut last_local = None;
        let mut last_global = None;
        for event in &self.page.events {
            let NativeExpansionPageEvent::Candidate(candidate) = event else {
                continue;
            };
            if candidate.parent != self.page.parent {
                return Err(NativeCandidateOriginDeltaPageError::ParentMismatch);
            }
            if self
                .model
                .as_ref()
                .is_none_or(|model| !Arc::ptr_eq(model, &candidate.model))
            {
                return Err(NativeCandidateOriginDeltaPageError::CandidateModelMismatch(
                    candidate.global_ordinal,
                ));
            }
            if candidate.ordinal.0 >= self.page.next_local_ordinal.0 {
                return Err(
                    NativeCandidateOriginDeltaPageError::CandidateOrdinalOutsidePage(
                        candidate.ordinal,
                    ),
                );
            }
            let expected_global = candidate_global_ordinal(self.global_base, candidate.ordinal)
                .ok_or(
                    NativeCandidateOriginDeltaPageError::CandidateGlobalOrdinalOverflow(
                        candidate.ordinal,
                    ),
                )?;
            if candidate.global_ordinal != expected_global {
                return Err(
                    NativeCandidateOriginDeltaPageError::CandidateGlobalOrdinalMismatch {
                        local: candidate.ordinal,
                        expected: expected_global,
                        actual: candidate.global_ordinal,
                    },
                );
            }
            if last_local.is_some_and(|last| last >= candidate.ordinal.0)
                || last_global.is_some_and(|last| last >= candidate.global_ordinal.0)
            {
                return Err(NativeCandidateOriginDeltaPageError::CandidateOrdinalOrder(
                    candidate.global_ordinal,
                ));
            }
            last_local = Some(candidate.ordinal.0);
            last_global = Some(candidate.global_ordinal.0);
            if candidate.disposition
                == super::native_expansion::NativeExpansionCandidateDisposition::Successor
                && !candidate.writes.is_empty()
            {
                delta_count = delta_count.checked_add(1).ok_or_else(|| {
                    NativeCandidateOriginDeltaPageError::Storage(
                        crate::simulation::ExpansionFailure::allocation(usize::MAX),
                    )
                })?;
            }
        }
        let mut deltas = Vec::new();
        deltas.try_reserve_exact(delta_count).map_err(|_| {
            NativeCandidateOriginDeltaPageError::Storage(
                crate::simulation::ExpansionFailure::allocation(
                    delta_count.saturating_mul(std::mem::size_of::<NativeCandidateOriginDelta>()),
                ),
            )
        })?;
        for event in &self.page.events {
            let NativeExpansionPageEvent::Candidate(candidate) = event else {
                continue;
            };
            if candidate.disposition
                != super::native_expansion::NativeExpansionCandidateDisposition::Successor
                || candidate.writes.is_empty()
            {
                continue;
            }
            let delta = system
                .native_candidate_origin_delta(candidate, &custody.indices, ctx)
                .map_err(NativeCandidateOriginDeltaPageError::Storage)?
                .ok_or(NativeCandidateOriginDeltaPageError::MissingDelta(
                    candidate.global_ordinal,
                ))?;
            deltas.push(delta);
        }
        Ok(Some(NativeCandidateOriginDeltaPage {
            session_id: self.session_id,
            page_index: self.page.page_index,
            parent: self.page.parent,
            deltas,
        }))
    }

    /// Build the origin delta only for one already validated new successor.
    /// This lets a borrowed-key consumer defer origin work until membership
    /// misses, so later candidates cannot preempt an earlier key failure.
    #[implements("FR-1097-AC-9")]
    pub fn candidate_origin_delta_for(
        &self,
        system: &ModelSystem<'_>,
        candidate: &NativeExpansionCandidate,
        ctx: &EvalContext<'_>,
    ) -> Result<
        Option<NativeCandidateOriginDeltaPage>,
        NativeCandidateOriginDeltaPageError<std::convert::Infallible>,
    > {
        let Some(custody) = self.origin_custody.as_ref() else {
            return Ok(None);
        };
        if custody.parent != self.page.parent
            || !Arc::ptr_eq(&self.owner, &system.observation_owner)
        {
            return Err(NativeCandidateOriginDeltaPageError::ParentMismatch);
        }
        if candidate.parent != self.page.parent
            || self
                .model
                .as_ref()
                .is_none_or(|model| !Arc::ptr_eq(model, &candidate.model))
        {
            return Err(NativeCandidateOriginDeltaPageError::CandidateModelMismatch(
                candidate.global_ordinal,
            ));
        }
        if candidate.ordinal.0 >= self.page.next_local_ordinal.0 {
            return Err(
                NativeCandidateOriginDeltaPageError::CandidateOrdinalOutsidePage(candidate.ordinal),
            );
        }
        let expected_global = candidate_global_ordinal(self.global_base, candidate.ordinal).ok_or(
            NativeCandidateOriginDeltaPageError::CandidateGlobalOrdinalOverflow(candidate.ordinal),
        )?;
        if candidate.global_ordinal != expected_global {
            return Err(
                NativeCandidateOriginDeltaPageError::CandidateGlobalOrdinalMismatch {
                    local: candidate.ordinal,
                    expected: expected_global,
                    actual: candidate.global_ordinal,
                },
            );
        }
        if !self.page.events.iter().any(|event| {
            matches!(event, NativeExpansionPageEvent::Candidate(row) if std::ptr::eq(row, candidate))
        }) {
            return Err(NativeCandidateOriginDeltaPageError::CandidateModelMismatch(
                candidate.global_ordinal,
            ));
        }
        let mut deltas = Vec::new();
        if candidate.disposition == NativeExpansionCandidateDisposition::Successor
            && !candidate.writes.is_empty()
        {
            deltas.try_reserve_exact(1).map_err(|_| {
                NativeCandidateOriginDeltaPageError::Storage(
                    crate::simulation::ExpansionFailure::allocation(std::mem::size_of::<
                        NativeCandidateOriginDelta,
                    >()),
                )
            })?;
            let delta = system
                .native_candidate_origin_delta(candidate, &custody.indices, ctx)
                .map_err(NativeCandidateOriginDeltaPageError::Storage)?
                .ok_or(NativeCandidateOriginDeltaPageError::MissingDelta(
                    candidate.global_ordinal,
                ))?;
            deltas.push(delta);
        }
        Ok(Some(NativeCandidateOriginDeltaPage {
            session_id: self.session_id,
            page_index: self.page.page_index,
            parent: self.page.parent,
            deltas,
        }))
    }

    /// Borrow the underlying expansion page without dropping parent custody.
    #[must_use]
    pub const fn page(&self) -> &NativeExpansionSessionPage {
        &self.page
    }

    /// Move out the unchanged page and its optional producer-owned sidecar.
    #[must_use]
    pub fn into_parts(
        self,
    ) -> (
        NativeExpansionSessionPage,
        Option<triomphe::Arc<NativeStoredParentOriginCustody>>,
    ) {
        (self.page, self.origin_custody)
    }
}

impl Deref for NativeStoredParentSessionPage {
    type Target = NativeExpansionSessionPage;

    fn deref(&self) -> &Self::Target {
        &self.page
    }
}

impl NativeStoredParentSession<'_, '_, '_> {
    /// Retain bounded pages until this provider cursor completes its parent.
    /// A semantic/provider stop discards every retained page; a pause keeps
    /// the cursor and pending pages live so the caller can retry with larger
    /// per-page allowances. Total row, output, and scratch caps bound the
    /// parent-local transaction independently of those page allowances.
    #[implements("FR-1097-AC-9")]
    pub fn collect_complete_parent(
        &mut self,
        page_rows: usize,
        page_output_bytes: u64,
        page_scratch_bytes: u64,
        total_rows: usize,
        total_output_bytes: u64,
        total_scratch_bytes: u64,
    ) -> Result<NativeStoredParentCollect, NativeStoredParentCollectError> {
        if let Some(error) = &self.collect_terminal_error {
            return Err(error.clone());
        }
        if self.completed {
            return Err(NativeStoredParentCollectError::AlreadyCompleted);
        }
        loop {
            let page = self.next_page(page_rows, page_output_bytes, page_scratch_bytes);
            let page_state = page.state.clone();
            if let NativeExpansionPageState::Stopped(stop) = &page_state {
                return Err(self.discard_with_error(NativeStoredParentCollectError::Stopped(
                    stop.clone(),
                )));
            }
            if let NativeExpansionPageState::Paused {
                required_rows,
                required_output_bytes,
                required_scratch_bytes,
            } = &page_state
            {
                return Ok(NativeStoredParentCollect::Paused {
                    required_rows: *required_rows,
                    required_output_bytes: *required_output_bytes,
                    required_scratch_bytes: *required_scratch_bytes,
                });
            }

            let Some(rows) = self.pending_rows.checked_add(page.events.len()) else {
                return Err(self.discard_with_error(
                    NativeStoredParentCollectError::RowLimit {
                        limit: total_rows,
                        requested: usize::MAX,
                    },
                ));
            };
            if rows > total_rows {
                return Err(self.discard_with_error(NativeStoredParentCollectError::RowLimit {
                    limit: total_rows,
                    requested: rows,
                }));
            }
            let page_overhead = u64::try_from(std::mem::size_of::<NativeStoredParentSessionPage>())
                .unwrap_or(u64::MAX)
                .saturating_add(
                    u64::try_from(
                        page.events
                            .capacity()
                            .saturating_mul(std::mem::size_of::<NativeExpansionPageEvent>()),
                    )
                    .unwrap_or(u64::MAX),
                );
            let Some(output) = self
                .pending_output_bytes
                .checked_add(page.output_bytes)
                .and_then(|bytes| bytes.checked_add(page_overhead))
            else {
                return Err(self.discard_with_error(NativeStoredParentCollectError::OutputLimit {
                    limit: total_output_bytes,
                    requested: u64::MAX,
                }));
            };
            if output > total_output_bytes {
                return Err(self.discard_with_error(NativeStoredParentCollectError::OutputLimit {
                    limit: total_output_bytes,
                    requested: output,
                }));
            }
            let Some(scratch) = self.pending_scratch_bytes.checked_add(page.scratch_bytes) else {
                return Err(self.discard_with_error(NativeStoredParentCollectError::ScratchLimit {
                    limit: total_scratch_bytes,
                    requested: u64::MAX,
                }));
            };
            if scratch > total_scratch_bytes {
                return Err(self.discard_with_error(NativeStoredParentCollectError::ScratchLimit {
                    limit: total_scratch_bytes,
                    requested: scratch,
                }));
            }
            if self.pending_pages.try_reserve(1).is_err() {
                return Err(self.discard_with_error(NativeStoredParentCollectError::Allocation));
            }
            self.pending_rows = rows;
            self.pending_output_bytes = output;
            self.pending_scratch_bytes = scratch;
            let complete = matches!(
                page_state,
                NativeExpansionPageState::Complete
                    | NativeExpansionPageState::CompleteWithKeyError(_)
            );
            self.pending_pages.push(page);
            if complete {
                return Ok(NativeStoredParentCollect::Complete(
                    NativeCompletedStoredParent {
                        pages: std::mem::take(&mut self.pending_pages),
                        rows: std::mem::take(&mut self.pending_rows),
                        output_bytes: std::mem::take(&mut self.pending_output_bytes),
                        scratch_bytes: std::mem::take(&mut self.pending_scratch_bytes),
                    },
                ));
            }
        }
    }

    fn discard_with_error(
        &mut self,
        error: NativeStoredParentCollectError,
    ) -> NativeStoredParentCollectError {
        self.pending_pages.clear();
        self.pending_rows = 0;
        self.pending_output_bytes = 0;
        self.pending_scratch_bytes = 0;
        self.collect_terminal_error = Some(error.clone());
        error
    }

    /// Produce one bounded ordered page from the existing provider cursor.
    /// Parent and global positions advance only when this page is `Complete`.
    pub fn next_page(
        &mut self,
        max_rows: usize,
        max_output_bytes: u64,
        max_scratch_bytes: u64,
    ) -> NativeStoredParentSessionPage {
        let page = self
            .session
            .next_page(max_rows, max_output_bytes, max_scratch_bytes);
        let page = NativeStoredParentSessionPage {
            model: self
                .range
                .system
                .native_successors
                .get()
                .map(|installed| installed.model.clone()),
            source_row: self.source_row.clone(),
            owner: self.range.system.observation_owner.clone(),
            shape: self.range.layout,
            session_id: self.session.session_id,
            page,
            global_base: self.global_base,
            origin_custody: self.origin_custody.clone(),
        };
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

#[cfg(test)]
mod tests {
    use super::{
        candidate_global_ordinal, ModelRowArena, NativeParentOrdinal, NativeRowOrdinal,
        NativeStoredParentRow,
    };
    use crate::simulation::test_route;
    use crate::simulation::NativeExpansionOrdinal;
    use fsl_semantics::model::observation::DocumentRef;

    #[test]
    fn candidate_global_ordinal_handles_max_base_without_saturating_local_offsets() {
        assert_eq!(
            candidate_global_ordinal(NativeRowOrdinal(u128::MAX), NativeExpansionOrdinal(0)),
            Some(NativeRowOrdinal(u128::MAX))
        );
        assert_eq!(
            candidate_global_ordinal(NativeRowOrdinal(u128::MAX), NativeExpansionOrdinal(1)),
            None
        );
    }

    pub(super) fn stage_equal_reference(system: &mut super::ModelSystem<'_>) {
        let parent = super::super::origin_custody_tests::cell(system, "parent");
        let original = &system.initial_base[0];
        let type_key = original.state().populations[&parent.population]["c1"]
            .type_identity
            .clone();
        let value = crate::test_support::copy(original.cell(&parent).unwrap());
        system.initial_stages.push(super::super::InitialStage {
            type_key,
            field: parent.field,
            values: super::super::domain::Domain::Listed(vec![value]),
        });
    }

    #[test]
    fn stored_parent_pairs_exact_reference_custody_and_rejects_foreign_or_bare_states() {
        super::super::origin_custody_tests::fixture(|mut system, other| {
            stage_equal_reference(&mut system);
            let bounds = test_route::bounds();
            let ctx = test_route::root(&bounds);
            let state = &system.initial_base[0];
            let arena = ModelRowArena::default();
            let parent = NativeStoredParentRow::from_model_state(
                NativeParentOrdinal(17),
                &arena,
                &system,
                state,
                &ctx,
                &mut || Ok::<(), std::convert::Infallible>(()),
            )
            .expect("checked state packed and interned");
            let custody = parent
                .origin_custody
                .as_ref()
                .expect("reference-bearing parent has a sidecar");
            assert_eq!(custody.parent(), NativeParentOrdinal(17));
            assert_eq!(custody.row, parent.row);
            assert!(custody.writes().is_none());

            let identity = DocumentRef {
                authority: "test".to_owned(),
                identity: "stored-parent-origin-sidecar".to_owned(),
            };
            let observation = system
                .reference_model()
                .observation_with_origins_with_budget(
                    state.state(),
                    identity,
                    custody.indices(),
                    custody.writes().map(AsRef::as_ref),
                    &bounds,
                    ctx.builder(),
                )
                .expect("sidecar retains original reference origins");
            assert!(super::super::origin_custody_tests::parent_has_population(
                &system,
                state,
                &observation,
            ));

            let written = system
                .generated_initial()
                .pull(&ctx)
                .expect("actual generated initial state")
                .expect("fixture generator yields a state");
            let written_parent = NativeStoredParentRow::from_model_state(
                NativeParentOrdinal(19),
                &arena,
                &system,
                &written,
                &ctx,
                &mut || Ok::<(), std::convert::Infallible>(()),
            )
            .expect("written state packed and interned");
            let written_custody = written_parent
                .origin_custody
                .as_ref()
                .expect("written reference state has origin custody");
            assert!(written_custody.writes().is_some());
            let written_observation = system
                .reference_model()
                .observation_with_origins_with_budget(
                    written.state(),
                    DocumentRef {
                        authority: "test".to_owned(),
                        identity: "stored-parent-written-origin-sidecar".to_owned(),
                    },
                    written_custody.indices(),
                    written_custody.writes().map(AsRef::as_ref),
                    &bounds,
                    ctx.builder(),
                )
                .expect("sidecar retains exact native write mask");
            assert!(!super::super::origin_custody_tests::parent_has_population(
                &system,
                &written,
                &written_observation,
            ));

            let bare =
                super::super::ModelSimState::new(state.state().clone(), state.provenance().clone());
            let bare_parent = NativeStoredParentRow::from_model_state(
                NativeParentOrdinal(18),
                &arena,
                &system,
                &bare,
                &ctx,
                &mut || Ok::<(), std::convert::Infallible>(()),
            );
            assert!(matches!(
                bare_parent,
                Err(super::NativeStoredParentOriginError::ModelMismatch)
            ));
            assert!(matches!(
                NativeStoredParentRow::from_model_state(
                    NativeParentOrdinal(20),
                    &arena,
                    &other,
                    state,
                    &ctx,
                    &mut || Ok::<(), std::convert::Infallible>(()),
                ),
                Err(super::NativeStoredParentOriginError::ModelMismatch)
            ));
        });
    }
}
