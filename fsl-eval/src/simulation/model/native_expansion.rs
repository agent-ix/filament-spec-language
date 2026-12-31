// SPDX-License-Identifier: AGPL-3.0-or-later
//! CPU-owned live expansion records for the compiled finite-model provider.

use super::native_ir::{
    NativeCandidatePhaseObserver, NativeCandidateRange, NativeCandidateWrite,
    NativeInvariantOutcome, NativeModelIr, NativeObjectIdentity, NativeObjectLayout,
    NativeParentOrdinal, NativeParentRange, NativeRowOrdinal, NativeStateLayout, NativeValueDomain,
};
use super::{
    contracts, encode, frames, handler_anchor, integer_arithmetic, ModelFinding, ModelSimState,
    ModelSystem, NativeSuccessorKernel, BROKEN,
};
use crate::context::EvalContext;
use crate::simulation::{Expansion, ExpansionFailure};
use filament_checked::key::DeclarationKey;
use filament_exact::{Integer, IntegerArithmetic, Value, ValueType};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::{
    object_environment::{ReferenceOriginIndices, ReferenceOrigins},
    state::{ModelState, StateObject},
};
use ix_trace_rs::implements;

/// Position in one parent's canonical candidate and charging stream.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct NativeExpansionOrdinal(pub u128);

/// Independent caller allowances for one candidate advance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeCandidateAdvanceAllowance {
    /// Bytes retained in the output event (excluding the shared parent Arc).
    pub output_bytes: u64,
    /// Transient/provider bytes, including the pinned parent and cursor state.
    pub scratch_bytes: u64,
}

/// Result of one preflighted candidate advance.
#[derive(Debug)]
pub enum NativeCandidateAdvance {
    /// One candidate was emitted within both allowances.
    Candidate {
        /// Candidate event.
        candidate: NativeExpansionCandidate,
        /// Conservative output bytes charged to the page.
        output_bytes: u64,
        /// Conservative scratch bytes reserved for this advance.
        scratch_bytes: u64,
    },
    /// The provider has no further candidates.
    Complete,
    /// The next candidate was not advanced or charged because these bounds did not fit.
    Paused {
        /// Minimum output allowance required for one candidate.
        required_output_bytes: u64,
        /// Minimum scratch allowance required for one candidate.
        required_scratch_bytes: u64,
    },
}

/// Outcome of one charged operation or frame candidate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeExpansionCandidateDisposition {
    /// The operation's precondition admitted this receiver/argument tuple.
    PreconditionAccepted,
    /// The operation's precondition rejected this receiver/argument tuple.
    PreconditionRejected,
    /// The selected frame candidate did not produce a valid post-state.
    FrameRejected,
    /// A valid post-state failed one or more postconditions.
    PostconditionRejected,
    /// A valid post-state passed all postconditions and is a successor.
    Successor,
}

/// One ordered candidate event before any accepted state and transition are
/// materialized. Rejected candidates remain in the event stream for exact
/// accounting and stable range/continuation identities.
#[derive(Clone, Debug)]
pub struct NativeExpansionCandidate {
    /// Stable parent identity in an ordered parent range.
    pub parent: NativeParentOrdinal,
    /// Position in the parent's canonical stream.
    pub ordinal: NativeExpansionOrdinal,
    /// Global candidate ordinal across the complete ordered parent range.
    pub global_ordinal: NativeRowOrdinal,
    /// Immutable admitted model that owns operation and layout identities.
    pub model: std::sync::Arc<NativeModelIr>,
    /// Operation slot in `model.operations`.
    pub operation: u32,
    /// Receiver slot in the packed layout.
    pub receiver: u32,
    /// Finite argument ranks in checked parameter order.
    pub argument_ranks: Vec<u128>,
    /// Packed predecessor bytes.
    pub predecessor: std::sync::Arc<[u8]>,
    /// Candidate disposition, including rejected candidates with no post-state.
    pub disposition: NativeExpansionCandidateDisposition,
    /// Packed successor bytes when frame evaluation produced a state.
    pub post_state: Option<Vec<u8>>,
    /// Explicit writes in frame order, including equal writes.
    pub writes: Vec<NativeCandidateWrite>,
    /// Must be empty. Invariants belong to the parent preflight only.
    /// A successor is checked when it becomes a parent.
    pub invariants: Vec<NativeInvariantOutcome>,
    /// Canonical identity bytes from this already enumerated transition, or
    /// its deferred encoding refusal. `None` leaves encoding to the selected consumer.
    pub transition_key: Option<NativeTransitionKeyOutcome>,
}

/// One exact holder/field identity written by a candidate with origin custody.
///
/// Layout slots stay private to the producer. Consumers receive only the
/// canonical holder identity and checked field declaration.
#[derive(Debug)]
pub struct NativeCandidateOriginWrite {
    model: std::sync::Arc<NativeModelIr>,
    object: u32,
    variant: u32,
    field: u32,
}

impl NativeCandidateOriginWrite {
    /// Exact canonical holder identity for this candidate write.
    #[must_use]
    pub fn holder(&self) -> &NativeObjectIdentity {
        &self.model.layout.objects[self.object as usize].identity
    }

    /// Exact checked field declaration for this candidate write.
    #[must_use]
    pub fn field(&self) -> &DeclarationKey {
        &self.model.layout.objects[self.object as usize].variants[self.variant as usize]
            .fields
            .iter()
            .find(|field| field.index == self.field)
            .expect("origin write was validated when emitted")
            .declaration
    }
}

/// Newly produced native origin indices for one exact candidate occurrence.
#[derive(Debug)]
pub struct NativeCandidateOriginDelta {
    parent: NativeParentOrdinal,
    ordinal: NativeExpansionOrdinal,
    global_ordinal: NativeRowOrdinal,
    writes: Vec<NativeCandidateOriginWrite>,
    indices: ReferenceOriginIndices,
}

impl NativeCandidateOriginDelta {
    /// Stable parent containing this candidate occurrence.
    #[must_use]
    pub const fn parent(&self) -> NativeParentOrdinal {
        self.parent
    }

    /// Parent-local candidate occurrence.
    #[must_use]
    pub const fn ordinal(&self) -> NativeExpansionOrdinal {
        self.ordinal
    }

    /// Range-global candidate occurrence.
    #[must_use]
    pub const fn global_ordinal(&self) -> NativeRowOrdinal {
        self.global_ordinal
    }

    /// Exact ordered holder/field writes paired with these resulting indices.
    #[must_use]
    pub fn writes(&self) -> &[NativeCandidateOriginWrite] {
        &self.writes
    }

    /// Existing native origin index product produced for this candidate.
    #[must_use]
    pub const fn indices(&self) -> &ReferenceOriginIndices {
        &self.indices
    }
}

/// Canonical transition identity inputs captured from an emitted candidate.
/// It is sufficient to materialize the transition key without enumerating the
/// operation, receiver, or parameter tuples again.
#[derive(Clone, Copy, Debug)]
pub struct NativeTransitionDescriptor<'a> {
    /// Checked operation declaration and ordered typed parameter domains.
    pub operation: &'a super::native_ir::NativeOperation,
    /// Canonical receiver object slot.
    pub receiver: u32,
    /// Active receiver variant tag in the packed predecessor.
    pub active_variant: u32,
    /// Typed finite ranks in declared parameter order.
    pub argument_ranks: &'a [u128],
    /// Exact packed predecessor bytes used for receiver identity.
    pub packed_predecessor: &'a [u8],
}

/// Failure while forming a candidate's canonical transition identity.
#[derive(Debug)]
pub enum NativeTransitionKeyError {
    /// Identity encoding refused the already enumerated transition.
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
    /// Typed transition construction stopped or the descriptor was malformed.
    Stop(NativeExpansionError),
}

/// Key result carried by an emitted candidate. Refusals and key-only stops
/// remain deferred until the parent stream completes.
#[derive(Clone, Debug)]
pub enum NativeTransitionKeyOutcome {
    /// Canonical shared transition key bytes.
    Encoded(std::sync::Arc<[u8]>),
    /// Canonical encoding refusal, deferred by the parent session.
    Refused(fsl_foundation::diagnostic::EncodingRefusal),
    /// Typed key construction stop, deferred behind later candidate stops.
    DeferredStop(NativeExpansionError),
}

impl NativeExpansionCandidate {
    /// Return canonical transition inputs already captured by this event.
    /// No provider enumeration or candidate charging is performed.
    #[must_use]
    pub fn transition_descriptor(&self) -> Option<NativeTransitionDescriptor<'_>> {
        let operation = self.model.operations.get(self.operation as usize)?;
        let layout = self.model.layout.objects.get(self.receiver as usize)?;
        let active_variant = read_packed_bits(
            &self.predecessor,
            layout.variant_bit,
            usize::from(layout.variant_width),
        )? as u32;
        layout.variants.get(active_variant as usize)?;
        Some(NativeTransitionDescriptor {
            operation,
            receiver: self.receiver,
            active_variant,
            argument_ranks: &self.argument_ranks,
            packed_predecessor: &self.predecessor,
        })
    }
}

pub(super) fn read_packed_bits(bytes: &[u8], start: usize, width: usize) -> Option<u128> {
    let end = start.checked_add(width)?;
    if width > 128 || end > bytes.len().checked_mul(8)? {
        return None;
    }
    let mut value = 0_u128;
    for offset in 0..width {
        let bit = start + offset;
        value |= u128::from((bytes[bit / 8] >> (bit % 8)) & 1) << offset;
    }
    Some(value)
}

/// One event in the CPU-owned ordered expansion stream.
#[derive(Clone, Debug)]
pub enum NativeExpansionPageEvent {
    /// One invariant result, in checked clause and receiver order.
    Invariant(NativeInvariantOutcome),
    /// One charged candidate, including precondition and frame rejections.
    Candidate(NativeExpansionCandidate),
}

/// One page in a synchronous, one-shot traversal of an ordered parent range.
///
/// A nonterminal page is followed immediately by the next page in the same
/// call. It is not a resume token and cannot continue in a later call without
/// repeating the provider traversal.
pub struct NativeExpansionPage {
    /// Parent whose event stream this page belongs to.
    pub parent: NativeParentOrdinal,
    /// Zero-based page position for this parent.
    pub page_index: usize,
    /// Ordered invariant and candidate events, bounded by the requested page size.
    pub events: Vec<NativeExpansionPageEvent>,
    /// Whether this is the final page for this parent, including an empty stream.
    pub terminal: bool,
}

/// Completion state of a resumable native page.
#[derive(Clone, Debug)]
pub enum NativeExpansionPageState {
    /// The caller's page allowance ended; the retained cursor can resume.
    More,
    /// The complete parent candidate stream has been consumed and may commit.
    Complete,
    /// Candidate enumeration completed, but at least one canonical transition
    /// key could not be encoded. The refusal is surfaced only after all later
    /// candidate/semantic stops have had precedence.
    CompleteWithKeyError(NativeTransitionKeyOutcome),
    /// The exact original semantic/provider stop, after any partial events.
    Stopped(NativeExpansionRangeStop),
    /// The next candidate was not advanced because one or more independent
    /// allowances were insufficient.
    Paused {
        /// Required row allowance for a single candidate.
        required_rows: usize,
        /// Required output bytes for a single candidate.
        required_output_bytes: u64,
        /// Required peak scratch bytes, including the pinned parent.
        required_scratch_bytes: u64,
    },
}

/// Resumable page result with stable parent and stream positions.
#[derive(Debug)]
pub struct NativeExpansionSessionPage {
    /// Parent whose events are present in this page.
    pub parent: NativeParentOrdinal,
    /// Zero-based page index within this parent.
    pub page_index: u128,
    /// Next parent-local charged-candidate ordinal.
    pub next_local_ordinal: NativeExpansionOrdinal,
    /// Next range-global charged-candidate ordinal.
    pub next_global_ordinal: NativeRowOrdinal,
    /// Ordered invariant/candidate events emitted by this page.
    pub events: Vec<NativeExpansionPageEvent>,
    /// Whether the parent can commit, needs resume, or stopped.
    pub state: NativeExpansionPageState,
    /// Candidate event payload bytes retained in this page.
    pub output_bytes: u64,
    /// Peak scratch bytes reserved while producing this page.
    pub scratch_bytes: u64,
    completion_token: Option<NativeParentCommitToken>,
}

#[cfg(test)]
pub(super) fn single_successor_page(
    candidate: NativeExpansionCandidate,
) -> NativeExpansionSessionPage {
    NativeExpansionSessionPage {
        parent: candidate.parent,
        page_index: 0,
        next_local_ordinal: NativeExpansionOrdinal(candidate.ordinal.0 + 1),
        next_global_ordinal: NativeRowOrdinal(candidate.global_ordinal.0 + 1),
        events: vec![NativeExpansionPageEvent::Candidate(candidate)],
        state: NativeExpansionPageState::Complete,
        output_bytes: 0,
        scratch_bytes: 0,
        completion_token: None,
    }
}

/// Caller-owned resumable cursor for one parent. The pinned parent and the
/// provider cursor are retained across pages; each page has independent row,
/// output-byte, and peak scratch-byte allowances.
pub struct NativeExpansionSession<'a> {
    cursor: NativeExpansionCursor<'a>,
    parent: NativeParentOrdinal,
    page_index: u128,
    next_local: NativeExpansionOrdinal,
    next_global: NativeRowOrdinal,
    preflight: NativeParentPreflight,
    preflight_index: usize,
    pending: Option<NativeExpansionCandidate>,
    pending_output_bytes: u64,
    pending_scratch_bytes: u64,
    deferred_key_error: Option<NativeTransitionKeyOutcome>,
    terminal: Option<NativeExpansionPageState>,
    pub(super) session_id: u64,
}

/// Ordered parent-range coordinator. It advances across empty parents and
/// updates the global ordinal only after a session reports Complete.
pub struct NativeExpansionRangeSession<'a> {
    parents: &'a NativeParentRange,
    parent_index: usize,
    global_base: NativeRowOrdinal,
    active_parent: Option<NativeParentOrdinal>,
    active_session: Option<u64>,
}

static NEXT_NATIVE_SESSION_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
static NEXT_NATIVE_PREFLIGHT_ID: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct NativeParentCommitToken {
    session_id: u64,
    parent: NativeParentOrdinal,
    next_global: NativeRowOrdinal,
}

/// Starting the next parent may pause before invariants are evaluated.
pub enum NativeExpansionSessionStart<'a> {
    /// A bounded one-parent session is ready.
    Ready(NativeExpansionSession<'a>),
    /// Invariant materialization was refused before allocation.
    Paused {
        /// Required invariant output allowance.
        required_output_bytes: u64,
        /// Required invariant scratch allowance.
        required_scratch_bytes: u64,
    },
    /// The ordered parent range is exhausted.
    Complete,
}

impl<'a> NativeExpansionRangeSession<'a> {
    /// Create a coordinator over an already ordered parent range.
    #[must_use]
    pub const fn new(parents: &'a NativeParentRange, global_base: NativeRowOrdinal) -> Self {
        Self {
            parents,
            parent_index: 0,
            global_base,
            active_parent: None,
            active_session: None,
        }
    }

    /// Start the next parent, including its invariant preflight. The returned
    /// session owns candidate enumeration until Complete or Stopped.
    pub fn start_next_parent<'ctx>(
        &mut self,
        system: &'ctx ModelSystem<'_>,
        ctx: &'ctx mut EvalContext<'_>,
        invariant_output_bytes: u64,
        invariant_scratch_bytes: u64,
    ) -> Result<NativeExpansionSessionStart<'ctx>, NativeExpansionRangeStop> {
        self.start_next_parent_inner(
            system,
            ctx,
            invariant_output_bytes,
            invariant_scratch_bytes,
            None,
        )
    }

    /// Start the next bounded parent session with a one-row pre/postcondition
    /// observer. The same provider cursor owns enumeration and retains its
    /// position across bounded pages; the observer cannot re-enumerate or
    /// alter candidate disposition, writes, settlement, or replay.
    pub fn start_next_parent_with_observer<'ctx>(
        &mut self,
        system: &'ctx ModelSystem<'_>,
        ctx: &'ctx mut EvalContext<'_>,
        observer: &'ctx mut dyn NativeCandidatePhaseObserver,
        invariant_output_bytes: u64,
        invariant_scratch_bytes: u64,
    ) -> Result<NativeExpansionSessionStart<'ctx>, NativeExpansionRangeStop> {
        self.start_next_parent_inner(
            system,
            ctx,
            invariant_output_bytes,
            invariant_scratch_bytes,
            Some(observer),
        )
    }

    fn start_next_parent_inner<'ctx>(
        &mut self,
        system: &'ctx ModelSystem<'_>,
        ctx: &'ctx mut EvalContext<'_>,
        invariant_output_bytes: u64,
        invariant_scratch_bytes: u64,
        observer: Option<&'ctx mut dyn NativeCandidatePhaseObserver>,
    ) -> Result<NativeExpansionSessionStart<'ctx>, NativeExpansionRangeStop> {
        if self.active_parent.is_some() {
            return Err(range_stop(
                self.active_parent.unwrap_or(NativeParentOrdinal(0)),
                self.global_base.0,
                NativeExpansionError::Provider(NativeExpansionProviderStop {
                    ordinal: NativeExpansionOrdinal(0),
                    failure: NativeKernelProviderFailure::MalformedOutput,
                }),
            ));
        }
        let Some(parent) = self.parents.rows().get(self.parent_index) else {
            return Ok(NativeExpansionSessionStart::Complete);
        };
        let preflight = system
            .native_parent_preflight(
                parent.ordinal,
                self.global_base,
                NativeExpansionParent::Packed(&parent.packed_state),
                ctx,
                invariant_output_bytes,
                invariant_scratch_bytes,
            )
            .ok_or_else(|| {
                range_stop(
                    parent.ordinal,
                    self.global_base.0,
                    NativeExpansionError::Provider(NativeExpansionProviderStop {
                        ordinal: NativeExpansionOrdinal(0),
                        failure: NativeKernelProviderFailure::Backend,
                    }),
                )
            })??;
        let preflight = match preflight {
            NativeParentPreflightResult::Ready(preflight) => preflight,
            NativeParentPreflightResult::Paused {
                required_output_bytes,
                required_scratch_bytes,
            } => {
                return Ok(NativeExpansionSessionStart::Paused {
                    required_output_bytes,
                    required_scratch_bytes,
                });
            }
        };
        let cursor = match observer {
            Some(observer) => system.native_expansion_cursor_with_observer(
                parent.ordinal,
                self.global_base,
                &preflight,
                ctx,
                observer,
            ),
            None => {
                system.native_expansion_cursor(parent.ordinal, self.global_base, &preflight, ctx)
            }
        }
        .ok_or_else(|| {
            range_stop(
                parent.ordinal,
                self.global_base.0,
                NativeExpansionError::Provider(NativeExpansionProviderStop {
                    ordinal: NativeExpansionOrdinal(0),
                    failure: NativeKernelProviderFailure::Backend,
                }),
            )
        })?
        .map_err(|error| range_stop(parent.ordinal, self.global_base.0, error))?;
        self.active_parent = Some(parent.ordinal);
        let Some(session) = NativeExpansionSession::new(cursor, preflight) else {
            return Err(range_stop(
                parent.ordinal,
                self.global_base.0,
                NativeExpansionError::Provider(NativeExpansionProviderStop {
                    ordinal: NativeExpansionOrdinal(0),
                    failure: NativeKernelProviderFailure::MalformedOutput,
                }),
            ));
        };
        self.active_session = Some(session.session_id);
        Ok(NativeExpansionSessionStart::Ready(session))
    }

    /// Commit a parent only after its final page says Complete. Empty parents
    /// still advance the range position while preserving global ordinals.
    pub fn commit_complete_parent(&mut self, page: &NativeExpansionSessionPage) -> bool {
        if !matches!(page.state, NativeExpansionPageState::Complete)
            || self.active_parent != Some(page.parent)
            || !page.completion_token.is_some_and(|token| {
                Some(token.session_id) == self.active_session && token.parent == page.parent
            })
        {
            return false;
        }
        self.global_base = page
            .completion_token
            .map_or(self.global_base, |token| token.next_global);
        self.parent_index += 1;
        self.active_parent = None;
        self.active_session = None;
        true
    }
}

impl<'a> NativeExpansionSession<'a> {
    /// Create a session over an already retained parent cursor.
    #[must_use]
    pub(super) fn new(
        cursor: NativeExpansionCursor<'a>,
        preflight: NativeParentPreflight,
    ) -> Option<Self> {
        let parent = cursor.parent;
        if parent != preflight.parent
            || cursor.global_base != preflight.global_base
            || cursor.pinned_parent_bytes != preflight.pinned_parent_len()
            || cursor.preflight_token_id != preflight.token_id()
        {
            return None;
        }
        let next_global = cursor.global_base;
        Some(Self {
            cursor,
            parent,
            page_index: 0,
            next_local: NativeExpansionOrdinal(0),
            next_global,
            preflight,
            preflight_index: 0,
            pending: None,
            pending_output_bytes: 0,
            pending_scratch_bytes: 0,
            deferred_key_error: None,
            terminal: None,
            session_id: NEXT_NATIVE_SESSION_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
        })
    }

    /// Produce one bounded page. A paused candidate remains in the retained
    /// cursor or `pending` slot and is not charged a second time on resume.
    pub fn next_page(
        &mut self,
        max_rows: usize,
        max_output_bytes: u64,
        max_scratch_bytes: u64,
    ) -> NativeExpansionSessionPage {
        if let Some(state) = self.terminal.clone() {
            return self.finish_page(Vec::new(), state, 0, 0);
        }
        let mut events = Vec::new();
        let mut output_bytes = 0_u64;
        let mut scratch_bytes = self.preflight.scratch_bytes;
        let mut rows = 0_usize;
        if self.preflight.scratch_bytes > max_scratch_bytes {
            return self.finish_page(
                events,
                NativeExpansionPageState::Paused {
                    required_rows: 1,
                    required_output_bytes: 0,
                    required_scratch_bytes: self.preflight.scratch_bytes,
                },
                output_bytes,
                scratch_bytes,
            );
        }
        let state = loop {
            if rows >= max_rows {
                break if events.is_empty() {
                    NativeExpansionPageState::Paused {
                        required_rows: 1,
                        required_output_bytes: 0,
                        required_scratch_bytes: 0,
                    }
                } else {
                    NativeExpansionPageState::More
                };
            }
            if let Some(outcome) = self.preflight.outcomes.get(self.preflight_index) {
                let invariant_bytes = std::mem::size_of::<NativeInvariantOutcome>() as u64;
                let required_page_capacity =
                    page_capacity_bytes(events.capacity(), events.len(), 1);
                let required_scratch = self
                    .preflight
                    .scratch_bytes
                    .saturating_add(required_page_capacity);
                if output_bytes.saturating_add(invariant_bytes) > max_output_bytes {
                    break NativeExpansionPageState::Paused {
                        required_rows: 1,
                        required_output_bytes: output_bytes.saturating_add(invariant_bytes),
                        required_scratch_bytes: required_scratch,
                    };
                }
                if required_scratch > max_scratch_bytes {
                    break NativeExpansionPageState::Paused {
                        required_rows: 1,
                        required_output_bytes: output_bytes.saturating_add(invariant_bytes),
                        required_scratch_bytes: required_scratch,
                    };
                }
                if events.try_reserve_exact(1).is_err() {
                    break NativeExpansionPageState::Stopped(range_stop(
                        self.parent,
                        self.cursor.global_base.0,
                        NativeExpansionError::Provider(NativeExpansionProviderStop {
                            ordinal: self.next_local,
                            failure: NativeKernelProviderFailure::Allocation,
                        }),
                    ));
                }
                events.push(NativeExpansionPageEvent::Invariant(outcome.clone()));
                self.preflight_index += 1;
                rows += 1;
                output_bytes = output_bytes.saturating_add(invariant_bytes);
                scratch_bytes = self.preflight.scratch_bytes.saturating_add(
                    (events.capacity() * std::mem::size_of::<NativeExpansionPageEvent>()) as u64,
                );
                continue;
            }
            let available_output = max_output_bytes.saturating_sub(output_bytes);
            let next_page_base = self
                .preflight
                .scratch_bytes
                .saturating_add(page_capacity_bytes(events.capacity(), events.len(), 1));
            let advance = if let Some(candidate) = self.pending.take() {
                let required_output_bytes = self.pending_output_bytes;
                let required_scratch_bytes = self.pending_scratch_bytes;
                let required_total_scratch = next_page_base.saturating_add(required_scratch_bytes);
                if required_output_bytes > available_output
                    || required_total_scratch > max_scratch_bytes
                {
                    self.pending = Some(candidate);
                    break NativeExpansionPageState::Paused {
                        required_rows: 1,
                        required_output_bytes: output_bytes.saturating_add(required_output_bytes),
                        required_scratch_bytes: required_total_scratch,
                    };
                }
                NativeCandidateAdvance::Candidate {
                    candidate,
                    output_bytes: required_output_bytes,
                    scratch_bytes: required_scratch_bytes,
                }
            } else {
                match self
                    .cursor
                    .advance_bounded(NativeCandidateAdvanceAllowance {
                        output_bytes: available_output,
                        scratch_bytes: max_scratch_bytes.saturating_sub(next_page_base),
                    }) {
                    Ok(advance) => advance,
                    Err(stop) => break NativeExpansionPageState::Stopped(stop),
                }
            };
            match advance {
                NativeCandidateAdvance::Candidate {
                    candidate,
                    output_bytes: candidate_output,
                    scratch_bytes: candidate_scratch,
                } => {
                    if candidate.ordinal != self.next_local
                        || candidate.global_ordinal != self.next_global
                        || candidate.global_ordinal.0 == u128::MAX
                    {
                        break NativeExpansionPageState::Stopped(range_stop(
                            self.parent,
                            self.cursor.global_base.0,
                            NativeExpansionError::Provider(NativeExpansionProviderStop {
                                ordinal: self.next_local,
                                failure: NativeKernelProviderFailure::MalformedOutput,
                            }),
                        ));
                    }
                    let Some(total) = output_bytes.checked_add(candidate_output) else {
                        break NativeExpansionPageState::Stopped(range_stop(
                            self.parent,
                            self.cursor.global_base.0,
                            NativeExpansionError::Provider(NativeExpansionProviderStop {
                                ordinal: self.next_local,
                                failure: NativeKernelProviderFailure::MalformedOutput,
                            }),
                        ));
                    };
                    let page_capacity = page_capacity_bytes(events.capacity(), events.len(), 1);
                    let required_scratch = self
                        .preflight
                        .scratch_bytes
                        .saturating_add(page_capacity)
                        .saturating_add(candidate_scratch);
                    if total > max_output_bytes || required_scratch > max_scratch_bytes {
                        self.pending = Some(candidate);
                        self.pending_output_bytes = candidate_output;
                        self.pending_scratch_bytes = candidate_scratch;
                        break NativeExpansionPageState::Paused {
                            required_rows: 1,
                            required_output_bytes: output_bytes.saturating_add(candidate_output),
                            required_scratch_bytes: required_scratch,
                        };
                    }
                    if events.try_reserve_exact(1).is_err() {
                        break NativeExpansionPageState::Stopped(range_stop(
                            self.parent,
                            self.cursor.global_base.0,
                            NativeExpansionError::Provider(NativeExpansionProviderStop {
                                ordinal: candidate.ordinal,
                                failure: NativeKernelProviderFailure::Allocation,
                            }),
                        ));
                    }
                    self.next_local = NativeExpansionOrdinal(candidate.ordinal.0 + 1);
                    self.next_global = NativeRowOrdinal(candidate.global_ordinal.0 + 1);
                    if let Some(
                        outcome @ (NativeTransitionKeyOutcome::Refused(_)
                        | NativeTransitionKeyOutcome::DeferredStop(_)),
                    ) = candidate.transition_key.clone()
                    {
                        self.deferred_key_error.get_or_insert(outcome);
                    }
                    output_bytes = total;
                    scratch_bytes = required_scratch;
                    rows += 1;
                    events.push(NativeExpansionPageEvent::Candidate(candidate));
                }
                NativeCandidateAdvance::Complete => {
                    break if let Some(error) = self.deferred_key_error.clone() {
                        NativeExpansionPageState::CompleteWithKeyError(error)
                    } else {
                        NativeExpansionPageState::Complete
                    };
                }
                NativeCandidateAdvance::Paused {
                    required_output_bytes,
                    required_scratch_bytes,
                } => {
                    break NativeExpansionPageState::Paused {
                        required_rows: 1,
                        required_output_bytes: output_bytes.saturating_add(required_output_bytes),
                        required_scratch_bytes: next_page_base
                            .saturating_add(required_scratch_bytes),
                    };
                }
            }
        };
        if matches!(
            &state,
            NativeExpansionPageState::Complete
                | NativeExpansionPageState::CompleteWithKeyError(_)
                | NativeExpansionPageState::Stopped(_)
        ) {
            self.terminal = Some(state.clone());
        }
        self.finish_page(events, state, output_bytes, scratch_bytes)
    }

    fn finish_page(
        &mut self,
        events: Vec<NativeExpansionPageEvent>,
        state: NativeExpansionPageState,
        output_bytes: u64,
        scratch_bytes: u64,
    ) -> NativeExpansionSessionPage {
        let page_index = self.page_index;
        self.page_index = self.page_index.saturating_add(1);
        let completion_token = matches!(&state, NativeExpansionPageState::Complete).then_some(
            NativeParentCommitToken {
                session_id: self.session_id,
                parent: self.parent,
                next_global: self.next_global,
            },
        );
        NativeExpansionSessionPage {
            parent: self.parent,
            page_index,
            next_local_ordinal: self.next_local,
            next_global_ordinal: self.next_global,
            events,
            state,
            output_bytes,
            scratch_bytes,
            completion_token,
        }
    }
}

/// Resumable candidate cursor for one ordered parent. It retains the provider
/// odometers and route context across calls; the parent and global ordinal
/// base are fixed when the cursor is created.
pub struct NativeExpansionCursor<'a> {
    provider: Box<dyn super::NativeCandidateCursor + 'a>,
    parent: NativeParentOrdinal,
    global_base: NativeRowOrdinal,
    pinned_parent_bytes: u64,
    preflight_token_id: u64,
    done: bool,
}

impl<'a> NativeExpansionCursor<'a> {
    pub(super) fn new(
        provider: Box<dyn super::NativeCandidateCursor + 'a>,
        parent: NativeParentOrdinal,
        global_base: NativeRowOrdinal,
        pinned_parent_bytes: u64,
        preflight_token_id: u64,
    ) -> Self {
        Self {
            provider,
            parent,
            global_base,
            pinned_parent_bytes,
            preflight_token_id,
            done: false,
        }
    }

    // Never publish a post-state finding as a finding of this parent. Both
    // traversal modes use the same rule as materialize_native_expansion.
    fn bind_candidate(
        &mut self,
        candidate: &mut NativeExpansionCandidate,
    ) -> Result<(), NativeExpansionRangeStop> {
        let global = global_candidate_ordinal(self.global_base.0, candidate.ordinal)
            .filter(|_| candidate.invariants.is_empty())
            .ok_or_else(|| {
                self.done = true;
                range_stop(
                    self.parent,
                    self.global_base.0,
                    NativeExpansionError::Provider(NativeExpansionProviderStop {
                        ordinal: candidate.ordinal,
                        failure: NativeKernelProviderFailure::MalformedOutput,
                    }),
                )
            })?;
        candidate.parent = self.parent;
        candidate.global_ordinal = global;
        Ok(())
    }

    /// Return the next ordered charged candidate, preserving its parent-local
    /// ordinal and assigning the range-global ordinal exactly once.
    pub fn next_candidate(
        &mut self,
    ) -> Result<Option<NativeExpansionCandidate>, NativeExpansionRangeStop> {
        if self.done {
            return Ok(None);
        }
        let candidate = self.provider.next_candidate().map_err(|error| {
            self.done = true;
            range_stop(self.parent, self.global_base.0, error)
        })?;
        let Some(mut candidate) = candidate else {
            self.done = true;
            return Ok(None);
        };
        self.bind_candidate(&mut candidate)?;
        Ok(Some(candidate))
    }

    /// Advance under independent output and scratch reservations.
    pub fn advance_bounded(
        &mut self,
        allowance: NativeCandidateAdvanceAllowance,
    ) -> Result<NativeCandidateAdvance, NativeExpansionRangeStop> {
        if self.done {
            return Ok(NativeCandidateAdvance::Complete);
        }
        match self.provider.advance_bounded(allowance).map_err(|error| {
            self.done = true;
            range_stop(self.parent, self.global_base.0, error)
        })? {
            NativeCandidateAdvance::Candidate {
                mut candidate,
                output_bytes,
                scratch_bytes,
            } => {
                self.bind_candidate(&mut candidate)?;
                Ok(NativeCandidateAdvance::Candidate {
                    candidate,
                    output_bytes,
                    scratch_bytes,
                })
            }
            NativeCandidateAdvance::Complete => {
                self.done = true;
                Ok(NativeCandidateAdvance::Complete)
            }
            paused @ NativeCandidateAdvance::Paused { .. } => Ok(paused),
        }
    }
}

/// Summary of one synchronous ordered-parent traversal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeExpansionRangeSummary {
    /// Number of parent rows consumed.
    pub parents: u128,
    /// Number of candidate events emitted, including rejected candidates.
    pub candidates: u128,
    /// Number of invariant and candidate pages emitted.
    pub pages: u128,
    /// Total candidates charged by the CPU provider.
    pub charged: u128,
}

/// A semantic or provider stop attributed to both parent and global stream position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeExpansionRangeStop {
    /// Parent whose stream stopped.
    pub parent: NativeParentOrdinal,
    /// Original parent-local candidate ordinal.
    pub ordinal: NativeExpansionOrdinal,
    /// Global candidate ordinal across the ordered parent range.
    pub global_ordinal: Option<NativeRowOrdinal>,
    /// Original semantic/provider stop, preserved without reclassification.
    pub error: NativeExpansionError,
}

/// A native range either stopped in model/provider evaluation or its page
/// consumer rejected a delivered page.
#[derive(Debug)]
pub enum NativeExpansionRangeError<E> {
    /// Original CPU semantic stop or native-provider failure.
    Stop(NativeExpansionRangeStop),
    /// Consumer/provider failure while handling a delivered page.
    Consumer(E),
}

/// Synchronous page consumer for one ordered parent range.
pub type NativeExpansionPageVisitor<'a, E> = dyn FnMut(NativeExpansionPage) -> Result<(), E> + 'a;

#[derive(Debug)]
enum PageDispatchError<E> {
    Provider(NativeKernelProviderFailure),
    Consumer(E),
}

/// Ordered invariant findings and the immutable native model that supplies
/// their checked clause and object identities.
pub struct NativeParentFindings<'a> {
    /// Exact model IR used by the compiled provider.
    pub model: &'a NativeModelIr,
    /// Outcomes in checked invariant and canonical object order.
    pub outcomes: Vec<NativeInvariantOutcome>,
}

/// Invariant outcomes evaluated and bounded before candidate enumeration.
/// The session retains this vector and emits it before candidate rows.
pub struct NativeParentPreflight {
    token_id: u64,
    parent: NativeParentOrdinal,
    global_base: NativeRowOrdinal,
    pinned_parent: std::sync::Arc<[u8]>,
    kernel: Option<std::sync::Arc<dyn NativeSuccessorKernel>>,
    outcomes: Vec<NativeInvariantOutcome>,
    output_bytes: u64,
    scratch_bytes: u64,
}

impl NativeParentPreflight {
    pub(super) fn new(
        parent: NativeParentOrdinal,
        global_base: NativeRowOrdinal,
        pinned_parent: std::sync::Arc<[u8]>,
        outcomes: Vec<NativeInvariantOutcome>,
        output_bytes: u64,
        scratch_bytes: u64,
    ) -> Self {
        Self {
            token_id: NEXT_NATIVE_PREFLIGHT_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
            parent,
            global_base,
            pinned_parent,
            kernel: None,
            outcomes,
            output_bytes,
            scratch_bytes,
        }
    }

    pub(super) fn new_bound(
        parent: NativeParentOrdinal,
        global_base: NativeRowOrdinal,
        pinned_parent: std::sync::Arc<[u8]>,
        kernel: std::sync::Arc<dyn NativeSuccessorKernel>,
        outcomes: Vec<NativeInvariantOutcome>,
        output_bytes: u64,
        scratch_bytes: u64,
    ) -> Self {
        let mut preflight = Self::new(
            parent,
            global_base,
            pinned_parent,
            outcomes,
            output_bytes,
            scratch_bytes,
        );
        preflight.kernel = Some(kernel);
        preflight
    }

    pub(super) fn parent_ordinal(&self) -> NativeParentOrdinal {
        self.parent
    }

    pub(super) fn token_id(&self) -> u64 {
        self.token_id
    }

    pub(super) fn global_base(&self) -> NativeRowOrdinal {
        self.global_base
    }

    pub(super) fn pinned_parent(&self) -> &[u8] {
        &self.pinned_parent
    }

    pub(super) fn pinned_parent_len(&self) -> u64 {
        self.pinned_parent.len() as u64
    }

    pub(super) fn matches_kernel(
        &self,
        kernel: &std::sync::Arc<dyn NativeSuccessorKernel>,
    ) -> bool {
        self.kernel
            .as_ref()
            .is_some_and(|bound| std::sync::Arc::ptr_eq(bound, kernel))
    }
}

impl std::fmt::Debug for NativeParentPreflight {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("NativeParentPreflight")
            .field("token_id", &self.token_id)
            .field("parent", &self.parent)
            .field("global_base", &self.global_base)
            .field("pinned_parent_len", &self.pinned_parent.len())
            .field("outcomes", &self.outcomes)
            .field("output_bytes", &self.output_bytes)
            .field("scratch_bytes", &self.scratch_bytes)
            .finish()
    }
}

/// Result of checking caller bounds before invariant materialization.
#[derive(Debug)]
pub enum NativeParentPreflightResult {
    /// The invariant batch was evaluated within these bounds.
    Ready(NativeParentPreflight),
    /// No invariant evaluation occurred because caller bounds were too small.
    Paused {
        /// Minimum output allowance required.
        required_output_bytes: u64,
        /// Minimum scratch allowance required.
        required_scratch_bytes: u64,
    },
}

/// Parent supplied to one live packed expansion.
pub enum NativeExpansionParent<'a> {
    /// An admitted initial or materialized model state.
    State(&'a ModelSimState),
    /// A packed successor previously emitted by this provider.
    Packed(&'a [u8]),
}

/// First semantic failure in one parent's native expansion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeExpansionStop {
    /// Candidate or invocation position at the failure.
    pub ordinal: NativeExpansionOrdinal,
    /// Original model expansion failure.
    pub failure: ExpansionFailure,
}

/// Provider failure categories remain outside the semantic model result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeKernelProviderFailure {
    /// Host or device allocation failed.
    Allocation,
    /// A cold owner layout has no allocation-size bound for this provider.
    ScratchBoundUnknown,
    /// Native backend initialization, compilation, or invocation failed.
    Backend,
    /// The provider returned malformed or incomplete packed output.
    MalformedOutput,
}

/// Operational native provider failure at a deterministic stream position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeExpansionProviderStop {
    /// Candidate or invocation position where the provider failed.
    pub ordinal: NativeExpansionOrdinal,
    /// Non-semantic provider failure category.
    pub failure: NativeKernelProviderFailure,
}

/// Semantic expansion stop or non-semantic provider failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeExpansionError {
    /// Exact stop produced by the CPU model semantics.
    Semantic(NativeExpansionStop),
    /// Operational failure from the compiled provider.
    Provider(NativeExpansionProviderStop),
}

/// Synchronous consumer of accepted candidates. The provider waits for the
/// visitor before evaluating a later candidate.
pub type NativeExpansionVisitor<'a> =
    dyn FnMut(NativeExpansionCandidate, &mut EvalContext<'_>) -> Result<(), ExpansionFailure> + 'a;

type ModelExpansion = Expansion<ModelTransition, ModelSimState, ModelFinding>;

#[derive(Debug)]
enum MaterializeError {
    Semantic(ExpansionFailure),
    Provider(NativeKernelProviderFailure),
}

impl From<ExpansionFailure> for MaterializeError {
    fn from(failure: ExpansionFailure) -> Self {
        Self::Semantic(failure)
    }
}

impl MaterializeError {
    fn at(self, ordinal: NativeExpansionOrdinal) -> NativeExpansionError {
        match self {
            Self::Semantic(failure) => semantic(ordinal, failure),
            Self::Provider(failure) => provider(ordinal, failure),
        }
    }
}

fn semantic(ordinal: NativeExpansionOrdinal, failure: ExpansionFailure) -> NativeExpansionError {
    NativeExpansionError::Semantic(NativeExpansionStop { ordinal, failure })
}

fn provider(
    ordinal: NativeExpansionOrdinal,
    failure: NativeKernelProviderFailure,
) -> NativeExpansionError {
    NativeExpansionError::Provider(NativeExpansionProviderStop { ordinal, failure })
}

fn malformed() -> MaterializeError {
    MaterializeError::Provider(NativeKernelProviderFailure::MalformedOutput)
}

fn allocation() -> MaterializeError {
    MaterializeError::Provider(NativeKernelProviderFailure::Allocation)
}

impl ModelSystem<'_> {
    /// Maximum canonical text size used while forming transition identities.
    #[must_use]
    pub fn native_transition_text_limit_bytes(&self) -> u64 {
        frames::text_limit_bytes()
    }

    /// Encode the canonical transition identity from an emitted candidate's
    /// descriptor. This consumes the already selected operation, receiver,
    /// and typed ranks; it never replays a provider odometer or frame walk.
    pub fn native_transition_key_for_candidate(
        &self,
        candidate: &NativeExpansionCandidate,
        ctx: &EvalContext<'_>,
    ) -> Result<std::sync::Arc<[u8]>, NativeTransitionKeyError> {
        let descriptor = candidate.transition_descriptor().ok_or_else(|| {
            NativeTransitionKeyError::Stop(provider(
                candidate.ordinal,
                NativeKernelProviderFailure::MalformedOutput,
            ))
        })?;
        let receiver_layout = candidate
            .model
            .layout
            .objects
            .get(descriptor.receiver as usize)
            .ok_or_else(|| {
                NativeTransitionKeyError::Stop(provider(
                    candidate.ordinal,
                    NativeKernelProviderFailure::MalformedOutput,
                ))
            })?;
        let active_variant = receiver_layout
            .variants
            .get(descriptor.active_variant as usize)
            .ok_or_else(|| {
                NativeTransitionKeyError::Stop(provider(
                    candidate.ordinal,
                    NativeKernelProviderFailure::MalformedOutput,
                ))
            })?;
        let reference = candidate
            .model
            .layout
            .references
            .iter()
            .find(|reference| {
                receiver_layout.contains_reference(reference)
                    && active_variant.effective.as_ref() == Some(reference.reference.object_type())
            })
            .ok_or_else(|| {
                NativeTransitionKeyError::Stop(provider(
                    candidate.ordinal,
                    NativeKernelProviderFailure::MalformedOutput,
                ))
            })?;
        let application = self
            .applications
            .get(reference.reference.object_type())
            .into_iter()
            .flatten()
            .find(|application| application.key == descriptor.operation.declaration)
            .ok_or_else(|| {
                NativeTransitionKeyError::Stop(provider(
                    candidate.ordinal,
                    NativeKernelProviderFailure::MalformedOutput,
                ))
            })?;
        let parameters = application.declaration.parameters();
        if parameters.len() != descriptor.argument_ranks.len()
            || parameters.len() != descriptor.operation.parameters.len()
        {
            return Err(NativeTransitionKeyError::Stop(provider(
                candidate.ordinal,
                NativeKernelProviderFailure::MalformedOutput,
            )));
        }
        let mut arguments = Vec::new();
        arguments.try_reserve_exact(parameters.len()).map_err(|_| {
            NativeTransitionKeyError::Stop(provider(
                candidate.ordinal,
                NativeKernelProviderFailure::Allocation,
            ))
        })?;
        for (((_, value_type), parameter), &rank) in parameters
            .iter()
            .zip(&descriptor.operation.parameters)
            .zip(descriptor.argument_ranks)
        {
            let value = native_value_from_ordinal(value_type, &parameter.domain, rank, ctx)
                .map_err(|error| NativeTransitionKeyError::Stop(error.at(candidate.ordinal)))?;
            arguments.push(frames::text_of(&value, self.typing()).map_err(|error| {
                NativeTransitionKeyError::Stop(semantic(candidate.ordinal, error))
            })?);
        }
        let receiver_text = encode::reference_enc(&reference.reference)
            .canonical_text(frames::text_limits())
            .map_err(|_| {
                NativeTransitionKeyError::Stop(provider(
                    candidate.ordinal,
                    NativeKernelProviderFailure::MalformedOutput,
                ))
            })?;
        let transition = ModelTransition::new(
            application.text.clone(),
            Some(receiver_text),
            arguments,
            frames::text_limits(),
        )
        .map_err(|_| {
            NativeTransitionKeyError::Stop(provider(
                candidate.ordinal,
                NativeKernelProviderFailure::MalformedOutput,
            ))
        })?;
        self.shared_transition_key(&transition)
            .map_err(NativeTransitionKeyError::Encoding)
    }

    /// Visit a bounded, one-shot stream of invariant and charged-candidate
    /// events over an ordered set of packed parents. Pages are emitted
    /// synchronously and cannot be resumed in another call; consumers never
    /// enumerate or charge candidate work themselves.
    ///
    /// # Errors
    /// The first semantic/provider stop is returned with its parent, local
    /// ordinal, and global ordinal when representable.
    pub fn native_expand_range<'a, E>(
        &'a self,
        parents: &'a NativeParentRange,
        range: NativeCandidateRange,
        ctx: &mut EvalContext<'_>,
        visitor: &mut NativeExpansionPageVisitor<'a, E>,
    ) -> Option<Result<NativeExpansionRangeSummary, NativeExpansionRangeError<E>>> {
        let kernel = self.native_successors.get()?;
        if parents.rows().is_empty() {
            return Some(Ok(NativeExpansionRangeSummary {
                parents: 0,
                candidates: 0,
                pages: 0,
                charged: 0,
            }));
        }
        if !kernel.supports_candidate_cursor() {
            return None;
        }
        let limit = range.row_limit().get();
        let mut summary = NativeExpansionRangeSummary {
            parents: 0,
            candidates: 0,
            pages: 0,
            charged: 0,
        };
        let mut global_base = 0_u128;
        for parent in parents.rows() {
            let parent_base = global_base;
            let mut page_index = 0_usize;
            let mut events = Vec::new();
            let mut dispatch_failure: Option<(NativeExpansionOrdinal, PageDispatchError<E>)> = None;
            let preflight_result = self.native_parent_preflight(
                parent.ordinal,
                NativeRowOrdinal(global_base),
                NativeExpansionParent::Packed(&parent.packed_state),
                ctx,
                u64::MAX,
                u64::MAX,
            );
            let preflight = match preflight_result {
                Some(Ok(NativeParentPreflightResult::Ready(preflight))) => preflight,
                Some(Ok(NativeParentPreflightResult::Paused { .. })) => {
                    return Some(Err(NativeExpansionRangeError::Stop(range_stop(
                        parent.ordinal,
                        parent_base,
                        NativeExpansionError::Provider(NativeExpansionProviderStop {
                            ordinal: NativeExpansionOrdinal(0),
                            failure: NativeKernelProviderFailure::MalformedOutput,
                        }),
                    ))));
                }
                Some(Err(error)) => {
                    let stop = NativeExpansionRangeError::Stop(error);
                    if let NativeExpansionRangeError::Stop(stop) = &stop {
                        if let Err(failure) = emit_terminal_page(
                            parent.ordinal,
                            &mut page_index,
                            &mut events,
                            visitor,
                            &mut summary.pages,
                        ) {
                            return Some(Err(page_dispatch_error(
                                parent.ordinal,
                                parent_base,
                                stop.ordinal,
                                failure,
                            )));
                        }
                    }
                    return Some(Err(stop));
                }
                None => return None,
            };
            for outcome in preflight.outcomes.iter().cloned() {
                if let Err(failure) = push_expansion_page_event(
                    parent.ordinal,
                    limit,
                    &mut page_index,
                    &mut events,
                    NativeExpansionPageEvent::Invariant(outcome),
                    visitor,
                    &mut summary.pages,
                ) {
                    return Some(Err(page_dispatch_error(
                        parent.ordinal,
                        parent_base,
                        NativeExpansionOrdinal(0),
                        failure,
                    )));
                }
            }

            let Some(cursor) = self.native_expansion_cursor(
                parent.ordinal,
                NativeRowOrdinal(global_base),
                &preflight,
                ctx,
            ) else {
                return None;
            };
            let mut cursor = match cursor {
                Ok(cursor) => cursor,
                Err(error) => {
                    let stop = range_stop(parent.ordinal, parent_base, error);
                    if let Err(failure) = emit_terminal_page(
                        parent.ordinal,
                        &mut page_index,
                        &mut events,
                        visitor,
                        &mut summary.pages,
                    ) {
                        return Some(Err(page_dispatch_error(
                            parent.ordinal,
                            parent_base,
                            stop.ordinal,
                            failure,
                        )));
                    }
                    return Some(Err(NativeExpansionRangeError::Stop(stop)));
                }
            };
            let mut charged = 0_u128;
            loop {
                match cursor.next_candidate() {
                    Ok(Some(candidate)) => {
                        let local_ordinal = candidate.ordinal;
                        if let Err(failure) = push_expansion_page_event(
                            parent.ordinal,
                            limit,
                            &mut page_index,
                            &mut events,
                            NativeExpansionPageEvent::Candidate(candidate),
                            visitor,
                            &mut summary.pages,
                        ) {
                            dispatch_failure = Some((local_ordinal, failure));
                            break;
                        }
                        let Some(candidates) = summary.candidates.checked_add(1) else {
                            dispatch_failure = Some((
                                local_ordinal,
                                PageDispatchError::Provider(
                                    NativeKernelProviderFailure::MalformedOutput,
                                ),
                            ));
                            break;
                        };
                        summary.candidates = candidates;
                        let Some(next_charged) = charged.checked_add(1) else {
                            dispatch_failure = Some((
                                local_ordinal,
                                PageDispatchError::Provider(
                                    NativeKernelProviderFailure::MalformedOutput,
                                ),
                            ));
                            break;
                        };
                        charged = next_charged;
                    }
                    Ok(None) => break,
                    Err(stop) => {
                        if let Err(failure) = emit_terminal_page(
                            parent.ordinal,
                            &mut page_index,
                            &mut events,
                            visitor,
                            &mut summary.pages,
                        ) {
                            return Some(Err(page_dispatch_error(
                                parent.ordinal,
                                parent_base,
                                stop.ordinal,
                                failure,
                            )));
                        }
                        return Some(Err(NativeExpansionRangeError::Stop(stop)));
                    }
                }
            }
            if let Some((ordinal, failure)) = dispatch_failure.take() {
                match failure {
                    PageDispatchError::Consumer(error) => {
                        return Some(Err(NativeExpansionRangeError::Consumer(error)));
                    }
                    PageDispatchError::Provider(failure) => {
                        let stop = range_stop(
                            parent.ordinal,
                            parent_base,
                            NativeExpansionError::Provider(NativeExpansionProviderStop {
                                ordinal,
                                failure,
                            }),
                        );
                        if let Err(failure) = emit_terminal_page(
                            parent.ordinal,
                            &mut page_index,
                            &mut events,
                            visitor,
                            &mut summary.pages,
                        ) {
                            return Some(Err(page_dispatch_error(
                                parent.ordinal,
                                parent_base,
                                ordinal,
                                failure,
                            )));
                        }
                        return Some(Err(NativeExpansionRangeError::Stop(stop)));
                    }
                }
            }
            let Some(total_charged) = summary.charged.checked_add(charged) else {
                let stop = range_stop(
                    parent.ordinal,
                    parent_base,
                    NativeExpansionError::Provider(NativeExpansionProviderStop {
                        ordinal: NativeExpansionOrdinal(charged),
                        failure: NativeKernelProviderFailure::MalformedOutput,
                    }),
                );
                if let Err(failure) = emit_terminal_page(
                    parent.ordinal,
                    &mut page_index,
                    &mut events,
                    visitor,
                    &mut summary.pages,
                ) {
                    return Some(Err(page_dispatch_error(
                        parent.ordinal,
                        parent_base,
                        stop.ordinal,
                        failure,
                    )));
                }
                return Some(Err(NativeExpansionRangeError::Stop(stop)));
            };
            let Some(next_base) = global_base.checked_add(charged) else {
                let stop = range_stop(
                    parent.ordinal,
                    parent_base,
                    NativeExpansionError::Provider(NativeExpansionProviderStop {
                        ordinal: NativeExpansionOrdinal(charged),
                        failure: NativeKernelProviderFailure::MalformedOutput,
                    }),
                );
                if let Err(failure) = emit_terminal_page(
                    parent.ordinal,
                    &mut page_index,
                    &mut events,
                    visitor,
                    &mut summary.pages,
                ) {
                    return Some(Err(page_dispatch_error(
                        parent.ordinal,
                        parent_base,
                        stop.ordinal,
                        failure,
                    )));
                }
                return Some(Err(NativeExpansionRangeError::Stop(stop)));
            };
            let Some(total_parents) = summary.parents.checked_add(1) else {
                let stop = range_stop(
                    parent.ordinal,
                    parent_base,
                    NativeExpansionError::Provider(NativeExpansionProviderStop {
                        ordinal: NativeExpansionOrdinal(charged),
                        failure: NativeKernelProviderFailure::MalformedOutput,
                    }),
                );
                if let Err(failure) = emit_terminal_page(
                    parent.ordinal,
                    &mut page_index,
                    &mut events,
                    visitor,
                    &mut summary.pages,
                ) {
                    return Some(Err(page_dispatch_error(
                        parent.ordinal,
                        parent_base,
                        stop.ordinal,
                        failure,
                    )));
                }
                return Some(Err(NativeExpansionRangeError::Stop(stop)));
            };
            summary.charged = total_charged;
            summary.parents = total_parents;
            global_base = next_base;
            if let Err(failure) = emit_terminal_page(
                parent.ordinal,
                &mut page_index,
                &mut events,
                visitor,
                &mut summary.pages,
            ) {
                return Some(Err(page_dispatch_error(
                    parent.ordinal,
                    parent_base,
                    NativeExpansionOrdinal(charged),
                    failure,
                )));
            }
        }
        Some(Ok(summary))
    }

    /// Stage the compiled parent's complete expansion in the compatibility
    /// representation used by EN-1's current FIFO. The caller retains charge
    /// arbitration, graph admission, and replay.
    ///
    /// # Errors
    /// Original expansion stops and operational provider failures are
    /// returned separately. An installed provider must supply both phases.
    #[implements("FR-1070-AC-1", "FR-120-AC-11")]
    pub fn materialize_native_expansion(
        &self,
        predecessor: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelExpansion, NativeExpansionError> {
        let root = NativeExpansionOrdinal(0);
        let layout = self
            .native_packed_layout(ctx)
            .map_err(|stop| semantic(root, stop))?
            .ok_or_else(|| malformed().at(root))?;
        let packed = layout
            .pack_strict(predecessor.state(), ctx.bounds(), ctx.builder())
            .map_err(|stop| semantic(root, ExpansionFailure::from_stop(stop)))?
            .ok_or_else(|| malformed().at(root))?;
        let logical_len = layout.logical_byte_len();
        let packed_bytes = packed
            .with_row_bytes(|bytes| bytes.get(..logical_len).map(<[u8]>::to_vec))
            .map_err(|_| malformed().at(root))?
            .ok_or_else(|| malformed().at(root))?;
        let parent = self
            .native_invariant_outcomes(NativeExpansionParent::Packed(&packed_bytes), ctx)
            .ok_or_else(|| provider(root, NativeKernelProviderFailure::Backend))??;
        let model = parent.model;
        let mut expansion = ModelExpansion {
            successors: Vec::new(),
            findings: self
                .materialize_native_findings(predecessor, parent, ctx)
                .map_err(|error| error.at(root))?,
        };
        expansion.findings.extend(
            contracts::member_bounds_alone(self, predecessor, ctx)
                .map_err(|stop| semantic(root, stop))?,
        );
        let mut operational = None;
        let mut last_ordinal = None;
        let result = self
            .native_successors
            .get()
            .ok_or_else(|| provider(root, NativeKernelProviderFailure::Backend))?
            .expand_successors(
                self,
                NativeExpansionParent::Packed(&packed_bytes),
                ctx,
                &mut |candidate, ctx| {
                    let ordinal = candidate.ordinal;
                    if !std::ptr::eq(candidate.model.as_ref(), model)
                        || candidate.predecessor.as_ref() != packed_bytes.as_slice()
                        || last_ordinal.is_some_and(|last| last >= ordinal)
                    {
                        operational
                            .get_or_insert((ordinal, NativeKernelProviderFailure::MalformedOutput));
                        return Err(ExpansionFailure::fault(BROKEN));
                    }
                    last_ordinal = Some(ordinal);
                    if candidate.disposition != NativeExpansionCandidateDisposition::Successor {
                        return Ok(());
                    }
                    let staged = self.materialize_native_candidate(predecessor, candidate, ctx);
                    match staged {
                        Ok(successor) => {
                            if expansion.successors.try_reserve(1).is_err() {
                                operational.get_or_insert((
                                    ordinal,
                                    NativeKernelProviderFailure::Allocation,
                                ));
                                return Err(ExpansionFailure::fault(BROKEN));
                            }
                            expansion.successors.push(successor);
                            Ok(())
                        }
                        Err(MaterializeError::Semantic(stop)) => Err(stop),
                        Err(MaterializeError::Provider(failure)) => {
                            operational.get_or_insert((ordinal, failure));
                            Err(ExpansionFailure::fault(BROKEN))
                        }
                    }
                },
            );
        // The visitor's failure value stops enumeration synchronously. The
        // actual operational cause remains with this adapter.
        if let Some((ordinal, failure)) = operational {
            return Err(provider(ordinal, failure));
        }
        let steps =
            result.ok_or_else(|| provider(root, NativeKernelProviderFailure::Backend))??;
        if let Some(last) = last_ordinal.filter(|last| last.0 >= u128::from(steps)) {
            return Err(malformed().at(last));
        }
        if let Some(probe) = self.input().native_probe() {
            probe.expanded(steps, expansion.successors.len());
        }
        Ok(expansion)
    }

    fn materialize_native_candidate(
        &self,
        predecessor: &ModelSimState,
        candidate: NativeExpansionCandidate,
        ctx: &EvalContext<'_>,
    ) -> Result<(ModelTransition, ModelSimState), MaterializeError> {
        let layout = &candidate.model.layout;
        let tail = layout.bit_len % 8;
        if !candidate.invariants.is_empty()
            || candidate
                .post_state
                .as_ref()
                .is_none_or(|state| state.len() != layout.bit_len.div_ceil(8))
            || (tail != 0
                && candidate
                    .post_state
                    .as_ref()
                    .and_then(|state| state.last())
                    .is_some_and(|last| last >> tail != 0))
        {
            return Err(malformed());
        }
        let operation = candidate
            .model
            .operations
            .get(candidate.operation as usize)
            .ok_or_else(malformed)?;
        let receiver = object(layout, candidate.receiver)?;
        let receiver_key = object_key(receiver)?;
        let before = predecessor.state();
        let receiver_state = state_object(before, receiver, receiver_key).ok_or_else(malformed)?;
        let reference = self
            .model
            .object_reference(
                &receiver_state.type_identity,
                receiver_key,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(frames::admission_stop)?;
        if !self.native_operation_applies(reference.object_type(), &operation.declaration) {
            return Err(malformed());
        }
        let application = self
            .applications
            .get(reference.object_type())
            .into_iter()
            .flatten()
            .find(|application| application.key == operation.declaration)
            .ok_or_else(malformed)?;
        let parameters = application.declaration.parameters();
        if parameters.len() != candidate.argument_ranks.len()
            || parameters.len() != operation.parameters.len()
        {
            return Err(malformed());
        }
        let mut arguments = Vec::new();
        arguments
            .try_reserve_exact(parameters.len())
            .map_err(|_| allocation())?;
        for (((_, value_type), parameter), &rank) in parameters
            .iter()
            .zip(&operation.parameters)
            .zip(&candidate.argument_ranks)
        {
            let value = native_value_from_ordinal(value_type, &parameter.domain, rank, ctx)?;
            arguments.push(frames::text_of(&value, self.typing())?);
        }
        let receiver_text = encode::reference_enc(&reference)
            .canonical_text(frames::text_limits())
            .map_err(|_| malformed())?;
        let transition = ModelTransition::new(
            application.text.clone(),
            Some(receiver_text),
            arguments,
            frames::text_limits(),
        )
        .map_err(|_| malformed())?;

        let packed_layout = self.packed_layout(ctx)?.ok_or_else(malformed)?;
        let bytes = candidate.post_state.as_ref().ok_or_else(malformed)?;
        let packed = packed_layout
            .admit_native_bytes(bytes, ctx.bounds(), ctx.builder())
            .map_err(ExpansionFailure::from_stop)?
            .ok_or_else(malformed)?;
        let post = packed_layout
            .unpack(&packed, ctx.bounds(), ctx.builder())
            .map_err(ExpansionFailure::from_stop)?
            .ok_or_else(malformed)?;
        let (created, deleted) = membership_effects(layout, before, &post)?;
        let effect = self.native_effect_for_candidate(before, &post, &created, &deleted, ctx)?;
        let anchor = handler_anchor(&application.text);
        let Some((indices, _)) = predecessor.origin_custody() else {
            return Ok((
                transition,
                predecessor.reached(&self.observation_owner, post, anchor, effect),
            ));
        };
        let indices = if candidate.writes.is_empty() {
            indices.clone()
        } else {
            self.native_candidate_origin_indices(indices, &candidate, ctx)?
        };
        Ok((
            transition,
            predecessor.reached_native(&self.observation_owner, post, anchor, effect, indices),
        ))
    }

    /// Produce the exact native origin index delta for one already emitted
    /// candidate. Both stored-page export and settlement use this same path.
    pub(super) fn native_candidate_origin_delta(
        &self,
        candidate: &NativeExpansionCandidate,
        base: &ReferenceOriginIndices,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<NativeCandidateOriginDelta>, ExpansionFailure> {
        if candidate.disposition != NativeExpansionCandidateDisposition::Successor
            || candidate.writes.is_empty()
        {
            return Ok(None);
        }
        let indices = self.native_candidate_origin_indices(base, candidate, ctx)?;
        let writes = self.native_candidate_origin_writes(candidate)?;
        Ok(Some(NativeCandidateOriginDelta {
            parent: candidate.parent,
            ordinal: candidate.ordinal,
            global_ordinal: candidate.global_ordinal,
            writes,
            indices,
        }))
    }

    fn native_candidate_origin_indices(
        &self,
        base: &ReferenceOriginIndices,
        candidate: &NativeExpansionCandidate,
        ctx: &EvalContext<'_>,
    ) -> Result<ReferenceOriginIndices, ExpansionFailure> {
        let layout = &candidate.model.layout;
        let mut fields = Vec::new();
        fields
            .try_reserve_exact(candidate.writes.len())
            .map_err(|_| {
                ExpansionFailure::allocation(candidate.writes.len().saturating_mul(
                    std::mem::size_of::<(
                        &DeclarationKey,
                        &str,
                        &fsl_semantics::model::state::StateField,
                    )>(),
                ))
            })?;
        for write in &candidate.writes {
            let layout_object =
                object(layout, write.object).map_err(|_| ExpansionFailure::fault(BROKEN))?;
            let key = object_key(layout_object).map_err(|_| ExpansionFailure::fault(BROKEN))?;
            let variant = checked_write_variant(candidate, layout_object, write.variant)?;
            let declaration = variant
                .fields
                .iter()
                .find(|field| field.index == write.field)
                .map(|field| &field.declaration)
                .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
            let field = self
                .fields
                .get(&variant.declaration)
                .and_then(|fields| fields.iter().find(|field| &field.key == declaration))
                .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
            fields.push((&layout_object.identity.population, key, field));
        }
        let origins = ReferenceOrigins::default();
        let rows = self
            .model
            .field_origin_rows_with_budget(
                base,
                fields
                    .into_iter()
                    .map(|(population, key, field)| (population, key, field, &origins)),
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(frames::preparation_stop)?;
        base.with_delta_with_budget(rows, ctx.bounds(), ctx.builder())
            .map_err(frames::preparation_stop)
    }

    fn native_candidate_origin_writes(
        &self,
        candidate: &NativeExpansionCandidate,
    ) -> Result<Vec<NativeCandidateOriginWrite>, ExpansionFailure> {
        let layout = &candidate.model.layout;
        let mut writes = Vec::new();
        writes
            .try_reserve_exact(candidate.writes.len())
            .map_err(|_| {
                ExpansionFailure::allocation(
                    candidate
                        .writes
                        .len()
                        .saturating_mul(std::mem::size_of::<NativeCandidateOriginWrite>()),
                )
            })?;
        for write in &candidate.writes {
            let layout_object =
                object(layout, write.object).map_err(|_| ExpansionFailure::fault(BROKEN))?;
            let variant = checked_write_variant(candidate, layout_object, write.variant)?;
            if !variant
                .fields
                .iter()
                .any(|field| field.index == write.field)
            {
                return Err(ExpansionFailure::fault(BROKEN));
            }
            writes.push(NativeCandidateOriginWrite {
                model: std::sync::Arc::clone(&candidate.model),
                object: write.object,
                variant: write.variant,
                field: write.field,
            });
        }
        Ok(writes)
    }

    fn materialize_native_findings(
        &self,
        state: &ModelSimState,
        findings: NativeParentFindings<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<ModelFinding>, MaterializeError> {
        let mut materialized = Vec::new();
        for outcome in findings
            .outcomes
            .into_iter()
            .filter(|outcome| outcome.violated)
        {
            let claim = findings
                .model
                .invariants
                .get(outcome.invariant as usize)
                .ok_or_else(malformed)?;
            let layout = object(
                &findings.model.layout,
                outcome.object.ok_or_else(malformed)?,
            )?;
            let key = object_key(layout)?;
            let instance = state_object(state.state(), layout, key).ok_or_else(malformed)?;
            let self_object = self
                .model
                .object_reference(&instance.type_identity, key, ctx.bounds(), ctx.builder())
                .map_err(frames::admission_stop)?;
            materialized.try_reserve(1).map_err(|_| allocation())?;
            materialized.push(ModelFinding::InvariantViolated {
                clause: claim.name.clone(),
                self_object,
                anchor: state.required_anchor()?.clone(),
            });
        }
        Ok(materialized)
    }
}

fn push_expansion_page_event<E>(
    parent: NativeParentOrdinal,
    limit: usize,
    page_index: &mut usize,
    events: &mut Vec<NativeExpansionPageEvent>,
    event: NativeExpansionPageEvent,
    visitor: &mut NativeExpansionPageVisitor<'_, E>,
    pages: &mut u128,
) -> Result<(), PageDispatchError<E>> {
    events
        .try_reserve(1)
        .map_err(|_| PageDispatchError::Provider(NativeKernelProviderFailure::Allocation))?;
    events.push(event);
    if events.len() == limit {
        let index = *page_index;
        visitor(NativeExpansionPage {
            parent,
            page_index: index,
            events: std::mem::take(events),
            terminal: false,
        })
        .map_err(PageDispatchError::Consumer)?;
        *pages = pages.checked_add(1).ok_or(PageDispatchError::Provider(
            NativeKernelProviderFailure::MalformedOutput,
        ))?;
        *page_index = page_index
            .checked_add(1)
            .ok_or(PageDispatchError::Provider(
                NativeKernelProviderFailure::MalformedOutput,
            ))?;
    }
    Ok(())
}

fn emit_terminal_page<E>(
    parent: NativeParentOrdinal,
    page_index: &mut usize,
    events: &mut Vec<NativeExpansionPageEvent>,
    visitor: &mut NativeExpansionPageVisitor<'_, E>,
    pages: &mut u128,
) -> Result<(), PageDispatchError<E>> {
    let index = *page_index;
    visitor(NativeExpansionPage {
        parent,
        page_index: index,
        events: std::mem::take(events),
        terminal: true,
    })
    .map_err(PageDispatchError::Consumer)?;
    *pages = pages.checked_add(1).ok_or(PageDispatchError::Provider(
        NativeKernelProviderFailure::MalformedOutput,
    ))?;
    *page_index = page_index
        .checked_add(1)
        .ok_or(PageDispatchError::Provider(
            NativeKernelProviderFailure::MalformedOutput,
        ))?;
    Ok(())
}

fn page_dispatch_error<E>(
    parent: NativeParentOrdinal,
    parent_base: u128,
    local: NativeExpansionOrdinal,
    error: PageDispatchError<E>,
) -> NativeExpansionRangeError<E> {
    match error {
        PageDispatchError::Provider(failure) => NativeExpansionRangeError::Stop(range_stop(
            parent,
            parent_base,
            NativeExpansionError::Provider(NativeExpansionProviderStop {
                ordinal: local,
                failure,
            }),
        )),
        PageDispatchError::Consumer(error) => NativeExpansionRangeError::Consumer(error),
    }
}

pub(super) fn range_stop(
    parent: NativeParentOrdinal,
    global_base: u128,
    error: NativeExpansionError,
) -> NativeExpansionRangeStop {
    let ordinal = match &error {
        NativeExpansionError::Semantic(stop) => stop.ordinal,
        NativeExpansionError::Provider(stop) => stop.ordinal,
    };
    NativeExpansionRangeStop {
        parent,
        ordinal,
        global_ordinal: global_base.checked_add(ordinal.0).map(NativeRowOrdinal),
        error,
    }
}

fn page_capacity_bytes(capacity: usize, len: usize, additional: usize) -> u64 {
    let required_len = len.saturating_add(additional);
    let capacity = capacity.max(required_len);
    capacity
        .saturating_mul(std::mem::size_of::<NativeExpansionPageEvent>())
        .try_into()
        .unwrap_or(u64::MAX)
}

fn global_candidate_ordinal(
    parent_base: u128,
    local: NativeExpansionOrdinal,
) -> Option<NativeRowOrdinal> {
    parent_base.checked_add(local.0).map(NativeRowOrdinal)
}

fn object(layout: &NativeStateLayout, index: u32) -> Result<&NativeObjectLayout, MaterializeError> {
    layout.objects.get(index as usize).ok_or_else(malformed)
}

fn checked_write_variant<'a>(
    candidate: &NativeExpansionCandidate,
    object: &'a NativeObjectLayout,
    variant: u32,
) -> Result<&'a super::native_ir::NativeVariantLayout, ExpansionFailure> {
    let post = candidate
        .post_state
        .as_deref()
        .ok_or_else(|| ExpansionFailure::fault(BROKEN))?;
    if read_packed_bits(post, object.presence_bit, 1) != Some(1)
        || read_packed_bits(post, object.variant_bit, usize::from(object.variant_width))
            != Some(u128::from(variant))
    {
        return Err(ExpansionFailure::fault(BROKEN));
    }
    object
        .variants
        .get(variant as usize)
        .ok_or_else(|| ExpansionFailure::fault(BROKEN))
}

fn object_key(object: &NativeObjectLayout) -> Result<&str, MaterializeError> {
    std::str::from_utf8(&object.identity.key).map_err(|_| malformed())
}

fn state_object<'a>(
    state: &'a ModelState,
    object: &NativeObjectLayout,
    key: &str,
) -> Option<&'a StateObject> {
    state
        .populations
        .get(&object.identity.population)?
        .get(key)
        .map(AsRef::as_ref)
}

type Membership = Vec<(DeclarationKey, String)>;

fn membership_effects(
    layout: &NativeStateLayout,
    pre: &ModelState,
    post: &ModelState,
) -> Result<(Membership, Membership), MaterializeError> {
    let mut created = Vec::new();
    let mut deleted = Vec::new();
    for object in &layout.objects {
        let key = object_key(object)?;
        let from = state_object(pre, object, key);
        let to = state_object(post, object, key);
        let effects = match (from, to) {
            (None, Some(_)) => &mut created,
            (Some(_), None) => &mut deleted,
            (Some(from), Some(to)) if from.type_identity != to.type_identity => {
                return Err(malformed());
            }
            _ => continue,
        };
        effects.try_reserve(1).map_err(|_| allocation())?;
        effects.push((object.identity.population.clone(), key.to_owned()));
    }
    Ok((created, deleted))
}

fn native_value_from_ordinal(
    value_type: &ValueType,
    domain: &NativeValueDomain,
    ordinal: u128,
    ctx: &EvalContext<'_>,
) -> Result<Value, MaterializeError> {
    use NativeValueDomain as Domain;
    let value = match (value_type, domain) {
        (ValueType::Boolean, Domain::Boolean) if ordinal <= 1 => Value::Boolean(ordinal != 0),
        (ValueType::Float(shape), Domain::Binary64)
            if shape.width() == filament_exact::IeeeWidth::Binary64 =>
        {
            let bits = u64::try_from(ordinal).map_err(|_| malformed())?;
            Value::Float(filament_exact::IeeeValue::binary64(bits))
        }
        (
            ValueType::Int(_) | ValueType::Integer,
            Domain::Integer {
                lower_value,
                upper_value,
                ..
            },
        ) => {
            let offset = u64::try_from(ordinal).map_err(|_| malformed())?;
            let value = integer_arithmetic(
                IntegerArithmetic::Add(lower_value, &Integer::from(offset)),
                ctx,
            )
            .map_err(ExpansionFailure::from_stop)?;
            if &value > upper_value.as_ref() {
                return Err(malformed());
            }
            Value::Integer(value)
        }
        (ValueType::Enum(shape), Domain::Enumeration { variants, .. }) => {
            let index = usize::try_from(ordinal).map_err(|_| malformed())?;
            let variant = variants.get(index).ok_or_else(malformed)?;
            if shape.variants().nth(index) != Some(variant) {
                return Err(malformed());
            }
            Value::Enum(filament_exact::EnumMember::construct(
                variant.clone(),
                u32::try_from(index).map_err(|_| malformed())?,
            ))
        }
        (ValueType::Reference(effective), Domain::Reference { identities, .. }) => {
            let index = usize::try_from(ordinal).map_err(|_| malformed())?;
            let reference = identities
                .get(index)
                .filter(|reference| reference.reference.object_type() == effective)
                .ok_or_else(malformed)?;
            Value::Reference(reference.reference.clone())
        }
        (ValueType::Option(shape), Domain::Optional { inner, .. }) => {
            let payload = match ordinal {
                0 => return Err(malformed()), // Null is a field state, never an argument.
                1 => None,
                rank => Some(native_value_from_ordinal(
                    shape.payload(),
                    inner,
                    rank - 2,
                    ctx,
                )?),
            };
            let payload_type = shape
                .payload()
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?;
            match filament_exact::OptionValue::construct_admitted(
                payload_type,
                payload,
                ctx.bounds(),
                ctx.builder(),
            ) {
                filament_exact::Outcome::Completed(value) => value,
                filament_exact::Outcome::Stopped(stop) => {
                    return Err(ExpansionFailure::from_stop(stop).into());
                }
            }
        }
        _ => return Err(malformed()),
    };
    Ok(value)
}

#[cfg(test)]
mod range_tests {
    use super::*;
    use crate::simulation::model::native_ir::{
        NativeInitialStates, NativePackedParentRow, NativeParentRangeError, NativeStateLayout,
    };
    use ix_trace_rs::trace;

    #[trace("FR-1097-AC-7")]
    #[test]
    fn optional_parameter_ranks_materialize_only_authored_arguments() {
        let (bounds, storage) = crate::test_support::context();
        let ty = ValueType::option(ValueType::Boolean, &bounds, &storage).unwrap();
        let ctx = EvalContext::route_root_with_owner(&bounds, storage);
        let domain = NativeValueDomain::Optional {
            inner: Box::new(NativeValueDomain::Boolean),
            depth: 1,
        };
        let decode = |rank| native_value_from_ordinal(&ty, &domain, rank, &ctx);
        assert!(decode(0).is_err());
        for (rank, expected) in [(1, None), (2, Some(false)), (3, Some(true))] {
            let Ok(Value::Option(value)) = decode(rank) else {
                panic!("expected option argument at rank {rank}");
            };
            assert!(
                matches!((value.payload(), expected), (None, None))
                    || matches!((value.payload(), expected),
                (Some(Value::Boolean(actual)), Some(want)) if *actual == want)
            );
        }
        assert!(decode(4).is_err());
    }

    fn parent(ordinal: u128) -> NativePackedParentRow {
        NativePackedParentRow {
            ordinal: NativeParentOrdinal(ordinal),
            packed_state: Vec::new(),
        }
    }

    fn invariant() -> NativeExpansionPageEvent {
        NativeExpansionPageEvent::Invariant(NativeInvariantOutcome {
            invariant: 0,
            object: None,
            violated: false,
        })
    }

    struct CandidateSequence {
        rows: Vec<NativeExpansionCandidate>,
        position: usize,
    }

    impl super::super::NativeCandidateCursor for CandidateSequence {
        fn next_candidate(
            &mut self,
        ) -> Result<Option<NativeExpansionCandidate>, NativeExpansionError> {
            let Some(row) = self.rows.get(self.position) else {
                return Ok(None);
            };
            self.position += 1;
            Ok(Some(NativeExpansionCandidate {
                parent: row.parent,
                ordinal: row.ordinal,
                global_ordinal: row.global_ordinal,
                model: row.model.clone(),
                operation: row.operation,
                receiver: row.receiver,
                argument_ranks: row.argument_ranks.clone(),
                predecessor: row.predecessor.clone(),
                disposition: row.disposition,
                post_state: row.post_state.clone(),
                writes: row.writes.clone(),
                invariants: row.invariants.clone(),
                transition_key: None,
            }))
        }

        fn advance_bounded(
            &mut self,
            allowance: NativeCandidateAdvanceAllowance,
        ) -> Result<NativeCandidateAdvance, NativeExpansionError> {
            let Some(row) = self.rows.get(self.position) else {
                return Ok(NativeCandidateAdvance::Complete);
            };
            let output_bytes = candidate_output_bound(row);
            let scratch_bytes = candidate_scratch_bound(row, output_bytes);
            let ordinal = row.ordinal;
            if output_bytes > allowance.output_bytes || scratch_bytes > allowance.scratch_bytes {
                return Ok(NativeCandidateAdvance::Paused {
                    required_output_bytes: output_bytes,
                    required_scratch_bytes: scratch_bytes,
                });
            }
            let candidate = self.next_candidate()?.ok_or_else(|| {
                NativeExpansionError::Provider(NativeExpansionProviderStop {
                    ordinal,
                    failure: NativeKernelProviderFailure::MalformedOutput,
                })
            })?;
            Ok(NativeCandidateAdvance::Candidate {
                candidate,
                output_bytes,
                scratch_bytes,
            })
        }
    }

    struct StoppedCandidateCursor;

    impl super::super::NativeCandidateCursor for StoppedCandidateCursor {
        fn next_candidate(
            &mut self,
        ) -> Result<Option<NativeExpansionCandidate>, NativeExpansionError> {
            Err(NativeExpansionError::Provider(
                NativeExpansionProviderStop {
                    ordinal: NativeExpansionOrdinal(2),
                    failure: NativeKernelProviderFailure::Backend,
                },
            ))
        }

        fn advance_bounded(
            &mut self,
            _allowance: NativeCandidateAdvanceAllowance,
        ) -> Result<NativeCandidateAdvance, NativeExpansionError> {
            self.next_candidate()
                .map(|_| NativeCandidateAdvance::Complete)
        }
    }

    struct CandidateThenStop {
        row: Option<NativeExpansionCandidate>,
    }

    struct ChargedPendingCursor {
        row: Option<NativeExpansionCandidate>,
        charged: bool,
        charges: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    }

    impl super::super::NativeCandidateCursor for ChargedPendingCursor {
        fn next_candidate(
            &mut self,
        ) -> Result<Option<NativeExpansionCandidate>, NativeExpansionError> {
            if self.row.is_some() && !self.charged {
                self.charged = true;
                self.charges
                    .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            }
            Ok(self.row.take())
        }

        fn advance_bounded(
            &mut self,
            allowance: NativeCandidateAdvanceAllowance,
        ) -> Result<NativeCandidateAdvance, NativeExpansionError> {
            let Some(row) = self.row.as_ref() else {
                return Ok(NativeCandidateAdvance::Complete);
            };
            if !self.charged {
                self.charged = true;
                self.charges
                    .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            }
            let output_bytes = candidate_output_bound(row);
            let scratch_bytes = candidate_scratch_bound(row, output_bytes);
            if output_bytes > allowance.output_bytes || scratch_bytes > allowance.scratch_bytes {
                return Ok(NativeCandidateAdvance::Paused {
                    required_output_bytes: output_bytes,
                    required_scratch_bytes: scratch_bytes,
                });
            }
            Ok(NativeCandidateAdvance::Candidate {
                candidate: self.row.take().expect("retained candidate"),
                output_bytes,
                scratch_bytes,
            })
        }
    }

    impl super::super::NativeCandidateCursor for CandidateThenStop {
        fn next_candidate(
            &mut self,
        ) -> Result<Option<NativeExpansionCandidate>, NativeExpansionError> {
            if let Some(row) = self.row.take() {
                return Ok(Some(row));
            }
            Err(NativeExpansionError::Provider(
                NativeExpansionProviderStop {
                    ordinal: NativeExpansionOrdinal(1),
                    failure: NativeKernelProviderFailure::Backend,
                },
            ))
        }

        fn advance_bounded(
            &mut self,
            allowance: NativeCandidateAdvanceAllowance,
        ) -> Result<NativeCandidateAdvance, NativeExpansionError> {
            if let Some(row) = self.row.as_ref() {
                let output_bytes = candidate_output_bound(row);
                let scratch_bytes = candidate_scratch_bound(row, output_bytes);
                if output_bytes > allowance.output_bytes || scratch_bytes > allowance.scratch_bytes
                {
                    return Ok(NativeCandidateAdvance::Paused {
                        required_output_bytes: output_bytes,
                        required_scratch_bytes: scratch_bytes,
                    });
                }
            }
            self.next_candidate().map(|candidate| match candidate {
                Some(candidate) => NativeCandidateAdvance::Candidate {
                    output_bytes: candidate_output_bound(&candidate),
                    scratch_bytes: candidate_scratch_bound(
                        &candidate,
                        candidate_output_bound(&candidate),
                    ),
                    candidate,
                },
                None => NativeCandidateAdvance::Complete,
            })
        }
    }

    struct CandidateThenLimit {
        row: Option<NativeExpansionCandidate>,
    }

    impl super::super::NativeCandidateCursor for CandidateThenLimit {
        fn next_candidate(
            &mut self,
        ) -> Result<Option<NativeExpansionCandidate>, NativeExpansionError> {
            if let Some(row) = self.row.take() {
                return Ok(Some(row));
            }
            let stop = fsl_foundation::stop_record::StopRecord::named_limit(
                fsl_foundation::stop_record::StopCause::SearchLimit,
                "expansion.max_candidates",
                1,
                2,
                fsl_foundation::stop_record::StopUnit::Count,
            )
            .expect("valid candidate limit record");
            Err(NativeExpansionError::Semantic(NativeExpansionStop {
                ordinal: NativeExpansionOrdinal(1),
                failure: ExpansionFailure::Stopped(stop),
            }))
        }

        fn advance_bounded(
            &mut self,
            allowance: NativeCandidateAdvanceAllowance,
        ) -> Result<NativeCandidateAdvance, NativeExpansionError> {
            if let Some(row) = self.row.as_ref() {
                let output_bytes = candidate_output_bound(row);
                let scratch_bytes = candidate_scratch_bound(row, output_bytes);
                if output_bytes > allowance.output_bytes || scratch_bytes > allowance.scratch_bytes
                {
                    return Ok(NativeCandidateAdvance::Paused {
                        required_output_bytes: output_bytes,
                        required_scratch_bytes: scratch_bytes,
                    });
                }
            }
            self.next_candidate().map(|candidate| match candidate {
                Some(candidate) => NativeCandidateAdvance::Candidate {
                    output_bytes: candidate_output_bound(&candidate),
                    scratch_bytes: candidate_scratch_bound(
                        &candidate,
                        candidate_output_bound(&candidate),
                    ),
                    candidate,
                },
                None => NativeCandidateAdvance::Complete,
            })
        }
    }

    fn candidate_output_bound(row: &NativeExpansionCandidate) -> u64 {
        (std::mem::size_of::<NativeExpansionCandidate>()
            + row.argument_ranks.len() * std::mem::size_of::<u128>()
            + row.post_state.as_ref().map_or(0, Vec::len)
            + row.writes.len() * std::mem::size_of::<NativeCandidateWrite>()
            + row.invariants.len() * std::mem::size_of::<NativeInvariantOutcome>()
            + row
                .transition_key
                .as_ref()
                .and_then(|key| match key {
                    NativeTransitionKeyOutcome::Encoded(bytes) => Some(bytes.len()),
                    NativeTransitionKeyOutcome::Refused(_)
                    | NativeTransitionKeyOutcome::DeferredStop(_) => None,
                })
                .unwrap_or(0)) as u64
    }

    fn candidate_scratch_bound(row: &NativeExpansionCandidate, output_bytes: u64) -> u64 {
        output_bytes.saturating_add(row.predecessor.len() as u64)
    }

    fn session_scratch_bound(candidate_scratch_bytes: u64, max_rows: usize) -> u64 {
        candidate_scratch_bytes
            .saturating_add((max_rows * std::mem::size_of::<NativeExpansionPageEvent>()) as u64)
    }

    fn candidate(
        ordinal: u128,
        disposition: NativeExpansionCandidateDisposition,
    ) -> NativeExpansionCandidate {
        NativeExpansionCandidate {
            parent: NativeParentOrdinal(0),
            ordinal: NativeExpansionOrdinal(ordinal),
            global_ordinal: NativeRowOrdinal(ordinal),
            model: std::sync::Arc::new(NativeModelIr {
                layout: NativeStateLayout {
                    objects: Vec::new(),
                    references: Vec::new(),
                    bit_len: 0,
                },
                initial: NativeInitialStates::ReferenceGenerator,
                operations: Vec::new(),
                invariants: Vec::new(),
            }),
            operation: 0,
            receiver: 0,
            argument_ranks: Vec::new(),
            predecessor: std::sync::Arc::<[u8]>::from(Vec::new()),
            disposition,
            post_state: None,
            writes: Vec::new(),
            invariants: Vec::new(),
            transition_key: None,
        }
    }

    #[test]
    fn prepared_range_rejects_successor_findings_in_both_cursor_modes() {
        for bounded in [false, true] {
            let mut row = candidate(2, NativeExpansionCandidateDisposition::Successor);
            row.invariants.push(NativeInvariantOutcome {
                invariant: 0,
                object: Some(0),
                violated: true,
            });
            let mut cursor = NativeExpansionCursor::new(
                Box::new(CandidateSequence {
                    rows: vec![
                        row,
                        candidate(3, NativeExpansionCandidateDisposition::Successor),
                    ],
                    position: 0,
                }),
                NativeParentOrdinal(7),
                NativeRowOrdinal(41),
                0,
                0,
            );
            let allowance = || NativeCandidateAdvanceAllowance {
                output_bytes: u64::MAX,
                scratch_bytes: u64::MAX,
            };
            let stop = if bounded {
                cursor.advance_bounded(allowance()).unwrap_err()
            } else {
                cursor.next_candidate().unwrap_err()
            };
            assert_eq!(stop.parent, NativeParentOrdinal(7));
            assert_eq!(stop.global_ordinal, Some(NativeRowOrdinal(43)));
            assert!(matches!(
                stop.error,
                NativeExpansionError::Provider(NativeExpansionProviderStop {
                    ordinal: NativeExpansionOrdinal(2),
                    failure: NativeKernelProviderFailure::MalformedOutput,
                })
            ));
            assert!(matches!(
                cursor.advance_bounded(allowance()),
                Ok(NativeCandidateAdvance::Complete)
            ));
            assert!(cursor.next_candidate().unwrap().is_none());
        }
    }

    #[test]
    fn retained_cursor_preserves_rejected_rows_and_global_identity_across_calls() {
        let one_shot = [
            (
                NativeExpansionOrdinal(0),
                NativeExpansionCandidateDisposition::PreconditionRejected,
            ),
            (
                NativeExpansionOrdinal(1),
                NativeExpansionCandidateDisposition::FrameRejected,
            ),
            (
                NativeExpansionOrdinal(2),
                NativeExpansionCandidateDisposition::Successor,
            ),
        ];
        let rows = vec![
            candidate(0, NativeExpansionCandidateDisposition::PreconditionRejected),
            candidate(1, NativeExpansionCandidateDisposition::FrameRejected),
            candidate(2, NativeExpansionCandidateDisposition::Successor),
        ];
        let provider = CandidateSequence { rows, position: 0 };
        let mut cursor = NativeExpansionCursor::new(
            Box::new(provider),
            NativeParentOrdinal(7),
            NativeRowOrdinal(41),
            0,
            0,
        );
        let first = cursor
            .next_candidate()
            .expect("first row is valid")
            .expect("first row exists");
        let second = cursor
            .next_candidate()
            .expect("second row is valid")
            .expect("second row exists");
        let third = cursor
            .next_candidate()
            .expect("third row is valid")
            .expect("third row exists");

        assert_eq!(first.parent, NativeParentOrdinal(7));
        assert_eq!(first.global_ordinal, NativeRowOrdinal(41));
        assert_eq!(
            first.disposition,
            NativeExpansionCandidateDisposition::PreconditionRejected
        );
        assert_eq!(second.ordinal, NativeExpansionOrdinal(1));
        assert_eq!(second.global_ordinal, NativeRowOrdinal(42));
        assert_eq!(
            second.disposition,
            NativeExpansionCandidateDisposition::FrameRejected
        );
        assert_eq!(third.ordinal, NativeExpansionOrdinal(2));
        assert_eq!(third.global_ordinal, NativeRowOrdinal(43));
        assert_eq!(
            third.disposition,
            NativeExpansionCandidateDisposition::Successor
        );
        assert_eq!(
            [first, second, third].map(|row| (row.ordinal, row.disposition)),
            one_shot,
            "paged cursor rows preserve the synchronous walk's identity and order"
        );
        assert!(cursor
            .next_candidate()
            .expect("cursor terminates")
            .is_none());
    }

    #[test]
    fn stored_session_stops_before_a_skipped_ordinal_across_pages() {
        let cursor = NativeExpansionCursor::new(
            Box::new(CandidateSequence {
                rows: [0, 2]
                    .map(|n| {
                        candidate(n, NativeExpansionCandidateDisposition::PreconditionRejected)
                    })
                    .into(),
                position: 0,
            }),
            NativeParentOrdinal(4),
            NativeRowOrdinal(19),
            0,
            0,
        );
        let mut session = NativeExpansionSession::new(
            cursor,
            NativeParentPreflight {
                token_id: 0,
                parent: NativeParentOrdinal(4),
                global_base: NativeRowOrdinal(19),
                pinned_parent: std::sync::Arc::from([]),
                kernel: None,
                outcomes: Vec::new(),
                output_bytes: 0,
                scratch_bytes: 0,
            },
        )
        .unwrap();
        assert_eq!(session.next_page(1, u64::MAX, u64::MAX).events.len(), 1);
        let page = session.next_page(1, u64::MAX, u64::MAX);
        assert!(page.events.is_empty());
        assert!(matches!(
            page.state,
            NativeExpansionPageState::Stopped(NativeExpansionRangeStop {
                ordinal: NativeExpansionOrdinal(1),
                global_ordinal: Some(NativeRowOrdinal(20)),
                error: NativeExpansionError::Provider(NativeExpansionProviderStop {
                    failure: NativeKernelProviderFailure::MalformedOutput,
                    ..
                }),
                ..
            })
        ));
    }

    #[test]
    fn bounded_session_pauses_without_advancing_then_resumes_once() {
        let row = candidate(0, NativeExpansionCandidateDisposition::PreconditionRejected);
        let output_bound = candidate_output_bound(&row);
        let scratch_bound = session_scratch_bound(candidate_scratch_bound(&row, output_bound), 1);
        let page_scratch_bound =
            scratch_bound.saturating_add(std::mem::size_of::<NativeExpansionPageEvent>() as u64);
        let cursor = NativeExpansionCursor::new(
            Box::new(CandidateSequence {
                rows: vec![row],
                position: 0,
            }),
            NativeParentOrdinal(4),
            NativeRowOrdinal(19),
            0,
            0,
        );
        let preflight = NativeParentPreflight {
            token_id: 0,
            parent: NativeParentOrdinal(4),
            global_base: NativeRowOrdinal(19),
            pinned_parent: std::sync::Arc::from([]),
            kernel: None,
            outcomes: Vec::new(),
            output_bytes: 0,
            scratch_bytes: 0,
        };
        let mut session = NativeExpansionSession::new(cursor, preflight).unwrap();
        let paused = session.next_page(1, output_bound - 1, page_scratch_bound);
        assert!(matches!(
            paused.state,
            NativeExpansionPageState::Paused { .. }
        ));
        assert!(paused.events.is_empty());
        assert_eq!(paused.next_global_ordinal, NativeRowOrdinal(19));

        let page = session.next_page(1, output_bound, page_scratch_bound);
        assert_eq!(page.events.len(), 1);
        assert_eq!(page.next_local_ordinal, NativeExpansionOrdinal(1));
        assert_eq!(page.next_global_ordinal, NativeRowOrdinal(20));
        assert!(matches!(page.state, NativeExpansionPageState::More));

        let complete = session.next_page(1, output_bound, page_scratch_bound);
        assert!(complete.events.is_empty());
        assert!(matches!(complete.state, NativeExpansionPageState::Complete));
    }

    #[test]
    fn page_output_and_scratch_allowances_pause_independently() {
        let make_session = || {
            let row = candidate(0, NativeExpansionCandidateDisposition::PreconditionRejected);
            let cursor = NativeExpansionCursor::new(
                Box::new(CandidateSequence {
                    rows: vec![row],
                    position: 0,
                }),
                NativeParentOrdinal(5),
                NativeRowOrdinal(20),
                0,
                0,
            );
            NativeExpansionSession::new(
                cursor,
                NativeParentPreflight {
                    token_id: 0,
                    parent: NativeParentOrdinal(5),
                    global_base: NativeRowOrdinal(20),
                    pinned_parent: std::sync::Arc::from([]),
                    kernel: None,
                    outcomes: Vec::new(),
                    output_bytes: 0,
                    scratch_bytes: 0,
                },
            )
            .unwrap()
        };
        let mut output_limited = make_session();
        let output_pause = output_limited.next_page(1, 0, u64::MAX);
        assert!(matches!(
            output_pause.state,
            NativeExpansionPageState::Paused {
                required_output_bytes: bytes,
                ..
            } if bytes > 0
        ));

        let mut scratch_limited = make_session();
        let scratch_pause = scratch_limited.next_page(1, u64::MAX, 0);
        assert!(matches!(
            scratch_pause.state,
            NativeExpansionPageState::Paused {
                required_scratch_bytes: bytes,
                ..
            } if bytes > 0
        ));
    }

    #[test]
    fn budget_pause_keeps_a_charged_candidate_pending_without_recharge() {
        let row = candidate(0, NativeExpansionCandidateDisposition::PreconditionRejected);
        let output_bound = candidate_output_bound(&row);
        let scratch_bound = session_scratch_bound(candidate_scratch_bound(&row, output_bound), 1);
        let page_scratch_bound =
            scratch_bound.saturating_add(std::mem::size_of::<NativeExpansionPageEvent>() as u64);
        let charges = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let cursor = NativeExpansionCursor::new(
            Box::new(ChargedPendingCursor {
                row: Some(row),
                charged: false,
                charges: charges.clone(),
            }),
            NativeParentOrdinal(11),
            NativeRowOrdinal(90),
            0,
            0,
        );
        let mut session = NativeExpansionSession::new(
            cursor,
            NativeParentPreflight {
                token_id: 0,
                parent: NativeParentOrdinal(11),
                global_base: NativeRowOrdinal(90),
                pinned_parent: std::sync::Arc::from([]),
                kernel: None,
                outcomes: Vec::new(),
                output_bytes: 0,
                scratch_bytes: 0,
            },
        )
        .unwrap();
        let paused = session.next_page(1, output_bound - 1, page_scratch_bound);
        assert!(matches!(
            paused.state,
            NativeExpansionPageState::Paused { .. }
        ));
        assert_eq!(charges.load(std::sync::atomic::Ordering::SeqCst), 1);
        let resumed = session.next_page(1, output_bound, page_scratch_bound);
        assert_eq!(resumed.events.len(), 1);
        assert_eq!(charges.load(std::sync::atomic::Ordering::SeqCst), 1);
    }

    #[test]
    fn bounded_page_split_before_stop_preserves_partial_rows_and_stop_identity() {
        let row = candidate(0, NativeExpansionCandidateDisposition::PreconditionRejected);
        let output_bound = candidate_output_bound(&row);
        let scratch_bound = session_scratch_bound(candidate_scratch_bound(&row, output_bound), 1);
        let cursor = NativeExpansionCursor::new(
            Box::new(CandidateThenStop { row: Some(row) }),
            NativeParentOrdinal(7),
            NativeRowOrdinal(30),
            0,
            0,
        );
        let mut session = NativeExpansionSession::new(
            cursor,
            NativeParentPreflight {
                token_id: 0,
                parent: NativeParentOrdinal(7),
                global_base: NativeRowOrdinal(30),
                pinned_parent: std::sync::Arc::from([]),
                kernel: None,
                outcomes: Vec::new(),
                output_bytes: 0,
                scratch_bytes: 0,
            },
        )
        .unwrap();
        let first = session.next_page(1, output_bound, scratch_bound);
        assert_eq!(first.events.len(), 1);
        assert!(matches!(first.state, NativeExpansionPageState::More));
        let second = session.next_page(1, output_bound, scratch_bound);
        assert!(second.events.is_empty());
        let NativeExpansionPageState::Stopped(stop) = second.state else {
            panic!("expected the original provider stop");
        };
        assert_eq!(stop.parent, NativeParentOrdinal(7));
        assert_eq!(stop.ordinal, NativeExpansionOrdinal(1));
        assert_eq!(stop.global_ordinal, Some(NativeRowOrdinal(31)));
        let repeated = session.next_page(1, output_bound, scratch_bound);
        let NativeExpansionPageState::Stopped(repeated_stop) = repeated.state else {
            panic!("terminal stop must remain sticky");
        };
        assert_eq!(repeated_stop, stop);
        assert_eq!(repeated.next_global_ordinal, NativeRowOrdinal(31));
    }

    #[test]
    fn deferred_key_refusal_does_not_override_later_candidate_stop() {
        let mut row = candidate(0, NativeExpansionCandidateDisposition::PreconditionRejected);
        row.transition_key = Some(NativeTransitionKeyOutcome::Refused(
            fsl_foundation::diagnostic::EncodingRefusal::NoEncoding("oversized fixture".into()),
        ));
        let output_bound = candidate_output_bound(&row);
        let scratch_bound = session_scratch_bound(candidate_scratch_bound(&row, output_bound), 1);
        let cursor = NativeExpansionCursor::new(
            Box::new(CandidateThenStop { row: Some(row) }),
            NativeParentOrdinal(8),
            NativeRowOrdinal(40),
            0,
            0,
        );
        let mut session = NativeExpansionSession::new(
            cursor,
            NativeParentPreflight {
                token_id: 0,
                parent: NativeParentOrdinal(8),
                global_base: NativeRowOrdinal(40),
                pinned_parent: std::sync::Arc::from([]),
                kernel: None,
                outcomes: Vec::new(),
                output_bytes: 0,
                scratch_bytes: 0,
            },
        )
        .unwrap();
        let first = session.next_page(1, output_bound, scratch_bound);
        assert!(matches!(first.state, NativeExpansionPageState::More));
        let second = session.next_page(1, output_bound, scratch_bound);
        let NativeExpansionPageState::Stopped(stop) = second.state else {
            panic!("later provider stop must precede the deferred key refusal");
        };
        assert!(matches!(
            stop.error,
            NativeExpansionError::Provider(NativeExpansionProviderStop {
                failure: NativeKernelProviderFailure::Backend,
                ..
            })
        ));
    }

    #[test]
    fn oversized_key_refusal_defers_to_later_max_candidate_stop() {
        let mut row = candidate(0, NativeExpansionCandidateDisposition::PreconditionRejected);
        row.transition_key = Some(NativeTransitionKeyOutcome::Refused(
            fsl_foundation::diagnostic::EncodingRefusal::NoEncoding("oversized fixture".into()),
        ));
        let output_bound = candidate_output_bound(&row);
        let scratch_bound = session_scratch_bound(candidate_scratch_bound(&row, output_bound), 2);
        let cursor = NativeExpansionCursor::new(
            Box::new(CandidateThenLimit { row: Some(row) }),
            NativeParentOrdinal(10),
            NativeRowOrdinal(80),
            0,
            0,
        );
        let mut session = NativeExpansionSession::new(
            cursor,
            NativeParentPreflight {
                token_id: 0,
                parent: NativeParentOrdinal(10),
                global_base: NativeRowOrdinal(80),
                pinned_parent: std::sync::Arc::from([]),
                kernel: None,
                outcomes: Vec::new(),
                output_bytes: 0,
                scratch_bytes: 0,
            },
        )
        .unwrap();
        let page = session.next_page(2, output_bound * 2, scratch_bound);
        let NativeExpansionPageState::Stopped(stop) = page.state else {
            panic!("candidate limit must outrank the deferred key refusal");
        };
        let NativeExpansionError::Semantic(stop) = stop.error else {
            panic!("expected semantic candidate limit");
        };
        assert!(matches!(
            stop.failure,
            ExpansionFailure::Stopped(ref record)
                if record.setting.as_deref() == Some("expansion.max_candidates")
        ));
    }

    #[test]
    fn ordered_range_rejects_unbound_complete_page_commit() {
        let parents = NativeParentRange::new(vec![
            super::super::native_ir::NativePackedParentRow {
                ordinal: NativeParentOrdinal(1),
                packed_state: Vec::new(),
            },
            super::super::native_ir::NativePackedParentRow {
                ordinal: NativeParentOrdinal(2),
                packed_state: Vec::new(),
            },
            super::super::native_ir::NativePackedParentRow {
                ordinal: NativeParentOrdinal(3),
                packed_state: Vec::new(),
            },
        ])
        .unwrap();
        let preflight = NativeParentPreflight::new(
            NativeParentOrdinal(1),
            NativeRowOrdinal(0),
            std::sync::Arc::from([]),
            Vec::new(),
            0,
            0,
        );
        let cursor = NativeExpansionCursor::new(
            Box::new(CandidateSequence {
                rows: Vec::new(),
                position: 0,
            }),
            NativeParentOrdinal(1),
            NativeRowOrdinal(0),
            0,
            preflight.token_id(),
        );
        let mut session = NativeExpansionSession::new(cursor, preflight).unwrap();
        let page = session.next_page(1, 0, 0);
        let mut range = NativeExpansionRangeSession::new(&parents, NativeRowOrdinal(0));
        range.active_parent = Some(page.parent);
        range.active_session = Some(session.session_id.wrapping_add(1));
        assert!(!range.commit_complete_parent(&page));
        range.active_session = Some(session.session_id);
        assert!(range.commit_complete_parent(&page));
        assert_eq!(range.parent_index, 1);
    }

    #[test]
    fn session_rejects_a_same_shape_preflight_from_another_token() {
        let parent = NativeParentOrdinal(12);
        let global_base = NativeRowOrdinal(77);
        let cursor_token = NativeParentPreflight::new(
            parent,
            global_base,
            std::sync::Arc::from([0x5a]),
            Vec::new(),
            0,
            0,
        );
        let other_token = NativeParentPreflight::new(
            parent,
            global_base,
            std::sync::Arc::from([0x5a]),
            Vec::new(),
            0,
            0,
        );
        let cursor = NativeExpansionCursor::new(
            Box::new(CandidateSequence {
                rows: Vec::new(),
                position: 0,
            }),
            parent,
            global_base,
            1,
            cursor_token.token_id(),
        );
        assert!(NativeExpansionSession::new(cursor, other_token).is_none());
    }

    #[test]
    fn high_fanout_pages_hold_fixed_independent_byte_budgets() {
        let rows = (0..4)
            .map(|ordinal| {
                candidate(
                    ordinal,
                    NativeExpansionCandidateDisposition::PreconditionRejected,
                )
            })
            .collect::<Vec<_>>();
        let output_bound = candidate_output_bound(&rows[0]);
        let scratch_bound = candidate_scratch_bound(&rows[0], output_bound);
        let cursor = NativeExpansionCursor::new(
            Box::new(CandidateSequence { rows, position: 0 }),
            NativeParentOrdinal(9),
            NativeRowOrdinal(50),
            0,
            0,
        );
        let mut session = NativeExpansionSession::new(
            cursor,
            NativeParentPreflight {
                token_id: 0,
                parent: NativeParentOrdinal(9),
                global_base: NativeRowOrdinal(50),
                pinned_parent: std::sync::Arc::from([]),
                kernel: None,
                outcomes: Vec::new(),
                output_bytes: 0,
                scratch_bytes: 0,
            },
        )
        .unwrap();
        let page_storage = 2 * std::mem::size_of::<NativeExpansionPageEvent>() as u64;
        let page = session.next_page(2, output_bound * 2, scratch_bound + page_storage);
        assert_eq!(page.events.len(), 2);
        assert_eq!(page.output_bytes, output_bound * 2);
        assert!(matches!(page.state, NativeExpansionPageState::More));
        assert!(page.scratch_bytes <= scratch_bound + page_storage);
    }

    #[test]
    fn descriptor_preserves_full_decimal_rank_order_without_sorting() {
        let mut row = candidate(0, NativeExpansionCandidateDisposition::PreconditionRejected);
        row.argument_ranks = vec![10, 2];
        row.model = std::sync::Arc::new(NativeModelIr {
            layout: NativeStateLayout {
                objects: vec![NativeObjectLayout {
                    identity: super::super::native_ir::NativeObjectIdentity {
                        population: filament_checked::key::DeclarationKey {
                            package: "decimal".into(),
                            node: "P".into(),
                        },
                        key: b"receiver".to_vec(),
                        universe: None,
                    },
                    variants: vec![super::super::native_ir::NativeVariantLayout {
                        declaration: filament_checked::key::DeclarationKey {
                            package: "decimal".into(),
                            node: "P".into(),
                        },
                        effective: None,
                        conforms_to: Vec::new(),
                        fields: Vec::new(),
                    }],
                    presence_bit: 0,
                    variant_bit: 1,
                    variant_width: 0,
                }],
                references: Vec::new(),
                bit_len: 1,
            },
            initial: NativeInitialStates::ReferenceGenerator,
            operations: vec![super::super::native_ir::NativeOperation {
                declaration: filament_checked::key::DeclarationKey {
                    package: "decimal".into(),
                    node: "step".into(),
                },
                operation_text: "step".into(),
                receiver_variant: filament_checked::key::DeclarationKey {
                    package: "decimal".into(),
                    node: "P".into(),
                },
                parameters: Vec::new(),
                preconditions: Vec::new(),
                postconditions: Vec::new(),
                frame: Vec::new(),
                candidate_order: Vec::new(),
                locus: super::super::native_ir::NativeSourceLocus {
                    declaration: filament_checked::key::DeclarationKey {
                        package: "decimal".into(),
                        node: "step".into(),
                    },
                    node: super::super::native_ir::NativeIrNodeIdentity::Declaration(
                        filament_checked::key::DeclarationKey {
                            package: "decimal".into(),
                            node: "step".into(),
                        },
                    ),
                    artifact_id: None,
                    coordinates: None,
                },
            }],
            invariants: Vec::new(),
        });
        row.predecessor = std::sync::Arc::<[u8]>::from(vec![0]);
        let descriptor = row.transition_descriptor().unwrap();
        assert_eq!(descriptor.argument_ranks, [10, 2]);
    }

    #[test]
    fn emitted_decimal_keys_match_shared_identity_for_rank_order_2_then_10() {
        let limits = filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: 1 << 20,
        };
        let transitions = ["2", "10"].map(|argument| {
            ModelTransition::new(
                "\"step\"".to_owned(),
                Some("\"receiver\"".to_owned()),
                vec![argument.to_owned()],
                frames::text_limits(),
            )
            .expect("valid decimal transition")
        });
        let mut rows = [2_u128, 10_u128].map(|rank| {
            let mut row = candidate(
                rank,
                NativeExpansionCandidateDisposition::PreconditionRejected,
            );
            row.argument_ranks = vec![rank];
            row
        });
        for ((row, transition), expected_rank) in
            rows.iter_mut().zip(&transitions).zip([2_u128, 10])
        {
            let bytes = crate::simulation::key::canonical_bytes(transition, limits)
                .expect("canonical transition bytes");
            row.transition_key = Some(NativeTransitionKeyOutcome::Encoded(std::sync::Arc::from(
                bytes.clone(),
            )));
            assert_eq!(row.argument_ranks, [expected_rank]);
            let NativeTransitionKeyOutcome::Encoded(actual) = row.transition_key.as_ref().unwrap()
            else {
                panic!("expected emitted key bytes");
            };
            assert_eq!(actual.as_ref(), bytes.as_slice());
        }
    }

    #[test]
    fn retained_cursor_preserves_parent_and_stop_global_ordinal() {
        let mut cursor = NativeExpansionCursor::new(
            Box::new(StoppedCandidateCursor),
            NativeParentOrdinal(12),
            NativeRowOrdinal(70),
            0,
            0,
        );
        let stop = match cursor.next_candidate() {
            Err(stop) => stop,
            Ok(_) => panic!("provider stop is retained"),
        };
        assert_eq!(stop.parent, NativeParentOrdinal(12));
        assert_eq!(stop.ordinal, NativeExpansionOrdinal(2));
        assert_eq!(stop.global_ordinal, Some(NativeRowOrdinal(72)));
        assert!(matches!(
            stop.error,
            NativeExpansionError::Provider(NativeExpansionProviderStop {
                ordinal: NativeExpansionOrdinal(2),
                failure: NativeKernelProviderFailure::Backend,
            })
        ));
        assert!(cursor
            .next_candidate()
            .expect("stopped cursor is terminal")
            .is_none());
    }

    #[test]
    #[trace("FR-1070-AC-1")]
    fn parent_range_requires_increasing_ordinals_and_accepts_empty_range() {
        assert_eq!(
            NativeParentRange::new(vec![parent(2), parent(1)]),
            Err(NativeParentRangeError::RowsNotStrictlyIncreasing)
        );
        assert!(NativeParentRange::new(Vec::new())
            .expect("empty parent range is valid")
            .rows()
            .is_empty());
    }

    #[test]
    #[trace("FR-1070-AC-1")]
    fn bounded_pages_continue_in_order_and_terminate_empty_parent() {
        let mut pages = Vec::new();
        let mut visitor = |page: NativeExpansionPage| -> Result<(), std::convert::Infallible> {
            pages.push((
                page.parent,
                page.page_index,
                page.events.len(),
                page.terminal,
            ));
            Ok(())
        };
        let mut page_index = 0;
        let mut events = Vec::new();
        events.try_reserve_exact(2).expect("small page allocation");
        let mut page_count = 0;
        for _ in 0..3 {
            push_expansion_page_event(
                NativeParentOrdinal(7),
                2,
                &mut page_index,
                &mut events,
                invariant(),
                &mut visitor,
                &mut page_count,
            )
            .expect("page construction succeeds");
        }
        emit_terminal_page(
            NativeParentOrdinal(7),
            &mut page_index,
            &mut events,
            &mut visitor,
            &mut page_count,
        )
        .expect("terminal page construction succeeds");
        let mut empty_page_index = 0;
        let mut empty_events = Vec::new();
        emit_terminal_page(
            NativeParentOrdinal(8),
            &mut empty_page_index,
            &mut empty_events,
            &mut visitor,
            &mut page_count,
        )
        .expect("empty parent has a terminal page");

        assert_eq!(
            pages,
            [
                (NativeParentOrdinal(7), 0, 2, false),
                (NativeParentOrdinal(7), 1, 1, true),
                (NativeParentOrdinal(8), 0, 0, true),
            ]
        );
    }

    #[test]
    #[trace("FR-1070-AC-1")]
    fn page_consumer_failure_is_returned_at_the_page_boundary() {
        let mut visitor = |_page: NativeExpansionPage| Err("verifier unavailable");
        let mut page_index = 0;
        let mut events = Vec::new();
        events.try_reserve_exact(1).expect("small page allocation");
        let mut page_count = 0;

        let failure = push_expansion_page_event(
            NativeParentOrdinal(4),
            1,
            &mut page_index,
            &mut events,
            invariant(),
            &mut visitor,
            &mut page_count,
        )
        .expect_err("consumer failure stops the page stream");

        assert!(matches!(
            failure,
            PageDispatchError::Consumer("verifier unavailable")
        ));
        assert_eq!(page_count, 0);
        assert_eq!(page_index, 0);
        assert!(events.is_empty());
    }

    #[test]
    #[trace("FR-1070-AC-1")]
    fn global_candidate_ordinals_and_stops_keep_parent_attribution() {
        assert_eq!(
            global_candidate_ordinal(0, NativeExpansionOrdinal(0)),
            Some(NativeRowOrdinal(0))
        );
        assert_eq!(
            global_candidate_ordinal(4, NativeExpansionOrdinal(0)),
            Some(NativeRowOrdinal(4))
        );
        let error = NativeExpansionError::Provider(NativeExpansionProviderStop {
            ordinal: NativeExpansionOrdinal(3),
            failure: NativeKernelProviderFailure::Backend,
        });
        let stop = range_stop(NativeParentOrdinal(9), 4, error);
        assert_eq!(stop.parent, NativeParentOrdinal(9));
        assert_eq!(stop.ordinal, NativeExpansionOrdinal(3));
        assert_eq!(stop.global_ordinal, Some(NativeRowOrdinal(7)));
        assert!(matches!(
            stop.error,
            NativeExpansionError::Provider(NativeExpansionProviderStop {
                failure: NativeKernelProviderFailure::Backend,
                ..
            })
        ));
    }
}
