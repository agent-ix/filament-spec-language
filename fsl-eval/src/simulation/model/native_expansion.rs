// SPDX-License-Identifier: AGPL-3.0-or-later
//! CPU-owned live expansion records for the compiled finite-model provider.

use super::native_ir::{
    NativeCandidateRange, NativeCandidateWrite, NativeInvariantOutcome, NativeModelIr,
    NativeObjectLayout, NativeParentOrdinal, NativeParentRange, NativeRowOrdinal,
    NativeStateLayout, NativeValueDomain,
};
use super::{
    contracts, encode, frames, handler_anchor, integer_arithmetic, ModelFinding, ModelSimState,
    ModelSystem, PackedModelState, BROKEN,
};
use crate::context::EvalContext;
use crate::simulation::{Expansion, ExpansionFailure};
use filament_checked::key::DeclarationKey;
use filament_exact::{Integer, IntegerArithmetic, Value, ValueType};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::{
    object_environment::ReferenceOrigins,
    state::{ModelState, StateObject},
};
use ix_trace_rs::implements;

/// Position in one parent's canonical candidate and charging stream.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct NativeExpansionOrdinal(pub u128);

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
    /// Invariant outcomes in checked clause and receiver order.
    pub invariants: Vec<NativeInvariantOutcome>,
}

/// One event in the CPU-owned ordered expansion stream.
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

/// Resumable candidate cursor for one ordered parent. It retains the provider
/// odometers and route context across calls; the parent and global ordinal
/// base are fixed when the cursor is created.
pub struct NativeExpansionCursor<'a> {
    provider: Box<dyn super::NativeCandidateCursor + 'a>,
    parent: NativeParentOrdinal,
    global_base: NativeRowOrdinal,
    done: bool,
}

impl<'a> NativeExpansionCursor<'a> {
    pub(super) fn new(
        provider: Box<dyn super::NativeCandidateCursor + 'a>,
        parent: NativeParentOrdinal,
        global_base: NativeRowOrdinal,
    ) -> Self {
        Self {
            provider,
            parent,
            global_base,
            done: false,
        }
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
        let Some(global) = global_candidate_ordinal(self.global_base.0, candidate.ordinal) else {
            self.done = true;
            return Err(range_stop(
                self.parent,
                self.global_base.0,
                NativeExpansionError::Provider(NativeExpansionProviderStop {
                    ordinal: candidate.ordinal,
                    failure: NativeKernelProviderFailure::MalformedOutput,
                }),
            ));
        };
        candidate.parent = self.parent;
        candidate.global_ordinal = global;
        Ok(Some(candidate))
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
#[derive(Debug, Eq, PartialEq)]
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

/// Parent supplied to one live packed expansion.
pub enum NativeExpansionParent<'a> {
    /// An admitted initial or materialized model state.
    State(&'a ModelSimState),
    /// A packed successor previously emitted by this provider.
    Packed(&'a [u8]),
}

/// First semantic failure in one parent's native expansion.
#[derive(Debug, Eq, PartialEq)]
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
#[derive(Debug, Eq, PartialEq)]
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
            if events.try_reserve_exact(limit).is_err() {
                return Some(Err(NativeExpansionRangeError::Stop(range_stop(
                    parent.ordinal,
                    parent_base,
                    NativeExpansionError::Provider(NativeExpansionProviderStop {
                        ordinal: NativeExpansionOrdinal(0),
                        failure: NativeKernelProviderFailure::Allocation,
                    }),
                ))));
            }
            let mut dispatch_failure: Option<(NativeExpansionOrdinal, PageDispatchError<E>)> = None;
            let invariant_result = self.native_invariant_outcomes(
                NativeExpansionParent::Packed(&parent.packed_state),
                ctx,
            );
            match invariant_result {
                Some(Ok(findings)) => {
                    for outcome in findings.outcomes {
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
                }
                Some(Err(error)) => {
                    let stop = NativeExpansionRangeError::Stop(range_stop(
                        parent.ordinal,
                        parent_base,
                        error,
                    ));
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
                            NativeExpansionOrdinal(0),
                            failure,
                        )));
                    }
                    return Some(Err(stop));
                }
                None => return None,
            }

            let Some(cursor) = self.native_expansion_cursor(
                parent.ordinal,
                NativeRowOrdinal(global_base),
                NativeExpansionParent::Packed(&parent.packed_state),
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
        let packed = self
            .pack_state(predecessor, ctx)
            .map_err(|stop| semantic(root, stop))?
            .ok_or_else(|| malformed().at(root))?;
        let parent = self
            .native_invariant_outcomes(NativeExpansionParent::Packed(packed.bytes()), ctx)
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
        let result = self.native_expand_live(
            NativeExpansionParent::Packed(packed.bytes()),
            ctx,
            &mut |candidate, ctx| {
                let ordinal = candidate.ordinal;
                if !std::ptr::eq(candidate.model.as_ref(), model)
                    || candidate.predecessor.as_ref() != packed.bytes()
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
                            operational
                                .get_or_insert((ordinal, NativeKernelProviderFailure::Allocation));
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
        let charged =
            result.ok_or_else(|| provider(root, NativeKernelProviderFailure::Backend))??;
        if let Some(last) = last_ordinal.filter(|last| last.0 >= u128::from(charged)) {
            return Err(malformed().at(last));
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
        let packed =
            PackedModelState::from_native_bytes(candidate.post_state.ok_or_else(malformed)?);
        let post = packed_layout
            .unpack(&packed, ctx.bounds(), ctx.builder())
            .map_err(ExpansionFailure::from_stop)?
            .ok_or_else(malformed)?;
        let (created, deleted) = membership_effects(layout, before, &post)?;
        let effect = self.native_effect_for_candidate(before, &post, &created, &deleted, ctx)?;
        let anchor = handler_anchor(&application.text);
        let Some((indices, _)) = predecessor.origin_custody() else {
            return Ok((transition, predecessor.reached(post, anchor, effect)));
        };
        if candidate.writes.is_empty() {
            return Ok((transition, predecessor.reached(post, anchor, effect)));
        }
        let mut fields = Vec::new();
        fields
            .try_reserve_exact(candidate.writes.len())
            .map_err(|_| allocation())?;
        for write in candidate.writes {
            let layout_object = object(layout, write.object)?;
            let key = object_key(layout_object)?;
            let state = state_object(&post, layout_object, key).ok_or_else(malformed)?;
            let declaration = layout_object
                .variants
                .iter()
                .find(|variant| variant.declaration == state.type_identity)
                .and_then(|variant| {
                    variant
                        .fields
                        .iter()
                        .find(|field| field.index == write.field)
                })
                .map(|field| &field.declaration)
                .ok_or_else(malformed)?;
            let field = self
                .fields
                .get(&state.type_identity)
                .and_then(|fields| fields.iter().find(|field| &field.key == declaration))
                .ok_or_else(malformed)?;
            fields.push((&layout_object.identity.population, key, field));
        }
        let origins = ReferenceOrigins::default();
        let rows = self
            .model
            .field_origin_rows_with_budget(
                indices,
                fields
                    .into_iter()
                    .map(|(population, key, field)| (population, key, field, &origins)),
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(frames::preparation_stop)?;
        let delta = indices
            .with_delta_with_budget(rows, ctx.bounds(), ctx.builder())
            .map_err(frames::preparation_stop)?;
        Ok((
            transition,
            predecessor.reached_with_origins(post, anchor, effect, delta),
        ))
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
        events
            .try_reserve_exact(limit)
            .map_err(|_| PageDispatchError::Provider(NativeKernelProviderFailure::Allocation))?;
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

fn range_stop(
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

fn global_candidate_ordinal(
    parent_base: u128,
    local: NativeExpansionOrdinal,
) -> Option<NativeRowOrdinal> {
    parent_base.checked_add(local.0).map(NativeRowOrdinal)
}

fn object(layout: &NativeStateLayout, index: u32) -> Result<&NativeObjectLayout, MaterializeError> {
    layout.objects.get(index as usize).ok_or_else(malformed)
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
            Value::Enum(
                filament_exact::EnumMember::construct(
                    variant.clone(),
                    u32::try_from(index).map_err(|_| malformed())?,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(ExpansionFailure::from_stop)?,
            )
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
            let payload = ordinal
                .checked_sub(1)
                .map(|rank| native_value_from_ordinal(shape.payload(), inner, rank, ctx))
                .transpose()?;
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
            }))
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
    fn retained_cursor_preserves_parent_and_stop_global_ordinal() {
        let mut cursor = NativeExpansionCursor::new(
            Box::new(StoppedCandidateCursor),
            NativeParentOrdinal(12),
            NativeRowOrdinal(70),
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
