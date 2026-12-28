// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-1 adapter for the compiled native candidate and clause entries.

use super::frame_candidates::{for_each_candidate, FrameInputs, FrameTrial};
use super::odometer::{cardinality, Odometer};
use super::{
    compile::{meter_nested, CompiledClauses, CompiledFrames},
    CompileError,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::{
    model::ModelSystem, ExpansionFailure, NativeCandidatePhase, NativeCandidatePhaseDisposition,
    NativeCandidatePhaseOutcome, NativeCandidatePhaseReply, NativeCandidatePhaseStop,
    NativeCandidatePhaseVerifier, NativeCandidateRange, NativeCandidateValue, NativeClause,
    NativeExpansionCandidate, NativeExpansionOrdinal, NativeExpansionParent, NativeExpansionStop,
    NativeExpansionVisitor, NativeFiniteValue, NativeFrameAction, NativeInvariantOutcome,
    NativeKernelCompileError, NativeKernelCompiler, NativeKernelPreparationMeter, NativeModelIr,
    NativeOperation, NativeOptionalValue, NativeParentRange, NativePostconditionBatch,
    NativePostconditionIdentity, NativePostconditionVisitor, NativePreparedCandidateRow,
    NativeRank, NativeRowOrdinal, NativeStateLayout, NativeSuccessorKernel, NativeValueDomain,
};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;

mod finite;

pub(crate) struct NativeKernel {
    ir: NativeModelIr,
    clauses: CompiledClauses,
    frames: CompiledFrames,
    receiver_orders: Vec<Vec<usize>>,
    finite_sources: finite::SourceOffsets,
}

impl NativeKernel {
    pub(super) fn prepare(
        ir: NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Self, CompileError> {
        let clauses = CompiledClauses::compile(&ir, meter)?;
        let receiver_orders = ir
            .operations
            .iter()
            .map(|operation| receiver_order(&ir, operation))
            .collect::<Vec<_>>();
        meter_nested(meter, &receiver_orders)?;
        let frames = CompiledFrames::compile(&ir, meter)?;
        let finite_sources = finite::SourceOffsets::prepare(&ir, meter)?;
        Ok(Self {
            ir,
            clauses,
            frames,
            receiver_orders,
            finite_sources,
        })
    }
}

impl NativeKernelCompiler for super::NativeModelCompiler {
    fn compile(
        &self,
        ir: NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<std::sync::Arc<dyn NativeSuccessorKernel>, NativeKernelCompileError> {
        NativeKernel::prepare(ir, meter)
            .map(|kernel| std::sync::Arc::new(kernel) as std::sync::Arc<dyn NativeSuccessorKernel>)
            .map_err(Into::into)
    }
}

impl NativeSuccessorKernel for NativeKernel {
    fn next_finite_event(
        &self,
        system: &ModelSystem<'_>,
        parent: fsl_eval::execution::PackedParent<'_>,
        candidate: u64,
        scratch: &mut fsl_eval::execution::BackendScratch,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<fsl_eval::execution::StepEventV1>, fsl_eval::execution::FiniteExecutionError>
    {
        self.finite_event(system, parent, candidate, scratch, ctx)
    }

    fn finite_source_occurrence(
        &self,
        index: u64,
    ) -> Option<&fsl_eval::simulation::NativeSourceLocus> {
        self.finite_sources.get(&self.ir, index)
    }

    fn candidate_phase_verifier(&self) -> Option<&dyn NativeCandidatePhaseVerifier> {
        Some(self)
    }

    fn visit_postcondition_range(
        &self,
        system: &ModelSystem<'_>,
        parents: &NativeParentRange,
        range: NativeCandidateRange,
        ctx: &mut EvalContext<'_>,
        visit: &mut NativePostconditionVisitor<'_>,
    ) -> Option<Result<(), NativeCandidatePhaseStop>> {
        Some(self.visit_postcondition_pages(system, parents, range, ctx, visit))
    }

    #[implements("FR-1070-AC-1", "FR-120-AC-29")]
    fn expand_live(
        &self,
        system: &ModelSystem<'_>,
        parent: NativeExpansionParent<'_>,
        ctx: &mut EvalContext<'_>,
        visit: &mut NativeExpansionVisitor<'_>,
    ) -> Option<Result<u64, NativeExpansionStop>> {
        let mut ordinal = NativeExpansionOrdinal(0);
        let result = self.visit_live_candidates(system, parent, ctx, visit, &mut ordinal);
        Some(
            result
                .map(|()| ordinal.0)
                .map_err(|failure| NativeExpansionStop { ordinal, failure }),
        )
    }
}

impl NativeKernel {
    fn visit_live_candidates(
        &self,
        system: &ModelSystem<'_>,
        parent: NativeExpansionParent<'_>,
        ctx: &mut EvalContext<'_>,
        visit: &mut NativeExpansionVisitor<'_>,
        ordinal: &mut NativeExpansionOrdinal,
    ) -> Result<(), ExpansionFailure> {
        let packed;
        let predecessor = match parent {
            NativeExpansionParent::State(state) => {
                packed = system.pack_state(state, ctx)?.ok_or_else(broken)?;
                packed.native_bytes()
            }
            NativeExpansionParent::Packed(bytes) => {
                let bits = self.ir.layout.bit_len;
                let tail = bits % 8;
                if bytes.len() != bits.div_ceil(8)
                    || (tail != 0 && bytes.last().is_some_and(|byte| byte >> tail != 0))
                {
                    return Err(broken());
                }
                bytes
            }
        };
        self.visit_trials(system, predecessor, ctx, ordinal, |binding, trial, ctx| {
            if self.postconditions_hold(
                binding.operation_index,
                binding.operation,
                predecessor,
                &trial.post,
                trial.locals,
                binding.receiver,
            )? {
                let invariants = self.invariant_outcomes(&trial.post)?;
                let writes = trial.writes();
                visit(
                    NativeExpansionCandidate {
                        ordinal: NativeExpansionOrdinal(
                            trial.charge.checked_sub(1).ok_or_else(broken)?,
                        ),
                        model: &self.ir,
                        operation: u32::try_from(binding.operation_index).map_err(|_| broken())?,
                        receiver: u32::try_from(binding.receiver).map_err(|_| broken())?,
                        argument_ranks: binding.arguments,
                        predecessor,
                        post_state: trial.post,
                        writes,
                        invariants,
                    },
                    ctx,
                )?;
            }
            Ok(())
        })
    }

    fn visit_trials(
        &self,
        system: &ModelSystem<'_>,
        predecessor: &[u8],
        ctx: &mut EvalContext<'_>,
        ordinal: &mut NativeExpansionOrdinal,
        mut visit: impl FnMut(
            TrialBinding<'_>,
            FrameTrial<'_>,
            &mut EvalContext<'_>,
        ) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let mut meter = system.native_candidate_meter();
        for (operation_index, operation) in self.ir.operations.iter().enumerate() {
            let receiver_indices = self
                .receiver_orders
                .get(operation_index)
                .ok_or_else(broken)?;
            let ranks = operation
                .parameters
                .iter()
                .map(|parameter| {
                    live_parameter_ranks(&parameter.domain, &self.ir.layout, predecessor)
                })
                .collect::<Result<Vec<_>, _>>()?;
            let radices = ranks.iter().map(ParameterRanks::len).collect();
            let mut order = ReceiverParameterOrder::new(radices);
            while let Some(binding) = order.next(receiver_indices)? {
                let receiver_index = binding.receiver;
                let layout = self
                    .ir
                    .layout
                    .objects
                    .get(receiver_index)
                    .ok_or_else(broken)?;
                if !object_is_operation_receiver(predecessor, layout, operation)? {
                    order.skip_receiver();
                    continue;
                }
                let arguments = binding
                    .digits
                    .into_iter()
                    .zip(&ranks)
                    .map(|(position, ranks)| ranks.encoding(position))
                    .collect::<Result<Vec<_>, _>>()?;
                let receiver = u64::try_from(receiver_index).map_err(|_| broken())?;
                meter.charge(ctx)?;
                let enabled = self.preconditions_hold(
                    operation_index,
                    operation,
                    predecessor,
                    &arguments,
                    receiver,
                )?;
                *ordinal = NativeExpansionOrdinal(meter.used());
                if enabled {
                    for_each_candidate(
                        FrameInputs {
                            ir: &self.ir,
                            operation_index,
                            operation,
                            clauses: &self.clauses,
                            frames: &self.frames,
                            predecessor,
                            receiver,
                        },
                        &arguments,
                        &mut meter,
                        ordinal,
                        ctx,
                        |mut trial, ctx| {
                            canonicalize_inactive_bits(&self.ir.layout, &mut trial.post)?;
                            visit(
                                TrialBinding {
                                    operation_index,
                                    operation,
                                    receiver,
                                    arguments: &arguments,
                                },
                                trial,
                                ctx,
                            )
                        },
                    )?;
                }
            }
        }
        Ok(())
    }

    fn visit_postcondition_pages(
        &self,
        system: &ModelSystem<'_>,
        parents: &NativeParentRange,
        range: NativeCandidateRange,
        ctx: &mut EvalContext<'_>,
        visit: &mut NativePostconditionVisitor<'_>,
    ) -> Result<(), NativeCandidatePhaseStop> {
        let packed_view = self.ir.layout.packed_view();
        let row_limit = range.row_limit();
        for parent in parents.rows() {
            let predecessor = &parent.packed_state;
            let mut charge = NativeExpansionOrdinal(0);
            let mut ordinal = NativeRowOrdinal(0);
            let stop = |ordinal, charge, failure| {
                NativeCandidatePhaseStop::enumeration(
                    parent.ordinal,
                    ordinal,
                    NativeExpansionStop {
                        ordinal: charge,
                        failure,
                    },
                )
            };
            let padded_pre = packed_view
                .pad_logical_row(predecessor)
                .map_err(|_| stop(ordinal, charge, broken()))?;
            let mut rows = Vec::new();
            let mut visitor_stop = None;
            let result = self.visit_trials(
                system,
                predecessor,
                ctx,
                &mut charge,
                |binding, trial, _| {
                    if binding.operation.postconditions.is_empty() {
                        return Ok(());
                    }
                    let parameters = binding
                        .operation
                        .parameters
                        .iter()
                        .zip(binding.arguments)
                        .map(|(parameter, rank)| typed_value(&self.ir, &parameter.domain, *rank))
                        .collect::<Result<Vec<_>, _>>()?;
                    let frame_values = frame_values(&self.ir, binding.operation, &trial)?;
                    let post = packed_view
                        .pad_logical_row(&trial.post)
                        .map_err(|_| broken())?;
                    let operation = u32::try_from(binding.operation_index).map_err(|_| broken())?;
                    let receiver = u32::try_from(binding.receiver).map_err(|_| broken())?;
                    for (index, clause) in binding.operation.postconditions.iter().enumerate() {
                        let bound_locals = bind_clause_locals(
                            clause,
                            Some(binding.operation),
                            trial.locals,
                            &self.ir,
                            binding.receiver,
                        )?;
                        let index = u32::try_from(index).map_err(|_| broken())?;
                        let next = ordinal.0.checked_add(1).ok_or_else(broken)?;
                        rows.try_reserve(1).map_err(|_| {
                            ExpansionFailure::allocation(std::mem::size_of::<
                                NativePreparedCandidateRow,
                            >())
                        })?;
                        rows.push(NativePreparedCandidateRow {
                            parent: parent.ordinal,
                            ordinal,
                            operation,
                            receiver,
                            parameters: parameters.clone(),
                            frame_values: frame_values.clone(),
                            bound_locals,
                            postcondition: Some(NativePostconditionIdentity { operation, index }),
                            predecessor_state: padded_pre.clone(),
                            candidate_state: Some(post.clone()),
                        });
                        ordinal = NativeRowOrdinal(next);
                        if rows.len() == row_limit.get() {
                            let batch = page(row_limit, &mut rows)?;
                            if let Err(failure) = visit(&batch) {
                                visitor_stop = Some(failure);
                                return Err(broken());
                            }
                        }
                    }
                    Ok(())
                },
            );
            if let Some(failure) = visitor_stop {
                return Err(failure);
            }
            if !rows.is_empty() {
                let batch =
                    page(row_limit, &mut rows).map_err(|failure| stop(ordinal, charge, failure))?;
                visit(&batch)?;
            }
            result.map_err(|failure| stop(ordinal, charge, failure))?;
        }
        Ok(())
    }
}

struct TrialBinding<'a> {
    operation_index: usize,
    operation: &'a NativeOperation,
    receiver: u64,
    arguments: &'a [u128],
}

fn page(
    row_limit: NonZeroUsize,
    rows: &mut Vec<NativePreparedCandidateRow>,
) -> Result<NativePostconditionBatch, ExpansionFailure> {
    // The visitor runs before advancing the enumerator. No lookahead row is
    // constructed or charged just to discover the next page's identity.
    NativePostconditionBatch::new(row_limit, std::mem::take(rows)).map_err(|_| broken())
}

fn frame_values(
    ir: &NativeModelIr,
    operation: &NativeOperation,
    trial: &FrameTrial<'_>,
) -> Result<Vec<NativeCandidateValue>, ExpansionFailure> {
    let mut values = Vec::new();
    for action in &operation.frame {
        let value = match action {
            NativeFrameAction::DeleteMatchingType { selection_slot, .. } => {
                let rank = *trial
                    .locals
                    .get(*selection_slot as usize)
                    .ok_or_else(broken)?;
                finite(
                    NativeRank::Present(rank),
                    NativeFiniteValue::Boolean(rank != 0),
                )?
            }
            NativeFrameAction::Create { choice_slot, .. } => {
                let rank = *trial.locals.get(*choice_slot as usize).ok_or_else(broken)?;
                optional(rank, |rank| {
                    finite(
                        NativeRank::Present(rank),
                        NativeFiniteValue::EnumerationOrdinal(rank),
                    )
                })?
            }
            _ => continue,
        };
        values.push(value);
    }
    for value in trial.field_ranks(ir) {
        let (domain, optional_field, rank) = value?;
        values.push(if optional_field {
            optional(rank, |rank| typed_value(ir, domain, rank))?
        } else {
            typed_value(ir, domain, rank)?
        });
    }
    Ok(values)
}

fn finite(
    rank: NativeRank,
    value: NativeFiniteValue,
) -> Result<NativeCandidateValue, ExpansionFailure> {
    NativeCandidateValue::new(rank, value).map_err(|_| broken())
}

fn optional(
    rank: u128,
    payload: impl FnOnce(u128) -> Result<NativeCandidateValue, ExpansionFailure>,
) -> Result<NativeCandidateValue, ExpansionFailure> {
    match rank.checked_sub(1) {
        Some(rank) => finite(
            NativeRank::Present(rank),
            NativeFiniteValue::Optional(NativeOptionalValue::Present(Box::new(payload(rank)?))),
        ),
        None => finite(
            NativeRank::Absent,
            NativeFiniteValue::Optional(NativeOptionalValue::Absent),
        ),
    }
}

fn typed_value(
    ir: &NativeModelIr,
    domain: &NativeValueDomain,
    rank: u128,
) -> Result<NativeCandidateValue, ExpansionFailure> {
    let value = match domain {
        NativeValueDomain::Boolean => NativeFiniteValue::Boolean(rank != 0),
        NativeValueDomain::Binary64 => {
            NativeFiniteValue::Binary64Bits(u64::try_from(rank).map_err(|_| broken())?)
        }
        NativeValueDomain::Integer { lower, .. } => NativeFiniteValue::Integer(
            super::compile::decimal_at_offset(lower, u64::try_from(rank).map_err(|_| broken())?)
                .ok_or_else(broken)?,
        ),
        NativeValueDomain::Enumeration { .. } => NativeFiniteValue::EnumerationOrdinal(rank),
        NativeValueDomain::Reference { identities, .. } => {
            let reference = identities
                .get(usize::try_from(rank).map_err(|_| broken())?)
                .ok_or_else(broken)?;
            let ordinal = ir
                .layout
                .references
                .iter()
                .position(|value| value == reference)
                .ok_or_else(broken)?;
            NativeFiniteValue::ReferenceOrdinal(ordinal as u128)
        }
        NativeValueDomain::Optional { inner, .. } => {
            return optional(rank, |rank| typed_value(ir, inner, rank))
        }
    };
    finite(NativeRank::Present(rank), value)
}

impl NativeCandidatePhaseVerifier for NativeKernel {
    fn verify(
        &self,
        batch: &NativePostconditionBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeCandidatePhaseStop> {
        let packed_view = self.ir.layout.packed_view();
        let mut outcomes = Vec::with_capacity(batch.rows().len());
        for row in batch.rows() {
            let stop = |failure| {
                batch
                    .stop_at(row.ordinal, failure)
                    .expect("the prepared row ordinal belongs to the batch")
            };
            if packed_view
                .validate_padded_row(&row.predecessor_state)
                .is_err()
            {
                return Err(stop(broken()));
            }
            let Some(candidate_state) = &row.candidate_state else {
                return Err(stop(broken()));
            };
            if packed_view.validate_padded_row(candidate_state).is_err() {
                return Err(stop(broken()));
            }
            let Some(identity) = row.postcondition else {
                return Err(stop(broken()));
            };
            let Ok(operation_index) = usize::try_from(identity.operation) else {
                return Err(stop(broken()));
            };
            let Ok(clause_index) = usize::try_from(identity.index) else {
                return Err(stop(broken()));
            };
            let Some(compiled_index) = self
                .clauses
                .postcondition_indices(operation_index)
                .and_then(|indices| indices.get(clause_index))
                .copied()
            else {
                return Err(stop(broken()));
            };
            let receiver = u64::from(row.receiver);
            let pre = &row.predecessor_state[..packed_view.logical_byte_len];
            let post = &candidate_state[..packed_view.logical_byte_len];
            let accepted = self
                .clauses
                .evaluate(compiled_index, pre, post, &row.bound_locals, receiver)
                .map_err(|error| stop(compile_failure(error)))?;
            outcomes.push(NativeCandidatePhaseOutcome {
                parent: row.parent,
                ordinal: row.ordinal,
                disposition: if accepted {
                    NativeCandidatePhaseDisposition::Accepted
                } else {
                    NativeCandidatePhaseDisposition::Rejected
                },
            });
        }
        Ok(NativeCandidatePhaseReply {
            phase: NativeCandidatePhase::Postcondition,
            outcomes,
        })
    }
}

enum ParameterRanks {
    Dense(u128),
    LiveReferences(Vec<u128>),
}

impl ParameterRanks {
    fn len(&self) -> u128 {
        match self {
            Self::Dense(len) => *len,
            Self::LiveReferences(ranks) => ranks.len() as u128,
        }
    }

    fn encoding(&self, position: u128) -> Result<u128, ExpansionFailure> {
        match self {
            Self::Dense(_) => Ok(position),
            Self::LiveReferences(ranks) => usize::try_from(position)
                .ok()
                .and_then(|index| ranks.get(index))
                .copied()
                .ok_or_else(broken),
        }
    }
}

/// EN-1 walks present objects in (population, key) order and suppresses
/// duplicate typed references. The local keeps its original checked-domain
/// encoding even when filtering changes the argument's position in the walk.
fn live_parameter_ranks(
    domain: &NativeValueDomain,
    layout: &NativeStateLayout,
    state: &[u8],
) -> Result<ParameterRanks, ExpansionFailure> {
    let ranks = match domain {
        NativeValueDomain::Reference { identities, .. } => {
            let encoded = identities
                .iter()
                .enumerate()
                .map(|(index, entry)| {
                    let reference = &entry.reference;
                    (
                        (
                            reference.object_type(),
                            reference.object().as_str().as_bytes(),
                        ),
                        index,
                    )
                })
                .collect::<BTreeMap<_, _>>();
            let mut objects = layout.objects.iter().collect::<Vec<_>>();
            objects.sort_by(|left, right| left.identity.cmp(&right.identity));
            let mut seen = BTreeSet::new();
            let mut ranks = Vec::new();
            for object in objects {
                if read_bits(state, object.presence_bit, 1)? == 0 {
                    continue;
                }
                let tag = read_bits(state, object.variant_bit, usize::from(object.variant_width))?;
                let variant = object.variants.get(tag as usize).ok_or_else(broken)?;
                let effective = variant.effective.as_ref().ok_or_else(broken)?;
                if let Some(&rank) = encoded.get(&(effective, object.identity.key.as_slice())) {
                    if seen.insert(rank) {
                        ranks.push(rank as u128);
                    }
                }
            }
            ParameterRanks::LiveReferences(ranks)
        }
        NativeValueDomain::Optional { inner, .. } => {
            match live_parameter_ranks(inner, layout, state)? {
                ParameterRanks::Dense(len) => {
                    ParameterRanks::Dense(len.checked_add(1).ok_or_else(broken)?)
                }
                ParameterRanks::LiveReferences(inner) => {
                    let mut ranks = vec![0];
                    for rank in inner {
                        ranks.push(rank.checked_add(1).ok_or_else(broken)?);
                    }
                    ParameterRanks::LiveReferences(ranks)
                }
            }
        }
        _ => ParameterRanks::Dense(cardinality(domain).ok_or_else(broken)?),
    };
    Ok(ranks)
}

/// Match the zeroes written by PackedLayout::pack for absent objects,
/// absent fields, and the unused payload after a shorter active variant.
fn canonicalize_inactive_bits(
    layout: &NativeStateLayout,
    row: &mut [u8],
) -> Result<(), ExpansionFailure> {
    for (index, object) in layout.objects.iter().enumerate() {
        let end = layout
            .objects
            .get(index + 1)
            .map_or(layout.bit_len, |next| next.presence_bit);
        if read_bits(row, object.presence_bit, 1)? == 0 {
            clear_bits(row, object.variant_bit, end)?;
            continue;
        }
        let tag = read_bits(row, object.variant_bit, usize::from(object.variant_width))?;
        let variant = object.variants.get(tag as usize).ok_or_else(broken)?;
        let mut payload_end = object.variant_bit + usize::from(object.variant_width);
        for field in &variant.fields {
            payload_end = field.bit_offset + usize::from(field.bit_width);
            if field.optional && read_bits(row, field.bit_offset, 1)? == 0 {
                clear_bits(row, field.bit_offset + 1, payload_end)?;
            }
        }
        clear_bits(row, payload_end, end)?;
    }
    Ok(())
}

fn clear_bits(row: &mut [u8], mut start: usize, mut end: usize) -> Result<(), ExpansionFailure> {
    if start > end || end.div_ceil(8) > row.len() {
        return Err(broken());
    }
    while start < end && start % 8 != 0 {
        row[start / 8] &= !(1 << (start % 8));
        start += 1;
    }
    while start < end && end % 8 != 0 {
        end -= 1;
        row[end / 8] &= !(1 << (end % 8));
    }
    if start < end {
        row[start / 8..end / 8].fill(0);
    }
    Ok(())
}

/// Receiver-major invocation order: the receiver sequence is already sorted
/// by canonical reference identity, and each receiver owns a fresh typed
/// parameter odometer.
struct ReceiverParameterOrder {
    parameter_radices: Vec<u128>,
    receiver: usize,
    argument: u64,
    parameters: Option<Odometer>,
}

struct InvocationPosition {
    receiver: usize,
    receiver_order: usize,
    argument: u64,
    digits: Vec<u128>,
}

impl ReceiverParameterOrder {
    fn new(parameter_radices: Vec<u128>) -> Self {
        Self {
            parameter_radices,
            receiver: 0,
            argument: 0,
            parameters: None,
        }
    }

    fn next(
        &mut self,
        receivers: &[usize],
    ) -> Result<Option<InvocationPosition>, ExpansionFailure> {
        loop {
            let Some(&receiver) = receivers.get(self.receiver) else {
                return Ok(None);
            };
            if self.parameters.is_none() {
                self.parameters = Odometer::new(self.parameter_radices.clone());
                if self.parameters.is_none() {
                    return Ok(None);
                }
            }
            if let Some(digits) = self.parameters.as_mut().and_then(Odometer::next) {
                let argument = self.argument;
                self.argument = argument.checked_add(1).ok_or_else(broken)?;
                return Ok(Some(InvocationPosition {
                    receiver,
                    receiver_order: self.receiver,
                    argument,
                    digits: digits.to_vec(),
                }));
            }
            self.skip_receiver();
        }
    }

    fn skip_receiver(&mut self) {
        self.receiver += 1;
        self.argument = 0;
        self.parameters = None;
    }
}

/// Return fixed object slots in FR-120's canonical `(population, key)` row
/// order. The packed state layout's physical bit order is not an enumeration
/// order contract, so sort by the immutable identity tuple explicitly.
fn receiver_order(ir: &NativeModelIr, operation: &NativeOperation) -> Vec<usize> {
    let mut ordered = ir
        .layout
        .objects
        .iter()
        .enumerate()
        .filter(|(_, object)| {
            object
                .variants
                .iter()
                .any(|variant| variant.declaration == operation.receiver_variant)
        })
        .map(|(index, _)| index)
        .collect::<Vec<_>>();
    ordered.sort_by(|left, right| {
        ir.layout.objects[*left]
            .identity
            .cmp(&ir.layout.objects[*right].identity)
    });
    ordered
}

impl NativeKernel {
    fn preconditions_hold(
        &self,
        operation_index: usize,
        operation: &NativeOperation,
        state: &[u8],
        values: &[u128],
        receiver: u64,
    ) -> Result<bool, ExpansionFailure> {
        Ok(self
            .rejected_precondition(operation_index, operation, state, values, receiver)?
            .is_none())
    }

    fn rejected_precondition(
        &self,
        operation_index: usize,
        operation: &NativeOperation,
        state: &[u8],
        values: &[u128],
        receiver: u64,
    ) -> Result<Option<usize>, ExpansionFailure> {
        for (clause_index, compiled_index) in self
            .clauses
            .precondition_indices(operation_index)
            .ok_or_else(broken)?
            .iter()
            .enumerate()
        {
            let clause = operation
                .preconditions
                .get(clause_index)
                .ok_or_else(broken)?;
            let locals = bind_clause_locals(clause, Some(operation), values, &self.ir, receiver)?;
            if !self
                .clauses
                .evaluate(*compiled_index, state, state, &locals, receiver)
                .map_err(compile_failure)?
            {
                return Ok(Some(clause_index));
            }
        }
        Ok(None)
    }

    fn postconditions_hold(
        &self,
        operation_index: usize,
        operation: &NativeOperation,
        predecessor: &[u8],
        post: &[u8],
        values: &[u128],
        receiver: u64,
    ) -> Result<bool, ExpansionFailure> {
        Ok(self
            .rejected_postcondition(
                operation_index,
                operation,
                predecessor,
                post,
                values,
                receiver,
            )?
            .is_none())
    }

    fn rejected_postcondition(
        &self,
        operation_index: usize,
        operation: &NativeOperation,
        predecessor: &[u8],
        post: &[u8],
        values: &[u128],
        receiver: u64,
    ) -> Result<Option<usize>, ExpansionFailure> {
        for (clause_index, compiled_index) in self
            .clauses
            .postcondition_indices(operation_index)
            .ok_or_else(broken)?
            .iter()
            .enumerate()
        {
            let clause = operation
                .postconditions
                .get(clause_index)
                .ok_or_else(broken)?;
            let locals = bind_clause_locals(clause, Some(operation), values, &self.ir, receiver)?;
            if !self
                .clauses
                .evaluate(*compiled_index, predecessor, post, &locals, receiver)
                .map_err(compile_failure)?
            {
                return Ok(Some(clause_index));
            }
        }
        Ok(None)
    }

    fn invariant_outcomes(
        &self,
        post: &[u8],
    ) -> Result<Vec<NativeInvariantOutcome>, ExpansionFailure> {
        let mut cursor = finite::InvariantCursor::default();
        let mut outcomes = Vec::new();
        while let Some(outcome) = cursor.next(self, post)? {
            outcomes.push(outcome);
        }
        Ok(outcomes)
    }
}

pub(super) fn bind_clause_locals(
    clause: &NativeClause,
    operation: Option<&NativeOperation>,
    values: &[u128],
    ir: &NativeModelIr,
    receiver: u64,
) -> Result<Vec<u128>, ExpansionFailure> {
    let max_slot = clause
        .parameters
        .iter()
        .map(|parameter| parameter.slot)
        .max()
        .unwrap_or(0);
    let mut locals = vec![
        0;
        usize::try_from(max_slot)
            .map_err(|_| broken())?
            .saturating_add(1)
    ];
    let receiver_index = usize::try_from(receiver).map_err(|_| broken())?;
    let receiver_layout = ir.layout.objects.get(receiver_index).ok_or_else(broken)?;
    for parameter in &clause.parameters {
        let value = if parameter.name.as_deref() == Some("self") {
            let fsl_eval::simulation::NativeValueDomain::Reference { identities, .. } =
                &parameter.domain
            else {
                return Err(broken());
            };
            let rank = identities
                .iter()
                .position(|reference| receiver_layout.contains_reference(reference))
                .ok_or_else(broken)?;
            rank as u128
        } else if let Some(operation) = operation {
            let operation_parameter = operation
                .parameters
                .iter()
                .position(|candidate| candidate.name == parameter.name)
                .ok_or_else(broken)?;
            *values.get(operation_parameter).ok_or_else(broken)?
        } else {
            0
        };
        let target = locals.get_mut(parameter.slot as usize).ok_or_else(broken)?;
        *target = value;
    }
    Ok(locals)
}

fn object_is_operation_receiver(
    state: &[u8],
    object: &fsl_eval::simulation::NativeObjectLayout,
    operation: &NativeOperation,
) -> Result<bool, ExpansionFailure> {
    if read_bits(state, object.presence_bit, 1)? == 0 {
        return Ok(false);
    }
    let tag = read_bits(state, object.variant_bit, usize::from(object.variant_width))? as usize;
    Ok(object
        .variants
        .get(tag)
        .is_some_and(|variant| variant.declaration == operation.receiver_variant))
}

pub(super) fn read_bits(
    bytes: &[u8],
    offset: usize,
    width: usize,
) -> Result<u64, ExpansionFailure> {
    if width > 64 {
        return Err(broken());
    }
    let mut value = 0_u64;
    for bit in 0..width {
        let absolute = offset.checked_add(bit).ok_or_else(broken)?;
        if bytes.get(absolute / 8).ok_or_else(broken)? & (1 << (absolute % 8)) != 0 {
            value |= 1 << bit;
        }
    }
    Ok(value)
}

pub(super) fn compile_failure(_: CompileError) -> ExpansionFailure {
    broken()
}
pub(super) fn broken() -> ExpansionFailure {
    ExpansionFailure::fault(filament_semantic_value::catalog::CatalogCode::new(
        "runtime_invariant",
        "established-invariant-broken",
    ))
}

#[cfg(test)]
mod tests {
    use super::{receiver_order, ReceiverParameterOrder};
    use fsl_eval::simulation::{
        NativeInitialStates, NativeIrNodeIdentity, NativeModelIr, NativeObjectIdentity,
        NativeObjectLayout, NativeOperation, NativeSourceLocus, NativeStateLayout,
        NativeVariantLayout,
    };

    fn declaration(node: &str) -> filament_checked::key::DeclarationKey {
        filament_checked::key::DeclarationKey {
            package: "test/native-order".to_owned(),
            node: format!("ix://test/native-order/{node}"),
        }
    }

    #[test]
    fn actual_receiver_order_and_parameter_odometer_match_reference_for_two_by_two() {
        let receiver_variant = declaration("Counter");
        let operation_key = declaration("Counter/change");
        let identity = |key: &str| NativeObjectIdentity {
            population: declaration("counters"),
            key: key.as_bytes().to_vec(),
            universe: None,
        };
        let object = |key: &str| NativeObjectLayout {
            identity: identity(key),
            variants: vec![NativeVariantLayout {
                declaration: receiver_variant.clone(),
                effective: None,
                conforms_to: vec![receiver_variant.clone()],
                fields: Vec::new(),
            }],
            presence_bit: 0,
            variant_bit: 0,
            variant_width: 0,
        };
        let ir = NativeModelIr {
            layout: NativeStateLayout {
                // Deliberately reverse physical rows: receiver_order must
                // recover canonical object-row order from identity tuples.
                objects: vec![object("z"), object("a")],
                references: Vec::new(),
                bit_len: 0,
            },
            initial: NativeInitialStates::ReferenceGenerator,
            operations: vec![NativeOperation {
                declaration: operation_key.clone(),
                operation_text: "Counter::change".to_owned(),
                receiver_variant: receiver_variant.clone(),
                parameters: Vec::new(),
                preconditions: Vec::new(),
                postconditions: Vec::new(),
                frame: Vec::new(),
                candidate_order: Vec::new(),
                locus: NativeSourceLocus {
                    declaration: operation_key.clone(),
                    node: NativeIrNodeIdentity::Declaration(operation_key),
                    artifact_id: None,
                    coordinates: None,
                },
            }],
            invariants: Vec::new(),
        };
        let receivers = receiver_order(&ir, &ir.operations[0]);
        assert_eq!(receivers, [1, 0], "canonical identity sorts key a before z");
        let mut order = ReceiverParameterOrder::new(vec![2, 2]);
        let mut actual = Vec::new();
        while let Some(position) = order.next(&receivers).unwrap() {
            actual.push((position.receiver, position.digits));
        }

        // Independent FR-120 reference loop: canonical receiver rows outermost,
        // then argument values in declaration order with the final argument
        // varying fastest.
        let mut reference = Vec::new();
        for receiver in [1, 0] {
            for first in 0..2 {
                for second in 0..2 {
                    reference.push((receiver, vec![first, second]));
                }
            }
        }
        assert_eq!(
            reference.len(),
            8,
            "two receivers × two parameters × two values"
        );
        assert_eq!(actual, reference);
    }
}
