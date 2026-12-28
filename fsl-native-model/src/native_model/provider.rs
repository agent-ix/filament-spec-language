// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-1 adapter for the compiled native candidate and clause entries.

use super::frame_candidates::for_each_candidate;
use super::odometer::{cardinality, Odometer};
use super::{
    compile::{CompiledClauses, CompiledFrames},
    CompileError,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::{
    model::{ModelSimState, ModelSystem},
    ExpansionFailure, NativeCandidatePhase, NativeCandidatePhaseDisposition,
    NativeCandidatePhaseOutcome, NativeCandidatePhaseReply, NativeCandidatePhaseStop,
    NativeCandidatePhaseVerifier, NativeClause, NativeExpansionCandidate, NativeExpansionOrdinal,
    NativeExpansionParent, NativeExpansionStop, NativeExpansionVisitor, NativeInvariantOutcome,
    NativeKernelCompileError, NativeKernelCompiler, NativeKernelPreparationMeter, NativeModelIr,
    NativeOperation, NativePostconditionBatch, NativePreparedCandidateRow, NativeRowOrdinal,
    NativeStateLayout, NativeSuccessorKernel, NativeValueDomain,
};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;

pub(crate) struct NativeKernel {
    ir: NativeModelIr,
    clauses: CompiledClauses,
    frames: CompiledFrames,
    receiver_orders: Vec<Vec<usize>>,
}

impl NativeKernel {
    pub(super) fn prepare(
        ir: NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Self, CompileError> {
        let clauses = CompiledClauses::compile(&ir, meter)?;
        let frames = CompiledFrames::compile(&ir, meter)?;
        let receiver_orders = ir
            .operations
            .iter()
            .map(|operation| receiver_order(&ir, operation))
            .collect();
        Ok(Self {
            ir,
            clauses,
            frames,
            receiver_orders,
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
    fn candidate_phase_verifier(&self) -> Option<&dyn NativeCandidatePhaseVerifier> {
        Some(self)
    }

    #[implements("FR-1070-AC-5")]
    fn prepare_postcondition_batch(
        &self,
        system: &ModelSystem<'_>,
        state: &ModelSimState,
        start: NativeRowOrdinal,
        row_limit: NonZeroUsize,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<NativePostconditionBatch, NativeCandidatePhaseStop>> {
        Some(self.prepare_postcondition_batch_inner(system, state, start, row_limit, ctx))
    }

    fn prepare_postcondition_range(
        &self,
        system: &ModelSystem<'_>,
        parents: &fsl_eval::simulation::NativeParentRange,
        range: fsl_eval::simulation::NativeCandidateRange,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<NativePostconditionBatch, NativeCandidatePhaseStop>> {
        Some(self.prepare_postcondition_range_inner(system, parents, range, ctx))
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
        let mut meter = system.native_candidate_meter();
        for (operation_index, operation) in self.ir.operations.iter().enumerate() {
            // FR-101 visits each operation's receivers in canonical reference
            // order before advancing its argument odometer. The packed object
            // slots are a separate layout order, so recover this sequence from
            // the layout's canonical reference universe.
            let receiver_indices = self
                .receiver_orders
                .get(operation_index)
                .ok_or_else(broken)?;
            let parameter_ranks = operation
                .parameters
                .iter()
                .map(|parameter| {
                    live_parameter_ranks(&parameter.domain, &self.ir.layout, predecessor)
                })
                .collect::<Result<Vec<_>, _>>()?;
            let parameter_radices = parameter_ranks.iter().map(ParameterRanks::len).collect();
            for (receiver_index, parameter_values) in
                ReceiverParameterOrder::new(&receiver_indices, parameter_radices)
            {
                let receiver_layout = self
                    .ir
                    .layout
                    .objects
                    .get(receiver_index)
                    .ok_or_else(broken)?;
                if !object_is_operation_receiver(predecessor, receiver_layout, operation)? {
                    continue;
                }
                let parameter_values = parameter_values
                    .into_iter()
                    .zip(&parameter_ranks)
                    .map(|(position, ranks)| ranks.encoding(position))
                    .collect::<Result<Vec<_>, _>>()?;
                let receiver = u64::try_from(receiver_index).map_err(|_| broken())?;
                meter.charge(ctx)?;
                let enabled = self.preconditions_hold(
                    operation_index,
                    operation,
                    predecessor,
                    &parameter_values,
                    receiver,
                )?;
                *ordinal = NativeExpansionOrdinal(meter.used());
                if !enabled {
                    continue;
                }
                for_each_candidate(
                    &self.ir,
                    operation_index,
                    operation,
                    &self.clauses,
                    &self.frames,
                    predecessor,
                    receiver,
                    &parameter_values,
                    &mut meter,
                    Some(ordinal),
                    ctx,
                    |locals, mut post, writes, charged_candidates, ctx| {
                        canonicalize_inactive_bits(&self.ir.layout, &mut post)?;
                        if self.postconditions_hold(
                            operation_index,
                            operation,
                            predecessor,
                            &post,
                            locals,
                            receiver,
                        )? {
                            let invariants = self.invariant_outcomes(&post)?;
                            visit(
                                NativeExpansionCandidate {
                                    ordinal: NativeExpansionOrdinal(
                                        charged_candidates.checked_sub(1).ok_or_else(broken)?,
                                    ),
                                    model: &self.ir,
                                    operation: u32::try_from(operation_index)
                                        .map_err(|_| broken())?,
                                    receiver: u32::try_from(receiver_index)
                                        .map_err(|_| broken())?,
                                    argument_ranks: &parameter_values,
                                    predecessor,
                                    post_state: post,
                                    writes,
                                    invariants,
                                },
                                ctx,
                            )?;
                        }
                        Ok(())
                    },
                )?;
            }
        }
        Ok(())
    }

    #[implements("FR-1070-AC-5")]
    fn prepare_postcondition_batch_inner(
        &self,
        system: &ModelSystem<'_>,
        state: &ModelSimState,
        start: NativeRowOrdinal,
        row_limit: NonZeroUsize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<NativePostconditionBatch, NativeCandidatePhaseStop> {
        let broken_stop = || broken();
        let packed = system
            .pack_state(state, ctx)
            .map_err(|failure| batch_stop(row_limit, Vec::new(), 0, failure))?
            .ok_or_else(|| batch_stop(row_limit, Vec::new(), 0, broken_stop()))?;
        let parents = fsl_eval::simulation::NativeParentRange::new(vec![
            fsl_eval::simulation::NativePackedParentRow {
                ordinal: fsl_eval::simulation::NativeParentOrdinal(0),
                packed_state: packed.native_bytes().to_vec(),
            },
        ])
        .map_err(|_| batch_stop(row_limit, Vec::new(), 0, broken_stop()))?;
        self.prepare_postcondition_range_inner(
            system,
            &parents,
            fsl_eval::simulation::NativeCandidateRange::new(start, row_limit),
            ctx,
        )
    }

    fn prepare_postcondition_range_inner(
        &self,
        system: &ModelSystem<'_>,
        parents: &fsl_eval::simulation::NativeParentRange,
        range: fsl_eval::simulation::NativeCandidateRange,
        ctx: &mut EvalContext<'_>,
    ) -> Result<NativePostconditionBatch, NativeCandidatePhaseStop> {
        let broken_stop = || broken();
        let start = range.start();
        let row_limit = NonZeroUsize::new(range.row_limit()).expect("candidate range is nonzero");
        let packed_view = self.ir.layout.packed_view();
        let mut rows = Vec::new();
        rows.try_reserve_exact(row_limit.get()).map_err(|_| {
            batch_stop(
                row_limit,
                Vec::new(),
                0,
                ExpansionFailure::allocation(row_limit.get()),
            )
        })?;
        let mut ordinal = 0_u128;
        let mut continuation = None;
        let mut stopped = false;
        let mut enumeration_failure = None;
        let mut failure_ordinal = None;

        'parents: for parent in parents.rows() {
            let predecessor = &parent.packed_state;
            let predecessor_row = padded_row(&packed_view, predecessor)
                .map_err(|failure| batch_stop(row_limit, rows.clone(), ordinal, failure))?;
            let mut meter = system.native_candidate_meter();
            'operations: for (operation_index, operation) in self.ir.operations.iter().enumerate() {
                let receiver_indices = self
                    .receiver_orders
                    .get(operation_index)
                    .ok_or_else(broken_stop)
                    .map_err(|failure| batch_stop(row_limit, rows.clone(), ordinal, failure))?;
                let parameter_radices = operation
                    .parameters
                    .iter()
                    .map(|parameter| cardinality(&parameter.domain).ok_or_else(broken_stop))
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(|failure| batch_stop(row_limit, rows.clone(), ordinal, failure))?;
                for (receiver_index, parameter_values) in
                    ReceiverParameterOrder::new(&receiver_indices, parameter_radices)
                {
                    let receiver_layout = self
                        .ir
                        .layout
                        .objects
                        .get(receiver_index)
                        .ok_or_else(broken_stop)
                        .map_err(|failure| batch_stop(row_limit, rows.clone(), ordinal, failure))?;
                    if !object_is_operation_receiver(predecessor, receiver_layout, operation)
                        .map_err(|failure| batch_stop(row_limit, rows.clone(), ordinal, failure))?
                    {
                        continue;
                    }
                    let receiver = u64::try_from(receiver_index)
                        .map_err(|_| batch_stop(row_limit, rows.clone(), ordinal, broken_stop()))?;
                    if !self
                        .preconditions_hold(
                            operation_index,
                            operation,
                            predecessor,
                            &parameter_values,
                            receiver,
                        )
                        .map_err(|failure| batch_stop(row_limit, rows.clone(), ordinal, failure))?
                    {
                        continue;
                    }
                    let enumeration = for_each_candidate(
                        &self.ir,
                        operation_index,
                        operation,
                        &self.clauses,
                        &self.frames,
                        predecessor,
                        receiver,
                        &parameter_values,
                        &mut meter,
                        None,
                        ctx,
                        |locals, post, _writes, _charged, _ctx| {
                            for postcondition_index in 0..operation.postconditions.len() {
                                let current = ordinal;
                                ordinal = ordinal.checked_add(1).ok_or_else(|| {
                                    failure_ordinal = Some(current);
                                    broken_stop()
                                })?;
                                if current < start.0 {
                                    continue;
                                }
                                if rows.len() == row_limit.get() {
                                    continuation = Some(NativeRowOrdinal(current));
                                    stopped = true;
                                    return Err(broken_stop());
                                }
                                let clause = operation
                                    .postconditions
                                    .get(postcondition_index)
                                    .ok_or_else(|| {
                                        failure_ordinal = Some(current);
                                        broken_stop()
                                    })?;
                                let bound_locals = bind_clause_locals(
                                    clause,
                                    Some(operation),
                                    locals,
                                    &self.ir,
                                    receiver,
                                )
                                .map_err(|failure| {
                                    failure_ordinal = Some(current);
                                    failure
                                })?;
                                let candidate_row =
                                    padded_row(&packed_view, &post).map_err(|failure| {
                                        failure_ordinal = Some(current);
                                        failure
                                    })?;
                                rows.push(NativePreparedCandidateRow {
                                    parent: parent.ordinal,
                                    ordinal: NativeRowOrdinal(current),
                                    operation: u32::try_from(operation_index).map_err(|_| {
                                        failure_ordinal = Some(current);
                                        broken_stop()
                                    })?,
                                    receiver: u32::try_from(receiver_index).map_err(|_| {
                                        failure_ordinal = Some(current);
                                        broken_stop()
                                    })?,
                                    parameters: Vec::new(),
                                    frame_values: Vec::new(),
                                    bound_locals,
                                    postcondition: Some(
                                        fsl_eval::simulation::NativePostconditionIdentity {
                                            operation: u32::try_from(operation_index).map_err(
                                                |_| {
                                                    failure_ordinal = Some(current);
                                                    broken_stop()
                                                },
                                            )?,
                                            index: u32::try_from(postcondition_index).map_err(
                                                |_| {
                                                    failure_ordinal = Some(current);
                                                    broken_stop()
                                                },
                                            )?,
                                        },
                                    ),
                                    predecessor_state: predecessor_row.clone(),
                                    candidate_state: Some(candidate_row),
                                });
                            }
                            Ok(())
                        },
                    );
                    if let Err(failure) = enumeration {
                        if stopped {
                            break 'parents;
                        }
                        let stop_ordinal = failure_ordinal.unwrap_or(ordinal);
                        continuation = Some(NativeRowOrdinal(stop_ordinal));
                        enumeration_failure = Some(failure);
                        ordinal = stop_ordinal;
                        break 'operations;
                    }
                }
            }
            if enumeration_failure.is_some() {
                break 'parents;
            }
        }

        let batch = NativePostconditionBatch::new(row_limit, rows, continuation)
            .map_err(|_| batch_stop(row_limit, Vec::new(), ordinal, broken_stop()))?;
        if let Some(failure) = enumeration_failure {
            return Err(batch
                .stop_at(NativeRowOrdinal(ordinal), failure)
                .unwrap_or_else(|_| batch_stop(row_limit, Vec::new(), ordinal, broken_stop())));
        }
        Ok(batch)
    }
}

fn padded_row(
    layout: &fsl_eval::simulation::NativePackedLayoutView,
    bytes: &[u8],
) -> Result<Vec<u8>, ExpansionFailure> {
    if bytes.len() == layout.row_stride_bytes {
        layout.validate_padded_row(bytes).map_err(|_| broken())?;
        Ok(bytes.to_vec())
    } else if bytes.len() == layout.logical_byte_len {
        layout.pad_logical_row(bytes).map_err(|_| broken())
    } else {
        Err(broken())
    }
}

fn batch_stop(
    row_limit: NonZeroUsize,
    rows: Vec<NativePreparedCandidateRow>,
    ordinal: u128,
    failure: ExpansionFailure,
) -> NativeCandidatePhaseStop {
    let continuation = Some(NativeRowOrdinal(ordinal));
    let batch = NativePostconditionBatch::new(row_limit, rows, continuation)
        .expect("the prepared batch rows and continuation are ordered");
    batch
        .stop_at(NativeRowOrdinal(ordinal), failure)
        .expect("the failure ordinal is the batch continuation")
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
    LiveReferences(Vec<u64>),
}

impl ParameterRanks {
    fn len(&self) -> u128 {
        match self {
            Self::Dense(len) => *len,
            Self::LiveReferences(ranks) => ranks.len() as u128,
        }
    }

    fn encoding(&self, position: u64) -> Result<u64, ExpansionFailure> {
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
                        ranks.push(u64::try_from(rank).map_err(|_| broken())?);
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
struct ReceiverParameterOrder<'a> {
    receivers: &'a [usize],
    parameter_radices: Vec<u128>,
    receiver: usize,
    parameters: Option<Odometer>,
}

impl<'a> ReceiverParameterOrder<'a> {
    fn new(receivers: &'a [usize], parameter_radices: Vec<u128>) -> Self {
        Self {
            receivers,
            parameter_radices,
            receiver: 0,
            parameters: None,
        }
    }
}

impl Iterator for ReceiverParameterOrder<'_> {
    type Item = (usize, Vec<u64>);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let receiver = *self.receivers.get(self.receiver)?;
            if self.parameters.is_none() {
                self.parameters = Odometer::new(self.parameter_radices.clone());
                if self.parameters.is_none() {
                    return None;
                }
            }
            if let Some(digits) = self.parameters.as_mut().and_then(Odometer::next) {
                return Some((receiver, digits.iter().map(|value| *value as u64).collect()));
            }
            self.receiver += 1;
            self.parameters = None;
        }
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
        values: &[u64],
        receiver: u64,
    ) -> Result<bool, ExpansionFailure> {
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
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn postconditions_hold(
        &self,
        operation_index: usize,
        operation: &NativeOperation,
        predecessor: &[u8],
        post: &[u8],
        values: &[u64],
        receiver: u64,
    ) -> Result<bool, ExpansionFailure> {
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
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn invariant_outcomes(
        &self,
        post: &[u8],
    ) -> Result<Vec<NativeInvariantOutcome>, ExpansionFailure> {
        let mut outcomes = Vec::new();
        for (invariant_index, compiled_index) in self.clauses.invariant_indices().iter().enumerate()
        {
            let clause = self.ir.invariants.get(invariant_index).ok_or_else(broken)?;
            let self_parameter = clause
                .parameters
                .iter()
                .find(|parameter| parameter.name.as_deref() == Some("self"));
            if let Some(parameter) = self_parameter {
                let fsl_eval::simulation::NativeValueDomain::Reference {
                    target: effective, ..
                } = &parameter.domain
                else {
                    return Err(broken());
                };
                for (object_index, object) in self.ir.layout.objects.iter().enumerate() {
                    if read_bits(post, object.presence_bit, 1)? == 0 {
                        continue;
                    }
                    let tag =
                        read_bits(post, object.variant_bit, usize::from(object.variant_width))?
                            as usize;
                    let variant = object.variants.get(tag).ok_or_else(broken)?;
                    if variant.effective.as_ref() != Some(effective) {
                        continue;
                    }
                    let receiver = u64::try_from(object_index).map_err(|_| broken())?;
                    let locals = bind_clause_locals(clause, None, &[], &self.ir, receiver)?;
                    let holds = self
                        .clauses
                        .evaluate(*compiled_index, post, post, &locals, receiver)
                        .map_err(compile_failure)?;
                    outcomes.push(NativeInvariantOutcome {
                        invariant: u32::try_from(invariant_index).map_err(|_| broken())?,
                        object: Some(u32::try_from(object_index).map_err(|_| broken())?),
                        violated: !holds,
                    });
                }
            } else {
                let locals = bind_clause_locals(clause, None, &[], &self.ir, 0)?;
                let holds = self
                    .clauses
                    .evaluate(*compiled_index, post, post, &locals, 0)
                    .map_err(compile_failure)?;
                outcomes.push(NativeInvariantOutcome {
                    invariant: u32::try_from(invariant_index).map_err(|_| broken())?,
                    object: None,
                    violated: !holds,
                });
            }
        }
        Ok(outcomes)
    }
}

fn bind_clause_locals(
    clause: &NativeClause,
    operation: Option<&NativeOperation>,
    values: &[u64],
    ir: &NativeModelIr,
    receiver: u64,
) -> Result<Vec<u64>, ExpansionFailure> {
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
            u64::try_from(rank).map_err(|_| broken())?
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

fn read_bits(bytes: &[u8], offset: usize, width: usize) -> Result<u64, ExpansionFailure> {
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

fn compile_failure(_: CompileError) -> ExpansionFailure {
    broken()
}
fn broken() -> ExpansionFailure {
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
        let actual = ReceiverParameterOrder::new(&receivers, vec![2, 2]).collect::<Vec<_>>();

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
