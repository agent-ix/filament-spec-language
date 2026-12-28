// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resumable producer for the evaluator's versioned finite execution contract.

use super::{
    bind_clause_locals, broken, canonicalize_inactive_bits, compile_failure, live_parameter_ranks,
    object_is_operation_receiver, read_bits, FrameInputs, NativeKernel, ParameterRanks,
    ReceiverParameterOrder,
};
use crate::native_model::compile::meter_table;
use crate::native_model::frame_candidates::FrameCursor;
use crate::native_model::CompileError;
use fsl_eval::context::EvalContext;
use fsl_eval::execution::{
    BackendScratch, CandidatePosV1, FiniteExecutionError, FiniteRejection, PackedFinding,
    PackedParent, PackedPostState, StepEventV1, StepOutcomeV1,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{
    ExpansionFailure, NativeCandidateMeter, NativeClause, NativeInvariantOutcome,
    NativeKernelPreparationMeter, NativeModelIr, NativeSourceLocus, NativeValueDomain,
};
use fsl_foundation::Setting;

pub(super) struct SourceOffsets {
    operations: Vec<u64>,
    invariants: u64,
}

impl SourceOffsets {
    pub(super) fn prepare(
        ir: &NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Self, CompileError> {
        let mut operations = Vec::with_capacity(ir.operations.len());
        let mut next = 0_u64;
        for operation in &ir.operations {
            meter
                .visit()
                .map_err(|_| CompileError::PreparationStopped)?;
            operations.push(next);
            let clauses = operation
                .preconditions
                .len()
                .checked_add(operation.postconditions.len())
                .and_then(|count| u64::try_from(count).ok())
                .ok_or(CompileError::MalformedIr)?;
            next = next
                .checked_add(1)
                .and_then(|offset| offset.checked_add(clauses))
                .ok_or(CompileError::MalformedIr)?;
        }
        meter_table::<u64>(meter, operations.capacity())?;
        Ok(Self {
            operations,
            invariants: next,
        })
    }

    pub(super) fn get<'a>(
        &self,
        ir: &'a NativeModelIr,
        index: u64,
    ) -> Option<&'a NativeSourceLocus> {
        if let Some(index) = index.checked_sub(self.invariants) {
            return ir
                .invariants
                .get(usize::try_from(index).ok()?)
                .map(clause_locus);
        }
        let operation = self
            .operations
            .partition_point(|offset| *offset <= index)
            .checked_sub(1)?;
        let offset = usize::try_from(index.checked_sub(*self.operations.get(operation)?)?).ok()?;
        let operation = ir.operations.get(operation)?;
        let Some(clause) = offset.checked_sub(1) else {
            return Some(&operation.locus);
        };
        operation
            .preconditions
            .iter()
            .chain(&operation.postconditions)
            .nth(clause)
            .map(clause_locus)
    }
}

fn clause_locus(clause: &NativeClause) -> &NativeSourceLocus {
    clause
        .nodes
        .get(clause.root)
        .map_or(&clause.locus, |node| &node.locus)
}

struct Invocations {
    ranks: Vec<ParameterRanks>,
    order: ReceiverParameterOrder,
}

struct Binding {
    receiver: u64,
    receiver_order: u64,
    argument: u64,
    values: Vec<u128>,
}

struct ActiveFrame {
    binding: Binding,
    cursor: FrameCursor,
    charged_trial: bool,
}

struct PendingFindings {
    position: CandidatePosV1,
    slot: u64,
    post: Vec<u8>,
    cursor: InvariantCursor,
}

struct Cursor {
    meter: NativeCandidateMeter,
    operation: usize,
    invocations: Option<Invocations>,
    frame: Option<ActiveFrame>,
    findings: Option<PendingFindings>,
    next_slot: u64,
}

impl NativeKernel {
    pub(super) fn finite_event(
        &self,
        system: &ModelSystem<'_>,
        parent: PackedParent<'_>,
        index: u64,
        scratch: &mut BackendScratch,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<StepEventV1>, FiniteExecutionError> {
        let mut cursor = match scratch.take::<Cursor>()? {
            Some(cursor) => cursor,
            None => {
                let bits = self.ir.layout.bit_len;
                let tail = bits % 8;
                if index != 0
                    || parent.state.len() != bits.div_ceil(8)
                    || (tail != 0 && parent.state.last().is_some_and(|last| last >> tail != 0))
                {
                    return Err(FiniteExecutionError::Continuation);
                }
                Cursor {
                    meter: system.native_candidate_meter(),
                    operation: 0,
                    invocations: None,
                    frame: None,
                    findings: None,
                    next_slot: 0,
                }
            }
        };
        let event = cursor.event(self, system, parent, index, ctx)?;
        if event.is_some() {
            scratch.store(cursor);
        }
        Ok(event)
    }
}

impl Cursor {
    fn event(
        &mut self,
        kernel: &NativeKernel,
        system: &ModelSystem<'_>,
        parent: PackedParent<'_>,
        index: u64,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<StepEventV1>, FiniteExecutionError> {
        if let Some(pending) = &mut self.findings {
            while let Some(outcome) = pending
                .cursor
                .next(kernel, &pending.post)
                .map_err(backend)?
            {
                if outcome.violated {
                    let mut position = pending.position.clone();
                    position.candidate = index;
                    return Ok(Some(StepEventV1 {
                        position,
                        source_occurrence: kernel.finite_sources.invariants
                            + u64::from(outcome.invariant),
                        charges: Default::default(),
                        outcome: StepOutcomeV1::Finding(PackedFinding {
                            slot: pending.slot,
                            object: outcome.object,
                        }),
                    }));
                }
            }
            self.findings = None;
        }

        let before = self.meter.used();
        while let Some(operation) = kernel.ir.operations.get(self.operation) {
            let operation_index = self.operation;
            let source = kernel.finite_sources.operations[operation_index];
            if self.frame.is_none() {
                let Some(binding) = self.next_binding(kernel, parent.state).map_err(backend)?
                else {
                    self.operation += 1;
                    self.invocations = None;
                    continue;
                };
                let position = binding.position(parent.ordinal, index, operation_index)?;
                if let Err(error) = self.meter.charge(ctx) {
                    return charged_event(position, source, before, &self.meter, error);
                }
                match kernel.rejected_precondition(
                    operation_index,
                    operation,
                    parent.state,
                    &binding.values,
                    binding.receiver,
                ) {
                    Ok(Some(clause)) => {
                        return Ok(Some(event(
                            position,
                            source + 1 + clause as u64,
                            self.meter.used() - before,
                            StepOutcomeV1::Rejected(FiniteRejection::PreconditionFalse),
                        )))
                    }
                    Err(error) => {
                        return charged_event(position, source, before, &self.meter, error)
                    }
                    Ok(None) => {}
                }
                let input = frame_inputs(kernel, parent.state, operation_index, binding.receiver);
                let cursor = match FrameCursor::new(&input, &binding.values, ctx) {
                    Ok(cursor) => cursor,
                    Err(error) => {
                        return charged_event(position, source, before, &self.meter, error)
                    }
                };
                self.frame = Some(ActiveFrame {
                    binding,
                    cursor,
                    charged_trial: false,
                });
            }

            let frame = self.frame.as_mut().ok_or_else(|| backend(broken()))?;
            let input = frame_inputs(
                kernel,
                parent.state,
                operation_index,
                frame.binding.receiver,
            );
            let mut position = frame
                .binding
                .position(parent.ordinal, index, operation_index)?;
            let frame_pos = match frame.cursor.advance(&input) {
                Ok(Some(frame_pos)) => frame_pos,
                Ok(None) => {
                    let charged = frame.charged_trial;
                    self.frame = None;
                    if charged {
                        continue;
                    }
                    return Ok(Some(event(
                        position,
                        source,
                        self.meter.used() - before,
                        StepOutcomeV1::Rejected(FiniteRejection::FrameRejected),
                    )));
                }
                Err(error) => return charged_event(position, source, before, &self.meter, error),
            };
            position.membership = frame_pos.membership;
            position.field = frame_pos.field;
            if let Err(error) = self.meter.charge(ctx) {
                return charged_event(position, source, before, &self.meter, error);
            }
            frame.charged_trial = true;
            let mut trial = match frame.cursor.apply(&input, self.meter.used()) {
                Ok(Some(trial)) => trial,
                Ok(None) => {
                    return Ok(Some(event(
                        position,
                        source,
                        self.meter.used() - before,
                        StepOutcomeV1::Rejected(FiniteRejection::FrameRejected),
                    )))
                }
                Err(error) => return charged_event(position, source, before, &self.meter, error),
            };
            if let Err(error) = canonicalize_inactive_bits(&kernel.ir.layout, &mut trial.post) {
                return charged_event(position, source, before, &self.meter, error);
            }
            match kernel.rejected_postcondition(
                operation_index,
                operation,
                parent.state,
                &trial.post,
                trial.locals,
                frame.binding.receiver,
            ) {
                Ok(Some(clause)) => {
                    return Ok(Some(event(
                        position,
                        source + 1 + operation.preconditions.len() as u64 + clause as u64,
                        self.meter.used() - before,
                        StepOutcomeV1::Rejected(FiniteRejection::PostconditionFalse),
                    )))
                }
                Err(error) => return charged_event(position, source, before, &self.meter, error),
                Ok(None) => {}
            }
            let receiver = u32::try_from(frame.binding.receiver)
                .map_err(|_| FiniteExecutionError::Unrepresentable)?;
            let (transition, _) = match system.native_transition_for_candidate(
                operation,
                &kernel.ir.layout,
                receiver,
                &frame.binding.values,
                ctx,
            ) {
                Ok(result) => result,
                Err(error) => return charged_event(position, source, before, &self.meter, error),
            };
            let transition = system
                .transition_key(&transition)
                .map_err(FiniteExecutionError::Identity)?;
            let transition = String::from_utf8(transition).map_err(|_| backend(broken()))?;
            let (created, deleted) =
                membership_effects(&kernel.ir, parent.state, &trial.post).map_err(backend)?;
            let slot = self.next_slot;
            self.next_slot = slot
                .checked_add(1)
                .ok_or(FiniteExecutionError::Unrepresentable)?;
            if !kernel.ir.invariants.is_empty() {
                self.findings = Some(PendingFindings {
                    position: position.clone(),
                    slot,
                    post: trial.post.clone(),
                    cursor: InvariantCursor::default(),
                });
            }
            let writes = trial.writes();
            return Ok(Some(event(
                position,
                source,
                self.meter.used() - before,
                StepOutcomeV1::PostState(PackedPostState {
                    slot,
                    state: trial.post,
                    transition,
                    writes,
                    created,
                    deleted,
                    origins: parent.origins.to_vec(),
                }),
            )));
        }
        Ok(None)
    }

    fn next_binding(
        &mut self,
        kernel: &NativeKernel,
        row: &[u8],
    ) -> Result<Option<Binding>, ExpansionFailure> {
        let operation = kernel
            .ir
            .operations
            .get(self.operation)
            .ok_or_else(broken)?;
        if self.invocations.is_none() {
            let ranks = operation
                .parameters
                .iter()
                .map(|parameter| live_parameter_ranks(&parameter.domain, &kernel.ir.layout, row))
                .collect::<Result<Vec<_>, _>>()?;
            let order =
                ReceiverParameterOrder::new(ranks.iter().map(ParameterRanks::len).collect());
            self.invocations = Some(Invocations { ranks, order });
        }
        let walk = self.invocations.as_mut().ok_or_else(broken)?;
        let receivers = kernel
            .receiver_orders
            .get(self.operation)
            .ok_or_else(broken)?;
        while let Some(position) = walk.order.next(receivers)? {
            let layout = kernel
                .ir
                .layout
                .objects
                .get(position.receiver)
                .ok_or_else(broken)?;
            if !object_is_operation_receiver(row, layout, operation)? {
                walk.order.skip_receiver();
                continue;
            }
            let values = position
                .digits
                .into_iter()
                .zip(&walk.ranks)
                .map(|(digit, ranks)| ranks.encoding(digit))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(Some(Binding {
                receiver: u64::try_from(position.receiver).map_err(|_| broken())?,
                receiver_order: u64::try_from(position.receiver_order).map_err(|_| broken())?,
                argument: position.argument,
                values,
            }));
        }
        Ok(None)
    }
}

impl Binding {
    fn position(
        &self,
        parent: u64,
        candidate: u64,
        operation: usize,
    ) -> Result<CandidatePosV1, FiniteExecutionError> {
        Ok(CandidatePosV1 {
            parent,
            candidate,
            operation: Some(
                u64::try_from(operation).map_err(|_| FiniteExecutionError::Unrepresentable)?,
            ),
            receiver: Some(self.receiver_order),
            argument: Some(self.argument),
            membership: None,
            field: None,
            result: None,
        })
    }
}

fn frame_inputs<'a>(
    kernel: &'a NativeKernel,
    predecessor: &'a [u8],
    operation: usize,
    receiver: u64,
) -> FrameInputs<'a> {
    FrameInputs {
        ir: &kernel.ir,
        operation_index: operation,
        operation: &kernel.ir.operations[operation],
        clauses: &kernel.clauses,
        frames: &kernel.frames,
        predecessor,
        receiver,
    }
}

fn membership_effects(
    ir: &NativeModelIr,
    predecessor: &[u8],
    post: &[u8],
) -> Result<(Vec<u32>, Vec<u32>), ExpansionFailure> {
    let mut created = Vec::new();
    let mut deleted = Vec::new();
    for (object, layout) in ir.layout.objects.iter().enumerate() {
        let before = read_bits(predecessor, layout.presence_bit, 1)?;
        let after = read_bits(post, layout.presence_bit, 1)?;
        if before == after {
            continue;
        }
        let slot = u32::try_from(object).map_err(|_| broken())?;
        if after == 1 {
            created.push(slot);
        } else {
            deleted.push(slot);
        }
    }
    Ok((created, deleted))
}

#[derive(Default)]
pub(super) struct InvariantCursor {
    invariant: usize,
    object: usize,
}

impl InvariantCursor {
    pub(super) fn next(
        &mut self,
        kernel: &NativeKernel,
        post: &[u8],
    ) -> Result<Option<NativeInvariantOutcome>, ExpansionFailure> {
        while let Some(&entry) = kernel.clauses.invariant_indices().get(self.invariant) {
            let clause = kernel
                .ir
                .invariants
                .get(self.invariant)
                .ok_or_else(broken)?;
            let invariant = u32::try_from(self.invariant).map_err(|_| broken())?;
            let parameter = clause
                .parameters
                .iter()
                .find(|parameter| parameter.name.as_deref() == Some("self"));
            let object = if let Some(parameter) = parameter {
                let NativeValueDomain::Reference { target, .. } = &parameter.domain else {
                    return Err(broken());
                };
                let mut receiver = None;
                while let Some(slot) = kernel.ir.layout.objects.get(self.object) {
                    let position = self.object;
                    self.object += 1;
                    if read_bits(post, slot.presence_bit, 1)? == 0 {
                        continue;
                    }
                    let tag = read_bits(post, slot.variant_bit, usize::from(slot.variant_width))?
                        as usize;
                    let variant = slot.variants.get(tag).ok_or_else(broken)?;
                    if variant.effective.as_ref() == Some(target) {
                        receiver = Some(u32::try_from(position).map_err(|_| broken())?);
                        break;
                    }
                }
                let Some(receiver) = receiver else {
                    self.invariant += 1;
                    self.object = 0;
                    continue;
                };
                Some(receiver)
            } else {
                self.invariant += 1;
                None
            };
            let receiver = u64::from(object.unwrap_or(0));
            let locals = bind_clause_locals(clause, None, &[], &kernel.ir, receiver)?;
            let holds = kernel
                .clauses
                .evaluate(entry, post, post, &locals, receiver)
                .map_err(compile_failure)?;
            return Ok(Some(NativeInvariantOutcome {
                invariant,
                object,
                violated: !holds,
            }));
        }
        Ok(None)
    }
}

fn event(
    position: CandidatePosV1,
    source_occurrence: u64,
    charged: u64,
    outcome: StepOutcomeV1,
) -> StepEventV1 {
    let mut charges = std::collections::BTreeMap::new();
    if charged != 0 {
        charges.insert(Setting::ExpansionMaxCandidates.name(), charged);
    }
    StepEventV1 {
        position,
        source_occurrence,
        charges,
        outcome,
    }
}

fn charged_event(
    position: CandidatePosV1,
    source: u64,
    before: u64,
    meter: &NativeCandidateMeter,
    error: ExpansionFailure,
) -> Result<Option<StepEventV1>, FiniteExecutionError> {
    match error {
        ExpansionFailure::Stopped(stop) => Ok(Some(event(
            position,
            source,
            meter.used() - before,
            StepOutcomeV1::Stopped(stop),
        ))),
        _ => Err(backend(error)),
    }
}

fn backend(error: ExpansionFailure) -> FiniteExecutionError {
    FiniteExecutionError::Backend(error)
}
