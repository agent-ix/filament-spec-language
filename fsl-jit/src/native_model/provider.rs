// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-1 adapter for the compiled native candidate and clause entries.

use super::frame_candidates::{for_each_candidate, FrameCursor, FrameInputs, FrameTrial};
use super::odometer::{cardinality, Odometer};
use super::{
    compile::{meter_table, CompiledClauses, CompiledFrames},
    CompileError,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::{
    model::ModelSystem, ExpansionFailure, NativeCandidateAdvance, NativeCandidateAdvanceAllowance,
    NativeCandidateCursor, NativeCandidatePhase, NativeCandidatePhaseDisposition,
    NativeCandidatePhaseObserver, NativeCandidatePhaseReply, NativeCandidateValue,
    NativeCandidateVerifierBinding, NativeCandidateWrite, NativeClause, NativeExpansionCandidate,
    NativeExpansionCandidateDisposition, NativeExpansionError, NativeExpansionOrdinal,
    NativeExpansionParent, NativeExpansionProviderStop, NativeExpansionStop,
    NativeExpansionVisitor, NativeFrameAction, NativeFrameObject, NativeInvariantOutcome,
    NativeKernelCompileError, NativeKernelCompiler, NativeKernelPreparationCapability,
    NativeKernelPreparationMeter, NativeKernelProviderFailure, NativeModelIr, NativeOperation,
    NativeParentOrdinal, NativePostconditionIdentity, NativePreconditionIdentity,
    NativePreparedCandidateBatch, NativePreparedCandidateRow, NativeRowOrdinal, NativeStateLayout,
    NativeSuccessorKernel, NativeValueDomain,
};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub(super) enum VerifierBindingCache {
    Empty,
    Building,
    Ready {
        binding: NativeCandidateVerifierBinding,
        owner: Option<NativeKernelPreparationCapability>,
    },
}

/// Compiled entries and immutable layout for one admitted finite model.
pub struct PreparedNativeModel {
    pub(super) ir: Arc<NativeModelIr>,
    pub(super) clauses: CompiledClauses,
    pub(super) verifier_binding: std::sync::Mutex<VerifierBindingCache>,
    frames: CompiledFrames,
    receiver_order: Vec<usize>,
    invariant_order: Vec<(usize, usize)>,
    candidate_ceiling: Option<u64>,
}

impl super::NativeModelCompiler {
    /// Lower the admitted model under the caller's preparation meter.
    ///
    /// # Errors
    /// Preparation was stopped, the layout was malformed, or native code
    /// could not be generated and retained.
    pub fn prepare(
        &self,
        ir: NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<PreparedNativeModel, NativeKernelCompileError> {
        PreparedNativeModel::prepare(ir, meter).map_err(Into::into)
    }
}

impl PreparedNativeModel {
    fn prepare(
        ir: NativeModelIr,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Self, CompileError> {
        Self::prepare_shared(Arc::new(ir), meter)
    }

    fn prepare_shared(
        ir: Arc<NativeModelIr>,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Self, CompileError> {
        let clauses = CompiledClauses::compile(&ir, meter)?;
        let receiver_order = receiver_order(&ir);
        meter_table::<usize>(meter, receiver_order.capacity())?;
        let invariant_order = invariant_order(&ir, meter)?;
        let frames = CompiledFrames::compile(&ir, meter)?;
        let candidate_ceiling = super::frame_candidates::candidate_ceiling(&ir);
        Ok(Self {
            candidate_ceiling,
            ir,
            clauses,
            verifier_binding: std::sync::Mutex::new(VerifierBindingCache::Empty),
            frames,
            receiver_order,
            invariant_order,
        })
    }
}

impl NativeKernelCompiler for super::NativeModelCompiler {
    fn compile_predicates(
        &self,
        batch: Arc<fsl_eval::simulation::model::predicate_kernel::NativePredicateBatch>,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<
        Option<fsl_eval::simulation::model::predicate_kernel::NativeCompiledPredicates>,
        NativeKernelCompileError,
    > {
        super::scalar::compile_predicates(batch, meter)
    }

    fn compile(
        &self,
        ir: Arc<NativeModelIr>,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Arc<dyn NativeSuccessorKernel>, NativeKernelCompileError> {
        PreparedNativeModel::prepare_shared(ir, meter)
            .map_err(NativeKernelCompileError::from)
            .map(|kernel| Arc::new(kernel) as Arc<dyn NativeSuccessorKernel>)
    }
}

impl NativeSuccessorKernel for PreparedNativeModel {
    fn prepared_model(&self) -> Option<&Arc<NativeModelIr>> {
        Some(&self.ir)
    }

    fn scalar_plan<'a>(
        &'a self,
        system: &ModelSystem<'_>,
        root: u64,
        invariant: &str,
        ctx: &EvalContext<'_>,
    ) -> Result<
        Option<Box<dyn fsl_eval::simulation::NativeScalarPlan + 'a>>,
        fsl_eval::simulation::model::ModelKeyExpansionError,
    > {
        if !self
            .candidate_ceiling
            .is_some_and(|count| count <= system.native_candidate_meter().limit())
        {
            return Ok(None);
        }
        super::scalar::prepare(self, system, root, invariant, ctx)
    }

    fn fixed_position_plan<'a>(
        &'a self,
        system: &ModelSystem<'_>,
        root: &[u8],
        invariant: &str,
        ctx: &EvalContext<'_>,
    ) -> Result<
        Option<Box<dyn fsl_eval::simulation::NativeScalarPlan + 'a>>,
        fsl_eval::simulation::model::ModelKeyExpansionError,
    > {
        super::scalar::prepare_fixed(self, system, root, invariant, ctx)
    }

    fn supports_candidate_cursor(&self) -> bool {
        true
    }

    fn candidate_cursor_setup_scratch_bytes(&self, parent_bytes: u64) -> Option<u64> {
        // The session already owns its immutable parent snapshot. Cursor
        // startup makes one provider-owned predecessor copy and boxes the
        // retained cursor; account both before either allocation occurs.
        let parent_copies = parent_bytes;
        let cursor =
            u64::try_from(std::mem::size_of::<PreparedCandidateCursor<'_, '_, '_>>()).ok()?;
        let arc_headers = u64::try_from(3 * std::mem::size_of::<usize>()).ok()?;
        parent_copies.checked_add(cursor)?.checked_add(arc_headers)
    }

    fn invariant_outcome_bounds(&self) -> Option<(u64, u64)> {
        let rows = u64::try_from(self.invariant_order.len())
            .ok()?
            .checked_mul(u64::try_from(self.ir.invariants.len()).ok()?)?;
        let output = rows.checked_mul(std::mem::size_of::<NativeInvariantOutcome>() as u64)?;
        let node_scratch = self
            .ir
            .invariants
            .iter()
            .map(|clause| {
                (clause.nodes.len() as u64)
                    .saturating_mul(32)
                    .saturating_add(
                        clause
                            .parameters
                            .iter()
                            .map(|parameter| u64::from(parameter.slot) + 1)
                            .max()
                            .unwrap_or(1)
                            .saturating_mul(16),
                    )
            })
            .max()
            .unwrap_or(0)
            .checked_add(output)?;
        let scratch = node_scratch;
        Some((output, scratch))
    }

    #[implements("FR-1070-AC-1", "FR-120-AC-29")]
    fn expand_live(
        &self,
        system: &ModelSystem<'_>,
        parent: NativeExpansionParent<'_>,
        ctx: &mut EvalContext<'_>,
        visit: &mut NativeExpansionVisitor<'_>,
    ) -> Option<Result<u64, NativeExpansionError>> {
        let mut ordinal = NativeExpansionOrdinal(0);
        let result = self.visit_live_candidates(system, parent, ctx, visit, &mut ordinal, false);
        Some(result.map_err(|error| error.at(ordinal)))
    }

    fn expand_successors(
        &self,
        system: &ModelSystem<'_>,
        parent: NativeExpansionParent<'_>,
        ctx: &mut EvalContext<'_>,
        visit: &mut NativeExpansionVisitor<'_>,
    ) -> Option<Result<u64, NativeExpansionError>> {
        let mut ordinal = NativeExpansionOrdinal(0);
        let result = self.visit_live_candidates(system, parent, ctx, visit, &mut ordinal, true);
        Some(result.map_err(|error| error.at(ordinal)))
    }

    fn candidate_cursor<'a>(
        &'a self,
        system: &'a ModelSystem<'_>,
        parent: NativeExpansionParent<'_>,
        ctx: &'a mut EvalContext<'_>,
    ) -> Option<Result<Box<dyn NativeCandidateCursor + 'a>, NativeExpansionError>> {
        let result = (|| {
            let packed = packed_parent(system, parent, ctx)?;
            let predecessor: Arc<[u8]> = Arc::from(packed.as_ref());
            self.validate_parent(&predecessor)?;
            Ok::<_, RunError>(PreparedCandidateCursor::new(
                self,
                system,
                predecessor,
                ctx,
                NativeParentOrdinal(0),
                NativeRowOrdinal(0),
                None,
            ))
        })();
        Some(
            result
                .map(|cursor| Box::new(cursor) as Box<dyn NativeCandidateCursor + 'a>)
                .map_err(|error| error.at(NativeExpansionOrdinal(0))),
        )
    }

    fn candidate_cursor_with_observer<'a>(
        &'a self,
        system: &'a ModelSystem<'_>,
        parent: NativeExpansionParent<'_>,
        ctx: &'a mut EvalContext<'_>,
        parent_ordinal: NativeParentOrdinal,
        global_base: NativeRowOrdinal,
        observer: &'a mut dyn NativeCandidatePhaseObserver,
    ) -> Option<Result<Box<dyn NativeCandidateCursor + 'a>, NativeExpansionError>> {
        observer.begin_cursor();
        let result = (|| {
            let packed = packed_parent(system, parent, ctx)?;
            let predecessor: Arc<[u8]> = Arc::from(packed.as_ref());
            self.validate_parent(&predecessor)?;
            Ok::<_, RunError>(PreparedCandidateCursor::new(
                self,
                system,
                predecessor,
                ctx,
                parent_ordinal,
                global_base,
                Some(observer),
            ))
        })();
        Some(
            result
                .map(|cursor| Box::new(cursor) as Box<dyn NativeCandidateCursor + 'a>)
                .map_err(|error| error.at(NativeExpansionOrdinal(0))),
        )
    }

    fn invariant_outcomes(
        &self,
        system: &ModelSystem<'_>,
        parent: NativeExpansionParent<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<fsl_eval::simulation::NativeParentFindings<'_>, NativeExpansionError>> {
        let result = (|| {
            let parent = packed_parent(system, parent, ctx)?;
            self.validate_parent(parent.as_ref())?;
            let outcomes = self.evaluate_invariants(parent.as_ref(), ctx)?;
            Ok(fsl_eval::simulation::NativeParentFindings {
                model: &self.ir,
                outcomes,
            })
        })();
        Some(result.map_err(|error: RunError| error.at(NativeExpansionOrdinal(0))))
    }
}

/// Keep packed materialization local to the call, or borrow an existing row.
enum PackedParentBytes<'a> {
    Owned(Vec<u8>),
    Borrowed(&'a [u8]),
}

impl AsRef<[u8]> for PackedParentBytes<'_> {
    fn as_ref(&self) -> &[u8] {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Borrowed(bytes) => bytes,
        }
    }
}

fn packed_parent<'a>(
    system: &ModelSystem<'_>,
    parent: NativeExpansionParent<'a>,
    ctx: &EvalContext<'_>,
) -> Result<PackedParentBytes<'a>, RunError> {
    match parent {
        NativeExpansionParent::State(state) => {
            let packed = system.pack_state(state, ctx)?.ok_or_else(broken)?;
            let layout = system.packed_layout(ctx)?.ok_or_else(broken)?;
            let logical_len = layout.logical_byte_len();
            let bytes = packed
                .with_row_bytes(|row| row.get(..logical_len).map(<[u8]>::to_vec))
                .map_err(|_| broken())?
                .ok_or_else(broken)?;
            Ok(PackedParentBytes::Owned(bytes))
        }
        NativeExpansionParent::Packed(bytes) => Ok(PackedParentBytes::Borrowed(bytes)),
    }
}

impl PreparedNativeModel {
    fn validate_parent(&self, bytes: &[u8]) -> Result<(), RunError> {
        let bits = self.ir.layout.bit_len;
        if bytes.len() != bits.div_ceil(8) || super::verifier::has_nonzero_padding(bytes, bits) {
            return Err(broken());
        }
        Ok(())
    }

    fn visit_live_candidates(
        &self,
        system: &ModelSystem<'_>,
        parent: NativeExpansionParent<'_>,
        ctx: &mut EvalContext<'_>,
        visit: &mut NativeExpansionVisitor<'_>,
        ordinal: &mut NativeExpansionOrdinal,
        successors_only: bool,
    ) -> Result<u64, RunError> {
        let packed = packed_parent(system, parent, ctx)?;
        let predecessor = packed.as_ref();
        let packed_predecessor: Arc<[u8]> = Arc::from(predecessor);
        self.validate_parent(predecessor)?;
        self.visit_trials(
            system,
            predecessor,
            ctx,
            ordinal,
            successors_only,
            |binding, ordinal, disposition, trial, ctx| {
                if successors_only && trial.is_none() {
                    return Ok(());
                }
                let (disposition, post_state, writes) = match (disposition, trial) {
                    (NativeExpansionCandidateDisposition::FrameRejected, None) => (
                        NativeExpansionCandidateDisposition::FrameRejected,
                        None,
                        Vec::new(),
                    ),
                    (NativeExpansionCandidateDisposition::PreconditionAccepted, None)
                    | (NativeExpansionCandidateDisposition::PreconditionRejected, None) => {
                        (disposition, None, Vec::new())
                    }
                    (_, Some(trial)) => {
                        let postconditions_hold = self.postconditions_hold(
                            binding.operation_index,
                            binding.operation,
                            predecessor,
                            &trial.post,
                            trial.locals,
                            binding.receiver,
                        )?;
                        let disposition = if postconditions_hold {
                            NativeExpansionCandidateDisposition::Successor
                        } else {
                            NativeExpansionCandidateDisposition::PostconditionRejected
                        };
                        let writes = trial.writes();
                        (disposition, Some(trial.post), writes)
                    }
                    _ => return Err(broken()),
                };
                if successors_only && disposition != NativeExpansionCandidateDisposition::Successor
                {
                    return Ok(());
                }
                visit(
                    NativeExpansionCandidate {
                        parent: NativeParentOrdinal(0),
                        ordinal,
                        global_ordinal: NativeRowOrdinal(ordinal.0),
                        model: self.ir.clone(),
                        operation: u32::try_from(binding.operation_index).map_err(|_| broken())?,
                        receiver: u32::try_from(binding.receiver).map_err(|_| broken())?,
                        argument_ranks: binding.arguments.to_vec(),
                        predecessor: packed_predecessor.clone(),
                        disposition,
                        post_state,
                        writes,
                        invariants: Vec::new(),
                        transition_key: None,
                    },
                    ctx,
                )
                .map_err(RunError::Semantic)?;
                Ok(())
            },
        )
    }

    fn visit_trials(
        &self,
        system: &ModelSystem<'_>,
        predecessor: &[u8],
        ctx: &mut EvalContext<'_>,
        ordinal: &mut NativeExpansionOrdinal,
        successors_only: bool,
        mut visit: impl FnMut(
            TrialBinding<'_>,
            NativeExpansionOrdinal,
            NativeExpansionCandidateDisposition,
            Option<FrameTrial<'_>>,
            &mut EvalContext<'_>,
        ) -> Result<(), RunError>,
    ) -> Result<u64, RunError> {
        let mut meter = system.native_candidate_meter();
        // Preserve a binding expansion search limit by retaining ordinary
        // enumeration unless the complete parent fits by construction.
        let direct = successors_only && self.candidate_ceiling.is_some_and(|n| n <= meter.limit());
        for (operation_index, operation) in self.ir.operations.iter().enumerate() {
            let ranks = operation
                .parameters
                .iter()
                .map(|parameter| {
                    live_parameter_ranks(&parameter.domain, &self.ir.layout, predecessor)
                })
                .collect::<Result<Vec<_>, _>>()?;
            let radices = ranks.iter().map(ParameterRanks::len).collect();
            let mut order = ReceiverParameterOrder::new(radices);
            while let Some(binding) = order.next(&self.receiver_order)? {
                let receiver_index = binding.receiver;
                let layout = self
                    .ir
                    .layout
                    .objects
                    .get(receiver_index)
                    .ok_or_else(broken)?;
                if !object_is_operation_receiver(system, predecessor, layout, operation)? {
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
                *ordinal = NativeExpansionOrdinal(u128::from(meter.used()));
                meter.advance(ctx)?;
                let enabled = self.preconditions_hold(
                    operation_index,
                    operation,
                    predecessor,
                    &arguments,
                    receiver,
                )?;
                let trial_binding = TrialBinding {
                    operation_index,
                    operation,
                    receiver,
                    arguments: &arguments,
                };
                visit(
                    trial_binding,
                    *ordinal,
                    if enabled {
                        NativeExpansionCandidateDisposition::PreconditionAccepted
                    } else {
                        NativeExpansionCandidateDisposition::PreconditionRejected
                    },
                    None,
                    ctx,
                )?;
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
                        direct,
                        ctx,
                        |trial, candidate_ordinal, ctx| {
                            let trial = if let Some(mut trial) = trial {
                                canonicalize_inactive_bits(&self.ir.layout, &mut trial.post)?;
                                Some(trial)
                            } else {
                                None
                            };
                            visit(
                                TrialBinding {
                                    operation_index,
                                    operation,
                                    receiver,
                                    arguments: &arguments,
                                },
                                candidate_ordinal,
                                if trial.is_some() {
                                    NativeExpansionCandidateDisposition::Successor
                                } else {
                                    NativeExpansionCandidateDisposition::FrameRejected
                                },
                                trial,
                                ctx,
                            )
                        },
                    )?;
                }
            }
        }
        Ok(meter.used())
    }
}

struct OperationCursor {
    index: usize,
    ranks: Vec<ParameterRanks>,
    order: ReceiverParameterOrder,
}

#[derive(Clone)]
struct InvocationCursor {
    operation_index: usize,
    receiver: u64,
    arguments: Vec<u128>,
}

struct PendingInvocation {
    operation_index: usize,
    receiver: u64,
    digits: Vec<u128>,
    ordinal: NativeExpansionOrdinal,
}

/// Retains the canonical nested invocation and frame odometers across caller
/// requests. It owns no emitted rows and keeps the original route context
/// exclusively borrowed for the lifetime of the traversal.
struct PreparedCandidateCursor<'a, 'system, 'ctx> {
    prepared: &'a PreparedNativeModel,
    system: &'a ModelSystem<'system>,
    predecessor: Arc<[u8]>,
    ctx: &'a mut EvalContext<'ctx>,
    parent_ordinal: NativeParentOrdinal,
    global_base: NativeRowOrdinal,
    phase_observer: Option<&'a mut dyn NativeCandidatePhaseObserver>,
    observer_attested_operation: Option<(u32, Arc<fsl_eval::simulation::NativeModelIr>)>,
    meter: fsl_eval::simulation::NativeCandidateMeter,
    operation_index: usize,
    operation: Option<OperationCursor>,
    pending_frame: Option<InvocationCursor>,
    pending_invocation: Option<PendingInvocation>,
    frame: Option<(InvocationCursor, FrameCursor)>,
    pending_frame_ordinal: Option<NativeExpansionOrdinal>,
    ordinal: NativeExpansionOrdinal,
    done: bool,
}

impl<'a, 'system, 'ctx> PreparedCandidateCursor<'a, 'system, 'ctx> {
    fn new(
        prepared: &'a PreparedNativeModel,
        system: &'a ModelSystem<'system>,
        predecessor: Arc<[u8]>,
        ctx: &'a mut EvalContext<'ctx>,
        parent_ordinal: NativeParentOrdinal,
        global_base: NativeRowOrdinal,
        phase_observer: Option<&'a mut dyn NativeCandidatePhaseObserver>,
    ) -> Self {
        Self {
            prepared,
            system,
            predecessor,
            meter: system.native_candidate_meter(),
            ctx,
            parent_ordinal,
            global_base,
            phase_observer,
            observer_attested_operation: None,
            operation_index: 0,
            operation: None,
            pending_frame: None,
            pending_invocation: None,
            frame: None,
            pending_frame_ordinal: None,
            ordinal: NativeExpansionOrdinal(0),
            done: false,
        }
    }

    fn candidate(
        &mut self,
        invocation: &InvocationCursor,
        ordinal: NativeExpansionOrdinal,
        disposition: NativeExpansionCandidateDisposition,
        trial: Option<FrameTrial<'_>>,
    ) -> Result<NativeExpansionCandidate, RunError> {
        let (disposition, post_state, writes) = match (disposition, trial) {
            (NativeExpansionCandidateDisposition::FrameRejected, None) => (
                NativeExpansionCandidateDisposition::FrameRejected,
                None,
                Vec::new(),
            ),
            (
                NativeExpansionCandidateDisposition::PreconditionAccepted
                | NativeExpansionCandidateDisposition::PreconditionRejected,
                None,
            ) => (disposition, None, Vec::new()),
            (_, Some(mut trial)) => {
                canonicalize_inactive_bits(&self.prepared.ir.layout, &mut trial.post)?;
                let operation = self
                    .prepared
                    .ir
                    .operations
                    .get(invocation.operation_index)
                    .ok_or_else(broken)?;
                let holds = if let Some(observer) = self.phase_observer.as_deref_mut() {
                    self.prepared.postconditions_hold_observed(
                        invocation.operation_index,
                        operation,
                        &self.predecessor,
                        &trial.post,
                        trial.locals,
                        invocation.receiver,
                        self.parent_ordinal,
                        self.global_base,
                        ordinal,
                        observer,
                        &mut self.observer_attested_operation,
                    )?
                } else {
                    self.prepared.postconditions_hold(
                        invocation.operation_index,
                        operation,
                        &self.predecessor,
                        &trial.post,
                        trial.locals,
                        invocation.receiver,
                    )?
                };
                let writes = trial.writes();
                (
                    if holds {
                        NativeExpansionCandidateDisposition::Successor
                    } else {
                        NativeExpansionCandidateDisposition::PostconditionRejected
                    },
                    Some(trial.post),
                    writes,
                )
            }
            _ => return Err(broken()),
        };
        let candidate = NativeExpansionCandidate {
            parent: NativeParentOrdinal(0),
            ordinal,
            global_ordinal: NativeRowOrdinal(ordinal.0),
            model: self.prepared.ir.clone(),
            operation: u32::try_from(invocation.operation_index).map_err(|_| broken())?,
            receiver: u32::try_from(invocation.receiver).map_err(|_| broken())?,
            argument_ranks: invocation.arguments.clone(),
            predecessor: self.predecessor.clone(),
            disposition,
            post_state,
            writes,
            invariants: Vec::new(),
            transition_key: None,
        };
        // The typed occurrence is sufficient until a retained edge or witness
        // actually needs its canonical label.
        Ok(candidate)
    }

    fn next_operation(&mut self) -> Result<bool, RunError> {
        let Some(operation) = self.prepared.ir.operations.get(self.operation_index) else {
            return Ok(false);
        };
        let index = self.operation_index;
        self.operation_index = self.operation_index.checked_add(1).ok_or_else(broken)?;
        let ranks = operation
            .parameters
            .iter()
            .map(|parameter| {
                live_parameter_ranks(
                    &parameter.domain,
                    &self.prepared.ir.layout,
                    &self.predecessor,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let radices = ranks.iter().map(ParameterRanks::len).collect();
        self.operation = Some(OperationCursor {
            index,
            ranks,
            order: ReceiverParameterOrder::new(radices),
        });
        Ok(true)
    }
}

impl NativeCandidateCursor for PreparedCandidateCursor<'_, '_, '_> {
    fn next_candidate(&mut self) -> Result<Option<NativeExpansionCandidate>, NativeExpansionError> {
        if self.done {
            return Ok(None);
        }
        let result = self.next_candidate_inner();
        match result {
            Ok(candidate) => Ok(candidate),
            Err(error) => {
                self.done = true;
                Err(error.at(self.ordinal))
            }
        }
    }

    fn advance_bounded(
        &mut self,
        allowance: NativeCandidateAdvanceAllowance,
    ) -> Result<NativeCandidateAdvance, NativeExpansionError> {
        if self.done {
            return Ok(NativeCandidateAdvance::Complete);
        }
        match self.next_candidate_bounded_inner(allowance) {
            Ok(advance) => Ok(advance),
            Err(error) => {
                self.done = true;
                Err(error.at(self.ordinal))
            }
        }
    }
}

impl PreparedCandidateCursor<'_, '_, '_> {
    /// Conservative one-candidate upper bounds. These include all cursor-owned
    /// vectors that can grow with model objects, operation parameters, frame
    /// slots and fields, plus the pinned predecessor bytes. The reservation is
    /// checked before `next_candidate_inner` can advance or materialize a row.
    fn advance_bounds(&self) -> (u64, u64) {
        let model = &self.prepared.ir;
        let packed_bytes = model.layout.bit_len.div_ceil(8) as u64;
        let parameter_count = model
            .operations
            .iter()
            .map(|operation| operation.parameters.len())
            .max()
            .unwrap_or(0) as u64;
        let object_count = model.layout.objects.len() as u64;
        let field_count = model
            .layout
            .objects
            .iter()
            .map(|object| {
                object
                    .variants
                    .iter()
                    .map(|variant| variant.fields.len())
                    .max()
                    .unwrap_or(0) as u64
            })
            .fold(0_u64, u64::saturating_add);
        let action_count = model
            .operations
            .iter()
            .map(|operation| operation.frame.len())
            .max()
            .unwrap_or(0) as u64;
        let slot_count = model
            .operations
            .iter()
            .flat_map(|operation| &operation.frame)
            .map(|action| u64::from(action_last_slot_bound(action)) + 1)
            .max()
            .unwrap_or(0)
            .max(parameter_count);
        let relation_nodes = model
            .invariants
            .iter()
            .chain(model.operations.iter().flat_map(|operation| {
                operation
                    .preconditions
                    .iter()
                    .chain(&operation.postconditions)
            }))
            .map(|clause| clause.nodes.len() as u64)
            .fold(0_u64, u64::saturating_add);
        let frame_dimension_bytes = action_count
            .saturating_mul(std::mem::size_of::<usize>() as u64)
            .saturating_add(
                field_count.saturating_mul(std::mem::size_of::<NativeCandidateWrite>() as u64),
            );
        let output = (std::mem::size_of::<NativeExpansionCandidate>() as u64)
            .saturating_add(parameter_count.saturating_mul(16))
            .saturating_add(packed_bytes)
            .saturating_add(
                field_count.saturating_mul(std::mem::size_of::<NativeCandidateWrite>() as u64),
            );
        let ranks = parameter_count
            .saturating_mul(object_count.saturating_add(1))
            .saturating_mul(16)
            .saturating_add(
                parameter_count.saturating_mul(std::mem::size_of::<ParameterRanks>() as u64),
            );
        let frame = slot_count
            .saturating_mul(16)
            .saturating_add(frame_dimension_bytes.saturating_mul(4))
            .saturating_add(
                field_count.saturating_mul(std::mem::size_of::<NativeCandidateWrite>() as u64 * 3),
            )
            .saturating_add(relation_nodes.saturating_mul(32));
        let observer_row_bytes = if self.phase_observer.is_some() {
            let local_count = model
                .operations
                .iter()
                .flat_map(|operation| {
                    operation
                        .preconditions
                        .iter()
                        .chain(&operation.postconditions)
                })
                .flat_map(|clause| &clause.parameters)
                .map(|parameter| u64::from(parameter.slot).saturating_add(1))
                .max()
                .unwrap_or(0);
            (std::mem::size_of::<fsl_eval::simulation::NativePreparedCandidateRow>() as u64)
                .saturating_add(std::mem::size_of::<
                    fsl_eval::simulation::NativePreparedCandidateBatch,
                >() as u64)
                .saturating_add(local_count.saturating_mul(std::mem::size_of::<u128>() as u64))
                .saturating_add(packed_bytes.saturating_mul(2))
                .saturating_add(8_u64.saturating_mul(std::mem::size_of::<usize>() as u64))
        } else {
            0
        };
        let scratch = (self.predecessor.len() as u64)
            .saturating_add(output)
            .saturating_add(ranks)
            .saturating_add(frame)
            .saturating_add(packed_bytes)
            .saturating_add(observer_row_bytes)
            .saturating_add(
                (object_count + parameter_count + action_count)
                    .saturating_mul(std::mem::size_of::<Vec<u128>>() as u64),
            );
        (output, scratch)
    }

    fn next_candidate_bounded_inner(
        &mut self,
        allowance: NativeCandidateAdvanceAllowance,
    ) -> Result<NativeCandidateAdvance, RunError> {
        loop {
            if self.frame.is_none()
                && self.pending_invocation.is_none()
                && self.pending_frame.is_none()
                && self.operation.is_none()
                && self.operation_index >= self.prepared.ir.operations.len()
            {
                self.done = true;
                return Ok(NativeCandidateAdvance::Complete);
            }
            if self.frame.is_none() {
                let (required_output_bytes, required_scratch_bytes) = self.advance_bounds();
                if required_output_bytes > allowance.output_bytes
                    || required_scratch_bytes > allowance.scratch_bytes
                {
                    return Ok(NativeCandidateAdvance::Paused {
                        required_output_bytes,
                        required_scratch_bytes,
                    });
                }
            }
            if let Some(pending) = self.pending_invocation.take() {
                let (required_output_bytes, required_scratch_bytes) = self.advance_bounds();
                if required_output_bytes > allowance.output_bytes
                    || required_scratch_bytes > allowance.scratch_bytes
                {
                    self.pending_invocation = Some(pending);
                    return Ok(NativeCandidateAdvance::Paused {
                        required_output_bytes,
                        required_scratch_bytes,
                    });
                }
                let operation = self
                    .prepared
                    .ir
                    .operations
                    .get(pending.operation_index)
                    .ok_or_else(broken)?;
                let arguments = {
                    let cursor = self.operation.as_ref().ok_or_else(broken)?;
                    if cursor.index != pending.operation_index
                        || cursor.ranks.len() != pending.digits.len()
                    {
                        return Err(broken());
                    }
                    let mut arguments = Vec::new();
                    arguments
                        .try_reserve_exact(pending.digits.len())
                        .map_err(|_| allocation_failed())?;
                    for (digit, ranks) in pending.digits.iter().zip(&cursor.ranks) {
                        arguments.push(ranks.encoding(*digit)?);
                    }
                    arguments
                };
                let enabled = if let Some(observer) = self.phase_observer.as_deref_mut() {
                    self.prepared.preconditions_hold_observed(
                        pending.operation_index,
                        operation,
                        &self.predecessor,
                        &arguments,
                        pending.receiver,
                        self.parent_ordinal,
                        self.global_base,
                        pending.ordinal,
                        observer,
                        &mut self.observer_attested_operation,
                    )?
                } else {
                    self.prepared.preconditions_hold(
                        pending.operation_index,
                        operation,
                        &self.predecessor,
                        &arguments,
                        pending.receiver,
                    )?
                };
                let invocation = InvocationCursor {
                    operation_index: pending.operation_index,
                    receiver: pending.receiver,
                    arguments,
                };
                if enabled {
                    self.pending_frame = Some(InvocationCursor {
                        operation_index: invocation.operation_index,
                        receiver: invocation.receiver,
                        arguments: invocation.arguments.clone(),
                    });
                }
                let candidate = self.candidate(
                    &invocation,
                    pending.ordinal,
                    if enabled {
                        NativeExpansionCandidateDisposition::PreconditionAccepted
                    } else {
                        NativeExpansionCandidateDisposition::PreconditionRejected
                    },
                    None,
                )?;
                return Ok(NativeCandidateAdvance::Candidate {
                    candidate,
                    output_bytes: required_output_bytes,
                    scratch_bytes: required_scratch_bytes,
                });
            }

            if let Some((invocation, mut frame)) = self.frame.take() {
                let (required_output_bytes, required_scratch_bytes) = self.advance_bounds();
                if required_output_bytes > allowance.output_bytes
                    || required_scratch_bytes > allowance.scratch_bytes
                {
                    self.frame = Some((invocation, frame));
                    return Ok(NativeCandidateAdvance::Paused {
                        required_output_bytes,
                        required_scratch_bytes,
                    });
                }
                let operation = self
                    .prepared
                    .ir
                    .operations
                    .get(invocation.operation_index)
                    .ok_or_else(broken)?;
                let input = FrameInputs {
                    ir: &self.prepared.ir,
                    operation_index: invocation.operation_index,
                    operation,
                    clauses: &self.prepared.clauses,
                    frames: &self.prepared.frames,
                    predecessor: &self.predecessor,
                    receiver: invocation.receiver,
                };
                let ordinal = if let Some(ordinal) = self.pending_frame_ordinal {
                    ordinal
                } else {
                    if !frame.advance(&input)? {
                        continue;
                    }
                    let ordinal = advance_candidate(&mut self.meter, self.ctx, &mut self.ordinal)?;
                    self.pending_frame_ordinal = Some(ordinal);
                    ordinal
                };
                let trial = frame.apply(&input)?;
                let disposition = if trial.is_some() {
                    NativeExpansionCandidateDisposition::Successor
                } else {
                    NativeExpansionCandidateDisposition::FrameRejected
                };
                let candidate = self.candidate(&invocation, ordinal, disposition, trial)?;
                self.pending_frame_ordinal = None;
                self.frame = Some((invocation, frame));
                return Ok(NativeCandidateAdvance::Candidate {
                    candidate,
                    output_bytes: required_output_bytes,
                    scratch_bytes: required_scratch_bytes,
                });
            }

            if let Some(invocation) = self.pending_frame.take() {
                let operation = self
                    .prepared
                    .ir
                    .operations
                    .get(invocation.operation_index)
                    .ok_or_else(broken)?;
                let input = FrameInputs {
                    ir: &self.prepared.ir,
                    operation_index: invocation.operation_index,
                    operation,
                    clauses: &self.prepared.clauses,
                    frames: &self.prepared.frames,
                    predecessor: &self.predecessor,
                    receiver: invocation.receiver,
                };
                self.frame = Some((
                    invocation.clone(),
                    FrameCursor::new(&input, &invocation.arguments, self.ctx)?,
                ));
                continue;
            }

            if self.operation.is_none() && !self.next_operation()? {
                self.done = true;
                return Ok(NativeCandidateAdvance::Complete);
            }
            let operation_cursor = self.operation.as_mut().ok_or_else(broken)?;
            let Some(binding) = operation_cursor.order.next(&self.prepared.receiver_order)? else {
                self.operation = None;
                continue;
            };
            let receiver_index = binding.receiver;
            let operation_index = operation_cursor.index;
            let operation = self
                .prepared
                .ir
                .operations
                .get(operation_index)
                .ok_or_else(broken)?;
            let layout = self
                .prepared
                .ir
                .layout
                .objects
                .get(receiver_index)
                .ok_or_else(broken)?;
            if !object_is_operation_receiver(self.system, &self.predecessor, layout, operation)? {
                operation_cursor.order.skip_receiver();
                continue;
            }
            let receiver = u64::try_from(receiver_index).map_err(|_| broken())?;
            let ordinal = advance_candidate(&mut self.meter, self.ctx, &mut self.ordinal)?;
            self.pending_invocation = Some(PendingInvocation {
                operation_index,
                receiver,
                digits: binding.digits,
                ordinal,
            });
        }
    }

    fn next_candidate_inner(&mut self) -> Result<Option<NativeExpansionCandidate>, RunError> {
        loop {
            if let Some((invocation, mut frame)) = self.frame.take() {
                let operation = self
                    .prepared
                    .ir
                    .operations
                    .get(invocation.operation_index)
                    .ok_or_else(broken)?;
                let input = FrameInputs {
                    ir: &self.prepared.ir,
                    operation_index: invocation.operation_index,
                    operation,
                    clauses: &self.prepared.clauses,
                    frames: &self.prepared.frames,
                    predecessor: &self.predecessor,
                    receiver: invocation.receiver,
                };
                if frame.advance(&input)? {
                    let ordinal = advance_candidate(&mut self.meter, self.ctx, &mut self.ordinal)?;
                    let trial = frame.apply(&input)?;
                    let disposition = if trial.is_some() {
                        NativeExpansionCandidateDisposition::Successor
                    } else {
                        NativeExpansionCandidateDisposition::FrameRejected
                    };
                    let candidate = self
                        .candidate(&invocation, ordinal, disposition, trial)
                        .map(Some)?;
                    self.frame = Some((invocation, frame));
                    return Ok(candidate);
                }
                continue;
            }

            if let Some(invocation) = self.pending_frame.take() {
                let operation = self
                    .prepared
                    .ir
                    .operations
                    .get(invocation.operation_index)
                    .ok_or_else(broken)?;
                let input = FrameInputs {
                    ir: &self.prepared.ir,
                    operation_index: invocation.operation_index,
                    operation,
                    clauses: &self.prepared.clauses,
                    frames: &self.prepared.frames,
                    predecessor: &self.predecessor,
                    receiver: invocation.receiver,
                };
                let frame = FrameCursor::new(&input, &invocation.arguments, self.ctx)?;
                self.frame = Some((invocation, frame));
                continue;
            }

            if self.operation.is_none() && !self.next_operation()? {
                self.done = true;
                return Ok(None);
            }
            let operation_cursor = self.operation.as_mut().ok_or_else(broken)?;
            let Some(binding) = operation_cursor.order.next(&self.prepared.receiver_order)? else {
                self.operation = None;
                continue;
            };
            let receiver_index = binding.receiver;
            let operation_index = operation_cursor.index;
            let operation = self
                .prepared
                .ir
                .operations
                .get(operation_index)
                .ok_or_else(broken)?;
            let layout = self
                .prepared
                .ir
                .layout
                .objects
                .get(receiver_index)
                .ok_or_else(broken)?;
            if !object_is_operation_receiver(self.system, &self.predecessor, layout, operation)? {
                operation_cursor.order.skip_receiver();
                continue;
            }
            let arguments = binding
                .digits
                .into_iter()
                .zip(&operation_cursor.ranks)
                .map(|(position, ranks)| ranks.encoding(position))
                .collect::<Result<Vec<_>, _>>()?;
            let receiver = u64::try_from(receiver_index).map_err(|_| broken())?;
            let ordinal = advance_candidate(&mut self.meter, self.ctx, &mut self.ordinal)?;
            let enabled = if let Some(observer) = self.phase_observer.as_deref_mut() {
                self.prepared.preconditions_hold_observed(
                    operation_index,
                    operation,
                    &self.predecessor,
                    &arguments,
                    receiver,
                    self.parent_ordinal,
                    self.global_base,
                    ordinal,
                    observer,
                    &mut self.observer_attested_operation,
                )?
            } else {
                self.prepared.preconditions_hold(
                    operation_index,
                    operation,
                    &self.predecessor,
                    &arguments,
                    receiver,
                )?
            };
            let invocation = InvocationCursor {
                operation_index,
                receiver,
                arguments,
            };
            if enabled {
                self.pending_frame = Some(InvocationCursor {
                    operation_index: invocation.operation_index,
                    receiver: invocation.receiver,
                    arguments: invocation.arguments.clone(),
                });
            }
            return self
                .candidate(
                    &invocation,
                    ordinal,
                    if enabled {
                        NativeExpansionCandidateDisposition::PreconditionAccepted
                    } else {
                        NativeExpansionCandidateDisposition::PreconditionRejected
                    },
                    None,
                )
                .map(Some);
        }
    }
}

fn action_last_slot_bound(action: &NativeFrameAction) -> u32 {
    match action {
        NativeFrameAction::WriteField { value_slot, .. } => *value_slot,
        NativeFrameAction::DeleteMatchingType { selection_slot, .. } => *selection_slot,
        NativeFrameAction::Create {
            choice_slot,
            variants,
            ..
        } => variants
            .iter()
            .flat_map(|variant| variant.fields.iter().map(|field| field.value_slot))
            .fold(*choice_slot, u32::max),
        NativeFrameAction::SetPresence { object, .. } => match object {
            NativeFrameObject::Parameter(slot) => *slot,
            _ => 0,
        },
        NativeFrameAction::SetVariant { .. } => 0,
    }
}

fn advance_candidate(
    meter: &mut fsl_eval::simulation::NativeCandidateMeter,
    ctx: &mut EvalContext<'_>,
    ordinal: &mut NativeExpansionOrdinal,
) -> Result<NativeExpansionOrdinal, RunError> {
    *ordinal = NativeExpansionOrdinal(u128::from(meter.used()));
    meter.advance(ctx)?;
    Ok(*ordinal)
}

struct TrialBinding<'a> {
    operation_index: usize,
    operation: &'a NativeOperation,
    receiver: u64,
    arguments: &'a [u128],
}

enum ParameterRanks {
    Dense { len: u128, optional_depth: u128 },
    LiveReferences(Vec<u128>),
}

impl ParameterRanks {
    fn len(&self) -> u128 {
        match self {
            Self::Dense { len, .. } => *len,
            Self::LiveReferences(ranks) => ranks.len() as u128,
        }
    }

    fn encoding(&self, position: u128) -> Result<u128, RunError> {
        match self {
            Self::Dense {
                len,
                optional_depth,
            } => {
                if position >= *len {
                    return Err(broken());
                }
                // Each optional layer contributes one None argument. The local
                // rank also reserves Null at that layer, which is never walked.
                if position < *optional_depth {
                    Ok(2 * position + 1)
                } else {
                    position.checked_add(*optional_depth).ok_or_else(broken)
                }
            }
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
) -> Result<ParameterRanks, RunError> {
    let ranks = match domain {
        NativeValueDomain::Reference { identities, .. } => {
            let encoded = identities
                .iter()
                .enumerate()
                .map(|(index, entry)| {
                    let reference = &entry.reference;
                    (
                        (
                            reference.universe(),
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
                let universe = object.identity.universe.as_ref().ok_or_else(broken)?;
                if let Some(&rank) =
                    encoded.get(&(universe, effective, object.identity.key.as_slice()))
                {
                    if seen.insert(rank) {
                        ranks.push(rank as u128);
                    }
                }
            }
            ParameterRanks::LiveReferences(ranks)
        }
        NativeValueDomain::Optional { inner, .. } => {
            match live_parameter_ranks(inner, layout, state)? {
                ParameterRanks::Dense {
                    len,
                    optional_depth,
                } => ParameterRanks::Dense {
                    len: len.checked_add(1).ok_or_else(broken)?,
                    optional_depth: optional_depth + 1,
                },
                ParameterRanks::LiveReferences(inner) => {
                    let mut ranks = vec![1];
                    for rank in inner {
                        ranks.push(rank.checked_add(2).ok_or_else(broken)?);
                    }
                    ParameterRanks::LiveReferences(ranks)
                }
            }
        }
        _ => ParameterRanks::Dense {
            len: cardinality(domain).ok_or_else(broken)?,
            optional_depth: 0,
        },
    };
    Ok(ranks)
}

/// Match the zeroes written by PackedLayout::pack for absent objects,
/// absent fields, and the unused payload after a shorter active variant.
fn canonicalize_inactive_bits(layout: &NativeStateLayout, row: &mut [u8]) -> Result<(), RunError> {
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

fn clear_bits(row: &mut [u8], mut start: usize, mut end: usize) -> Result<(), RunError> {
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

    fn next(&mut self, receivers: &[usize]) -> Result<Option<InvocationPosition>, RunError> {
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
fn receiver_order(ir: &NativeModelIr) -> Vec<usize> {
    let mut ordered = (0..ir.layout.objects.len()).collect::<Vec<_>>();
    ordered.sort_by(|left, right| {
        ir.layout.objects[*left]
            .identity
            .cmp(&ir.layout.objects[*right].identity)
    });
    ordered
}

fn invariant_order(
    ir: &NativeModelIr,
    meter: &mut dyn NativeKernelPreparationMeter,
) -> Result<Vec<(usize, usize)>, CompileError> {
    if ir.invariants.is_empty() {
        return Ok(Vec::new());
    }
    let mut ordered = Vec::new();
    for (index, object) in ir.layout.objects.iter().enumerate() {
        for (variant, _) in object.variants.iter().enumerate() {
            meter
                .visit()
                .map_err(|_| CompileError::PreparationStopped)?;
            ordered
                .try_reserve(1)
                .map_err(|_| CompileError::Allocation)?;
            ordered.push((index, variant));
        }
    }
    // Match the reference evaluator's (universe, effective type, object key)
    // order. Stable sorting preserves row order for equal references.
    ordered.sort_by(|&(left, left_variant), &(right, right_variant)| {
        let left = &ir.layout.objects[left];
        let right = &ir.layout.objects[right];
        (
            &left.identity.universe,
            &left.variants[left_variant].effective,
            &left.identity.key,
        )
            .cmp(&(
                &right.identity.universe,
                &right.variants[right_variant].effective,
                &right.identity.key,
            ))
    });
    meter_table::<(usize, usize)>(meter, ordered.capacity())?;
    Ok(ordered)
}

impl PreparedNativeModel {
    fn preconditions_hold(
        &self,
        operation_index: usize,
        operation: &NativeOperation,
        state: &[u8],
        values: &[u128],
        receiver: u64,
    ) -> Result<bool, RunError> {
        Ok(self
            .rejected_precondition(operation_index, operation, state, values, receiver, None)?
            .is_none())
    }

    fn preconditions_hold_observed(
        &self,
        operation_index: usize,
        operation: &NativeOperation,
        state: &[u8],
        values: &[u128],
        receiver: u64,
        parent: NativeParentOrdinal,
        global_base: NativeRowOrdinal,
        ordinal: NativeExpansionOrdinal,
        observer: &mut dyn NativeCandidatePhaseObserver,
        attested_operation: &mut Option<(u32, Arc<fsl_eval::simulation::NativeModelIr>)>,
    ) -> Result<bool, RunError> {
        Ok(self
            .rejected_precondition(
                operation_index,
                operation,
                state,
                values,
                receiver,
                Some((parent, global_base, ordinal, observer, attested_operation)),
            )?
            .is_none())
    }

    fn rejected_precondition(
        &self,
        operation_index: usize,
        operation: &NativeOperation,
        state: &[u8],
        values: &[u128],
        receiver: u64,
        mut observer: Option<(
            NativeParentOrdinal,
            NativeRowOrdinal,
            NativeExpansionOrdinal,
            &mut dyn NativeCandidatePhaseObserver,
            &mut Option<(u32, Arc<fsl_eval::simulation::NativeModelIr>)>,
        )>,
    ) -> Result<Option<usize>, RunError> {
        let entries = self
            .clauses
            .precondition_indices(operation_index)
            .ok_or_else(broken)?;
        if entries.is_empty() {
            return Ok(None);
        }
        for (clause_index, compiled_index) in entries.iter().enumerate() {
            let clause = operation
                .preconditions
                .get(clause_index)
                .ok_or_else(broken)?;
            let locals = bind_clause_locals(clause, Some(operation), values, &self.ir, receiver)?;
            let observed =
                if let Some((parent, global_base, ordinal, phase_observer, attested_operation)) =
                    observer.as_mut()
                {
                    observe_phase(
                        self,
                        &mut **phase_observer,
                        NativeCandidatePhase::Precondition,
                        *parent,
                        *global_base,
                        *ordinal,
                        operation_index,
                        receiver,
                        &locals,
                        state,
                        None,
                        None,
                        Some(u32::try_from(clause_index).map_err(|_| broken())?),
                        &mut **attested_operation,
                    )?
                } else {
                    None
                };
            let accepted = self
                .clauses
                .evaluate(*compiled_index, state, state, &locals, receiver)
                .map_err(compile_failure)?;
            if let Some((batch, reply)) = &observed {
                compare_phase_reply(batch, reply, accepted)?;
            }
            if !accepted {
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
    ) -> Result<bool, RunError> {
        Ok(self
            .rejected_postcondition(
                operation_index,
                operation,
                predecessor,
                post,
                values,
                receiver,
                None,
            )?
            .is_none())
    }

    fn postconditions_hold_observed(
        &self,
        operation_index: usize,
        operation: &NativeOperation,
        predecessor: &[u8],
        post: &[u8],
        values: &[u128],
        receiver: u64,
        parent: NativeParentOrdinal,
        global_base: NativeRowOrdinal,
        ordinal: NativeExpansionOrdinal,
        observer: &mut dyn NativeCandidatePhaseObserver,
        attested_operation: &mut Option<(u32, Arc<fsl_eval::simulation::NativeModelIr>)>,
    ) -> Result<bool, RunError> {
        Ok(self
            .rejected_postcondition(
                operation_index,
                operation,
                predecessor,
                post,
                values,
                receiver,
                Some((parent, global_base, ordinal, observer, attested_operation)),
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
        mut observer: Option<(
            NativeParentOrdinal,
            NativeRowOrdinal,
            NativeExpansionOrdinal,
            &mut dyn NativeCandidatePhaseObserver,
            &mut Option<(u32, Arc<fsl_eval::simulation::NativeModelIr>)>,
        )>,
    ) -> Result<Option<usize>, RunError> {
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
            let observed =
                if let Some((parent, global_base, ordinal, phase_observer, attested_operation)) =
                    observer.as_mut()
                {
                    observe_phase(
                        self,
                        &mut **phase_observer,
                        NativeCandidatePhase::Postcondition,
                        *parent,
                        *global_base,
                        *ordinal,
                        operation_index,
                        receiver,
                        &locals,
                        predecessor,
                        Some(post),
                        Some(u32::try_from(clause_index).map_err(|_| broken())?),
                        None,
                        &mut **attested_operation,
                    )?
                } else {
                    None
                };
            let accepted = self
                .clauses
                .evaluate(*compiled_index, predecessor, post, &locals, receiver)
                .map_err(compile_failure)?;
            if let Some((batch, reply)) = observed {
                compare_phase_reply(&batch, &reply, accepted)?;
            }
            if !accepted {
                return Ok(Some(clause_index));
            }
        }
        Ok(None)
    }

    fn evaluate_invariants(
        &self,
        post: &[u8],
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<NativeInvariantOutcome>, RunError> {
        let capacity = self
            .invariant_order
            .len()
            .checked_mul(self.ir.invariants.len())
            .ok_or_else(allocation_failed)?;
        let mut outcomes = Vec::new();
        outcomes
            .try_reserve_exact(capacity)
            .map_err(|_| allocation_failed())?;
        for (index, (clause, &entry)) in self
            .ir
            .invariants
            .iter()
            .zip(self.clauses.invariant_indices())
            .enumerate()
        {
            let invariant = u32::try_from(index).map_err(|_| broken())?;
            for &(object, variant) in &self.invariant_order {
                ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                let layout = &self.ir.layout.objects[object];
                let context = &clause.locus.declaration;
                let row = &layout.variants[variant];
                if &row.declaration != context && !row.conforms_to.contains(context) {
                    continue;
                }
                if read_bits(post, layout.presence_bit, 1)? == 0 {
                    continue;
                }
                let tag = read_bits(post, layout.variant_bit, usize::from(layout.variant_width))?;
                if usize::try_from(tag).map_err(|_| broken())? != variant {
                    continue;
                }
                let object = u32::try_from(object).map_err(|_| broken())?;
                let receiver = u64::from(object);
                let locals = bind_clause_locals(clause, None, &[], &self.ir, receiver)?;
                let holds = self
                    .clauses
                    .evaluate(entry, post, post, &locals, receiver)
                    .map_err(compile_failure)?;
                outcomes.push(NativeInvariantOutcome {
                    invariant,
                    object: Some(object),
                    violated: !holds,
                });
            }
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
) -> Result<Vec<u128>, RunError> {
    let max_slot = clause
        .parameters
        .iter()
        .map(|parameter| parameter.slot)
        .max()
        .unwrap_or(0);
    let local_len = usize::try_from(max_slot)
        .ok()
        .and_then(|slot| slot.checked_add(1))
        .ok_or_else(broken)?;
    let mut locals = Vec::new();
    locals
        .try_reserve_exact(local_len)
        .map_err(|_| allocation_failed())?;
    locals.resize(local_len, 0);
    for parameter in &clause.parameters {
        let value = if parameter.name.as_deref() == Some("self") {
            let fsl_eval::simulation::NativeValueDomain::Reference { identities, .. } =
                &parameter.domain
            else {
                return Err(broken());
            };
            let receiver_index = usize::try_from(receiver).map_err(|_| broken())?;
            let receiver_layout = ir.layout.objects.get(receiver_index).ok_or_else(broken)?;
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
    system: &ModelSystem<'_>,
    state: &[u8],
    object: &fsl_eval::simulation::NativeObjectLayout,
    operation: &NativeOperation,
) -> Result<bool, RunError> {
    if read_bits(state, object.presence_bit, 1)? == 0 {
        return Ok(false);
    }
    let tag = read_bits(state, object.variant_bit, usize::from(object.variant_width))? as usize;
    let effective = object
        .variants
        .get(tag)
        .and_then(|variant| variant.effective.as_ref())
        .ok_or_else(broken)?;
    Ok(system.native_operation_applies(effective, &operation.declaration))
}

pub(super) fn read_bits(bytes: &[u8], offset: usize, width: usize) -> Result<u64, RunError> {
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

#[derive(Debug)]
pub(super) enum RunError {
    Semantic(ExpansionFailure),
    Provider(NativeKernelProviderFailure),
}

fn observe_phase(
    prepared: &PreparedNativeModel,
    observer: &mut dyn NativeCandidatePhaseObserver,
    phase: NativeCandidatePhase,
    parent: NativeParentOrdinal,
    global_base: NativeRowOrdinal,
    local_ordinal: NativeExpansionOrdinal,
    operation_index: usize,
    receiver: u64,
    bound_locals: &[u128],
    predecessor: &[u8],
    candidate_state: Option<&[u8]>,
    postcondition_index: Option<u32>,
    precondition_index: Option<u32>,
    attested_operation: &mut Option<(u32, Arc<fsl_eval::simulation::NativeModelIr>)>,
) -> Result<Option<(NativePreparedCandidateBatch, NativeCandidatePhaseReply)>, RunError> {
    let operation = u32::try_from(operation_index).map_err(|_| broken())?;
    if !observer.observes(operation, phase) {
        return Ok(None);
    }
    if attested_operation.as_ref().map(|(attested, _)| *attested) != Some(operation) {
        observer
            .bind_model(&prepared.ir)
            .map_err(RunError::Provider)?;
        let binding = observer.binding(operation).ok_or(RunError::Provider(
            NativeKernelProviderFailure::MalformedOutput,
        ))?;
        if !binding.attests_operation(&prepared.ir, operation) {
            return Err(RunError::Provider(
                NativeKernelProviderFailure::MalformedOutput,
            ));
        }
        *attested_operation = Some((operation, Arc::clone(binding.model_arc())));
    }
    let binding = observer.binding(operation).ok_or(RunError::Provider(
        NativeKernelProviderFailure::MalformedOutput,
    ))?;
    if !attested_operation
        .as_ref()
        .is_some_and(|(attested, model)| {
            *attested == operation && Arc::ptr_eq(model, binding.model_arc())
        })
        || binding.operation_index() != operation
    {
        return Err(RunError::Provider(
            NativeKernelProviderFailure::MalformedOutput,
        ));
    }
    let ordinal = NativeRowOrdinal(
        global_base
            .0
            .checked_add(local_ordinal.0)
            .ok_or_else(broken)?,
    );
    let postcondition =
        postcondition_index.map(|index| NativePostconditionIdentity { operation, index });
    let precondition =
        precondition_index.map(|index| NativePreconditionIdentity { operation, index });
    let row = NativePreparedCandidateRow {
        parent,
        ordinal,
        operation,
        receiver: u32::try_from(receiver).map_err(|_| broken())?,
        parameters: Vec::<NativeCandidateValue>::new(),
        frame_values: Vec::new(),
        frame_value_identities: Vec::new(),
        bound_locals: copy_slice(bound_locals)?,
        postcondition,
        precondition,
        predecessor_state: copy_slice(predecessor)?,
        candidate_state: candidate_state.map(copy_slice).transpose()?,
    };
    let mut rows = Vec::new();
    rows.try_reserve_exact(1).map_err(|_| allocation_failed())?;
    rows.push(row);
    let batch = NativePreparedCandidateBatch::new(
        phase,
        std::num::NonZeroUsize::new(1).ok_or_else(broken)?,
        rows,
        None,
    )
    .map_err(|_| RunError::Provider(NativeKernelProviderFailure::MalformedOutput))?;
    binding
        .validate_batch(&batch)
        .map_err(|_| RunError::Provider(NativeKernelProviderFailure::MalformedOutput))?;
    let reply = observer.verify(&batch).map_err(RunError::Provider)?;
    if !observer.binding(operation).is_some_and(|current| {
        attested_operation
            .as_ref()
            .is_some_and(|(attested, model)| {
                *attested == operation
                    && current.operation_index() == operation
                    && Arc::ptr_eq(model, current.model_arc())
            })
    }) {
        return Err(RunError::Provider(
            NativeKernelProviderFailure::MalformedOutput,
        ));
    }
    batch
        .validate_reply(&reply)
        .map_err(|_| RunError::Provider(NativeKernelProviderFailure::MalformedOutput))?;
    Ok(Some((batch, reply)))
}

fn copy_slice<T: Clone>(source: &[T]) -> Result<Vec<T>, RunError> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(source.len())
        .map_err(|_| allocation_failed())?;
    copy.extend_from_slice(source);
    Ok(copy)
}

fn compare_phase_reply(
    batch: &NativePreparedCandidateBatch,
    reply: &NativeCandidatePhaseReply,
    cpu_accepted: bool,
) -> Result<(), RunError> {
    let expected = if cpu_accepted {
        NativeCandidatePhaseDisposition::Accepted
    } else {
        NativeCandidatePhaseDisposition::Rejected
    };
    if reply.outcomes.first().map(|outcome| outcome.disposition) != Some(expected)
        || batch.rows().len() != 1
    {
        return Err(RunError::Provider(
            NativeKernelProviderFailure::MalformedOutput,
        ));
    }
    Ok(())
}

impl From<ExpansionFailure> for RunError {
    fn from(failure: ExpansionFailure) -> Self {
        Self::Semantic(failure)
    }
}

impl RunError {
    fn at(self, ordinal: NativeExpansionOrdinal) -> NativeExpansionError {
        match self {
            Self::Semantic(failure) => {
                NativeExpansionError::Semantic(NativeExpansionStop { ordinal, failure })
            }
            Self::Provider(failure) => {
                NativeExpansionError::Provider(NativeExpansionProviderStop { ordinal, failure })
            }
        }
    }
}

pub(super) fn compile_failure(error: CompileError) -> RunError {
    match error {
        CompileError::Allocation => allocation_failed(),
        _ => RunError::Provider(NativeKernelProviderFailure::Backend),
    }
}

pub(super) fn allocation_failed() -> RunError {
    RunError::Provider(NativeKernelProviderFailure::Allocation)
}

pub(super) fn broken() -> RunError {
    RunError::Provider(NativeKernelProviderFailure::MalformedOutput)
}

#[cfg(test)]
mod tests {
    use super::super::verifier::NativeModelProviderError;
    use super::{
        invariant_order, live_parameter_ranks, meter_table, receiver_order, CompiledClauses,
        CompiledFrames, PreparedNativeModel, ReceiverParameterOrder,
    };
    use fsl_eval::simulation::{
        NativeInitialStates, NativeIrNodeIdentity, NativeKernelPreparationCapability,
        NativeKernelPreparationMeter, NativeKernelPreparationStopped, NativeModelIr,
        NativeObjectIdentity, NativeObjectLayout, NativeOperation, NativeSourceLocus,
        NativeStateLayout, NativeValueDomain, NativeVariantLayout,
    };
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    fn optional_parameter_ranks_reserve_distinct_null_and_none_values() {
        let domain = NativeValueDomain::Optional {
            inner: Box::new(NativeValueDomain::Boolean),
            depth: 1,
        };
        let layout = NativeStateLayout {
            objects: Vec::new(),
            references: Vec::new(),
            bit_len: 0,
        };
        let ranks = live_parameter_ranks(&domain, &layout, &[]).unwrap();
        assert_eq!(ranks.len(), 3);
        assert_eq!([0, 1, 2].map(|p| ranks.encoding(p).unwrap()), [1, 2, 3]);
        let nested = NativeValueDomain::Optional {
            inner: Box::new(domain),
            depth: 2,
        };
        let ranks = live_parameter_ranks(&nested, &layout, &[]).unwrap();
        assert_eq!(ranks.len(), 4);
        assert_eq!(
            [0, 1, 2, 3].map(|p| ranks.encoding(p).unwrap()),
            [1, 3, 4, 5]
        );
    }

    #[derive(Default)]
    struct PreparationUsage {
        visits: u64,
        retained_bytes: u64,
    }

    impl NativeKernelPreparationMeter for PreparationUsage {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            self.visits += 1;
            Ok(())
        }

        fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            self.retained_bytes += bytes;
            Ok(())
        }
    }

    struct PreparationBudget {
        visit_limit: u64,
        byte_limit: u64,
        usage: PreparationUsage,
    }

    impl NativeKernelPreparationMeter for PreparationBudget {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            if self.usage.visits >= self.visit_limit {
                return Err(NativeKernelPreparationStopped);
            }
            self.usage.visits += 1;
            Ok(())
        }

        fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            let retained_bytes = self
                .usage
                .retained_bytes
                .checked_add(bytes)
                .ok_or(NativeKernelPreparationStopped)?;
            if retained_bytes > self.byte_limit {
                return Err(NativeKernelPreparationStopped);
            }
            self.usage.retained_bytes = retained_bytes;
            Ok(())
        }
    }

    struct OwnerMeter {
        owner: NativeKernelPreparationCapability,
        visits: u64,
        retained_bytes: u64,
        cancelled: bool,
    }

    impl NativeKernelPreparationMeter for OwnerMeter {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            self.visits += 1;
            Ok(())
        }

        fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            self.retained_bytes = self
                .retained_bytes
                .checked_add(bytes)
                .ok_or(NativeKernelPreparationStopped)?;
            Ok(())
        }

        fn reuse_capability(&self) -> Option<NativeKernelPreparationCapability> {
            Some(self.owner.clone())
        }

        fn check_reuse(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            if self.cancelled {
                Err(NativeKernelPreparationStopped)
            } else {
                Ok(())
            }
        }
    }

    struct DenyingPreparationMeter;

    impl NativeKernelPreparationMeter for DenyingPreparationMeter {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            Err(NativeKernelPreparationStopped)
        }

        fn retain_code(&mut self, _bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            Err(NativeKernelPreparationStopped)
        }
    }

    struct ByteDenyingPreparationMeter;

    impl NativeKernelPreparationMeter for ByteDenyingPreparationMeter {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            Ok(())
        }

        fn retain_code(&mut self, _bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            Err(NativeKernelPreparationStopped)
        }
    }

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
        let receivers = receiver_order(&ir);
        assert_eq!(receivers, [1, 0], "canonical identity sorts key a before z");
        let mut order = ReceiverParameterOrder::new(vec![2, 2]);
        let mut actual = Vec::new();
        // Treat each pair as a bounded page boundary: the same retained
        // odometer must continue in place without rebuilding prior rows.
        for _page in 0..4 {
            for _row in 0..2 {
                let position = order
                    .next(&receivers)
                    .expect("ordered binding remains valid")
                    .expect("two rows remain in this page");
                actual.push((position.receiver, position.digits));
            }
        }
        assert!(order.next(&receivers).unwrap().is_none());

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

    #[test]
    #[trace("FR-1070-AC-7", "FR-1070-AC-16")]
    fn cpu_prepare_uses_only_compiler_budget_and_leaves_verifier_projection_lazy() {
        let receiver_variant = declaration("Cell");
        let operation_key = declaration("Cell/step");
        let make_ir = || NativeModelIr {
            layout: NativeStateLayout {
                objects: Vec::new(),
                references: Vec::new(),
                bit_len: 0,
            },
            initial: NativeInitialStates::ReferenceGenerator,
            operations: vec![NativeOperation {
                declaration: operation_key.clone(),
                operation_text: "Cell::step".to_owned(),
                receiver_variant: receiver_variant.clone(),
                parameters: Vec::new(),
                preconditions: Vec::new(),
                postconditions: Vec::new(),
                frame: Vec::new(),
                candidate_order: Vec::new(),
                locus: NativeSourceLocus {
                    declaration: operation_key.clone(),
                    node: NativeIrNodeIdentity::Declaration(operation_key.clone()),
                    artifact_id: None,
                    coordinates: None,
                },
            }],
            invariants: Vec::new(),
        };

        // Reproduce the ordinary CPU compiler work/code accounting only. The
        // exact limits below therefore stop at the first optional verifier
        // projection visit or byte reservation if prepare starts doing it.
        let baseline_ir = Arc::new(make_ir());
        let mut baseline = PreparationUsage::default();
        let _clauses = CompiledClauses::compile(&baseline_ir, &mut baseline)
            .expect("CPU clause compilation succeeds");
        let receivers = receiver_order(&baseline_ir);
        meter_table::<usize>(&mut baseline, receivers.capacity())
            .expect("CPU receiver table fits its measured budget");
        let _invariants =
            invariant_order(&baseline_ir, &mut baseline).expect("CPU invariant ordering succeeds");
        let _frames = CompiledFrames::compile(&baseline_ir, &mut baseline)
            .expect("CPU frame compilation succeeds");

        let mut exact_cpu_budget = PreparationBudget {
            visit_limit: baseline.visits,
            byte_limit: baseline.retained_bytes,
            usage: PreparationUsage::default(),
        };
        let mut prepared = PreparedNativeModel::prepare(make_ir(), &mut exact_cpu_budget)
            .expect("CPU-only prepare does not spend optional verifier budget");
        assert_eq!(exact_cpu_budget.usage.visits, baseline.visits);
        assert_eq!(
            exact_cpu_budget.usage.retained_bytes,
            baseline.retained_bytes
        );
        assert!(matches!(
            prepared
                .verifier_binding
                .get_mut()
                .expect("uncontended verifier cache"),
            super::VerifierBindingCache::Empty
        ));

        struct ReenterOnce<'a> {
            prepared: &'a PreparedNativeModel,
            entered: bool,
            busy: bool,
        }
        impl NativeKernelPreparationMeter for ReenterOnce<'_> {
            fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
                if !self.entered {
                    self.entered = true;
                    let mut nested = PreparationUsage::default();
                    self.busy = matches!(
                        self.prepared.candidate_phase_verifier(0, &mut nested),
                        Err(NativeModelProviderError::VerifierBindingBusy)
                    );
                }
                Ok(())
            }

            fn retain_code(&mut self, _bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
                Ok(())
            }
        }
        let mut reentrant = ReenterOnce {
            prepared: &prepared,
            entered: false,
            busy: false,
        };
        prepared
            .candidate_phase_verifier(0, &mut reentrant)
            .expect("outer projection completes after the reentrant request");
        assert!(reentrant.entered);
        assert!(reentrant.busy);

        let mut reuse_prepare_meter = PreparationUsage::default();
        let reuse_prepared = PreparedNativeModel::prepare(make_ir(), &mut reuse_prepare_meter)
            .expect("another CPU-only model is prepared for caller-admission controls");
        let owner = NativeKernelPreparationCapability::new();
        let mut original_owner = OwnerMeter {
            owner: owner.clone(),
            visits: 0,
            retained_bytes: 0,
            cancelled: false,
        };
        let first = reuse_prepared
            .candidate_phase_verifier(0, &mut original_owner)
            .expect("the original owner admits the first projection");
        drop(first);
        assert!(original_owner.visits > 0);
        assert!(original_owner.retained_bytes > 0);

        let mut same_owner = OwnerMeter {
            owner: owner.clone(),
            visits: 0,
            retained_bytes: 0,
            cancelled: false,
        };
        let reused = reuse_prepared
            .candidate_phase_verifier(0, &mut same_owner)
            .expect("the explicit original-owner capability reuses its charged projection");
        drop(reused);
        assert_eq!(same_owner.visits, 0);
        assert_eq!(same_owner.retained_bytes, 0);

        let mut cancelled_same_owner = OwnerMeter {
            owner: owner.clone(),
            visits: 0,
            retained_bytes: 0,
            cancelled: true,
        };
        assert!(matches!(
            reuse_prepared.candidate_phase_verifier(0, &mut cancelled_same_owner),
            Err(NativeModelProviderError::PreparationStopped)
        ));
        assert_eq!(cancelled_same_owner.visits, 0);
        assert_eq!(cancelled_same_owner.retained_bytes, 0);

        let mut distinct_owner = PreparationUsage::default();
        let revalidated = reuse_prepared
            .candidate_phase_verifier(0, &mut distinct_owner)
            .expect("a distinct caller revalidates the retained projection");
        drop(revalidated);
        assert!(distinct_owner.visits > 0);
        assert!(distinct_owner.retained_bytes > 0);

        assert!(matches!(
            reuse_prepared.candidate_phase_verifier(0, &mut DenyingPreparationMeter),
            Err(NativeModelProviderError::PreparationStopped)
        ));
        assert!(matches!(
            reuse_prepared.candidate_phase_verifier(0, &mut ByteDenyingPreparationMeter),
            Err(NativeModelProviderError::PreparationStopped)
        ));
        assert!(matches!(
            &*reuse_prepared
                .verifier_binding
                .lock()
                .expect("denial keeps the cache readable"),
            super::VerifierBindingCache::Ready { .. }
        ));
        let mut owner_after_denial = OwnerMeter {
            owner,
            visits: 0,
            retained_bytes: 0,
            cancelled: false,
        };
        let still_cached = reuse_prepared
            .candidate_phase_verifier(0, &mut owner_after_denial)
            .expect("a denied distinct caller does not poison the original owner's cache");
        drop(still_cached);
        assert_eq!(owner_after_denial.visits, 0);
        assert_eq!(owner_after_denial.retained_bytes, 0);

        struct PanicOnVisit;
        impl NativeKernelPreparationMeter for PanicOnVisit {
            fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
                panic!("meter panic control");
            }

            fn retain_code(&mut self, _bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
                Ok(())
            }
        }
        let mut panic_prepare_meter = PreparationUsage::default();
        let panic_prepared = PreparedNativeModel::prepare(make_ir(), &mut panic_prepare_meter)
            .expect("fresh CPU-only model is prepared before panic control");
        let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut panic_meter = PanicOnVisit;
            let _ = panic_prepared.candidate_phase_verifier(0, &mut panic_meter);
        }));
        assert!(panic.is_err());
        let mut retry_meter = PreparationUsage::default();
        panic_prepared
            .candidate_phase_verifier(0, &mut retry_meter)
            .expect("panic unwind resets cache state so a later request can retry");
        assert!(retry_meter.visits > 0, "the retry ran a fresh projection");
        assert!(matches!(
            &*panic_prepared
                .verifier_binding
                .lock()
                .expect("retry leaves a readable cache"),
            super::VerifierBindingCache::Ready { .. }
        ));
    }
}
