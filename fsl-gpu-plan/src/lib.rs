// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emit and dispatch bounded Boolean functions from FSL's shared plan (FR-1085).

#![deny(unsafe_op_in_unsafe_fn)]

mod admit;
mod emit;
mod integer_sum;
mod named_sum;
/// Compiled CPU and CUDA providers for checked sampled walks.
pub mod walk;

pub use integer_sum::{IntegerSumError, IntegerSumKernel, PreparedIntegerSumKernel};
pub use named_sum::{
    NamedSumKernel, NamedSumLimits, NamedSumReport, NamedSumStatus, PreparedNamedSum,
};

use std::ffi::CString;

use filament_exact::Cancel;
use fsl_eval::execution::coverage::OutsideCoverage;
use fsl_eval::execution::{PrepareFailure, PrepareSteps};
use fsl_gpu::{GpuDevice, GpuError, PreparedU32Kernel, U32Launch};
use fsl_plan::{FunctionId, Plan, Rep, Root};
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

const ENTRY: &std::ffi::CStr = c"fsl_boolean_word";

/// Why a shared plan cannot be emitted by this target.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PlanRefusal {
    /// The requested function index has no selected function.
    #[error("unknown function index {0}")]
    UnknownFunction(usize),
    /// The function does not accept and return one Boolean word.
    #[error("the function must accept and return a Boolean")]
    Signature,
    /// A slot requires a non-Boolean representation.
    #[error("slot {slot} uses unsupported representation {representation:?}")]
    SlotRepresentation {
        /// Slot with the unsupported representation.
        slot: usize,
        /// Representation of that slot in the shared plan.
        representation: Rep,
    },
    /// A slot index is outside the function's slot table.
    #[error("invalid slot index {0}")]
    SlotIndex(usize),
    /// A constant is not 0 or 1.
    #[error("constant {0} does not encode a Boolean")]
    Literal(i64),
    /// The body contains an instruction outside device coverage.
    #[error("block {block} uses unsupported instruction {instruction}")]
    Instruction {
        /// Containing block.
        block: usize,
        /// The unsupported instruction kind.
        instruction: &'static str,
    },
    /// There is no entry block or it takes block arguments.
    #[error("the function needs an entry block with no block arguments")]
    Entry,
    /// An edge has an invalid target or does not bind its parameters once.
    #[error("invalid block argument transfer to block {0}")]
    Transfer(usize),
    /// The function contains a control-flow cycle.
    #[error("the Boolean device target requires acyclic control flow")]
    Cycle,
    /// A value would be read before its slot is assigned.
    #[error("slot {0} may be read before assignment")]
    UndefinedSlot(usize),
    /// An emitted symbol or source byte count is outside the target limits.
    #[error("the emitted module cannot be represented by the CUDA word ABI")]
    Module,
}

/// Why a checked function did not complete a GPU batch.
#[derive(Debug, thiserror::Error)]
pub enum GpuPlanError {
    /// The shared lowerer identified an unsupported checked construct.
    #[error("the checked function is outside shared coverage: {0:?}")]
    CheckedCoverage(Box<OutsideCoverage>),
    /// The shared preparation budget was stopped.
    #[error("plan preparation stopped: {0:?}")]
    Preparation(PrepareFailure),
    /// The lowered plan is outside the device target.
    #[error(transparent)]
    Refused(#[from] PlanRefusal),
    /// Input or output length cannot enter the device ABI.
    #[error("the Boolean batch length does not fit the device ABI")]
    BatchLength,
    /// A caller word is not a Boolean.
    #[error("input word {0} does not encode a Boolean")]
    Input(usize),
    /// The device failed to publish a Boolean result.
    #[error("output word {0} does not encode a Boolean")]
    Output(usize),
    /// Device admission or execution failed.
    #[error(transparent)]
    Device(#[from] GpuError),
}

impl From<PrepareFailure> for GpuPlanError {
    fn from(failure: PrepareFailure) -> Self {
        Self::Preparation(failure)
    }
}

/// A validated Boolean entry emitted for the bounded CUDA word ABI.
pub struct BooleanKernel {
    ptx: CString,
}

impl BooleanKernel {
    /// Lower a selected named function or predicate through the shared plan.
    ///
    /// `function` is its index in the checked source function table. The
    /// caller owns device capability admission and the native fallback.
    #[implements("FR-1085-AC-1", "FR-1085-AC-2")]
    pub fn lower_function(
        graph: &SourceCheckedGraph,
        function: usize,
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Self, GpuPlanError> {
        if graph.function_identity_at(function).is_none() {
            return Err(PlanRefusal::UnknownFunction(function).into());
        }
        let lowered = fsl_plan::lower(
            graph,
            &[Root::Function(function)],
            fsl_plan::coverage(),
            meter,
        )?;
        let mut results = lowered.roots.into_iter();
        let result = results
            .next()
            .ok_or(PlanRefusal::UnknownFunction(function))?;
        let entry = result.map_err(|outside| GpuPlanError::CheckedCoverage(Box::new(outside)))?;
        Self::from_plan(&lowered.plan, entry, meter)
    }

    /// Emit one entry from an existing shared plan after validating its
    /// signature, operations and acyclic transfers.
    #[implements("FR-1085-AC-1", "FR-1085-AC-2")]
    pub fn from_plan(
        plan: &Plan<'_>,
        entry: FunctionId,
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Self, GpuPlanError> {
        let function = plan
            .functions
            .get(entry.0)
            .ok_or(PlanRefusal::UnknownFunction(entry.0))?;
        let parameter = admit::function(function, meter)?;
        let ptx = emit::function(function, parameter, meter)?;
        Ok(Self { ptx })
    }

    /// Load this validated entry on the caller's admitted CUDA device.
    #[allow(unsafe_code)]
    pub fn prepare(
        &self,
        device: &GpuDevice,
        cancel: &Cancel,
    ) -> Result<PreparedBooleanKernel, GpuPlanError> {
        // SAFETY: only this module constructs the PTX. The guarded index
        // addresses one input and one output word per item. All paths in the
        // admitted body end at a return that writes that item's output.
        let kernel = unsafe { device.prepare_u32_kernel(&self.ptx, ENTRY, cancel) }?;
        Ok(PreparedBooleanKernel { kernel })
    }
}

/// Loaded and ready to dispatch Boolean words within the caller's ceiling.
pub struct PreparedBooleanKernel {
    kernel: PreparedU32Kernel,
}

impl PreparedBooleanKernel {
    /// Run one batch of Boolean words (0 or 1) and return its completed results
    /// in input order. This standalone route produces no exploration verdict.
    #[implements("FR-1085-AC-1")]
    pub fn dispatch(
        &mut self,
        input: &[u32],
        max_device_bytes: usize,
        cancel: &Cancel,
    ) -> Result<Vec<u32>, GpuPlanError> {
        if let Some(cause) = cancel.cause() {
            return Err(GpuError::Cancelled(cause).into());
        }
        let items = u32::try_from(input.len()).map_err(|_| GpuPlanError::BatchLength)?;
        if let Some(index) = input.iter().position(|word| *word > 1) {
            return Err(GpuPlanError::Input(index));
        }
        let output = self.kernel.dispatch(
            input,
            U32Launch {
                items,
                output_words: input.len(),
                parameter: 0,
            },
            max_device_bytes,
            cancel,
        )?;
        if let Some(index) = output.iter().position(|word| *word > 1) {
            return Err(GpuPlanError::Output(index));
        }
        if let Some(cause) = cancel.cause() {
            return Err(GpuError::Cancelled(cause).into());
        }
        Ok(output)
    }
}
