// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emit and dispatch bounded predicates from FSL's shared plan (FR-1085).

#![deny(unsafe_op_in_unsafe_fn)]

mod admit;
mod emit;
mod integer_sum;
mod named_sum;
/// Optional GPU verification of bounded native postcondition batches.
pub mod native_candidate;
/// Compiled CPU and CUDA providers for checked sampled walks.
pub mod walk;

pub use integer_sum::{IntegerSumError, IntegerSumKernel, PreparedIntegerSumKernel};
pub use named_sum::{
    NamedSumKernel, NamedSumLimits, NamedSumReport, NamedSumStatus, PreparedNamedSum,
};
pub use native_candidate::{NativeCandidateGpuVerifier, NativeCandidateGpuVerifierError};

use std::ffi::CString;

use filament_exact::Cancel;
use fsl_eval::execution::coverage::OutsideCoverage;
use fsl_eval::execution::{PrepareFailure, PrepareSteps};
use fsl_gpu::{GpuDevice, GpuError, PreparedU32Kernel, U32Launch};
use fsl_plan::{FunctionId, Plan, Rep, Root};
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

const ENTRY: &std::ffi::CStr = c"fsl_plan_word";

/// Why a shared plan cannot be emitted by this target.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PlanRefusal {
    /// The requested function index has no selected function.
    #[error("unknown function index {0}")]
    UnknownFunction(usize),
    /// The function does not have the requested input representation and Boolean result.
    #[error("the function signature is outside the selected GPU input mode")]
    Signature,
    /// A slot requires an unsupported representation.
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
    /// A constant does not fit its slot's representation or bounds.
    #[error("constant {0} does not fit its slot")]
    Literal(i64),
    /// An operation index is outside the plan's operation table.
    #[error("invalid operation index {0}")]
    OperationIndex(usize),
    /// An ordering operand slot is not an integer register.
    #[error("slot {0} is not an integer ordering operand")]
    OperandRepresentation(usize),
    /// A comparison result, branch or return slot is not Boolean.
    #[error("slot {0} is not Boolean")]
    BooleanRepresentation(usize),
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
    /// An edge has an invalid target, wrong arity or incompatible parameter.
    #[error("invalid block argument transfer to block {0}")]
    Transfer(usize),
    /// The function contains a control-flow cycle.
    #[error("the device target requires acyclic control flow")]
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
    /// Input length cannot enter the device ABI.
    #[error("the batch length does not fit the device ABI")]
    BatchLength,
    /// A caller word is not a Boolean.
    #[error("input word {0} does not encode a Boolean")]
    Input(usize),
    /// The signed value carried by a word is outside the declared input interval.
    #[error("input word {0} is outside the signed predicate interval")]
    SignedInput(usize),
    /// The device returned the wrong number of results for the input window.
    #[error("device returned {actual} words for the {expected}-word window")]
    OutputLength {
        /// Number of rows in the input window.
        expected: usize,
        /// Number of received words.
        actual: usize,
    },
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum InputMode {
    Boolean,
    Signed,
}

#[derive(Clone, Copy)]
enum WordInput {
    Boolean,
    Signed { low: i32, high: i32 },
}

/// A validated Boolean entry emitted for the bounded CUDA word ABI.
pub struct BooleanKernel(WordKernel);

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
        WordKernel::lower_function(graph, function, InputMode::Boolean, meter).map(Self)
    }

    /// Emit one entry from an existing shared plan after validating its
    /// signature, operations and acyclic transfers.
    #[implements("FR-1085-AC-1", "FR-1085-AC-2")]
    pub fn from_plan(
        plan: &Plan<'_>,
        entry: FunctionId,
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Self, GpuPlanError> {
        WordKernel::from_plan(plan, entry, InputMode::Boolean, meter).map(Self)
    }

    /// Load this validated entry on the caller's admitted CUDA device.
    pub fn prepare(
        &self,
        device: &GpuDevice,
        cancel: &Cancel,
    ) -> Result<PreparedBooleanKernel, GpuPlanError> {
        self.0.prepare(device, cancel).map(PreparedBooleanKernel)
    }
}

/// Loaded and ready to dispatch Boolean words within the caller's ceiling.
pub struct PreparedBooleanKernel(PreparedWordKernel);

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
        self.0.dispatch(input, max_device_bytes, cancel)
    }
}

/// A validated signed integer predicate emitted for the bounded CUDA word ABI.
pub struct SignedKernel(WordKernel);

impl SignedKernel {
    /// Lower the checked graph's named function at `function` through the shared plan.
    #[implements("FR-1085-AC-3")]
    pub fn lower_function(
        graph: &SourceCheckedGraph,
        function: usize,
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Self, GpuPlanError> {
        WordKernel::lower_function(graph, function, InputMode::Signed, meter).map(Self)
    }

    /// Emit an existing shared Plan entry after validating its signed predicate subset.
    #[implements("FR-1085-AC-3")]
    pub fn from_plan(
        plan: &Plan<'_>,
        entry: FunctionId,
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Self, GpuPlanError> {
        WordKernel::from_plan(plan, entry, InputMode::Signed, meter).map(Self)
    }

    /// Load this predicate on the caller's admitted CUDA device.
    pub fn prepare(
        &self,
        device: &GpuDevice,
        cancel: &Cancel,
    ) -> Result<PreparedSignedKernel, GpuPlanError> {
        self.0.prepare(device, cancel).map(PreparedSignedKernel)
    }
}

/// A loaded signed predicate. Keep preparation and dispatch on the device's owning thread.
pub struct PreparedSignedKernel(PreparedWordKernel);

impl PreparedSignedKernel {
    /// Dispatch one batch of signed i32 bit patterns in the checked input interval.
    /// Returns one Boolean word per input in order, after validating the entire result.
    #[implements("FR-1085-AC-3")]
    pub fn dispatch(
        &mut self,
        input: &[u32],
        max_device_bytes: usize,
        cancel: &Cancel,
    ) -> Result<Vec<u32>, GpuPlanError> {
        self.0.dispatch(input, max_device_bytes, cancel)
    }
}

struct WordKernel {
    ptx: CString,
    input: WordInput,
}

impl WordKernel {
    fn lower_function(
        graph: &SourceCheckedGraph,
        function: usize,
        mode: InputMode,
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Self, GpuPlanError> {
        if graph.function_identity_at(function).is_none() {
            return Err(PlanRefusal::UnknownFunction(function).into());
        }
        let roots = [Root::Function(function)];
        let coverage = fsl_plan::coverage();
        let lowered = match mode {
            InputMode::Boolean => fsl_plan::lower(graph, &roots, coverage, meter),
            InputMode::Signed => {
                fsl_plan::lower_with_signed_order_literals(graph, &roots, coverage, meter)
            }
        }?;
        let result = lowered
            .roots
            .into_iter()
            .next()
            .ok_or(PlanRefusal::UnknownFunction(function))?;
        let entry = result.map_err(|outside| GpuPlanError::CheckedCoverage(Box::new(outside)))?;
        Self::from_plan(&lowered.plan, entry, mode, meter)
    }

    fn from_plan(
        plan: &Plan<'_>,
        entry: FunctionId,
        mode: InputMode,
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Self, GpuPlanError> {
        let function = plan
            .functions
            .get(entry.0)
            .ok_or(PlanRefusal::UnknownFunction(entry.0))?;
        let (parameter, input) = admit::function(plan, function, mode, meter)?;
        let ptx = emit::function(plan, function, parameter, input, meter)?;
        Ok(Self { ptx, input })
    }

    #[allow(unsafe_code)]
    fn prepare(
        &self,
        device: &GpuDevice,
        cancel: &Cancel,
    ) -> Result<PreparedWordKernel, GpuPlanError> {
        // SAFETY: only the validated emitter constructs this PTX. The guarded
        // index addresses one input and one output word per item. Every path
        // of the admitted acyclic body writes that item's output before return.
        let kernel = unsafe { device.prepare_u32_kernel(&self.ptx, ENTRY, cancel) }?;
        Ok(PreparedWordKernel {
            kernel,
            input: self.input,
        })
    }
}

struct PreparedWordKernel {
    kernel: PreparedU32Kernel,
    input: WordInput,
}

impl PreparedWordKernel {
    fn dispatch(
        &mut self,
        input: &[u32],
        max_device_bytes: usize,
        cancel: &Cancel,
    ) -> Result<Vec<u32>, GpuPlanError> {
        if let Some(cause) = cancel.cause() {
            return Err(GpuError::Cancelled(cause).into());
        }
        let items = u32::try_from(input.len()).map_err(|_| GpuPlanError::BatchLength)?;
        match self.input {
            WordInput::Boolean => {
                if let Some(index) = input.iter().position(|word| *word > 1) {
                    return Err(GpuPlanError::Input(index));
                }
            }
            WordInput::Signed { low, high } => {
                if let Some(index) = input.iter().position(|word| {
                    !(low..=high).contains(&i32::from_ne_bytes(word.to_ne_bytes()))
                }) {
                    return Err(GpuPlanError::SignedInput(index));
                }
            }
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
        let output = validate_output(input.len(), output)?;
        if let Some(cause) = cancel.cause() {
            return Err(GpuError::Cancelled(cause).into());
        }
        Ok(output)
    }
}

fn validate_output(expected: usize, output: Vec<u32>) -> Result<Vec<u32>, GpuPlanError> {
    if output.len() != expected {
        return Err(GpuPlanError::OutputLength {
            expected,
            actual: output.len(),
        });
    }
    if let Some(index) = output.iter().position(|word| *word > 1) {
        return Err(GpuPlanError::Output(index));
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::{validate_output, GpuPlanError};

    #[test]
    #[trace("FR-1085-AC-3")]
    fn result_admission_rejects_short_long_and_non_boolean_windows() {
        for output in [vec![0, 1], vec![0, 1, 0, 1]] {
            let words = output.len();
            assert!(matches!(
                validate_output(3, output),
                Err(GpuPlanError::OutputLength { expected: 3, actual }) if actual == words
            ));
        }
        assert!(matches!(
            validate_output(3, vec![0, 1, 2]),
            Err(GpuPlanError::Output(2))
        ));
        assert_eq!(validate_output(3, vec![0, 1, 0]).unwrap(), [0, 1, 0]);
    }
}
