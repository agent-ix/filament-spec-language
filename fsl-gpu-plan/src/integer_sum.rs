// SPDX-License-Identifier: AGPL-3.0-or-later
//! A verified device probe of a checked direct scalar sum.

use std::ffi::{CStr, CString};
use std::mem::size_of;

use filament_exact::{
    Bounds, Cancel, CollectionType, CollectionValue, StorageBudget, StorageClass, ValueType,
};
use fsl_eval::execution::coverage::OutsideCoverage;
use fsl_eval::execution::{PrepareFailure, PrepareSteps};
use fsl_eval::value::{IntegerColumn, IntegerSubtotal};
use fsl_gpu::{GpuDevice, GpuError, PreparedU32Kernel, U32Launch, U32_BLOCK_THREADS};
use fsl_plan::{Instr, Root};
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

const ENTRY: &CStr = c"fsl_integer_sum_words";
const ROWS_PER_BLOCK: usize = U32_BLOCK_THREADS as usize / 2;
const _: () = assert!(U32_BLOCK_THREADS >= 2 && U32_BLOCK_THREADS.is_multiple_of(2));

/// A refusal or operational failure of the standalone probe.
#[derive(Debug, thiserror::Error)]
pub enum IntegerSumError {
    /// The selected function does not have the supported Plan and argument.
    #[error("the function is not a direct sum of a bounded integer collection argument")]
    Plan,
    /// Shared lowering declined the checked root.
    #[error("the checked function is outside shared coverage: {0:?}")]
    CheckedCoverage(Box<OutsideCoverage>),
    /// The separate preparation budget stopped work.
    #[error("sum preparation stopped: {0:?}")]
    Preparation(PrepareFailure),
    /// A batch is empty or its layout cannot be represented.
    #[error("the scalar batch length does not fit the device ABI")]
    BatchLength,
    /// The collection does not have the declared argument type.
    #[error("the scalar batch does not match the checked argument type")]
    InputType,
    /// This column cannot prove fixed-width equivalence to native summation.
    #[error("the scalar batch has no exact signed-word reduction proof")]
    Exactness,
    /// The independent host buffer and proof budget cannot fund this dispatch.
    #[error("sum staging needs {needed} host bytes, above the limit of {limit}")]
    HostMemoryLimit {
        /// Required host staging bytes.
        needed: u64,
        /// Configured host staging limit.
        limit: u64,
    },
    /// The required host staging allocation could not be reserved.
    #[error("unable to reserve host staging for {rows} scalar rows")]
    Staging {
        /// Number of rows requested.
        rows: usize,
    },
    /// The output was too short, too long or disagreed with a host proof.
    #[error("the device returned an invalid subtotal or padding at block {0}")]
    Output(usize),
    /// Device admission, preparation or execution failed.
    #[error(transparent)]
    Device(#[from] GpuError),
}

impl From<PrepareFailure> for IntegerSumError {
    fn from(failure: PrepareFailure) -> Self {
        Self::Preparation(failure)
    }
}

/// A direct integer sum emitted from a selected checked function.
pub struct IntegerSumKernel<'g> {
    argument: &'g CollectionType,
    domain: &'g ValueType,
    ptx: SumPtx,
}

impl<'g> IntegerSumKernel<'g> {
    /// Lower a checked function that returns `sum<T>(x in values: x)`.
    ///
    /// # Errors
    /// Returns a typed refusal if the checked signature or shared Plan is
    /// outside the probe's coverage, or if preparation is stopped.
    #[implements("FR-1077-AC-2")]
    pub fn lower_function(
        graph: &'g SourceCheckedGraph,
        function: usize,
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Self, IntegerSumError> {
        let identity = graph
            .function_identity_at(function)
            .ok_or(IntegerSumError::Plan)?;
        let callable = graph
            .checked()
            .functions()
            .callable_by_identity(&identity)
            .ok_or(IntegerSumError::Plan)?;
        let [(_, ValueType::Collection(argument))] = callable.parameters() else {
            return Err(IntegerSumError::Plan);
        };
        if argument.bound().is_none()
            || !matches!(argument.element(), ValueType::Integer | ValueType::Int(_))
        {
            return Err(IntegerSumError::Plan);
        }
        let lowered = fsl_plan::lower(
            graph,
            &[Root::Function(function)],
            fsl_plan::coverage(),
            meter,
        )?;
        let entry = lowered
            .roots
            .into_iter()
            .next()
            .ok_or(IntegerSumError::Plan)?
            .map_err(|failure| IntegerSumError::CheckedCoverage(Box::new(failure)))?;
        let first = lowered
            .plan
            .functions
            .get(entry.0)
            .and_then(|function| function.blocks.first())
            .and_then(|block| block.instrs.first());
        let Some(Instr::Kernel { op, .. }) = first else {
            return Err(IntegerSumError::Plan);
        };
        let domain = lowered
            .plan
            .direct_integer_sum(entry, *op, meter)?
            .ok_or(IntegerSumError::Plan)?;
        let ptx = emit(meter)?;
        Ok(Self {
            argument,
            domain,
            ptx,
        })
    }

    /// Load the verified sum layout on this device.
    ///
    /// # Errors
    /// Returns a device refusal, driver fault or probe cancellation.
    pub fn prepare(
        &self,
        device: &GpuDevice,
        cancel: &Cancel,
    ) -> Result<PreparedIntegerSumKernel<'g>, IntegerSumError> {
        let kernel = prepare(&self.ptx, device, cancel)?;
        Ok(PreparedIntegerSumKernel {
            argument: self.argument,
            domain: self.domain,
            kernel,
        })
    }
}

/// A prepared device probe. A completed total agrees with a native range proof.
pub struct PreparedIntegerSumKernel<'g> {
    argument: &'g CollectionType,
    domain: &'g ValueType,
    kernel: PreparedU32Kernel,
}

impl PreparedIntegerSumKernel<'_> {
    /// Check a typed scalar collection on the GPU using the probe's own bounds
    /// and cancellation token. This does not evaluate a clause or settle a stop.
    /// Host staging includes the upload, download and block subtotal proofs.
    ///
    /// # Errors
    /// Returns input, proof, staging, output, device or cancellation failures.
    #[implements("FR-1077-AC-2")]
    pub fn dispatch(
        &mut self,
        input: &CollectionValue,
        probe_bounds: &Bounds,
        max_host_bytes: u64,
        max_device_bytes: usize,
    ) -> Result<i64, IntegerSumError> {
        let cancel = probe_bounds.cancel();
        poll(cancel)?;
        if input.collection_type() != self.argument {
            return Err(IntegerSumError::InputType);
        }
        let column = IntegerColumn::scalars(input.elements());
        let storage = StorageBudget::new(StorageClass::Workspace, max_host_bytes);
        dispatch_column(
            &mut self.kernel,
            column,
            self.domain,
            probe_bounds,
            &storage,
            max_device_bytes,
        )
    }
}

#[allow(unsafe_code)]
pub(super) fn prepare(
    ptx: &SumPtx,
    device: &GpuDevice,
    cancel: &Cancel,
) -> Result<PreparedU32Kernel, GpuError> {
    // SAFETY: private callers supply only this module's emitted entry. Padded
    // lanes exit before touching storage. Active leaders read complete pairs
    // within their block, writing the first pair (or one zero for an odd tail).
    // Output begins directly after input and may be only 32-bit aligned. Each
    // store is a word and writes its own slot, with lane 1 owned by the leader.
    unsafe { device.prepare_u32_kernel(&ptx.0, ENTRY, cancel) }
}

pub(super) fn dispatch_column(
    kernel: &mut PreparedU32Kernel,
    column: IntegerColumn<'_>,
    domain: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
    max_device_bytes: usize,
) -> Result<i64, IntegerSumError> {
    let cancel = bounds.cancel();
    let (launch, bytes) = launch_shape(column.len())?;
    let needed = host_staging_bytes(column.len()).ok_or(IntegerSumError::BatchLength)?;
    let _lease = storage
        .reserve(needed)
        .map_err(|_| IntegerSumError::HostMemoryLimit {
            needed,
            limit: storage.bound(),
        })?;
    if bytes > max_device_bytes {
        return Err(GpuError::DeviceMemoryLimit {
            needed: bytes,
            limit: max_device_bytes,
        }
        .into());
    }
    let staged = Staged::new(column, domain, bounds, launch.output_words)?;
    let output = kernel.dispatch(&staged.words, launch, max_device_bytes, cancel)?;
    verify_output(&staged.proofs, &output, launch.output_words, cancel)?;
    poll(cancel)?;
    Ok(staged.total)
}

fn host_staging_bytes(rows: usize) -> Option<u64> {
    let words = rows.checked_mul(4 * size_of::<u32>())?;
    let proofs = rows
        .div_ceil(ROWS_PER_BLOCK)
        .checked_mul(size_of::<IntegerSubtotal<'_>>())?;
    u64::try_from(words.checked_add(proofs)?).ok()
}

fn launch_shape(rows: usize) -> Result<(U32Launch, usize), IntegerSumError> {
    let words = rows
        .checked_mul(2)
        .filter(|&words| words != 0)
        .ok_or(IntegerSumError::BatchLength)?;
    let items = u32::try_from(words).map_err(|_| IntegerSumError::BatchLength)?;
    let bytes = words
        .checked_mul(2 * size_of::<u32>())
        .ok_or(IntegerSumError::BatchLength)?;
    Ok((
        U32Launch {
            items,
            output_words: words,
            parameter: 0,
        },
        bytes,
    ))
}

struct Staged<'a> {
    words: Vec<u32>,
    proofs: Vec<IntegerSubtotal<'a>>,
    total: i64,
}

impl<'a> Staged<'a> {
    fn new(
        column: IntegerColumn<'a>,
        domain: &ValueType,
        bounds: &Bounds,
        words: usize,
    ) -> Result<Self, IntegerSumError> {
        let rows = column.len();
        let mut staged = Vec::new();
        let mut proofs = Vec::new();
        staged
            .try_reserve_exact(words)
            .map_err(|_| IntegerSumError::Staging { rows })?;
        proofs
            .try_reserve_exact(rows.div_ceil(ROWS_PER_BLOCK))
            .map_err(|_| IntegerSumError::Staging { rows })?;

        let mut full = column.subtotal(0..0).ok_or(IntegerSumError::Exactness)?;
        for start in (0..rows).step_by(ROWS_PER_BLOCK) {
            poll(bounds.cancel())?;
            let end = (start + ROWS_PER_BLOCK).min(rows);
            let proof = column
                .project_subtotal(start..end, |word| {
                    let [a, b, c, d, e, f, g, h] = word.to_le_bytes();
                    staged.extend([
                        u32::from_le_bytes([a, b, c, d]),
                        u32::from_le_bytes([e, f, g, h]),
                    ]);
                })
                .ok_or(IntegerSumError::Exactness)?;
            full = full.join(proof.clone()).ok_or(IntegerSumError::Exactness)?;
            proofs.push(proof);
        }
        poll(bounds.cancel())?;
        let total = column
            .exact_total(full, domain, bounds)
            .ok_or(IntegerSumError::Exactness)?;
        Ok(Self {
            words: staged,
            proofs,
            total,
        })
    }
}

fn verify_output(
    proofs: &[IntegerSubtotal<'_>],
    output: &[u32],
    words: usize,
    cancel: &Cancel,
) -> Result<(), IntegerSumError> {
    let blocks = output.chunks(U32_BLOCK_THREADS as usize);
    if output.len() != words || blocks.len() != proofs.len() {
        return Err(IntegerSumError::Output(blocks.len().min(proofs.len())));
    }
    for (index, (block, proof)) in blocks.zip(proofs).enumerate() {
        poll(cancel)?;
        let [low, high, padding @ ..] = block else {
            return Err(IntegerSumError::Output(index));
        };
        let [a, b, c, d] = low.to_le_bytes();
        let [e, f, g, h] = high.to_le_bytes();
        if !proof.matches_word(i64::from_le_bytes([a, b, c, d, e, f, g, h]))
            || padding.iter().any(|&word| word != 0)
        {
            return Err(IntegerSumError::Output(index));
        }
    }
    Ok(())
}

fn poll(cancel: &Cancel) -> Result<(), GpuError> {
    cancel
        .cause()
        .map_or(Ok(()), |cause| Err(GpuError::Cancelled(cause)))
}

pub(super) struct SumPtx(CString);

pub(super) fn emit(meter: &mut PrepareSteps<'_>) -> Result<SumPtx, IntegerSumError> {
    let entry = ENTRY.to_str().map_err(|_| IntegerSumError::Plan)?;
    let block = U32_BLOCK_THREADS;
    let source = format!(
        r#"
.version 7.1
.target sm_86
.address_size 64
.visible .entry {entry}(.param .u64 input, .param .u64 output, .param .u32 items, .param .u32 parameter) {{
    .reg .b32 %block, %lane, %items, %zero, %low, %high;
    .reg .b64 %base, %lane64, %index, %count, %end, %next, %offset, %input, %output, %address, %value, %sum;
    .reg .pred %skip;
    mov.u32 %block, %ctaid.x;
    mov.u32 %lane, %tid.x;
    ld.param.u32 %items, [items];
    cvt.u64.u32 %count, %items;
    cvt.u64.u32 %lane64, %lane;
    mul.wide.u32 %base, %block, {block};
    add.u64 %index, %base, %lane64;
    setp.ge.u64 %skip, %index, %count;
    @%skip bra INACTIVE;
    setp.eq.u32 %skip, %lane, 1;
    @%skip bra INACTIVE;
    ld.param.u64 %output, [output];
    shl.b64 %offset, %index, 2;
    add.u64 %output, %output, %offset;
    setp.ne.u32 %skip, %lane, 0;
    @%skip bra ZERO;
    add.u64 %end, %base, {block};
    min.u64 %end, %end, %count;
    add.u64 %next, %index, 1;
    setp.ge.u64 %skip, %next, %end;
    @%skip bra ZERO;
    ld.param.u64 %input, [input];
    mov.u64 %sum, 0;
PAIR:
    shl.b64 %offset, %index, 2;
    add.u64 %address, %input, %offset;
    ld.global.b64 %value, [%address];
    add.s64 %sum, %sum, %value;
    add.u64 %index, %index, 2;
    add.u64 %next, %index, 1;
    setp.lt.u64 %skip, %next, %end;
    @%skip bra PAIR;
    mov.b64 {{%low, %high}}, %sum;
    st.global.b32 [%output], %low;
    st.global.b32 [%output+4], %high;
    ret;
ZERO:
    mov.u32 %zero, 0;
    st.global.u32 [%output], %zero;
INACTIVE:
    ret;
}}
"#
    );
    meter.visit_block(u64::try_from(source.len()).map_err(|_| IntegerSumError::Plan)?)?;
    CString::new(source)
        .map(SumPtx)
        .map_err(|_| IntegerSumError::Plan)
}

#[cfg(test)]
mod tests {
    use filament_exact::{Integer, Value};
    use fsl_eval::execution::PrepareLimits;
    use fsl_foundation::setting::default_value_limits;
    use ix_trace_rs::trace;

    use super::*;

    #[trace("FR-1077-AC-2")]
    #[test]
    fn sum_probe_rejects_bad_subtotals_even_when_the_total_matches() {
        let values = std::iter::repeat_n(0_i64, ROWS_PER_BLOCK - 1)
            .chain([-4_i64, 7])
            .map(|value| Value::Integer(Integer::from(value)))
            .collect::<Vec<_>>();
        let bounds = Bounds::new(default_value_limits(), Cancel::new());
        let column = IntegerColumn::scalars(&values);
        let words = column.len() * 2;
        let staged = Staged::new(column, &ValueType::Integer, &bounds, words).unwrap();
        assert_eq!(staged.total, 3);
        assert_eq!(staged.words.len(), words);
        assert_eq!(staged.words[words - 4..], [u32::MAX - 3, u32::MAX, 7, 0]);
        let mut output = vec![0; words];
        output[0] = u32::MAX - 3;
        output[1] = u32::MAX;
        output[words - 2] = 7;
        let verify = |output: &[u32]| verify_output(&staged.proofs, output, words, bounds.cancel());
        assert!(verify(&output).is_ok());
        assert!(matches!(
            verify(&output[..words - 1]),
            Err(IntegerSumError::Output(_))
        ));
        output[2] = 1;
        assert!(matches!(verify(&output), Err(IntegerSumError::Output(0))));
        output[2] = 0;
        output[0] += 1;
        output[words - 2] -= 1;
        assert!(matches!(verify(&output), Err(IntegerSumError::Output(0))));
    }

    #[trace("FR-1077-AC-2")]
    #[test]
    fn sum_probe_declines_prefixes_that_overflow_signed_storage() {
        let bounds = Bounds::new(default_value_limits(), Cancel::new());
        let values = [i64::MAX, 1, -1].map(|value| Value::Integer(Integer::from(value)));
        assert!(matches!(
            Staged::new(
                IntegerColumn::scalars(&values),
                &ValueType::Integer,
                &bounds,
                6
            ),
            Err(IntegerSumError::Exactness)
        ));
        let values = [i64::MIN, i64::MAX].map(|value| Value::Integer(Integer::from(value)));
        let staged = Staged::new(
            IntegerColumn::scalars(&values),
            &ValueType::Integer,
            &bounds,
            4,
        )
        .unwrap();
        assert_eq!(staged.total, -1);
        assert_eq!(staged.words, [0, 1 << 31, u32::MAX, (1 << 31) - 1]);
    }

    #[trace("FR-1077-AC-2")]
    #[test]
    #[ignore = "requires a qualified CUDA device"]
    fn sum_probe_ptx_guards_unpaired_words_on_cuda() {
        let cancel = Cancel::new();
        let device = GpuDevice::probe().unwrap();
        let ptx = emit(&mut PrepareSteps::new(&PrepareLimits::default(), &cancel)).unwrap();
        let mut kernel = prepare(&ptx, &device, &cancel).unwrap();
        for items in [1, 3, U32_BLOCK_THREADS + 1] {
            let words = usize::try_from(items).unwrap();
            let mut input = vec![0; words];
            let mut expected = vec![0; words];
            if items > 1 {
                input[0] = 9;
                expected[0] = 9;
            }
            input[words - 1] = 17;
            let launch = U32Launch {
                items,
                output_words: words,
                parameter: 0,
            };
            assert_eq!(
                kernel.dispatch(&input, launch, 4096, &cancel).unwrap(),
                expected
            );
        }
    }
}
