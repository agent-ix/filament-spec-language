// SPDX-License-Identifier: AGPL-3.0-or-later
//! Packed sampled-walk providers for FSL's in-process execution seam.

use std::convert::Infallible;
use std::ffi::CString;

use filament_exact::Cancel;
use fsl_eval::execution::walk::{SampledWalkBackend, WalkChunk, WALK_RANK_BITS, WALK_WORD_STEPS};
use fsl_gpu::{
    GpuDevice, GpuError, InvalidLaunch, PreparedU32Kernel, U32Launch, U32_BLOCK_THREADS,
};
use rayon::prelude::*;
use rayon::ThreadPool;

/// The compiled multicore baseline for admitted walk batches.
pub struct ParallelWalk<'a> {
    pool: &'a ThreadPool,
}

impl<'a> ParallelWalk<'a> {
    /// Use the caller's already provisioned CPU workers.
    pub fn new(pool: &'a ThreadPool) -> Self {
        Self { pool }
    }
}

impl SampledWalkBackend for ParallelWalk<'_> {
    type Error = Infallible;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, Infallible> {
        if cancel.poll() {
            return Ok(None);
        }
        let input = chunk.input();
        let mut paths = Vec::new();
        if paths.try_reserve_exact(input.len()).is_err() || paths.capacity() != input.len() {
            return Ok(None);
        }
        paths.resize(input.len(), 0);
        self.pool.install(|| {
            paths
                .par_iter_mut()
                .zip(input.par_iter())
                .for_each(|(path, &word)| *path = chunk.cpu_word(word));
        });
        Ok((!cancel.poll()).then_some(paths))
    }
}

/// An explicitly supplied CUDA walk provider. It opens CUDA on first use and
/// retains its kernel and workspace for later dispatches of the same table.
pub struct CudaWalk {
    max_device_bytes: usize,
    prepared: Option<(u32, PreparedU32Kernel)>,
}

impl CudaWalk {
    /// Set the maximum combined bytes in the device input and output buffers.
    pub fn new(max_device_bytes: usize) -> Self {
        Self {
            max_device_bytes,
            prepared: None,
        }
    }

    fn dispatch(&mut self, chunk: WalkChunk<'_>, cancel: &Cancel) -> Result<Vec<u32>, GpuError> {
        let items = u32::try_from(chunk.input().len()).map_err(|_| InvalidLaunch::SizeOverflow)?;
        let launch = U32Launch {
            items,
            output_words: chunk.input().len(),
            parameter: chunk.steps(),
        };
        launch.check_device_bytes(chunk.input().len(), self.max_device_bytes)?;
        let rows = chunk.packed_rows();
        if self
            .prepared
            .as_ref()
            .is_none_or(|(table, _)| *table != rows)
        {
            self.prepared = None;
            self.prepared = Some((rows, prepare(&GpuDevice::probe()?, rows, cancel)?));
        }
        let (_, kernel) = self
            .prepared
            .as_mut()
            .expect("the requested table is prepared");
        kernel.dispatch(chunk.input(), launch, self.max_device_bytes, cancel)
    }
}

impl SampledWalkBackend for CudaWalk {
    type Error = GpuError;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, GpuError> {
        if cancel.poll() {
            return Ok(None);
        }
        match self.dispatch(chunk, cancel) {
            Ok(words) => Ok(Some(words)),
            Err(
                GpuError::Unavailable(_)
                | GpuError::DeviceMemoryLimit { .. }
                | GpuError::Cancelled(_),
            ) => Ok(None),
            Err(error) => Err(error),
        }
    }
}

#[allow(unsafe_code)]
fn prepare(device: &GpuDevice, rows: u32, cancel: &Cancel) -> Result<PreparedU32Kernel, GpuError> {
    let rank_mask = (1 << WALK_RANK_BITS) - 1;
    let ptx = CString::new(format!(
        r#".version 7.1
.target sm_86
.address_size 64

.visible .entry sampled_walk(
    .param .u64 source,
    .param .u64 target,
    .param .u32 items,
    .param .u32 steps
)
{{
    .reg .pred %outside, %done;
    .reg .u32 %lane, %thread, %block, %items, %steps, %remaining;
    .reg .u32 %word, %rank, %choices, %choice, %offset, %path, %shift, %bits;
    .reg .u64 %in, %out, %bytes;

    mov.u32 %thread, %tid.x;
    mov.u32 %block, %ctaid.x;
    mad.lo.u32 %lane, %block, {U32_BLOCK_THREADS}, %thread;
    ld.param.u32 %items, [items];
    setp.ge.u32 %outside, %lane, %items;
    @%outside ret;

    ld.param.u64 %out, [target];
    mul.wide.u32 %bytes, %lane, 4;
    add.u64 %out, %out, %bytes;
    mov.u32 %path, 0;
    ld.param.u32 %steps, [steps];
    setp.gt.u32 %outside, %steps, {WALK_WORD_STEPS};
    @%outside bra WRITE;
    setp.eq.u32 %done, %steps, 0;
    @%done bra WRITE;

    ld.param.u64 %in, [source];
    add.u64 %in, %in, %bytes;
    ld.global.u32 %word, [%in];
    and.b32 %rank, %word, {rank_mask};
    shr.u32 %choices, %word, {WALK_RANK_BITS};
    mov.u32 %shift, 0;
    mov.u32 %remaining, %steps;

WALK:
    and.b32 %choice, %choices, 1;
    shr.u32 %choices, %choices, 1;
    mad.lo.u32 %offset, %rank, 2, %choice;
    mul.lo.u32 %offset, %offset, {WALK_RANK_BITS};
    bfe.u32 %rank, {rows}, %offset, {WALK_RANK_BITS};
    shl.b32 %bits, %rank, %shift;
    or.b32 %path, %path, %bits;
    add.u32 %shift, %shift, {WALK_RANK_BITS};
    sub.u32 %remaining, %remaining, 1;
    setp.ne.u32 %done, %remaining, 0;
    @%done bra WALK;

WRITE:
    st.global.u32 [%out], %path;
    ret;
}}"#
    ))
    .expect("the generated walk kernel has no NUL");

    // SAFETY: The kernel implements one input and one output word per lane.
    // Padded lanes return before accessing either buffer. The step argument is
    // bounded before reading, and every active lane writes exactly once.
    unsafe { device.prepare_u32_kernel(&ptx, c"sampled_walk", cancel) }
}
