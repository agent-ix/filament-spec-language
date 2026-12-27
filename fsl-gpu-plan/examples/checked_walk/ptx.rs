// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay at most 29 native choice ordinals per lane.

use std::ffi::CString;

use filament_exact::Cancel;
use fsl_gpu::{GpuDevice, GpuError, PreparedU32Kernel, U32_BLOCK_THREADS};

use super::{Ring, CHOICE_SHIFT, CHUNK_STEPS, HIT_STATE, STATE_MASK, VISITED};

#[allow(unsafe_code)]
pub(super) fn prepare(device: &GpuDevice, ring: &Ring) -> Result<PreparedU32Kernel, GpuError> {
    let rows = ring.packed_rows();
    let ptx = CString::new(format!(
        r#".version 7.1
.target sm_86
.address_size 64

.visible .entry checked_walk(
    .param .u64 source,
    .param .u64 target,
    .param .u32 items,
    .param .u32 steps
)
{{
    .reg .pred %stop, %hit;
    .reg .u32 %lane, %thread, %block, %items, %steps, %word, %tape,
        %choice, %shift, %state, %visited;
    .reg .u64 %in, %out, %offset;

    mov.u32 %thread, %tid.x;
    mov.u32 %block, %ctaid.x;
    mad.lo.u32 %lane, %block, {U32_BLOCK_THREADS}, %thread;
    ld.param.u32 %items, [items];
    setp.ge.u32 %stop, %lane, %items;
    @%stop ret;

    ld.param.u64 %in, [source];
    ld.param.u64 %out, [target];
    mul.wide.u32 %offset, %lane, 4;
    add.u64 %in, %in, %offset;
    add.u64 %out, %out, %offset;
    ld.param.u32 %steps, [steps];
    setp.gt.u32 %stop, %steps, {CHUNK_STEPS};
    @%stop bra INVALID;

    ld.global.u32 %word, [%in];
    and.b32 %state, %word, {STATE_MASK};
    and.b32 %visited, %word, {VISITED};
    shr.u32 %tape, %word, {CHOICE_SHIFT};
    setp.eq.u32 %stop, %steps, 0;
    @%stop bra WRITE;

WALK:
    and.b32 %choice, %tape, 1;
    shr.u32 %tape, %tape, 1;
    shl.b32 %shift, %state, 2;
    mad.lo.u32 %shift, %choice, 2, %shift;
    bfe.u32 %state, {rows}, %shift, 2;

    setp.eq.u32 %hit, %state, {HIT_STATE};
    @%hit mov.u32 %visited, {VISITED};
    sub.u32 %steps, %steps, 1;
    setp.ne.u32 %stop, %steps, 0;
    @%stop bra WALK;

WRITE:
    or.b32 %word, %state, %visited;
    st.global.u32 [%out], %word;
    ret;

INVALID:
    st.global.u32 [%out], 0xffffffff;
    ret;
}}"#
    ))
    .expect("the generated kernel has no NUL");

    // SAFETY: The kernel implements the four-argument word ABI. It
    // excludes padded lanes, checks the step ceiling before reading,
    // leaves input unchanged and writes one word per logical lane.
    unsafe { device.prepare_u32_kernel(&ptx, c"checked_walk", &Cancel::new()) }
}
