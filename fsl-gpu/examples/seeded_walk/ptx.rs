// SPDX-License-Identifier: AGPL-3.0-or-later
//! Word-kernel emission for the standalone eight-cell ring fixture.

use std::ffi::CString;

use filament_exact::Cancel;
use fsl_gpu::{GpuDevice, GpuError, PreparedU32Kernel, U32_BLOCK_THREADS};
use ix_trace_rs::implements;

use super::{CELL_MASK, MAX_STEPS, VIOLATION_FLAG};

#[allow(unsafe_code)]
#[implements("FR-1072-AC-5")]
pub(super) fn prepare(device: &GpuDevice) -> Result<PreparedU32Kernel, GpuError> {
    let ptx = CString::new(format!(
        r#".version 7.1
.target sm_86
.address_size 64

.visible .entry seeded_walk(
    .param .u64 source,
    .param .u64 target,
    .param .u32 items,
    .param .u32 steps
)
{{
    .reg .pred %stop, %hit;
    .reg .u32 %item, %thread, %block, %items, %steps, %random, %tmp, %bit, %state, %violation;
    .reg .u64 %in, %out, %offset;

    mov.u32 %thread, %tid.x;
    mov.u32 %block, %ctaid.x;
    mad.lo.u32 %item, %block, {U32_BLOCK_THREADS}, %thread;
    ld.param.u32 %items, [items];
    setp.ge.u32 %stop, %item, %items;
    @%stop ret;

    ld.param.u64 %in, [source];
    ld.param.u64 %out, [target];
    mul.wide.u32 %offset, %item, 4;
    add.u64 %in, %in, %offset;
    add.u64 %out, %out, %offset;

    ld.param.u32 %steps, [steps];
    setp.gt.u32 %stop, %steps, {MAX_STEPS};
    @%stop bra INVALID;

    ld.global.u32 %random, [%in];
    mov.u32 %state, 0;
    mov.u32 %violation, 0;
    setp.eq.u32 %stop, %steps, 0;
    @%stop bra WRITE;

WALK:
    shl.b32 %tmp, %random, 13;
    xor.b32 %random, %random, %tmp;
    shr.u32 %tmp, %random, 17;
    xor.b32 %random, %random, %tmp;
    shl.b32 %tmp, %random, 5;
    xor.b32 %random, %random, %tmp;

    and.b32 %tmp, %random, {CELL_MASK};
    shl.b32 %tmp, %tmp, 1;
    shl.b32 %bit, 1, %tmp;
    and.b32 %tmp, %state, %bit;
    shl.b32 %tmp, %tmp, 1;
    or.b32 %tmp, %tmp, %bit;
    xor.b32 %state, %state, %tmp;

    and.b32 %tmp, %state, 3;
    setp.eq.u32 %hit, %tmp, 3;
    @%hit mov.u32 %violation, {VIOLATION_FLAG};
    sub.u32 %steps, %steps, 1;
    setp.ne.u32 %stop, %steps, 0;
    @%stop bra WALK;

WRITE:
    or.b32 %state, %state, %violation;
    st.global.u32 [%out], %state;
    ret;

INVALID:
    st.global.u32 [%out], 0xffffffff;
    ret;
}}"#
    ))
    .expect("the generated kernel has no NUL");

    // SAFETY: The kernel guards every logical index and step count before
    // reading and writes exactly one output word per admitted thread.
    unsafe { device.prepare_u32_kernel(&ptx, c"seeded_walk", &Cancel::new()) }
}
