// SPDX-License-Identifier: AGPL-3.0-or-later

use std::ffi::CStr;

use filament_exact::Cancel;
use ix_trace_rs::implements;

use super::{GpuDevice, GpuError, InvalidLaunch, PreparedU32Kernel, U32Launch};

const NONZERO_WORDS: &CStr = c".version 7.1
.target sm_86
.address_size 64
.visible .entry nonzero_words(
    .param .u64 input,
    .param .u64 output,
    .param .u32 items,
    .param .u32 unused_parameter
) {
    .reg .pred %padding, %nonzero;
    .reg .b32 %lane, %block, %width, %index, %items, %word, %result;
    .reg .b64 %in, %out, %offset;
    mov.u32 %lane, %tid.x;
    mov.u32 %block, %ctaid.x;
    mov.u32 %width, %ntid.x;
    mad.lo.u32 %index, %block, %width, %lane;
    ld.param.u32 %items, [items];
    setp.ge.u32 %padding, %index, %items;
    @%padding ret;
    ld.param.u64 %in, [input];
    ld.param.u64 %out, [output];
    mul.wide.u32 %offset, %index, 4;
    add.u64 %in, %in, %offset;
    add.u64 %out, %out, %offset;
    ld.global.u32 %word, [%in];
    setp.ne.u32 %nonzero, %word, 0;
    selp.u32 %result, 1, 0, %nonzero;
    st.global.u32 [%out], %result;
    ret;
}";

/// A prepared word kernel that encodes each nonzero input as `1`.
pub struct PreparedNonzeroWords(PreparedU32Kernel);

impl GpuDevice {
    /// Load the fixed nonzero-word transform on this device.
    #[implements("FR-1084-AC-1", "FR-1084-AC-3")]
    #[allow(unsafe_code)]
    pub fn prepare_nonzero_words(&self, cancel: &Cancel) -> Result<PreparedNonzeroWords, GpuError> {
        // SAFETY: the fixed module follows the word ABI. The rounded grid of
        // 256-thread blocks covers at most 2^32 lanes, with padded lanes
        // returning before access. Each remaining lane reads and writes its
        // own word at the same index.
        let kernel = unsafe { self.prepare_u32_kernel(NONZERO_WORDS, c"nonzero_words", cancel) }?;
        Ok(PreparedNonzeroWords(kernel))
    }
}

impl PreparedNonzeroWords {
    /// Compare each input word with zero in one bounded dispatch.
    #[implements("FR-1084-AC-2", "FR-1084-AC-3")]
    pub fn dispatch(
        &mut self,
        input: &[u32],
        max_device_bytes: usize,
        cancel: &Cancel,
    ) -> Result<Vec<u32>, GpuError> {
        let items = u32::try_from(input.len()).map_err(|_| InvalidLaunch::SizeOverflow)?;
        self.0.dispatch(
            input,
            U32Launch {
                items,
                output_words: input.len(),
                parameter: 0,
            },
            max_device_bytes,
            cancel,
        )
    }
}
