// SPDX-License-Identifier: AGPL-3.0-or-later

use std::ffi::CStr;

use filament_exact::Cancel;

use crate::{ComputeCapability, DeviceUnavailable, GpuError, LaunchShape};

pub(crate) enum Device {}

impl Device {
    pub(crate) fn probe() -> Result<Self, GpuError> {
        Err(DeviceUnavailable::Platform.into())
    }

    pub(crate) fn capability(&self) -> ComputeCapability {
        match *self {}
    }

    // No Device can exist on an unsupported host.
    #[allow(unsafe_code)]
    pub(crate) unsafe fn prepare(&self, _: &CStr, _: &CStr) -> Result<Kernel, GpuError> {
        match *self {}
    }
}

pub(crate) enum Kernel {}

impl Kernel {
    pub(crate) fn max_grid_x(&self) -> u32 {
        match *self {}
    }

    pub(crate) fn dispatch(
        &mut self,
        _: &[u32],
        _: &mut [u32],
        _: LaunchShape,
        _: &Cancel,
    ) -> Result<(), GpuError> {
        match *self {}
    }
}
