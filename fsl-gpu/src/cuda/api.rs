// SPDX-License-Identifier: AGPL-3.0-or-later
//! CUDA Driver API symbol binding for Linux x86_64.

use std::ffi::{c_char, c_void};

use libloading::Library;

use crate::{DeviceUnavailable, DriverOperation, GpuError};

pub(super) type Handle = *mut c_void;
pub(super) type DeviceId = i32;
pub(super) type DevicePtr = u64;
pub(super) type Status = i32;

pub(super) const SUCCESS: Status = 0;
pub(super) const STUB_LIBRARY: Status = 34;
pub(super) const NO_DEVICE: Status = 100;

// Device attributes from the CUDA Driver API's CUdevice_attribute.
pub(super) const MAX_GRID_X: i32 = 5;
pub(super) const CAPABILITY_MAJOR: i32 = 75;
pub(super) const CAPABILITY_MINOR: i32 = 76;

macro_rules! driver_api {
    ($($field:ident: $signature:ty = $symbol:literal,)*) => {
        pub(super) struct Api {
            _library: Library,
            $(pub(super) $field: $signature,)*
        }

        impl Api {
            pub(super) fn load() -> Result<Self, GpuError> {
                // SAFETY: loading the host's CUDA driver may initialize its
                // runtime. It is the trusted driver library for this process.
                let library = unsafe { Library::new("libcuda.so.1") }
                    .map_err(|error| DeviceUnavailable::Driver(error.to_string()))?;
                Ok(Self {
                    // SAFETY: each table entry declares the matching Driver
                    // API ABI, including its versioned argument widths.
                    $($field: unsafe { symbol(&library, $symbol) }?,)*
                    _library: library,
                })
            }
        }
    };
}

unsafe fn symbol<T: Copy>(library: &Library, name: &'static str) -> Result<T, DeviceUnavailable> {
    // SAFETY: the caller selects the C ABI type of the named CUDA export.
    // Api keeps the library loaded for the lifetime of the copied pointer.
    unsafe { library.get::<T>(name.as_bytes()) }
        .map(|symbol| *symbol)
        .map_err(|_| DeviceUnavailable::DriverSymbol(name))
}

driver_api! {
    init: unsafe extern "C" fn(u32) -> Status = "cuInit",
    device_count: unsafe extern "C" fn(*mut i32) -> Status = "cuDeviceGetCount",
    device: unsafe extern "C" fn(*mut DeviceId, i32) -> Status = "cuDeviceGet",
    device_attribute: unsafe extern "C" fn(*mut i32, i32, DeviceId) -> Status =
        "cuDeviceGetAttribute",
    create_context: unsafe extern "C" fn(*mut Handle, u32, DeviceId) -> Status =
        "cuCtxCreate_v2",
    destroy_context: unsafe extern "C" fn(Handle) -> Status = "cuCtxDestroy_v2",
    push_context: unsafe extern "C" fn(Handle) -> Status = "cuCtxPushCurrent_v2",
    pop_context: unsafe extern "C" fn(*mut Handle) -> Status = "cuCtxPopCurrent_v2",
    load_module: unsafe extern "C" fn(*mut Handle, *const c_void) -> Status = "cuModuleLoadData",
    unload_module: unsafe extern "C" fn(Handle) -> Status = "cuModuleUnload",
    find_kernel: unsafe extern "C" fn(*mut Handle, Handle, *const c_char) -> Status =
        "cuModuleGetFunction",
    allocate: unsafe extern "C" fn(*mut DevicePtr, usize) -> Status = "cuMemAlloc_v2",
    free: unsafe extern "C" fn(DevicePtr) -> Status = "cuMemFree_v2",
    upload: unsafe extern "C" fn(DevicePtr, *const c_void, usize) -> Status = "cuMemcpyHtoD_v2",
    download: unsafe extern "C" fn(*mut c_void, DevicePtr, usize) -> Status = "cuMemcpyDtoH_v2",
    launch: unsafe extern "C" fn(
        Handle, u32, u32, u32, u32, u32, u32, u32, Handle, *mut *mut c_void, *mut *mut c_void
    ) -> Status = "cuLaunchKernel",
    synchronize: unsafe extern "C" fn() -> Status = "cuCtxSynchronize",
}

pub(super) fn check(status: Status, operation: DriverOperation) -> Result<(), GpuError> {
    if status == SUCCESS {
        return Ok(());
    }
    Err(GpuError::Driver { operation, status })
}
