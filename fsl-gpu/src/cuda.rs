// SPDX-License-Identifier: AGPL-3.0-or-later

mod api;

use std::cell::Cell;
use std::ffi::CStr;
use std::ptr::null_mut;
use std::rc::Rc;

use filament_exact::Cancel;

use self::api::{
    check, Api, DeviceId, DevicePtr, Handle, CAPABILITY_MAJOR, CAPABILITY_MINOR, MAX_GRID_X,
    NO_DEVICE,
};
use crate::{
    poll, ComputeCapability, DeviceUnavailable, DriverOperation, GpuError, InvalidLaunch,
    LaunchShape, U32_BLOCK_THREADS,
};

const AMPERE: ComputeCapability = ComputeCapability { major: 8, minor: 6 };
const BLOCKING_SYNC: u32 = 4;

pub(crate) struct Device {
    context: Rc<Context>,
    capability: ComputeCapability,
    max_grid_x: u32,
}

impl Device {
    pub(crate) fn probe() -> Result<Self, GpuError> {
        let api = Api::load()?;
        // SAFETY: cuInit accepts reserved flags set to zero.
        let status = unsafe { (api.init)(0) };
        if status == NO_DEVICE {
            return Err(DeviceUnavailable::NoDevice.into());
        }
        check(status, DriverOperation::Initialize)?;
        let mut count = 0;
        // SAFETY: count is valid output storage and the driver is initialized.
        check(
            unsafe { (api.device_count)(&mut count) },
            DriverOperation::DeviceCount,
        )?;
        let mut first = None;
        for ordinal in 0..count {
            let mut device = 0;
            // SAFETY: ordinal was admitted by the driver count and device is
            // valid storage for the returned CUdevice.
            check(
                unsafe { (api.device)(&mut device, ordinal) },
                DriverOperation::Device,
            )?;
            let capability = ComputeCapability {
                major: attribute(&api, device, CAPABILITY_MAJOR)?,
                minor: attribute(&api, device, CAPABILITY_MINOR)?,
            };
            first.get_or_insert(capability);
            if capability == AMPERE {
                let max_grid_x = u32::try_from(attribute(&api, device, MAX_GRID_X)?)
                    .map_err(|_| InvalidLaunch::GridLimit)?;
                return Ok(Self {
                    context: Rc::new(Context::create(api, device)?),
                    capability,
                    max_grid_x,
                });
            }
        }
        Err(first
            .map_or(DeviceUnavailable::NoDevice, DeviceUnavailable::Capability)
            .into())
    }

    pub(crate) fn capability(&self) -> ComputeCapability {
        self.capability
    }

    pub(crate) unsafe fn prepare(&self, ptx: &CStr, entry: &CStr) -> Result<Kernel, GpuError> {
        self.context.with_current(|| {
            let mut handle = null_mut();
            // SAFETY: the caller provides trusted, NUL-terminated PTX, the
            // owned context is current, and handle is valid output storage.
            check(
                unsafe { (self.context.api.load_module)(&mut handle, ptx.as_ptr().cast()) },
                DriverOperation::LoadModule,
            )?;
            let module = Module {
                context: Rc::clone(&self.context),
                handle,
            };
            let mut function = null_mut();
            // SAFETY: module is loaded in the current context, entry is a
            // live C string, and function can hold the returned handle.
            check(
                unsafe {
                    (self.context.api.find_kernel)(&mut function, module.handle, entry.as_ptr())
                },
                DriverOperation::FindKernel,
            )?;
            Ok(Kernel {
                module,
                function,
                allocation: None,
                max_grid_x: self.max_grid_x,
            })
        })
    }
}

fn attribute(api: &Api, device: DeviceId, attribute: i32) -> Result<i32, GpuError> {
    let mut value = 0;
    // SAFETY: device was obtained from this API, attribute is a named CUDA
    // device attribute, and value is valid output storage.
    check(
        unsafe { (api.device_attribute)(&mut value, attribute, device) },
        DriverOperation::DeviceAttribute,
    )?;
    Ok(value)
}

struct Context {
    api: Api,
    handle: Cell<Option<Handle>>,
}

impl Context {
    fn create(api: Api, device: DeviceId) -> Result<Self, GpuError> {
        let mut handle = null_mut();
        // SAFETY: device is a driver-supplied handle, the blocking flag is a
        // documented scheduling flag, and handle is valid output storage.
        check(
            unsafe { (api.create_context)(&mut handle, BLOCKING_SYNC, device) },
            DriverOperation::CreateContext,
        )?;
        let context = Self {
            api,
            handle: Cell::new(Some(handle)),
        };
        // cuCtxCreate_v2 makes the new context current. Keep no context on
        // the thread between backend calls.
        Current::new(&context.api).close()?;
        Ok(context)
    }

    fn with_current<T>(
        &self,
        operation: impl FnOnce() -> Result<T, GpuError>,
    ) -> Result<T, GpuError> {
        let handle = self.handle.get().ok_or(GpuError::RetiredDevice)?;
        // SAFETY: handle is the live context owned by self. Rc confines its
        // lifecycle to this thread.
        check(
            unsafe { (self.api.push_context)(handle) },
            DriverOperation::PushContext,
        )?;
        let current = Current::new(&self.api);
        let result = operation();
        let restored = current.close();
        if restored.is_err() {
            self.retire();
        }
        result.and_then(|value| restored.map(|()| value))
    }

    fn retire(&self) {
        if let Some(handle) = self.handle.take() {
            // SAFETY: handle was removed from the sole owner, so no later
            // safe operation or destructor can use or destroy it again.
            // Destroy also releases any context resources not already freed.
            unsafe { (self.api.destroy_context)(handle) };
        }
    }
}

impl Drop for Context {
    fn drop(&mut self) {
        self.retire();
    }
}

struct Current<'a> {
    api: &'a Api,
    active: bool,
}

impl<'a> Current<'a> {
    fn new(api: &'a Api) -> Self {
        Self { api, active: true }
    }

    fn close(mut self) -> Result<(), GpuError> {
        self.pop()
    }

    fn pop(&mut self) -> Result<(), GpuError> {
        if !self.active {
            return Ok(());
        }
        self.active = false;
        let mut handle = null_mut();
        // SAFETY: the paired CUDA create/push made a context current on
        // this thread and handle is live storage for the popped context.
        check(
            unsafe { (self.api.pop_context)(&mut handle) },
            DriverOperation::PopContext,
        )
    }
}

impl Drop for Current<'_> {
    fn drop(&mut self) {
        let _ = self.pop();
    }
}

struct Module {
    context: Rc<Context>,
    handle: Handle,
}

impl Drop for Module {
    fn drop(&mut self) {
        let result = self.context.with_current(|| {
            // SAFETY: this is the module's sole owner, dropping in the
            // module's live current context after synchronous dispatch.
            check(
                unsafe { (self.context.api.unload_module)(self.handle) },
                DriverOperation::UnloadModule,
            )
        });
        if matches!(result, Err(GpuError::Driver { .. })) {
            self.context.retire();
        }
    }
}

struct Allocation {
    address: DevicePtr,
    bytes: usize,
}

pub(crate) struct Kernel {
    module: Module,
    function: Handle,
    allocation: Option<Allocation>,
    max_grid_x: u32,
}

impl Kernel {
    pub(crate) fn max_grid_x(&self) -> u32 {
        self.max_grid_x
    }

    #[cfg(test)]
    pub(crate) fn retained_bytes(&self) -> usize {
        self.allocation
            .as_ref()
            .map_or(0, |allocation| allocation.bytes)
    }

    pub(crate) fn dispatch(
        &mut self,
        input: &[u32],
        output: &mut [u32],
        shape: LaunchShape,
        cancel: &Cancel,
    ) -> Result<(), GpuError> {
        let context = Rc::clone(&self.module.context);
        let result = context.with_current(|| {
            poll(cancel)?;
            let address = self.reserve(&context.api, shape)?;
            poll(cancel)?;
            let output_address = address
                .checked_add(
                    u64::try_from(shape.input_bytes).map_err(|_| InvalidLaunch::SizeOverflow)?,
                )
                .ok_or(InvalidLaunch::SizeOverflow)?;
            upload(&context.api, address, input, shape.input_bytes)?;
            if let Err(cancelled) = poll(cancel) {
                // Synchronize a submitted transfer before this buffer can
                // be reused, even when the kernel was not submitted.
                synchronize(&context.api)?;
                return Err(cancelled);
            }
            launch(&context.api, self.function, address, output_address, shape)?;
            synchronize(&context.api)?;
            poll(cancel)?;
            download(&context.api, output_address, output, shape.output_bytes)
        });
        if matches!(result, Err(GpuError::Driver { .. })) {
            context.retire();
        }
        result
    }

    fn reserve(&mut self, api: &Api, shape: LaunchShape) -> Result<DevicePtr, GpuError> {
        if let Some(allocation) = &self.allocation {
            if (shape.total_bytes..=shape.ceiling).contains(&allocation.bytes) {
                return Ok(allocation.address);
            }
        }
        self.release(api)?;
        let mut address = 0;
        // SAFETY: this kernel's context is current. shape checked the byte
        // count and address has room for a CUDA device pointer.
        check(
            unsafe { (api.allocate)(&mut address, shape.total_bytes) },
            DriverOperation::Allocate,
        )?;
        self.allocation = Some(Allocation {
            address,
            bytes: shape.total_bytes,
        });
        Ok(address)
    }

    fn release(&mut self, api: &Api) -> Result<(), GpuError> {
        if let Some(allocation) = self.allocation.take() {
            // SAFETY: the allocation was created in the current context, is
            // taken from its sole owner, and no successful dispatch is still
            // using it.
            check(
                unsafe { (api.free)(allocation.address) },
                DriverOperation::Free,
            )?;
        }
        Ok(())
    }
}

impl Drop for Kernel {
    fn drop(&mut self) {
        if self.allocation.is_some() {
            let context = Rc::clone(&self.module.context);
            let result = context.with_current(|| self.release(&context.api));
            if matches!(result, Err(GpuError::Driver { .. })) {
                context.retire();
            }
        }
    }
}

fn upload(api: &Api, address: DevicePtr, input: &[u32], bytes: usize) -> Result<(), GpuError> {
    // SAFETY: address is the beginning of the current context's device
    // buffer, bytes is the input slice size, and the buffer contains at
    // least that region. The slice remains live for the synchronous API.
    check(
        unsafe { (api.upload)(address, input.as_ptr().cast(), bytes) },
        DriverOperation::Upload,
    )
}

fn download(
    api: &Api,
    address: DevicePtr,
    output: &mut [u32],
    bytes: usize,
) -> Result<(), GpuError> {
    // SAFETY: both buffers contain bytes, the job has synchronized, and
    // the trusted kernel wrote all words in this region.
    check(
        unsafe { (api.download)(output.as_mut_ptr().cast(), address, bytes) },
        DriverOperation::Download,
    )
}

fn synchronize(api: &Api) -> Result<(), GpuError> {
    // SAFETY: this kernel's context is current and owned by the caller.
    check(unsafe { (api.synchronize)() }, DriverOperation::Synchronize)
}

fn launch(
    api: &Api,
    kernel: Handle,
    mut input: DevicePtr,
    mut output: DevicePtr,
    shape: LaunchShape,
) -> Result<(), GpuError> {
    let mut items = shape.items;
    let mut parameter = shape.parameter;
    let mut arguments = [
        (&raw mut input).cast(),
        (&raw mut output).cast(),
        (&raw mut items).cast(),
        (&raw mut parameter).cast(),
    ];
    // SAFETY: kernel has the trusted four-argument ABI. CUDA copies the
    // argument values before returning, and their device allocations stay
    // alive until the current context has synchronized.
    check(
        unsafe {
            (api.launch)(
                kernel,
                shape.blocks,
                1,
                1,
                U32_BLOCK_THREADS,
                1,
                1,
                0,
                null_mut(),
                arguments.as_mut_ptr(),
                null_mut(),
            )
        },
        DriverOperation::Launch,
    )
}
