// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
#![deny(unsafe_op_in_unsafe_fn)]
//! Optional CUDA dispatch for kernels with bounded word buffers.
//!
//! CPU-only processes load no CUDA library until they probe. The caller owns
//! logical execution, layout eligibility, and the CPU result. This crate
//! admits a device and runs the already-lowered kernel synchronously.

use std::ffi::CStr;
use std::mem::size_of;

use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::implements;

mod nonzero;
pub use nonzero::PreparedNonzeroWords;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[allow(unsafe_code)]
mod cuda;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use cuda as platform;

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
mod unsupported;
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
use unsupported as platform;

/// The fixed number of threads in each one-dimensional dispatch block.
pub const U32_BLOCK_THREADS: u32 = 256;

/// CUDA compute capability reported by the device.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComputeCapability {
    /// CUDA capability major number.
    pub major: i32,
    /// CUDA capability minor number.
    pub minor: i32,
}

/// Why a device cannot enter the qualified dispatch path.
#[derive(Clone, Debug, thiserror::Error)]
pub enum DeviceUnavailable {
    /// The process is outside the qualified Linux x86_64 host target.
    #[error("GPU dispatch is unavailable on this platform")]
    Platform,
    /// The CUDA Driver API shared library is unavailable.
    #[error("the CUDA driver could not be loaded: {0}")]
    Driver(String),
    /// The installed driver does not expose a required API symbol.
    #[error("the CUDA driver does not expose {0}")]
    DriverSymbol(&'static str),
    /// The loaded library is the CUDA SDK stub instead of a real driver.
    #[error("the CUDA driver library is a stub")]
    DriverStub,
    /// The CUDA driver reports no visible devices.
    #[error("no CUDA device is visible")]
    NoDevice,
    /// Visible devices are outside the qualified compute capability.
    #[error("no qualified CUDA device; first visible capability is {0:?}")]
    Capability(ComputeCapability),
}

/// CUDA operation associated with an operational driver error.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DriverOperation {
    /// Initialize the driver.
    Initialize,
    /// Enumerate devices.
    DeviceCount,
    /// Obtain a device handle.
    Device,
    /// Read device limits or compute capability.
    DeviceAttribute,
    /// Create the owned context.
    CreateContext,
    /// Activate the owned context on the current thread.
    PushContext,
    /// Restore the thread's previous context.
    PopContext,
    /// Load trusted PTX into the context.
    LoadModule,
    /// Release a loaded CUDA module.
    UnloadModule,
    /// Resolve a function in the loaded module.
    FindKernel,
    /// Reserve device memory.
    Allocate,
    /// Release device memory before resizing a workspace.
    Free,
    /// Copy input words to the device.
    Upload,
    /// Submit kernel work.
    Launch,
    /// Synchronize submitted work.
    Synchronize,
    /// Copy output words from the device.
    Download,
}

/// A request outside the supported dispatch layout.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum InvalidLaunch {
    /// A dispatch needs at least one logical item.
    #[error("the dispatch has no work items")]
    Empty,
    /// Both buffers must provide exactly one word per logical item.
    #[error("the input or output word count differs from the item count")]
    WordCount,
    /// The grid would exceed the device's X-axis limit.
    #[error("the dispatch exceeds the device's grid limit")]
    GridLimit,
    /// The word lengths cannot be represented as byte sizes.
    #[error("the dispatch buffer size overflows")]
    SizeOverflow,
}

/// A typed outcome that prevents publication of device output.
#[derive(Debug, thiserror::Error)]
pub enum GpuError {
    /// No qualified device can be opened.
    #[error(transparent)]
    Unavailable(#[from] DeviceUnavailable),
    /// The caller or deadline cancelled the work.
    #[error("GPU work was cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// The launch shape is invalid.
    #[error(transparent)]
    InvalidLaunch(#[from] InvalidLaunch),
    /// The combined input and output exceed the caller's device byte ceiling.
    #[error("GPU work needs {needed} device bytes with a limit of {limit}")]
    DeviceMemoryLimit {
        /// Combined input and output bytes.
        needed: usize,
        /// Caller-provided device byte ceiling.
        limit: usize,
    },
    /// The output could not be reserved on the host.
    #[error("could not allocate storage for {words} GPU output words")]
    HostAllocation {
        /// Number of output words requested.
        words: usize,
    },
    /// The CUDA driver refused a context or work operation.
    #[error("CUDA {operation:?} failed with status {status}")]
    Driver {
        /// Failed operation.
        operation: DriverOperation,
        /// Status returned by the CUDA driver.
        status: i32,
    },
    /// This context is unusable after a driver fault.
    #[error("the CUDA context was retired after a driver fault")]
    RetiredDevice,
    /// A dispatch tried to re-enter its context's active workspace.
    #[error("the CUDA dispatch workspace already has an active caller")]
    BusyDevice,
}

/// Use the exact CPU result when device availability or admission prevented work.
///
/// The CPU closure is never run after cancellation or an operational fault.
#[implements("FR-1084-AC-1", "FR-1084-AC-3")]
pub fn with_cpu_fallback<T>(
    device: Result<T, GpuError>,
    cpu: impl FnOnce() -> Result<T, GpuError>,
) -> Result<T, GpuError> {
    match device {
        Err(GpuError::Unavailable(_) | GpuError::DeviceMemoryLimit { .. }) => cpu(),
        result => result,
    }
}

/// Shape and scalar input for a trusted word-buffer kernel.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct U32Launch {
    /// Number of logical items to activate, excluding padded threads.
    pub items: u32,
    /// Total words the kernel writes to the output buffer.
    pub output_words: usize,
    /// Kernel-defined scalar parameter, admitted by the trusted lowering.
    pub parameter: u32,
}

impl U32Launch {
    /// Check the transfer shape and combined input/output ceiling before
    /// probing a device. Grid admission still happens at dispatch time.
    ///
    /// # Errors
    ///
    /// Returns an invalid shape or device-memory limit refusal.
    #[implements("FR-1084-AC-2")]
    pub fn check_device_bytes(self, input_words: usize, ceiling: usize) -> Result<(), GpuError> {
        self.host_buffers(input_words, ceiling).map(|_| ())
    }

    fn host_buffers(
        self,
        input_words: usize,
        ceiling: usize,
    ) -> Result<(usize, usize, usize), GpuError> {
        if self.items == 0 {
            return Err(InvalidLaunch::Empty.into());
        }
        let items = usize::try_from(self.items).map_err(|_| InvalidLaunch::SizeOverflow)?;
        let bytes = |words: usize| {
            words
                .checked_mul(size_of::<u32>())
                .ok_or(InvalidLaunch::SizeOverflow)
        };
        let input_bytes = bytes(input_words)?;
        let output_bytes = bytes(self.output_words)?;
        let total_bytes = input_bytes
            .checked_add(output_bytes)
            .ok_or(InvalidLaunch::SizeOverflow)?;
        if input_words != items || self.output_words != items {
            return Err(InvalidLaunch::WordCount.into());
        }
        if total_bytes > ceiling {
            return Err(GpuError::DeviceMemoryLimit {
                needed: total_bytes,
                limit: ceiling,
            });
        }
        Ok((input_bytes, output_bytes, total_bytes))
    }
}

/// An isolated CUDA context on a qualified device.
///
/// A prepared kernel shares the context and keeps it alive until dropped.
/// Device and kernel handles stay on the thread that created them.
pub struct GpuDevice {
    inner: platform::Device,
}

impl GpuDevice {
    /// Open the first visible device qualified for this backend.
    ///
    /// This is the first operation that attempts to load the CUDA library.
    #[implements("FR-1084-AC-1", "FR-1084-AC-3")]
    pub fn probe() -> Result<Self, GpuError> {
        Ok(Self {
            inner: platform::Device::probe()?,
        })
    }

    /// Compute capability of the admitted device.
    pub fn capability(&self) -> ComputeCapability {
        self.inner.capability()
    }

    /// Load a trusted PTX kernel using the fixed word-buffer ABI.
    ///
    /// # Safety
    ///
    /// The caller must supply trusted, qualified PTX. Its named kernel must
    /// accept exactly four arguments in order: input address (`u64`),
    /// output address (`u64`), logical item count (`u32`), and parameter
    /// (`u32`). The implementation must be safe and bounded for every shape
    /// this API accepts. Each input and output buffer has one word per logical
    /// item. The kernel must leave the input unchanged, write all
    /// requested output words for a successful result, and keep threads with
    /// indices at or beyond the item count inactive. A kernel whose shape or
    /// parameter has stricter bounds must implement its own guards before
    /// performing work. The caller must only use outputs of the kernel under
    /// the shape and parameter rules of the admitted lowering.
    #[allow(unsafe_code)]
    pub unsafe fn prepare_u32_kernel(
        &self,
        ptx: &CStr,
        entry: &CStr,
        cancel: &Cancel,
    ) -> Result<PreparedU32Kernel, GpuError> {
        poll(cancel)?;
        // SAFETY: the caller supplies the exact ABI and trusted executable
        // contract documented above, which is forwarded unchanged.
        let inner = unsafe { self.inner.prepare(ptx, entry) }?;
        poll(cancel)?;
        Ok(PreparedU32Kernel { inner })
    }
}

/// A prepared function that uses its context's shared device workspace.
pub struct PreparedU32Kernel {
    inner: platform::Kernel,
}

impl PreparedU32Kernel {
    /// Run a bounded chunk and publish its output only after synchronization.
    ///
    /// The ceiling bounds the combined input/output storage across all kernels
    /// prepared on this context. Any retained allocation exceeding a new
    /// admitted ceiling is released before reuse.
    #[implements("FR-1084-AC-2", "FR-1084-AC-3")]
    pub fn dispatch(
        &mut self,
        input: &[u32],
        launch: U32Launch,
        max_device_bytes: usize,
        cancel: &Cancel,
    ) -> Result<Vec<u32>, GpuError> {
        poll(cancel)?;
        let shape = LaunchShape::admit(
            input.len(),
            launch,
            self.inner.max_grid_x(),
            max_device_bytes,
        )?;
        let mut output = Vec::new();
        output
            .try_reserve_exact(launch.output_words)
            .map_err(|_| GpuError::HostAllocation {
                words: launch.output_words,
            })?;
        output.resize(launch.output_words, 0);
        self.inner.dispatch(input, &mut output, shape, cancel)?;
        poll(cancel)?;
        Ok(output)
    }
}

#[derive(Clone, Copy)]
#[cfg_attr(
    not(all(target_os = "linux", target_arch = "x86_64")),
    allow(dead_code)
)]
struct LaunchShape {
    blocks: u32,
    items: u32,
    parameter: u32,
    input_bytes: usize,
    output_bytes: usize,
    total_bytes: usize,
    ceiling: usize,
}

impl LaunchShape {
    fn admit(
        input_words: usize,
        launch: U32Launch,
        max_grid_x: u32,
        ceiling: usize,
    ) -> Result<Self, GpuError> {
        let blocks = launch.items.div_ceil(U32_BLOCK_THREADS);
        if blocks > max_grid_x {
            return Err(InvalidLaunch::GridLimit.into());
        }
        let (input_bytes, output_bytes, total_bytes) = launch.host_buffers(input_words, ceiling)?;
        Ok(Self {
            blocks,
            items: launch.items,
            parameter: launch.parameter,
            input_bytes,
            output_bytes,
            total_bytes,
            ceiling,
        })
    }
}

fn poll(cancel: &Cancel) -> Result<(), GpuError> {
    cancel.poll();
    match cancel.tripped() {
        Some(cause) => Err(GpuError::Cancelled(cause)),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests;
