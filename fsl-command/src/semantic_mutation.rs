// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit CUDA proposals for the native bounded mutation campaign.

use std::mem::size_of;

use filament_exact::Cancel;
use fsl_analyze::semantic_mutation::{
    Domain, MutationWindow, MutationWindowProvider, Predicate, PreparedMutationWindows,
    WindowFault, WindowProgress, WindowReply,
};
use fsl_eval::execution::{PrepareFailure, PrepareLimits, PrepareSteps};
use fsl_gpu::{DriverOperation, GpuDevice, GpuError};
use fsl_gpu_plan::{GpuPlanError, PreparedSignedKernel, SignedKernel};
use ix_trace_rs::implements;

/// An explicit provider backed by the shared signed Plan kernel. CUDA is
/// loaded only after preparation admission. Keep this provider on one thread.
pub struct CudaMutationWindows {
    device: Option<GpuDevice>,
    unavailable: bool,
    max_device_bytes: usize,
}

impl CudaMutationWindows {
    /// Bound the device's combined input and output workspace.
    pub fn new(max_device_bytes: usize) -> Self {
        Self {
            device: None,
            unavailable: false,
            max_device_bytes,
        }
    }
}

/// One loaded checked predicate. Its context shares the provider's device workspace.
pub struct CudaMutationPredicate {
    kernel: PreparedSignedKernel,
    max_device_bytes: usize,
}

impl MutationWindowProvider for CudaMutationWindows {
    type Prepared = CudaMutationPredicate;

    #[implements("FR-1075-AC-1", "FR-1075-AC-2")]
    fn prepare(
        &mut self,
        predicate: Predicate<'_>,
        domain: Domain,
        width: usize,
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Option<Self::Prepared>, WindowFault> {
        if self.unavailable
            || i32::try_from(domain.first).is_err()
            || i32::try_from(domain.last).is_err()
            || u32::try_from(width).is_err()
            || width
                .checked_mul(2 * size_of::<u32>())
                .is_none_or(|bytes| bytes > self.max_device_bytes)
        {
            return Ok(None);
        }
        let graph = predicate.package.checker_record();
        let key = predicate.admit(domain).ok_or(WindowFault::Preparation)?;
        let mut meter = PrepareSteps::new(limits, cancel);
        let mut function = 0;
        loop {
            meter.visit_node().map_err(preparation_stop)?;
            let identity = graph
                .function_identity_at(function)
                .ok_or(WindowFault::Preparation)?;
            if &identity == key {
                break;
            }
            function += 1;
        }
        let lowered = match SignedKernel::lower_function(graph, function, &mut meter) {
            Ok(kernel) => kernel,
            Err(GpuPlanError::CheckedCoverage(_) | GpuPlanError::Refused(_)) => return Ok(None),
            Err(GpuPlanError::Preparation(cause)) => return Err(preparation_stop(cause)),
            Err(_) => return Err(WindowFault::Preparation),
        };
        if self.device.is_none() {
            match GpuDevice::probe() {
                Ok(device) => self.device = Some(device),
                Err(GpuError::Unavailable(_)) => {
                    self.unavailable = true;
                    return Ok(None);
                }
                Err(_) => return Err(WindowFault::Preparation),
            }
        }
        let device = self.device.as_ref().ok_or(WindowFault::Preparation)?;
        let kernel = match lowered.prepare(device, cancel) {
            Ok(kernel) => kernel,
            Err(GpuPlanError::Device(GpuError::Cancelled(cause))) => {
                return Err(WindowFault::Cancelled(cause))
            }
            Err(_) => return Err(WindowFault::Preparation),
        };
        Ok(Some(CudaMutationPredicate {
            kernel,
            max_device_bytes: self.max_device_bytes,
        }))
    }
}

fn preparation_stop(cause: PrepareFailure) -> WindowFault {
    match cause {
        PrepareFailure::Cancelled(cause) => WindowFault::Cancelled(cause),
        cause => WindowFault::Prepare(cause),
    }
}

impl PreparedMutationWindows for CudaMutationPredicate {
    fn propose(&mut self, window: MutationWindow, cancel: &Cancel) -> WindowReply {
        let mut input = Vec::new();
        let no_work = |cause| WindowReply {
            submission: WindowProgress::None,
            execution: WindowProgress::None,
            result: Err(cause),
        };
        if let Some(cause) = cancel.cause() {
            return no_work(WindowFault::Cancelled(cause));
        }
        if input.try_reserve_exact(window.ordinals.len()).is_err() {
            return no_work(WindowFault::Dispatch);
        }
        for ordinal in window.ordinals {
            let Some(value) = window
                .domain
                .input(ordinal)
                .and_then(|input| i32::try_from(input).ok())
            else {
                return no_work(WindowFault::Dispatch);
            };
            input.push(u32::from_ne_bytes(value.to_ne_bytes()));
        }
        match self.kernel.dispatch(&input, self.max_device_bytes, cancel) {
            Ok(output) => WindowReply {
                submission: WindowProgress::All,
                execution: WindowProgress::All,
                result: Ok(output),
            },
            Err(error) => dispatch_failure(error),
        }
    }
}

fn dispatch_failure(error: GpuPlanError) -> WindowReply {
    use DriverOperation::{Allocate, Download, Free, PushContext, Upload};
    use WindowProgress::{All, None, Unknown};

    let (progress, cause) = match error {
        GpuPlanError::OutputLength { expected, actual } => {
            (All, WindowFault::Length { expected, actual })
        }
        GpuPlanError::Output(offset) => (All, WindowFault::Word { offset }),
        GpuPlanError::Device(GpuError::Driver {
            operation: Download,
            ..
        }) => (All, WindowFault::Dispatch),
        GpuPlanError::Device(GpuError::Cancelled(cause)) => {
            (Unknown, WindowFault::Cancelled(cause))
        }
        GpuPlanError::Device(
            GpuError::Driver {
                operation: Allocate | Free | PushContext | Upload,
                ..
            }
            | GpuError::InvalidLaunch(_)
            | GpuError::DeviceMemoryLimit { .. }
            | GpuError::HostAllocation { .. }
            | GpuError::BusyDevice
            | GpuError::RetiredDevice,
        )
        | GpuPlanError::BatchLength
        | GpuPlanError::SignedInput(_) => (None, WindowFault::Dispatch),
        _ => (Unknown, WindowFault::Dispatch),
    };
    WindowReply {
        submission: progress,
        execution: progress,
        result: Err(cause),
    }
}
