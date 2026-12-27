// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::trace;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::mem::size_of_val;

use super::*;

#[test]
#[trace("FR-1084-AC-1", "FR-1084-AC-3")]
fn unavailable_driver_allows_cpu_but_fault_and_cancellation_propagate() {
    let result = with_cpu_fallback(
        Err(DeviceUnavailable::Driver("absent".into()).into()),
        || Ok([1_u32, 2, 3].map(|word| word + 10).to_vec()),
    );
    assert_eq!(result.unwrap(), [11, 12, 13]);
    assert!(matches!(
        with_cpu_fallback(
            Err(DeviceUnavailable::Capability(ComputeCapability { major: 8, minor: 0 }).into()),
            || Ok(17)
        ),
        Ok(17)
    ));
    let fault = || GpuError::Driver {
        operation: DriverOperation::Launch,
        status: 719,
    };
    assert!(matches!(
        with_cpu_fallback::<()>(Err(fault()), || panic!("fault must not fall back")),
        Err(GpuError::Driver {
            operation: DriverOperation::Launch,
            status: 719
        })
    ));
    assert!(matches!(
        with_cpu_fallback::<()>(Err(GpuError::Cancelled(CancelCause::Deadline)), || {
            panic!("cancellation must not fall back")
        }),
        Err(GpuError::Cancelled(CancelCause::Deadline))
    ));
}

#[test]
#[trace("FR-1084-AC-2")]
fn launch_rejects_invalid_geometry_sizes_and_combined_bytes() {
    let launch = U32Launch {
        items: 259,
        output_words: 259,
        parameter: 10,
    };
    let bytes = 259 * 2 * size_of::<u32>();
    let admit =
        |input, launch, max_grid_x, ceiling| LaunchShape::admit(input, launch, max_grid_x, ceiling);
    assert!(matches!(
        admit(259, U32Launch { items: 0, ..launch }, 2, bytes),
        Err(GpuError::InvalidLaunch(InvalidLaunch::Empty))
    ));
    assert!(matches!(
        admit(
            259,
            U32Launch {
                output_words: 258,
                ..launch
            },
            2,
            bytes
        ),
        Err(GpuError::InvalidLaunch(InvalidLaunch::WordCount))
    ));
    assert!(matches!(
        admit(usize::MAX, launch, 2, usize::MAX),
        Err(GpuError::InvalidLaunch(InvalidLaunch::SizeOverflow))
    ));
    assert!(matches!(
        admit(259, launch, 1, bytes),
        Err(GpuError::InvalidLaunch(InvalidLaunch::GridLimit))
    ));
    assert!(matches!(
        admit(259, launch, 2, bytes - 1),
        Err(GpuError::DeviceMemoryLimit { needed, limit }) if needed == bytes && limit == bytes - 1
    ));
    assert_eq!(admit(259, launch, 2, bytes).unwrap().blocks, 2);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn device() -> Option<GpuDevice> {
    match GpuDevice::probe() {
        Ok(device) => Some(device),
        Err(error @ GpuError::Unavailable(_))
            if std::env::var_os("FSL_GPU_REQUIRE_CUDA").is_none() =>
        {
            eprintln!("CUDA qualification not exercised: {error}");
            None
        }
        Err(error) => panic!("expected a qualified CUDA device: {error}"),
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[allow(unsafe_code)]
fn smoke_kernel(device: &GpuDevice, cancel: &Cancel) -> PreparedU32Kernel {
    let ptx = std::ffi::CString::new(format!(
        r#".version 7.1
.target sm_86
.address_size 64
.visible .entry add_words(
    .param .u64 input,
    .param .u64 output,
    .param .u32 items,
    .param .u32 offset
)
{{
    .reg .pred %done, %fail;
    .reg .b32 %lane, %block, %index, %items, %offset, %word;
    .reg .b64 %in, %out, %byte;
    mov.u32 %lane, %tid.x;
    mov.u32 %block, %ctaid.x;
    mad.lo.u32 %index, %block, {U32_BLOCK_THREADS}, %lane;
    ld.param.u32 %items, [items];
    setp.ge.u32 %done, %index, %items;
    @%done ret;
    ld.param.u64 %in, [input];
    ld.param.u64 %out, [output];
    ld.param.u32 %offset, [offset];
    mul.wide.u32 %byte, %index, 4;
    add.u64 %in, %in, %byte;
    add.u64 %out, %out, %byte;
    ld.global.u32 %word, [%in];
    add.u32 %word, %word, %offset;
    st.global.u32 [%out], %word;
    setp.eq.u32 %fail, %offset, 0xffffffff;
    @%fail trap;
    ret;
}}"#
    ))
    .expect("generated PTX contains no NUL");
    // SAFETY: this built-in fixture declares the exact word-buffer ABI,
    // guards padded lanes and accesses one word per item.
    unsafe { device.prepare_u32_kernel(&ptx, c"add_words", cancel) }
        .expect("prepare the generated word fixture")
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[trace("FR-1084-AC-1", "FR-1084-AC-2", "FR-1084-AC-3")]
fn gpu_smoke_matches_cpu_with_padded_lanes_and_smaller_ceiling() {
    let cancel = Cancel::new();
    let selected = GpuDevice::probe().and_then(|device| smoke_on_device(&device, &cancel));
    if let Err(GpuError::Unavailable(reason)) = &selected {
        assert!(
            std::env::var_os("FSL_GPU_REQUIRE_CUDA").is_none(),
            "expected qualified CUDA hardware: {reason}"
        );
        eprintln!("selected CPU after CUDA probe: {reason}");
    }
    let actual = with_cpu_fallback(selected, || Ok(cpu_transform(259))).unwrap();
    assert_eq!(actual, cpu_transform(259));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn cpu_transform(items: u32) -> Vec<u32> {
    (0..items).map(|word| word.wrapping_add(10)).collect()
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn smoke_on_device(device: &GpuDevice, cancel: &Cancel) -> Result<Vec<u32>, GpuError> {
    let mut kernel = smoke_kernel(device, cancel);
    let mut other_kernel = smoke_kernel(device, cancel);
    let dispatch = |kernel: &mut PreparedU32Kernel, items, cancel: &Cancel| {
        let input = (0..items).collect::<Vec<u32>>();
        let launch = U32Launch {
            items,
            output_words: input.len(),
            parameter: 10,
        };
        let ceiling = 2 * size_of_val(input.as_slice());
        let actual = kernel.dispatch(&input, launch, ceiling, cancel)?;
        assert_eq!(actual, cpu_transform(items));
        assert_eq!(kernel.inner.retained_bytes(), ceiling);
        Ok::<Vec<u32>, GpuError>(actual)
    };
    let padded = dispatch(&mut kernel, 259, cancel)?;
    dispatch(&mut other_kernel, 31, cancel)?;
    assert_eq!(kernel.inner.retained_bytes(), 31 * 2 * size_of::<u32>());
    let pre_cancelled = Cancel::new();
    pre_cancelled.cancel(CancelCause::Requested);
    assert!(matches!(
        dispatch(&mut kernel, 259, &pre_cancelled),
        Err(GpuError::Cancelled(CancelCause::Requested))
    ));
    assert_eq!(kernel.inner.retained_bytes(), 31 * 2 * size_of::<u32>());
    eprintln!(
        "qualified CUDA capability {:?}, GPU and CPU matched on 259 and 31 words",
        device.capability()
    );
    Ok(padded)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[trace("FR-1084-AC-3")]
fn sdk_stub_and_missing_device_are_pre_admission_outcomes() {
    assert!(matches!(
        cuda::initialization(34),
        Err(GpuError::Unavailable(DeviceUnavailable::DriverStub))
    ));
    assert!(matches!(
        cuda::initialization(100),
        Err(GpuError::Unavailable(DeviceUnavailable::NoDevice))
    ));
    assert!(matches!(
        cuda::initialization(1),
        Err(GpuError::Driver {
            operation: DriverOperation::Initialize,
            status: 1
        })
    ));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[trace("FR-1084-AC-3")]
fn gpu_kernel_fault_discards_output_and_retires_the_context() {
    // A CUDA launch fault can invalidate device work in its process.
    // Exercise the fault in a separate process from the successful batch.
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--ignored",
            "--exact",
            "tests::gpu_kernel_fault_child",
            "--nocapture",
        ])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success() && stdout.contains("test tests::gpu_kernel_fault_child ... ok"),
        "CUDA fault child failed:\n{stdout}\n{stderr}"
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "run in a child process so a CUDA launch fault cannot affect other tests"]
#[trace("FR-1084-AC-3")]
fn gpu_kernel_fault_child() {
    let Some(device) = device() else {
        return;
    };
    let cancel = Cancel::new();
    let mut kernel = smoke_kernel(&device, &cancel);
    let launch = U32Launch {
        items: 1,
        output_words: 1,
        parameter: u32::MAX,
    };
    assert!(matches!(
        kernel.dispatch(&[0], launch, 8, &cancel),
        Err(GpuError::Driver {
            operation: DriverOperation::Launch | DriverOperation::Synchronize,
            ..
        })
    ));
    assert!(matches!(
        kernel.dispatch(
            &[0],
            U32Launch {
                parameter: 0,
                ..launch
            },
            8,
            &cancel
        ),
        Err(GpuError::RetiredDevice)
    ));
}
