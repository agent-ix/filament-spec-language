// SPDX-License-Identifier: AGPL-3.0-or-later
//! Benchmark-only matched pageable and pinned CUDA transfer controls for RES-112.
//!
//! Run with `cargo run -p fsl-gpu --example res112-riser_transfer --release`.
//! CUDA is loaded dynamically; the library has no link-time CUDA dependency.
//! The round-trip is a copy control, not the R11 workload. A separate public
//! dispatcher row checks the current fsl-gpu route with an identity copy kernel.
//! Neither row represents an FSL model-check application output.

#![allow(unsafe_code)]

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod linux {
    use libloading::Library;
    use std::ffi::{c_void, CString};
    use std::ptr;
    use std::time::Instant;

    type DevicePtr = u64;
    type Context = *mut c_void;
    type CudaResult = i32;

    struct Driver {
        _library: Library,
        init: unsafe extern "C" fn(u32) -> CudaResult,
        retain: unsafe extern "C" fn(*mut Context, i32) -> CudaResult,
        set_current: unsafe extern "C" fn(Context) -> CudaResult,
        alloc: unsafe extern "C" fn(*mut DevicePtr, usize) -> CudaResult,
        free: unsafe extern "C" fn(DevicePtr) -> CudaResult,
        alloc_host: unsafe extern "C" fn(*mut *mut c_void, usize, u32) -> CudaResult,
        free_host: unsafe extern "C" fn(*mut c_void) -> CudaResult,
        upload: unsafe extern "C" fn(DevicePtr, *const c_void, usize) -> CudaResult,
        download: unsafe extern "C" fn(*mut c_void, DevicePtr, usize) -> CudaResult,
        synchronize: unsafe extern "C" fn() -> CudaResult,
    }

    impl Driver {
        fn load() -> Result<Self, String> {
            // SAFETY: the library is retained as long as its copied function pointers.
            let library = unsafe { Library::new("libcuda.so.1") }
                .map_err(|error| format!("load CUDA driver: {error}"))?;
            unsafe fn symbol<T: Copy>(library: &Library, name: &'static [u8]) -> Result<T, String> {
                // SAFETY: the caller supplies a CUDA Driver API symbol and exact ABI type.
                unsafe { library.get::<T>(name) }
                    .map(|symbol| *symbol)
                    .map_err(|error| format!("load CUDA symbol: {error}"))
            }
            // SAFETY: these declarations match the CUDA Driver API signatures.
            unsafe {
                Ok(Self {
                    init: symbol(&library, b"cuInit\0")?,
                    retain: symbol(&library, b"cuDevicePrimaryCtxRetain\0")?,
                    set_current: symbol(&library, b"cuCtxSetCurrent\0")?,
                    alloc: symbol(&library, b"cuMemAlloc_v2\0")?,
                    free: symbol(&library, b"cuMemFree_v2\0")?,
                    alloc_host: symbol(&library, b"cuMemHostAlloc\0")?,
                    free_host: symbol(&library, b"cuMemFreeHost\0")?,
                    upload: symbol(&library, b"cuMemcpyHtoD_v2\0")?,
                    download: symbol(&library, b"cuMemcpyDtoH_v2\0")?,
                    synchronize: symbol(&library, b"cuCtxSynchronize\0")?,
                    _library: library,
                })
            }
        }

        fn check(code: CudaResult, operation: &str) -> Result<(), String> {
            if code == 0 {
                Ok(())
            } else {
                Err(format!("CUDA {operation} returned {code}"))
            }
        }
    }

    enum HostMemory {
        Pinned {
            pointer: *mut u8,
            free: unsafe extern "C" fn(*mut c_void) -> CudaResult,
        },
        Pageable(Box<[u8]>),
    }

    struct HostBuffer {
        memory: HostMemory,
        len: usize,
    }

    impl HostBuffer {
        fn allocate(driver: &Driver, len: usize, pinned: bool) -> Result<Self, String> {
            if pinned {
                let mut pointer = ptr::null_mut();
                // SAFETY: CUDA allocates `len` bytes and returns the owning pointer.
                Driver::check(
                    unsafe { (driver.alloc_host)(&mut pointer, len, 0) },
                    "pinned host allocation",
                )?;
                if pointer.is_null() {
                    return Err("CUDA returned a null host allocation".into());
                }
                // SAFETY: CUDA returned a writable allocation of `len` bytes.
                // Initialize before any Rust slice references are formed.
                unsafe { ptr::write_bytes(pointer.cast::<u8>(), 0, len) };
                Ok(Self {
                    memory: HostMemory::Pinned {
                        pointer: pointer.cast(),
                        free: driver.free_host,
                    },
                    len,
                })
            } else {
                Ok(Self {
                    memory: HostMemory::Pageable(vec![0_u8; len].into_boxed_slice()),
                    len,
                })
            }
        }

        fn const_pointer(&self) -> *const u8 {
            match &self.memory {
                HostMemory::Pinned { pointer, .. } => *pointer,
                HostMemory::Pageable(bytes) => bytes.as_ptr(),
            }
        }

        fn mut_pointer(&mut self) -> *mut u8 {
            match &mut self.memory {
                HostMemory::Pinned { pointer, .. } => *pointer,
                HostMemory::Pageable(bytes) => bytes.as_mut_ptr(),
            }
        }

        fn bytes(&mut self) -> &mut [u8] {
            match &mut self.memory {
                HostMemory::Pinned { pointer, .. } => {
                    // SAFETY: this owner holds a live CUDA allocation of `len` bytes.
                    unsafe { std::slice::from_raw_parts_mut(*pointer, self.len) }
                }
                HostMemory::Pageable(bytes) => bytes,
            }
        }
    }

    impl Drop for HostBuffer {
        fn drop(&mut self) {
            if let HostMemory::Pinned { pointer, free } = &self.memory {
                // SAFETY: pointer came from cuMemHostAlloc and is freed exactly once.
                unsafe { (*free)((*pointer).cast()) };
            }
        }
    }

    fn elapsed_us(start: Instant) -> f64 {
        start.elapsed().as_secs_f64() * 1_000_000.0
    }

    fn median(samples: &mut [f64]) -> f64 {
        samples.sort_by(f64::total_cmp);
        samples[samples.len() / 2]
    }

    fn public_dispatch_control(
        endpoint: &str,
        bytes_per_group: usize,
        groups: usize,
        return_bytes: usize,
    ) -> Result<(), String> {
        let words_per_group = bytes_per_group / std::mem::size_of::<u32>();
        let ptx = CString::new(
        ".version 7.0\n.target sm_80\n.address_size 64\n.visible .entry copy_words(.param .u64 A,.param .u64 B,.param .u32 N,.param .u32 P){.reg .pred %p;.reg .u32 %i,%lane,%t;.reg .u64 %a,%b,%d;mov.u32 %i,%ctaid.x;mov.u32 %lane,%tid.x;mad.lo.u32 %i,%i,256,%lane;ld.param.u32 %t,[N];setp.ge.u32 %p,%i,%t;@%p bra END;ld.param.u64 %a,[A];ld.param.u64 %b,[B];mul.wide.u32 %d,%i,4;add.u64 %a,%a,%d;add.u64 %b,%b,%d;ld.global.u32 %t,[%a];st.global.u32 [%b],%t;END: ret;}\n",
    )
    .map_err(|error| error.to_string())?;
        let device = fsl_gpu::GpuDevice::probe()
            .map_err(|error| format!("{endpoint} public dispatch device: {error}"))?;
        let cancel = filament_exact::Cancel::new();
        // SAFETY: this PTX obeys the documented four-argument U32 ABI and copies
        // one input word to every in-range output slot.
        let mut kernel = unsafe { device.prepare_u32_kernel(&ptx, c"copy_words", &cancel) }
            .map_err(|error| format!("{endpoint} public dispatch prepare: {error}"))?;
        let input_groups: Vec<Vec<u32>> = (0..groups)
            .map(|group| {
                (0..words_per_group)
                    .map(|index| {
                        ((group * words_per_group + index) as u32)
                            .wrapping_mul(0x9e37_79b9)
                            .wrapping_add(11)
                    })
                    .collect()
            })
            .collect();
        let mut output_groups = Vec::with_capacity(groups);
        let start = Instant::now();
        for input in &input_groups {
            let output = kernel
                .dispatch(
                    input,
                    fsl_gpu::U32Launch {
                        items: u32::try_from(words_per_group)
                            .map_err(|_| "endpoint exceeds U32 launch")?,
                        output_words: words_per_group,
                        parameter: 0,
                    },
                    bytes_per_group * 2,
                    &cancel,
                )
                .map_err(|error| format!("{endpoint} public dispatch: {error}"))?;
            output_groups.push(output);
        }
        let elapsed = elapsed_us(start);
        for (group, (input, output)) in input_groups.iter().zip(&output_groups).enumerate() {
            if output != input {
                return Err(format!("{endpoint} public dispatch changed group {group}"));
            }
        }
        println!("public_dispatch_control endpoint={endpoint} total_bytes={return_bytes} bytes_each_direction={} calls_each_direction={groups} bytes_per_call={bytes_per_group} route=fsl-gpu::PreparedU32Kernel kernel=synthetic_identity_copy pageable=true exact_parity=true total_synchronous_api_dispatch_elapsed_us={elapsed:.3}", bytes_per_group * groups);
        Ok(())
    }

    pub(super) fn run() -> Result<(), String> {
        let driver = Driver::load()?;
        Driver::check(unsafe { (driver.init)(0) }, "initialization")?;
        let mut context = ptr::null_mut();
        Driver::check(
            unsafe { (driver.retain)(&mut context, 0) },
            "primary context retain",
        )?;
        Driver::check(
            unsafe { (driver.set_current)(context) },
            "set current context",
        )?;

        for (endpoint, total_transfer_bytes, bytes_per_call, calls_per_direction) in [
            ("integrated_1k", 1_024_usize, 64_usize, 8_usize),
            ("long_endpoint", 799_512_usize, 399_756_usize, 1_usize),
        ] {
            let bytes_each_direction = bytes_per_call * calls_per_direction;
            public_dispatch_control(
                endpoint,
                bytes_per_call,
                calls_per_direction,
                total_transfer_bytes,
            )?;
            for pinned in [false, true] {
                let mut source = HostBuffer::allocate(&driver, bytes_each_direction, pinned)?;
                let mut result = HostBuffer::allocate(&driver, bytes_each_direction, pinned)?;
                let poison = vec![0xa5_u8; bytes_each_direction];
                let mut device = 0;
                Driver::check(
                    unsafe { (driver.alloc)(&mut device, bytes_each_direction) },
                    "device allocation",
                )?;
                Driver::check(
                    unsafe {
                        (driver.upload)(device, source.const_pointer().cast(), bytes_each_direction)
                    },
                    "warm upload",
                )?;
                Driver::check(unsafe { (driver.synchronize)() }, "warm synchronize")?;
                let mut h2d = Vec::with_capacity(11);
                let mut d2h = Vec::with_capacity(11);
                let mut full_return = Vec::with_capacity(11);
                for sample in 0_usize..11 {
                    for (index, byte) in source.bytes().iter_mut().enumerate() {
                        *byte = (index
                            .wrapping_mul(37)
                            .wrapping_add(11)
                            .wrapping_add(sample.wrapping_mul(53))
                            & 0xff) as u8;
                    }
                    let expected = source.bytes().to_vec();

                    let start = Instant::now();
                    for group in 0..calls_per_direction {
                        let offset = group * bytes_per_call;
                        Driver::check(
                            unsafe {
                                (driver.upload)(
                                    device.wrapping_add(offset as u64),
                                    source.const_pointer().wrapping_add(offset).cast(),
                                    bytes_per_call,
                                )
                            },
                            "upload",
                        )?;
                    }
                    Driver::check(unsafe { (driver.synchronize)() }, "upload synchronize")?;
                    h2d.push(elapsed_us(start));

                    result.bytes().fill(0);
                    let start = Instant::now();
                    for group in 0..calls_per_direction {
                        let offset = group * bytes_per_call;
                        Driver::check(
                            unsafe {
                                (driver.download)(
                                    result.mut_pointer().wrapping_add(offset).cast(),
                                    device.wrapping_add(offset as u64),
                                    bytes_per_call,
                                )
                            },
                            "download",
                        )?;
                    }
                    Driver::check(unsafe { (driver.synchronize)() }, "download synchronize")?;
                    d2h.push(elapsed_us(start));
                    if result.bytes() != expected {
                        return Err(format!(
                            "{endpoint} {} download changed sample {sample}",
                            if pinned { "pinned" } else { "pageable" }
                        ));
                    }

                    Driver::check(
                        unsafe {
                            (driver.upload)(device, poison.as_ptr().cast(), bytes_each_direction)
                        },
                        "full-return device poison",
                    )?;
                    Driver::check(
                        unsafe { (driver.synchronize)() },
                        "full-return poison synchronize",
                    )?;
                    result.bytes().fill(0);
                    let start = Instant::now();
                    for group in 0..calls_per_direction {
                        let offset = group * bytes_per_call;
                        Driver::check(
                            unsafe {
                                (driver.upload)(
                                    device.wrapping_add(offset as u64),
                                    source.const_pointer().wrapping_add(offset).cast(),
                                    bytes_per_call,
                                )
                            },
                            "full-return upload",
                        )?;
                        Driver::check(
                            unsafe {
                                (driver.download)(
                                    result.mut_pointer().wrapping_add(offset).cast(),
                                    device.wrapping_add(offset as u64),
                                    bytes_per_call,
                                )
                            },
                            "full-return download",
                        )?;
                    }
                    Driver::check(unsafe { (driver.synchronize)() }, "full-return synchronize")?;
                    full_return.push(elapsed_us(start));
                    if result.bytes() != expected {
                        return Err(format!(
                            "{endpoint} {} full return changed sample {sample}",
                            if pinned { "pinned" } else { "pageable" }
                        ));
                    }
                }
                println!(
                    "transfer_control endpoint={endpoint} total_bytes={total_transfer_bytes} bytes_each_direction={bytes_each_direction} calls_each_direction={calls_per_direction} bytes_per_call={bytes_per_call} host={} repetitions=11 h2d_us={:.3} d2h_us={:.3} full_return_us={:.3}",
                if pinned { "pinned" } else { "pageable" },
                median(&mut h2d), median(&mut d2h), median(&mut full_return),
            );
                Driver::check(unsafe { (driver.free)(device) }, "device free")?;
            }
        }
        Ok(())
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn main() -> Result<(), String> {
    linux::run()
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn main() {
    eprintln!("RES-112 CUDA transfer control is supported only on Linux x86-64");
}
