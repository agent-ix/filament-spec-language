// SPDX-License-Identifier: AGPL-3.0-or-later
//! Benchmark-only matched pageable and pinned CUDA transfer and R11 controls for RES-112.
//!
//! Run copy controls with `cargo run -p fsl-gpu --example res112-riser_transfer --profile benchmark`.
//! Append `-- --r11` to opt in to the standalone full-return R11 control.
//! CUDA is loaded dynamically; the library has no link-time CUDA dependency.
//! The round-trip is a copy control, not the R11 workload. The full-return R11
//! kernel is a separate standalone control and is not an FSL model-check
//! application output. A public dispatcher row checks the current fsl-gpu route
//! with an identity copy kernel.

#![allow(unsafe_code)]

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod linux {
    use libloading::Library;
    use std::ffi::{c_char, c_void, CStr, CString};
    use std::mem::size_of;
    use std::path::{Path, PathBuf};
    use std::ptr;
    use std::time::{Instant, SystemTime, UNIX_EPOCH};

    type DevicePtr = u64;
    type Context = *mut c_void;
    type CudaResult = i32;

    struct Driver {
        _library: Library,
        init: unsafe extern "C" fn(u32) -> CudaResult,
        device_count: unsafe extern "C" fn(*mut i32) -> CudaResult,
        device_name: unsafe extern "C" fn(*mut c_char, i32, i32) -> CudaResult,
        device_capability: unsafe extern "C" fn(*mut i32, *mut i32, i32) -> CudaResult,
        retain: unsafe extern "C" fn(*mut Context, i32) -> CudaResult,
        set_current: unsafe extern "C" fn(Context) -> CudaResult,
        alloc: unsafe extern "C" fn(*mut DevicePtr, usize) -> CudaResult,
        free: unsafe extern "C" fn(DevicePtr) -> CudaResult,
        alloc_host: unsafe extern "C" fn(*mut *mut c_void, usize, u32) -> CudaResult,
        free_host: unsafe extern "C" fn(*mut c_void) -> CudaResult,
        upload: unsafe extern "C" fn(DevicePtr, *const c_void, usize) -> CudaResult,
        download: unsafe extern "C" fn(*mut c_void, DevicePtr, usize) -> CudaResult,
        memset: unsafe extern "C" fn(DevicePtr, u8, usize) -> CudaResult,
        module_load: unsafe extern "C" fn(*mut *mut c_void, *const c_void) -> CudaResult,
        module_unload: unsafe extern "C" fn(*mut c_void) -> CudaResult,
        module_function:
            unsafe extern "C" fn(*mut *mut c_void, *mut c_void, *const c_char) -> CudaResult,
        launch: unsafe extern "C" fn(
            *mut c_void,
            u32,
            u32,
            u32,
            u32,
            u32,
            u32,
            u32,
            *mut c_void,
            *mut *mut c_void,
            *mut *mut c_void,
        ) -> CudaResult,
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
                    device_count: symbol(&library, b"cuDeviceGetCount\0")?,
                    device_name: symbol(&library, b"cuDeviceGetName\0")?,
                    device_capability: symbol(&library, b"cuDeviceComputeCapability\0")?,
                    retain: symbol(&library, b"cuDevicePrimaryCtxRetain\0")?,
                    set_current: symbol(&library, b"cuCtxSetCurrent\0")?,
                    alloc: symbol(&library, b"cuMemAlloc_v2\0")?,
                    free: symbol(&library, b"cuMemFree_v2\0")?,
                    alloc_host: symbol(&library, b"cuMemHostAlloc\0")?,
                    free_host: symbol(&library, b"cuMemFreeHost\0")?,
                    upload: symbol(&library, b"cuMemcpyHtoD_v2\0")?,
                    download: symbol(&library, b"cuMemcpyDtoH_v2\0")?,
                    memset: symbol(&library, b"cuMemsetD8_v2\0")?,
                    module_load: symbol(&library, b"cuModuleLoadData\0")?,
                    module_unload: symbol(&library, b"cuModuleUnload\0")?,
                    module_function: symbol(&library, b"cuModuleGetFunction\0")?,
                    launch: symbol(&library, b"cuLaunchKernel\0")?,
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

    struct CudaModule<'a> {
        driver: &'a Driver,
        handle: *mut c_void,
    }

    impl<'a> CudaModule<'a> {
        fn load(driver: &'a Driver, ptx: &CString) -> Result<Self, String> {
            let mut handle = ptr::null_mut();
            // SAFETY: `ptx` is a NUL-terminated module and remains live through load.
            Driver::check(
                unsafe { (driver.module_load)(&mut handle, ptx.as_ptr().cast()) },
                "R11 module load",
            )?;
            if handle.is_null() {
                return Err("CUDA returned a null R11 module".to_owned());
            }
            Ok(Self { driver, handle })
        }

        fn function(&self) -> Result<*mut c_void, String> {
            let mut function = ptr::null_mut();
            // SAFETY: this module contains the exact `r11_steps` entry and the
            // output slot is exclusively borrowed for the driver call.
            Driver::check(
                unsafe {
                    (self.driver.module_function)(&mut function, self.handle, c"r11_steps".as_ptr())
                },
                "R11 function lookup",
            )?;
            if function.is_null() {
                return Err("CUDA returned a null R11 function".to_owned());
            }
            Ok(function)
        }

        fn release(&mut self) -> Result<(), String> {
            if self.handle.is_null() {
                return Ok(());
            }
            // SAFETY: the handle came from this driver's successful module load.
            Driver::check(
                unsafe { (self.driver.module_unload)(self.handle) },
                "R11 module unload",
            )?;
            self.handle = ptr::null_mut();
            Ok(())
        }
    }

    impl Drop for CudaModule<'_> {
        fn drop(&mut self) {
            let _ = self.release();
        }
    }

    struct DeviceAllocation<'a> {
        driver: &'a Driver,
        pointer: DevicePtr,
    }

    impl<'a> DeviceAllocation<'a> {
        fn allocate(driver: &'a Driver, bytes: usize, operation: &str) -> Result<Self, String> {
            let mut pointer = 0;
            // SAFETY: the selected CUDA context is current and the output pointer
            // is exclusively borrowed for the driver allocation.
            Driver::check(unsafe { (driver.alloc)(&mut pointer, bytes) }, operation)?;
            if pointer == 0 {
                return Err(format!("CUDA returned a null {operation}"));
            }
            Ok(Self { driver, pointer })
        }

        fn release(&mut self, operation: &str) -> Result<(), String> {
            if self.pointer == 0 {
                return Ok(());
            }
            // SAFETY: this owner holds the live allocation returned by cuMemAlloc.
            Driver::check(unsafe { (self.driver.free)(self.pointer) }, operation)?;
            self.pointer = 0;
            Ok(())
        }
    }

    impl Drop for DeviceAllocation<'_> {
        fn drop(&mut self) {
            let _ = self.release("device allocation cleanup");
        }
    }

    struct R11Buffers<'a> {
        source: HostBuffer,
        result: HostBuffer,
        input_device: DeviceAllocation<'a>,
        output_device: DeviceAllocation<'a>,
    }

    impl<'a> R11Buffers<'a> {
        fn allocate(
            driver: &'a Driver,
            parents: &[u32],
            input_bytes: usize,
            output_bytes: usize,
            pinned: bool,
        ) -> Result<Self, String> {
            let mut source = HostBuffer::allocate(driver, input_bytes, pinned)?;
            for (chunk, parent) in source.bytes().chunks_exact_mut(4).zip(parents) {
                chunk.copy_from_slice(&parent.to_le_bytes());
            }
            let result = HostBuffer::allocate(driver, output_bytes, pinned)?;
            let input_device =
                DeviceAllocation::allocate(driver, input_bytes, "R11 input allocation")?;
            let output_device =
                DeviceAllocation::allocate(driver, output_bytes, "R11 output allocation")?;
            Ok(Self {
                source,
                result,
                input_device,
                output_device,
            })
        }

        fn release(&mut self) -> Result<(), String> {
            let input = self.input_device.release("R11 input free");
            let output = self.output_device.release("R11 output free");
            match (input, output) {
                (Ok(()), Ok(())) => Ok(()),
                (Err(input), Ok(())) => Err(input),
                (Ok(()), Err(output)) => Err(output),
                (Err(input), Err(output)) => Err(format!("{input}; {output}")),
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
                // SAFETY: pointer came from cuMemHostAlloc and is freed exactly
                // once. The synchronous HtoD call returns after it is done
                // reading pinned host memory, and DtoH returns after the copy
                // completes, so neither call retains this pointer on return.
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
        selected_name: &str,
        selected_capability: (i32, i32),
    ) -> Result<(), String> {
        let words_per_group = bytes_per_group / std::mem::size_of::<u32>();
        let ptx = CString::new(
        ".version 7.0\n.target sm_80\n.address_size 64\n.visible .entry copy_words(.param .u64 A,.param .u64 B,.param .u32 N,.param .u32 P){.reg .pred %p;.reg .u32 %i,%lane,%t;.reg .u64 %a,%b,%d;mov.u32 %i,%ctaid.x;mov.u32 %lane,%tid.x;mad.lo.u32 %i,%i,256,%lane;ld.param.u32 %t,[N];setp.ge.u32 %p,%i,%t;@%p bra END;ld.param.u64 %a,[A];ld.param.u64 %b,[B];mul.wide.u32 %d,%i,4;add.u64 %a,%a,%d;add.u64 %b,%b,%d;ld.global.u32 %t,[%a];st.global.u32 [%b],%t;END: ret;}\n",
    )
    .map_err(|error| error.to_string())?;
        let device = fsl_gpu::GpuDevice::probe()
            .map_err(|error| format!("{endpoint} public dispatch device: {error}"))?;
        let public_capability = device.capability();
        if (public_capability.major, public_capability.minor) != selected_capability {
            return Err(format!(
                "{endpoint} public dispatch selected capability {:?}, expected {:?}",
                public_capability, selected_capability
            ));
        }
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
        println!("public_dispatch_control gpu_ordinal=0 gpu_name={selected_name:?} compute_capability={}.{} endpoint={endpoint} total_bytes={return_bytes} bytes_each_direction={} calls_each_direction={groups} bytes_per_call={bytes_per_group} route=fsl-gpu::PreparedU32Kernel kernel=synthetic_identity_copy pageable=true exact_parity=true total_synchronous_api_dispatch_elapsed_us={elapsed:.3}", selected_capability.0, selected_capability.1, bytes_per_group * groups);
        Ok(())
    }

    const R11_RING_WIDTH: u32 = 11;
    const R11_PARENT_COUNT: usize = 440_484;
    const R11_SUCCESSOR_COUNT: usize = R11_PARENT_COUNT * R11_RING_WIDTH as usize;
    const R11_OUTPUT_POISON: u8 = 0xa5;
    const R11_INPUT_POISON: u8 = 0x5a;

    fn r11_next(rank: u32, cell: usize) -> u32 {
        let mut digits = [0_u32; R11_RING_WIDTH as usize];
        let mut remainder = rank;
        for digit in &mut digits {
            *digit = remainder % 4;
            remainder /= 4;
        }
        assert_eq!(remainder, 0, "R11 rank exceeds the eleven-cell ring");
        let selected = &mut digits[cell];
        *selected = (*selected + 1) % 4;
        digits
            .into_iter()
            .rev()
            .fold(0, |repacked, digit| repacked * 4 + digit)
    }

    fn r11_parents() -> Vec<u32> {
        let mut parents = Vec::with_capacity(R11_PARENT_COUNT);
        r11_level(&mut parents, R11_RING_WIDTH, 16, 0);
        assert_eq!(parents.len(), R11_PARENT_COUNT);
        parents
    }

    fn r11_level(parents: &mut Vec<u32>, digits: u32, sum: u32, rank: u32) {
        if digits == 0 {
            parents.push(rank);
            return;
        }
        for digit in sum.saturating_sub(3 * (digits - 1))..=sum.min(3) {
            r11_level(parents, digits - 1, sum - digit, rank * 4 + digit);
        }
    }

    fn r11_reference_bytes(parents: &[u32]) -> Vec<u8> {
        let mut output = Vec::with_capacity(R11_SUCCESSOR_COUNT * size_of::<u32>());
        for cell in 0..R11_RING_WIDTH as usize {
            for &parent in parents {
                output.extend_from_slice(&r11_next(parent, cell).to_le_bytes());
            }
        }
        output
    }

    fn r11_ptx() -> Result<CString, String> {
        CString::new(
            ".version 7.0\n.target sm_80\n.address_size 64\n\
.visible .entry r11_steps(.param .u64 A,.param .u64 B,.param .u32 N){\
.reg .pred %p; .reg .u32 %i,%n,%rank,%cell,%bit,%tmp,%word; .reg .u64 %a,%o,%d;\
mov.u32 %i,%ctaid.x; mov.u32 %tmp,%tid.x; mad.lo.u32 %i,%i,256,%tmp;\
ld.param.u32 %n,[N]; setp.ge.u32 %p,%i,%n; @%p bra END;\
ld.param.u64 %a,[A]; ld.param.u64 %o,[B]; mul.wide.u32 %d,%i,4;\
add.u64 %a,%a,%d; ld.global.u32 %rank,[%a]; mov.u32 %cell,0;\
ACTION: mov.u32 %bit,1; shl.b32 %tmp,%cell,1; shl.b32 %bit,%bit,%tmp;\
and.b32 %tmp,%rank,%bit; shl.b32 %tmp,%tmp,1; or.b32 %tmp,%tmp,%bit;\
xor.b32 %tmp,%rank,%tmp; mul.lo.u32 %word,%cell,%n; add.u32 %word,%word,%i;\
mul.wide.u32 %d,%word,4; add.u64 %d,%o,%d; st.global.u32 [%d],%tmp;\
add.u32 %cell,%cell,1; setp.lt.u32 %p,%cell,11; @%p bra ACTION;\
END: ret; }\n",
        )
        .map_err(|error| error.to_string())
    }

    fn create_r11_artifact_dir() -> Result<PathBuf, String> {
        let timestamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|error| format!("read R11 artifact timestamp: {error}"))?
            .as_nanos();
        let directory =
            std::env::temp_dir().join(format!("res112-r11-{}-{timestamp}", std::process::id()));
        std::fs::create_dir(&directory)
            .map_err(|error| format!("create isolated R11 artifact directory: {error}"))?;
        Ok(directory)
    }

    fn write_r11_artifacts(
        directory: &Path,
        parents: &[u32],
        reference: &[u8],
    ) -> Result<(), String> {
        let mut input = Vec::with_capacity(parents.len() * size_of::<u32>());
        for parent in parents {
            input.extend_from_slice(&parent.to_le_bytes());
        }
        std::fs::write(directory.join("input-parents-le-u32.bin"), input)
            .map_err(|error| format!("write R11 input artifact: {error}"))?;
        std::fs::write(
            directory.join("reference-action-major-le-u32.bin"),
            reference,
        )
        .map_err(|error| format!("write R11 reference artifact: {error}"))
    }

    fn r11_sample(
        driver: &Driver,
        function: *mut c_void,
        buffers: &mut R11Buffers<'_>,
        count: u32,
        blocks: u32,
        reference: &[u8],
        memory: &str,
        repetition: usize,
        warmup: bool,
    ) -> Result<(f64, f64, f64, f64), String> {
        let input_bytes = buffers.source.bytes().len();
        let output_bytes = reference.len();
        Driver::check(
            unsafe { (driver.memset)(buffers.input_device.pointer, R11_INPUT_POISON, input_bytes) },
            "R11 device input poison",
        )?;
        Driver::check(
            unsafe {
                (driver.memset)(
                    buffers.output_device.pointer,
                    R11_OUTPUT_POISON,
                    output_bytes,
                )
            },
            "R11 device output poison",
        )?;
        Driver::check(
            unsafe { (driver.synchronize)() },
            "R11 input/output poison synchronize",
        )?;
        buffers.result.bytes().fill(R11_OUTPUT_POISON);

        let full_start = Instant::now();
        let upload_start = Instant::now();
        // SAFETY: the device allocation covers the source bytes and the host
        // allocation stays live until the synchronous upload and wait finish.
        Driver::check(
            unsafe {
                (driver.upload)(
                    buffers.input_device.pointer,
                    buffers.source.const_pointer().cast(),
                    input_bytes,
                )
            },
            "R11 upload",
        )?;
        Driver::check(unsafe { (driver.synchronize)() }, "R11 upload synchronize")?;
        let upload_us = elapsed_us(upload_start);

        let launch_start = Instant::now();
        let mut input_device = buffers.input_device.pointer;
        let mut output_device = buffers.output_device.pointer;
        let mut item_count = count;
        let mut arguments = [
            (&mut input_device as *mut DevicePtr).cast(),
            (&mut output_device as *mut DevicePtr).cast(),
            (&mut item_count as *mut u32).cast(),
        ];
        // SAFETY: `r11_steps` has the three-argument ABI above; each active
        // lane reads one parent and writes its 11 action-major output words.
        Driver::check(
            unsafe {
                (driver.launch)(
                    function,
                    blocks,
                    1,
                    1,
                    256,
                    1,
                    1,
                    0,
                    ptr::null_mut(),
                    arguments.as_mut_ptr(),
                    ptr::null_mut(),
                )
            },
            "R11 kernel launch",
        )?;
        Driver::check(unsafe { (driver.synchronize)() }, "R11 kernel synchronize")?;
        let launch_wait_us = elapsed_us(launch_start);

        let download_start = Instant::now();
        // SAFETY: the result and device output allocations cover the complete
        // output range and remain live through the synchronous copy.
        Driver::check(
            unsafe {
                (driver.download)(
                    buffers.result.mut_pointer().cast(),
                    buffers.output_device.pointer,
                    output_bytes,
                )
            },
            "R11 download",
        )?;
        Driver::check(
            unsafe { (driver.synchronize)() },
            "R11 download synchronize",
        )?;
        let download_us = elapsed_us(download_start);
        let full_return_us = elapsed_us(full_start);

        if buffers.result.bytes() != reference {
            let mismatch = buffers
                .result
                .bytes()
                .chunks_exact(4)
                .zip(reference.chunks_exact(4))
                .position(|(actual, expected)| actual != expected)
                .unwrap_or(0);
            return Err(format!(
                "R11 {memory} sample {repetition} output differs at action-major word {mismatch}"
            ));
        }
        println!(
            "r11_sample host={memory} repetition={repetition} warmup={warmup} upload_us={upload_us:.3} launch_wait_us={launch_wait_us:.3} download_us={download_us:.3} full_return_us={full_return_us:.3} parity=true overwritten_bytes={output_bytes}"
        );
        Ok((upload_us, launch_wait_us, download_us, full_return_us))
    }

    fn r11_full_return_control(driver: &Driver, gpu_name: &str) -> Result<(), String> {
        let parents = r11_parents();
        let reference = r11_reference_bytes(&parents);
        let input_bytes = parents
            .len()
            .checked_mul(size_of::<u32>())
            .ok_or_else(|| "R11 input byte length overflow".to_owned())?;
        let output_bytes = reference.len();
        let count = u32::try_from(parents.len())
            .map_err(|_| "R11 parent count exceeds CUDA u32 ABI".to_owned())?;
        let blocks = count.div_ceil(256);
        let artifact_directory = create_r11_artifact_dir()?;
        write_r11_artifacts(&artifact_directory, &parents, &reference)?;

        let ptx = r11_ptx()?;
        let mut module = CudaModule::load(driver, &ptx)?;
        let function = module.function()?;
        let mut pageable =
            R11Buffers::allocate(driver, &parents, input_bytes, output_bytes, false)?;
        let mut pinned = R11Buffers::allocate(driver, &parents, input_bytes, output_bytes, true)?;

        println!(
            "r11_control invocation=\"cargo run -p fsl-gpu --example res112-riser_transfer --profile benchmark -- --r11\" gpu_name={gpu_name:?} ring_width={R11_RING_WIDTH} digit_domain=0..3 parent_digit_sum=16 parents={} successors_per_parent={} output_order=action-major input_bytes={input_bytes} output_words={R11_SUCCESSOR_COUNT} output_bytes={output_bytes} warmups_per_mode=2 measured_per_mode=11 order=alternating artifact_staging={artifact_directory:?}",
            parents.len(), R11_RING_WIDTH
        );

        let mut pageable_samples = Vec::with_capacity(11);
        let mut pinned_samples = Vec::with_capacity(11);
        for warmup in 0..2 {
            r11_sample(
                driver,
                function,
                &mut pageable,
                count,
                blocks,
                &reference,
                "pageable",
                warmup,
                true,
            )?;
            r11_sample(
                driver,
                function,
                &mut pinned,
                count,
                blocks,
                &reference,
                "pinned",
                warmup,
                true,
            )?;
        }
        for repetition in 0..11 {
            let order = if repetition % 2 == 0 {
                ["pageable", "pinned"]
            } else {
                ["pinned", "pageable"]
            };
            for memory in order {
                let (buffers, samples) = if memory == "pageable" {
                    (&mut pageable, &mut pageable_samples)
                } else {
                    (&mut pinned, &mut pinned_samples)
                };
                samples.push(r11_sample(
                    driver, function, buffers, count, blocks, &reference, memory, repetition, false,
                )?);
            }
        }

        for (memory, samples) in [
            ("pageable", pageable_samples.as_slice()),
            ("pinned", pinned_samples.as_slice()),
        ] {
            let mut upload: Vec<_> = samples.iter().map(|sample| sample.0).collect();
            let mut launch_wait: Vec<_> = samples.iter().map(|sample| sample.1).collect();
            let mut download: Vec<_> = samples.iter().map(|sample| sample.2).collect();
            let mut full_return: Vec<_> = samples.iter().map(|sample| sample.3).collect();
            println!(
                "r11_median host={memory} samples=11 upload_us={:.3} launch_wait_us={:.3} download_us={:.3} full_return_us={:.3} parity=true order=alternating",
                median(&mut upload),
                median(&mut launch_wait),
                median(&mut download),
                median(&mut full_return),
            );
        }

        std::fs::write(
            artifact_directory.join("observed-pageable-action-major-le-u32.bin"),
            pageable.result.bytes(),
        )
        .map_err(|error| format!("write pageable R11 output artifact: {error}"))?;
        std::fs::write(
            artifact_directory.join("observed-pinned-action-major-le-u32.bin"),
            pinned.result.bytes(),
        )
        .map_err(|error| format!("write pinned R11 output artifact: {error}"))?;

        let pageable_free = pageable.release();
        let pinned_free = pinned.release();
        match (pageable_free, pinned_free) {
            (Ok(()), Ok(())) => {}
            (Err(pageable), Ok(())) => return Err(pageable),
            (Ok(()), Err(pinned)) => return Err(pinned),
            (Err(pageable), Err(pinned)) => return Err(format!("{pageable}; {pinned}")),
        }
        module.release()?;
        println!("r11_artifacts_complete path={artifact_directory:?}");
        Ok(())
    }

    pub(super) fn run(run_r11: bool) -> Result<(), String> {
        let driver = Driver::load()?;
        // SAFETY: cuInit is process-global initialization and accepts zero flags.
        Driver::check(unsafe { (driver.init)(0) }, "initialization")?;
        let mut device_count = 0;
        // SAFETY: the driver writes one i32 count to this live, exclusive slot.
        Driver::check(
            unsafe { (driver.device_count)(&mut device_count) },
            "visible device count",
        )?;
        if device_count != 1 {
            return Err(format!(
                "expected exactly one visible CUDA device, found {device_count}"
            ));
        }
        let mut name = [0 as c_char; 256];
        // SAFETY: device ordinal 0 is visible and `name` provides 256 writable bytes.
        Driver::check(
            unsafe { (driver.device_name)(name.as_mut_ptr(), name.len() as i32, 0) },
            "visible device name",
        )?;
        // SAFETY: cuDeviceGetName returned a NUL-terminated name in this array.
        let gpu_name = unsafe { CStr::from_ptr(name.as_ptr()) }
            .to_string_lossy()
            .into_owned();
        let (mut major, mut minor) = (0, 0);
        // SAFETY: the driver writes the compute capability of visible ordinal 0.
        Driver::check(
            unsafe { (driver.device_capability)(&mut major, &mut minor, 0) },
            "visible device capability",
        )?;
        println!("selected_gpu ordinal=0 name={gpu_name:?} compute_capability={major}.{minor} visible_devices=1");
        let mut context = ptr::null_mut();
        // SAFETY: ordinal 0 was confirmed as the only visible device; `context`
        // is a live exclusive out-pointer for a retained primary context.
        Driver::check(
            unsafe { (driver.retain)(&mut context, 0) },
            "primary context retain",
        )?;
        // SAFETY: the retained context belongs to this process and is made
        // current on the same thread that owns all following driver calls.
        Driver::check(
            unsafe { (driver.set_current)(context) },
            "set current context",
        )?;

        if run_r11 {
            r11_full_return_control(&driver, &gpu_name)?;
        }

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
                &gpu_name,
                (major, minor),
            )?;
            for pinned in [false, true] {
                let mut source = HostBuffer::allocate(&driver, bytes_each_direction, pinned)?;
                let mut result = HostBuffer::allocate(&driver, bytes_each_direction, pinned)?;
                let poison = vec![0xa5_u8; bytes_each_direction];
                let mut device = 0;
                // SAFETY: the selected context is current; the out-pointer is
                // exclusive and the positive allocation size is bounded by the
                // already checked transfer shape.
                Driver::check(
                    unsafe { (driver.alloc)(&mut device, bytes_each_direction) },
                    "device allocation",
                )?;
                // SAFETY: `device` owns `bytes_each_direction` bytes and the
                // initialized source allocation is live for the whole copy.
                Driver::check(
                    unsafe {
                        (driver.upload)(device, source.const_pointer().cast(), bytes_each_direction)
                    },
                    "warm upload",
                )?;
                // SAFETY: the selected context is current; this synchronization
                // completes the warm upload before the source is rewritten.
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
                        // SAFETY: `offset + bytes_per_call <= bytes_each_direction`
                        // for every group; source and device allocation remain live.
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
                    // SAFETY: the selected context remains current; sync waits
                    // for every upload before the D2H measurement begins.
                    Driver::check(unsafe { (driver.synchronize)() }, "upload synchronize")?;
                    h2d.push(elapsed_us(start));

                    result.bytes().fill(0);
                    let start = Instant::now();
                    for group in 0..calls_per_direction {
                        let offset = group * bytes_per_call;
                        // SAFETY: the destination segment is uniquely borrowed
                        // and within its allocation; the corresponding device
                        // segment was initialized by the preceding uploads.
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
                    // SAFETY: all submitted downloads target `result`; sync
                    // completes them before host-side parity reads below.
                    Driver::check(unsafe { (driver.synchronize)() }, "download synchronize")?;
                    d2h.push(elapsed_us(start));
                    if result.bytes() != expected {
                        return Err(format!(
                            "{endpoint} {} download changed sample {sample}",
                            if pinned { "pinned" } else { "pageable" }
                        ));
                    }

                    // SAFETY: poison covers the full live device allocation and
                    // its host source remains immutably available until sync.
                    Driver::check(
                        unsafe {
                            (driver.upload)(device, poison.as_ptr().cast(), bytes_each_direction)
                        },
                        "full-return device poison",
                    )?;
                    // SAFETY: the selected context is current and this waits for
                    // the poisoning upload before the measured round trip.
                    Driver::check(
                        unsafe { (driver.synchronize)() },
                        "full-return poison synchronize",
                    )?;
                    result.bytes().fill(0);
                    let start = Instant::now();
                    for group in 0..calls_per_direction {
                        let offset = group * bytes_per_call;
                        // SAFETY: source and device ranges are live and the
                        // offset segment lies within both allocations.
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
                        // SAFETY: result has exclusive access, the device segment
                        // was just written, and both offsets are in bounds.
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
                    // SAFETY: synchronization completes every upload/download
                    // before parity reads or later device reuse/free.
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
                // SAFETY: this thread's context is current and the previous
                // synchronization completed all work using this allocation.
                Driver::check(unsafe { (driver.free)(device) }, "device free")?;
            }
        }
        Ok(())
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn main() -> Result<(), String> {
    let arguments: Vec<_> = std::env::args().skip(1).collect();
    let run_r11 = match arguments.as_slice() {
        [] => false,
        [argument] if argument == "--r11" => true,
        _ => return Err("usage: res112-riser_transfer [--r11]".to_owned()),
    };
    linux::run(run_r11)
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn main() {
    eprintln!("RES-112 CUDA transfer control is supported only on Linux x86-64");
}
