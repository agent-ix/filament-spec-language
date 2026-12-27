// SPDX-License-Identifier: AGPL-3.0-or-later
//! Standalone CPU and CUDA comparison for compact, independent seeded walks.

use std::error::Error;
use std::hint::black_box;
use std::mem::size_of_val;
use std::time::{Duration, Instant};

use filament_exact::Cancel;
use fsl_gpu::{GpuDevice, GpuError, PreparedU32Kernel, U32Launch};
use ix_trace_rs::implements;
use rayon::prelude::*;

mod ptx;

const CELLS: u32 = 8;
const CELL_MASK: u32 = CELLS - 1;
const VIOLATION_FLAG: u32 = 1 << (CELLS * 2);
const MAX_STEPS: u32 = 4_096;
const CPU_TILE: usize = 32;
const MAX_CHUNK_TILES: usize = 64;
const ROUNDS: usize = 11;
const WARMUPS: usize = 2;
const CASES: [(u32, u32); 6] = [
    (128, 64),
    (1_440, 64),
    (99_939, 64),
    (128, 1_024),
    (1_440, 1_024),
    (99_939, 1_024),
];

#[inline]
fn next(random: &mut u32, state: &mut u32, violation: &mut u32) {
    *random ^= *random << 13;
    *random ^= *random >> 17;
    *random ^= *random << 5;
    let bit = 1 << (2 * (*random & CELL_MASK));
    *state ^= bit | ((*state & bit) << 1);
    *violation |= u32::from(*state & 3 == 3) * VIOLATION_FLAG;
}

#[implements("FR-1072-AC-5")]
fn cpu_batch(seeds: &[u32], output: &mut [u32], steps: u32) {
    let mut input_tiles = seeds.chunks_exact(CPU_TILE);
    let mut output_tiles = output.chunks_exact_mut(CPU_TILE);
    for (input, output) in input_tiles.by_ref().zip(output_tiles.by_ref()) {
        let mut random = [0; CPU_TILE];
        random.copy_from_slice(input);
        let mut state = [0; CPU_TILE];
        let mut violation = [0; CPU_TILE];
        for _ in 0..steps {
            for lane in 0..CPU_TILE {
                next(&mut random[lane], &mut state[lane], &mut violation[lane]);
            }
        }
        for (word, (state, violation)) in output.iter_mut().zip(state.into_iter().zip(violation)) {
            *word = state | violation;
        }
    }
    for (&seed, word) in input_tiles
        .remainder()
        .iter()
        .zip(output_tiles.into_remainder())
    {
        let (mut random, mut state, mut violation) = (seed, 0, 0);
        for _ in 0..steps {
            next(&mut random, &mut state, &mut violation);
        }
        *word = state | violation;
    }
}

fn gpu_batch(
    kernel: &mut PreparedU32Kernel,
    seeds: &[u32],
    steps: u32,
) -> Result<Vec<u32>, GpuError> {
    let items = u32::try_from(seeds.len()).map_err(|_| fsl_gpu::InvalidLaunch::SizeOverflow)?;
    let max_device_bytes = size_of_val(seeds)
        .checked_mul(2)
        .ok_or(fsl_gpu::InvalidLaunch::SizeOverflow)?;
    kernel.dispatch(
        seeds,
        U32Launch {
            items,
            output_words: seeds.len(),
            parameter: steps,
        },
        max_device_bytes,
        &Cancel::new(),
    )
}

fn parallel_batch(pool: &rayon::ThreadPool, seeds: &[u32], output: &mut [u32], steps: u32) {
    let tiles = seeds.len().div_ceil(CPU_TILE);
    let chunk = tiles
        .div_ceil(pool.current_num_threads())
        .clamp(1, MAX_CHUNK_TILES)
        * CPU_TILE;
    pool.install(|| {
        output
            .par_chunks_mut(chunk)
            .zip(seeds.par_chunks(chunk))
            .for_each(|(output, input)| cpu_batch(input, output, steps));
    });
}

fn check_qualification(
    pool: &rayon::ThreadPool,
    mut kernel: Option<&mut PreparedU32Kernel>,
) -> Result<(), GpuError> {
    let length =
        u32::try_from(CPU_TILE * MAX_CHUNK_TILES + 1).expect("the fixture fits the launch ABI");
    let mut seeds: Vec<u32> = (0..length).collect();
    let last = seeds.len() - 1;
    seeds[last] = 0;
    let mut serial = vec![u32::MAX; seeds.len()];
    let mut parallel = serial.clone();
    for (steps, expected) in [(0, 0), (3, VIOLATION_FLAG | 3), (4, VIOLATION_FLAG)] {
        cpu_batch(&seeds, &mut serial, steps);
        parallel_batch(pool, &seeds, &mut parallel, steps);
        assert_eq!(serial[0], expected);
        assert_eq!(serial[last], expected);
        if steps > 0 {
            assert!(serial.iter().any(|&word| word != expected));
        }
        assert_eq!(parallel, serial);
        if let Some(kernel) = kernel.as_deref_mut() {
            assert_eq!(gpu_batch(kernel, &seeds, steps)?, serial);
        }
    }
    Ok(())
}

fn median(samples: &mut [Duration]) -> Duration {
    samples.sort_unstable();
    samples[samples.len() / 2]
}

fn open_gpu() -> Result<Option<PreparedU32Kernel>, Box<dyn Error>> {
    match GpuDevice::probe() {
        Ok(device) => Ok(Some(ptx::prepare(&device)?)),
        Err(GpuError::Unavailable(cause)) if std::env::var_os("FSL_GPU_REQUIRE_CUDA").is_none() => {
            eprintln!("CPU-only run: {cause}");
            Ok(None)
        }
        Err(error) => Err(error.into()),
    }
}

fn compare_case(
    pool: &rayon::ThreadPool,
    mut kernel: Option<&mut PreparedU32Kernel>,
    items: u32,
    steps: u32,
) -> Result<(), Box<dyn Error>> {
    let seeds: Vec<u32> = (1..=items)
        .map(|id| id.wrapping_mul(0x9e37_79b9).wrapping_add(7))
        .collect();
    let mut serial = vec![0; seeds.len()];
    let mut parallel = vec![0; seeds.len()];
    let mut serial_times = Vec::with_capacity(ROUNDS);
    let mut parallel_times = Vec::with_capacity(ROUNDS);
    let mut device_times = Vec::with_capacity(ROUNDS);

    for iteration in 0..WARMUPS + ROUNDS {
        let start = Instant::now();
        cpu_batch(black_box(&seeds), black_box(&mut serial), steps);
        let serial_time = start.elapsed();
        let start = Instant::now();
        parallel_batch(pool, &seeds, &mut parallel, steps);
        let parallel_time = start.elapsed();
        assert_eq!(serial, parallel);

        if let Some(kernel) = kernel.as_deref_mut() {
            let start = Instant::now();
            let result = gpu_batch(kernel, &seeds, steps)?;
            let device_time = start.elapsed();
            assert_eq!(serial, result);
            if iteration >= WARMUPS {
                device_times.push(device_time);
            }
        }
        if iteration >= WARMUPS {
            serial_times.push(serial_time);
            parallel_times.push(parallel_time);
        }
    }

    let serial = median(&mut serial_times).as_secs_f64() * 1e6;
    let parallel = median(&mut parallel_times).as_secs_f64() * 1e6;
    if device_times.is_empty() {
        println!(
            "{steps:>5} {items:>8} {serial:>12.3} {parallel:>12.3} {:>12} {:>10}",
            "-", "-"
        );
    } else {
        let gpu = median(&mut device_times).as_secs_f64() * 1e6;
        let speedup = serial.min(parallel) / gpu;
        println!(
            "{steps:>5} {items:>8} {serial:>12.3} {parallel:>12.3} {gpu:>12.3} {speedup:>9.2}x"
        );
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build()?;
    let start = Instant::now();
    let mut kernel = open_gpu()?;
    if kernel.is_some() {
        println!("cuda_prepare_us={:.3}", start.elapsed().as_secs_f64() * 1e6);
    }
    check_qualification(&pool, kernel.as_mut())?;
    println!("steps    items    serial_us       cpu4_us       cuda_us    speedup");
    for (items, steps) in CASES {
        compare_case(&pool, kernel.as_mut(), items, steps)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1072-AC-5")]
    fn ordered_walks_preserve_endpoints_and_visited_verdicts() {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(4)
            .build()
            .expect("build the four-worker CPU reference");
        let mut kernel = open_gpu().expect("probe and prepare the optional GPU oracle");
        check_qualification(&pool, kernel.as_mut()).expect("all admitted paths agree");
    }
}
