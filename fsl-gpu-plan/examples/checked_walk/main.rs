// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end diagnostic for packed endpoints and visit flags of a checked ring.
//! Both backends draw on the host with FSL's public weighted-choice API,
//! which prepares the weights for each draw.

use std::error::Error;
use std::mem::size_of_val;
use std::time::{Duration, Instant};

use filament_exact::{Bounds, Cancel, Integer, Rational, StorageBudget};
use filament_semantic_value::selection::DefinitionRef;
use fsl_bench::mc::ring;
use fsl_bench::route;
use fsl_bench::world::{World, AMPLE};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{weighted_choice, ChoicePoint};
use fsl_gpu::{GpuDevice, GpuError, PreparedU32Kernel, U32Launch};
use rayon::{prelude::*, ThreadPool, ThreadPoolBuilder};

mod model;
mod ptx;

use model::Ring;

const SEED: u64 = 7;
const STATE_MASK: u32 = 0b11;
const HIT_STATE: u32 = 0b11;
const VISITED: u32 = 1 << 2;
const CHOICE_SHIFT: u32 = 3;
const CHUNK_STEPS: usize = (u32::BITS - CHOICE_SHIFT) as usize;
const WORKER_CHUNK: usize = 64;
const WORKERS: usize = 4;
const ROUNDS: usize = 3;

fn state_word(word: u32, endpoint: u32) -> u32 {
    (word & VISITED) | endpoint | (u32::from(endpoint == HIT_STATE) * VISITED)
}

struct Draws {
    bounds: Bounds,
    storage: StorageBudget,
    weights: [Rational; 2],
}

impl Draws {
    fn new() -> Self {
        let bounds = route::bounds(AMPLE);
        let storage = route::builder();
        let one = Integer::one();
        let unit = || {
            Rational::from_parts(&one, &one, &bounds, &storage)
                .expect("unit weights admit under the benchmark budget")
        };
        let weights = [unit(), unit()];
        Self {
            bounds,
            storage,
            weights,
        }
    }

    fn choice(&self, trace: usize, step: usize) -> u32 {
        let choice = weighted_choice(
            ChoicePoint {
                seed: SEED,
                trace: trace as u64,
                step: step as u64,
                choice: 0,
            },
            &self.weights,
            &self.bounds,
            &self.storage,
        )
        .expect("the two unit weights admit every draw under the benchmark budget");
        choice as u32
    }
}

fn cpu_walk(pool: &ThreadPool, ring: &Ring, items: usize, steps: usize) -> Vec<u32> {
    let mut words = vec![0; items];
    pool.install(|| {
        words
            .par_chunks_mut(WORKER_CHUNK)
            .enumerate()
            .for_each_init(Draws::new, |draws, (chunk, words)| {
                for (within, word) in words.iter_mut().enumerate() {
                    let trace = chunk * WORKER_CHUNK + within;
                    for step in 0..steps {
                        let endpoint = ring.rows[(*word & STATE_MASK) as usize]
                            [draws.choice(trace, step) as usize];
                        *word = state_word(*word, endpoint);
                    }
                }
            });
    });
    words
}

fn gpu_walk(
    pool: &ThreadPool,
    kernel: &mut PreparedU32Kernel,
    items: usize,
    steps: usize,
) -> Result<(Vec<u32>, Duration), GpuError> {
    let mut words = vec![0; items];
    let mut dispatch_time = Duration::ZERO;
    let cancel = Cancel::new();
    for first_step in (0..steps.max(1)).step_by(CHUNK_STEPS) {
        let count = (steps - first_step).min(CHUNK_STEPS);
        pool.install(|| {
            words
                .par_chunks_mut(WORKER_CHUNK)
                .enumerate()
                .for_each_init(Draws::new, |draws, (chunk, words)| {
                    for (within, word) in words.iter_mut().enumerate() {
                        let trace = chunk * WORKER_CHUNK + within;
                        for bit in 0..count {
                            *word |= draws.choice(trace, first_step + bit)
                                << (bit as u32 + CHOICE_SHIFT);
                        }
                    }
                });
        });
        let before = Instant::now();
        words = kernel.dispatch(
            &words,
            U32Launch {
                items: u32::try_from(items).map_err(|_| fsl_gpu::InvalidLaunch::SizeOverflow)?,
                output_words: items,
                parameter: count as u32,
            },
            2 * size_of_val(words.as_slice()),
            &cancel,
        )?;
        dispatch_time += before.elapsed();
    }
    Ok((words, dispatch_time))
}

fn check_native(
    pool: &ThreadPool,
    mut kernel: Option<&mut PreparedU32Kernel>,
    ring: &Ring,
    system: &ModelSystem<'_>,
    sampler: &DefinitionRef,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<(), GpuError> {
    let cases = [
        (9, 0),
        (9, 1),
        (9, CHUNK_STEPS),
        (WORKER_CHUNK + 1, CHUNK_STEPS + 1),
        (9, 64),
    ];
    for (samples, steps) in cases {
        let expected = ring.native(system, sampler, samples, steps, ctx);
        assert_eq!(cpu_walk(pool, ring, samples, steps), expected);
        if let Some(kernel) = kernel.as_deref_mut() {
            assert_eq!(gpu_walk(pool, kernel, samples, steps)?.0, expected);
        }
    }
    let samples: usize = cases.iter().map(|(samples, _)| samples).sum();
    println!("Native endpoint and visited (1,1) agree on {samples} traces across five horizons (0 through 64 steps)");
    Ok(())
}

fn compare(
    pool: &ThreadPool,
    mut kernel: Option<&mut PreparedU32Kernel>,
    ring: &Ring,
    items: usize,
    steps: usize,
) -> Result<(), GpuError> {
    let mut cpu = [Duration::ZERO; ROUNDS];
    let mut gpu = cpu;
    let mut dispatch = cpu;

    for round in 0..ROUNDS {
        let before = Instant::now();
        let expected = cpu_walk(pool, ring, items, steps);
        cpu[round] = before.elapsed();
        if let Some(kernel) = kernel.as_deref_mut() {
            let before = Instant::now();
            let (actual, transfers_and_kernel) = gpu_walk(pool, kernel, items, steps)?;
            gpu[round] = before.elapsed();
            dispatch[round] = transfers_and_kernel;
            assert_eq!(
                actual, expected,
                "compare all endpoints and visit flags in trace order"
            );
        }
    }
    cpu.sort_unstable();
    let median = ROUNDS / 2;
    println!(
        "{items} traces × {steps} steps, four-worker Rust CPU {:?} median",
        cpu[median]
    );
    if kernel.is_some() {
        gpu.sort_unstable();
        dispatch.sort_unstable();
        println!("  CUDA {:?} median including choice generation, transfers and execution ({:?} for dispatch including transfers)",
            gpu[median], dispatch[median]);
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let cpu_only = std::env::args().skip(1).any(|arg| arg == "--cpu-only");
    let before = Instant::now();
    let world = World::build_with_context(&ring(2, 2, false, ""), &fsl_cst::ParserContext::new())?;
    let sampler = DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")?;
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let system = ModelSystem::new(world.simulation(), &mut ctx).expect("the checked ring admits");
    let ring = Ring::checked(&world, &system, &sampler, &mut ctx);
    println!(
        "Checked FSL ring setup and reachable table extraction {:?}",
        before.elapsed()
    );

    let pool = ThreadPoolBuilder::new().num_threads(WORKERS).build()?;
    let before = Instant::now();
    let mut kernel = if cpu_only {
        None
    } else {
        match GpuDevice::probe() {
            Ok(device) => Some(ptx::prepare(&device, &ring)?),
            Err(GpuError::Unavailable(cause))
                if std::env::var_os("FSL_GPU_REQUIRE_CUDA").is_none() =>
            {
                eprintln!("CPU-only run. CUDA unavailable ({cause})");
                None
            }
            Err(error) => return Err(error.into()),
        }
    };
    if kernel.is_some() {
        println!("CUDA device and ring kernel setup {:?}", before.elapsed());
    }
    check_native(&pool, kernel.as_mut(), &ring, &system, &sampler, &mut ctx)?;
    for (items, steps) in [(257, 64), (8_193, 128)] {
        compare(&pool, kernel.as_mut(), &ring, items, steps)?;
    }
    Ok(())
}
