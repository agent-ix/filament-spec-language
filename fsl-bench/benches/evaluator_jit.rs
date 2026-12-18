// SPDX-License-Identifier: AGPL-3.0-or-later
//! The JIT against the existing evaluator/kernel cases.

use criterion::{criterion_group, criterion_main, BatchSize, BenchmarkId, Criterion, Throughput};
use fsl_bench::kernel::{KernelCase, KernelKind, SIZES};
use fsl_eval::execution::PreparedEntries;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use std::hint::black_box;

fn evaluator_jit(c: &mut Criterion) {
    let objects = ObjectEnvironment::default();
    let mut group = c.benchmark_group("evaluator/jit");
    for kind in KernelKind::ALL {
        for size in SIZES {
            let case = KernelCase::new(kind, size);
            group.throughput(Throughput::Elements(case.operations));
            assert!(
                case.matches_rust_reference(&case.call(&objects)),
                "interpreter result differs from the Rust reference: {} size {}",
                kind.name(),
                size
            );
            let prepared = case
                .prepare_jit()
                .expect("the JIT prepares the selected kernel");
            eprintln!(
                "jit kernel={} size={} compile_work_units={} code_bytes={} unsupported={}",
                kind.name(),
                size,
                prepared.compile_work_units(),
                prepared.code_bytes(),
                prepared.unsupported().len(),
            );
            if prepared.unsupported().is_empty() {
                assert!(
                    case.matches_rust_reference(&case.call_jit(&prepared, &objects)),
                    "JIT result differs from the Rust reference: {} size {}",
                    kind.name(),
                    size
                );
            }
            group.bench_function(
                BenchmarkId::new(format!("interpreter/{}", kind.name()), size),
                |b| b.iter(|| black_box(case.call(&objects))),
            );
            if prepared.unsupported().is_empty() {
                group.bench_function(
                    BenchmarkId::new(format!("jit-prepare/{}", kind.name()), size),
                    |b| {
                        // Criterion retains each output until after its timed
                        // routine, so freeing executable memory is teardown.
                        b.iter_batched(
                            || (),
                            |_| black_box(case.prepare_jit().expect("the JIT prepares the kernel")),
                            BatchSize::SmallInput,
                        )
                    },
                );
                group.bench_function(
                    BenchmarkId::new(format!("jit-run/{}", kind.name()), size),
                    |b| b.iter(|| black_box(case.call_jit(&prepared, &objects))),
                );
            }
            group.bench_function(
                BenchmarkId::new(format!("rust/{}", kind.name()), size),
                |b| b.iter(|| black_box(kind.rust_reference(size))),
            );
        }
    }
    group.finish();
}

criterion_group!(benches, evaluator_jit);
criterion_main!(benches);
