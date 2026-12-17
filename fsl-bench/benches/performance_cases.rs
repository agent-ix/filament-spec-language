// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end FSL command workloads selected from a separate
//! `filament-examples` checkout.

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion};
use fsl_bench::external_examples::{self, Case};
use std::env;
use std::path::PathBuf;

const ROVER_TUTORIAL: Case = Case {
    axis: "examples",
    system: "rover",
    id: "safe-stop-in-time",
};

fn workloads(c: &mut Criterion) {
    let root = PathBuf::from(
        env::var_os("FSL_BENCH_EXAMPLES_ROOT")
            .expect("set FSL_BENCH_EXAMPLES_ROOT to the filament-examples checkout"),
    );
    let driver = PathBuf::from(
        env::var_os("FSL_BENCH_DRIVER").expect("set FSL_BENCH_DRIVER to the FSL driver binary"),
    );
    for case in external_examples::CASES.into_iter().chain([ROVER_TUTORIAL]) {
        let resolved = external_examples::resolve(&root, case.system, case.id)
            .unwrap_or_else(|error| panic!("resolve example workload: {error}"));
        let mut group = c.benchmark_group(case.axis);
        group.sample_size(10);
        group.bench_with_input(BenchmarkId::new(case.system, case.id), &case, |b, case| {
            b.iter(|| {
                external_examples::run_resolved(&resolved, &driver, case.system, case.id)
                    .unwrap_or_else(|error| panic!("example workload failed: {error}"))
            });
        });
        group.finish();
    }

    let prove = fsl_bench::prove::Case::new()
        .unwrap_or_else(|error| panic!("prepare prove workload: {error}"));
    let mut group = c.benchmark_group("prove");
    group.sample_size(10);
    group.bench_function("source/certified", |b| {
        b.iter(|| {
            prove
                .run()
                .unwrap_or_else(|error| panic!("prove workload failed: {error}"))
        });
    });
    group.finish();
}

criterion_group!(benches, workloads);
criterion_main!(benches);
