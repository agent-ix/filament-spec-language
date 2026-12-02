// SPDX-License-Identifier: AGPL-3.0-or-later
//! Benchmark: wall time of EN-4's Okamoto sampling of the `Service` model's
//! `P95` claim (`en4/sample/<eps>`), where `eps` is the indifference in
//! ten-thousandths: 400, 120 and 48 draw about 10^3, 10^4 and 10^5 samples.
//! Throughput is counted samples.

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion, Throughput};
use fsl_bench::mc;
use std::time::Duration;

#[path = "../src/criterion_filter.rs"]
mod criterion_filter;

/// Indifference in ten-thousandths.
const EPSILONS: [u32; 3] = [400, 120, 48];
const WORKER_COUNTS: [(&str, usize); 4] = [("1", 1), ("2", 2), ("4", 4), ("all", usize::MAX)];

fn sample(c: &mut Criterion) {
    let mut group = c.benchmark_group("en4/sample");
    group.sample_size(10);
    group.measurement_time(Duration::from_secs(10));
    let selection = criterion_filter::BenchmarkSelection::from_args(std::env::args().skip(1));
    let listing = std::env::args().any(|argument| argument == "--list");
    for epsilon in EPSILONS {
        let selected: Vec<_> = WORKER_COUNTS
            .iter()
            .filter(|(worker_label, _)| {
                selection.includes(&format!("en4/sample/{epsilon}/{worker_label}"))
            })
            .collect();
        if selected.is_empty() {
            continue;
        }
        if listing {
            for &(worker_label, workers) in &selected {
                group.throughput(Throughput::Elements(1));
                group.bench_with_input(
                    BenchmarkId::new(epsilon.to_string(), worker_label),
                    &workers,
                    |_, _| {},
                );
            }
            continue;
        }
        let world = mc::service(epsilon, &fsl_cst::ParserContext::new()).expect("the model builds");
        // The worker count does not change the fixed Okamoto sample count.
        let samples = mc::run_sample(&world, 1)
            .expect("the claim completes")
            .samples;
        group.throughput(Throughput::Elements(samples));
        for &(worker_label, workers) in selected {
            group.bench_with_input(
                BenchmarkId::new(epsilon.to_string(), worker_label),
                &workers,
                |b, &workers| b.iter(|| mc::run_sample(&world, workers)),
            );
        }
    }
    group.finish();
}

criterion_group!(benches, sample);
criterion_main!(benches);
