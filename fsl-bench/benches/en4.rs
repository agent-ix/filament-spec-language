// SPDX-License-Identifier: AGPL-3.0-or-later
//! Benchmark: wall time of EN-4's Okamoto sampling of the `Service` model's
//! `P95` claim (`en4/sample/<eps>`), where `eps` is the indifference in
//! ten-thousandths: 400, 120 and 48 draw about 10^3, 10^4 and 10^5 samples.
//! Throughput is counted samples.

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion, Throughput};
use fsl_bench::mc;
use regex::Regex;
use std::time::Duration;

/// Indifference in ten-thousandths.
const EPSILONS: [u32; 3] = [400, 120, 48];
const WORKER_COUNTS: [(&str, usize); 4] = [("1", 1), ("2", 2), ("4", 4), ("all", usize::MAX)];

enum BenchmarkSelection {
    All,
    Regex(Regex),
    Exact(String),
    None,
}

impl BenchmarkSelection {
    fn from_args() -> Self {
        let mut args = std::env::args().skip(1);
        let mut filter = None;
        let mut exact = false;
        let mut ignored = false;
        while let Some(argument) = args.next() {
            match argument.as_str() {
                "--exact" => exact = true,
                "--ignored" => ignored = true,
                "--color"
                | "-c"
                | "--save-baseline"
                | "--baseline"
                | "--baseline-lenient"
                | "--profile-time"
                | "--load-baseline"
                | "--sample-size"
                | "--warm-up-time"
                | "--measurement-time"
                | "--nresamples"
                | "--noise-threshold"
                | "--confidence-level"
                | "--significance-level"
                | "--format"
                | "--plotting-backend"
                | "--output-format" => {
                    args.next();
                }
                _ if argument.starts_with('-') => {}
                _ if filter.is_none() => filter = Some(argument),
                _ => {}
            }
        }

        if ignored {
            return Self::None;
        }
        match filter {
            Some(filter) if exact => Self::Exact(filter),
            Some(filter) => Self::Regex(Regex::new(&filter).unwrap_or_else(|error| {
                panic!("Unable to parse '{filter}' as a regular expression: {error}")
            })),
            None => Self::All,
        }
    }

    fn includes(&self, id: &str) -> bool {
        match self {
            Self::All => true,
            Self::Regex(regex) => regex.is_match(id),
            Self::Exact(exact) => id == exact,
            Self::None => false,
        }
    }
}

fn sample(c: &mut Criterion) {
    let mut group = c.benchmark_group("en4/sample");
    group.sample_size(10);
    group.measurement_time(Duration::from_secs(10));
    let selection = BenchmarkSelection::from_args();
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
