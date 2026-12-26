// SPDX-License-Identifier: AGPL-3.0-or-later
//! Parser benchmarks: wall time of one `fsl_cst::parse` call.
//!
//! - `parser/depth/<outcome>/<d>` nests parenthesis pairs.
//! - `parser/volume/<outcome>/<n>` generates one-line functions.
//! Run the parse probe to locate admission boundaries for this revision.
//!
//! `<outcome>` (`admitted`, `recovered` or `refused`) is the input's parse
//! outcome, decided once at setup: when a parser change turns a refusal
//! into a parse, the benchmark gets a new id rather than being
//! compared against the time it took to refuse.
//!
//! Throughput is source bytes, so criterion also reports bytes per second.

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion, Throughput};
use fsl_bench::parse::{nested_source, outcome_id, volume_source, ParseOutcome, ParseSession};
use fsl_bench::widen;
use ix_trace_rs::trace;
use std::hint::black_box;

/// Depth samples.
const DEPTHS: [usize; 7] = [0, 1, 2, 3, 4, 5, 8];

/// Function counts.
const VOLUMES: [usize; 5] = [100, 500, 1_000, 2_000, 3_000];

#[trace("NFR-141-AC-11")]
fn depth(c: &mut Criterion, session: &ParseSession) {
    let mut group = c.benchmark_group("parser/depth");
    for depth in DEPTHS {
        let text = nested_source(depth);
        let id = outcome_id(&ParseOutcome::of(&session.parse(&text)), depth);
        group.throughput(Throughput::Bytes(widen(text.len())));
        group.bench_with_input(BenchmarkId::from_parameter(id), &text, |b, text| {
            b.iter(|| session.parse(black_box(text)));
        });
    }
    group.finish();
}

fn volume(c: &mut Criterion, session: &ParseSession) {
    let mut group = c.benchmark_group("parser/volume");
    group.sample_size(20);
    for functions in VOLUMES {
        let text = volume_source(functions);
        let id = outcome_id(&ParseOutcome::of(&session.parse(&text)), functions);
        group.throughput(Throughput::Bytes(widen(text.len())));
        group.bench_with_input(BenchmarkId::from_parameter(id), &text, |b, text| {
            b.iter(|| session.parse(black_box(text)));
        });
    }
    group.finish();
}

fn parser_benches(c: &mut Criterion) {
    let session = ParseSession::new();
    depth(c, &session);
    volume(c, &session);
}

criterion_group!(benches, parser_benches);
criterion_main!(benches);
