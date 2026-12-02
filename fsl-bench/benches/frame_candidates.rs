// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120-AC-33: wall time per expansion for solved and reference assignments.

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion, Throughput};
use fsl_bench::mc::frame_candidates::{self, Assignment, Prepared};
use ix_trace_rs::implements;
use std::time::Duration;

#[implements("FR-120-AC-33")]
fn assignments(c: &mut Criterion) {
    let mut group = c.benchmark_group("mc/frame_candidates/assignments");
    group.sample_size(10);
    group.measurement_time(Duration::from_secs(5));
    group.throughput(Throughput::Elements(1));
    for shape in [Assignment::Swap, Assignment::Step] {
        for range in [3, 10, 30] {
            for enumerated in [true, false] {
                let world = frame_candidates::assignment(
                    shape,
                    range,
                    enumerated,
                    &fsl_cst::ParserContext::new(),
                )
                .expect("the assignment model builds");
                let prepared = Prepared::new(&world, 100_000_000).expect("the system admits");
                let form = if enumerated { "enumerated" } else { "solved" };
                group.bench_function(
                    BenchmarkId::new(format!("{}/{form}", shape.name()), range),
                    |b| b.iter(|| prepared.expand().expect("the expansion fits")),
                );
            }
        }
    }
    group.finish();
}

criterion_group!(benches, assignments);
criterion_main!(benches);
