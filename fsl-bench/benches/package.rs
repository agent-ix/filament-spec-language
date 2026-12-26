// SPDX-License-Identifier: AGPL-3.0-or-later
//! NFR-141 package emit and package read workloads over timed-model fixtures.

use criterion::{criterion_group, criterion_main, BatchSize, BenchmarkId, Criterion, Throughput};
use fsl_bench::{package, widen};
use fsl_package::{read_evaluation_emission_under, EmitLimits, SourceWitnessSupplier};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;
use std::hint::black_box;
use std::time::Duration;

fn selected_exact_id(axis: &str, count: usize) -> bool {
    let arguments = std::env::args().skip(1).collect::<Vec<_>>();
    let Some(filter) = arguments.iter().find(|argument| !argument.starts_with('-')) else {
        return true;
    };
    !arguments.iter().any(|argument| argument == "--exact") || filter == &format!("{axis}/{count}")
}

#[implements("NFR-141-AC-1", "NFR-141-AC-2", "NFR-141-AC-3")]
fn package_axes(criterion: &mut Criterion) {
    for count in package::EMIT_MODEL_COUNTS {
        if !selected_exact_id("package/emit", count) {
            continue;
        }
        let fixture = package::fixture(count).expect("timed package fixture compiles");
        let mut emit_group = criterion.benchmark_group("package/emit");
        emit_group.sample_size(10);
        emit_group.measurement_time(Duration::from_secs(4));
        emit_group.throughput(Throughput::Elements(widen(count)));
        emit_group.bench_function(BenchmarkId::from_parameter(count), |b| {
            b.iter(|| {
                let checked_package = fixture.checked.package();
                let limits = package::emit_limits(count);
                let cancel = filament_exact::Cancel::new();
                let mut owner = fsl_package::UseEmissionBudget::new(limits, &cancel);
                black_box(
                    fsl_package::source_emission_operation(checked_package, &mut owner)
                        .and_then(|mut operation| {
                            operation.emit(&fsl_package::EmitRequest::new(limits).regions(
                                &|location| checked_package.checker_record().region(location),
                            ))
                        })
                        .expect("timed emission succeeds"),
                )
            });
        });
        emit_group.finish();
    }
    for count in package::EMIT_MODEL_COUNTS {
        if !selected_exact_id("package/read", count) {
            continue;
        }
        let fixture = package::fixture(count).expect("timed package fixture compiles");
        let identity = LibraryName::new("package").expect("benchmark library identity");
        let read_limits = package::read_limits();
        let mut read_group = criterion.benchmark_group("package/read");
        read_group.sample_size(10);
        read_group.measurement_time(Duration::from_secs(4));
        read_group.throughput(Throughput::Elements(widen(count)));
        read_group.bench_function(BenchmarkId::from_parameter(count), |b| {
            b.iter(|| {
                let result = read_evaluation_emission_under(
                    fixture.checked.package(),
                    &fixture.emission,
                    identity.clone(),
                    &fixture.packages,
                    read_limits,
                    EmitLimits::new(1 << 32),
                    SourceWitnessSupplier::new(&fixture.emission),
                    &filament_exact::Cancel::new(),
                );
                assert!(result.is_ok(), "checked package read succeeds");
                black_box(result)
            });
        });
        read_group.finish();
    }
    for count in package::EMIT_MODEL_COUNTS {
        if !selected_exact_id("replay/request", count) {
            continue;
        }
        let fixture = package::fixture(count).expect("timed replay fixture compiles");
        let source = package::source(count);
        let invocation = package::invocation_reference();
        let request = package::timed_replay_request(&fixture, &source, &invocation)
            .expect("replay request builds");
        let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
        let mut replay_group = criterion.benchmark_group("replay/request");
        replay_group.sample_size(10);
        replay_group.measurement_time(Duration::from_secs(4));
        replay_group.throughput(Throughput::Elements(widen(count)));
        let decoded = fsl_replay::decode_replay_request(request, limits);
        let value_limits = decoded
            .as_ref()
            .map(|request| request.value_limits())
            .unwrap_or(fsl_bench::world::AMPLE);
        let bounds = fsl_bench::route::bounds(value_limits);
        let mut context = fsl_bench::route::root(&bounds);
        let storage = fsl_bench::route::builder();
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        let result = fsl_replay::replay(fsl_replay::ReplayJob::new(
            decoded,
            &fixture.packages,
            limits,
            &mut context,
            &mut output_owner,
            &storage,
        ));
        assert!(result.is_ok(), "replay probe request succeeds: {result:?}");
        replay_group.bench_function(BenchmarkId::from_parameter(count), |b| {
            b.iter_batched(
                || {
                    package::timed_replay_request(&fixture, &source, &invocation)
                        .expect("replay request rebuilds for each sample")
                },
                |request| {
                    let decoded = fsl_replay::decode_replay_request(request, limits);
                    let value_limits = decoded
                        .as_ref()
                        .map(|request| request.value_limits())
                        .unwrap_or(fsl_bench::world::AMPLE);
                    let bounds = fsl_bench::route::bounds(value_limits);
                    let mut context = fsl_bench::route::root(&bounds);
                    let storage = fsl_bench::route::builder();
                    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
                        fsl_foundation::budget::OutputAdmissionLimits {
                            projected_nodes:
                                fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                        },
                    );
                    black_box(
                        fsl_replay::replay(fsl_replay::ReplayJob::new(
                            decoded,
                            &fixture.packages,
                            limits,
                            &mut context,
                            &mut output_owner,
                            &storage,
                        ))
                        .expect("timed replay succeeds"),
                    )
                },
                BatchSize::SmallInput,
            );
        });
        replay_group.finish();
    }
}

criterion_group!(benches, package_axes);
criterion_main!(benches);
