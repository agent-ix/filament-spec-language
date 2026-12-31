// SPDX-License-Identifier: AGPL-3.0-or-later
//! NFR-141 package emit and package read workloads over timed-model fixtures.

use criterion::{criterion_group, criterion_main, BatchSize, BenchmarkId, Criterion, Throughput};
use fsl_bench::{package, widen};
use fsl_package::{read_evaluation_emission_under, EmitLimits, SourceWitnessSupplier};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;
use std::hint::black_box;
use std::time::Duration;

#[path = "../src/criterion_filter.rs"]
mod criterion_filter;

#[implements("NFR-141-AC-1", "NFR-141-AC-2", "NFR-141-AC-3")]
fn package_axes(criterion: &mut Criterion) {
    let selection = criterion_filter::BenchmarkSelection::from_args(std::env::args().skip(1));
    for count in package::EMIT_MODEL_COUNTS {
        if !selection.includes(&format!("package/emit/{count}")) {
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
                            operation.emit(
                                &fsl_package::EmitRequest::new(limits)
                                    .selections(&fixture.temporal_selections)
                                    .regions(&|location| {
                                        checked_package.checker_record().region(location)
                                    }),
                            )
                        })
                        .expect("timed emission succeeds"),
                )
            });
        });
        emit_group.finish();
    }
    for count in package::EMIT_MODEL_COUNTS {
        if !selection.includes(&format!("package/read/{count}")) {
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
        if !selection.includes(&format!("replay/request/{count}")) {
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
        assert!(
            result.as_ref().is_ok_and(package::replay_completed),
            "replay probe request succeeds: {result:?}"
        );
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
                    let result = fsl_replay::replay(fsl_replay::ReplayJob::new(
                        decoded,
                        &fixture.packages,
                        limits,
                        &mut context,
                        &mut output_owner,
                        &storage,
                    ))
                    .expect("timed replay succeeds");
                    assert!(package::replay_completed(&result), "{result:?}");
                    black_box(result)
                },
                BatchSize::SmallInput,
            );
        });
        replay_group.finish();
    }
}

#[implements("NFR-160-AC-1")]
fn overlap_axes(criterion: &mut Criterion) {
    let selection = criterion_filter::BenchmarkSelection::from_args(std::env::args().skip(1));
    for (count, additions, bindings) in package::OVERLAP_WORKLOADS {
        let label = format!("{count}-sum{additions}-let{bindings}");
        let emit_name = format!("package/overlap/emit/{label}");
        let read_name = format!("package/overlap/read/{label}");
        let replay_name = format!("package/overlap/replay/{label}");
        if selection.includes(&emit_name) || selection.includes(&read_name) {
            let fixture = package::fixture_with_workload(count, additions, bindings)
                .expect("matched overlap fixture compiles");
            if selection.includes(&emit_name) {
                let mut group = criterion.benchmark_group("package/overlap/emit");
                group.sample_size(10);
                group.measurement_time(Duration::from_secs(4));
                group.bench_function(BenchmarkId::from_parameter(&label), |b| {
                    b.iter(|| {
                        let checked_package = fixture.checked.package();
                        let limits = fixture.emission_limits;
                        let cancel = filament_exact::Cancel::new();
                        let mut owner = fsl_package::UseEmissionBudget::new(limits, &cancel);
                        let emitted =
                            fsl_package::source_emission_operation(checked_package, &mut owner)
                                .and_then(|mut operation| {
                                    operation.emit(
                                        &fsl_package::EmitRequest::new(limits)
                                            .selections(&fixture.temporal_selections)
                                            .regions(&|location| {
                                                checked_package.checker_record().region(location)
                                            }),
                                    )
                                })
                                .expect("matched package emission succeeds");
                        black_box(emitted)
                    });
                });
                group.finish();
            }
            if selection.includes(&read_name) {
                let identity = LibraryName::new("package").expect("benchmark library identity");
                let mut group = criterion.benchmark_group("package/overlap/read");
                group.sample_size(10);
                group.measurement_time(Duration::from_secs(4));
                group.bench_function(BenchmarkId::from_parameter(&label), |b| {
                    b.iter(|| {
                        let result = read_evaluation_emission_under(
                            fixture.checked.package(),
                            &fixture.emission,
                            identity.clone(),
                            &fixture.packages,
                            package::read_limits(),
                            EmitLimits::new(1 << 32),
                            SourceWitnessSupplier::new(&fixture.emission),
                            &filament_exact::Cancel::new(),
                        );
                        assert!(result.is_ok(), "matched package strict read succeeds");
                        black_box(result)
                    });
                });
                group.finish();
            }
        }
        if selection.includes(&replay_name) {
            let (replay_fixture, unit) =
                package::observed_temporal_control_fixture(count, additions, bindings)
                    .expect("separate observed replay control package builds");
            let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
            let mut group = criterion.benchmark_group("package/overlap/replay");
            group.sample_size(10);
            group.measurement_time(Duration::from_secs(4));
            group.bench_function(BenchmarkId::from_parameter(&label), |b| {
                b.iter_batched(
                    || {
                        package::observed_temporal_replay_request(&replay_fixture, &unit)
                            .expect("matched observed temporal replay request builds")
                    },
                    |(request, temporal_selections)| {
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
                        let result = fsl_replay::replay(fsl_replay::ReplayJob {
                            route: fsl_replay::ReplayRoute::Source {
                                temporal_selections: &temporal_selections,
                            },
                            ..fsl_replay::ReplayJob::new(
                                decoded,
                                &replay_fixture.packages,
                                limits,
                                &mut context,
                                &mut output_owner,
                                &storage,
                            )
                        })
                        .expect("matched observed temporal replay succeeds");
                        assert!(
                            package::observed_temporal_replay_completed(&result),
                            "{result:?}"
                        );
                        black_box(result)
                    },
                    BatchSize::PerIteration,
                );
            });
            group.finish();
        }
    }
}

criterion_group!(benches, package_axes, overlap_axes);
criterion_main!(benches);
