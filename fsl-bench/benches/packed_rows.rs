// SPDX-License-Identifier: AGPL-3.0-or-later
//! Production packed-state work and synthetic exact row-index candidates.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use criterion::{criterion_group, criterion_main, BenchmarkId, Criterion, Throughput};
use filament_exact::{Integer, StorageBox, Value};
use fsl_bench::{mc, route};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, PackedLayout, PackedModelState};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval_kernel::model_rows::ModelRowArena;
use fsl_semantics::model::state::{ModelState, StateObject, StateObjects};

const FIELD_TOTALS: [usize; 4] = [100, 200, 400, 800];
const OBJECT_SHAPES: [(usize, usize); 3] = [(1, 400), (100, 4), (400, 1)];

fn new_system<'a>(
    world: &'a fsl_bench::world::World,
    bounds: &filament_exact::Bounds,
) -> ModelSystem<'a> {
    let mut admission = route::root(bounds);
    ModelSystem::new(world.simulation(), &mut admission).expect("the subject admits")
}

fn packed_fixture(
    system: &ModelSystem<'_>,
    bounds: &filament_exact::Bounds,
) -> (triomphe::Arc<PackedLayout>, ModelSimState, PackedModelState) {
    let mut ctx = route::root(bounds);
    let layout = system
        .packed_layout(&ctx)
        .expect("layout derivation succeeds")
        .expect("finite integer fields have a packed layout");
    let state = system
        .try_initial(&mut ctx)
        .expect("initial state admits")
        .into_iter()
        .next()
        .expect("the subject has an initial state");
    let packed = system
        .pack_state(&state, &ctx)
        .expect("packing succeeds")
        .expect("initial state has packed representation");
    let restored = layout
        .unpack(&packed, ctx.bounds(), ctx.builder())
        .expect("restoration succeeds")
        .expect("packed state restores");
    let repacked = layout
        .pack(&restored, ctx.bounds(), ctx.builder())
        .expect("repacking succeeds")
        .expect("restored state packs");
    assert_eq!(
        repacked, packed,
        "restored state preserves exact row identity"
    );
    (layout, state, packed)
}

fn production(c: &mut Criterion) {
    let bounds = route::bounds(fsl_bench::world::AMPLE);
    let mut group = c.benchmark_group("model/packed_rows");
    let cases = FIELD_TOTALS
        .into_iter()
        .map(|fields| ("field_total", 1, fields))
        .chain(
            OBJECT_SHAPES
                .into_iter()
                .map(|(objects, fields)| ("object_shape", objects, fields)),
        );
    for (category, objects, fields) in cases {
        let world = mc::keys(objects, fields, &fsl_cst::ParserContext::new())
            .expect("the generated model builds");
        let system = new_system(&world, &bounds);
        let (layout, state, packed) = packed_fixture(&system, &bounds);
        let label = format!("{category}/{objects}x{fields}");
        let total_fields = objects.saturating_mul(fields);
        let key_ctx = route::root(&bounds);
        let native_state_bytes = state
            .native_payload_retained_bytes(key_ctx.bounds(), key_ctx.builder())
            .expect("native state measurement succeeds")
            .expect("native state has measurable retained storage");
        let descriptor_bytes = layout.estimated_descriptor_bytes();
        let row_bytes = layout.packed_row_bytes();
        let measurement_system = new_system(&world, &bounds);
        let mut measurement_ctx = route::root(&bounds);
        let measurement_layout = measurement_system
            .packed_layout(&mut measurement_ctx)
            .expect("measurement layout derivation succeeds")
            .expect("measurement layout is supported");
        let (packed_samples, production_rows) =
            measured_production_rows(&measurement_layout, &state, &bounds, 1_000);
        let direct_rank_bitmap_bytes = direct_rank_bitmap_bytes(total_fields);
        let representation_sizes = [1_usize, 100, 1_000].map(|count| {
            let rows = &production_rows[..count];
            (
                count,
                dense_assigned_id(rows).1,
                sparse_full_key(rows).1,
                shared_chunk_tree(rows).1,
            )
        });
        eprintln!(
            "packed row comparison models {label}: states,dense_assigned_id_dictionary_model_bytes,sparse_full_key_arena_resident_estimate_bytes,exact_chunk_tree_model_bytes={representation_sizes:?}; candidate size models are diagnostic only, not selection inputs; implemented_representation=sparse_full_key_arena, direct_checked_rank_bitmap_minimum_bytes={direct_rank_bitmap_bytes:?}"
        );
        let pack_scratch_bound = row_bytes;
        let retained = [1_usize, 100, 1_000].map(|states| {
            let (arena_bytes, handle_bytes) = packed_samples[states - 1];
            (
                states,
                native_state_bytes.saturating_mul(states),
                descriptor_bytes
                    .saturating_add(arena_bytes)
                    .saturating_add(handle_bytes)
                    .saturating_add(pack_scratch_bound),
            )
        });
        let crossover =
            packed_samples
                .iter()
                .enumerate()
                .find_map(|(index, (arena_bytes, handle_bytes))| {
                    let states = index + 1;
                    let native = native_state_bytes.saturating_mul(states);
                    let packed = descriptor_bytes
                        .saturating_add(*arena_bytes)
                        .saturating_add(*handle_bytes)
                        .saturating_add(pack_scratch_bound);
                    (packed < native).then_some(states)
                });
        eprintln!(
            "packed row payload estimate {label}: one_native_payload={native_state_bytes}B, descriptor_capacity={descriptor_bytes}B, packed_row={row_bytes}B, pack_scratch_bound={pack_scratch_bound}B, native_payload_vs_packed_descriptor_arena_handle_and_scratch_for_1_100_1000_states={retained:?}, first_packed_payload_crossover_states={crossover:?}, restore_peak=see_packed_row_memory_probe"
        );
        group.throughput(Throughput::Elements(
            u64::try_from(total_fields).unwrap_or(u64::MAX),
        ));

        group.bench_with_input(BenchmarkId::new("layout", &label), &(), |b, ()| {
            b.iter_batched(
                || new_system(&world, &bounds),
                |fresh| {
                    fresh
                        .packed_layout(&route::root(&bounds))
                        .expect("layout derivation succeeds")
                },
                criterion::BatchSize::SmallInput,
            )
        });
        group.bench_with_input(BenchmarkId::new("pack", &label), &(), |b, ()| {
            b.iter(|| {
                layout
                    .pack(state.state(), &bounds, &route::builder())
                    .expect("packing succeeds")
            })
        });
        group.bench_with_input(BenchmarkId::new("restore", &label), &(), |b, ()| {
            b.iter(|| {
                layout
                    .unpack(&packed, &bounds, &route::builder())
                    .expect("restoration succeeds")
            })
        });
    }
    group.finish();
}

fn measured_production_rows(
    layout: &PackedLayout,
    initial: &ModelSimState,
    bounds: &filament_exact::Bounds,
    count: usize,
) -> (Vec<(usize, usize)>, Vec<Vec<u8>>) {
    let storage = route::root(bounds);
    let mut states = Vec::new();
    let mut arena = ModelRowArena::new();
    let mut estimates = Vec::new();
    estimates
        .try_reserve_exact(count)
        .expect("retained estimates allocate");
    let mut row_bytes = Vec::new();
    row_bytes
        .try_reserve_exact(count)
        .expect("production row samples allocate");
    for index in 0..count {
        let model = independent_state(initial.state(), index, storage.bounds(), storage.builder());
        let packed = layout
            .pack(&model, storage.bounds(), storage.builder())
            .expect("production pack succeeds")
            .expect("fixture state has a packed representation");
        row_bytes.push(
            packed
                .with_row_bytes(<[u8]>::to_vec)
                .expect("packed row remains live"),
        );
        states.push(
            packed
                .with_row_view(|row| arena.intern(row))
                .unwrap()
                .unwrap(),
        );
        estimates.push((
            arena.retained_capacity_bytes(),
            states
                .capacity()
                .saturating_mul(std::mem::size_of::<fsl_eval_kernel::model_rows::ModelRowId>()),
        ));
    }
    (estimates, row_bytes)
}

fn independent_state(
    source: &ModelState,
    state_index: usize,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> ModelState {
    let mut populations = std::collections::BTreeMap::new();
    let mut ordinal = 0_usize;
    for (population, source_objects) in &source.populations {
        let mut objects = StateObjects::new();
        for (name, source_object) in source_objects.iter() {
            let mut fields = std::collections::BTreeMap::new();
            for field in source_object.fields.keys() {
                let value = if ordinal < 3 {
                    (state_index / 10_usize.pow(ordinal as u32)) % 10
                } else {
                    state_index.wrapping_add(ordinal) % 10
                };
                ordinal = ordinal.saturating_add(1);
                fields.insert(
                    field.clone(),
                    StorageBox::admitted(
                        Value::Integer(Integer::from(
                            i64::try_from(value).expect("base ten digit fits i64"),
                        )),
                        bounds,
                        storage,
                    )
                    .expect("digit admits in the checked finite field"),
                );
            }
            objects.insert(
                Arc::<str>::from(name.as_ref().to_owned()),
                Arc::new(StateObject {
                    type_identity: source_object.type_identity.clone(),
                    fields,
                }),
            );
        }
        populations.insert(population.clone(), Arc::new(objects));
    }
    assert!(ordinal >= 3, "fixture has three bounded integer fields");
    ModelState {
        populations,
        extents: source.extents.clone(),
    }
}

const SYNTHETIC_ROWS: usize = 2_048;
const ROW_BYTES: usize = 128;
const CHUNK_BYTES: usize = 16;

fn row_inputs() -> Vec<Vec<u8>> {
    (0..SYNTHETIC_ROWS)
        .map(|index| {
            // Four occurrences per exact key exercise deduplication while
            // keeping all three candidates on the same full-key sequence.
            let key = index / 4;
            let mut row = vec![0; ROW_BYTES];
            for (offset, byte) in row.iter_mut().enumerate() {
                *byte = u8::try_from((key.wrapping_mul(31) + offset * 17) % 251)
                    .expect("residue is a byte");
            }
            row[..std::mem::size_of::<u64>()]
                .copy_from_slice(&u64::try_from(key).expect("row key fits u64").to_le_bytes());
            row
        })
        .collect()
}

fn dense_assigned_id(rows: &[Vec<u8>]) -> (usize, usize) {
    let mut dictionary = HashMap::<Vec<u8>, usize>::new();
    let mut bitmap = Vec::<u64>::new();
    let mut occurrence_handles = Vec::<usize>::with_capacity(rows.len());
    for row in rows {
        let next = dictionary.len();
        let id = *dictionary.entry(row.clone()).or_insert(next);
        if bitmap.len() <= id / 64 {
            bitmap.resize(id / 64 + 1, 0);
        }
        bitmap[id / 64] |= 1_u64 << (id % 64);
        occurrence_handles.push(id);
    }
    let hits = rows
        .iter()
        .filter_map(|row| dictionary.get(row))
        .filter(|id| bitmap[**id / 64] & (1_u64 << (**id % 64)) != 0)
        .count();
    assert_eq!(hits, rows.len());
    let table_bytes = dictionary.capacity()
        * (std::mem::size_of::<(Vec<u8>, usize)>() + std::mem::size_of::<u8>());
    let key_bytes = dictionary.keys().map(Vec::capacity).sum::<usize>();
    let estimate = std::mem::size_of_val(&dictionary)
        + table_bytes
        + key_bytes
        + std::mem::size_of_val(&bitmap)
        + bitmap.capacity() * std::mem::size_of::<u64>()
        + std::mem::size_of_val(&occurrence_handles)
        + occurrence_handles.capacity() * std::mem::size_of::<usize>();
    (hits, estimate)
}

fn sparse_full_key(rows: &[Vec<u8>]) -> (usize, usize) {
    use fsl_eval_kernel::row_view::{RowRef, RowSchema};
    let width = rows.first().map_or(0, Vec::len);
    let schema = RowSchema::try_new(width, width * 8).unwrap();
    let mut arena = ModelRowArena::new();
    let ids = rows
        .iter()
        .map(|row| {
            arena
                .intern(RowRef::try_from_bytes(row, schema).unwrap())
                .expect("row intern succeeds")
        })
        .collect::<Vec<_>>();
    let hits = rows
        .iter()
        .filter(|row| arena.contains(RowRef::try_from_bytes(row, schema).unwrap()))
        .count();
    assert_eq!(hits, rows.len());
    // Read actual arena capacities and retained payload sizes; include the
    // separate occurrence-to-row handle vector retained by the caller.
    let estimate = arena.retained_capacity_bytes()
        + ids.capacity() * std::mem::size_of::<fsl_eval_kernel::model_rows::ModelRowId>();
    (hits, estimate)
}

fn shared_chunk_tree(rows: &[Vec<u8>]) -> (usize, usize) {
    let mut chunks = HashMap::<Vec<u8>, usize>::new();
    let mut edges = HashMap::<(usize, usize), usize>::new();
    let mut terminal = HashSet::<usize>::new();
    let mut occurrence_handles = Vec::<usize>::with_capacity(rows.len());
    let mut next_node = 1_usize;
    for row in rows {
        let mut node = 0_usize;
        for bytes in row.chunks(CHUNK_BYTES) {
            let next_chunk = chunks.len();
            let chunk = *chunks.entry(bytes.to_vec()).or_insert(next_chunk);
            let next = next_node;
            node = *edges.entry((node, chunk)).or_insert_with(|| {
                next_node += 1;
                next
            });
        }
        terminal.insert(node);
        occurrence_handles.push(node);
    }
    // Exact membership follows the entire fixed-length chunk path and checks
    // the terminal node. Chunk hash equality only selects an exact Vec key.
    let hits = rows
        .iter()
        .filter(|row| {
            let mut node = 0_usize;
            for bytes in row.chunks(CHUNK_BYTES) {
                let Some(chunk) = chunks.get(bytes) else {
                    return false;
                };
                let Some(next) = edges.get(&(node, *chunk)) else {
                    return false;
                };
                node = *next;
            }
            terminal.contains(&node)
        })
        .count();
    assert_eq!(hits, rows.len());
    let estimate = std::mem::size_of_val(&chunks)
        + chunks.capacity() * (std::mem::size_of::<(Vec<u8>, usize)>() + std::mem::size_of::<u8>())
        + chunks
            .iter()
            .map(|(bytes, _)| bytes.capacity())
            .sum::<usize>()
        + std::mem::size_of_val(&edges)
        + edges.capacity()
            * (std::mem::size_of::<((usize, usize), usize)>() + std::mem::size_of::<u8>())
        + std::mem::size_of_val(&terminal)
        + terminal.capacity() * (std::mem::size_of::<usize>() + std::mem::size_of::<u8>())
        + std::mem::size_of_val(&occurrence_handles)
        + occurrence_handles.capacity() * std::mem::size_of::<usize>();
    (hits, estimate)
}

fn direct_rank_bitmap_bytes(integer_fields: usize) -> Option<usize> {
    // Each checked integer has ten values, so the direct dense-rank space is
    // at least 8^integer_fields bits. This lower bound is enough to prove the
    // large fixture cannot fit an addressable bitmap without enumerating it.
    let minimum_rank_bits = integer_fields.checked_mul(3)?;
    if minimum_rank_bits >= usize::BITS as usize {
        return None;
    }
    let states = 1_usize.checked_shl(u32::try_from(minimum_rank_bits).ok()?)?;
    states.checked_add(7).map(|bits| bits / 8)
}

fn synthetic(c: &mut Criterion) {
    let rows = row_inputs();
    let estimates = [
        (
            "dense_assigned_id_bitmap_with_full_key_dictionary",
            dense_assigned_id(&rows).1,
        ),
        ("sparse_full_key_model_row_arena", sparse_full_key(&rows).1),
        (
            "exact_shared_chunk_tree_candidate",
            shared_chunk_tree(&rows).1,
        ),
    ];
    eprintln!("synthetic row-index memory estimates (bytes): {estimates:?}");
    let mut group =
        c.benchmark_group("model/packed_rows/synthetic_index_build_and_exact_membership");
    group.throughput(Throughput::Elements(rows.len() as u64));
    group.bench_function("dense_bitmap_plus_full_key_dictionary", |b| {
        b.iter(|| dense_assigned_id(&rows))
    });
    group.bench_function("sparse_full_key_model_row_arena", |b| {
        b.iter(|| sparse_full_key(&rows))
    });
    group.bench_function("exact_shared_chunk_tree_candidate", |b| {
        b.iter(|| shared_chunk_tree(&rows))
    });
}

criterion_group!(benches, production, synthetic);
criterion_main!(benches);
