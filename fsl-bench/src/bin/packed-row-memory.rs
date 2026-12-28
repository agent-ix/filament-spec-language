// SPDX-License-Identifier: AGPL-3.0-or-later
//! Allocation peak for restoring a production packed model row.

use std::hint::black_box;

use fsl_bench::{mc, route};
use fsl_eval::simulation::model::{ModelSystem, PackedLayout};
use fsl_eval::simulation::TransitionSystem;

fn main() {
    let bounds = route::bounds(fsl_bench::world::AMPLE);
    let world =
        mc::keys(100, 4, &fsl_cst::ParserContext::new()).expect("the generated model builds");
    let mut setup = route::root(&bounds);
    let system = ModelSystem::new(world.simulation(), &mut setup).expect("the subject admits");
    let layout = system
        .packed_layout(&mut setup)
        .expect("layout derivation succeeds")
        .expect("finite integer fields have a packed layout");
    let state = system
        .try_initial(&mut setup)
        .expect("initial state admits")
        .into_iter()
        .next()
        .expect("the subject has an initial state");
    let packed = system
        .pack_state(&state, &setup)
        .expect("packing succeeds")
        .expect("initial state has packed representation");
    measure_restore(&layout, &packed, &bounds);
}

fn measure_restore(
    layout: &PackedLayout,
    packed: &fsl_eval::simulation::model::PackedModelState,
    bounds: &filament_exact::Bounds,
) {
    let storage = route::builder();
    let mut restored = None;
    let allocations = allocation_counter::measure(|| {
        restored = layout
            .unpack(packed, bounds, &storage)
            .expect("restoration succeeds");
        black_box(restored.as_ref());
    });
    let restored = restored.expect("packed row restores");
    let output_bytes = restored
        .retained_bytes(bounds, &storage)
        .expect("restored state measurement succeeds")
        .expect("restored state is measurable");
    let retained_allocator_bytes =
        u64::try_from(allocations.bytes_current).expect("restored allocations are nonnegative");
    let transient_over_output = allocations
        .bytes_max
        .saturating_sub(retained_allocator_bytes);
    println!(
        "shape=100x4 fields=400 row_bytes={} descriptor_bytes={} restore_output_retained_bytes={} restore_allocated_bytes={} restore_peak_allocated_bytes={} restore_transient_over_output_bytes={}",
        layout.packed_row_bytes(),
        layout.estimated_descriptor_bytes(),
        output_bytes,
        allocations.bytes_total,
        allocations.bytes_max,
        transient_over_output,
    );
}
