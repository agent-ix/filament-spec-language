// SPDX-License-Identifier: AGPL-3.0-or-later
//! Parameter-read stops retain the caller after the world is acquired.

use super::*;

/// Read `Target`'s parameters in its acquired world under the caller's
/// `bounds` and `storage`.
fn read_parameters(
    input: &PackageModelInput<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), fsl_package_read::CallableReadFailure> {
    let (function, declaration) = callable(input);
    let world = input
        .value_world_for(
            input.package(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("world acquired before parameter read");
    let mut preparation = loan(bounds, storage, "parameter-read-control");
    let parameters = input.package().value_function_parameters_in_world(
        &function,
        &declaration,
        &world,
        &mut preparation,
    )?;
    assert_eq!(parameters.unwrap().len(), 1);
    Ok(())
}

#[trace("FR-753-AC-11", "FR-752-AC-26")]
#[test]
fn a_parameter_read_after_world_acquisition_holds_its_bytes_on_the_callers_owner() {
    let world = callable_world();
    with_input(&world, |input, _| {
        assert_holds_its_bytes(
            |storage| read_parameters(&input, &route::bounds(), storage),
            "parameter-read-control",
        );
    });
}

#[trace("FR-753-AC-11", "FR-752-AC-26")]
#[test]
fn a_parameter_read_after_world_acquisition_stops_on_the_callers_cancellation() {
    let world = callable_world();
    with_input(&world, |input, _| {
        assert_stops_on_cancellation(
            |bounds| read_parameters(&input, bounds, &route::builder(route::STORAGE_BYTES)),
            "parameter-read-control",
        );
    });
}
