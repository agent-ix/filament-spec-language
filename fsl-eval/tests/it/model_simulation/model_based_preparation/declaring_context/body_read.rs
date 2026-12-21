// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete callable bodies use the original loan after the header has succeeded.

use super::*;

/// Project `Target`'s complete body in its acquired world under the caller's
/// `bounds` and `storage`, after its signature has been read.
fn read_body(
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
        .unwrap();
    let parameters = input
        .value_parameters_for(
            input.package(),
            &function,
            &declaration,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
    assert_eq!(parameters.unwrap().len(), 1);
    let mut preparation = loan(bounds, storage, "body-read-control");
    let projection = input
        .package()
        .project_value_function_in_world(&function, &declaration, &world, &mut preparation)?
        .expect("the genuine comparison body has a native projection");
    assert_eq!(projection.selected_function().unwrap().parameters.len(), 1);
    Ok(())
}

#[trace("FR-752-AC-26", "FR-753-AC-11")]
#[test]
fn complete_body_read_holds_its_bytes_on_the_callers_owner_after_signature_success() {
    let world = callable_world();
    with_input(&world, |input, _| {
        assert_holds_its_bytes(
            |storage| read_body(&input, &route::bounds(), storage),
            "body-read-control",
        );
    });
}

#[trace("FR-752-AC-26", "FR-753-AC-11")]
#[test]
fn complete_body_read_stops_on_the_callers_cancellation_after_signature_success() {
    let world = callable_world();
    with_input(&world, |input, _| {
        assert_stops_on_cancellation(
            |bounds| read_body(&input, bounds, &route::builder(route::STORAGE_BYTES)),
            "body-read-control",
        );
    });
}
