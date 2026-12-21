// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission of the original Clock identity writer with genuine native DATA,
//! under the caller's bounds and storage owner.

use crate::support::released;
use filament_exact::{CancelCause, Stop, StorageBudget, Value};
use fsl_semantics::model::clock_reference::identity::{IdentityError, PlaceIdentity};
use fsl_semantics::model::clock_reference::{encode_identity, encode_identity_text_with};
use ix_trace_rs::trace;

use super::{
    capture, clock_reference_admission_fixture, expected_place, identity, owner, snapshot,
    CheckedPackage, ModelNormalizationLimits, ObservationLimits, QSlots, StateModel,
};
use crate::support::route;

const LIMITS: u64 = 1_000_000;

fn encode(
    native_owner: &filament_exact::ObjectReference,
    identity: &PlaceIdentity,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> Result<String, IdentityError> {
    encode_identity_text_with(
        native_owner,
        identity,
        filament_canonical::Limits::new(LIMITS),
        bounds,
        storage,
    )
}

fn with_native_data(run: impl FnOnce(&filament_exact::ObjectReference, &PlaceIdentity, &str)) {
    let checked = clock_reference_admission_fixture(false, QSlots::None);
    let package = CheckedPackage::link(checked.graph);
    let model = StateModel::new(
        package.model_inputs(),
        crate::kernel::built(
            package
                .checked()
                .scope()
                .types()
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
        ),
        &checked.packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("original checked model");
    let seed = snapshot(&expected_place("c1", "x"), &expected_place("c2", "x"), true);
    let (state, _) = model
        .admit_initial(
            &seed,
            &identity(),
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("actual v2 initial state");
    let observation = model
        .observation(
            &state,
            identity(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("original actual observation");
    let owner = owner(&observation.environment, "c1");
    let Value::ClockReference(reference) = capture(&package, &checked.packages, &seed, 0, "c1")
    else {
        panic!("actual ref(call.x) produces native Clock DATA");
    };
    let identity =
        PlaceIdentity::decode(reference.text(), filament_canonical::Limits::new(1_000_000))
            .expect("the original codec accepts genuine generated DATA");
    run(&owner, &identity, reference.text());
}

#[trace("FR-106-AC-80", "FR-226-AC-13")]
#[test]
fn funded_native_clock_text_equals_the_original_retained_conversion() {
    with_native_data(|native_owner, identity, actual_text| {
        let bounds = route::bounds();
        let storage = route::builder(route::STORAGE_BYTES);
        let original = encode_identity(
            native_owner,
            identity,
            filament_canonical::Limits::new(LIMITS),
            &bounds,
            &storage,
        )
        .expect("original native conversion");
        let text = encode(native_owner, identity, &bounds, &storage)
            .expect("the bounded original codec completes");
        assert_eq!(text, original.object().as_str());
        assert_eq!(text, actual_text, "same actual place/owner/population data");
        assert_eq!(original.universe(), native_owner.universe());
        // The retained conversion holds its own bytes while it lives.
        drop(original);
        assert_eq!(
            storage.live(),
            0,
            "the writer holds no byte after it returns"
        );
    });
}

/// The smallest builder bound the writer completes under admits it; one byte
/// less refuses with the storage stop, and neither leaves a live byte.
#[trace("FR-106-AC-80", "FR-226-AC-13")]
#[test]
fn a_short_storage_bound_refuses_the_native_clock_writer() {
    with_native_data(|native_owner, identity, actual_text| {
        let bounds = route::bounds();
        let admits = |bytes: u64| {
            let storage = route::builder(bytes);
            let result = encode(native_owner, identity, &bounds, &storage);
            assert!(released(&storage), "no byte stays held at bound {bytes}");
            result
        };
        let (mut low, mut high) = (0_u64, LIMITS);
        assert_eq!(admits(high).expect("the roomy bound admits"), actual_text);
        while low < high {
            let middle = low + (high - low) / 2;
            if admits(middle).is_ok() {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        assert!(high > 0, "the writer holds bytes while it encodes");
        assert_eq!(admits(high).expect("the held bytes admit"), actual_text);
        assert!(matches!(
            admits(high - 1),
            Err(IdentityError::Stopped(Stop::Physical(_)))
        ));
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn a_cancelled_native_clock_writer_reports_the_cause_and_an_owner_mismatch_is_malformed() {
    with_native_data(|native_owner, identity, actual_text| {
        let storage = route::builder(route::STORAGE_BYTES);
        let cancelled = route::cancelled(CancelCause::Requested);
        assert!(matches!(
            encode(native_owner, identity, &cancelled, &storage),
            Err(IdentityError::Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ));
        assert!(released(&storage));
        let mut mismatched = identity.clone();
        mismatched.owner.push('x');
        assert!(matches!(
            encode(native_owner, &mismatched, &route::bounds(), &storage),
            Err(IdentityError::Malformed)
        ));
        assert_eq!(
            encode(native_owner, identity, &route::bounds(), &storage)
                .expect("the admitted input remains intact"),
            actual_text
        );
    });
}

#[trace("FR-106-AC-80", "FR-226-AC-13")]
#[test]
fn native_clock_encoder_identity_byte_limit_is_not_a_storage_stop() {
    with_native_data(|native_owner, identity, actual_text| {
        let bounds = route::bounds();
        let storage = route::builder(route::STORAGE_BYTES);
        let result = encode_identity_text_with(
            native_owner,
            identity,
            filament_canonical::Limits::new(0),
            &bounds,
            &storage,
        );
        assert!(
            matches!(&result, Err(IdentityError::Canonical(filament_canonical::Error::Limit(original)))
            if original.kind == filament_canonical::LimitKind::CanonicalBytes
                && original.bound == 0 && original.required == 1),
            "{result:?}"
        );
        assert!(released(&storage));
        assert_eq!(
            encode(native_owner, identity, &bounds, &storage).expect("roomy limits admit"),
            actual_text
        );
    });
}
