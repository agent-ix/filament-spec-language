// SPDX-License-Identifier: AGPL-3.0-or-later
//! Component qualification of the reached native Rational factory under a
//! caller-owned bounded execution context.

use filament_exact::{
    Bounds, Cancel, CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass,
};
use ix_trace_rs::trace;

use super::rational::construct;

const BIG: &str = "340282366920938463463374607431768211457";

/// Canonical native integer parts are admitted with separate fixture
/// resources, outside the measured Rational construction.
fn admitted_parts(
    numerator: &str,
    denominator: &str,
) -> (filament_exact::Integer, filament_exact::Integer) {
    let cancel = Cancel::new();
    let (bounds, storage) = resources(&cancel, 1 << 20);
    let parse = |text| {
        crate::exact::integer(text, &bounds)
            .expect("fixture integer admission is not stopped")
            .expect("fixture part is a canonical integer")
    };
    (parse(numerator), parse(denominator))
}

fn resources(cancel: &Cancel, storage: u64) -> (Bounds, StorageBudget) {
    let bounds = Bounds::new(
        crate::V2ReadLimits::fixture().value_limits(),
        cancel.clone(),
    );
    (bounds, StorageBudget::new(StorageClass::Workspace, storage))
}

#[trace("FR-226-AC-17")]
#[test]
fn admitted_rational_parts_normalize_with_the_callers_bounds() {
    for (numerator, denominator) in [
        ("-170141183460469231731687303715884105728", "1"),
        ("-3", "2"),
        ("35", "64"),
        (BIG, "97"),
    ] {
        let (numerator, denominator) = admitted_parts(numerator, denominator);
        let cancel = Cancel::new();
        let (bounds, storage) = resources(&cancel, 1 << 20);
        let value = construct(&numerator, &denominator, &bounds, &storage)
            .expect("fixture bounds admit the rational")
            .expect("the admitted literal has a nonzero denominator");
        assert_eq!(value.numerator(), &numerator);
        assert_eq!(value.denominator(), &denominator);
        drop(value);
        assert_eq!(storage.live(), 0, "dropping the value releases its storage");
    }
}

#[trace("FR-226-AC-17")]
#[test]
fn a_denied_limb_request_returns_no_rational_and_preserves_the_storage_stop() {
    let (numerator, denominator) = admitted_parts(BIG, "97");
    let cancel = Cancel::new();
    let (bounds, storage) = resources(&cancel, 0);
    let stop = construct(&numerator, &denominator, &bounds, &storage)
        .expect_err("zero workspace storage refuses the limb request");
    assert!(
        matches!(
            &stop,
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Workspace,
                bound: 0,
                ..
            })
        ),
        "the original storage stop is returned: {stop:?}"
    );
    assert_eq!(storage.live(), 0, "a refused allocation retains no bytes");
}

#[trace("FR-226-AC-17")]
#[test]
fn the_value_limit_precedes_normalization_storage_denial() {
    let (numerator, denominator) = admitted_parts(BIG, "97");
    let cancel = Cancel::new();
    let limits = crate::V2ReadLimits {
        artifact_bytes: 16,
        ..crate::V2ReadLimits::fixture()
    };
    let bounds = Bounds::new(limits.value_limits(), cancel);
    let storage = StorageBudget::new(StorageClass::Workspace, 0);
    let expected = bounds
        .check(
            filament_exact::LimitKind::IntegerBits,
            numerator.magnitude_bits(),
        )
        .expect_err("the fixture numerator exceeds the consumer limit");

    let actual = construct(&numerator, &denominator, &bounds, &storage)
        .expect_err("the reference value-limit stop precedes storage denial");

    assert_eq!(actual, expected);
    assert_eq!(storage.live(), 0);
}

#[trace("FR-226-AC-17")]
#[test]
fn zero_denominator_keeps_no_projection_without_workspace_and_preserves_cancellation() {
    let (numerator, denominator) = admitted_parts(BIG, "0");
    let cancel = Cancel::new();
    let (bounds, storage) = resources(&cancel, 0);

    assert_eq!(
        construct(&numerator, &denominator, &bounds, &storage),
        Ok(None)
    );
    assert_eq!(storage.live(), 0);

    cancel.cancel(CancelCause::Deadline);
    let stop = construct(&numerator, &denominator, &bounds, &storage)
        .expect_err("the original context poll precedes the zero-denominator policy");
    assert!(
        matches!(
            &stop,
            Stop::Cancelled {
                cause: CancelCause::Deadline
            }
        ),
        "the original cancellation propagates unchanged: {stop:?}"
    );
}

#[trace("FR-226-AC-17")]
#[test]
fn a_cancelled_context_stops_rational_construction_with_its_original_cause() {
    let (numerator, denominator) = admitted_parts(BIG, "97");
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let (bounds, storage) = resources(&cancel, 1 << 20);
        let stop = construct(&numerator, &denominator, &bounds, &storage)
            .expect_err("the original cancelled context stops construction");
        assert!(
            matches!(&stop, Stop::Cancelled { cause: actual } if *actual == cause),
            "the original cancellation propagates unchanged: {stop:?}"
        );
        assert_eq!(storage.live(), 0);
    }
}

#[trace("FR-226-AC-17")]
#[test]
fn a_context_cancelled_after_construction_stops_the_next_rational_with_its_cause() {
    let (numerator, denominator) = admitted_parts(BIG, "97");
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        let (bounds, storage) = resources(&cancel, 1 << 20);
        let value = construct(&numerator, &denominator, &bounds, &storage)
            .expect("the first construction is not stopped")
            .expect("the admitted literal has a nonzero denominator");
        assert_eq!(value.numerator(), &numerator);
        assert_eq!(value.denominator(), &denominator);
        drop(value);
        assert_eq!(storage.live(), 0, "dropping the value releases its storage");

        cancel.cancel(cause);
        let stop = construct(&numerator, &denominator, &bounds, &storage)
            .expect_err("the cancelled context stops the next construction");
        assert!(
            matches!(&stop, Stop::Cancelled { cause: actual } if *actual == cause),
            "the original cancellation propagates unchanged: {stop:?}"
        );
        assert_eq!(
            storage.live(),
            0,
            "the stopped construction retains no bytes"
        );
    }
}
