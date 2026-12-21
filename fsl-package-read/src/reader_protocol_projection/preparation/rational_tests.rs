// SPDX-License-Identifier: AGPL-3.0-or-later
//! Component qualification of the reached native Rational factory under a
//! caller-owned bounded execution context.

use filament_exact::{
    Bounds, Cancel, CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass,
};
use ix_trace_rs::trace;

use super::rational::construct;

const BIG: &str = "340282366920938463463374607431768211457";

/// Fixture input admission is outside the measured diagnostic invocation.
/// The native parts come from the real emitted, strictly admitted package;
/// no CheckedTerm or runtime Value is fabricated from JSON in this control.
fn admitted_parts(literal: &str) -> (filament_exact::Integer, filament_exact::Integer) {
    let source =
        format!("function f using v(): Rational[-{BIG}, {BIG}; 1, 97] pure {{ {literal} }}\n");
    let (_, checked) = crate::emit::tests::package_from_text(&source);
    let emission = crate::emit::emit(
        &checked,
        &crate::EmitRequest::new(crate::checked::EmitLimits::new(1 << 20)),
    )
    .expect("the real typed literal emits");
    let package = match filament_contract_model::read_checked_package(
        emission.package().bytes(),
        crate::V2ReadLimits::fixture().for_ir(),
        emission.evidence(),
    ) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("the real emitted literal is strictly admitted: {other:?}"),
    };
    for node in &package.resolved_graph().nodes {
        if let Some(filament_contract_model::CheckedLiteralRead {
            value:
                filament_contract_model::CheckedLiteralValue::Rational {
                    numerator,
                    denominator,
                },
            ..
        }) = node.body.literal_read()
        {
            return (numerator, denominator);
        }
    }
    panic!("the emitted function retains a native Rational literal");
}

fn resources(cancel: &Cancel, storage: u64) -> (Bounds, StorageBudget) {
    let bounds = Bounds::new(crate::V2ReadLimits::fixture().value_limits(), cancel.clone());
    (bounds, StorageBudget::new(StorageClass::Workspace, storage))
}

#[trace("FR-226-AC-17")]
#[test]
fn admitted_rational_parts_normalize_with_the_callers_bounds() {
    for literal in [
        "rational(-170141183460469231731687303715884105728, 1)",
        "rational(-3, 2)",
        "rational(35, 64)",
        "rational(340282366920938463463374607431768211457, 97)",
    ] {
        let (numerator, denominator) = admitted_parts(literal);
        let cancel = Cancel::new();
        let (bounds, storage) = resources(&cancel, 1 << 20);
        let value = construct(&numerator, &denominator, &bounds, &storage)
            .expect("fixture bounds admit the rational")
            .expect("the admitted literal has a nonzero denominator");
        assert_eq!(value.numerator(), &numerator);
        assert_eq!(value.denominator(), &denominator);
        assert_eq!(storage.live(), 0, "temporary rational storage is released");
    }
}

#[trace("FR-226-AC-17")]
#[test]
fn a_denied_limb_request_returns_no_rational_and_preserves_the_storage_stop() {
    let (numerator, denominator) = admitted_parts(&format!("rational({BIG}, 97)"));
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
fn a_cancelled_context_stops_rational_construction_with_its_original_cause() {
    let (numerator, denominator) = admitted_parts(&format!("rational({BIG}, 97)"));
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
    let (numerator, denominator) = admitted_parts(&format!("rational({BIG}, 97)"));
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        let (bounds, storage) = resources(&cancel, 1 << 20);
        let value = construct(&numerator, &denominator, &bounds, &storage)
            .expect("the first construction is not stopped")
            .expect("the admitted literal has a nonzero denominator");
        assert_eq!(value.numerator(), &numerator);
        assert_eq!(value.denominator(), &denominator);
        assert_eq!(storage.live(), 0, "the first construction releases storage");

        cancel.cancel(cause);
        let stop = construct(&numerator, &denominator, &bounds, &storage)
            .expect_err("the cancelled context stops the next construction");
        assert!(
            matches!(&stop, Stop::Cancelled { cause: actual } if *actual == cause),
            "the original cancellation propagates unchanged: {stop:?}"
        );
        assert_eq!(storage.live(), 0, "the stopped construction retains no bytes");
    }
}
