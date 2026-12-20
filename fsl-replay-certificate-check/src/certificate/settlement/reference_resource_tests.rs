// SPDX-License-Identifier: AGPL-3.0-or-later
//! The certificate reference scalar carriers under the route's execution context.

use crate::certificate::zone_certificate::ZoneCertificateWire;
use crate::exec_fixture::Root;
use crate::spine::reference_codec_tests::with_carrier_codec;
use filament_exact::{Cancel, CancelCause, Integer, Rational};
use fsl_eval::simulation::model::ModelKeyError;
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::reference_codec::ReferenceScopeExt as _;
use ix_trace_rs::trace;
use serde_json::json;
use serde_json::Value;

use crate::reference_codec::{ReferenceCodecError, ReferenceHelper};

fn product(rows: usize) -> crate::TaskProductCertificate {
    let row = crate::TaskQueueBound {
        task_set: "source\n雪".to_owned(),
        task: "quoted\"task".to_owned(),
        arrival: crate::TaskArrivalKind::Periodic,
        interarrival: Rational::from_integer(Integer::from(3_i64)),
        relative_deadline: Rational::from_integer(Integer::from(5_i64)),
        max_jitter: Rational::from_integer(Integer::zero()),
        work_lower: Rational::from_integer(Integer::one()),
        work_upper: Rational::from_integer(Integer::from(2_i64)),
        max_jobs: 1,
    };
    crate::certificate::task_product::task_product_closed_no_release_product(vec![row; rows])
        .unwrap()
}

fn certificate(product: Option<crate::TaskProductCertificate>) -> crate::ZoneCertificate<()> {
    crate::ZoneCertificate {
        obligation: (),
        scale: Integer::from(3_i64),
        lu_bounds: crate::LuBounds {
            lower: Vec::new(),
            upper: Vec::new(),
        },
        nodes: vec![crate::CertNode {
            state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(b"[0,[]]".to_vec()),
            automaton_state: 0,
            zone: crate::Zone::zero(2),
            locked: false,
            product: None,
        }],
        edges: Vec::new(),
        initials: vec![0],
        components: None,
        non_zeno: None,
        divergence: None,
        admitted: None,
        state_graph: None,
        refinement: None,
        task_product: product,
    }
}

fn reference(error: crate::ZoneCertificateReferenceError) -> ReferenceCodecError {
    match error {
        crate::ZoneCertificateReferenceError::Reference(error)
        | crate::ZoneCertificateReferenceError::TaskProduct(
            crate::TaskProductReferenceError::Reference(error),
        ) => error,
        other => panic!("expected an original resource error, got {other:?}"),
    }
}

fn stopped(error: &ReferenceCodecError, cause: StopCause) -> bool {
    matches!(
        error,
        ReferenceCodecError::Key { source: ModelKeyError::Stopped(record), .. }
            if record.cause == cause
    )
}

#[trace("FR-277-AC-13")]
#[test]
fn reference_scalar_carriers_roundtrip_natively_and_stop_on_a_byte_bound() {
    with_carrier_codec(|codec| {
        for product in [None, Some(product(2))] {
            let certificate = certificate(product);
            let identity = json!({"name": "scalar\n雪\""});
            let expected = certificate.to_wire(identity.clone()).unwrap();
            let limits = filament_canonical::Limits::new(1_000_000);
            let root = Root::new();
            let exec = root.exec();
            let actual = certificate
                .to_wire_with_references(identity.clone(), None, &mut codec.scope(&exec, 64, limits))
                .unwrap();
            assert_eq!(
                actual, expected,
                "scalar wire retains the legacy canonical carrier"
            );
            let starved = Root::new().with_retained_bytes(0);
            let starved = starved.exec();
            let error = reference(
                certificate
                    .to_wire_with_references(
                        identity.clone(),
                        None,
                        &mut codec.scope(&starved, 64, limits),
                    )
                    .unwrap_err(),
            );
            assert!(stopped(&error, StopCause::StorageLimit), "{error:?}");
            let (restored, restored_identity) = crate::ZoneCertificate::from_wire_with_references(
                &expected,
                (),
                None,
                &mut codec.scope(&exec, 64, limits),
            )
            .unwrap();
            assert_eq!(restored_identity, identity);
            assert_eq!(restored.to_wire(restored_identity).unwrap(), expected);
            let error = reference(
                crate::ZoneCertificate::from_wire_with_references(
                    &expected,
                    (),
                    None,
                    &mut codec.scope(&starved, 64, limits),
                )
                .unwrap_err(),
            );
            assert!(stopped(&error, StopCause::StorageLimit), "{error:?}");
        }
    });
}

#[trace("FR-277-AC-13", "FR-277-AC-15")]
#[test]
fn reference_scalar_rational_refusal_preserves_shape_and_supported_integers() {
    with_carrier_codec(|codec| {
        let root = Root::new();
        let exec = root.exec();
        let limits = filament_canonical::Limits::new(1_000_000);
        let original = crate::certificate::task_product::task_product_to_wire(&product(1)).unwrap();
        for numerator in ["3", "340282366920938463463374607431768211457"] {
            let mut wire = original.clone();
            wire["queue_bounds"][0]["interarrival"] =
                json!({"numerator":numerator,"denominator":"1"});
            let restored =
                crate::certificate::task_product::task_product_from_wire_with_references(
                    &wire,
                    &mut codec.scope(&exec, 64, limits),
                )
                .unwrap();
            assert_eq!(
                crate::certificate::task_product::task_product_to_wire(&restored).unwrap(),
                wire
            );
        }
        for rational in [
            json!({"numerator":"1","denominator":"2"}),
            json!({"numerator":"340282366920938463463374607431768211457","denominator":"2"}),
        ] {
            let mut wire = original.clone();
            wire["queue_bounds"][0]["interarrival"] = rational;
            let error = crate::certificate::task_product::task_product_from_wire_with_references(
                &wire,
                &mut codec.scope(&exec, 64, limits),
            )
            .unwrap_err();
            assert!(matches!(error, crate::TaskProductReferenceError::Reference(
                ReferenceCodecError::HelperUnavailable { helper: ReferenceHelper::RationalConstruction,
                    tracking: "QSL-3916", pointer }) if pointer == "/queue_bounds/0/interarrival"));
            let native = crate::certificate::task_product::task_product_from_wire(&wire).unwrap();
            assert_eq!(
                crate::certificate::task_product::task_product_to_wire_with_references(
                    &native,
                    &mut codec.scope(&exec, 64, limits)
                )
                .unwrap(),
                wire,
                "a missing constructor never disables rational encoding"
            );
            let nested = certificate(Some(native)).to_wire(json!(null)).unwrap();
            let error = reference(
                crate::ZoneCertificate::from_wire_with_references(
                    &nested,
                    (),
                    None,
                    &mut codec.scope(&exec, 64, limits),
                )
                .unwrap_err(),
            );
            assert!(
                matches!(error, ReferenceCodecError::HelperUnavailable { pointer, .. }
                if pointer == "/task_product/queue_bounds/0/interarrival")
            );
        }
        for rational in [
            json!({"numerator":"1"}),
            json!({"numerator":1,"denominator":"2"}),
            json!({"numerator":"1","denominator":"0"}),
            json!({"numerator":"1","denominator":"-2"}),
            json!({"numerator":"2","denominator":"4"}),
        ] {
            let mut wire = original.clone();
            wire["queue_bounds"][0]["interarrival"] = rational;
            let expected =
                crate::certificate::task_product::task_product_from_wire(&wire).unwrap_err();
            let error = crate::certificate::task_product::task_product_from_wire_with_references(
                &wire,
                &mut codec.scope(&exec, 64, limits),
            )
            .unwrap_err();
            assert!(
                matches!(error, crate::TaskProductReferenceError::Shape(actual) if actual == expected)
            );
        }
    });
}

#[trace("FR-277-AC-13", "FR-277-AC-15")]
#[test]
fn reference_scalar_cancellation_and_checked_capacity_keep_the_original_cause() {
    with_carrier_codec(|codec| {
        let limits = filament_canonical::Limits::new(1_000_000);
        let mut wire = certificate(Some(product(2))).to_wire(json!(null)).unwrap();
        wire["task_product"]["queue_bounds"][1]["work_upper"]["numerator"] =
            Value::String("9".repeat(200));
        for (cause, expected) in [
            (CancelCause::Requested, StopCause::Cancelled),
            (CancelCause::Deadline, StopCause::Deadline),
        ] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let root = Root::with_cancel(&cancel);
            let exec = root.exec();
            let error = reference(
                crate::ZoneCertificate::from_wire_with_references(
                    &wire,
                    (),
                    None,
                    &mut codec.scope(&exec, 64, limits),
                )
                .unwrap_err(),
            );
            assert!(stopped(&error, expected), "{error:?}");
        }
        let starved = Root::new().with_retained_bytes(0);
        let starved = starved.exec();
        let mut scope = codec.scope(&starved, 64, limits);
        let error = scope.resource_vec::<u8>(32).unwrap_err();
        assert!(stopped(&error, StopCause::StorageLimit), "{error:?}");
        drop(scope);
        assert_eq!(starved.storage().budget().live(), 0);
        let root = Root::new();
        let exec = root.exec();
        let mut scope = codec.scope(&exec, 64, limits);
        assert!(matches!(
            scope.resource_vec::<Value>(usize::MAX),
            Err(ReferenceCodecError::Key {
                source: ModelKeyError::SizeOverflow,
                ..
            })
        ));
        assert_eq!(exec.storage().budget().live(), 0);
    });
}
