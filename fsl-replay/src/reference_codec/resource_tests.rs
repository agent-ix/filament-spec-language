// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real package-bound scalar carrier resource boundaries.

use filament_exact::{
    Cancel, CancelCause, Integer, IntegerDecimalBudget, Rational, Reservation, ReservationDenied,
};
use fsl_eval::simulation::model::ModelKeyError;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{ReferenceCodecError, ReferenceHelper, ReferenceScope};

struct Budget {
    work: u64,
    storage: usize,
    spent_work: u64,
    spent_storage: usize,
    trip: Option<Cancel>,
}

impl Budget {
    fn new(work: u64, storage: usize) -> Self {
        Self {
            work,
            storage,
            spent_work: 0,
            spent_storage: 0,
            trip: None,
        }
    }
}

impl Reservation for Budget {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.storage = self.storage.checked_sub(bytes).ok_or(ReservationDenied)?;
        self.spent_storage += bytes;
        Ok(())
    }
}

impl IntegerDecimalBudget for Budget {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.work = self.work.checked_sub(units).ok_or(ReservationDenied)?;
        self.spent_work += units;
        if units >= 4_000 {
            if let Some(cancel) = &self.trip {
                cancel.cancel(CancelCause::Deadline);
            }
        }
        Ok(())
    }
}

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
    crate::TaskProductCertificate::closed_no_release_product(vec![row; rows]).unwrap()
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

fn denied(error: ReferenceCodecError) {
    assert!(
        matches!(
            error,
            ReferenceCodecError::Key {
                source: ModelKeyError::Denied,
                ..
            }
        ),
        "{error:?}"
    );
}

#[trace("FR-277-AC-13")]
#[test]
fn reference_scalar_carriers_share_exact_work_storage_and_native_roundtrips() {
    super::tests::with_carrier_codec(|codec| {
        for product in [None, Some(product(2))] {
            let certificate = certificate(product);
            let identity = json!({"name": "scalar\n雪\""});
            let expected = certificate.to_wire(identity.clone()).unwrap();
            let cancel = Cancel::new();
            let limits = filament_canonical::Limits::new(1_000_000);
            let mut measured = Budget::new(10_000_000, 10_000_000);
            let actual = certificate
                .to_wire_with_references(
                    identity.clone(),
                    None,
                    &mut codec.scope(&mut measured, &cancel, 64, limits),
                )
                .unwrap();
            assert_eq!(
                actual, expected,
                "scalar wire retains the legacy canonical carrier"
            );
            assert!(measured.spent_work > 0 && measured.spent_storage > 0);
            let mut exact = Budget::new(measured.spent_work, measured.spent_storage);
            assert_eq!(
                certificate
                    .to_wire_with_references(
                        identity.clone(),
                        None,
                        &mut codec.scope(&mut exact, &cancel, 64, limits)
                    )
                    .unwrap(),
                expected
            );
            assert_eq!((exact.work, exact.storage), (0, 0));
            for (work, storage) in [
                (measured.spent_work - 1, measured.spent_storage),
                (measured.spent_work, measured.spent_storage - 1),
            ] {
                let mut short = Budget::new(work, storage);
                denied(reference(
                    certificate
                        .to_wire_with_references(
                            identity.clone(),
                            None,
                            &mut codec.scope(&mut short, &cancel, 64, limits),
                        )
                        .unwrap_err(),
                ));
            }
            let mut restored_budget = Budget::new(10_000_000, 10_000_000);
            let (restored, restored_identity) = crate::ZoneCertificate::from_wire_with_references(
                &expected,
                (),
                None,
                &mut codec.scope(&mut restored_budget, &cancel, 64, limits),
            )
            .unwrap();
            assert_eq!(restored_identity, identity);
            assert_eq!(restored.to_wire(restored_identity).unwrap(), expected);
            let mut exact = Budget::new(restored_budget.spent_work, restored_budget.spent_storage);
            crate::ZoneCertificate::from_wire_with_references(
                &expected,
                (),
                None,
                &mut codec.scope(&mut exact, &cancel, 64, limits),
            )
            .unwrap();
            assert_eq!((exact.work, exact.storage), (0, 0));
            for (work, storage) in [
                (
                    restored_budget.spent_work - 1,
                    restored_budget.spent_storage,
                ),
                (
                    restored_budget.spent_work,
                    restored_budget.spent_storage - 1,
                ),
            ] {
                let mut short = Budget::new(work, storage);
                denied(reference(
                    crate::ZoneCertificate::from_wire_with_references(
                        &expected,
                        (),
                        None,
                        &mut codec.scope(&mut short, &cancel, 64, limits),
                    )
                    .unwrap_err(),
                ));
            }
        }
    });
}

#[trace("FR-277-AC-13")]
#[test]
fn reference_scalar_groups_cannot_reset_the_original_budget() {
    super::tests::with_carrier_codec(|codec| {
        let cancel = Cancel::new();
        let limits = filament_canonical::Limits::new(1_000_000);
        let single = product(1);
        let combined = product(2);
        for restore in [false, true] {
            let convert = |product: &crate::TaskProductCertificate,
                           scope: &mut ReferenceScope<'_, '_, '_, '_>| {
                if restore {
                    crate::TaskProductCertificate::from_wire_with_references(
                        &product.to_wire().unwrap(),
                        scope,
                    )
                    .map(|_| ())
                } else {
                    product.to_wire_with_references(scope).map(|_| ())
                }
            };
            let mut measured = Budget::new(10_000_000, 10_000_000);
            convert(
                &single,
                &mut codec.scope(&mut measured, &cancel, 64, limits),
            )
            .unwrap();
            for _ in 0..2 {
                let mut fresh = Budget::new(measured.spent_work, measured.spent_storage);
                convert(&single, &mut codec.scope(&mut fresh, &cancel, 64, limits)).unwrap();
            }
            for (work, storage) in [
                (measured.spent_work, 10_000_000),
                (10_000_000, measured.spent_storage),
            ] {
                let mut budget = Budget::new(work, storage);
                let error = convert(
                    &combined,
                    &mut codec.scope(&mut budget, &cancel, 64, limits),
                )
                .unwrap_err();
                let crate::TaskProductReferenceError::Reference(error) = error else {
                    panic!("resource denial")
                };
                denied(error);
            }
        }
    });
}

#[trace("FR-277-AC-13", "FR-277-AC-15")]
#[test]
fn reference_scalar_rational_refusal_preserves_shape_and_supported_integers() {
    super::tests::with_carrier_codec(|codec| {
        let cancel = Cancel::new();
        let limits = filament_canonical::Limits::new(1_000_000);
        let original = product(1).to_wire().unwrap();
        for numerator in ["3", "340282366920938463463374607431768211457"] {
            let mut wire = original.clone();
            wire["queue_bounds"][0]["interarrival"] =
                json!({"numerator":numerator,"denominator":"1"});
            let mut budget = Budget::new(10_000_000, 10_000_000);
            let restored = crate::TaskProductCertificate::from_wire_with_references(
                &wire,
                &mut codec.scope(&mut budget, &cancel, 64, limits),
            )
            .unwrap();
            assert_eq!(restored.to_wire().unwrap(), wire);
        }
        for rational in [
            json!({"numerator":"1","denominator":"2"}),
            json!({"numerator":"340282366920938463463374607431768211457","denominator":"2"}),
        ] {
            let mut wire = original.clone();
            wire["queue_bounds"][0]["interarrival"] = rational;
            let mut budget = Budget::new(10_000_000, 10_000_000);
            let error = crate::TaskProductCertificate::from_wire_with_references(
                &wire,
                &mut codec.scope(&mut budget, &cancel, 64, limits),
            )
            .unwrap_err();
            assert!(matches!(error, crate::TaskProductReferenceError::Reference(
                ReferenceCodecError::HelperUnavailable { helper: ReferenceHelper::RationalConstruction,
                    tracking: "QSL-3916", pointer }) if pointer == "/queue_bounds/0/interarrival"));
            let native = crate::TaskProductCertificate::from_wire(&wire).unwrap();
            let mut budget = Budget::new(10_000_000, 10_000_000);
            assert_eq!(
                native
                    .to_wire_with_references(&mut codec.scope(&mut budget, &cancel, 64, limits))
                    .unwrap(),
                wire,
                "a missing constructor never disables rational encoding"
            );
            let nested = certificate(Some(native)).to_wire(json!(null)).unwrap();
            let mut budget = Budget::new(10_000_000, 10_000_000);
            let error = reference(
                crate::ZoneCertificate::from_wire_with_references(
                    &nested,
                    (),
                    None,
                    &mut codec.scope(&mut budget, &cancel, 64, limits),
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
            let expected = crate::TaskProductCertificate::from_wire(&wire).unwrap_err();
            let mut budget = Budget::new(10_000_000, 10_000_000);
            let error = crate::TaskProductCertificate::from_wire_with_references(
                &wire,
                &mut codec.scope(&mut budget, &cancel, 64, limits),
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
    super::tests::with_carrier_codec(|codec| {
        let limits = filament_canonical::Limits::new(1_000_000);
        let mut wire = certificate(Some(product(2))).to_wire(json!(null)).unwrap();
        wire["task_product"]["queue_bounds"][1]["work_upper"]["numerator"] =
            Value::String("9".repeat(200));
        let cancel = Cancel::new();
        let mut budget = Budget::new(10_000_000, 10_000_000);
        budget.trip = Some(cancel.clone());
        let error = reference(
            crate::ZoneCertificate::from_wire_with_references(
                &wire,
                (),
                None,
                &mut codec.scope(&mut budget, &cancel, 64, limits),
            )
            .unwrap_err(),
        );
        assert!(
            matches!(error, ReferenceCodecError::Key { source: ModelKeyError::Cancelled(CancelCause::Deadline), pointer }
            if pointer == "/task_product/queue_bounds/1/work_upper/numerator")
        );
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let mut budget = Budget::new(10_000_000, 10_000_000);
            let error = reference(
                crate::ZoneCertificate::from_wire_with_references(
                    &wire,
                    (),
                    None,
                    &mut codec.scope(&mut budget, &cancel, 64, limits),
                )
                .unwrap_err(),
            );
            assert!(
                matches!(error, ReferenceCodecError::Key { source: ModelKeyError::Cancelled(actual), .. } if actual == cause)
            );
            assert_eq!((budget.spent_work, budget.spent_storage), (0, 0));
        }
        let cancel = Cancel::new();
        let mut budget = Budget::new(10_000_000, 0);
        let mut scope = codec.scope(&mut budget, &cancel, 64, limits);
        denied(scope.resource_vec::<u8>(32).unwrap_err());
        drop(scope);
        assert_eq!(budget.spent_storage, 0);
        let mut budget = Budget::new(10_000_000, 10_000_000);
        let mut scope = codec.scope(&mut budget, &cancel, 64, limits);
        assert!(matches!(
            scope.resource_vec::<Value>(usize::MAX),
            Err(ReferenceCodecError::Key {
                source: ModelKeyError::SizeOverflow,
                ..
            })
        ));
        assert_eq!(budget.spent_storage, 0);
    });
}
