// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real package-bound scalar carrier resource boundaries.

use filament_exact::{
    Cancel, CancelCause, Integer, IntegerDecimalBudget, Rational, Reservation, ReservationDenied,
};
use fsl_eval::simulation::model::ModelKeyError;
use fsl_semantics::check::capability_wire;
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
                        capability_wire(product).unwrap(),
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
            assert_eq!(capability_wire(restored).unwrap(), wire);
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

#[trace("FR-895-AC-58")]
#[test]
fn admitted_native_number_clone_charges_original_spelling_before_owned_copy() {
    // Parsing creates this already-owned input before the measured clone boundary.
    let number: serde_json::Number = "123456789012345678901234567890.125e+99".parse().unwrap();
    let bytes = number.as_str().len();
    let cancel = Cancel::new();
    let mut exact = Budget::new(bytes as u64, bytes);
    let actual = super::Admission::new(&mut exact, &cancel, None)
        .json_number_clone(&number)
        .unwrap();
    assert_eq!(actual.as_str(), number.as_str());
    assert_eq!((exact.work, exact.storage), (0, 0));
    assert_eq!(
        (exact.spent_work, exact.spent_storage),
        (bytes as u64, bytes)
    );

    let mut work_short = Budget::new(bytes as u64 - 1, bytes);
    assert!(matches!(
        super::Admission::new(&mut work_short, &cancel, None).json_number_clone(&number),
        Err(ModelKeyError::Denied)
    ));
    assert_eq!(work_short.spent_storage, 0);
    let mut storage_short = Budget::new(bytes as u64, bytes - 1);
    assert!(matches!(
        super::Admission::new(&mut storage_short, &cancel, None).json_number_clone(&number),
        Err(ModelKeyError::Denied)
    ));
    assert_eq!(storage_short.spent_work, bytes as u64);
    assert_eq!(storage_short.spent_storage, 0);
}

#[trace("FR-895-AC-57", "FR-895-AC-58")]
#[test]
fn admitted_native_number_clone_preserves_deadline_before_storage() {
    let text = format!("1{}", "0".repeat(4_000));
    let number: serde_json::Number = text.parse().unwrap();
    let cancel = Cancel::new();
    let mut budget = Budget::new(10_000, 10_000);
    budget.trip = Some(cancel.clone());
    assert!(matches!(
        super::Admission::new(&mut budget, &cancel, None).json_number_clone(&number),
        Err(ModelKeyError::Cancelled(CancelCause::Deadline))
    ));
    assert_eq!(budget.spent_work, number.as_str().len() as u64);
    assert_eq!(budget.spent_storage, 0);
}

#[trace("FR-895-AC-57", "FR-895-AC-58")]
#[test]
fn written_native_json_integer_boundaries_admit_exact_digits_before_construction() {
    use filament_canonical::{Limits, Node};
    let cancel = Cancel::new();
    let limit = 1_i64 << 53;
    for integer in [-limit, -limit + 1, -1, 0, limit - 1, limit] {
        // The actual original integer writer, not an arbitrary text input,
        // establishes the source representation before the measured boundary.
        let bytes = filament_canonical::to_vec(&integer, Limits::new(128)).unwrap();
        let document = filament_canonical::read(&bytes, 128).unwrap();
        let Node::Number(number) = document.root().node() else {
            panic!("integer writer emits a number")
        };
        let text = integer.to_string();
        let digits = text.len();
        let work = 1 + 2 * digits as u64;
        let mut exact = Budget::new(work, digits);
        let actual = super::Admission::new(&mut exact, &cancel, None)
            .json_written_integer(number)
            .unwrap();
        assert_eq!(actual.as_str(), text);
        assert_eq!(
            (exact.work, exact.storage),
            (0, 0),
            "only actual owned digit bytes, no parser private growth tariff"
        );
        let mut storage_short = Budget::new(work, digits - 1);
        assert!(matches!(
            super::Admission::new(&mut storage_short, &cancel, None).json_written_integer(number),
            Err(ModelKeyError::Denied)
        ));
        assert_eq!(
            storage_short.spent_storage, 0,
            "number construction follows its full digit reservation"
        );
        let mut work_short = Budget::new(work - 1, digits);
        assert!(matches!(
            super::Admission::new(&mut work_short, &cancel, None).json_written_integer(number),
            Err(ModelKeyError::Denied)
        ));
        assert_eq!(work_short.spent_storage, 0);
    }
    assert!(
        filament_canonical::to_vec(&(limit + 1), Limits::new(128)).is_err(),
        "original integer writer refuses beyond its exact bound"
    );
    let fractional = filament_canonical::to_vec(&1.25_f64, Limits::new(128)).unwrap();
    let document = filament_canonical::read(&fractional, 128).unwrap();
    let Node::Number(number) = document.root().node() else {
        panic!("number")
    };
    let mut budget = Budget::new(1000, 1000);
    assert!(matches!(
        super::Admission::new(&mut budget, &cancel, None).json_written_integer(number),
        Err(ModelKeyError::Unsupported(
            "native-written integral JSON number"
        ))
    ));
    assert_eq!(
        budget.spent_storage, 0,
        "unsupported numeric source stops before number allocation"
    );
    for untrusted in ["9007199254740993", "1e2", "-0"] {
        let document = filament_canonical::read(untrusted.as_bytes(), 128).unwrap();
        let Node::Number(number) = document.root().node() else {
            panic!("number")
        };
        let mut budget = Budget::new(1000, 1000);
        assert!(
            matches!(
                super::Admission::new(&mut budget, &cancel, None).json_written_integer(number),
                Err(ModelKeyError::Unsupported(
                    "native-written integer spelling"
                ))
            ),
            "no rounded/respelt untrusted number becomes output"
        );
    }
}

const RECORDING_HINT_IDENTITY: filament_semantic_value::identity_limits::IdentityLimits =
    filament_semantic_value::identity_limits::IdentityLimits {
        input_bytes: 1_000_000,
    };

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn recording_number_hints_preserve_exact_original_families_and_safe_new_integer() {
    let text = r#"{"numbers":[9007199254740993,1.50,-0,1e+40,-2.125e-30],"new":2}"#;
    let original: Value = serde_json::from_str(text).expect("owned original numbers");
    // serde's original owned integer Number normalizes authored -0 to 0.
    // Candidate wire must follow that immutable owner's actual serialization.
    let serialized = serde_json::to_string(&original).expect("original produced serialization");
    assert_eq!(original["numbers"][2].as_number().unwrap().as_str(), "0");
    let candidate = serialized.replace("\"new\":2", "\"new\":3");
    let document = filament_canonical::read(candidate.as_bytes(), u64::MAX)
        .expect("one original canonical document");
    let cancel = Cancel::new();
    let mut budget = Budget::new(1_000_000, 1_000_000);
    let actual = super::materialize_recording_document_with_budget(
        &document,
        &original,
        &mut budget,
        &cancel,
        RECORDING_HINT_IDENTITY,
    )
    .unwrap_or_else(|error| panic!("exact original lexical number hints: {error:?}"));
    for (index, expected) in ["9007199254740993", "1.50", "0", "1e+40", "-2.125e-30"]
        .iter()
        .enumerate()
    {
        assert_eq!(
            actual["numbers"][index]
                .as_number()
                .expect("owned number")
                .as_str(),
            *expected
        );
    }
    assert_eq!(
        actual["new"]
            .as_number()
            .expect("safe independently materialized integer")
            .as_str(),
        "3"
    );
    let authored = filament_canonical::read(text.as_bytes(), u64::MAX).unwrap();
    assert!(
        matches!(
            super::materialize_recording_document_with_budget(&authored, &original, &mut budget, &cancel, RECORDING_HINT_IDENTITY),
            Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer == "/numbers/2"
        ),
        "raw -0 cannot borrow the original owner's normalized 0 token"
    );
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn recording_number_hints_reject_lexical_changes_and_foreign_array_positions() {
    let original: Value = serde_json::from_str(r#"{"a/b~c":[1.50,2.50]}"#).unwrap();
    let cancel = Cancel::new();
    for candidate in [r#"{"a/b~c":[1.50,2.500]}"#, r#"{"a/b~c":[2.50,1.50]}"#] {
        let document = filament_canonical::read(candidate.as_bytes(), u64::MAX).unwrap();
        let mut budget = Budget::new(1_000_000, 1_000_000);
        match super::materialize_recording_document_with_budget(
            &document,
            &original,
            &mut budget,
            &cancel,
            RECORDING_HINT_IDENTITY,
        ) {
            Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) => assert_eq!(
                pointer,
                if candidate.contains("2.500]") {
                    "/a~1b~0c/1"
                } else {
                    "/a~1b~0c/0"
                }
            ),
            _ => panic!("a numeric token at another position never lends its owner"),
        }
    }
    let rounded = filament_canonical::read(b"9007199254740993", u64::MAX).unwrap();
    let mut budget = Budget::new(1_000_000, 1_000_000);
    assert!(
        matches!(super::materialize_recording_document_with_budget(&rounded, &json!(0), &mut budget, &cancel, RECORDING_HINT_IDENTITY),
        Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer.is_empty())
    );
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn recording_number_hints_keep_exact_work_storage_and_cancellation() {
    let original: Value =
        serde_json::from_str(r#"{"value":[12345678901234567890.125e+30]}"#).unwrap();
    let document =
        filament_canonical::read(br#"{"value":[12345678901234567890.125e+30]}"#, u64::MAX).unwrap();
    let cancel = Cancel::new();
    let mut measure = Budget::new(1_000_000, 1_000_000);
    super::materialize_recording_document_with_budget(
        &document,
        &original,
        &mut measure,
        &cancel,
        RECORDING_HINT_IDENTITY,
    )
    .unwrap_or_else(|_| panic!("measure original materializer"));
    let (work, storage) = (measure.spent_work, measure.spent_storage);
    let mut exact = Budget::new(work, storage);
    super::materialize_recording_document_with_budget(
        &document,
        &original,
        &mut exact,
        &cancel,
        RECORDING_HINT_IDENTITY,
    )
    .unwrap_or_else(|_| panic!("exact allowance has no duplicate ownership charge"));
    assert_eq!((exact.work, exact.storage), (0, 0));
    for (work, storage) in [(work - 1, storage), (work, storage - 1)] {
        let mut short = Budget::new(work, storage);
        assert!(matches!(
            super::materialize_recording_document_with_budget(
                &document,
                &original,
                &mut short,
                &cancel,
                RECORDING_HINT_IDENTITY
            ),
            Err(super::RecordingJsonBuildError::Key(ModelKeyError::Denied))
        ));
    }
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let mut unspent = Budget::new(1_000_000, 1_000_000);
        assert!(
            matches!(super::materialize_recording_document_with_budget(&document, &original, &mut unspent, &cancel, RECORDING_HINT_IDENTITY),
            Err(super::RecordingJsonBuildError::Key(ModelKeyError::Cancelled(actual))) if actual == cause)
        );
        assert_eq!((unspent.spent_work, unspent.spent_storage), (0, 0));
    }
}

#[test]
#[trace("FR-286-AC-26", "FR-286-AC-32", "FR-895-AC-57", "FR-895-AC-58")]
fn recording_number_hints_accept_actual_native_canonical_spelling_without_rounding() {
    let original: Value = serde_json::from_str(r#"{"a":1.50,"b":0.0000001,"c":1}"#).unwrap();
    // This is the exact owner NativeResult::to_bytes calls, not serde's spelling.
    let produced = fsl_foundation::canonical_json::encode_value(&original).unwrap();
    assert_eq!(produced, br#"{"a":1.5,"b":1e-7,"c":1}"#);
    let cancel = Cancel::new();
    for candidate in [
        produced.as_slice(),
        br#"{"a":1.5,"b":1e-7,"c":2}"#.as_slice(),
    ] {
        let document = filament_canonical::read(candidate, u64::MAX).unwrap();
        let mut budget = Budget::new(1_000_000, 1_000_000);
        let actual = super::materialize_recording_document_with_budget(
            &document,
            &original,
            &mut budget,
            &cancel,
            RECORDING_HINT_IDENTITY,
        )
        .unwrap_or_else(|error| panic!("original canonical scalar correspondence: {error:?}"));
        assert_eq!(actual["a"].as_number().unwrap().as_str(), "1.50");
        assert_eq!(actual["b"].as_number().unwrap().as_str(), "0.0000001");
        assert_eq!(
            actual["c"],
            if candidate == produced.as_slice() {
                json!(1)
            } else {
                json!(2)
            }
        );
    }
    let document = filament_canonical::read(&produced, u64::MAX).unwrap();
    let mut measured = Budget::new(1_000_000, 1_000_000);
    super::materialize_recording_document_with_budget(
        &document,
        &original,
        &mut measured,
        &cancel,
        RECORDING_HINT_IDENTITY,
    )
    .unwrap();
    let (work, storage) = (measured.spent_work, measured.spent_storage);
    let mut exact = Budget::new(work, storage);
    super::materialize_recording_document_with_budget(
        &document,
        &original,
        &mut exact,
        &cancel,
        RECORDING_HINT_IDENTITY,
    )
    .unwrap();
    assert_eq!((exact.work, exact.storage), (0, 0));
    for (work, storage) in [(work - 1, storage), (work, storage - 1)] {
        let mut short = Budget::new(work, storage);
        assert!(matches!(
            super::materialize_recording_document_with_budget(
                &document,
                &original,
                &mut short,
                &cancel,
                RECORDING_HINT_IDENTITY,
            ),
            Err(super::RecordingJsonBuildError::Key(ModelKeyError::Denied))
        ));
    }
    let unsafe_original: Value = serde_json::from_str(r#"{"a":9007199254740993}"#).unwrap();
    assert!(matches!(
        fsl_foundation::canonical_json::encode_value(&unsafe_original),
        Err(fsl_foundation::canonical_json::CanonicalJsonError::UnsafeInteger { .. })
    ));
    let rounded = filament_canonical::read(br#"{"a":9007199254740992}"#, u64::MAX).unwrap();
    let mut budget = Budget::new(1_000_000, 1_000_000);
    assert!(
        matches!(super::materialize_recording_document_with_budget(&rounded, &unsafe_original, &mut budget, &cancel, RECORDING_HINT_IDENTITY),
        Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer == "/a")
    );
    let unrelated =
        filament_canonical::read(br#"{"a":1.5,"b":1e-7,"c":2,"d":0.33}"#, u64::MAX).unwrap();
    assert!(
        matches!(super::materialize_recording_document_with_budget(&unrelated, &original, &mut budget, &cancel, RECORDING_HINT_IDENTITY),
        Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer == "/d")
    );
}
