// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cause codec failures written as outcome documents.

use filament_exact::{IntegerReserveError, ValueFundingError};
use filament_semantic_value::declaration::EnvironmentFailure;
use fsl_foundation::budget::OutputAdmissionFailure;
use fsl_foundation::value_wire::ValueWireError;
use fsl_foundation::Code;
use fsl_replay_base::result::{CauseCodecError, IncompleteProjectionNativeFailure};
use fsl_replay_certificate_check::execute::refusal::ReplayAllocation as _;
use ix_trace_rs::trace;

/// Owner-denied rows publish no partial result and retain native counters.
#[test]
#[trace("FR-286-AC-21")]
fn codec_diagnostic_keeps_direct_and_nested_owner_denials() {
    for error in [
        CauseCodecError::OutputAdmission(OutputAdmissionFailure::Work {
            limit: 19,
            consumed: 17,
            requested: 3,
        }),
        CauseCodecError::IncompleteProjectionAdmission(OutputAdmissionFailure::OutputBytes {
            limit: u64::MAX,
            consumed: u64::MAX - 1,
            requested: 2,
        }),
        CauseCodecError::IdentityComparison(ValueFundingError::Policy(
            OutputAdmissionFailure::Work {
                limit: 29,
                consumed: 23,
                requested: 7,
            },
        )),
        CauseCodecError::ProofBasisIdentityCopy(ValueFundingError::Policy(
            OutputAdmissionFailure::OutputBytes {
                limit: 31,
                consumed: 29,
                requested: 3,
            },
        )),
    ] {
        let original = error
            .output_admission_failure()
            .expect("original typed denial");
        let pointer = std::ptr::from_ref(original);
        let (setting, limit, consumed, requested) = match original {
            OutputAdmissionFailure::Work {
                limit,
                consumed,
                requested,
            } => ("accounting.work_units", limit, consumed, requested),
            OutputAdmissionFailure::OutputBytes {
                limit,
                consumed,
                requested,
            } => ("emit.output_bytes", limit, consumed, requested),
        };
        let (code, cause) =
            fsl_replay_base::shared_wire::diagnostic::output_admission_catalog(original);
        let diagnostic =
            fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic::from_cause_codec_error(&error);
        let wire = serde_json::to_value(&diagnostic).expect("canonical diagnostic");
        assert_eq!(wire["code"], code.as_str());
        assert_eq!(wire["cause"], cause);
        assert_eq!(
            wire["details"],
            serde_json::json!({
                "kind": cause, "setting": setting, "bound": limit.to_string(),
                "actual": (u128::from(*consumed) + u128::from(*requested)).to_string(),
            })
        );
        assert_eq!(
            wire["details"]
                .as_object()
                .unwrap()
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            ["actual", "bound", "kind", "setting"]
        );
        assert!(matches!(error.output_admission_failure().unwrap(),
            OutputAdmissionFailure::Work { requested: actual, .. }
            | OutputAdmissionFailure::OutputBytes { requested: actual, .. }
            if actual == requested
        ));
        let row = crate::outcome::OutcomeDocument::from_replay_output_failure(4, &error);
        assert_eq!(row.category(), code.category());
        assert!(!row.has_result());
        assert_eq!(row.diagnostics()[0].details(), wire["details"].as_object());
        assert!(row.diagnostics()[0].message().contains(setting));
        assert_eq!(
            std::ptr::from_ref(error.output_admission_failure().unwrap()),
            pointer
        );
        let refusal =
            fsl_replay_certificate_check::execute::refusal::ReplayRefusal::WitnessCodec(error);
        let original = std::ptr::from_ref(refusal.output_admission_failure().unwrap());
        let document = crate::outcome::OutcomeDocument::from_replay_refusal(&refusal);
        assert_eq!(
            document.last_stage(),
            Some(crate::outcome::OutcomeStage::S8)
        );
        assert!(!document.has_result());
        assert_eq!(document.category(), code.category());
        assert_eq!(
            serde_json::to_value(&document.diagnostics()[0]).unwrap(),
            wire
        );
        assert_eq!(
            std::ptr::from_ref(refusal.output_admission_failure().unwrap()),
            original
        );
    }
}

/// Native reserve failures retain their physical amount and do not become
/// invented request-owner counters.
#[test]
#[trace("FR-286-AC-43")]
fn codec_diagnostic_distinguishes_native_allocation_and_capacity() {
    for (error, cause, requested) in [
        (
            CauseCodecError::ProofBasisAllocation { requested: 41 },
            "allocation-failed",
            41,
        ),
        (
            CauseCodecError::ProofBasisIntegerCopy(IntegerReserveError::Allocation {
                requested: 43,
            }),
            "allocation-failed",
            43,
        ),
        (
            CauseCodecError::IdentityComparison(ValueFundingError::Allocation { requested: 47 }),
            "allocation-failed",
            47,
        ),
        (
            CauseCodecError::IdentityComparison(ValueFundingError::Capacity { requested: 53 }),
            "reservation-size-overflow",
            53,
        ),
        (
            CauseCodecError::IncompleteProjectionNative(
                IncompleteProjectionNativeFailure::Allocation { requested: 59 },
            ),
            "allocation-failed",
            59,
        ),
        (
            CauseCodecError::IncompleteProjectionNative(
                IncompleteProjectionNativeFailure::Capacity { requested: 61 },
            ),
            "reservation-size-overflow",
            61,
        ),
        (
            CauseCodecError::ValueWire(ValueWireError::Read(
                filament_canonical::ReadError::Allocation { requested: 67 },
            )),
            "allocation-failed",
            67,
        ),
    ] {
        assert!(error.output_admission_failure().is_none());
        assert_eq!(
            error.native_allocation_requested(),
            (cause == "allocation-failed").then_some(requested)
        );
        let wire = serde_json::to_value(
            fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic::from_cause_codec_error(&error),
        )
        .unwrap();
        assert_eq!(wire["code"], "resource_exhausted");
        assert_eq!(wire["cause"], cause);
        if cause == "allocation-failed" {
            assert_eq!(
                wire["details"],
                serde_json::json!({"requested": requested.to_string()})
            );
            assert_eq!(
                wire["details"]
                    .as_object()
                    .unwrap()
                    .keys()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
                ["requested"]
            );
        } else {
            assert!(
                wire["details"].is_null(),
                "capacity remains in the typed error"
            );
            assert_eq!(error.native_requested_bytes(), Some(requested));
        }
        let refusal =
            fsl_replay_certificate_check::execute::refusal::ReplayRefusal::WitnessCodec(error);
        let document = crate::outcome::OutcomeDocument::from_replay_refusal(&refusal);
        assert_eq!(
            refusal.native_allocation_requested(),
            (cause == "allocation-failed").then_some(requested)
        );
        assert_eq!(
            document.last_stage(),
            Some(crate::outcome::OutcomeStage::S8)
        );
        assert!(!document.has_result());
        assert_eq!(
            serde_json::to_value(&document.diagnostics()[0]).unwrap(),
            wire
        );
    }
    let overflow = CauseCodecError::PathAdmissionSizeOverflow;
    assert_eq!(
        overflow.catalog(),
        (Code::ResourceExhausted, "reservation-size-overflow")
    );
    assert!(
        overflow.native_requested_bytes().is_none(),
        "no fabricated request amount"
    );
    assert_eq!(
        CauseCodecError::OutputAdmissionUnavailable.catalog(),
        (Code::RuntimeInvariant, "established-invariant-broken")
    );
    assert_eq!(
        CauseCodecError::Shape("record").catalog(),
        (Code::OutputFailure, "output-failure")
    );
    for error in [
        CauseCodecError::Shape("record"),
        CauseCodecError::OutputAdmissionUnavailable,
    ] {
        let document = crate::outcome::OutcomeDocument::from_replay_refusal(
            &fsl_replay_certificate_check::execute::refusal::ReplayRefusal::WitnessCodec(error),
        );
        assert!(
            document.last_stage().is_none(),
            "internal failures have no fabricated stage"
        );
    }
    assert_eq!(
        CauseCodecError::ValueWire(ValueWireError::PathAdmissionSizeOverflow).catalog(),
        overflow.catalog(),
    );
    use filament_semantic_value::declaration::{StorageRequest, StorageUnit};
    let storage = CauseCodecError::ValueWire(ValueWireError::Storage {
        member: "record",
        failure: EnvironmentFailure::Capacity(StorageRequest::new(
            71,
            StorageUnit::AdditionalElements,
        )),
    });
    let wire = serde_json::to_value(
        fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic::from_cause_codec_error(&storage),
    )
    .unwrap();
    assert_eq!(wire["cause"], "reservation-size-overflow");
    assert!(
        wire["details"].is_null(),
        "native element amount/unit stay typed"
    );
    let CauseCodecError::ValueWire(ValueWireError::Storage {
        failure: EnvironmentFailure::Capacity(request),
        ..
    }) = &storage
    else {
        panic!("same native storage failure");
    };
    assert_eq!(request.amount(), 71);
    assert_eq!(request.unit(), StorageUnit::AdditionalElements);
    for (failure, expected) in [
        (
            EnvironmentFailure::Allocation(StorageRequest::new(73, StorageUnit::Bytes)),
            serde_json::json!({"requested":"73"}),
        ),
        (
            EnvironmentFailure::Allocation(StorageRequest::new(
                79,
                StorageUnit::AdditionalElements,
            )),
            serde_json::Value::Null,
        ),
        (
            EnvironmentFailure::Capacity(StorageRequest::new(83, StorageUnit::Bytes)),
            serde_json::Value::Null,
        ),
        (
            EnvironmentFailure::Limit(filament_semantic_value::declaration::EnvironmentLimit::new(
                filament_semantic_value::declaration::EnvironmentLimitKind::WorkUnits,
                89,
                97,
            )),
            serde_json::Value::Null,
        ),
    ] {
        let error = CauseCodecError::Storage {
            member: "record",
            failure,
        };
        let wire = serde_json::to_value(
            fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic::from_cause_codec_error(&error),
        )
        .unwrap();
        assert_eq!(
            wire["details"], expected,
            "no added native-storage wire members"
        );
    }
}
