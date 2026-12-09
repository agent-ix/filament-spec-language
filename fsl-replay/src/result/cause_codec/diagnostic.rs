// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed catalog classification of original codec failures (QSL-3899).

use filament_exact::{IntegerReserveError, ValueFundingError};
use fsl_foundation::budget::OutputAdmissionFailure;
use fsl_foundation::value_wire::ValueWireError;
use fsl_foundation::Code;
use ix_trace_rs::implements;

use super::{CauseCodecError, EnvironmentFailure, IncompleteProjectionNativeFailure};

impl CauseCodecError {
    /// Borrow the actual request-owner denial, including nested native codecs.
    /// No native error is relabeled as a synthesized owner refusal.
    #[implements("FR-286-AC-43")]
    pub fn output_admission_failure(&self) -> Option<&OutputAdmissionFailure> {
        match self {
            Self::OutputAdmission(failure)
            | Self::IncompleteProjectionAdmission(failure)
            | Self::IdentityComparison(ValueFundingError::Policy(failure))
            | Self::ProofBasisIdentityCopy(ValueFundingError::Policy(failure)) => Some(failure),
            _ => None,
        }
    }

    /// The original physical allocator's byte request, if the native error
    /// supplies one. Capacity overflow, caller denial and element counts are
    /// not physical allocation requests and never acquire a fabricated size.
    #[implements("FR-286-AC-43")]
    pub fn native_allocation_requested(&self) -> Option<usize> {
        if self.catalog() != (Code::ResourceExhausted, "allocation-failed") {
            return None;
        }
        if let Some(requested) = self.native_requested_bytes() {
            return Some(requested);
        }
        match self {
            Self::Storage {
                failure: EnvironmentFailure::Allocation(request),
                ..
            }
            | Self::ValueWire(ValueWireError::Storage {
                failure: EnvironmentFailure::Allocation(request),
                ..
            }) if request.unit() == filament_semantic_value::declaration::StorageUnit::Bytes => {
                Some(request.amount())
            }
            _ => None,
        }
    }

    /// The catalog pair for the original typed failure. Structural codec
    /// failures retain their existing output-failure classification.
    #[implements("FR-286-AC-43")]
    pub fn catalog(&self) -> (Code, &'static str) {
        if let Some(failure) = self.output_admission_failure() {
            return crate::shared_wire::diagnostic::output_admission_catalog(failure);
        }
        let allocation = (Code::ResourceExhausted, "allocation-failed");
        let capacity = (Code::ResourceExhausted, "reservation-size-overflow");
        let invariant = (Code::RuntimeInvariant, "established-invariant-broken");
        match self {
            Self::ProofBasisIntegerCopy(IntegerReserveError::Allocation { .. })
            | Self::ProofBasisAllocation { .. }
            | Self::IdentityComparison(ValueFundingError::Allocation { .. })
            | Self::ProofBasisIdentityCopy(ValueFundingError::Allocation { .. })
            | Self::IncompleteProjectionNative(IncompleteProjectionNativeFailure::Allocation {
                ..
            })
            | Self::IdentityRead(filament_exact::node_wire::NodeWireError::Allocation) => {
                allocation
            }
            Self::NodeComparisonAllocation(
                filament_contract_model::CheckedNodeComparisonError::Allocation { .. },
            ) => allocation,
            Self::NodeComparisonAllocation(
                filament_contract_model::CheckedNodeComparisonError::Budget(never),
            ) => match *never {},
            Self::PathAdmissionSizeOverflow
            | Self::ValueWire(ValueWireError::PathAdmissionSizeOverflow)
            | Self::IdentityComparison(ValueFundingError::Capacity { .. })
            | Self::ProofBasisIdentityCopy(ValueFundingError::Capacity { .. })
            | Self::IncompleteProjectionNative(IncompleteProjectionNativeFailure::Capacity {
                ..
            }) => capacity,
            Self::OutputAdmissionUnavailable => invariant,
            Self::Storage { failure, .. }
            | Self::ValueWire(ValueWireError::Storage { failure, .. }) => match failure {
                EnvironmentFailure::Allocation(_) => allocation,
                EnvironmentFailure::Capacity(_) => capacity,
                EnvironmentFailure::Limit(_) => {
                    (Code::ResourceExhausted, "insufficient-next-charge")
                }
                EnvironmentFailure::Refused(_) => (Code::OutputFailure, "output-failure"),
            },
            Self::Read(filament_canonical::ReadError::Allocation { .. })
            | Self::ValueWire(ValueWireError::Read(filament_canonical::ReadError::Allocation {
                ..
            }))
            | Self::Canonical(filament_canonical::Error::Allocation { .. })
            | Self::ValueWire(ValueWireError::Canonical(filament_canonical::Error::Allocation {
                ..
            })) => allocation,
            Self::OutputAdmission(_)
            | Self::IncompleteProjectionAdmission(_)
            | Self::IdentityComparison(ValueFundingError::Policy(_))
            | Self::ProofBasisIdentityCopy(ValueFundingError::Policy(_)) => {
                unreachable!("owner denial classified above")
            }
            Self::ProofBasisIntegerCopy(IntegerReserveError::Denied)
            | Self::ValueWire(_)
            | Self::Malformed(_)
            | Self::Digest(_)
            | Self::Integer(_)
            | Self::Empty(_)
            | Self::MissingIndex
            | Self::Read(_)
            | Self::Canonical(_)
            | Self::Shape(_)
            | Self::UnsupportedElement
            | Self::Unresolved(_)
            | Self::Value(_)
            | Self::Spelling(_)
            | Self::IncompleteProjection(_)
            | Self::IdentityRead(_)
            | Self::MissingHybridModel
            | Self::HybridIndex(_)
            | Self::HybridWire(_)
            | Self::HybridKind => (Code::OutputFailure, "output-failure"),
        }
    }

    /// Borrow the original physical byte request, when the native error supplies
    /// one. Type-environment reservations retain their native units separately.
    #[implements("FR-286-AC-43")]
    pub(crate) fn native_requested_bytes(&self) -> Option<usize> {
        match self {
            Self::ProofBasisIntegerCopy(IntegerReserveError::Allocation { requested })
            | Self::ProofBasisAllocation { requested }
            | Self::IdentityComparison(
                ValueFundingError::Allocation { requested }
                | ValueFundingError::Capacity { requested },
            )
            | Self::ProofBasisIdentityCopy(
                ValueFundingError::Allocation { requested }
                | ValueFundingError::Capacity { requested },
            )
            | Self::IncompleteProjectionNative(
                IncompleteProjectionNativeFailure::Allocation { requested }
                | IncompleteProjectionNativeFailure::Capacity { requested },
            )
            | Self::NodeComparisonAllocation(
                filament_contract_model::CheckedNodeComparisonError::Allocation {
                    requested, ..
                },
            )
            | Self::Read(
                filament_canonical::ReadError::Allocation { requested }
                | filament_canonical::ReadError::ReservationDenied { requested },
            )
            | Self::ValueWire(ValueWireError::Read(
                filament_canonical::ReadError::Allocation { requested }
                | filament_canonical::ReadError::ReservationDenied { requested },
            ))
            | Self::Canonical(
                filament_canonical::Error::Allocation { requested }
                | filament_canonical::Error::ReservationDenied { requested },
            )
            | Self::ValueWire(ValueWireError::Canonical(
                filament_canonical::Error::Allocation { requested }
                | filament_canonical::Error::ReservationDenied { requested },
            )) => Some(*requested),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// Owner-denied rows publish no partial replay result and keep the native
    /// counters. The counter assertion additionally follows QSL-3899's ruling.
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
            let (kind, limit, consumed, requested) = match original {
                OutputAdmissionFailure::Work {
                    limit,
                    consumed,
                    requested,
                } => ("work", limit, consumed, requested),
                OutputAdmissionFailure::OutputBytes {
                    limit,
                    consumed,
                    requested,
                } => ("output_bytes", limit, consumed, requested),
            };
            let (code, cause) = crate::shared_wire::diagnostic::output_admission_catalog(original);
            let diagnostic = crate::OutcomeDiagnostic::from_cause_codec_error(&error);
            let wire = serde_json::to_value(&diagnostic).expect("canonical diagnostic");
            assert_eq!(wire["code"], code.as_str());
            assert_eq!(wire["cause"], cause);
            assert_eq!(
                wire["details"],
                serde_json::json!({
                    "limit_kind": kind, "limit": limit, "consumed": consumed,
                })
            );
            assert_eq!(
                wire["details"]
                    .as_object()
                    .unwrap()
                    .keys()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
                ["consumed", "limit", "limit_kind"]
            );
            assert!(matches!(error.output_admission_failure().unwrap(),
                OutputAdmissionFailure::Work { requested: actual, .. }
                | OutputAdmissionFailure::OutputBytes { requested: actual, .. }
                if actual == requested
            ));
            let row = crate::OutcomeDocument::from_replay_output_failure(4, &error);
            let row = serde_json::to_value(row).expect("canonical outcome");
            assert_eq!(row["category"], code.category().as_str());
            assert!(row["result"].is_null());
            assert_eq!(row["diagnostics"][0]["details"], wire["details"]);
            assert_eq!(
                std::ptr::from_ref(error.output_admission_failure().unwrap()),
                pointer
            );
            let refusal = crate::ReplayRefusal::WitnessCodec(error);
            let original = std::ptr::from_ref(refusal.output_admission_failure().unwrap());
            let document = crate::OutcomeDocument::from_replay_refusal(&refusal);
            let document = serde_json::to_value(document).expect("canonical refused replay");
            assert_eq!(document["last_stage"], "S8");
            assert!(document["result"].is_null());
            assert_eq!(document["category"], code.category().as_str());
            assert_eq!(document["diagnostics"][0], wire);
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
                CauseCodecError::IdentityComparison(ValueFundingError::Allocation {
                    requested: 47,
                }),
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
            let wire =
                serde_json::to_value(crate::OutcomeDiagnostic::from_cause_codec_error(&error))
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
            let refusal = crate::ReplayRefusal::WitnessCodec(error);
            let document =
                serde_json::to_value(crate::OutcomeDocument::from_replay_refusal(&refusal))
                    .unwrap();
            assert_eq!(
                refusal.native_allocation_requested(),
                (cause == "allocation-failed").then_some(requested)
            );
            assert_eq!(document["last_stage"], "S8");
            assert!(document["result"].is_null());
            assert_eq!(document["diagnostics"][0], wire);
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
            let document = serde_json::to_value(crate::OutcomeDocument::from_replay_refusal(
                &crate::ReplayRefusal::WitnessCodec(error),
            ))
            .unwrap();
            assert!(
                document["last_stage"].is_null(),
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
        let wire = serde_json::to_value(crate::OutcomeDiagnostic::from_cause_codec_error(&storage))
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
                EnvironmentFailure::Limit(
                    filament_semantic_value::declaration::EnvironmentLimit::new(
                        filament_semantic_value::declaration::EnvironmentLimitKind::WorkUnits,
                        89,
                        97,
                    ),
                ),
                serde_json::Value::Null,
            ),
        ] {
            let error = CauseCodecError::Storage {
                member: "record",
                failure,
            };
            let wire =
                serde_json::to_value(crate::OutcomeDiagnostic::from_cause_codec_error(&error))
                    .unwrap();
            assert_eq!(
                wire["details"], expected,
                "no added native-storage wire members"
            );
        }
    }
}
