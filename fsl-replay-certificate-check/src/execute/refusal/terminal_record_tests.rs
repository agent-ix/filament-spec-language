// SPDX-License-Identifier: AGPL-3.0-or-later
//! How a replay refusal settles a terminal record and renders its location.

use super::ReplayRefusal;
use crate::proof_result::*;
use crate::shared_wire::LocatedReason;
use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::trace;

/// FR-121-AC-16 (ADR-013 C-09): a replay refusal after a backend run
/// settles `Inconclusive(ReplayRefused)` with the refusal's own code; a
/// fault settles `Failed`.
#[trace("TC-516", "FR-121-AC-16")]
#[test]
fn a_replay_refusal_settles_inconclusive_with_its_code_and_a_fault_failed() {
    use filament_semantic_value::catalog::InternalFault;

    let refusal = ReplayRefusal::UnboundParameter(crate::test_support::fixture_node(1));
    assert!(matches!(
        TerminalValue::from(&refusal),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(code))
            if code == refusal.code()
    ));
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(
        TerminalValue::from(&refusal).category(),
        Category::Inconclusive
    );

    let fault = ReplayRefusal::Fault(InternalFault::new("replay", "broken"));
    assert!(matches!(TerminalValue::from(&fault), TerminalValue::Failed));
    let admission_fault = ReplayRefusal::Admission(AdmissionFailure::Fault(InternalFault::new(
        "admission",
        "broken",
    )));
    assert!(matches!(
        TerminalValue::from(&admission_fault),
        TerminalValue::Failed
    ));

    let runtime_invariant =
        ReplayRefusal::RuntimeInvariant(filament_semantic_value::catalog::CatalogCode::new(
            "runtime_invariant",
            "established-invariant-broken",
        ));
    assert_eq!(runtime_invariant.code(), Code::RuntimeInvariant);
    assert_eq!(
        runtime_invariant.cause(),
        Some("established-invariant-broken")
    );
    assert!(matches!(
        TerminalValue::from(&runtime_invariant),
        TerminalValue::Failed
    ));
}

#[test]
#[trace("TC-3306", "FR-1067-AC-6")]
fn an_observed_temporal_input_keeps_its_invalid_value_text() {
    let error = ReplayRefusal::ObservedTemporalInput(LocatedReason::new(
        "/replay/observed_counterexample/prefix",
        "an observed counterexample must contain at least one document",
    ));
    assert_eq!(
        error.to_string(),
        "invalid_runtime_input/invalid-value at /replay/observed_counterexample/prefix: an observed counterexample must contain at least one document"
    );
}

#[trace("FR-1051-AC-43", "FR-121-AC-16", "FR-286-AC-43")]
#[test]
fn package_wire_read_preserves_native_limits_loci_and_allocation() {
    use crate::execute::refusal::ReplayAllocation;
    let native = filament_canonical::read(b"{}", 0).unwrap_err();
    let limited = ReplayRefusal::PackageWireRead(native);
    assert_eq!(limited.code(), Code::StageLimitExceeded);
    assert_eq!(limited.cause(), Some("input-bytes-exceeded"));
    assert!(matches!(limited, ReplayRefusal::PackageWireRead(
        filament_canonical::ReadError::Limit(limit)
    ) if limit.kind == filament_canonical::LimitKind::InputBytes
        && limit.bound == 0 && limit.required == 2));
    assert!(matches!(
        TerminalValue::from(&limited),
        TerminalValue::Inconclusive(_)
    ));

    let allocated = ReplayRefusal::PackageWireRead(filament_canonical::ReadError::Allocation {
        requested: 123_457,
    });
    assert_eq!(allocated.code(), Code::ResourceExhausted);
    assert_eq!(allocated.native_allocation_requested(), Some(123_457));
    assert!(matches!(
        TerminalValue::from(&allocated),
        TerminalValue::Inconclusive(_)
    ));

    for native in [
        filament_canonical::read(b"{", 1_000).unwrap_err(),
        filament_canonical::ReadError::ReservationDenied { requested: 234_569 },
        filament_canonical::ReadError::AdmissionDenied {
            request: filament_canonical::ReservationRequest::Capacity { bytes: 345_679 },
        },
    ] {
        let refused = ReplayRefusal::PackageWireRead(native.clone());
        assert!(
            matches!(&refused, ReplayRefusal::PackageWireRead(retained) if retained == &native)
        );
        match native {
            filament_canonical::ReadError::Malformed { .. } => {
                assert_eq!(refused.code(), Code::InvalidPackage);
            }
            filament_canonical::ReadError::ReservationDenied { .. } => {
                assert_eq!(refused.code(), Code::ResourceExhausted);
                assert_eq!(refused.native_allocation_requested(), None);
            }
            _ => {
                assert_eq!(refused.code(), Code::RuntimeInvariant);
                assert_eq!(refused.cause(), Some("established-invariant-broken"));
            }
        }
    }

    for bytes in [
        b"{\"member\":1e400}".as_slice(),
        b"{\"member\":0,\"member\":1}",
    ] {
        let native = filament_canonical::read(bytes, 1_000).unwrap_err();
        let refused = ReplayRefusal::PackageWireRead(native);
        assert_eq!(refused.code(), Code::InvalidPackage);
        assert_eq!(refused.pointer().as_deref(), Some("/member"));
        assert!(
            matches!(&refused, ReplayRefusal::PackageWireRead(
            filament_canonical::ReadError::NumberOutOfRange { offset, pointer, lexeme }
        ) if *offset == 10 && pointer == "/member" && lexeme == "1e400")
                || matches!(&refused, ReplayRefusal::PackageWireRead(
                filament_canonical::ReadError::DuplicateName { offset, pointer }
            ) if *offset == 12 && pointer == "/member")
        );
    }
}
