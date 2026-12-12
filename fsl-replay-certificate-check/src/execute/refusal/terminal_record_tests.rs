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
