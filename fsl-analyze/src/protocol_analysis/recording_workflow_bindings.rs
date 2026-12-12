// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer request adapter for engine-owned workflow binding values.

pub use fsl_engine_protocol::protocol_analysis::recording_workflow_bindings::{
    RecordingWorkflowBinding, RecordingWorkflowBindings, WorkflowBindingsShapeError,
};
#[cfg(feature = "test-support")]
use super::recording::{
    assess_selected_recording_native, assess_selected_recording_native_prefixes, NativeSubject,
    RecordingAssessment, RecordingRefusal, RecordingSelection,
};
#[cfg(feature = "test-support")]
use fsl_engine_protocol::protocol_analysis::recording_input::Input as CheckedPackage;
#[cfg(feature = "test-support")]
use fsl_engine_protocol::protocol_analysis::recording_request::RecordingCompensationLimits;
#[cfg(feature = "test-support")]
use fsl_foundation::WorkflowInstanceKey;
#[cfg(feature = "test-support")]
use std::sync::Arc;
#[cfg(feature = "test-support")]
use ix_trace_rs::implements;
#[cfg(feature = "test-support")]

/// Assess an original native source/package subject through the production
/// raw-row projector and the same crate-private lifecycle entry.
///
/// # Errors
/// Returns the original admission/authority refusal. Post-projection failures
/// remain attached to the retained assessment and its safe row owner.
#[cfg(feature = "test-support")]
pub fn recording_assessment_native<'a, M: fsl_eval::simulation::protocol::MemoryModel + 'static>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'a, M>,
    bytes: &[u8],
    recording_identity: &fsl_semantics::model::observation::DocumentRef,
    compensation_limits: &RecordingCompensationLimits,
    selected_execution_instance: Option<&WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<Arc<RecordingAssessment>, RecordingRefusal> {
    let actual = system.model().input();
    if actual.reference_budget().is_none() {
        return Err(RecordingRefusal::unavailable(
            "native recording requires original invocation authority",
        ));
    }
    let input = if let Some(source) = actual.reference_source_owner() {
        CheckedPackage::Source(source)
    } else if actual.package_owner().is_some() {
        CheckedPackage::PackageBorrowed(actual)
    } else {
        return Err(RecordingRefusal::unavailable(
            "native recording requires an original checked declaration owner",
        ));
    };
    assess_selected_recording_native(
        &input,
        system.protocol_name(),
        bytes,
        RecordingSelection {
            monitor_requirement: super::recording::monitor_requirement,
            population: None,
            capacities: &[],
            compensation_limits,
            execution_instance: selected_execution_instance,
            workflow_bindings: selected_workflow_bindings,
        },
        None,
        NativeSubject {
            system,
            original,
            cancel,
            locus,
        },
        |assessment, _admitted, _deciding_key| {
            super::conformance::recording_output_funded(
                assessment,
                recording_identity,
                system,
                original,
                cancel,
                locus,
            )
        },
    )
}

/// Assess original selected native recording prefixes through the same funded owner.
///
/// # Errors
/// Preserves original admission/resource refusals; absent prefixes accompany the
/// settled owner's actual preparation refusal, never a successful empty result.
#[cfg(feature = "test-support")]
#[implements("FSpec-FR-737-AC-10", "FR-895-AC-58")]
pub fn recording_assessment_native_prefixes<
    'a,
    M: fsl_eval::simulation::protocol::MemoryModel + 'static,
>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'a, M>,
    bytes: &[u8],
    recording_identity: &fsl_semantics::model::observation::DocumentRef,
    compensation_limits: &RecordingCompensationLimits,
    selected_execution_instance: Option<&WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<
    (
        Arc<RecordingAssessment>,
        Option<Vec<Arc<RecordingAssessment>>>,
    ),
    RecordingRefusal,
> {
    let actual = system.model().input();
    if actual.reference_budget().is_none() {
        return Err(RecordingRefusal::unavailable(
            "native recording requires original invocation authority",
        ));
    }
    let input = if let Some(source) = actual.reference_source_owner() {
        CheckedPackage::Source(source)
    } else if actual.package_owner().is_some() {
        CheckedPackage::PackageBorrowed(actual)
    } else {
        return Err(RecordingRefusal::unavailable(
            "native recording requires an original checked declaration owner",
        ));
    };
    assess_selected_recording_native_prefixes(
        &input,
        system.protocol_name(),
        bytes,
        RecordingSelection {
            monitor_requirement: super::recording::monitor_requirement,
            population: None,
            capacities: &[],
            compensation_limits,
            execution_instance: selected_execution_instance,
            workflow_bindings: selected_workflow_bindings,
        },
        NativeSubject {
            system,
            original,
            cancel,
            locus,
        },
        |assessment, _admitted, _deciding_key| {
            super::conformance::recording_output_funded(
                assessment,
                recording_identity,
                system,
                original,
                cancel,
                locus,
            )
        },
    )
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyze::document::ItemSelection;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn carrier() -> Value {
        json!({"authority":"runtime-B", "entries":[
            {"observation":7,"instance":{"authority":"runtime-B",
                "kind":"workflow-instance","identity":[0,255,128]},"activation":2},
            {"observation":0,"instance":{"authority":"runtime-B",
                "kind":"workflow-instance","identity":[0,255,129]},"activation":9}
        ]})
    }

    #[test]
    #[trace("FSpec-FR-520-AC-23")]
    fn opaque_keys_and_explicit_selectors_keep_their_supplied_order() {
        let value = carrier();
        let bindings: RecordingWorkflowBindings = serde_json::from_value(value.clone()).unwrap();
        assert_eq!(bindings.authority().as_str(), "runtime-B");
        assert_eq!(bindings.entries()[0].observation(), 7);
        assert_eq!(bindings.entries()[0].activation(), 2);
        assert_eq!(bindings.entries()[0].instance().identity(), &[0, 255, 128]);
        assert_eq!(serde_json::to_value(bindings).unwrap(), value);
    }

    #[test]
    #[trace("FSpec-FR-520-AC-23")]
    fn carrier_and_entries_have_required_closed_nonnull_shapes() {
        let mut bad = vec![
            Value::Null,
            json!({}),
            json!({"authority":"runtime-B"}),
            json!({"authority":"", "entries":[]}),
            json!({"authority":"runtime-B", "entries":null}),
            json!({"authority":"runtime-B", "entries":[], "ordinal":0}),
        ];
        for member in ["observation", "instance", "activation"] {
            let mut value = carrier();
            value["entries"][0].as_object_mut().unwrap().remove(member);
            bad.push(value);
            let mut value = carrier();
            value["entries"][0][member] = Value::Null;
            bad.push(value);
        }
        for selector in [
            json!(-1),
            json!(0.5),
            json!(9007199254740992_u64),
            json!("2"),
        ] {
            for member in ["observation", "activation"] {
                let mut value = carrier();
                value["entries"][0][member] = selector.clone();
                bad.push(value);
            }
        }
        let mut unknown = carrier();
        unknown["entries"][0]["ordinal"] = json!(0);
        bad.push(unknown);
        for value in bad {
            assert!(
                serde_json::from_value::<RecordingWorkflowBindings>(value.clone()).is_err(),
                "{value}"
            );
        }
        assert!(serde_json::from_value::<RecordingWorkflowBindings>(
            json!({"authority":"runtime-B","entries":[]})
        )
        .unwrap()
        .entries()
        .is_empty());
    }

    #[test]
    #[trace("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
    fn raw_selection_rejects_null_and_duplicate_members_at_every_carrier_level() {
        for text in [
            r#"{"execution_instance":null}"#,
            r#"{"workflow_bindings":null}"#,
            r#"{"workflow_bindings":{"authority":"A","authority":"B","entries":[]}}"#,
            r#"{"workflow_bindings":{"authority":"A","entries":[],"entries":[]}}"#,
            r#"{"workflow_bindings":{"authority":"A","entries":[{"observation":0,"observation":1,"activation":0,"instance":{"authority":"A","kind":"workflow-instance","identity":[1]}}]}}"#,
            r#"{"workflow_bindings":{"authority":"A","entries":[{"observation":0,"activation":0,"instance":{"authority":"A","kind":"workflow-instance","identity":[1],"identity":[2]}}]}}"#,
            r#"{"workflow_bindings":{"authority":"A","entries":[]},"workflow_bindings":{"authority":"A","entries":[]}}"#,
        ] {
            assert!(
                serde_json::from_str::<ItemSelection>(text).is_err(),
                "{text}"
            );
        }
    }
}
