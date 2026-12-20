// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer facade for protocol recording services.

#![expect(
    clippy::result_large_err,
    reason = "FR-895-AC-57 requires allocation-free latched refusals from fsl_engine_protocol::protocol_analysis::recording: actual RecordingRefusal/PrefixRefusal are 272/288 bytes; historical candidate minima with retained pointer/position/output are 160/176, native PrefixBudget 96. Different large-error origins require separate justification."
)]

pub use fsl_engine_protocol::protocol_analysis::recording::*;

use super::recording_workflow_bindings::RecordingWorkflowBindings;
use fsl_engine_protocol::protocol_analysis::recording as producer;
use fsl_engine_protocol::protocol_analysis::recording_input::Input as CheckedPackage;
use fsl_engine_protocol::protocol_analysis::recording_request::ActivatedRolePopulation;
#[cfg(feature = "test-support")]
use fsl_engine_protocol::protocol_analysis::recording_request::RecordingCompensationLimits;
use fsl_eval::context::EvalContext;
use ix_trace_rs::implements;
use std::sync::Arc;

pub(super) type AssessedPrefixes = (
    Arc<RecordingAssessment>,
    Option<Vec<Arc<RecordingAssessment>>>,
);
type RetainedCounterexample = (Vec<u8>, serde_json::Value, Vec<usize>, Option<usize>);

/// Assess through the original engine and genuine temporal monitor binding.
///
/// # Errors
/// Preserves the original recording admission and resource refusals.
pub fn assess_recording(
    package: &fsl_package::CheckedPackage,
    bytes: &[u8],
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    exec: &mut EvalContext<'_>,
) -> Result<RecordingAssessment, RecordingRefusal> {
    producer::assess_recording(
        package,
        bytes,
        selected_execution_instance,
        selected_workflow_bindings,
        monitor_requirement,
        exec,
    )
}

/// Assess through the original engine and genuine temporal monitor binding.
///
/// # Errors
/// Preserves the original recording admission and resource refusals.
pub fn assess_recording_incrementally(
    package: &fsl_package::CheckedPackage,
    bytes: &[u8],
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<RecordingAssessment>, PrefixRefusal> {
    producer::assess_recording_incrementally(
        package,
        bytes,
        selected_execution_instance,
        selected_workflow_bindings,
        monitor_requirement,
        exec,
    )
}

/// Assess through the original engine and genuine temporal monitor binding.
///
/// # Errors
/// Preserves the original recording admission and resource refusals.
pub fn assess_recording_with_population(
    package: &fsl_package::CheckedPackage,
    bytes: &[u8],
    population: Option<&[ActivatedRolePopulation]>,
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    exec: &mut EvalContext<'_>,
) -> Result<RecordingAssessment, RecordingRefusal> {
    producer::assess_recording_with_population(
        package,
        bytes,
        population,
        selected_execution_instance,
        selected_workflow_bindings,
        monitor_requirement,
        exec,
    )
}

/// Assess through the original engine and genuine temporal monitor binding,
/// under the caller's route (its bounds carry the cancellation handle).
///
/// # Errors
/// Preserves the original recording admission and resource refusals, and
/// carries the route's stop.
#[cfg(feature = "test-support")]
pub fn recording_assessment_package(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    compensation_limits: &RecordingCompensationLimits,
    exec: &mut EvalContext<'_>,
) -> Result<RecordingAssessment, RecordingRefusal> {
    producer::recording_assessment_package(
        input,
        selected_protocol,
        bytes,
        producer::RecordingPackageSelection {
            execution_instance: selected_execution_instance,
            workflow_bindings: selected_workflow_bindings,
            compensation_limits,
        },
        exec,
        monitor_requirement,
    )
}

/// The assessment of each causal-order prefix of a package-route recording.
///
/// # Errors
/// The first refused prefix.
#[cfg(feature = "test-support")]
pub fn recording_prefixes_package(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    compensation_limits: &RecordingCompensationLimits,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<RecordingAssessment>, PrefixRefusal> {
    producer::assess_selected_prefixes(
        &CheckedPackage::PackageBorrowed(input),
        selected_protocol,
        bytes,
        RecordingSelection {
            monitor_requirement,
            population: None,
            capacities: &[],
            compensation_limits,
            execution_instance: selected_execution_instance,
            workflow_bindings: None,
        },
        exec,
    )
}

#[implements("FR-895-AC-56", "FR-895-AC-57")]
fn project_native_recording_value<
    M: fsl_eval::simulation::protocol::MemoryModel,
    T: filament_canonical::FixedShape + ?Sized,
>(
    native: NativeSubject<'_, '_, M>,
    exec: &EvalContext<'_>,
    value: &T,
) -> Result<serde_json::Value, fsl_replay::NativeProtocolPrefixRefusal> {
    fsl_replay_certificate_check::model_check::replay::native_wire::project_native_protocol_output(
        native.system,
        native.original,
        exec,
        value,
        native.locus,
    )
}

fn native_recording_operations<M: fsl_eval::simulation::protocol::MemoryModel>(
) -> NativeRecordingOperations<M> {
    NativeRecordingOperations {
        poll: |native| {
            fsl_replay::protocol_analysis::admit_native_protocol_work(
                native.system,
                native.original,
                native.bounds,
                native.locus,
            )
        },
        reserve: |native, bytes| {
            fsl_replay::protocol_analysis::reserve_native_protocol_storage(
                native.system,
                native.original,
                native.bounds,
                bytes,
                native.locus,
            )
        },
        json_ownership: |native, exec, value| {
            fsl_replay::protocol_analysis::admit_native_protocol_json_ownership(
                native.system,
                native.original,
                exec,
                value,
                native.locus,
            )
        },
        project_workflow_instance: project_native_recording_value::<
            M,
            fsl_foundation::WorkflowInstanceKey,
        >,
        project_role_instance: project_native_recording_value::<M, RecordingRoleInstance>,
        project_occurrence_ordinal: project_native_recording_value::<M, u64>,
        project_premises: project_native_recording_value::<M, [RecordingPremise]>,
        project_compact_index: project_native_recording_value::<M, usize>,
    }
}

/// Assess the original native subject with its genuine admission operations.
///
/// # Errors
/// Returns the original recording admission or resource refusal.
pub fn assess_selected_recording_native<
    'a,
    M: fsl_eval::simulation::protocol::MemoryModel + 'static,
>(
    input: &CheckedPackage<'a, '_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    original_indices: Option<(&[usize], usize)>,
    native: NativeSubject<'_, 'a, M>,
    exec: &mut EvalContext<'_>,
    before_prefix: impl FnOnce(
        &RecordingAssessment,
        &AdmittedRecording,
        Option<&filament_exact::NodeKey>,
        &mut EvalContext<'_>,
    ) -> Result<
        Arc<fsl_replay::outcome::RecordingConformanceOutput>,
        RecordingRefusal,
    >,
) -> Result<Arc<RecordingAssessment>, RecordingRefusal> {
    producer::assess_selected_recording_native(
        &native_recording_operations(),
        input,
        producer::SelectedRecording {
            selected_protocol,
            bytes,
            selection,
            original_indices,
        },
        native,
        exec,
        before_prefix,
    )
}

/// Retain and assess the original native prefixes using their original owner.
///
/// # Errors
/// Returns the original recording admission or resource refusal.
pub fn assess_selected_recording_native_prefixes<
    'a,
    M: fsl_eval::simulation::protocol::MemoryModel + 'static,
>(
    input: &CheckedPackage<'a, '_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    native: NativeSubject<'_, 'a, M>,
    exec: &mut EvalContext<'_>,
    before_prefix: impl FnMut(
        &RecordingAssessment,
        &AdmittedRecording,
        Option<&filament_exact::NodeKey>,
        &mut EvalContext<'_>,
    ) -> Result<
        Arc<fsl_replay::outcome::RecordingConformanceOutput>,
        RecordingRefusal,
    >,
) -> Result<AssessedPrefixes, RecordingRefusal> {
    producer::assess_selected_recording_native_prefixes(
        &native_recording_operations(),
        input,
        (selected_protocol, bytes),
        selection,
        native,
        exec,
        before_prefix,
    )
}

/// Retain a real causal counterexample against its original native budget.
///
/// # Errors
/// Returns the original recording admission or resource refusal.
pub fn recording_counterexample_retained_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    assessment: &RecordingAssessment,
    admitted: &AdmittedRecording,
    deciding_key: Option<&filament_exact::NodeKey>,
    native: NativeSubject<'_, '_, M>,
    exec: &EvalContext<'_>,
    at_least: usize,
) -> Result<RetainedCounterexample, RecordingRefusal> {
    producer::recording_counterexample_retained_funded(
        &native_recording_operations(),
        assessment,
        admitted,
        deciding_key,
        native,
        exec,
        at_least,
    )
}

/// Assess a raw recording under the caller's route.
///
/// # Errors
/// Returns the original recording admission or resource refusal, or the
/// route's stop.
pub fn assess_selected_recording_against_decision(
    original: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    expected: &filament_exact::NodeKey,
    exec: &mut EvalContext<'_>,
) -> Result<(RecordingAssessment, bool), RecordingRefusal> {
    producer::assess_selected_recording_against_decision(
        original,
        selected_protocol,
        bytes,
        selection,
        expected,
        exec,
    )
}

/// The original request selections used to assess a funded raw recording decision.
#[cfg(feature = "test-support")]
pub struct RecordingDecisionSelection<'population, 'capacities, 'limits, 'execution, 'bindings> {
    /// Activated roles supplied by the caller, when selected.
    pub population: Option<&'population [ActivatedRolePopulation]>,
    /// Original capacity bindings.
    pub capacities: &'capacities [fsl_eval::model_subject::CapacityBinding],
    /// Caller-owned compensation limits.
    pub compensation_limits: &'limits RecordingCompensationLimits,
    /// Original selected execution instance, when present.
    pub execution_instance: Option<&'execution fsl_foundation::WorkflowInstanceKey>,
    /// Original workflow bindings, when present.
    pub workflow_bindings: Option<&'bindings RecordingWorkflowBindings>,
}

/// Inspect the original raw recording decision through its funded caller.
///
/// # Errors
/// Returns the original recording admission or resource refusal.
#[cfg(feature = "test-support")]
#[implements("FR-991-AC-4", "FSpec-FR-737-AC-14")]
pub fn recording_assessment_decision(
    original: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingDecisionSelection<'_, '_, '_, '_, '_>,
    expected: &filament_exact::NodeKey,
    exec: &mut EvalContext<'_>,
) -> Result<(RecordingAssessment, bool, bool), RecordingRefusal> {
    let RecordingDecisionSelection {
        population,
        capacities,
        compensation_limits,
        execution_instance: selected_execution_instance,
        workflow_bindings: selected_workflow_bindings,
    } = selection;
    let (assessment, matches) = assess_selected_recording_against_decision(
        original,
        selected_protocol,
        bytes,
        RecordingSelection {
            monitor_requirement,
            population,
            capacities,
            compensation_limits,
            execution_instance: selected_execution_instance,
            workflow_bindings: selected_workflow_bindings,
        },
        expected,
        exec,
    )?;
    let eligible = assessment.absence_is_eligible();
    Ok((assessment, matches, eligible))
}

#[cfg(feature = "test-support")]
pub use super::recording_workflow_bindings::{
    recording_assessment_native, recording_assessment_native_prefixes,
};

#[cfg(test)]
mod tests {
    use super::{
        assess_selected_recording_native, native_recording_operations, CheckedPackage,
        NativeSubject, RecordingSelection,
    };
    use crate::counter::CounterStarts as _;
    use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
    use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_eval::context::EvalContext;
    use fsl_eval::simulation::model::{ModelSystem, ReferenceBudget};
    use fsl_eval::simulation::protocol::{ProtocolSystem, Sc};
    use fsl_replay::NativeProtocolPrefixRefusal;
    use ix_trace_rs::trace;
    use std::sync::{Arc, Mutex};

    /// Run `run` over the counter protocol under a route observing `cancel`,
    /// whose model owns an original native-join budget bound to the route's
    /// bounds and to a workspace storage owner of `storage` bytes.
    fn with_original(
        storage: u64,
        cancel: &Cancel,
        run: impl FnOnce(NativeSubject<'_, '_, Sc>, &mut EvalContext<'_>),
    ) {
        let document = crate::counter::symmetric_document();
        let package = crate::counter::package_with_profiles(
            &document,
            "profile p = \"filament.protocol.finite-global/v1\";\n",
            "protocol Flow using p over (input: M::Counter) on origin {
                role R on M::Counter;
                run sequence Main { event Started by R as (started: Boolean) { true }; }
                finish End as (outcome: Boolean) { true };
            }",
        );
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("recording-operations", &[("a", 0)])];
        let model = crate::counter::subject(&package, &documents, initial, &["a"]);
        let mut subject = crate::protocol_analysis::protocol_subject_from_input(
            model,
            "Flow".to_owned(),
            crate::counter::instance("a"),
            vec![fsl_eval::model_subject::RoleBinding {
                role: "R".to_owned(),
                model: crate::counter::PACKAGE.to_owned(),
            }],
            Vec::new(),
            Vec::new(),
        )
        .expect("genuine checked protocol subject");
        let root = crate::test_context::TestRoot::with_cancel(cancel);
        let mut exec = root.exec();
        let route_storage = StorageBudget::new(StorageClass::Workspace, storage);
        let original: ReferenceBudget = (
            Arc::new(Mutex::new(
                NativeJoinBudget::new(u64::MAX, storage)
                    .with_execution(exec.bounds(), &route_storage),
            )),
            IdentityLimits {
                input_bytes: 8_000_000,
            },
        );
        subject.model.simulation.input = subject
            .model
            .simulation
            .input
            .clone()
            .with_reference_budget(Arc::clone(&original.0), original.1);
        let model =
            ModelSystem::new(subject.model.simulation.clone(), &mut exec).expect("original model");
        let system = ProtocolSystem::new(model, &subject, Sc, &mut exec)
            .expect("original protocol")
            .with_identity_limits(original.1);
        let native = NativeSubject {
            system: &system,
            original: &original,
            bounds: root_bounds(&exec),
            storage: &route_storage,
            locus: NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(17),
                form: "recording-operations",
            },
        };
        run(native, &mut exec);
    }

    fn root_bounds<'b>(exec: &EvalContext<'b>) -> &'b filament_exact::Bounds {
        exec.bounds()
    }

    /// A later recording entry over the same subject returns the route's
    /// stop unchanged, before any recording admission or publication.
    fn assert_entry_returns_stop(
        native: NativeSubject<'_, '_, Sc>,
        exec: &mut EvalContext<'_>,
        expected: &NativeProtocolPrefixRefusal,
    ) {
        let later = NativeSubject {
            locus: NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(99),
                form: "later-recording-entry",
            },
            ..native
        };
        let limits = Default::default();
        let error = assess_selected_recording_native(
            &CheckedPackage::Source(
                native
                    .system
                    .model()
                    .input()
                    .source_package()
                    .expect("original source"),
            ),
            "Flow",
            b"{}",
            RecordingSelection {
                monitor_requirement: super::monitor_requirement,
                population: None,
                capacities: &[],
                compensation_limits: &limits,
                execution_instance: None,
                workflow_bindings: None,
            },
            None,
            later,
            exec,
            |_, _, _, _| panic!("the stop must precede recording admission and publication"),
        )
        .expect_err("the actual engine entry returns the route's stop");
        assert_eq!(
            error.native_prefix().and_then(NativeProtocolPrefixRefusal::cancellation),
            expected.cancellation()
        );
    }

    #[test]
    #[trace("FR-895-AC-57")]
    fn a_cancelled_route_stops_native_recording_work_and_the_entry() {
        let cancel = Cancel::new();
        with_original(1_000_000, &cancel, |native, exec| {
            let operations = native_recording_operations();
            (operations.poll)(native).expect("work before cancellation");
            cancel.cancel(CancelCause::Requested);
            let stopped = (operations.poll)(native).expect_err("cancelled route");
            assert_eq!(stopped.cancellation(), Some(CancelCause::Requested));
            assert!(matches!(
                &stopped,
                NativeProtocolPrefixRefusal::Stopped { locus: Some(actual), .. }
                    if *actual == native.locus
            ));
            assert_entry_returns_stop(native, exec, &stopped);
        });
    }

    #[test]
    #[trace("FR-895-AC-57")]
    fn native_recording_storage_is_leased_from_the_original_owner_and_stops_at_its_bound() {
        with_original(64, &Cancel::new(), |native, _| {
            let operations = native_recording_operations();
            let lease = (operations.reserve)(native, 64).expect("within the owner's bound");
            let refused = (operations.reserve)(native, 1).expect_err("over the owner's bound");
            assert!(matches!(
                &refused,
                NativeProtocolPrefixRefusal::Stopped {
                    stop: Stop::Physical(PhysicalStop::WorkspaceLimit { .. }),
                    locus: Some(actual),
                } if *actual == native.locus
            ));
            drop(lease);
            (operations.reserve)(native, 1).expect("released bytes are available again");
        });
    }

    #[test]
    #[trace("FR-895-AC-57")]
    fn native_recording_json_ownership_keeps_the_payload_owner_and_carries_the_route_stop() {
        let payload: serde_json::Value = serde_json::from_str(
            r#"{"record":[123456789012345678901234567890,"original owned text"]}"#,
        )
        .unwrap();
        let pointer = payload["record"][1].as_str().unwrap().as_ptr();
        with_original(1_000_000, &Cancel::new(), |native, exec| {
            (native_recording_operations().json_ownership)(native, exec, &payload)
                .expect("genuine bound JSON ownership");
            assert_eq!(payload["record"][1].as_str().unwrap().as_ptr(), pointer);
        });
        let cancel = Cancel::new();
        with_original(1_000_000, &cancel, |native, exec| {
            cancel.cancel(CancelCause::Deadline);
            let stopped = (native_recording_operations().json_ownership)(native, exec, &payload)
                .expect_err("a cancelled route stops ownership");
            assert_eq!(stopped.cancellation(), Some(CancelCause::Deadline));
            assert_eq!(payload["record"][1].as_str().unwrap().as_ptr(), pointer);
        });
    }

    #[test]
    #[trace("FR-895-AC-57")]
    fn native_recording_projection_operations_preserve_concrete_values() {
        let cancel = Cancel::new();
        with_original(1_000_000, &cancel, |native, exec| {
            let exec: &EvalContext<'_> = exec;
            let operations = native_recording_operations();
            let workflow_instance = fsl_foundation::WorkflowInstanceKey::try_new(
                "recording-test".to_owned(),
                vec![0, 255, 128],
            )
            .expect("valid workflow instance key");
            let role_instance = super::RecordingRoleInstance {
                authority: "recording-test".to_owned(),
                identity: "role-7".to_owned(),
            };
            let ordinal = 7_u64;
            let premises = [super::RecordingPremise {
                kind: super::RecordingPremiseKind::Branch,
                instance: Some(workflow_instance.clone()),
                node: "Flow::Main::Branch".to_owned(),
                role_instance: Some(role_instance.clone()),
            }];
            let compact_index = 3_usize;

            assert_eq!(
                (operations.project_workflow_instance)(native, exec, &workflow_instance)
                    .expect("project workflow instance"),
                serde_json::to_value(&workflow_instance).expect("serialize workflow instance")
            );
            assert_eq!(
                (operations.project_role_instance)(native, exec, &role_instance)
                    .expect("project role instance"),
                serde_json::to_value(&role_instance).expect("serialize role instance")
            );
            assert_eq!(
                (operations.project_occurrence_ordinal)(native, exec, &ordinal)
                    .expect("project occurrence ordinal"),
                serde_json::to_value(ordinal).expect("serialize occurrence ordinal")
            );
            assert_eq!(
                (operations.project_premises)(native, exec, premises.as_slice())
                    .expect("project closure premises"),
                serde_json::to_value(premises.as_slice()).expect("serialize closure premises")
            );
            assert_eq!(
                (operations.project_compact_index)(native, exec, &compact_index)
                    .expect("project compact index"),
                serde_json::to_value(compact_index).expect("serialize compact index")
            );

            cancel.cancel(CancelCause::Requested);
            let later = NativeSubject {
                locus: NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(21),
                    form: "later-recording-projection",
                },
                ..native
            };
            let after_cancel =
                (operations.project_workflow_instance)(later, exec, &workflow_instance)
                    .expect_err("a cancelled route stops the projection");
            assert_eq!(after_cancel.cancellation(), Some(CancelCause::Requested));
            let repeated = (operations.project_role_instance)(later, exec, &role_instance)
                .expect_err("every later projection carries the same stop");
            assert_eq!(repeated.cancellation(), Some(CancelCause::Requested));
        });
    }
}
