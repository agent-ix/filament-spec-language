// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-991: replay evidence carried by a global-conformance result.

#![expect(
    clippy::result_large_err,
    reason = "FR-895-AC-57 requires allocation-free latched refusals from fsl_engine_protocol::protocol_analysis::recording: actual RecordingRefusal/PrefixRefusal are 272/288 bytes; historical candidate minima with retained pointer/position/output are 160/176, native PrefixBudget 96. Different large-error origins require separate justification."
)]

mod pending_delivery;
mod pointer_bound;
mod recording_payload;

use pending_delivery::{pending_finish_counterexample, with_pending_finish, PendingFinish};
use recording_payload::PayloadOwner;

use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{
    live_instance_bound, ProtocolRefusal, ProtocolSystem, ProtocolTransition, Sc, SubjectMemory,
};
use fsl_replay::outcome::accounting::{
    AccountingError, AccountingSettlement, FingerprintAccounting, ItemAccounting,
};
use fsl_replay::outcome::recording_accounting::RecordingAccountingStorage;
use fsl_replay::outcome::{ProtocolConformanceOutput, RecordingConformanceOutput};
use fsl_replay::{ReplayLimits, TerminalRecord};
use fsl_replay::{SeparatingWitnessRecordWire, TemporalCounterexample};
use ix_trace_rs::implements;

use super::recording::{RecordingCounterexampleOwner, RecordingSelection};

/// The execution instance and workflow bindings an invocation selected.
#[cfg(any(test, feature = "test-support"))]
type SelectedWorkflowRefs<'a> = (
    Option<&'a fsl_foundation::WorkflowInstanceKey>,
    Option<&'a super::recording_workflow_bindings::RecordingWorkflowBindings>,
);

type AccountingCapture = Result<ItemAccounting, AccountingError>;

#[implements("FR-621-AC-37")]
fn replay_accounting(accounting: &mut AccountingCapture, limits: ReplayLimits, reached: bool) {
    crate::analyze::accounting::update(accounting, |record| {
        record.set_limit("input_bytes", limits.input_bytes)?;
        if reached {
            record.mark_reached("input_bytes")?;
        }
        Ok(())
    });
}

/// The independently settled global-conformance record and optional FR-990 output.
///
/// The terminal record remains the authority for item settlement. FR-125
/// instancing refusals carry no obligation-level output.
pub(crate) struct ConformanceReport {
    pub(crate) recording_owner: Option<crate::analyze::RecordingReportOwner>,
    pub(crate) shared_recording_output: Option<fsl_replay::outcome::SharedRecordingOutput>,
    pub(crate) terminal: TerminalRecord,
    pub(crate) output: Option<ProtocolConformanceOutput>,
    pub(crate) counterexample: Option<serde_json::Value>,
    pub(crate) stats: Option<fsl_replay::RunStats>,
}

#[implements("FR-125-AC-13", "FR-990-AC-11")]
fn empty_population_report(
    index: fsl_foundation::RequestIndex,
    cause: fsl_replay::InconclusiveCause,
) -> crate::analyze::EngineReport {
    use fsl_replay::TerminalRecord;

    crate::analyze::EngineReport::GlobalConformance(Box::new(ConformanceReport {
        recording_owner: None,
        shared_recording_output: None,
        terminal: TerminalRecord::inconclusive(
            index,
            fsl_foundation::BackendId::new(super::manifest::BACKEND_ID),
            cause,
        ),
        output: None,
        counterexample: None,
        stats: None,
    }))
}

/// Why recording bytes are not admitted as a payload.
#[derive(Debug, thiserror::Error)]
enum RecordingAdmissionError {
    #[error("recording document admission: {0}")]
    Read(#[from] filament_canonical::ReadError),
    #[error("recording document must be an object")]
    NotObject,
}

#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
fn recording_payload(bytes: &[u8], max_input_bytes: u64) -> Result<&[u8], RecordingAdmissionError> {
    let document = filament_canonical::read(bytes, max_input_bytes)?;
    if !matches!(document.root().node(), filament_canonical::Node::Object(_)) {
        return Err(RecordingAdmissionError::NotObject);
    }
    Ok(bytes)
}

#[cfg(test)]
mod recording_payload_tests {
    use super::recording_payload;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-737-AC-1", "FSpec-FR-520-AC-22")]
    fn original_recording_payload_preserves_tokens_and_refuses_raw_duplicates() {
        for text in [
            r#"{"protocol":"R","protocol":"S"}"#,
            r#"{"execution_instance":{"authority":"A","authority":"B","kind":"workflow-instance","identity":[0,255]}}"#,
            r#"{"observations":[{"instance":{"authority":"A","kind":"workflow-instance","identity":[0,255],"identity":[0,128]}}]}"#,
            r#"{"identity":{"authority":"A","identity":"one","identity":"two"},"protocol":"R"}"#,
        ] {
            assert!(
                recording_payload(text.as_bytes(), 1 << 20).is_err(),
                "{text}"
            );
        }
        for text in ["", "{", "[]", "null", "false", "42", "\"recording\""] {
            assert!(
                recording_payload(text.as_bytes(), 1 << 20).is_err(),
                "{text}"
            );
        }
        // Declaration identity shape remains with RecordingDocument/DocumentRef;
        // this admission preserves every original token for that owner.
        let bytes = br#" { "identity" : {"authority":"A", "identity":"recording"}, "execution_instance":{"authority":"A","kind":"workflow-instance","identity":[0,255,128]}, "observations":[{"definition":{"package":"P", "path":["\u0061", "b"], "occurrence":1e0}}] } "#;
        let payload = recording_payload(bytes, u64::try_from(bytes.len()).unwrap()).unwrap();
        assert_eq!(payload, bytes);
        assert!(
            std::ptr::eq(payload.as_ptr(), bytes.as_ptr()),
            "borrow the original bytes"
        );
        assert!(recording_payload(bytes, u64::try_from(bytes.len() - 1).unwrap()).is_err());
    }
}

/// Preserve the typed recording owner's ordinary input, assessment-bound or
/// evaluator-fault classification. Retained lifecycle evidence is projected
/// separately from its admitted assessment.
#[implements(
    "FR-531-AC-30",
    "FR-990-AC-8",
    "FR-990-AC-10",
    "FSpec-FR-737-AC-4",
    "FSpec-FR-737-AC-14"
)]
fn engine_refusal(refusal: &super::recording::RecordingRefusal) -> crate::analyze::Refusal {
    if let Some(requested) = recording_native_allocation(refusal) {
        return crate::analyze::Refusal::Allocation {
            requested,
            location: None,
        };
    }
    if let Some(limit) = refusal.clause_limit() {
        return super::item::package_clause_limit_refusal(limit);
    }
    if refusal.is_recording_input() {
        let detail = [("detail".to_owned(), serde_json::json!(refusal.to_string()))]
            .into_iter()
            .chain(
                refusal
                    .pointer()
                    .map(|pointer| ("pointer".to_owned(), serde_json::json!(pointer))),
            )
            .collect();
        return crate::analyze::Refusal::declined_with_detail(
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            refusal.code(),
            detail,
        );
    }
    if refusal.is_unavailable() {
        return crate::analyze::Refusal::unsupported_with_detail(
            refusal.code(),
            [("detail".to_owned(), serde_json::json!(refusal.to_string()))]
                .into_iter()
                .collect(),
        );
    }
    if refusal.native_join().is_some() {
        return crate::analyze::Refusal::Recording(Box::new(refusal.clone()));
    }
    if let Some((limit, value)) = refusal.reached_limit() {
        return crate::analyze::Refusal::Incomplete(fsl_replay::IncompleteCause::Stopped {
            stop: Box::new(limit.stop_record(value, None)),
        });
    }
    if refusal.is_fault() {
        return crate::analyze::Refusal::failed_with_detail(
            refusal.code(),
            [
                ("fact".to_owned(), serde_json::json!(refusal.cause())),
                ("detail".to_owned(), serde_json::json!(refusal.to_string())),
            ]
            .into_iter()
            .collect(),
        );
    }
    crate::analyze::Refusal::declined_with_detail(
        fsl_replay::ProofRefusalCause::Refused,
        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::StageLimitExceeded),
        refusal.code(),
        [
            ("fact".to_owned(), serde_json::json!(refusal.cause())),
            ("detail".to_owned(), serde_json::json!(refusal.to_string())),
        ]
        .into_iter()
        .collect(),
    )
}

/// Transfer an original native source when the raw/native owner returns before
/// any retained assessment exists. The legacy borrowed projection stays intact.
#[implements("FR-531-AC-30", "FR-895-AC-57")]
fn engine_refusal_owned(refusal: super::recording::RecordingRefusal) -> crate::analyze::Refusal {
    if recording_native_allocation(&refusal).is_none()
        && (refusal.native_prefix().is_some() || refusal.native_join().is_some())
    {
        crate::analyze::Refusal::Recording(Box::new(refusal))
    } else {
        engine_refusal(&refusal)
    }
}

fn recording_native_allocation(refusal: &super::recording::RecordingRefusal) -> Option<usize> {
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_foundation::diagnostic::EncodingRefusal;

    match refusal.native_prefix()? {
        fsl_replay::NativeProtocolPrefixRefusal::Key(ModelKeyError::Encoding(
            EncodingRefusal::Allocation { requested },
        )) => Some(*requested),
        _ => None,
    }
}

#[cfg(test)]
mod native_refusal_tests {
    use super::*;
    use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
    use ix_trace_rs::trace;
    use std::error::Error;

    /// A native row stopped at `stop` keeps that stop and its locus through
    /// the engine refusal and the replay refusal.
    fn original_stop(stop: impl Fn() -> filament_exact::Stop) {
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(9),
            form: "original-recording-consumer",
        };
        let expected = stop();
        let row = fsl_package_base::NativeRowError::stopped(stop(), locus);
        let native = fsl_package_base::NativeJoinFailure::Rows(row);
        let original = super::super::recording::RecordingRefusal::native_denial(native);
        let crate::analyze::Refusal::Recording(retained) = engine_refusal(&original) else {
            panic!("the engine must retain its actual typed source");
        };
        let fsl_package_base::NativeJoinCause::Rows(retained_row) =
            retained.native_join().unwrap().native()
        else {
            panic!("original native row");
        };
        assert_eq!(retained_row.stop(), Some(&expected));
        assert_eq!(retained_row.locus(), Some(locus));
        let replay = ConformanceReplayRefusal::recording(*retained);
        assert_eq!(replay.native_join(), original.native_join());
        let source = replay
            .source()
            .unwrap()
            .downcast_ref::<super::super::recording::RecordingRefusal>()
            .unwrap();
        assert_eq!(source.native_join(), original.native_join());
        assert!(source
            .source()
            .unwrap()
            .downcast_ref::<fsl_package_base::NativeJoinFailure>()
            .is_some());
    }

    #[test]
    #[trace("FR-531-AC-30")]
    fn recording_consumer_preserves_original_cancellation_source() {
        original_stop(|| filament_exact::Stop::Cancelled {
            cause: filament_exact::CancelCause::Requested,
        });
    }

    #[test]
    #[trace("FR-531-AC-30")]
    fn recording_consumer_preserves_original_storage_stop_source() {
        original_stop(|| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            })
        });
    }

    #[test]
    #[trace("FR-531-AC-30")]
    fn unavailable_recording_context_is_unsupported_before_generic_limit_mapping() {
        let original = super::super::recording::RecordingRefusal::unavailable(
            "original package authority absent",
        );
        let crate::analyze::Refusal::UnsupportedWithDetail(code, _) = engine_refusal(&original)
        else {
            panic!("unavailable context must remain unsupported");
        };
        assert_eq!(
            code,
            CatalogCode::new("unsupported_construct", "not-yet-implemented")
        );
        assert_eq!(ConformanceReplayRefusal::recording(original).code(), code);
    }
}

/// The refusal of a whole incremental item when one of its prefixes is
/// refused (FR-895 "Incremental assessment"): `invalid_runtime_input`, the
/// recording refusal's own cause, and its detail and `prefix` index.
#[implements("FR-531-AC-30")]
fn prefix_refusal(refused: super::recording::PrefixRefusal) -> crate::analyze::Refusal {
    if refused.refusal.is_unavailable()
        || refused.refusal.native_join().is_some()
        || refused.refusal.is_limit()
        || refused.refusal.is_fault()
    {
        return engine_refusal(&refused.refusal);
    }
    crate::analyze::Refusal::declined_with_detail(
        fsl_replay::ProofRefusalCause::InvalidInput,
        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        refused.refusal.code(),
        [
            (
                "detail".to_owned(),
                serde_json::json!(refused.refusal.to_string()),
            ),
            ("prefix".to_owned(), serde_json::json!(refused.prefix)),
        ]
        .into_iter()
        .collect(),
    )
}

/// Build the recording-mode `global-conformance` result from the checked
/// protocol and its provisioned FR-737 bytes.
#[allow(
    clippy::too_many_arguments,
    reason = "the recording assessment binds the subject, package, recording, cancellation, and replay limits"
)]
#[ix_trace_rs::string_edge]
#[implements("FR-621-AC-37")]
#[implements("FR-1032-AC-1", "FR-1032-AC-2")]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
fn recording_result(
    index: fsl_foundation::RequestIndex,
    package: &super::recording_input::Input<'_, '_>,
    selected_protocol: &str,
    subject: Option<&fsl_eval::model_subject::ProtocolSubject<'_>>,
    capacities: &[fsl_eval::model_subject::CapacityBinding],
    recording_identity: Option<&fsl_semantics::model::observation::DocumentRef>,
    recording: &[u8],
    population: Option<serde_json::Value>,
    incremental: bool,
    replay_limits: ReplayLimits,
    compensation_limits: crate::analyze::request::RecordingCompensationLimits,
    exec: &mut EvalContext<'_>,
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<
        &super::recording_workflow_bindings::RecordingWorkflowBindings,
    >,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    assessed_root: Option<&fsl_replay::protocol_analysis::AssessedRootDraft>,
) -> crate::analyze::EngineReport {
    let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
    let report = (|| {
        use fsl_replay::{InconclusiveCause, TerminalRecord};

        // The command-level provision wrapper owns the document identity. The
        // FR-737 recording payload passed to its strict assessor has only the
        // recording schema members.
        if let Err(bound) = replay_byte_limit(recording.len(), replay_limits, &mut |reached| {
            replay_accounting(&mut accounting, replay_limits, reached)
        }) {
            return crate::analyze::EngineReport::GlobalConformance(Box::new(ConformanceReport {
                recording_owner: None,
                shared_recording_output: None,
                terminal: TerminalRecord::inconclusive(
                    index,
                    fsl_foundation::BackendId::new(super::manifest::BACKEND_ID),
                    InconclusiveCause::from(&fsl_replay::ReplayRefusal::Request(
                        fsl_replay::ReplayRequestRefusal::BoundExceeded(bound),
                    )),
                ),
                output: None,
                counterexample: None,
                stats: None,
            }));
        }
        let recording = match recording_payload(recording, replay_limits.input_bytes) {
            Ok(recording) => recording,
            Err(detail) => {
                return crate::analyze::EngineReport::Refused(
                    crate::analyze::Refusal::declined_with_detail(
                        fsl_replay::ProofRefusalCause::InvalidInput,
                        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                        CatalogCode::new("invalid_runtime_input", "invalid-value"),
                        [("detail".to_owned(), serde_json::json!(detail.to_string()))]
                            .into_iter()
                            .collect(),
                    ),
                );
            }
        };
        let population = match population {
            Some(population) => match serde_json::from_value::<
                Vec<crate::analyze::document::ActivatedRolePopulation>,
            >(population)
            {
                Ok(population) => Some(population),
                Err(error) => {
                    return crate::analyze::EngineReport::Refused(
                        crate::analyze::Refusal::declined_with_detail(
                            fsl_replay::ProofRefusalCause::InvalidInput,
                            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                            CatalogCode::new("invalid_runtime_input", "invalid-value"),
                            [("detail".to_owned(), serde_json::json!(error.to_string()))]
                                .into_iter()
                                .collect(),
                        ),
                    );
                }
            },
            None => None,
        };
        if let Some(subject) = subject {
            return recording_result_with_subject(
                index,
                package,
                selected_protocol,
                subject,
                recording_identity,
                recording,
                population.as_deref(),
                incremental,
                &compensation_limits,
                exec,
                selected_execution_instance,
                selected_workflow_bindings,
                max_messages,
                max_live_instances,
                assessed_root,
            );
        }
        let selection = RecordingSelection {
            monitor_requirement: super::recording::monitor_requirement,
            population: population.as_deref(),
            capacities: subject.map_or(capacities, |subject| subject.capacities.as_slice()),
            compensation_limits: &compensation_limits,
            execution_instance: selected_execution_instance,
            workflow_bindings: selected_workflow_bindings,
        };
        let assessment = match super::recording::assess_selected_recording(
            package,
            selected_protocol,
            recording,
            selection,
            exec,
        ) {
            Ok(assessment) => assessment,
            Err(refusal) => {
                if refusal.is_selection() {
                    let member = format!(
                        "/request/items/{}{}",
                        index.get(),
                        refusal.pointer().unwrap_or("")
                    );
                    return crate::analyze::EngineReport::GlobalConformance(Box::new(
                        ConformanceReport {
                            recording_owner: None,
                            shared_recording_output: None,
                            terminal: TerminalRecord::disposition_invalid_request_by(
                                index,
                                Some(fsl_foundation::BackendId::new(super::manifest::BACKEND_ID)),
                                refusal.code(),
                                [("member".to_owned(), serde_json::json!(member))]
                                    .into_iter()
                                    .collect(),
                            ),
                            output: None,
                            counterexample: None,
                            stats: None,
                        },
                    ));
                }
                if refusal.is_unavailable()
                    || refusal.native_join().is_some()
                    || refusal.is_limit()
                    || refusal.is_fault()
                {
                    return crate::analyze::EngineReport::Refused(engine_refusal(&refusal))
                        .with_recording_identity(
                            recording_identity.filter(|_| refusal.header_admitted()),
                        );
                }
                let detail = [("detail".to_owned(), serde_json::json!(refusal.to_string()))]
                    .into_iter()
                    .chain(
                        refusal
                            .position()
                            .map(|position| ("position".to_owned(), serde_json::json!(position))),
                    )
                    .chain(
                        refusal
                            .pointer()
                            .map(|pointer| ("pointer".to_owned(), serde_json::json!(pointer))),
                    )
                    .collect();
                return crate::analyze::EngineReport::Refused(
                    crate::analyze::Refusal::declined_with_detail(
                        fsl_replay::ProofRefusalCause::InvalidInput,
                        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                        refusal.code(),
                        detail,
                    ),
                )
                .with_recording_identity(recording_identity.filter(|_| refusal.header_admitted()));
            }
        };
        let prefixes = if incremental {
            match super::recording::assess_selected_prefixes(
                package,
                selected_protocol,
                recording,
                selection,
                exec,
            ) {
                Ok(prefixes) => Some(prefixes),
                Err(refused) => {
                    return crate::analyze::EngineReport::Refused(prefix_refusal(refused));
                }
            }
        } else {
            None
        };
        let Some(recording_identity) = recording_identity else {
            return crate::analyze::EngineReport::Refused(
                crate::analyze::Refusal::declined_with_detail(
                    fsl_replay::ProofRefusalCause::InvalidInput,
                    fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                    CatalogCode::new("invalid_runtime_input", "missing-member"),
                    [(
                        "detail".to_owned(),
                        serde_json::json!("recording has no provisioned identity"),
                    )]
                    .into_iter()
                    .collect(),
                ),
            );
        };
        let mut output = recording_output(assessment, recording_identity);
        output.prefixes = match prefixes {
            Some(prefixes) => {
                let mut outputs = Vec::with_capacity(prefixes.len());
                for (position, prefix) in prefixes.into_iter().enumerate() {
                    let mut prefix_terminal = recording_incomplete_input(index);
                    let prefix_output = fsl_replay::ConformancePrefixOutput {
                        observations: position + 1,
                        label: prefix.global().label.clone(),
                        obligations: obligation_outputs(prefix.obligations()),
                        instance_recovery: None,
                        cause: None,
                        diagnostic: None,
                    };
                    let Some(prefix_output) =
                        prefix_output.with_incomplete_input(&mut prefix_terminal)
                    else {
                        return internal_fault();
                    };
                    outputs.push(prefix_output);
                }
                Some(outputs)
            }
            None => None,
        };
        let terminal = recording_incomplete_input(index);
        crate::analyze::EngineReport::GlobalConformance(Box::new(ConformanceReport {
            recording_owner: None,
            shared_recording_output: None,
            terminal,
            output: Some(output),
            counterexample: None,
            stats: None,
        }))
    })();
    report.with_accounting(accounting)
}

#[implements("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-12")]
pub(super) fn recording_incomplete_input(index: fsl_foundation::RequestIndex) -> TerminalRecord {
    TerminalRecord::declined_with(
        index,
        fsl_foundation::BackendId::new(super::manifest::BACKEND_ID),
        fsl_replay::ProofRefusalCause::IncompleteInput,
        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        CatalogCode::new("invalid_runtime_input", "missing-member"),
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "The original selected recording and native subject retain their existing domain inputs directly."
)]
#[implements("FR-895-AC-56", "FR-621-AC-42")]
fn recording_result_with_subject<'a>(
    index: fsl_foundation::RequestIndex,
    package: &super::recording_input::Input<'a, '_>,
    selected_protocol: &str,
    subject: &'a ProtocolSubject<'a>,
    recording_identity: Option<&fsl_semantics::model::observation::DocumentRef>,
    recording: &[u8],
    population: Option<&[crate::analyze::document::ActivatedRolePopulation]>,
    incremental: bool,
    compensation_limits: &crate::analyze::request::RecordingCompensationLimits,
    exec: &mut EvalContext<'_>,
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<
        &super::recording_workflow_bindings::RecordingWorkflowBindings,
    >,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    assessed_root: Option<&fsl_replay::protocol_analysis::AssessedRootDraft>,
) -> crate::analyze::EngineReport {
    let Some((budget, identity)) = subject.model.simulation.input.reference_budget() else {
        return crate::analyze::EngineReport::Refused(
            crate::analyze::Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                [(
                    "detail".to_owned(),
                    serde_json::json!("original recording accounting authority is unavailable"),
                )]
                .into_iter()
                .collect(),
            ),
        );
    };
    let original = (budget.clone(), identity);
    let model = match ModelSystem::new(subject.model.simulation.clone(), exec) {
        Ok(model) => model,
        Err(failure) => {
            return crate::analyze::EngineReport::Refused(crate::analyze::admission(&failure));
        }
    };
    let messages = max_messages.unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND);
    let live = live_instance_bound(max_live_instances);
    macro_rules! run {
        ($memory:expr, $messages:expr, $kind:ident) => {{
            let system = match conformance_system(model, subject, $memory, exec) {
                Ok(system) => system
                    .with_identity_limits(identity)
                    .with_channel_message_bound($messages)
                    .with_max_live_instances(live),
                Err(failure) => {
                    return crate::analyze::EngineReport::Refused(
                        crate::analyze::Refusal::unsupported_with_detail(
                            CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                            [("detail".to_owned(), serde_json::json!(failure.to_string()))]
                                .into_iter()
                                .collect(),
                        ),
                    );
                }
            };
            recording_result_native_in(
                index,
                package,
                selected_protocol,
                &system,
                super::recording::NativeRecordingSystem::$kind(&system),
                recording_identity,
                recording,
                population,
                &subject.capacities,
                incremental,
                compensation_limits,
                exec,
                selected_execution_instance,
                selected_workflow_bindings,
                &original,
                assessed_root,
            )
        }};
    }
    match SubjectMemory::of(&subject.memory, None, max_messages) {
        SubjectMemory::Sc => run!(Sc, messages, Sc),
        SubjectMemory::Tso(memory) => run!(memory, messages, Tso),
        SubjectMemory::Ra(memory) => {
            let messages = memory.max_messages();
            run!(memory, messages, Ra)
        }
    }
}

type RecordingPartialPublication = (
    usize,
    fsl_replay::outcome::SharedRecordingOutput,
    serde_json::Value,
    fsl_replay::outcome::RecordingDiagnosticStorage,
    fsl_replay::outcome::RecordingDocumentDiagnosticStorage,
    fsl_replay::outcome::RecordingDiagnosticStorage,
);
type RecordingPrefixPublication = (
    usize,
    std::sync::Arc<Vec<fsl_replay::outcome::SharedConformancePrefixOutput>>,
    Vec<serde_json::Value>,
    String,
    serde_json::Value,
    fsl_replay::outcome::RecordingDiagnosticStorage,
);

#[allow(
    clippy::too_many_arguments,
    reason = "The native entry consumes the actual original selected inputs without a context DTO."
)]
#[implements("FR-895-AC-56", "FR-621-AC-42", "FR-990-AC-9")]
#[implements("FR-289-AC-3")]
fn recording_result_native_in<'a, M: fsl_eval::simulation::protocol::MemoryModel + 'static>(
    index: fsl_foundation::RequestIndex,
    input: &super::recording_input::Input<'a, '_>,
    protocol: &str,
    system: &ProtocolSystem<'a, M>,
    native_system: super::recording::NativeRecordingSystem<'_, 'a>,
    recording_identity: Option<&fsl_semantics::model::observation::DocumentRef>,
    recording: &[u8],
    population: Option<&[crate::analyze::document::ActivatedRolePopulation]>,
    capacities: &[fsl_eval::model_subject::CapacityBinding],
    incremental: bool,
    limits: &crate::analyze::request::RecordingCompensationLimits,
    exec: &mut EvalContext<'_>,
    execution: Option<&fsl_foundation::WorkflowInstanceKey>,
    bindings: Option<&super::recording_workflow_bindings::RecordingWorkflowBindings>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    assessed_root: Option<&fsl_replay::protocol_analysis::AssessedRootDraft>,
) -> crate::analyze::EngineReport {
    use std::sync::Arc;
    let locus = recording_native_locus(index);
    let bounds = exec.bounds().clone();
    let Some(assessed_root) = assessed_root else {
        return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Declined(
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "missing-member"),
        ));
    };
    let Some(_object) = assessed_root.object.as_ref() else {
        return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Declined(
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "missing-member"),
        ));
    };
    let request = match super::recording::NativeRecordingRequest::bind(
        index,
        input,
        protocol,
        native_system,
        recording,
        population,
        capacities,
        limits,
        execution,
        bindings,
        original,
        exec,
        locus,
        assessed_root,
        incremental,
        super::manifest::BACKEND_ID,
    ) {
        Ok(request) => request,
        Err(refusal) => {
            return crate::analyze::EngineReport::Refused(engine_refusal_owned(refusal))
        }
    };
    // Prepare the existing terminal/diagnostic owners before the raw assessment
    // exists. A refusal here has no already-computed row set to reconstruct.
    let Some(identity) = recording_identity else {
        return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Declined(
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "missing-member"),
        ));
    };
    // The pointer buffers are sized by the recording's longest string token
    // and its nesting, charged before the scan runs.
    let pointer_capacity = match pointer_bound::recording_pointer_capacity(
        system, original, &bounds, locus, recording,
    ) {
        Ok(Some(capacity)) => capacity,
        Ok(None) => return internal_fault(),
        Err(error) => {
            return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Recording(
                Box::new(super::recording::RecordingRefusal::native_prefix_failure(
                    error,
                )),
            ));
        }
    };
    let terminal_storage = (|| {
        let diagnostic = fsl_replay::outcome::RecordingDiagnosticStorage::prepare(
            system,
            original,
            &bounds,
            index,
            super::manifest::BACKEND_ID,
            pointer_capacity,
            locus,
        )?;
        let document = fsl_replay::outcome::RecordingDocumentDiagnosticStorage::prepare(
            system,
            original,
            &bounds,
            fsl_replay::outcome::RecordingDocumentDiagnosticLocation {
                authority: &identity.authority,
                identity: &identity.identity,
                recording_path: None,
                invocation_path: None,
            },
            pointer_capacity,
            locus,
        )?;
        Ok::<_, fsl_replay::NativeProtocolPrefixRefusal>((diagnostic, document))
    })();
    let (mut diagnostic_storage, document_storage) = match terminal_storage {
        Ok(storage) => storage,
        Err(error) => {
            return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Recording(
                Box::new(super::recording::RecordingRefusal::native_prefix_failure(
                    error,
                )),
            ));
        }
    };
    let accounting = match RecordingAccountingStorage::prepare(system, original, &bounds, locus) {
        Ok(accounting) => accounting,
        Err(error) => {
            return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Recording(
                Box::new(super::recording::RecordingRefusal::native_prefix_failure(
                    error,
                )),
            ));
        }
    };
    let mut prepared = None;
    let mut prepared_counterexample = None;
    let mut partial_publications: Vec<RecordingPartialPublication> = Vec::new();
    let mut prepared_prefixes: Option<RecordingPrefixPublication> = None;
    let mut funds = NativeFunds::new(system, original, &bounds, locus);
    // The publication projects through the route's context, which the native
    // assessment holds for the whole run.
    let owner = PayloadOwner {
        system,
        original,
        locus,
    };
    let mut before_prefix =
        |assessment: &super::recording::RecordingAssessment,
         admitted: &super::recording::AdmittedRecording,
         _deciding: Option<&filament_exact::NodeKey>,
         context: &mut EvalContext<'_>,
         check: &mut dyn FnMut(&mut EvalContext<'_>) -> bool| {
            let published: Result<
                Arc<RecordingConformanceOutput>,
                super::recording::RecordingRefusal,
            > = (|| {
                let funds: &mut dyn PublicationFunds = &mut funds;
                let raw = recording_output_funded(
                    assessment, identity, system, original, context, funds, locus,
                )?;
                if prepared.is_none() && assessment.global().label == "refuted" && !check(context) {
                    return Ok(raw);
                }
                let prepare_publication = (|| {
                    if prepared.is_none() && assessment.global().label == "refuted" {
                        prepared_counterexample = Some(prepare_recording_counterexample(
                            assessment, &owner, context, funds,
                        )?);
                    }

                    let global = fsl_replay::ConformanceGlobalOutput {
                        label: recording_output_text(&assessment.global().label, funds)?,
                        basis: recording_output_text(&assessment.global().basis, funds)?,
                        complete: assessment.global().complete,
                        cause: assessment
                            .global()
                            .cause
                            .as_ref()
                            .map(|cause| recording_output_text(cause, funds))
                            .transpose()?,
                    };
                    funds.reserve(
                        std::mem::size_of::<fsl_replay::ConformanceGlobalOutput>()
                            + 2 * std::mem::size_of::<usize>(),
                    )?;
                    let global = Arc::new(global);
                    let (withheld_global, withheld_prefix_label) =
                        if prepared.is_none() && global.label == "proved" {
                            (
                                Some(recording_payload::global_payload_funded(
                                    &global, true, funds,
                                )?),
                                Some(serde_json::Value::String(recording_output_text(
                                    "inconclusive",
                                    funds,
                                )?)),
                            )
                        } else {
                            (None, None)
                        };

                    let payload =
                        recording_payload::raw_payload_funded(&raw, &owner, context, funds)?;
                    let publication =
                        fsl_replay::outcome::SharedRecordingOutput::try_new(raw.clone())
                            .ok_or_else(|| {
                                super::recording::RecordingRefusal::fault(
                                    "recording-safe-publication",
                                    "the original funded raw publication contains no conclusions",
                                )
                            })?;
                    if prepared.is_none() {
                        if incremental {
                            let count = admitted.observation_count();
                            partial_publications =
                                recording_output_vec(count.saturating_sub(1), funds)?;
                            let views = recording_output_vec(count, funds)?;
                            let payloads = recording_output_vec(count, funds)?;
                            funds.reserve(
                                std::mem::size_of::<
                                    Vec<fsl_replay::outcome::SharedConformancePrefixOutput>,
                                >() + 2 * std::mem::size_of::<usize>(),
                            )?;
                            let key = recording_output_text("prefixes", funds)?;
                            funds
                                .reserve(4 * std::mem::size_of::<(String, serde_json::Value)>())?;
                            let last_payload = recording_payload::raw_payload_funded(
                                &raw, &owner, context, funds,
                            )?;
                            let last_metadata =
                                fsl_replay::outcome::RecordingDiagnosticStorage::prepare(
                                    system,
                                    original,
                                    &bounds,
                                    index,
                                    super::manifest::BACKEND_ID,
                                    pointer_capacity,
                                    locus,
                                )
                                .map_err(
                                    super::recording::RecordingRefusal::native_prefix_failure,
                                )?;
                            prepared_prefixes = Some((
                                count,
                                Arc::new(views),
                                payloads,
                                key,
                                last_payload,
                                last_metadata,
                            ));
                        }
                        prepared = Some((
                            publication,
                            global,
                            payload,
                            withheld_global,
                            withheld_prefix_label,
                        ));
                    } else {
                        let diagnostic = fsl_replay::outcome::RecordingDiagnosticStorage::prepare(
                            system,
                            original,
                            &bounds,
                            index,
                            super::manifest::BACKEND_ID,
                            pointer_capacity,
                            locus,
                        )
                        .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
                        let document =
                            fsl_replay::outcome::RecordingDocumentDiagnosticStorage::prepare(
                                system,
                                original,
                                &bounds,
                                fsl_replay::outcome::RecordingDocumentDiagnosticLocation {
                                    authority: &identity.authority,
                                    identity: &identity.identity,
                                    recording_path: None,
                                    invocation_path: None,
                                },
                                pointer_capacity,
                                locus,
                            )
                            .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
                        let metadata = fsl_replay::outcome::RecordingDiagnosticStorage::prepare(
                            system,
                            original,
                            &bounds,
                            index,
                            super::manifest::BACKEND_ID,
                            pointer_capacity,
                            locus,
                        )
                        .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
                        assert!(partial_publications.len() < partial_publications.capacity());
                        partial_publications.push((
                            admitted.observation_count(),
                            publication,
                            payload,
                            diagnostic,
                            document,
                            metadata,
                        ));
                    }
                    Ok::<_, super::recording::RecordingRefusal>(())
                })();
                prepare_publication.map_err(|error| error.with_safe_output(raw.clone()))?;
                Ok(raw)
            })();
            Ok::<_, filament_exact::Stop>(published)
        };
    let assessed = super::recording::assess_recording_native(request, exec, &mut before_prefix);
    drop(before_prefix);
    let completion = match assessed {
        Ok(completion) => completion,
        Err(refusal) if refusal.is_selection() => {
            // This is the original pre-row invocation refusal, not the typed
            // post-admission lifecycle evidence exception.
            let member = format!(
                "/request/items/{}{}",
                index.get(),
                refusal.pointer().unwrap_or("")
            );
            return crate::analyze::EngineReport::GlobalConformance(Box::new(ConformanceReport {
                recording_owner: None,
                shared_recording_output: None,
                terminal: TerminalRecord::disposition_invalid_request_by(
                    index,
                    Some(fsl_foundation::BackendId::new(super::manifest::BACKEND_ID)),
                    refusal.code(),
                    [("member".to_owned(), serde_json::json!(member))]
                        .into_iter()
                        .collect(),
                ),
                output: None,
                counterexample: None,
                stats: None,
            }));
        }
        Err(refusal) => {
            return crate::analyze::EngineReport::Refused(engine_refusal_owned(refusal));
        }
    };
    let assessment = Arc::clone(completion.assessment_handle());
    let (mut publication, global, mut payload, withheld_global, withheld_prefix_label) =
        match prepared {
            Some((publication, global, payload, withheld_global, withheld_prefix_label)) => (
                publication,
                Some(global),
                Some(payload),
                withheld_global,
                withheld_prefix_label,
            ),
            None => {
                let raw = assessment
                    .safe_output()
                    .expect("a callback preparation refusal retains its already-funded rows")
                    .clone();
                let publication = fsl_replay::outcome::SharedRecordingOutput::try_new(raw)
                    .expect("the original safe projection has no conclusions");
                (publication, None, None, None, None)
            }
        };
    let Some(facts) = assessment.native_facts() else {
        return internal_fault();
    };
    let mut preparation_refusal = None;
    let complete = facts.instance_recovery_handle().is_some();
    let mut observations = None;
    let mut completion = Some(completion);
    let terminal = if let Some(summaries) = facts.instance_recovery_handle() {
        let global = global.expect("Complete requires successful pre-prefix metadata preparation");
        if let Err(refusal) = recording_payload::complete_payload_funded(
            payload
                .as_mut()
                .expect("Complete retains the original funded payload"),
            &global,
            summaries,
            &owner,
            exec,
            &mut funds,
        ) {
            // Keep the actual Complete engine assessment/terminal. This is a
            // later acquisition failure, represented by the original owned source.
            preparation_refusal = Some(refusal);
        }
        publication = publication.with_complete_metadata(global, summaries.clone());
        let (terminal, issued_observations) =
            fsl_replay::settle::protocol_analysis::settle_recording_native(
                completion.take().expect("one original native execution"),
                diagnostic_storage.take_backend(),
            );
        observations = Some(issued_observations);
        terminal.expect("the actual complete native invocation issued its terminal")
    } else if let Some(refusal) = facts.evidence_refusal() {
        recording_evidence_terminal(index, refusal, diagnostic_storage, document_storage)
    } else if let Some(stopped) = facts.stopped() {
        recording_native_stop_terminal(index, stopped, diagnostic_storage)
    } else if let Some(refusal) = facts.owner_refusal() {
        recording_owner_refusal_terminal(index, refusal, diagnostic_storage)
    } else {
        recording_incomplete_input_with_diagnostic(index, diagnostic_storage)
    };
    let (assessment, prefixes, _checked_counterexample) = observations.unwrap_or_else(|| {
        fsl_replay::settle::protocol_analysis::settle_recording_native(
            completion.expect("the original noncomplete native execution"),
            None,
        )
        .1
    });
    let (counterexample, counterexample_wire, counterexample_owner) =
        if complete && assessment.global().label == "refuted" {
            let (wire, second_wire, owner) = prepared_counterexample
                .expect("a Complete refutation retains its actual original checked counterexample");
            (Some(wire), Some(second_wire), Some(owner))
        } else {
            (None, None, None)
        };
    // Prefix publication uses the actual retained prefix list. None on an
    // incremental request is a retained preparation refusal, never Some([]).
    if incremental {
        return recording_incremental_native_report(
            index,
            assessment,
            publication,
            accounting,
            terminal,
            prefixes,
            partial_publications,
            prepared_prefixes,
            payload,
            preparation_refusal,
            withheld_global,
            withheld_prefix_label,
            counterexample_owner,
            counterexample_wire,
            counterexample,
            &owner,
            exec,
            funds.into_lease(),
        );
    }
    let storage = funds.into_lease();
    crate::analyze::EngineReport::GlobalConformance(Box::new(ConformanceReport {
        recording_owner: Some(crate::analyze::RecordingReportOwner {
            native_prefixes: None,
            withheld_global,
            withheld_prefix_label,
            native_counterexample: counterexample,
            counterexample_owner,
            counterexample_wire,
            assessment,
            accounting,
            publication,
            payload,
            preparation_refusal,
            storage,
        }),
        shared_recording_output: None,
        terminal,
        output: None,
        counterexample: None,
        stats: None,
    }))
}

#[implements("FR-895-AC-56", "FR-621-AC-42", "FR-990-AC-9")]
fn recording_native_locus(
    index: fsl_foundation::RequestIndex,
) -> filament_contract_model::NativeJoinLocus {
    use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
    NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(index.get()),
        form: "recording_native_assessment",
    }
}

#[implements("FR-895-AC-58", "FR-896-AC-5", "FR-990-AC-19")]
#[implements("FR-289-AC-3")]
fn recording_prefix_observation(
    index: fsl_foundation::RequestIndex,
    assessment: &super::recording::RecordingAssessment,
    mut diagnostic: fsl_replay::outcome::RecordingDiagnosticStorage,
    document: fsl_replay::outcome::RecordingDocumentDiagnosticStorage,
) -> fsl_replay_base::proof_result::TerminalRecord {
    let facts = assessment
        .native_facts()
        .expect("the original retained native assessment has its owner");
    if facts.instance_recovery_handle().is_some() {
        let backend = diagnostic
            .take_backend()
            .expect("original prefix backend was prepared");
        let value = match assessment.global().label.as_str() {
            "proved" => fsl_replay::TerminalValue::Proved {
                basis: fsl_replay::ProofBasis::Exhaustive,
                certification: fsl_replay::Certification::Uncertified,
            },
            "refuted" => fsl_replay::TerminalValue::Refuted,
            "inconclusive" => {
                fsl_replay::TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::OpenHistory)
            }
            _ => fsl_replay::TerminalValue::Failed,
        };
        return fsl_replay_base::proof_result::TerminalRecord::decoded_observation(
            index, backend, value,
        );
    }
    if let Some(refusal) = facts.evidence_refusal() {
        recording_evidence_terminal(index, refusal, diagnostic, document)
    } else if let Some(stopped) = facts.stopped() {
        recording_native_stop_terminal(index, stopped, diagnostic)
    } else if let Some(refusal) = facts.owner_refusal() {
        recording_owner_refusal_terminal(index, refusal, diagnostic)
    } else {
        recording_incomplete_input_with_diagnostic(index, diagnostic)
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "move existing original producer owners without a context DTO"
)]
#[implements(
    "FR-895-AC-58",
    "FR-895-AC-61",
    "FR-896-AC-5",
    "FR-990-AC-19",
    "FR-621-AC-42"
)]
fn recording_incremental_native_report<M: fsl_eval::simulation::protocol::MemoryModel>(
    index: fsl_foundation::RequestIndex,
    assessment: std::sync::Arc<super::recording::RecordingAssessment>,
    mut publication: fsl_replay::outcome::SharedRecordingOutput,
    accounting: fsl_replay::outcome::recording_accounting::RecordingAccountingStorage,
    terminal: TerminalRecord,
    native_prefixes: Option<Vec<std::sync::Arc<super::recording::RecordingAssessment>>>,
    partials: Vec<RecordingPartialPublication>,
    prepared: Option<RecordingPrefixPublication>,
    mut payload: Option<serde_json::Value>,
    mut preparation_refusal: Option<super::recording::RecordingRefusal>,
    withheld_global: Option<serde_json::Value>,
    withheld_prefix_label: Option<serde_json::Value>,
    counterexample_owner: Option<RecordingCounterexampleOwner>,
    counterexample_wire: Option<(serde_json::Value, fsl_foundation::BackendId)>,
    counterexample: Option<Box<serde_json::Value>>,
    owner: &PayloadOwner<'_, '_, M>,
    exec: &EvalContext<'_>,
    storage: Option<filament_exact::StorageLease>,
) -> crate::analyze::EngineReport {
    // None is the original controller's actual retained preparation refusal.
    // No partial prefix or empty success list replaces it.
    if let Some(prefixes) = native_prefixes.as_ref() {
        if preparation_refusal.is_none() {
            let projected = (|| {
                let (count, mut views, mut values, key, last_payload, last_metadata) = prepared
                    .ok_or_else(|| {
                        super::recording::RecordingRefusal::fault(
                            "recording-prefix-publication-owner",
                            "original prefix storage absent",
                        )
                    })?;
                let target = std::sync::Arc::get_mut(&mut views).ok_or_else(|| {
                    super::recording::RecordingRefusal::fault(
                        "recording-prefix-publication-owner",
                        "original prefix storage is unique",
                    )
                })?;
                if prefixes.len() != partials.len() + usize::from(count != 0)
                    || target.capacity() < prefixes.len()
                    || values.capacity() < prefixes.len()
                {
                    return Err(super::recording::RecordingRefusal::fault(
                        "recording-prefix-publication-owner",
                        "actual prefix list and prepared storage agree",
                    ));
                }
                for (
                    prefix_owner,
                    (observations, raw, owned_raw, diagnostic, document, metadata),
                ) in prefixes.iter().zip(partials)
                {
                    let actual_raw = prefix_owner.safe_output().ok_or_else(|| {
                        super::recording::RecordingRefusal::fault(
                            "recording-prefix-publication-owner",
                            "original prefix has funded rows",
                        )
                    })?;
                    if !std::sync::Arc::ptr_eq(actual_raw, raw.raw_handle()) {
                        return Err(super::recording::RecordingRefusal::fault(
                            "recording-prefix-publication-owner",
                            "prefix rows share the actual callback owner",
                        ));
                    }
                    let record =
                        recording_prefix_observation(index, prefix_owner, diagnostic, document);
                    let summaries = prefix_owner
                        .native_facts()
                        .and_then(|facts| facts.instance_recovery_handle())
                        .cloned();
                    let view = metadata
                        .finish_prefix(observations, actual_raw.clone(), &record, summaries)
                        .ok_or_else(|| {
                            super::recording::RecordingRefusal::fault(
                                "recording-prefix-publication-owner",
                                "prepared metadata matches the actual prefix terminal",
                            )
                        })?;
                    let owned = view
                        .payload_funded(owned_raw, owner.system, owner.original, exec, owner.locus)
                        .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
                    target.push(view);
                    values.push(owned);
                }
                if count != 0 {
                    if !prefixes
                        .last()
                        .is_some_and(|last| std::sync::Arc::ptr_eq(last, &assessment))
                    {
                        return Err(super::recording::RecordingRefusal::fault(
                            "recording-prefix-publication-owner",
                            "last prefix is the actual settled owner",
                        ));
                    }
                    let summaries = assessment
                        .native_facts()
                        .and_then(|facts| facts.instance_recovery_handle())
                        .cloned();
                    let view = last_metadata
                        .finish_prefix(
                            count,
                            publication.raw_handle().clone(),
                            &terminal,
                            summaries,
                        )
                        .ok_or_else(|| {
                            super::recording::RecordingRefusal::fault(
                                "recording-prefix-publication-owner",
                                "final metadata matches the actual terminal",
                            )
                        })?;
                    let owned = view
                        .payload_funded(
                            last_payload,
                            owner.system,
                            owner.original,
                            exec,
                            owner.locus,
                        )
                        .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
                    target.push(view);
                    values.push(owned);
                }
                let root = payload
                    .as_mut()
                    .and_then(serde_json::Value::as_object_mut)
                    .ok_or_else(|| {
                        super::recording::RecordingRefusal::fault(
                            "recording-prefix-publication-owner",
                            "original funded item payload is present",
                        )
                    })?;
                root.insert(key, serde_json::Value::Array(values));
                Ok::<_, super::recording::RecordingRefusal>(views)
            })();
            match projected {
                Ok(prefixes) => publication = publication.with_prefixes(prefixes),
                Err(error) => preparation_refusal = Some(error),
            }
        }
    }
    crate::analyze::EngineReport::GlobalConformance(Box::new(ConformanceReport {
        recording_owner: Some(crate::analyze::RecordingReportOwner {
            native_prefixes,
            withheld_global,
            withheld_prefix_label,
            native_counterexample: counterexample,
            counterexample_owner,
            counterexample_wire,
            assessment,
            accounting,
            publication,
            payload,
            preparation_refusal,
            storage,
        }),
        shared_recording_output: None,
        terminal,
        output: None,
        counterexample: None,
        stats: None,
    }))
}

/// The wire counterexample, its payload with backend, and its retained owner.
type PreparedRecordingCounterexample = (
    Box<serde_json::Value>,
    (serde_json::Value, fsl_foundation::BackendId),
    RecordingCounterexampleOwner,
);

#[implements(
    "FR-895-AC-58",
    "FR-895-AC-60",
    "FR-895-AC-61",
    "FR-896-AC-12",
    "FR-991-AC-4"
)]
fn prepare_recording_counterexample<M: fsl_eval::simulation::protocol::MemoryModel>(
    assessment: &super::recording::RecordingAssessment,
    owner: &PayloadOwner<'_, '_, M>,
    exec: &EvalContext<'_>,
    funds: &mut dyn PublicationFunds,
) -> Result<PreparedRecordingCounterexample, super::recording::RecordingRefusal> {
    use base64::Engine as _;
    use serde_json::Value;
    let checked = assessment.checked_counterexample().ok_or_else(|| {
        super::recording::RecordingRefusal::fault(
            "recording-original-counterexample",
            "the native issuer retained its checked causal cut",
        )
    })?;
    let bytes = checked.bytes();
    let counterexample_owner = checked.owner();
    let position = counterexample_owner.1;
    let record = &counterexample_owner.3;
    let witness = record
        .recording_wire_funded(owner.system, owner.original, exec, owner.locus)
        .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
    let encoded_length = base64::encoded_len(bytes.len(), true).ok_or_else(|| {
        super::recording::RecordingRefusal::native_prefix_failure(
            fsl_replay::NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ),
        )
    })?;
    funds.reserve(encoded_length)?;
    let mut encoded = String::new();
    encoded
        .try_reserve_exact(encoded_length)
        .map_err(|_| recording_output_allocation(encoded_length))?;
    base64::engine::general_purpose::STANDARD.encode_string(&bytes, &mut encoded);
    assert_eq!(encoded.len(), encoded_length);
    let mut body = serde_json::Map::new();
    let mut member = |name: &'static str, value: Value, funds: &mut dyn PublicationFunds| {
        funds.reserve(4 * std::mem::size_of::<(String, Value)>())?;
        let key = recording_output_text(name, funds)?;
        body.insert(key, value);
        Ok::<_, super::recording::RecordingRefusal>(())
    };
    let kind = Value::String(recording_output_text("recording", funds)?);
    member("kind", kind, funds)?;
    member("recording", Value::String(encoded), funds)?;
    if let Some(position) = position {
        let position = owner.project(exec, &position)?;
        member("trace_position", position, funds)?;
    }
    member("separating_witness", witness, funds)?;
    let wire = Value::Object(body);
    // Existing AnalyzeRecord stores the native counterexample and its wire in
    // distinct owners. Pay the actual second owned copy before any prefix read.
    let second_wire = owner.clone_json(exec, &wire)?;
    funds.reserve(std::mem::size_of::<serde_json::Value>())?;
    let backend =
        fsl_foundation::BackendId::new(recording_output_text(super::manifest::BACKEND_ID, funds)?);
    Ok((
        Box::new(wire),
        (second_wire, backend),
        std::sync::Arc::clone(counterexample_owner),
    ))
}

/// Preserve the original post-raw lifecycle refusal and its original document
/// association using only storage admitted before the native prefix.
#[implements("FR-990-AC-20", "FR-895-AC-57", "FR-895-AC-58")]
fn recording_evidence_terminal<A: std::fmt::Debug>(
    index: fsl_foundation::RequestIndex,
    refusal: &super::recording::RecordingRefusal,
    mut prepared: fsl_replay::outcome::RecordingDiagnosticStorage,
    document: fsl_replay::outcome::RecordingDocumentDiagnosticStorage,
) -> fsl_replay_base::proof_result::TerminalStorage<A> {
    assert!(
        refusal.is_lifecycle_evidence(),
        "the original native owner classified this lifecycle refusal"
    );
    let catalog = refusal.code();
    let pointer = refusal
        .pointer()
        .expect("typed lifecycle evidence names its original member");
    let backend = prepared
        .take_backend()
        .expect("one original backend was prepared");
    let selection = refusal.is_selection();
    let header = prepared.header_mut();
    if selection {
        assert!(
            header.set_selection_member(index, pointer),
            "the selected member buffer was admitted before prefix work"
        );
    } else {
        assert!(
            header.set_str("pointer", pointer),
            "the recording pointer buffer was admitted before prefix work"
        );
    }
    let diagnostic = prepared.finish(catalog);
    let diagnostics = document.finish(diagnostic.clone(), selection).expect(
        "the same admitted pointer and original document association fit the prepared owner",
    );
    let terminal = if selection {
        fsl_replay_base::proof_result::TerminalStorage::disposition_invalid_request_by_recording(
            index, backend, diagnostic,
        )
    } else {
        fsl_replay_base::proof_result::TerminalStorage::declined_with(
            index,
            backend,
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            catalog,
        )
        .with_recording_diagnostic(diagnostic)
        .expect("the original lifecycle terminal and diagnostic use one catalog")
    };
    terminal
        .with_recording_document_diagnostics(diagnostics)
        .expect("the original item and document diagnostic share the same catalog")
}

/// Project actual native stop fields into storage admitted before the prefix.
/// The original typed error remains on the immutable assessment; it is never
/// cloned, replaced by a manufactured ReferenceOutputError, or string-parsed.
#[implements("FR-990-AC-20", "FR-895-AC-57")]
fn recording_native_stop_terminal<A: std::fmt::Debug>(
    index: fsl_foundation::RequestIndex,
    failure: &fsl_replay::NativeProtocolPrefixRefusal,
    mut prepared: fsl_replay::outcome::RecordingDiagnosticStorage,
) -> fsl_replay_base::proof_result::TerminalStorage<A> {
    use fsl_eval::simulation::model::{ModelKeyError as K, ModelKeyExpansionError as X};
    use fsl_foundation::diagnostic::EncodingRefusal as E;
    use fsl_replay::{IncompleteCause as I, NativeProtocolPrefixRefusal as P};
    let catalog = super::recording::RecordingRefusal::native_prefix_code(failure);
    let backend = prepared
        .take_backend()
        .expect("original recording backend was prepared once");
    if matches!(
        failure,
        P::Key(K::Unsupported(_)) | P::Expansion(X::Key(K::Unsupported(_)))
    ) {
        return fsl_replay_base::proof_result::TerminalStorage::disposition_unsupported_by_recording(
            index,
            backend,
            prepared.finish(catalog),
        );
    }
    let header = prepared.header_mut();
    let terminal = {
        match failure {
            P::Key(K::Unsupported(_)) | P::Expansion(X::Key(K::Unsupported(_))) => {
                fsl_replay_base::proof_result::TerminalStorage::unsupported(
                    index,
                    backend,
                    fsl_replay::UnavailabilityCause::Disposition,
                )
            }
            P::RecordedStop(stop) => fsl_replay_base::proof_result::TerminalStorage::incomplete(
                index,
                backend,
                I::Stopped { stop: stop.clone() },
            ),
            P::Stopped { stop, .. } => match fsl_foundation::stop_record::StopRecord::from_kernel(
                stop.clone(),
                fsl_replay_spine::route::BUILDER_BYTES_SETTING,
            ) {
                Ok(record) => fsl_replay_base::proof_result::TerminalStorage::incomplete(
                    index,
                    backend,
                    I::Stopped {
                        stop: Box::new(record),
                    },
                ),
                Err(_) => fsl_replay_base::proof_result::TerminalStorage::incomplete(
                    index,
                    backend,
                    I::ResourceExhausted,
                ),
            },
            P::Key(K::Stopped(stop)) | P::Expansion(X::Key(K::Stopped(stop))) => {
                fsl_replay_base::proof_result::TerminalStorage::incomplete(
                    index,
                    backend,
                    I::Stopped {
                        stop: Box::new(stop.clone()),
                    },
                )
            }
            P::Key(K::Encoding(E::Limit(limit)))
            | P::Expansion(X::Key(K::Encoding(E::Limit(limit)))) => {
                assert!(header.set_static("kind", limit.kind().catalog_cause()));
                assert!(header.set_u128("actual", limit.actual()));
                assert!(header.set_u128("bound", u128::from(limit.configured_bound())));
                assert!(header.set_static("setting", limit.setting().name()));
                fsl_replay_base::proof_result::TerminalStorage::incomplete(
                    index,
                    backend,
                    I::ResourceExhausted,
                )
            }
            P::Key(K::Encoding(E::Allocation { requested }))
            | P::Expansion(X::Key(K::Encoding(E::Allocation { requested }))) => {
                assert!(header.set_numeric("requested", *requested as u128));
                fsl_replay_base::proof_result::TerminalStorage::incomplete(
                    index,
                    backend,
                    I::ResourceExhausted,
                )
            }
            P::Expansion(X::Expansion(stop)) => {
                if let Some(requested) = stop.allocation_requested() {
                    assert!(header.set_numeric("requested", requested as u128));
                }
                if let Some(limit) = stop.limit() {
                    assert!(header.set_static("resource", limit.limit_name()));
                }
                if let fsl_eval::simulation::ExpansionFailure::Fault(catalog) = stop {
                    fsl_replay_base::proof_result::TerminalStorage::failed_with(
                        index, backend, *catalog,
                    )
                } else {
                    fsl_replay_base::proof_result::TerminalStorage::incomplete(
                        index,
                        backend,
                        I::ResourceExhausted,
                    )
                }
            }
            P::Key(K::SizeOverflow)
            | P::Expansion(X::Key(K::SizeOverflow))
            | P::Limited { .. }
            | P::NodeWire(fsl_foundation::node_wire::NodeWireError::Denied) => {
                fsl_replay_base::proof_result::TerminalStorage::incomplete(
                    index,
                    backend,
                    I::ResourceExhausted,
                )
            }
            P::Poisoned
            | P::MissingBudget
            | P::ForeignBudget
            | P::IdentityPolicy { .. }
            | P::MissingCancellation
            | P::ForeignCancellation => {
                fsl_replay_base::proof_result::TerminalStorage::failed_with(index, backend, catalog)
            }
            P::Fault(invariant) => {
                assert!(header.set_static("invariant", invariant));
                fsl_replay_base::proof_result::TerminalStorage::failed_with(index, backend, catalog)
            }
            // Other typed original source families retain their actual catalog
            // category. This is no general summary-omission/provenance exception;
            // shared/context readers still enforce the finite admitted arms.
            _ => match fsl_foundation::Code::from_code(catalog.code())
                .map(fsl_foundation::Code::category)
            {
                Some(filament_semantic_value::catalog::Category::Unsupported) => {
                    fsl_replay_base::proof_result::TerminalStorage::unsupported(
                        index,
                        backend,
                        fsl_replay::UnavailabilityCause::Disposition,
                    )
                }
                Some(filament_semantic_value::catalog::Category::Incomplete) => {
                    fsl_replay_base::proof_result::TerminalStorage::incomplete(
                        index,
                        backend,
                        I::ResourceExhausted,
                    )
                }
                Some(filament_semantic_value::catalog::Category::Refusal) => {
                    fsl_replay_base::proof_result::TerminalStorage::declined_with(
                        index,
                        backend,
                        fsl_replay::ProofRefusalCause::InvalidInput,
                        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                        catalog,
                    )
                }
                _ => fsl_replay_base::proof_result::TerminalStorage::failed_with(
                    index, backend, catalog,
                ),
            },
        }
    };
    terminal
        .with_recording_diagnostic(prepared.finish(catalog))
        .expect("the original terminal and shared diagnostic retain the same catalog")
}

/// Settle an original post-admission owner refusal without cloning its source
/// or creating an owned detail map after the original admission denied.
#[implements("FR-990-AC-20", "FR-895-AC-57", "FR-895-AC-58")]
fn recording_owner_refusal_terminal<A: std::fmt::Debug>(
    index: fsl_foundation::RequestIndex,
    refusal: &super::recording::RecordingRefusal,
    mut prepared: fsl_replay::outcome::RecordingDiagnosticStorage,
) -> fsl_replay_base::proof_result::TerminalStorage<A> {
    if let Some(native) = refusal.native_prefix() {
        return recording_native_stop_terminal(index, native, prepared);
    }
    let backend = prepared
        .take_backend()
        .expect("original recording backend was prepared before assessment");
    let catalog = refusal.code();
    if refusal.is_unavailable() {
        return fsl_replay_base::proof_result::TerminalStorage::disposition_unsupported_by_recording(
            index,
            backend,
            prepared.finish(catalog),
        );
    }
    let terminal = if let Some(limit) = refusal.clause_limit() {
        let header = prepared.header_mut();
        assert!(header.set_static("kind", limit.kind().catalog_cause()));
        assert!(header.set_u128("actual", limit.actual()));
        assert!(header.set_u128("bound", u128::from(limit.configured_bound())));
        assert!(header.set_static("setting", limit.setting().name()));
        fsl_replay_base::proof_result::TerminalStorage::declined_with(
            index,
            backend,
            fsl_replay::ProofRefusalCause::IncompleteInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::StageLimitExceeded),
            catalog,
        )
    } else if let Some((limit, value)) = refusal.reached_limit() {
        let header = prepared.header_mut();
        assert!(header.set_static("resource", limit.as_str()));
        assert!(header.set_static("setting", limit.setting()));
        assert!(header.set_u128("bound", u128::from(value)));
        fsl_replay_base::proof_result::TerminalStorage::incomplete(
            index,
            backend,
            fsl_replay::IncompleteCause::Stopped {
                stop: Box::new(limit.stop_record(value, None)),
            },
        )
    } else if refusal.is_fault() {
        fsl_replay_base::proof_result::TerminalStorage::failed_with(index, backend, catalog)
    } else {
        // The actual owner keeps its source and catalog. No ordinary raw
        // recording failure is promoted into lifecycle-evidence authority here.
        fsl_replay_base::proof_result::TerminalStorage::declined_with(
            index,
            backend,
            fsl_replay::ProofRefusalCause::Refused,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::StageLimitExceeded),
            catalog,
        )
    };
    terminal
        .with_recording_diagnostic(prepared.finish(catalog))
        .expect("the original owner terminal retains its exact diagnostic catalog")
}

#[implements("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-12", "FR-990-AC-20")]
fn recording_incomplete_input_with_diagnostic<A: std::fmt::Debug>(
    index: fsl_foundation::RequestIndex,
    mut prepared: fsl_replay::outcome::RecordingDiagnosticStorage,
) -> fsl_replay_base::proof_result::TerminalStorage<A> {
    let backend = prepared
        .take_backend()
        .expect("original backend was prepared before recording assessment");
    let catalog = CatalogCode::new("invalid_runtime_input", "missing-member");
    fsl_replay_base::proof_result::TerminalStorage::declined_with(
        index,
        backend,
        fsl_replay::ProofRefusalCause::IncompleteInput,
        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        catalog,
    )
    .with_recording_diagnostic(prepared.finish(catalog))
    .expect("the incomplete-input terminal and diagnostic share their catalog")
}

/// The recording arm of one global-conformance request.
#[allow(
    clippy::too_many_arguments,
    reason = "one recording binds its selected protocol, subject, document, population, and replay limits"
)]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
pub(crate) fn global_recording_item<'a>(
    index: fsl_foundation::RequestIndex,
    package: &'a fsl_package::CheckedPackage,
    selected_protocol: String,
    capacities: Vec<fsl_eval::model_subject::CapacityBinding>,
    subject: Option<fsl_eval::model_subject::ProtocolSubject<'a>>,
    recording_identity: Option<fsl_semantics::model::observation::DocumentRef>,
    recording: Option<&'a [u8]>,
    population: Option<serde_json::Value>,
    incremental: bool,
    replay_limits: ReplayLimits,
    compensation_limits: crate::analyze::request::RecordingCompensationLimits,
    selected_execution_instance: Option<fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<
        super::recording_workflow_bindings::RecordingWorkflowBindings,
    >,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    assessed_root: Option<&'a fsl_replay::protocol_analysis::AssessedRootDraft>,
    value_limits: filament_exact::ValueLimits,
) -> crate::analyze::AnalyzeItem<'a> {
    global_recording_item_in(
        index,
        super::recording_input::Input::Source(package),
        selected_protocol,
        capacities,
        subject,
        recording_identity,
        recording,
        population,
        incremental,
        replay_limits,
        compensation_limits,
        selected_execution_instance,
        selected_workflow_bindings,
        max_messages,
        max_live_instances,
        assessed_root,
        value_limits,
    )
}

/// Recording settlement over authenticated admitted protocol facts.
pub(crate) struct PackageRecordingRequest<'a> {
    pub(crate) assessed_root: Option<&'a fsl_replay::protocol_analysis::AssessedRootDraft>,
    pub(crate) max_messages: Option<u64>,
    pub(crate) max_live_instances: Option<u64>,
    pub(crate) input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    pub(crate) selected_protocol: String,
    pub(crate) subject: Option<fsl_eval::model_subject::ProtocolSubject<'a>>,
    pub(crate) selected_execution_instance: Option<fsl_foundation::WorkflowInstanceKey>,
    pub(crate) selected_workflow_bindings:
        Option<super::recording_workflow_bindings::RecordingWorkflowBindings>,
    pub(crate) recording_identity: Option<fsl_semantics::model::observation::DocumentRef>,
    pub(crate) recording: Option<&'a [u8]>,
    pub(crate) population: Option<serde_json::Value>,
    pub(crate) incremental: bool,
    pub(crate) replay_limits: ReplayLimits,
    pub(crate) compensation_limits: crate::analyze::request::RecordingCompensationLimits,
    /// The value limits of the item's route.
    pub(crate) value_limits: filament_exact::ValueLimits,
}

#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
pub(crate) fn package_global_recording_item<'a>(
    index: fsl_foundation::RequestIndex,
    request: PackageRecordingRequest<'a>,
) -> crate::analyze::AnalyzeItem<'a> {
    global_recording_item_in(
        index,
        super::recording_input::Input::Package(Box::new(request.input)),
        request.selected_protocol,
        Vec::new(),
        request.subject,
        request.recording_identity,
        request.recording,
        request.population,
        request.incremental,
        request.replay_limits,
        request.compensation_limits,
        request.selected_execution_instance,
        request.selected_workflow_bindings,
        request.max_messages,
        request.max_live_instances,
        request.assessed_root,
        request.value_limits,
    )
}

/// Decide package behavior conformance over each admitted object or scalar value.
#[implements(
    "FR-125-AC-13",
    "FR-896-AC-7",
    "FR-896-AC-8",
    "FR-896-AC-9",
    "FR-990-AC-11"
)]
#[implements("FR-621-AC-37")]
#[implements("FR-1051-AC-43")]
pub(crate) fn package_global_behavior_item<'a>(
    index: fsl_foundation::RequestIndex,
    kind: filament_checked::model::capability::Capability,
    input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    binding: crate::analyze::SubjectBinding<'a>,
    limits: crate::analyze::AnalyzeLimits,
    protocol: String,
    form: crate::analyze::TemporalItem,
) -> crate::analyze::AnalyzeItem<'a> {
    crate::analyze::AnalyzeItem::new_with_output_admission(
        index,
        filament_checked::model::capability::Capability::GlobalConformance,
        Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        fsl_route::Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, claim, _diagnostic, output_owner| {
            let root = limits.route_root(cancel);
            let mut exec = root.exec();
            let exec = &mut exec;
            let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
            let report = (|| {
                let temporal = match form.checked_copy(exec.bounds(), exec.builder()) {
                    Ok(temporal) => temporal,
                    Err(stop) => {
                        return Ok(crate::analyze::EngineReport::Refused(
                            crate::analyze::items::kernel_stop_refusal(stop),
                        ))
                    }
                };
                let Some(package_form) = input.evaluator.package_protocol(&protocol) else {
                    return Ok(internal_fault());
                };
                if let Some(selected) = temporal.protocol.as_ref() {
                    if selected.protocol != protocol {
                        return Ok(wrong_protocol_subject(index, &selected.protocol));
                    }
                }
                let selected_protocol = temporal.protocol.as_ref();
                let selected_memory =
                    selected_protocol.map_or(&[][..], |selected| selected.memory.as_slice());
                let memory = match fsl_eval::simulation::protocol::ResolvedMemory::resolve_package(
                    &package_form,
                    selected_memory,
                ) {
                    Ok(memory) => memory,
                    Err(_) => return Ok(internal_fault()),
                };
                let program =
                    match fsl_eval::simulation::protocol::PackageProtocolProgram::with_memory(
                        &input,
                        package_form,
                        memory.clone(),
                        exec,
                    ) {
                        Ok(program) => program,
                        Err(_) => {
                            return Ok(crate::analyze::EngineReport::Refused(
                                crate::analyze::Refusal::Unsupported(
                                    filament_semantic_value::catalog::CatalogCode::new(
                                        "unsupported_construct",
                                        "not-yet-implemented",
                                    ),
                                ),
                            ));
                        }
                    };
                // The source route's bound: the item's own `max_candidates`
                // when it selects a protocol subject, else the run's
                // `expansion.max_candidates`, so both routes record one value.
                let max_candidates = selected_protocol
                    .map_or(limits.subject.expansion.max_candidates, |_| {
                        temporal.max_candidates
                    });
                let mut remaining_limits = temporal.limits;
                let simulation = fsl_eval::simulation::model::ModelSimulationRequest {
                    input: input.clone().with_session_limits(limits.evaluation),
                    packages: binding.packages,
                    snapshots: binding.snapshots,
                    initial: binding.initial.clone(),
                    universes: binding.universes.clone(),
                    limits: fsl_eval::simulation::model::SubjectRunLimits {
                        normalization: limits.subject.normalization,
                        observation: limits.subject.observation,
                        expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates },
                        emit: limits.subject.emit,
                    },
                };
                let model = match fsl_eval::simulation::model::ModelSystem::new(simulation, exec) {
                    Ok(model) => model,
                    Err(failure) => {
                        return Ok(crate::analyze::EngineReport::Refused(
                            crate::analyze::admission(&failure),
                        ));
                    }
                };
                let metadata =
                    match super::recording_input::Protocol::package(&input, &protocol, exec) {
                        Ok(Some(metadata)) => metadata,
                        Ok(None) => return Ok(unsupported_global_protocol()),
                        Err(refusal) => {
                            return Ok(crate::analyze::EngineReport::Refused(engine_refusal(
                                &refusal,
                            )))
                        }
                    };
                let over_type = &program.over_type;
                // FR-882-AC-3: a scalar `over` is observed through the one model
                // the request selects; several selections are not yet admitted.
                if !matches!(over_type, filament_exact::ValueType::Reference(_))
                    && input.model_selections.len() > 1
                {
                    return Ok(unsupported_global_protocol());
                }
                if !matches!(over_type, filament_exact::ValueType::Reference(_))
                    && binding.initial.is_empty()
                {
                    return Ok(empty_population_report(
                        index,
                        fsl_replay::InconclusiveCause::NoInitialState,
                    ));
                }
                if let Some(role) = missing_package_role(&program, &binding) {
                    return Ok(missing_role_report(index, &role));
                }
                let instances = match claim_over_instances(index, &model, over_type, exec) {
                    Ok(instances) => instances,
                    Err(report) => return Ok(*report),
                };
                let role_bindings = package_role_bindings(&program, &binding, selected_protocol);
                let instances = if let Some(over) =
                    selected_protocol.and_then(|selected| selected.over.as_ref())
                {
                    let selected = crate::analyze::protocol_item::over_instance(&binding, over);
                    if !instances.contains(&selected) {
                        return Ok(wrong_over_subject());
                    }
                    vec![selected]
                } else {
                    instances
                };
                let mut reports = Vec::with_capacity(instances.len());
                for over in instances {
                    let subject = package_subject(PackageSubjectParts {
                        input: &input,
                        binding: &binding,
                        limits: &limits,
                        protocol: &protocol,
                        over,
                        roles: role_bindings.clone(),
                        memory: memory.clone(),
                        selected: selected_protocol,
                        max_candidates,
                    });
                    let (replay_subject, certificate_subject, scan_subject) =
                        match clone_protocol_subjects(&subject, exec) {
                            Ok(subjects) => subjects,
                            Err(stop) => {
                                return Ok(crate::analyze::EngineReport::Refused(
                                    crate::analyze::items::kernel_stop_refusal(stop),
                                ))
                            }
                        };
                    let report = every_behavior_result(
                        index,
                        claim,
                        kind,
                        &metadata,
                        &temporal,
                        subject,
                        replay_subject,
                        certificate_subject,
                        scan_subject,
                        limits.replay,
                        limits.effective_model_check_search(),
                        temporal.limits,
                        remaining_limits,
                        &mut accounting,
                        output_owner,
                        exec,
                    )?;
                    let crate::analyze::EngineReport::GlobalConformance(report) = report else {
                        return Ok(report);
                    };
                    consume_run_stats(&mut remaining_limits, report.stats);
                    if report.terminal.value().incomplete_cause().is_some()
                        || matches!(report.terminal.value(), fsl_replay::TerminalValue::Failed)
                    {
                        return Ok(crate::analyze::EngineReport::GlobalConformance(report));
                    }
                    let refuted =
                        matches!(report.terminal.value(), fsl_replay::TerminalValue::Refuted);
                    reports.push(*report);
                    if refuted {
                        break;
                    }
                }
                Ok(select_global_report(reports, &accounting, exec))
            })();
            Ok(report?.with_accounting(accounting))
        },
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "one recording binds its selected protocol, subject, document, population, and replay limits"
)]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
fn global_recording_item_in<'a>(
    index: fsl_foundation::RequestIndex,
    package: super::recording_input::Input<'a, 'a>,
    selected_protocol: String,
    capacities: Vec<fsl_eval::model_subject::CapacityBinding>,
    subject: Option<fsl_eval::model_subject::ProtocolSubject<'a>>,
    recording_identity: Option<fsl_semantics::model::observation::DocumentRef>,
    recording: Option<&'a [u8]>,
    population: Option<serde_json::Value>,
    incremental: bool,
    replay_limits: ReplayLimits,
    compensation_limits: crate::analyze::request::RecordingCompensationLimits,
    selected_execution_instance: Option<fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<
        super::recording_workflow_bindings::RecordingWorkflowBindings,
    >,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    assessed_root: Option<&'a fsl_replay::protocol_analysis::AssessedRootDraft>,
    value_limits: filament_exact::ValueLimits,
) -> crate::analyze::AnalyzeItem<'a> {
    let has_recording = recording.is_some();
    let item = crate::analyze::AnalyzeItem::new_with_output_admission(
        index,
        filament_checked::model::capability::Capability::GlobalConformance,
        Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        fsl_route::Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, _output_owner| {
            let root = crate::analyze::RouteRoot::new(value_limits, cancel);
            let mut exec = root.exec();
            Ok(match recording {
                Some(recording) => recording_result(
                    index,
                    &package,
                    &selected_protocol,
                    subject.as_ref(),
                    &capacities,
                    recording_identity.as_ref(),
                    recording,
                    population,
                    incremental,
                    replay_limits,
                    compensation_limits,
                    &mut exec,
                    selected_execution_instance.as_ref(),
                    selected_workflow_bindings.as_ref(),
                    max_messages,
                    max_live_instances,
                    assessed_root,
                ),
                None => crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Declined(
                    fsl_replay::ProofRefusalCause::InvalidInput,
                    fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                    filament_semantic_value::catalog::CatalogCode::new(
                        "invalid_runtime_input",
                        "missing-member",
                    ),
                )),
            })
        },
    );
    if has_recording {
        item
    } else {
        item.report_only()
    }
}

#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
pub(crate) fn recording_subject<'a>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'a>,
    binding: &crate::analyze::SubjectBinding<'a>,
    limits: &crate::analyze::AnalyzeLimits,
    form: &crate::analyze::TemporalItem,
) -> Result<Option<ProtocolSubject<'a>>, super::SubjectRefusal> {
    let Some(selected) = form.protocol.as_ref() else {
        return Ok(None);
    };
    let Some(over) = selected.over.as_ref() else {
        return Ok(None);
    };
    crate::analyze::protocol_item::subject_of(
        input,
        binding,
        limits,
        form.max_candidates,
        selected,
        &crate::analyze::protocol_item::over_instance(binding, over),
    )
    .map(Some)
}

#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
pub(crate) fn recording_subject_refusal<'a>(
    index: fsl_foundation::RequestIndex,
    refusal: super::SubjectRefusal,
) -> crate::analyze::AnalyzeItem<'a> {
    crate::analyze::AnalyzeItem::new(
        index,
        filament_checked::model::capability::Capability::GlobalConformance,
        Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        fsl_route::Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |_| match &refusal {
            super::SubjectRefusal::UnknownProtocol(name) => wrong_protocol_subject(index, name),
            super::SubjectRefusal::Memory(_) => wrong_over_subject(),
        },
    )
    .report_only()
}

/// Decline a global request before analysis when a static role has no
/// selected model implementation.
pub(crate) fn missing_role_item(
    index: fsl_foundation::RequestIndex,
    role: &str,
) -> crate::analyze::AnalyzeItem<'static> {
    let role = role.to_owned();
    crate::analyze::AnalyzeItem::new_with_output_admission(
        index,
        filament_checked::model::capability::Capability::GlobalConformance,
        Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        fsl_route::Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |_cancel, _engine, _claim, _diagnostic, _output_owner| {
            Ok(missing_role_report(index, &role))
        },
    )
    .report_only()
}

fn missing_role_report(
    _index: fsl_foundation::RequestIndex,
    role: &str,
) -> crate::analyze::EngineReport {
    let detail = [("role".to_owned(), serde_json::json!(role))]
        .into_iter()
        .collect();
    crate::analyze::EngineReport::Refused(crate::analyze::Refusal::declined_with_detail(
        fsl_replay::ProofRefusalCause::IncompleteInput,
        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::MissingDeclaration),
        filament_semantic_value::catalog::CatalogCode::new("missing_declaration", "missing-name"),
        detail,
    ))
}

/// The every-behavior arm of a global-conformance request.
#[implements(
    "FR-125-AC-13",
    "FR-896-AC-7",
    "FR-896-AC-8",
    "FR-896-AC-9",
    "FR-990-AC-11"
)]
#[implements("FR-621-AC-37")]
#[implements("FR-1051-AC-43")]
pub(crate) fn global_behavior_item<'a>(
    index: fsl_foundation::RequestIndex,
    kind: filament_checked::model::capability::Capability,
    analysis: &crate::analyze::RunInput<'a>,
    binding: crate::analyze::SubjectBinding<'a>,
    limits: crate::analyze::AnalyzeLimits,
    protocol: &'a filament_checked::model::protocol::CheckedProtocol,
    form: &'a crate::analyze::TemporalItem,
) -> crate::analyze::AnalyzeItem<'a> {
    let (package, input) = (analysis.package, &analysis.model);
    let form = form.clone();
    let input = input.clone();
    crate::analyze::AnalyzeItem::new_with_output_admission(
        index,
        filament_checked::model::capability::Capability::GlobalConformance,
        Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        fsl_route::Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, claim, _diagnostic, output_owner| {
            let root = limits.route_root(cancel);
            let mut exec = root.exec();
            let exec = &mut exec;
            let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
            let report = (|| {
                let finite_limits =
                    match super::finite_replay_limits(limits, exec.bounds(), exec.builder()) {
                        Ok(limits) => limits,
                        Err(stop) => {
                            return Ok(crate::analyze::EngineReport::Refused(
                                crate::analyze::items::kernel_stop_refusal(stop),
                            ))
                        }
                    };
                let subject_builder = super::finite_replay::ReplaySubject {
                    package,
                    input: &input,
                    binding: &binding,
                    limits: &finite_limits,
                    protocol,
                };
                if let Some(selected) = form.protocol.as_ref() {
                    if selected.protocol != protocol.name() {
                        return Ok(wrong_protocol_subject(index, &selected.protocol));
                    }
                }
                let model = match ModelSystem::new(subject_builder.simulation(), exec) {
                    Ok(model) => model,
                    Err(_) => return Ok(internal_fault()),
                };
                let Some(over_type) = protocol
                    .slots()
                    .scopes()
                    .binders()
                    .first()
                    .filter(|binder| binder.node().is_none())
                    .map(|binder| binder.value_type())
                else {
                    return Ok(internal_fault());
                };
                // FR-882-AC-3: a scalar `over` is observed through the one model
                // the request selects; several selections are not yet admitted.
                if !matches!(over_type, filament_exact::ValueType::Reference(_))
                    && input.model_selections.len() > 1
                {
                    return Ok(unsupported_global_protocol());
                }
                if !matches!(over_type, filament_exact::ValueType::Reference(_))
                    && binding.initial.is_empty()
                {
                    return Ok(empty_population_report(
                        index,
                        fsl_replay::InconclusiveCause::NoInitialState,
                    ));
                }
                let instances = match claim_over_instances(index, &model, over_type, exec) {
                    Ok(instances) => instances,
                    Err(report) => return Ok(*report),
                };
                let selected_over = form
                    .protocol
                    .as_ref()
                    .and_then(|selected| selected.over.as_ref());
                let instances = if let Some(over) = selected_over {
                    let selected = crate::analyze::protocol_item::over_instance(&binding, over);
                    if !instances.contains(&selected) {
                        return Ok(wrong_over_subject());
                    }
                    vec![selected]
                } else {
                    instances
                };
                let metadata =
                    match super::recording_input::Protocol::source(protocol, package, exec) {
                        Ok(metadata) => metadata,
                        Err(refusal) => {
                            return Ok(crate::analyze::EngineReport::Refused(engine_refusal(
                                &refusal,
                            )))
                        }
                    };
                let mut reports = Vec::with_capacity(instances.len());
                let mut remaining = match form.checked_copy(exec.bounds(), exec.builder()) {
                    Ok(form) => form,
                    Err(stop) => {
                        return Ok(crate::analyze::EngineReport::Refused(
                            crate::analyze::items::kernel_stop_refusal(stop),
                        ))
                    }
                };
                for over in instances {
                    let subject = if let Some(selected) = form.protocol.as_ref() {
                        match crate::analyze::protocol_item::subject_of(
                            &input,
                            &binding,
                            &limits,
                            form.max_candidates,
                            selected,
                            &over,
                        ) {
                            Ok(subject) => subject,
                            Err(crate::protocol_analysis::SubjectRefusal::UnknownProtocol(
                                name,
                            )) => {
                                return Ok(wrong_protocol_subject(index, &name));
                            }
                            Err(crate::protocol_analysis::SubjectRefusal::Memory(_)) => {
                                return Ok(wrong_over_subject());
                            }
                        }
                    } else {
                        match subject_builder.subject::<fsl_replay::ModelCheckSettlementError>(over)
                        {
                            Ok(subject) => subject,
                            Err(super::finite_replay::ReplayFault::UnboundCapacity(_)) => {
                                return Ok(crate::analyze::EngineReport::Refused(
                                    crate::analyze::Refusal::RequiresBound,
                                ));
                            }
                            Err(_) => return Ok(internal_fault()),
                        }
                    };
                    let (replay_subject, certificate_subject, scan_subject) =
                        match clone_protocol_subjects(&subject, exec) {
                            Ok(subjects) => subjects,
                            Err(stop) => {
                                return Ok(crate::analyze::EngineReport::Refused(
                                    crate::analyze::items::kernel_stop_refusal(stop),
                                ))
                            }
                        };
                    let report = match every_behavior_result(
                        index,
                        claim,
                        kind,
                        &metadata,
                        &remaining,
                        subject,
                        replay_subject,
                        certificate_subject,
                        scan_subject,
                        limits.replay,
                        limits.effective_model_check_search(),
                        form.limits,
                        remaining.limits,
                        &mut accounting,
                        output_owner,
                        exec,
                    )? {
                        crate::analyze::EngineReport::GlobalConformance(report) => report,
                        other => return Ok(other),
                    };
                    consume_run_stats(&mut remaining.limits, report.stats);
                    if report.terminal.value().incomplete_cause().is_some()
                        || matches!(report.terminal.value(), fsl_replay::TerminalValue::Failed)
                    {
                        return Ok(crate::analyze::EngineReport::GlobalConformance(report));
                    }
                    let refuted =
                        matches!(report.terminal.value(), fsl_replay::TerminalValue::Refuted);
                    reports.push(*report);
                    if refuted {
                        break;
                    }
                }
                Ok(select_global_report(reports, &accounting, exec))
            })();
            Ok(report?.with_accounting(accounting))
        },
    )
}

#[implements("FR-125-AC-13")]
fn claim_over_instances(
    index: fsl_foundation::RequestIndex,
    model: &ModelSystem<'_>,
    over_type: &filament_exact::ValueType,
    exec: &EvalContext<'_>,
) -> Result<Vec<fsl_eval::model_subject::ModelInstance>, Box<crate::analyze::EngineReport>> {
    if matches!(over_type, filament_exact::ValueType::Reference(_)) {
        return model
            .claim_instances(over_type, exec.bounds(), exec.builder())
            .map(|instances| instances.as_slice().to_vec())
            .map_err(
                |failure| match crate::analyze::items::instance_stop(failure) {
                    crate::analyze::items::InstanceStop::Inconclusive(cause) => {
                        Box::new(empty_population_report(index, cause))
                    }
                    crate::analyze::items::InstanceStop::Refused(refusal) => {
                        Box::new(crate::analyze::EngineReport::Refused(refusal))
                    }
                },
            );
    }
    Ok(vec![fsl_eval::model_subject::ModelInstance {
        population: filament_checked::key::DeclarationKey {
            package: String::new(),
            node: String::new(),
        },
        key: String::new(),
    }])
}

fn unsupported_global_protocol() -> crate::analyze::EngineReport {
    crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Unsupported(CatalogCode::new(
        "unsupported_construct",
        "not-yet-implemented",
    )))
}

#[implements("FR-896-AC-4")]
fn missing_package_role(
    program: &fsl_eval::simulation::protocol::PackageProtocolProgram<'_>,
    binding: &crate::analyze::SubjectBinding<'_>,
) -> Option<String> {
    let selected: std::collections::BTreeSet<_> = binding
        .universes
        .iter()
        .map(|universe| universe.population.package.as_str())
        .collect();
    program
        .roles
        .iter()
        .filter(|role| !role.replicated)
        .find(|role| !selected.contains(role.model_package.as_str()))
        .map(|role| role.name.clone())
}

#[implements("FR-205-AC-1")]
fn package_role_bindings(
    program: &fsl_eval::simulation::protocol::PackageProtocolProgram<'_>,
    binding: &crate::analyze::SubjectBinding<'_>,
    selected: Option<&crate::analyze::request::ProtocolBinding>,
) -> Vec<fsl_eval::model_subject::RoleBinding> {
    if let Some(selected) = selected {
        return selected.roles.clone();
    }
    let packages: std::collections::BTreeSet<_> = binding
        .universes
        .iter()
        .map(|universe| universe.population.package.as_str())
        .collect();
    program
        .roles
        .iter()
        .filter(|role| !role.replicated && !role.whole_model)
        .filter_map(|role| {
            let package = role.model_package.as_str();
            packages
                .contains(package)
                .then(|| fsl_eval::model_subject::RoleBinding {
                    role: role.name.clone(),
                    model: package.to_owned(),
                })
        })
        .collect()
}

struct PackageSubjectParts<'a> {
    input: &'a fsl_eval::simulation::model::ModelCheckInput<'a>,
    binding: &'a crate::analyze::SubjectBinding<'a>,
    limits: &'a crate::analyze::AnalyzeLimits,
    protocol: &'a str,
    over: fsl_eval::model_subject::ModelInstance,
    roles: Vec<fsl_eval::model_subject::RoleBinding>,
    memory: fsl_eval::simulation::protocol::ResolvedMemory,
    selected: Option<&'a crate::analyze::request::ProtocolBinding>,
    max_candidates: u64,
}

fn package_subject<'a>(
    parts: PackageSubjectParts<'a>,
) -> fsl_eval::model_subject::ProtocolSubject<'a> {
    let PackageSubjectParts {
        input,
        binding,
        limits,
        protocol,
        over,
        roles,
        memory,
        selected,
        max_candidates,
    } = parts;
    fsl_eval::model_subject::ProtocolSubject {
        model: fsl_eval::model_subject::ModelSubject {
            simulation: fsl_eval::simulation::model::ModelSimulationRequest {
                input: input.clone().with_session_limits(limits.evaluation),
                packages: binding.packages,
                snapshots: binding.snapshots,
                initial: binding.initial.clone(),
                universes: binding.universes.clone(),
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: limits.subject.normalization,
                    observation: limits.subject.observation,
                    expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates },
                    emit: limits.subject.emit,
                },
            },
            proof_bounds: Vec::new(),
        },
        protocol: protocol.to_owned(),
        over,
        roles,
        capacities: selected.map_or_else(Vec::new, |selected| selected.capacities.clone()),
        memory,
    }
}

fn clone_protocol_subject<'a>(
    subject: &fsl_eval::model_subject::ProtocolSubject<'a>,
    exec: &EvalContext<'_>,
) -> Result<fsl_eval::model_subject::ProtocolSubject<'a>, filament_exact::Stop> {
    Ok(fsl_eval::model_subject::ProtocolSubject {
        model: fsl_eval::model_subject::ModelSubject {
            simulation: subject.model.simulation.clone(),
            proof_bounds: subject
                .model
                .proof_bounds
                .iter()
                .map(|proof| proof.checked_copy(exec.bounds(), exec.builder()))
                .collect::<Result<_, _>>()?,
        },
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: subject.roles.clone(),
        capacities: subject.capacities.clone(),
        memory: subject.memory.clone(),
    })
}

fn clone_protocol_subjects<'a>(
    subject: &fsl_eval::model_subject::ProtocolSubject<'a>,
    exec: &EvalContext<'_>,
) -> Result<
    (
        fsl_eval::model_subject::ProtocolSubject<'a>,
        fsl_eval::model_subject::ProtocolSubject<'a>,
        fsl_eval::model_subject::ProtocolSubject<'a>,
    ),
    filament_exact::Stop,
> {
    Ok((
        clone_protocol_subject(subject, exec)?,
        clone_protocol_subject(subject, exec)?,
        clone_protocol_subject(subject, exec)?,
    ))
}

/// An instance runs on what is left of the item's shared budget, but a stop
/// reports the limit as the item configured it (FR-126 `ReachedLimit`).
#[implements("FR-126-AC-26")]
fn report_configured_limit(
    mut outcome: fsl_replay::ModelCheckOutcome<ProtocolTransition>,
    configured: fsl_replay::ModelCheckLimits,
) -> fsl_replay::ModelCheckOutcome<ProtocolTransition> {
    use fsl_replay::ModelCheckLimit as Limit;
    use fsl_replay::ModelCheckOutcome::{Stopped, StoppedShared};
    let widen = |count: usize| u64::try_from(count).unwrap_or(u64::MAX);
    let configure = |stop: &mut fsl_foundation::stop_record::StopRecord| {
        let bound = [
            (Limit::MaxStates, widen(configured.limits.max_states)),
            (
                Limit::MaxTransitions,
                widen(configured.limits.max_transitions),
            ),
            (Limit::MaxAutomatonStates, configured.max_automaton_states),
        ]
        .into_iter()
        .find(|(limit, _)| stop.setting == Some(limit.setting()));
        if let Some((_, bound)) = bound {
            stop.bound = Some(bound);
        }
        bound.is_some()
    };
    match &mut outcome {
        Stopped { stop, .. } => {
            configure(stop);
        }
        // A shared record is immutable: a widened one is carried inline.
        StoppedShared { stop, stats } => {
            let mut record = stop.as_ref().as_ref().clone();
            if configure(&mut record) {
                outcome = Stopped {
                    stop: record,
                    stats: *stats,
                };
            }
        }
        _ => {}
    }
    outcome
}

fn consume_run_stats(
    limits: &mut fsl_replay::ModelCheckLimits,
    stats: Option<fsl_replay::RunStats>,
) {
    let Some(stats) = stats else { return };
    let used = |count: u64| usize::try_from(count).unwrap_or(usize::MAX);
    limits.limits.max_states = limits
        .limits
        .max_states
        .saturating_sub(used(stats.product_states));
    limits.limits.max_transitions = limits
        .limits
        .max_transitions
        .saturating_sub(used(stats.product_edges));
    limits.max_automaton_states = limits
        .max_automaton_states
        .saturating_sub(stats.automaton_states);
}

#[implements("FR-126-AC-33", "FR-621-AC-37")]
fn select_global_report(
    mut reports: Vec<ConformanceReport>,
    accounting: &AccountingCapture,
    exec: &EvalContext<'_>,
) -> crate::analyze::EngineReport {
    let records = reports
        .iter()
        .map(|report| &report.terminal)
        .collect::<Vec<_>>();
    let selected =
        match crate::analyze::instance_records::decisive(&records, exec.bounds(), exec.builder()) {
            Ok(selected) => selected,
            Err(stop) => {
                return crate::analyze::EngineReport::Refused(
                    crate::analyze::items::kernel_stop_refusal(stop),
                )
            }
        };
    let mut report = reports.remove(selected);
    if let Some(fingerprint) = accounting.as_ref().ok().and_then(|item| item.fingerprint()) {
        report
            .terminal
            .set_fingerprint_collision_inputs(FingerprintAccounting::key_inputs(fingerprint));
    }
    crate::analyze::EngineReport::GlobalConformance(Box::new(report))
}

fn wrong_protocol_subject(
    _index: fsl_foundation::RequestIndex,
    protocol: &str,
) -> crate::analyze::EngineReport {
    let detail = [("protocol".to_owned(), serde_json::json!(protocol))]
        .into_iter()
        .collect();
    crate::analyze::EngineReport::Refused(crate::analyze::Refusal::declined_with_detail(
        fsl_replay::ProofRefusalCause::InvalidInput,
        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        CatalogCode::new("invalid_runtime_input", "invalid-value"),
        detail,
    ))
}

fn wrong_over_subject() -> crate::analyze::EngineReport {
    crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Declined(
        fsl_replay::ProofRefusalCause::InvalidInput,
        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        CatalogCode::new("invalid_runtime_input", "invalid-value"),
    ))
}

#[implements("FR-896-AC-7", "FR-990-AC-11")]
#[ix_trace_rs::string_edge]
#[implements("FR-896-AC-11")]
fn behavior_report(
    index: fsl_foundation::RequestIndex,
    protocol: &super::recording_input::Protocol<'_>,
    record: fsl_replay::ModelCheckRecord<ProtocolTransition>,
    reported_counterexample: Option<serde_json::Value>,
    max_messages: Option<u64>,
    run_stats: fsl_replay::RunStats,
) -> crate::analyze::EngineReport {
    use fsl_replay::outcome::ProtocolConformanceOutput;
    use fsl_replay::{ConformanceClosureOutput, ConformanceGlobalOutput, TerminalRecord};

    let label = if record.value().incomplete_cause().is_some() {
        "incomplete"
    } else {
        record.label().as_str()
    };
    let closed = label == "proved";
    let refuted = label == "refuted";
    let incomplete = label == "incomplete";
    let verdict = if closed {
        "satisfied"
    } else if refuted {
        "violated"
    } else {
        "pending"
    };
    let cause = refuted.then(|| "counterexample".to_owned());
    let witness = refuted.then_some(serde_json::json!(0));
    let obligations =
        match behavior_obligations(protocol, verdict, cause.clone(), witness.clone(), refuted) {
            Ok(obligations) => obligations,
            Err(refusal) => return crate::analyze::EngineReport::Refused(engine_refusal(&refusal)),
        };
    let counterexample = refuted.then(|| {
        reported_counterexample.unwrap_or_else(|| serde_json::json!({"kind": "deadlock"}))
    });
    let message_bound = record
        .memory_bound()
        .filter(|bound| bound.bound.member == fsl_replay::MemoryBoundMember::MaxMessages)
        .map(|bound| fsl_replay::ConformanceMessageBoundOutput {
            value: bound.bound.value,
            reached: bound.reached
                || record
                    .exploration()
                    .is_some_and(|stats| stats.message_bound_limited > 0),
        })
        .or_else(|| {
            (!protocol.channels.is_empty()).then_some(fsl_replay::ConformanceMessageBoundOutput {
                value: max_messages.unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND),
                reached: matches!(
                    record.value(),
                    fsl_replay::TerminalValue::Incomplete(fsl_replay::IncompleteCause::Stopped { stop })
                        if stop.setting == Some(fsl_replay::ModelCheckLimit::ProtocolMaxMessages.setting())
                ) || record
                    .exploration()
                    .is_some_and(|stats| stats.message_bound_limited > 0),
            })
        });
    let terminal = fsl_replay::model_terminal(
        record,
        index,
        fsl_foundation::BackendId::new(super::manifest::BACKEND_ID),
    )
    .unwrap_or_else(|_| {
        TerminalRecord::failed(
            index,
            fsl_foundation::BackendId::new(super::manifest::BACKEND_ID),
        )
    });
    crate::analyze::EngineReport::GlobalConformance(Box::new(ConformanceReport {
        recording_owner: None,
        shared_recording_output: None,
        terminal,
        output: Some(ProtocolConformanceOutput {
            obligations,
            closure: ConformanceClosureOutput {
                state: if closed {
                    "closed"
                } else if incomplete {
                    "incomplete"
                } else {
                    "open"
                }
                .to_owned(),
                premises: std::iter::once(serde_json::json!({
                    "kind": "execution",
                    "node": protocol
                        .finish
                        .as_ref()
                        .map(|(_, finish)| format!("{}::{finish}", protocol.name))
                        .unwrap_or_else(|| protocol.name.clone())
                }))
                .chain(
                    protocol
                        .controls
                        .controls()
                        .iter()
                        .filter(|control| {
                            matches!(
                                control.kind(),
                                filament_semantic_value::protocol::ProtocolNodeKind::Case
                                    | filament_semantic_value::protocol::ProtocolNodeKind::Branch
                            )
                        })
                        .map(|control| {
                            serde_json::json!({
                                "kind": "branch",
                                "node": format!("{}::{}", protocol.name, control.path().join("::")),
                            })
                        }),
                )
                .collect(),
                producer: "engine".to_owned(),
            },
            global: Some(ConformanceGlobalOutput {
                label: label.to_owned(),
                basis: if closed {
                    "closed-scope"
                } else if refuted {
                    "decisive-counterexample"
                } else if incomplete {
                    "unavailable"
                } else {
                    "unsettled"
                }
                .to_owned(),
                complete: closed,
                cause: if incomplete {
                    Some("limit-reached".to_owned())
                } else if !closed && !refuted {
                    Some("open-history".to_owned())
                } else {
                    None
                },
            }),
            max_messages: message_bound,
            projections: Some(
                protocol
                    .roles
                    .iter()
                    .map(|role| fsl_replay::ConformanceProjectionOutput {
                        role: role.name.clone(),
                        label: label.to_owned(),
                        counterexample: None,
                    })
                    .collect(),
            ),
            instance_recovery: None,
            recording: None,
            replay: refuted.then_some(fsl_replay::ConformanceReplayOutput { reproduced: true }),
            prefixes: None,
        }),
        counterexample,
        stats: Some(run_stats),
    }))
}

fn internal_fault() -> crate::analyze::EngineReport {
    crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Failed(
        filament_semantic_value::catalog::CatalogCode::new(
            "runtime_invariant",
            "established-invariant-broken",
        ),
    ))
}

#[implements("FR-896-AC-7")]
fn conformance_system<'a, M: fsl_eval::simulation::protocol::MemoryModel>(
    model: ModelSystem<'a>,
    subject: &'a ProtocolSubject<'a>,
    memory: M,
    exec: &mut EvalContext<'_>,
) -> Result<ProtocolSystem<'a, M>, ProtocolRefusal> {
    match subject
        .model
        .simulation
        .input
        .protocol_definition(&subject.protocol)
    {
        Some(fsl_eval::simulation::model::ProtocolDefinition::Source(_)) => {
            ProtocolSystem::new(model, subject, memory, exec)
        }
        Some(fsl_eval::simulation::model::ProtocolDefinition::Package(_)) => {
            ProtocolSystem::new_package(model, subject, memory, exec)
        }
        None => Err(ProtocolRefusal::UnknownProtocol {
            protocol: subject.protocol.clone(),
        }),
    }
}

#[implements("FR-896-AC-11", "FR-255-AC-49")]
#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
)]
#[implements("FR-621-AC-37")]
#[implements("FR-1051-AC-43")]
fn every_behavior_result(
    index: fsl_foundation::RequestIndex,
    claim: Option<&filament_semantic_value::provenance::OccurrenceKey>,
    kind: filament_checked::model::capability::Capability,
    protocol: &super::recording_input::Protocol<'_>,
    form: &crate::analyze::TemporalItem,
    subject: fsl_eval::model_subject::ProtocolSubject<'_>,
    _replay_subject: fsl_eval::model_subject::ProtocolSubject<'_>,
    certificate_subject: fsl_eval::model_subject::ProtocolSubject<'_>,
    scan_subject: fsl_eval::model_subject::ProtocolSubject<'_>,
    replay_limits: ReplayLimits,
    search: crate::analyze::ModelCheckSearchOptions,
    configured_limits: fsl_replay::ModelCheckLimits,
    remaining_limits: fsl_replay::ModelCheckLimits,
    accounting: &mut AccountingCapture,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    exec: &mut EvalContext<'_>,
) -> Result<crate::analyze::EngineReport, crate::analyze::AnalyzeRefusal> {
    let cancel = exec.bounds().cancel();
    let wire_simulation = subject.model.simulation.clone();
    let on_each = wire_simulation
        .input
        .evaluator
        .protocol(&subject.protocol)
        .is_some_and(fsl_eval::simulation::protocol::activates_on_each);
    let wire_protocol = subject.protocol.clone();
    let wire_over = subject.over.clone();
    let wire_roles: Vec<_> = subject
        .roles
        .iter()
        .map(|binding| (binding.role.clone(), binding.model.clone()))
        .collect();
    let wire_capacities: Vec<_> = subject
        .capacities
        .iter()
        .map(|binding| (binding.name.clone(), binding.value))
        .collect();
    let item = fsl_replay::ModelCheckItem::DeadlockFreedom;
    let request = crate::model_check::ProtocolCheckRequest {
        fingerprint: search.fingerprint,
        spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
        workers: 1,
        subject,
        temporal_clock_selections: &[],
        item,
        constraint: None,
        max_depth: form.max_depth,
        max_store_buffer: form.max_store_buffer,
        max_messages: form.max_messages,
        ignore_memory_constraints: false,
        max_live_instances: form.max_live_instances,
        limits: remaining_limits,
    };
    let certificate = match crate::model_check::protocol_certificate_request(
        certificate_subject,
        exec,
        &[],
        item,
        form.max_store_buffer,
        form.max_messages,
        form.max_live_instances,
        None,
    ) {
        Ok(Some(certificate)) => certificate,
        Ok(None) => return Ok(internal_fault()),
        Err(stop) => {
            return Ok(crate::analyze::EngineReport::Refused(
                crate::analyze::items::kernel_stop_refusal(stop),
            ));
        }
    };
    crate::analyze::accounting::update(accounting, |record| {
        record.set_limit(
            "max_candidates",
            request
                .subject
                .model
                .simulation
                .limits
                .expansion
                .max_candidates,
        )?;
        record.set_limit(
            "max_states",
            u64::try_from(configured_limits.limits.max_states)
                .map_err(|_| AccountingError::UnsafeCount)?,
        )?;
        record.set_limit(
            "max_transitions",
            u64::try_from(configured_limits.limits.max_transitions)
                .map_err(|_| AccountingError::UnsafeCount)?,
        )?;
        record.set_limit(
            "max_automaton_states",
            configured_limits.max_automaton_states,
        )
    });
    let outcome = match fsl_engine_explicit::model_check::check_protocol_with_accounting(
        request, accounting, exec,
    ) {
        Ok(outcome) => outcome,
        Err(refusal) => {
            return Ok(crate::analyze::EngineReport::Refused(
                crate::analyze::items::protocol_refusal(refusal, exec),
            ))
        }
    };
    let run_stats = outcome.stats();
    let exactly_once = protocol.channels.iter().any(|channel| {
        channel.delivery == filament_semantic_value::protocol::ChannelDelivery::ExactlyOncePremise
    });
    let Some(global_claim) = claim else {
        return Ok(internal_fault());
    };
    let pending_delivery = if exactly_once && pending_delivery::can_scan_after(&outcome) {
        pending_finish_counterexample(
            &scan_subject,
            remaining_limits,
            form.max_messages,
            form.max_live_instances,
            exec,
            search,
            accounting,
        )
    } else {
        Ok(PendingFinish::Absent)
    };
    let outcome = match with_pending_finish(outcome, pending_delivery, exec) {
        Ok(outcome) => report_configured_limit(outcome, configured_limits),
        Err(refusal) => return Ok(crate::analyze::EngineReport::Refused(*refusal)),
    };
    let record = match fsl_replay::settle_global_conformance(
        outcome,
        &fsl_replay::GlobalConformanceRequest {
            subject: &certificate.subject,
            claim: global_claim,
            kind,
            item_kind: form.item_kind,
            limits: &remaining_limits,
            replay_limits,
            max_store_buffer: form.max_store_buffer,
            max_messages: form.max_messages,
            max_live_instances: form.max_live_instances,
        },
        output_owner,
        exec,
    ) {
        Ok(record) => record,
        Err(stop) => {
            return Ok(crate::analyze::EngineReport::Refused(
                crate::analyze::model_settlement_refusal(stop)?,
            ))
        }
    };
    crate::analyze::accounting::update(accounting, |accounting| {
        crate::analyze::settlement::accounting::model_metadata(
            accounting,
            &record,
            crate::analyze::settlement::accounting::exploration_method(record.value()),
            output_owner,
            exec,
        )
    });
    // FR-896-AC-11: the closure check reads neither a requirement nor the
    // exactly-once-premise channel premise, so a proof over a protocol with
    // either is `uncertified`; FR-1052 then settles it by policy.
    let counterexample = match record.counterexample() {
        None => None,
        Some(counterexample) => match fsl_eval::simulation::protocol::over_reference(
            wire_simulation,
            &wire_protocol,
            &wire_over,
            exec,
        ) {
            Err(fsl_eval::simulation::protocol::ProtocolRefusal::Stopped(record)) => {
                return Ok(crate::analyze::EngineReport::Refused(
                    crate::analyze::Refusal::Incomplete(crate::analyze::stop_cause(&record)),
                ))
            }
            Err(stop) => {
                return Ok(crate::analyze::EngineReport::Refused(
                    crate::analyze::items::native_construction(stop.into()),
                ))
            }
            Ok(None) => None,
            Ok(Some(over)) => {
                let subject = fsl_replay::outcome::ProtocolWire {
                    protocol: wire_protocol,
                    over,
                    roles: wire_roles,
                    capacities: wire_capacities,
                    // FSpec FR-433: the instance budget the run used.
                    max_live_instances: on_each
                        .then(|| live_instance_bound(form.max_live_instances)),
                };
                match fsl_replay::protocol_temporal_wire(counterexample, &subject, None) {
                    Ok(wire) => Some(wire),
                    // A value bound reached while spelling the counterexample
                    // is part of this item's bounded execution. Keep the Stop
                    // instead of treating it as an absent wire value.
                    Err(fsl_replay::CounterexampleWireError::Stopped(stop)) => {
                        return Ok(crate::analyze::EngineReport::Refused(
                            crate::analyze::items::kernel_stop_refusal(stop),
                        ));
                    }
                    Err(_) => None,
                }
            }
        },
    };
    Ok(behavior_report(
        index,
        protocol,
        record,
        counterexample,
        form.max_messages,
        run_stats,
    ))
}

/// A global-conformance counterexample that can be replayed from a checked subject.
#[derive(Debug, Eq, PartialEq)]
pub enum ConformanceCounterexample {
    /// A protocol-system counterexample over every behaviour.
    Protocol(Box<TemporalCounterexample<ProtocolTransition>>),
    /// The recording bytes and index of the first violating observation.
    Recording {
        /// The FSpec FR-737 recording document bytes.
        recording: Vec<u8>,
        /// Actual compact observation-array position, absent only for eligible closed absence.
        trace_position: Option<usize>,
        /// Actual checked deciding target; raw replay compares it with its own checked owner.
        deciding_node: filament_exact::NodeKey,
    },
}

/// The result of replaying a global-conformance counterexample.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConformanceReplay {
    /// Replay reproduced the refutation.
    Reproduced,
    /// Replay was valid but did not preserve the claimed refutation.
    ReplayParity {
        /// What differed between the result and replay.
        detail: String,
    },
}

/// Why a global-conformance counterexample could not be replayed.
#[derive(Clone, Debug)]
pub struct ConformanceReplayRefusal {
    code: CatalogCode,
    cause: String,
    position: Option<usize>,
    detail: String,
    bound: Option<Box<fsl_replay::BoundExceeded>>,
    recording: Option<super::recording::RecordingRefusal>,
    checker: Option<std::sync::Arc<fsl_replay::ReplayRefusal>>,
}

impl std::fmt::Display for ConformanceReplayRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {}: {}", self.code, self.cause, self.detail)
    }
}

impl std::error::Error for ConformanceReplayRefusal {
    #[implements("FR-991-AC-5")]
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        if let Some(original) = &self.recording {
            Some(original)
        } else {
            self.checker
                .as_deref()
                .map(|original| original as &(dyn std::error::Error + 'static))
        }
    }
}

impl PartialEq for ConformanceReplayRefusal {
    fn eq(&self, other: &Self) -> bool {
        self.code == other.code
            && self.cause == other.cause
            && self.position == other.position
            && self.detail == other.detail
            && self.bound == other.bound
            && self.recording == other.recording
    }
}
impl Eq for ConformanceReplayRefusal {}

/// Borrow the original checker limit for the existing public diagnostic view.
#[implements("FR-991-AC-5")]
fn global_replay_limit(
    refusal: &fsl_replay::ReplayRefusal,
) -> Option<&fsl_foundation::diagnostic::LimitExceeded> {
    match refusal {
        fsl_replay::ReplayRefusal::Recompile { refusal, .. } => refusal.limit(),
        fsl_replay::ReplayRefusal::ModelTrace(trace) => match trace.as_ref() {
            fsl_replay::ModelTraceRefusal::Identity(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(limit),
            )
            | fsl_replay::ModelTraceRefusal::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(limit),
            ) => Some(limit),
            _ => None,
        },
        _ => None,
    }
}

impl ConformanceReplayRefusal {
    #[implements("FR-991-AC-3", "FR-991-AC-5")]
    #[cfg(any(test, feature = "test-support"))]
    fn checker(refusal: fsl_replay::ReplayRefusal) -> Self {
        use fsl_replay::{ModelTraceRefusal, ReplayRefusal};
        use fsl_semantics::model::observation::AdmissionFailure;
        let code = match global_replay_limit(&refusal) {
            Some(limit) => limit.catalog_code(),
            None => match &refusal {
                ReplayRefusal::NativeProtocolKey(original) => {
                    super::recording::RecordingRefusal::native_prefix_code(original)
                }
                ReplayRefusal::NativeExpansion(stop) => match stop {
                    fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                        let (code, cause) =
                            fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record);
                        CatalogCode::new(code.as_str(), cause)
                    }
                    fsl_eval::simulation::ExpansionFailure::Allocation { .. } => {
                        fsl_foundation::diagnostic::ALLOCATION_FAILED
                    }
                    fsl_eval::simulation::ExpansionFailure::Fault(_)
                    | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => {
                        stop.catalog_code()
                    }
                },
                ReplayRefusal::ModelTrace(trace) => {
                    CatalogCode::new(trace.code().as_str(), trace.cause())
                }
                ReplayRefusal::Admission(
                    AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
                ) => record.catalog,
                ReplayRefusal::ValueMaterialization(filament_exact::Stop::Cancelled { .. }) => {
                    CatalogCode::new("cancelled", "caller-cancelled")
                }
                ReplayRefusal::Request(fsl_replay::ReplayRequestRefusal::BoundExceeded(bound)) => {
                    bound.catalog_code()
                }
                ReplayRefusal::Request(fsl_replay::ReplayRequestRefusal::AdmissionMismatch) => {
                    CatalogCode::new("invalid_runtime_input", "invalid-value")
                }
                ReplayRefusal::Fault(fault) => fault.catalog_code(),
                _ => CatalogCode::new("runtime_invariant", "established-invariant-broken"),
            },
        };
        let position = match &refusal {
            ReplayRefusal::ModelTrace(trace) => match trace.as_ref() {
                ModelTraceRefusal::ProtocolNotEnabled { step, .. }
                | ModelTraceRefusal::PostState { step, .. }
                | ModelTraceRefusal::SendRecord { step, .. }
                | ModelTraceRefusal::SendRecordShape { step } => Some(*step),
                ModelTraceRefusal::UntimedDelay { step } => *step,
                _ => None,
            },
            _ => None,
        };
        Self {
            code,
            cause: code.cause().to_owned(),
            position,
            detail: refusal.to_string(),
            bound: None,
            recording: None,
            checker: Some(std::sync::Arc::new(refusal)),
        }
    }

    #[cfg(any(test, feature = "test-support"))]
    fn checker_observation(_result: fsl_replay::ModelTraceReplayResult) -> Self {
        let mut refusal = Self::invalid(
            "global checker returned no decisive replay observation",
            None,
        );
        refusal.code = CatalogCode::new("runtime_invariant", "established-invariant-broken");
        refusal.cause = refusal.code.cause().to_owned();
        refusal
    }

    #[cfg(any(test, feature = "test-support"))]
    fn invalid(detail: impl Into<String>, position: Option<usize>) -> Self {
        Self {
            code: CatalogCode::new("invalid_runtime_input", "invalid-value"),
            cause: "invalid-value".to_owned(),
            position,
            detail: detail.into(),
            bound: None,
            recording: None,
            checker: None,
        }
    }

    #[implements("FR-255-AC-4")]
    #[cfg(any(test, feature = "test-support"))]
    fn limit(bound: fsl_replay::BoundExceeded) -> Self {
        let code = bound.catalog_code();
        Self {
            code,
            cause: code.cause().to_owned(),
            position: None,
            detail: bound.to_string(),
            bound: Some(Box::new(bound)),
            recording: None,
            checker: None,
        }
    }

    #[implements("FR-531-AC-30")]
    #[cfg(any(test, feature = "test-support"))]
    fn recording(refusal: super::recording::RecordingRefusal) -> Self {
        let native = refusal.native_join();
        let code = native
            .and_then(|failure| failure.limit())
            .map_or_else(|| refusal.code(), CatalogCoded::catalog_code);
        let cause = if native.is_some() || refusal.is_unavailable() {
            code.cause().to_owned()
        } else {
            refusal.cause().to_owned()
        };
        let detail = native.map_or_else(|| refusal.to_string(), ToString::to_string);
        Self {
            code,
            cause,
            position: refusal.position(),
            detail,
            bound: None,
            recording: Some(refusal),
            checker: None,
        }
    }

    /// The unchanged native denial, including its first unpaid charge and locus.
    #[implements("FR-531-AC-30")]
    pub fn native_join(&self) -> Option<&fsl_package_base::NativeJoinFailure> {
        self.recording
            .as_ref()
            .and_then(super::recording::RecordingRefusal::native_join)
    }

    /// The FSpec catalog code for the refusal.
    pub fn code(&self) -> CatalogCode {
        self.code
    }

    /// The FSpec catalog cause.
    pub fn cause(&self) -> &str {
        &self.cause
    }

    /// The transition or observation index named by the refusal, if any.
    pub fn position(&self) -> Option<usize> {
        self.position
    }
}

impl CatalogCoded for ConformanceReplayRefusal {
    #[implements("FR-531-AC-30")]
    fn catalog_code(&self) -> CatalogCode {
        self.code
    }

    #[implements("FR-531-AC-30")]
    #[implements("FR-991-AC-5")]
    fn catalog_fields(&self) -> Option<std::collections::BTreeMap<&'static str, String>> {
        if let Some(refusal) = self.checker.as_deref() {
            if let Some(limit) = global_replay_limit(refusal) {
                return limit.catalog_fields();
            }
            match refusal {
                fsl_replay::ReplayRefusal::NativeProtocolKey(original) => {
                    if let fsl_replay::NativeProtocolPrefixRefusal::Key(
                        fsl_eval::simulation::model::ModelKeyError::Encoding(
                            fsl_foundation::diagnostic::EncodingRefusal::Limit(limit),
                        ),
                    ) = original.as_ref()
                    {
                        return limit.catalog_fields();
                    }
                }
                fsl_replay::ReplayRefusal::Admission(
                    fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                    | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record),
                ) => return Some(record.fields.clone().into_iter().collect()),
                fsl_replay::ReplayRefusal::Request(
                    fsl_replay::ReplayRequestRefusal::BoundExceeded(bound),
                ) => return bound.catalog_fields(),
                fsl_replay::ReplayRefusal::ValueMaterialization(
                    filament_exact::Stop::Cancelled { cause: source },
                ) => {
                    return Some(std::collections::BTreeMap::from([(
                        "source",
                        match source {
                            filament_exact::CancelCause::Requested => "requested",
                            filament_exact::CancelCause::Deadline => "deadline",
                        }
                        .to_owned(),
                    )]))
                }
                fsl_replay::ReplayRefusal::ValueMaterialization(stop) => {
                    let (code, cause) =
                        fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
                    return Some(std::collections::BTreeMap::from([
                        ("code", code.as_str().to_owned()),
                        ("cause", cause.to_owned()),
                    ]));
                }
                _ => {}
            }
        }
        self.native_join()
            .and_then(|failure| failure.limit())
            .and_then(CatalogCoded::catalog_fields)
    }
}

/// Replay `counterexample` from the already-built protocol subject.
///
/// The replay reads no source text and does not recompile the subject.
/// `max_live_instances` is the instance budget the run that found the
/// counterexample used; `None` for the published default.
///
/// # Errors
///
/// [`ConformanceReplayRefusal`] when the counterexample is malformed or the
/// subject cannot build its protocol system.
#[ix_trace_rs::string_edge]
#[implements("FR-255-AC-49")]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[cfg(any(test, feature = "test-support"))]
#[implements("FR-991-AC-1", "FR-991-AC-5")]
pub fn replay_counterexample(
    selection: ConformanceReplaySelection<'_, '_, '_, '_>,
    counterexample: &ConformanceCounterexample,
    ctx: &mut EvalContext<'_>,
) -> Result<ConformanceReplay, ConformanceReplayRefusal> {
    match (selection, counterexample) {
        (
            ConformanceReplaySelection::Protocol(request),
            ConformanceCounterexample::Protocol(payload),
        ) => {
            let result = fsl_replay::replay_global_conformance(request, payload, ctx)
                .map_err(ConformanceReplayRefusal::checker)?;
            match result.settlement() {
                fsl_replay::ModelTraceObservation::Reproduced { .. } => {
                    Ok(ConformanceReplay::Reproduced)
                }
                fsl_replay::ModelTraceObservation::Inconclusive(cause) => {
                    Ok(ConformanceReplay::ReplayParity {
                        detail: format!("{cause:?}"),
                    })
                }
                _ => Err(ConformanceReplayRefusal::checker_observation(result)),
            }
        }
        (
            ConformanceReplaySelection::Recording {
                subject,
                limits,
                exec,
                selected_execution_instance,
                selected_workflow_bindings,
            },
            ConformanceCounterexample::Recording { .. },
        ) => {
            let input = &subject.model.simulation.input;
            if input.source_package().is_none() && input.reference_budget().is_none() {
                return Err(ConformanceReplayRefusal::recording(
                    super::recording::RecordingRefusal::unavailable(
                        "the original package invocation has no native accounting authority",
                    ),
                ));
            }
            replay_counterexample_in(
                subject,
                counterexample,
                limits,
                exec,
                &mut |_| {},
                (selected_execution_instance, selected_workflow_bindings),
            )
        }
        _ => Err(ConformanceReplayRefusal::invalid(
            "selection does not name the counterexample evidence form",
            None,
        )),
    }
}

/// Native selection data for the two global-conformance evidence sources.
#[cfg(any(test, feature = "test-support"))]
pub enum ConformanceReplaySelection<'a, 'p, 'r, 'c> {
    /// Actual global claim and original checker resources; requires no source text.
    Protocol(&'a fsl_replay::GlobalConformanceRequest<'p, 'r>),
    /// Existing native recording subject and original invocation selections.
    Recording {
        /// Original recording subject and native reference ledger.
        subject: &'a ProtocolSubject<'p>,
        /// Original replay byte ceiling.
        limits: ReplayLimits,
        /// The route the replay runs under; its bounds carry the cancellation.
        exec: &'a mut EvalContext<'c>,
        /// Original execution instance, when selected.
        selected_execution_instance: Option<&'a fsl_foundation::WorkflowInstanceKey>,
        /// Original workflow observation selection, when supplied.
        selected_workflow_bindings:
            Option<&'a super::recording_workflow_bindings::RecordingWorkflowBindings>,
    },
}

#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[implements("FR-991-AC-4")]
#[cfg(any(test, feature = "test-support"))]
fn replay_counterexample_in(
    subject: &ProtocolSubject<'_>,
    counterexample: &ConformanceCounterexample,
    limits: ReplayLimits,
    exec: &mut EvalContext<'_>,
    capture: &mut dyn FnMut(bool),
    (selected_execution_instance, selected_workflow_bindings): SelectedWorkflowRefs<'_>,
) -> Result<ConformanceReplay, ConformanceReplayRefusal> {
    match counterexample {
        ConformanceCounterexample::Protocol(_) => Err(ConformanceReplayRefusal::invalid(
            "recording replay requires recording evidence",
            None,
        )),
        ConformanceCounterexample::Recording {
            recording,
            trace_position,
            deciding_node,
        } => {
            replay_byte_limit(recording.len(), limits, capture)
                .map_err(ConformanceReplayRefusal::limit)?;
            let input = &subject.model.simulation.input;
            let compensation_limits =
                crate::analyze::request::RecordingCompensationLimits::default();
            let (assessment, same_deciding_node) =
                super::recording::assess_selected_recording_against_decision(
                    input,
                    &subject.protocol,
                    recording,
                    RecordingSelection {
                        monitor_requirement: super::recording::monitor_requirement,
                        population: None,
                        capacities: &subject.capacities,
                        compensation_limits: &compensation_limits,
                        execution_instance: selected_execution_instance,
                        workflow_bindings: selected_workflow_bindings,
                    },
                    deciding_node,
                    exec,
                )
                .map_err(ConformanceReplayRefusal::recording)?;
            let eligible_absence = assessment.absence_is_eligible();
            if assessment.global().label == "refuted"
                && assessment.trace_position() == *trace_position
                && same_deciding_node
                && (trace_position.is_some() || eligible_absence)
            {
                Ok(ConformanceReplay::Reproduced)
            } else {
                Ok(ConformanceReplay::ReplayParity {
                    detail: replay_parity_detail(
                        &assessment.global().label,
                        assessment.trace_position(),
                        *trace_position,
                    ),
                })
            }
        }
    }
}

#[cfg(any(test, feature = "test-support"))]
fn replay_parity_detail(
    assessment: &str,
    assessment_position: Option<usize>,
    expected_position: Option<usize>,
) -> String {
    let position = |value: Option<usize>| {
        value.map_or_else(
            || "no trace position".to_owned(),
            |position| format!("trace position {position}"),
        )
    };
    format!(
        "recording assessment was {assessment} at {}, expected refuted at {} with the same checked target",
        position(assessment_position),
        position(expected_position)
    )
}

#[implements("FR-621-AC-37")]
fn replay_byte_limit(
    bytes: usize,
    limits: ReplayLimits,
    capture: &mut dyn FnMut(bool),
) -> Result<(), fsl_replay::BoundExceeded> {
    capture(false);
    fsl_replay::BoundExceeded::check(bytes, limits).inspect_err(|_| capture(true))
}

#[implements("FR-990-AC-12", "FR-990-AC-14")]
fn behavior_obligations(
    protocol: &super::recording_input::Protocol<'_>,
    verdict: &str,
    cause: Option<String>,
    witness: Option<serde_json::Value>,
    refuted: bool,
) -> Result<Vec<fsl_replay::ConformanceObligationOutput>, super::recording::RecordingRefusal> {
    use super::obligation_order::{Occurrence, PublicationKey, Subject};
    use filament_semantic_value::protocol::ProtocolNodeKind;
    use fsl_replay::ConformanceObligationOutput;

    let output = |obligation, basis: &str, row_verdict: &str, row_cause, row_witness| {
        ConformanceObligationOutput {
            obligation,
            verdict: row_verdict.to_owned(),
            cause: row_cause,
            basis: basis.to_owned(),
            witness: row_witness,
            attempt_outcomes: None,
            violations: Vec::new(),
            awaiting: Vec::new(),
        }
    };
    let mut rows = Vec::new();
    for edge in &protocol.edges {
        rows.push((super::recording::edge_publication_key(protocol, edge, Occurrence::Static)?,
            output(serde_json::json!({"kind":"causal-order", "from":fsl_foundation::identity_text::node_for_message(&protocol.order_keys.subject(edge.from().node())?.anchor), "to":fsl_foundation::identity_text::node_for_message(&protocol.order_keys.subject(edge.to().node())?.anchor)}), "by-construction", verdict, cause.clone(), witness.clone())));
    }
    for control in protocol.controls.controls() {
        let class = match control.kind() {
            ProtocolNodeKind::Send
            | ProtocolNodeKind::Receive
            | ProtocolNodeKind::Attempt
            | ProtocolNodeKind::Effect
            | ProtocolNodeKind::Event => Some((true, "enabledness", "by-construction")),
            ProtocolNodeKind::Choice
            | ProtocolNodeKind::Parallel
            | ProtocolNodeKind::Repeat
            | ProtocolNodeKind::Await
            | ProtocolNodeKind::Check => Some((false, "control", "explored")),
            _ => None,
        };
        if let Some((enabledness, kind, basis)) = class {
            let node = protocol.order_keys.subject(control.node())?;
            let subject = if enabledness {
                Subject::Enabledness(node)
            } else {
                Subject::Control(node)
            };
            rows.push((PublicationKey::new(subject, Occurrence::Static), output(
                serde_json::json!({"kind":kind,"node":format!("{}::{}",protocol.name,control.path().join("::"))}),
                basis, verdict, cause.clone(), witness.clone())));
        }
    }
    for (index, channel) in protocol.channels.iter().enumerate() {
        rows.push((
            PublicationKey::new(
                Subject::Channel(protocol.order_keys.channel(index)?),
                Occurrence::Static,
            ),
            output(
                serde_json::json!({"kind":"channel-premise","channel":channel.name}),
                "by-construction",
                "satisfied",
                None,
                None,
            ),
        ));
    }
    for awaited in &protocol.awaits {
        let node = protocol.order_keys.subject(awaited.node())?;
        let declaring = node.anchor.clone();
        let written = fsl_foundation::identity_text::node_for_message(&declaring);
        rows.push((PublicationKey::new(Subject::Window { node, declaring }, Occurrence::Static),
            output(serde_json::json!({"kind":"window","node":written,"clock":awaited.clock()}), "explored", verdict, cause.clone(), witness.clone())));
    }
    for (index, compensation) in protocol.obligations.compensations.iter().enumerate() {
        rows.push((
            PublicationKey::new(
                Subject::Compensation {
                    effect: protocol.order_keys.subject(compensation.effect())?,
                    template: protocol.order_keys.compensation(index)?,
                },
                Occurrence::Static,
            ),
            output(
                serde_json::json!({"kind":"compensation","template":compensation.name(&protocol.obligations)?}),
                "explored",
                verdict,
                cause.clone(),
                witness.clone(),
            ),
        ));
    }
    // The closure check never evaluates a temporal requirement (FR-896-AC-11).
    for (index, requirement) in protocol.requirements.iter().enumerate() {
        rows.push((
            PublicationKey::new(
                Subject::Requirement(protocol.order_keys.requirement(index)?),
                Occurrence::Static,
            ),
            output(
                serde_json::json!({"kind":"requirement","temporal":requirement.temporal()}),
                "explored",
                if refuted { "violated" } else { "pending" },
                cause.clone(),
                witness.clone(),
            ),
        ));
    }
    for (index, role) in protocol.roles.iter().enumerate() {
        rows.push((
            PublicationKey::new(
                Subject::ClosureFact(protocol.order_keys.role(index)?),
                Occurrence::Static,
            ),
            output(
                serde_json::json!({"kind":"protocol-instance","role":role.name}),
                "explored",
                verdict,
                cause.clone(),
                witness.clone(),
            ),
        ));
    }
    rows.push((
        PublicationKey::new(Subject::Closure, Occurrence::Static),
        output(
            serde_json::json!({"kind":"closure","node":protocol.name}),
            "explored",
            verdict,
            cause,
            witness,
        ),
    ));
    rows.sort_by(|(left, _), (right, _)| left.compare(None, None, right, None, None));
    Ok(rows.into_iter().map(|(_, row)| row).collect())
}

/// Convert a recording assessment to the shared FR-990 item representation.
#[implements("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-12")]
pub(crate) fn recording_output(
    assessment: super::recording::RecordingAssessment,
    recording_identity: &fsl_semantics::model::observation::DocumentRef,
) -> ProtocolConformanceOutput {
    project_recording_output(
        assessment.obligations(),
        assessment.closure(),
        recording_identity,
        recording_output_plain,
        recording_output_plain,
        recording_output_plain,
        recording_output_plain,
        &mut Unfunded,
    )
    .expect("the original plain recording projection serializes")
    .into_ordinary()
}

/// The wire results of a recording's obligations.
#[implements("FR-990-AC-7")]
#[implements("FR-990-AC-12", "FR-990-AC-13", "FR-990-AC-14")]
#[implements("FR-990-AC-15")]
#[implements("FSpec-FR-059-AC-8")]
#[implements("FR-990-AC-16")]
fn obligation_outputs(
    obligations: &[super::recording::RecordingObligation],
) -> Vec<fsl_replay::ConformanceObligationOutput> {
    project_recording_obligations(
        obligations,
        recording_output_plain,
        recording_output_plain,
        recording_output_plain,
        &mut Unfunded,
    )
    .expect("the original plain recording rows serialize")
}

fn recording_output_plain<T: serde::Serialize + ?Sized>(
    value: &T,
) -> Result<serde_json::Value, super::recording::RecordingRefusal> {
    serde_json::to_value(value).map_err(|_| {
        super::recording::RecordingRefusal::fault(
            "recording-output-plain",
            "the original plain recording shape serializes",
        )
    })
}

fn recording_output_native(
    error: fsl_replay::NativeProtocolPrefixRefusal,
) -> super::recording::RecordingRefusal {
    super::recording::RecordingRefusal::native_prefix_failure(error)
}

/// What a recording publication asks of its route before it allocates: the
/// route's stop before each unit of work, and a lease of the bytes it keeps.
pub(super) trait PublicationFunds {
    /// Observe the route's stop before the next unit of work.
    ///
    /// # Errors
    /// The route's stop, carried.
    fn poll(&mut self) -> Result<(), super::recording::RecordingRefusal>;
    /// Lease `bytes` more before they are allocated.
    ///
    /// # Errors
    /// The storage owner's stop, carried.
    fn reserve(&mut self, bytes: usize) -> Result<(), super::recording::RecordingRefusal>;
}

/// The plain projection of an assessment that has no native owner: it
/// observes no route and leases nothing.
struct Unfunded;

impl PublicationFunds for Unfunded {
    fn poll(&mut self) -> Result<(), super::recording::RecordingRefusal> {
        Ok(())
    }

    fn reserve(&mut self, _bytes: usize) -> Result<(), super::recording::RecordingRefusal> {
        Ok(())
    }
}

/// Publication funds leased from the original native owner of one recording.
/// The single lease grows with each reservation and is held by whoever keeps
/// the published bytes.
pub(super) struct NativeFunds<'s, 'm, M: fsl_eval::simulation::protocol::MemoryModel> {
    system: &'s ProtocolSystem<'m, M>,
    original: &'s fsl_eval::simulation::model::ReferenceBudget,
    bounds: &'s filament_exact::Bounds,
    locus: filament_contract_model::NativeJoinLocus,
    held: Option<filament_exact::StorageLease>,
}

impl<'s, 'm, M: fsl_eval::simulation::protocol::MemoryModel> NativeFunds<'s, 'm, M> {
    pub(super) fn new(
        system: &'s ProtocolSystem<'m, M>,
        original: &'s fsl_eval::simulation::model::ReferenceBudget,
        bounds: &'s filament_exact::Bounds,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Self {
        Self {
            system,
            original,
            bounds,
            locus,
            held: None,
        }
    }

    /// The lease of every byte these funds reserved.
    pub(super) fn into_lease(self) -> Option<filament_exact::StorageLease> {
        self.held
    }
}

impl<M: fsl_eval::simulation::protocol::MemoryModel> PublicationFunds for NativeFunds<'_, '_, M> {
    fn poll(&mut self) -> Result<(), super::recording::RecordingRefusal> {
        fsl_replay::protocol_analysis::admit_native_protocol_work(
            self.system,
            self.original,
            self.bounds,
            self.locus,
        )
        .map_err(recording_output_native)
    }

    fn reserve(&mut self, bytes: usize) -> Result<(), super::recording::RecordingRefusal> {
        self.poll()?;
        let stopped = |stop| {
            recording_output_native(fsl_replay::NativeProtocolPrefixRefusal::Stopped {
                stop,
                locus: Some(self.locus),
            })
        };
        let unrepresentable = || {
            stopped(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                },
            ))
        };
        match self.held.as_mut() {
            Some(lease) => {
                let more = u64::try_from(bytes).map_err(|_| unrepresentable())?;
                let total = lease
                    .bytes()
                    .checked_add(more)
                    .ok_or_else(unrepresentable)?;
                lease.resize(total).map_err(stopped)
            }
            None => {
                self.held = Some(
                    fsl_replay::protocol_analysis::reserve_native_protocol_storage(
                        self.system,
                        self.original,
                        self.bounds,
                        bytes,
                        self.locus,
                    )
                    .map_err(recording_output_native)?,
                );
                Ok(())
            }
        }
    }
}

/// Fund the existing raw recording publication before native prefix work can deny.
#[implements("FR-621-AC-42", "FSpec-FR-737-AC-10", "FSpec-FR-737-AC-12")]
pub(crate) fn recording_output_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    assessment: &super::recording::RecordingAssessment,
    recording_identity: &fsl_semantics::model::observation::DocumentRef,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    exec: &fsl_eval::context::EvalContext<'_>,
    funds: &mut dyn PublicationFunds,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<std::sync::Arc<RecordingConformanceOutput>, super::recording::RecordingRefusal> {
    funds.reserve(
        std::mem::size_of::<RecordingConformanceOutput>() + 2 * std::mem::size_of::<usize>(),
    )?;
    let output = project_recording_output(
        assessment.obligations(),
        assessment.closure(),
        recording_identity,
        |value| {
            fsl_replay::project_native_protocol_output(system, original, exec, value, locus)
                .map_err(recording_output_native)
        },
        |value| {
            fsl_replay::project_native_protocol_output(system, original, exec, value, locus)
                .map_err(recording_output_native)
        },
        |value| {
            fsl_replay::project_native_protocol_output(system, original, exec, value, locus)
                .map_err(recording_output_native)
        },
        |value| {
            fsl_replay::project_native_protocol_output(system, original, exec, value, locus)
                .map_err(recording_output_native)
        },
        funds,
    )?;
    Ok(std::sync::Arc::new(output))
}

#[allow(
    clippy::too_many_arguments,
    reason = "The original publication owner receives four exact closed encoders and original storage admission directly."
)]
#[implements("FR-621-AC-42")]
fn project_recording_output(
    observations: &[super::recording::RecordingObligation],
    closure: &super::recording::RecordingClosure,
    recording_identity: &fsl_semantics::model::observation::DocumentRef,
    identity: impl FnMut(
        &super::recording::RecordingObligationId,
    ) -> Result<serde_json::Value, super::recording::RecordingRefusal>,
    witness: impl FnMut(&[usize]) -> Result<serde_json::Value, super::recording::RecordingRefusal>,
    cause: impl FnMut(
        &super::recording::RecordingCause,
    ) -> Result<serde_json::Value, super::recording::RecordingRefusal>,
    mut premise: impl FnMut(
        &super::recording::RecordingPremise,
    ) -> Result<serde_json::Value, super::recording::RecordingRefusal>,
    admit: &mut dyn PublicationFunds,
) -> Result<RecordingConformanceOutput, super::recording::RecordingRefusal> {
    let obligations = project_recording_obligations(observations, identity, witness, cause, admit)?;
    let mut premises = recording_output_vec(closure.premises.len(), admit)?;
    for original in &closure.premises {
        premises.push(premise(original)?);
    }
    Ok(RecordingConformanceOutput {
        obligations,
        closure: fsl_replay::ConformanceClosureOutput {
            state: recording_output_text(&closure.state, admit)?,
            premises,
            producer: recording_output_text(closure.producer, admit)?,
        },
        global: None,
        instance_recovery: None,
        max_messages: None,
        projections: None,
        recording: Some(fsl_replay::ConformanceRecordingIdentity {
            authority: recording_output_text(&recording_identity.authority, admit)?,
            identity: recording_output_text(&recording_identity.identity, admit)?,
        }),
        replay: None,
        prefixes: None,
    })
}

/// Project original raw rows through their one publication owner.
#[allow(
    clippy::too_many_arguments,
    reason = "The existing row writer receives four closed typed encoders and original allocation admission directly."
)]
#[implements("FR-621-AC-42", "FR-990-AC-16", "FR-990-AC-17")]
fn project_recording_obligations(
    obligations: &[super::recording::RecordingObligation],
    mut identity: impl FnMut(
        &super::recording::RecordingObligationId,
    ) -> Result<serde_json::Value, super::recording::RecordingRefusal>,
    mut witness: impl FnMut(&[usize]) -> Result<serde_json::Value, super::recording::RecordingRefusal>,
    mut cause: impl FnMut(
        &super::recording::RecordingCause,
    ) -> Result<serde_json::Value, super::recording::RecordingRefusal>,
    admit: &mut dyn PublicationFunds,
) -> Result<Vec<fsl_replay::ConformanceObligationOutput>, super::recording::RecordingRefusal> {
    let mut rows = recording_output_vec(obligations.len(), admit)?;
    for obligation in obligations {
        let mut id = identity(&obligation.obligation)?;
        let renamed = match obligation.obligation.kind.as_str() {
            "causal-edge" => Some("causal-order"),
            "join" => Some("control"),
            _ => None,
        };
        if let Some(kind) = renamed {
            let Some(member) = id.as_object_mut().and_then(|id| id.get_mut("kind")) else {
                return Err(super::recording::RecordingRefusal::fault(
                    "recording-output-identity",
                    "the original closed obligation ID contains kind",
                ));
            };
            *member = serde_json::Value::String(recording_output_text(kind, admit)?);
        }
        let witness = obligation.witness_output().map(&mut witness).transpose()?;
        let cause = obligation
            .cause
            .as_ref()
            .map(&mut cause)
            .transpose()?
            .map(|value| match value {
                serde_json::Value::String(value) => Ok(value),
                _ => Err(super::recording::RecordingRefusal::fault(
                    "recording-output-cause",
                    "the original closed cause enum serializes as text",
                )),
            })
            .transpose()?;
        let attempt_outcomes = obligation
            .attempt_outcomes
            .as_ref()
            .map(|attempts| {
                let mut output = recording_output_vec(attempts.len(), admit)?;
                for attempt in attempts {
                    if !fsl_replay::ConformanceAttemptOutcomeOutput::is_valid_outcome(
                        &attempt.outcome,
                    ) {
                        return Err(super::recording::RecordingRefusal::fault(
                            "recording-output-attempt",
                            "original assessment contains an unknown attempt outcome",
                        ));
                    }
                    output.push(fsl_replay::ConformanceAttemptOutcomeOutput {
                        observation: attempt.observation,
                        outcome: recording_output_text(&attempt.outcome, admit)?,
                    });
                }
                Ok(output)
            })
            .transpose()?;
        let mut strings = |values: &[String]| {
            let mut output = recording_output_vec(values.len(), admit)?;
            for value in values {
                output.push(recording_output_text(value, admit)?);
            }
            Ok(output)
        };
        let violations = strings(&obligation.violations)?;
        let awaiting = strings(&obligation.awaiting)?;
        rows.push(fsl_replay::ConformanceObligationOutput {
            obligation: id,
            verdict: recording_output_text(
                match obligation.verdict {
                    super::recording::RecordingVerdict::Satisfied => "satisfied",
                    super::recording::RecordingVerdict::Violated => "violated",
                    super::recording::RecordingVerdict::Pending => "pending",
                },
                admit,
            )?,
            cause,
            basis: recording_output_text("observed", admit)?,
            witness,
            attempt_outcomes,
            violations,
            awaiting,
        });
    }
    Ok(rows)
}

#[implements("FR-621-AC-42")]
fn recording_output_text(
    value: &str,
    funds: &mut dyn PublicationFunds,
) -> Result<String, super::recording::RecordingRefusal> {
    funds.reserve(value.len())?;
    let mut output = String::new();
    output
        .try_reserve_exact(value.len())
        .map_err(|_| recording_output_allocation(value.len()))?;
    output.push_str(value);
    Ok(output)
}

#[implements("FR-621-AC-42")]
fn recording_output_vec<T>(
    count: usize,
    funds: &mut dyn PublicationFunds,
) -> Result<Vec<T>, super::recording::RecordingRefusal> {
    let bytes = count.checked_mul(std::mem::size_of::<T>()).ok_or_else(|| {
        recording_output_native(fsl_replay::NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
        ))
    })?;
    funds.reserve(bytes)?;
    let mut output = Vec::new();
    output
        .try_reserve_exact(count)
        .map_err(|_| recording_output_allocation(bytes))?;
    Ok(output)
}

fn recording_output_allocation(requested: usize) -> super::recording::RecordingRefusal {
    recording_output_native(fsl_replay::NativeProtocolPrefixRefusal::Key(
        fsl_eval::simulation::model::ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        ),
    ))
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    #[trace("FR-990-AC-1")]
    #[test]
    fn replay_parity_detail_uses_words_for_trace_positions() {
        let detail = super::replay_parity_detail("satisfied", Some(7), Some(8));
        assert!(detail.contains("satisfied at trace position 7"), "{detail}");
        assert!(detail.contains("refuted at trace position 8"), "{detail}");
        assert!(!detail.contains('{') && !detail.contains('}'), "{detail}");
        assert!(!detail.contains("Some("), "{detail}");
    }

    #[trace("FR-991-AC-5")]
    #[test]
    fn refusal_display_uses_catalog_text_without_debug_syntax() {
        let refusal = super::ConformanceReplayRefusal::invalid("replay was inconclusive", Some(7));
        let message = refusal.to_string();

        assert!(message.contains("invalid_runtime_input"), "{message}");
        assert!(message.contains("invalid-value"), "{message}");
        assert!(message.contains("replay was inconclusive"), "{message}");
        assert!(
            !message.contains('{') && !message.contains('}'),
            "{message}"
        );
        assert!(!message.contains("CatalogCode"), "{message}");
    }

    use super::*;

    #[trace("FR-621-AC-37")]
    #[test]
    fn replay_accounting_captures_the_invoked_bound_and_actual_stop() {
        let index = fsl_foundation::RequestIndex::new(7);
        let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
        assert!(
            serde_json::to_value(accounting.as_ref().expect("item accounting"))
                .expect("canonical accounting")
                .get("limits")
                .is_none()
        );
        let limits = ReplayLimits::default().with_input_bytes(2);
        replay_byte_limit(2, limits, &mut |reached| {
            replay_accounting(&mut accounting, limits, reached);
        })
        .expect("an encoding at the real bound fits");
        let captured = serde_json::to_value(accounting.as_ref().expect("item accounting"))
            .expect("canonical accounting");
        assert_eq!(captured["request_index"], 7);
        assert_eq!(captured["limits"]["input_bytes"], 2);
        assert!(captured.get("reached").is_none());
        let refusal = replay_byte_limit(3, limits, &mut |reached| {
            replay_accounting(&mut accounting, limits, reached);
        })
        .expect_err("the actual bound stops the oversized encoding");
        assert_eq!(refusal.bound, 2);
        assert_eq!(refusal.actual, 3);
        let captured = serde_json::to_value(accounting.expect("item accounting"))
            .expect("canonical accounting");
        assert_eq!(captured["limits"]["input_bytes"], 2);
        assert_eq!(captured["reached"], serde_json::json!(["input_bytes"]));
    }

    /// FR-896-AC-6: a refused prefix refuses the whole item
    /// `invalid_runtime_input`, with the refusal's cause code, its detail and
    /// the prefix index.
    #[trace("TC-2531", "FR-896-AC-6")]
    #[test]
    fn a_refused_prefix_refuses_the_item_naming_the_prefix() {
        let refusal = prefix_refusal(super::super::recording::PrefixRefusal {
            prefix: 3,
            refusal: super::super::recording::RecordingRefusal::new(
                "invalid-value",
                "a prefix was refused",
                None,
            ),
        });
        let crate::analyze::Refusal::DeclinedWithDetail(cause, decline, code, detail) = refusal
        else {
            panic!("a declined refusal with detail");
        };
        assert!(matches!(cause, fsl_replay::ProofRefusalCause::InvalidInput));
        assert!(matches!(
            decline,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput)
        ));
        assert_eq!(code.to_string(), "invalid_runtime_input/invalid-value");
        assert_eq!(detail["prefix"], serde_json::json!(3));
        assert!(detail["detail"]
            .as_str()
            .is_some_and(|text| text.contains("a prefix was refused")));
    }

    #[trace("FR-990-AC-1", "FR-990-AC-15")]
    #[test]
    fn recording_assessment_maps_to_the_shared_conformance_output() {
        let root = crate::test_context::TestRoot::new();
        let context = root.exec();
        let output: ProtocolConformanceOutput = project_recording_output(
            &[super::super::recording::RecordingObligation {
                publication_key: super::super::obligation_order::PublicationKey::new(
                    super::super::obligation_order::Subject::Enabledness(
                        super::super::obligation_order::NodeSubject {
                            anchor: filament_exact::NodeKey::construct(
                                "fixture".to_owned(),
                                vec![filament_exact::PathSegment::Text("Ship".to_owned())],
                                0,
                                context.bounds(),
                                context.builder(),
                            )
                            .expect("fixture identity"),
                            member: None,
                        },
                    ),
                    super::super::obligation_order::Occurrence::Observed(3),
                ),
                obligation: super::super::recording::RecordingObligationId {
                    kind: "compensation".to_owned(),
                    node: Some("Flow::Main::Ship".to_owned()),
                    instance: Some(
                        fsl_foundation::WorkflowInstanceKey::try_new(
                            "fixture-runtime".to_owned(),
                            vec![0, 255, 128],
                        )
                        .expect("authored workflow key"),
                    ),
                    role_instance: None,
                },
                verdict: super::super::recording::RecordingVerdict::Pending,
                cause: None,
                witness: vec![3],
                attempt_outcomes: Some(Vec::new()),
                violations: Vec::new(),
                awaiting: vec!["commit".to_owned()],
            }],
            &super::super::recording::RecordingClosure {
                state: "open".to_owned(),
                premises: Vec::new(),
                producer: "recording",
            },
            &fsl_semantics::model::observation::DocumentRef {
                authority: "test".to_owned(),
                identity: "recording".to_owned(),
            },
            recording_output_plain,
            recording_output_plain,
            recording_output_plain,
            recording_output_plain,
            &mut super::Unfunded,
        )
        .expect("the original plain recording projection serializes")
        .into_ordinary();

        assert_eq!(output.obligations[0].verdict, "pending");
        assert_eq!(output.obligations[0].obligation["kind"], "compensation");
        assert_eq!(output.obligations[0].basis, "observed");
        assert_eq!(output.obligations[0].cause, None);
        assert_eq!(output.obligations[0].witness, Some(serde_json::json!([3])));
        assert_eq!(output.obligations[0].awaiting, ["commit".to_owned()]);
        assert_eq!(output.closure.state, "open");
        assert_eq!(output.closure.producer, "recording");
        assert!(output.global.is_none());
        assert!(output.instance_recovery.is_none());
        assert_eq!(output.obligations[0].attempt_outcomes, Some(Vec::new()));
        assert!(output.projections.is_none());
        assert_eq!(
            output
                .recording
                .as_ref()
                .map(|identity| identity.identity.as_str()),
            Some("recording")
        );
        assert!(output.replay.is_none());
    }
}
