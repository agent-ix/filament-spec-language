// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-991: replay evidence carried by a global-conformance result.

mod recording_payload;

use filament_exact::Cancel;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{
    live_instance_bound, ProtocolRefusal, ProtocolSystem, ProtocolTransition, Ra, Sc, StepKind,
    SubjectMemory, Tso,
};
use fsl_eval::simulation::{EncodingRefusal, ExpansionStop, SubjectSystem, TransitionSystem};
use fsl_foundation::budget::OutputAdmission;
use fsl_replay::outcome::accounting::{AccountingError, AccountingSettlement, ItemAccounting};
use fsl_replay::outcome::ProtocolConformanceOutput;
use fsl_replay::TemporalCounterexample;
use fsl_replay::{CounterexampleKind, FamilyPayload, ReplayLimits, TerminalRecord};
use ix_trace_rs::implements;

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

#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
fn recording_payload(bytes: &[u8], max_input_bytes: u64) -> Result<&[u8], String> {
    let document = filament_canonical::read(bytes, max_input_bytes)
        .map_err(|error| format!("recording document admission: {error}"))?;
    if !matches!(document.root().node(), filament_canonical::Node::Object(_)) {
        return Err("recording document must be an object".to_owned());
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
        return crate::analyze::Refusal::Incomplete(fsl_replay::IncompleteCause::LimitReached {
            limit,
            value,
            required: None,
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
    if refusal.native_prefix().is_some() || refusal.native_join().is_some() {
        crate::analyze::Refusal::Recording(Box::new(refusal))
    } else {
        engine_refusal(&refusal)
    }
}

#[cfg(test)]
mod native_refusal_tests {
    use super::*;
    use filament_contract_model::{
        NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
    };
    use ix_trace_rs::trace;
    use std::error::Error;

    fn original_denial(kind: NativeJoinChargeKind) {
        let mut budget = NativeJoinBudget::new(3, 7);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(9),
            form: "original-recording-consumer",
        };
        let amount = match kind {
            NativeJoinChargeKind::Work => 4,
            NativeJoinChargeKind::Storage => 8,
        };
        let denied = budget.accounted_charge(kind, amount, locus).unwrap_err();
        budget
            .accounted_charge(
                kind,
                20,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(10),
                    form: "later-denial",
                },
            )
            .unwrap_err();
        let row = fsl_package::NativeRowError::from_budget(&budget).unwrap();
        let native = fsl_package::NativeJoinFailure::Rows(row).with_budget(&budget);
        let limit = native.limit().unwrap().clone();
        let original = super::super::recording::RecordingRefusal::native_denial(native);
        let crate::analyze::Refusal::Recording(retained) = engine_refusal(&original) else {
            panic!("the engine must retain its actual typed source");
        };
        let fsl_package::NativeJoinFailure::Rows(retained_row) =
            retained.native_join().unwrap().native()
        else {
            panic!("original native row");
        };
        assert_eq!(retained_row.denied(), Some(denied));
        assert_eq!(retained_row.locus(), Some(locus));
        let replay = ConformanceReplayRefusal::recording(*retained);
        assert_eq!(replay.code(), limit.catalog_code());
        assert_eq!(replay.catalog_fields(), limit.catalog_fields());
        assert_eq!(replay.native_join().unwrap().limit(), Some(&limit));
        let source = replay
            .source()
            .unwrap()
            .downcast_ref::<super::super::recording::RecordingRefusal>()
            .unwrap();
        assert_eq!(source.native_join(), original.native_join());
        assert!(source
            .source()
            .unwrap()
            .downcast_ref::<fsl_package::NativeJoinFailure>()
            .is_some());
    }

    #[test]
    #[trace("FR-531-AC-30")]
    fn recording_consumer_preserves_original_work_denial_source() {
        original_denial(NativeJoinChargeKind::Work);
    }

    #[test]
    #[trace("FR-531-AC-30")]
    fn recording_consumer_preserves_original_storage_denial_source() {
        original_denial(NativeJoinChargeKind::Storage);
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
    cancel: &Cancel,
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
                    InconclusiveCause::from_replay_refusal(&fsl_replay::ReplayRefusal::Request(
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
                        [("detail".to_owned(), serde_json::json!(detail))]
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
                cancel,
                selected_execution_instance,
                selected_workflow_bindings,
                max_messages,
                max_live_instances,
                assessed_root,
            );
        }
        let capacities = subject.map_or(capacities, |subject| subject.capacities.as_slice());
        let assessment = match super::recording::assess_selected_recording(
            package,
            selected_protocol,
            &recording,
            population.as_deref(),
            capacities,
            &compensation_limits,
            selected_execution_instance,
            selected_workflow_bindings,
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
                &recording,
                population.as_deref(),
                capacities,
                &compensation_limits,
                selected_execution_instance,
                selected_workflow_bindings,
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
                        label: prefix.global.label,
                        obligations: obligation_outputs(prefix.obligations),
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
fn recording_incomplete_input(index: fsl_foundation::RequestIndex) -> TerminalRecord {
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
    cancel: &Cancel,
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
    let model = match ModelSystem::new(subject.model.simulation.clone()) {
        Ok(model) => model,
        Err(failure) => {
            return crate::analyze::EngineReport::Refused(crate::analyze::admission(&failure));
        }
    };
    model.cancel_plan_with(cancel);
    let messages = max_messages.unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND);
    let live = live_instance_bound(max_live_instances);
    macro_rules! run {
        ($memory:expr, $messages:expr) => {{
            let system = match conformance_system(model, subject, $memory) {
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
                recording_identity,
                recording,
                population,
                &subject.capacities,
                incremental,
                compensation_limits,
                cancel,
                selected_execution_instance,
                selected_workflow_bindings,
                &original,
                assessed_root,
            )
        }};
    }
    match SubjectMemory::of(&subject.memory, None, max_messages) {
        SubjectMemory::Sc => run!(Sc, messages),
        SubjectMemory::Tso(memory) => run!(memory, messages),
        SubjectMemory::Ra(memory) => {
            let messages = memory.max_messages();
            run!(memory, messages)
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
fn recording_result_native_in<'a, M: fsl_eval::simulation::protocol::MemoryModel + 'static>(
    index: fsl_foundation::RequestIndex,
    input: &super::recording_input::Input<'a, '_>,
    protocol: &str,
    system: &ProtocolSystem<'a, M>,
    recording_identity: Option<&fsl_semantics::model::observation::DocumentRef>,
    recording: &[u8],
    population: Option<&[crate::analyze::document::ActivatedRolePopulation]>,
    capacities: &[fsl_eval::model_subject::CapacityBinding],
    incremental: bool,
    limits: &crate::analyze::request::RecordingCompensationLimits,
    cancel: &Cancel,
    execution: Option<&fsl_foundation::WorkflowInstanceKey>,
    bindings: Option<&super::recording_workflow_bindings::RecordingWorkflowBindings>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    assessed_root: Option<&fsl_replay::protocol_analysis::AssessedRootDraft>,
) -> crate::analyze::EngineReport {
    use filament_contract_model::{NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource};
    use std::sync::Arc;
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(index.get()),
        form: "recording_native_assessment",
    };
    let Some(assessed_root) = assessed_root else {
        return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Declined(
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "missing-member"),
        ));
    };
    let Some(object) = assessed_root.object.as_ref() else {
        return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Declined(
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "missing-member"),
        ));
    };
    let belongs = match fsl_replay::protocol_analysis::native_protocol_recording_root_matches(
        system, original, cancel, object, locus,
    ) {
        Ok(belongs) => belongs,
        Err(error) => {
            return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Recording(
                Box::new(super::recording::RecordingRefusal::native_prefix_failure(
                    error,
                )),
            ));
        }
    };
    if !belongs {
        return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Declined(
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
        ));
    }
    // Prepare the existing terminal/diagnostic owners before the raw assessment
    // exists. A refusal here has no already-computed row set to reconstruct.
    let Some(identity) = recording_identity else {
        return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Declined(
            fsl_replay::ProofRefusalCause::InvalidInput,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "missing-member"),
        ));
    };
    // Original text member tokens cannot exceed their original encoded input.
    // Separately selected indexed members add the fixed invocation path and at
    // most three usize decimal spellings (the bit width bounds those lengths).
    let pointer_capacity = match recording.len().checked_add(
        "/request/items//workflow_bindings/entries//activation".len() + 3 * usize::BITS as usize,
    ) {
        Some(capacity) => capacity,
        None => return internal_fault(),
    };
    let terminal_storage = (|| {
        let diagnostic = fsl_replay::outcome::RecordingDiagnosticStorage::prepare(
            system,
            original,
            cancel,
            index,
            super::manifest::BACKEND_ID,
            pointer_capacity,
            locus,
        )?;
        let document = fsl_replay::outcome::RecordingDocumentDiagnosticStorage::prepare(
            system,
            original,
            cancel,
            &identity.authority,
            &identity.identity,
            None,
            None,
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
    let accounting = match fsl_replay::outcome::accounting::RecordingAccountingStorage::prepare(
        system, original, cancel, locus,
    ) {
        Ok(accounting) => accounting,
        Err(error) => {
            return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Recording(
                Box::new(super::recording::RecordingRefusal::native_prefix_failure(
                    error,
                )),
            ));
        }
    };
    let owned_root = match assessed_root.recording_copy_funded(system, original, cancel, locus) {
        Ok(root) => root,
        Err(error) => {
            return crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Recording(
                Box::new(super::recording::RecordingRefusal::native_prefix_failure(
                    error,
                )),
            ));
        }
    };
    let mut owned_root = Some(
        fsl_replay::protocol_analysis::AssessedRoot::new(Some(owned_root))
            .expect("the original structurally checked selected root has all members"),
    );
    let mut prepared = None;
    let mut prepared_counterexample = None;
    let mut partial_publications: Vec<RecordingPartialPublication> = Vec::new();
    let mut prepared_prefixes: Option<RecordingPrefixPublication> = None;
    let mut before_prefix =
        |assessment: &super::recording::RecordingAssessment,
         admitted: &super::recording::AdmittedRecording,
         deciding: Option<&filament_exact::NodeKey>| {
            let mut admit = |kind, amount| {
                fsl_replay::protocol_analysis::admit_native_protocol_charge(
                    system, original, cancel, kind, amount, locus,
                )
                .map_err(super::recording::RecordingRefusal::native_prefix_failure)
            };
            let raw =
                recording_output_funded(assessment, identity, system, original, cancel, locus)?;
            let prepare_publication = (|| {
                if prepared.is_none() && assessment.global.label == "refuted" {
                    if assessment.trace_position.is_none() && !assessment.absence_is_eligible() {
                        return Err(super::recording::RecordingRefusal::unavailable(
                            "the original missing decision has no complete closing scope",
                        ));
                    }
                    let deciding = deciding.ok_or_else(|| {
                        super::recording::RecordingRefusal::unavailable(
                            "the original checked deciding node is unavailable",
                        )
                    })?;
                    prepared_counterexample = Some(prepare_recording_counterexample(
                        assessment,
                        admitted,
                        deciding,
                        owned_root
                            .take()
                            .expect("one original full assessment owns its caller root"),
                        population,
                        capacities,
                        limits,
                        execution,
                        bindings,
                        system,
                        original,
                        cancel,
                        locus,
                    )?);
                }

                let global = fsl_replay::ConformanceGlobalOutput {
                    label: recording_output_text(&assessment.global.label, &mut admit)?,
                    basis: recording_output_text(&assessment.global.basis, &mut admit)?,
                    complete: assessment.global.complete,
                    cause: assessment
                        .global
                        .cause
                        .as_ref()
                        .map(|cause| recording_output_text(cause, &mut admit))
                        .transpose()?,
                };
                admit(
                    NativeJoinChargeKind::Storage,
                    (std::mem::size_of::<fsl_replay::ConformanceGlobalOutput>()
                        + 2 * std::mem::size_of::<usize>()) as u128,
                )?;
                let global = Arc::new(global);
                let (withheld_global, withheld_prefix_label) =
                    if prepared.is_none() && global.label == "proved" {
                        (
                            Some(recording_payload::global_payload_funded(
                                &global, true, system, original, cancel, locus,
                            )?),
                            Some(serde_json::Value::String(recording_output_text(
                                "inconclusive",
                                &mut admit,
                            )?)),
                        )
                    } else {
                        (None, None)
                    };

                let payload =
                    recording_payload::raw_payload_funded(&raw, system, original, cancel, locus)?;
                let publication = fsl_replay::outcome::SharedRecordingOutput::try_new(raw.clone())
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
                            recording_output_vec(count.saturating_sub(1), &mut admit)?;
                        let views = recording_output_vec(count, &mut admit)?;
                        let payloads = recording_output_vec(count, &mut admit)?;
                        admit(
                            NativeJoinChargeKind::Storage,
                            (std::mem::size_of::<
                                Vec<fsl_replay::outcome::SharedConformancePrefixOutput>,
                            >() + 2 * std::mem::size_of::<usize>())
                                as u128,
                        )?;
                        let key = recording_output_text("prefixes", &mut admit)?;
                        admit(
                            NativeJoinChargeKind::Storage,
                            (4 * std::mem::size_of::<(String, serde_json::Value)>()) as u128,
                        )?;
                        let last_payload = recording_payload::raw_payload_funded(
                            &raw, system, original, cancel, locus,
                        )?;
                        let last_metadata =
                            fsl_replay::outcome::RecordingDiagnosticStorage::prepare(
                                system,
                                original,
                                cancel,
                                index,
                                super::manifest::BACKEND_ID,
                                pointer_capacity,
                                locus,
                            )
                            .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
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
                        cancel,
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
                            cancel,
                            &identity.authority,
                            &identity.identity,
                            None,
                            None,
                            pointer_capacity,
                            locus,
                        )
                        .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
                    let metadata = fsl_replay::outcome::RecordingDiagnosticStorage::prepare(
                        system,
                        original,
                        cancel,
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
        };
    let assessed = if incremental {
        super::recording::assess_selected_recording_native_prefixes(
            input,
            protocol,
            recording,
            population,
            capacities,
            limits,
            execution,
            bindings,
            system,
            original,
            cancel,
            locus,
            &mut before_prefix,
        )
    } else {
        super::recording::assess_selected_recording_native(
            input,
            protocol,
            recording,
            population,
            capacities,
            limits,
            execution,
            bindings,
            None,
            system,
            original,
            cancel,
            locus,
            &mut before_prefix,
        )
        .map(|assessment| (assessment, None))
    };
    let (assessment, prefixes) = match assessed {
        Ok(assessed) => assessed,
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
    let terminal = if let Some(summaries) = facts.instance_recovery_handle() {
        let global = global.expect("Complete requires successful pre-prefix metadata preparation");
        if let Err(refusal) = recording_payload::complete_payload_funded(
            payload
                .as_mut()
                .expect("Complete retains the original funded payload"),
            &global,
            summaries,
            system,
            original,
            cancel,
            locus,
        ) {
            // Keep the actual Complete engine assessment/terminal. This is a
            // later acquisition failure, represented by the original owned source.
            preparation_refusal = Some(refusal);
        }
        publication = publication.with_complete_metadata(global, summaries.clone());
        recording_complete_terminal(
            index,
            &assessment,
            diagnostic_storage
                .take_backend()
                .expect("original backend was prepared"),
        )
    } else if let Some(refusal) = facts.evidence_refusal() {
        recording_evidence_terminal(index, refusal, diagnostic_storage, document_storage)
    } else if let Some(stopped) = facts.stopped() {
        recording_native_stop_terminal(index, stopped, diagnostic_storage)
    } else if let Some(refusal) = facts.owner_refusal() {
        recording_owner_refusal_terminal(index, refusal, diagnostic_storage)
    } else if assessment.global.label == "inconclusive" {
        recording_complete_terminal(
            index,
            &assessment,
            diagnostic_storage
                .take_backend()
                .expect("original backend was prepared"),
        )
    } else {
        recording_incomplete_input_with_diagnostic(index, diagnostic_storage)
    };
    let (counterexample, counterexample_wire, counterexample_owner) =
        if facts.instance_recovery_handle().is_some() && assessment.global.label == "refuted" {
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
            system,
            original,
            cancel,
            locus,
        );
    }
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
        }),
        shared_recording_output: None,
        terminal,
        output: None,
        counterexample: None,
        stats: None,
    }))
}

#[implements("FR-895-AC-58", "FR-896-AC-5", "FR-990-AC-19")]
fn recording_terminal_for_retained(
    index: fsl_foundation::RequestIndex,
    assessment: &super::recording::RecordingAssessment,
    mut diagnostic: fsl_replay::outcome::RecordingDiagnosticStorage,
    document: fsl_replay::outcome::RecordingDocumentDiagnosticStorage,
) -> TerminalRecord {
    let facts = assessment
        .native_facts()
        .expect("the original retained native assessment has its owner");
    if facts.instance_recovery_handle().is_some() {
        recording_complete_terminal(
            index,
            assessment,
            diagnostic
                .take_backend()
                .expect("original prefix backend was prepared"),
        )
    } else if let Some(refusal) = facts.evidence_refusal() {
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
    accounting: fsl_replay::outcome::accounting::RecordingAccountingStorage,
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
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &Cancel,
    locus: filament_contract_model::NativeJoinLocus,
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
                for (owner, (observations, raw, owned_raw, diagnostic, document, metadata)) in
                    prefixes.iter().zip(partials)
                {
                    let actual_raw = owner.safe_output().ok_or_else(|| {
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
                        recording_terminal_for_retained(index, owner, diagnostic, document);
                    let summaries = owner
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
                        .payload_funded(owned_raw, system, original, cancel, locus)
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
                        .payload_funded(last_payload, system, original, cancel, locus)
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
        }),
        shared_recording_output: None,
        terminal,
        output: None,
        counterexample: None,
        stats: None,
    }))
}

type RecordingCounterexampleOwner = (
    Vec<usize>,
    Option<usize>,
    filament_exact::NodeKey,
    fsl_replay::SeparatingWitnessRecord,
    serde_json::Value,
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
    admitted: &super::recording::AdmittedRecording,
    deciding: &filament_exact::NodeKey,
    root: fsl_replay::protocol_analysis::AssessedRoot,
    population: Option<&[crate::analyze::document::ActivatedRolePopulation]>,
    capacities: &[fsl_eval::model_subject::CapacityBinding],
    compensation_limits: &crate::analyze::request::RecordingCompensationLimits,
    execution: Option<&fsl_foundation::WorkflowInstanceKey>,
    bindings: Option<&super::recording_workflow_bindings::RecordingWorkflowBindings>,
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<
    (
        Box<serde_json::Value>,
        (serde_json::Value, fsl_foundation::BackendId),
        RecordingCounterexampleOwner,
    ),
    super::recording::RecordingRefusal,
> {
    use base64::Engine as _;
    use filament_contract_model::NativeJoinChargeKind as K;
    use serde_json::Value;
    let mut admit = |kind, amount| {
        fsl_replay::protocol_analysis::admit_native_protocol_charge(
            system, original, cancel, kind, amount, locus,
        )
        .map_err(super::recording::RecordingRefusal::native_prefix_failure)
    };
    let (bytes, semantic, kept, position) =
        super::recording::recording_counterexample_retained_funded(
            assessment,
            admitted,
            Some(deciding),
            system,
            original,
            cancel,
            locus,
        )?;
    // This is the actual raw candidate replay, over the same original model
    // input and its spent controls. It grants no native lifecycle authority.
    let (replayed, same_deciding) = super::recording::assess_selected_recording_against_decision(
        system.model().input(),
        system.protocol_name(),
        &bytes,
        population,
        capacities,
        compensation_limits,
        execution,
        bindings,
        deciding,
        cancel,
    )?;
    if replayed.global.label != "refuted"
        || replayed.trace_position != position
        || !same_deciding
        || (position.is_none() && !replayed.absence_is_eligible())
    {
        return Err(super::recording::RecordingRefusal::fault(
            "recording-causal-counterexample-parity",
            "the original causal subset must reproduce its actual checked deciding association",
        ));
    }
    // Pinned Exact's NodeKey clone is an Arc-handle retention, not a key walk.
    admit(K::Work, 1)?;
    admit(
        K::Storage,
        std::mem::size_of::<filament_exact::NodeKey>() as u128,
    )?;
    let deciding = deciding.clone();
    let record = root
        .recording_record_funded(&deciding, position, system, original, cancel, locus)
        .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
    let witness = record
        .recording_wire_funded(system, original, cancel, locus)
        .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
    let encoded_length = base64::encoded_len(bytes.len(), true).ok_or_else(|| {
        super::recording::RecordingRefusal::native_prefix_failure(
            fsl_replay::NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ),
        )
    })?;
    admit(K::Work, bytes.len() as u128 + encoded_length as u128)?;
    admit(K::Storage, encoded_length as u128)?;
    let mut encoded = String::new();
    encoded
        .try_reserve_exact(encoded_length)
        .map_err(|_| recording_output_allocation(encoded_length))?;
    base64::engine::general_purpose::STANDARD.encode_string(&bytes, &mut encoded);
    assert_eq!(encoded.len(), encoded_length);
    let mut body = serde_json::Map::new();
    let mut member = |name: &'static str, value: Value| {
        admit(K::Work, 1)?;
        admit(
            K::Storage,
            (4 * std::mem::size_of::<(String, Value)>()) as u128,
        )?;
        let key = recording_output_text(name, &mut admit)?;
        body.insert(key, value);
        Ok::<_, super::recording::RecordingRefusal>(())
    };
    member(
        "kind",
        Value::String(recording_output_text("recording", &mut |kind, amount| {
            fsl_replay::protocol_analysis::admit_native_protocol_charge(
                system, original, cancel, kind, amount, locus,
            )
            .map_err(super::recording::RecordingRefusal::native_prefix_failure)
        })?),
    )?;
    member("recording", Value::String(encoded))?;
    if let Some(position) = position {
        member(
            "trace_position",
            fsl_replay::project_native_protocol_output(system, original, cancel, &position, locus)
                .map_err(super::recording::RecordingRefusal::native_prefix_failure)?,
        )?;
    }
    member("separating_witness", witness)?;
    let wire = Value::Object(body);
    // Existing AnalyzeRecord stores the native counterexample and its wire in
    // distinct owners. Pay the actual second owned copy before any prefix read.
    let second_wire = fsl_replay::clone_recording_read_json(original, cancel, &wire, locus)
        .map_err(super::recording::RecordingRefusal::native_prefix_failure)?;
    admit(K::Storage, std::mem::size_of::<serde_json::Value>() as u128)?;
    let backend = fsl_foundation::BackendId::new(recording_output_text(
        super::manifest::BACKEND_ID,
        &mut admit,
    )?);
    Ok((
        Box::new(wire),
        (second_wire, backend),
        (kept, position, deciding, record, semantic),
    ))
}

/// Preserve the original post-raw lifecycle refusal and its original document
/// association using only storage admitted before the native prefix.
#[implements("FR-990-AC-20", "FR-895-AC-57", "FR-895-AC-58")]
fn recording_evidence_terminal(
    index: fsl_foundation::RequestIndex,
    refusal: &super::recording::RecordingRefusal,
    mut prepared: fsl_replay::outcome::RecordingDiagnosticStorage,
    document: fsl_replay::outcome::RecordingDocumentDiagnosticStorage,
) -> TerminalRecord {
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
        TerminalRecord::disposition_invalid_request_by_recording(index, backend, diagnostic)
    } else {
        TerminalRecord::declined_with(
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
fn recording_native_stop_terminal(
    index: fsl_foundation::RequestIndex,
    failure: &fsl_replay::NativeProtocolPrefixRefusal,
    mut prepared: fsl_replay::outcome::RecordingDiagnosticStorage,
) -> TerminalRecord {
    use fsl_eval::simulation::model::{ModelKeyError as K, ModelKeyExpansionError as X};
    use fsl_eval::simulation::EncodingRefusal as E;
    use fsl_replay::{IncompleteCause as I, NativeProtocolPrefixRefusal as P};
    let catalog = super::recording::RecordingRefusal::native_prefix_code(failure);
    let backend = prepared
        .take_backend()
        .expect("original recording backend was prepared once");
    if matches!(
        failure,
        P::Key(K::Unsupported(_)) | P::Expansion(X::Key(K::Unsupported(_)))
    ) {
        return TerminalRecord::disposition_unsupported_by_recording(
            index,
            backend,
            prepared.finish(catalog),
        );
    }
    let header = prepared.header_mut();
    let terminal = if let Some((setting, amount, consumed, bound, locus)) =
        super::recording::RecordingRefusal::native_prefix_limit(failure)
    {
        assert!(header.set_static("kind", setting.kind().catalog_cause()));
        assert!(header.set_u128("actual", amount));
        assert!(header.set_u128("consumed", consumed));
        assert!(header.set_u128("bound", bound));
        assert!(header.set_static("setting", setting.name()));
        if let Some(locus) = locus {
            assert!(header.set_static("native_form", locus.form));
        }
        TerminalRecord::declined_with(
            index,
            backend,
            fsl_replay::ProofRefusalCause::Refused,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::StageLimitExceeded),
            catalog,
        )
    } else {
        match failure {
            P::Key(K::Unsupported(_)) | P::Expansion(X::Key(K::Unsupported(_))) => {
                TerminalRecord::unsupported(
                    index,
                    backend,
                    fsl_replay::UnavailabilityCause::Disposition,
                )
            }
            P::Cancelled(source)
            | P::Key(K::Cancelled(source))
            | P::Expansion(X::Key(K::Cancelled(source))) => {
                assert!(header.set_static(
                    "source",
                    match source {
                        filament_exact::CancelCause::Requested => "requested",
                        filament_exact::CancelCause::Deadline => "deadline",
                    }
                ));
                TerminalRecord::incomplete(index, backend, I::Cancelled { source: *source })
            }
            P::Key(K::Encoding(E::Limit(limit)))
            | P::Expansion(X::Key(K::Encoding(E::Limit(limit)))) => {
                assert!(header.set_static("kind", limit.kind().catalog_cause()));
                assert!(header.set_u128("actual", limit.actual()));
                assert!(header.set_u128("bound", u128::from(limit.configured_bound())));
                assert!(header.set_static("setting", limit.setting().name()));
                TerminalRecord::incomplete(
                    index,
                    backend,
                    I::LimitReached {
                        limit: fsl_replay::ModelCheckLimit::IdentityInputBytes,
                        value: limit.configured_bound(),
                        required: None,
                    },
                )
            }
            P::Key(K::Encoding(E::Allocation { requested }))
            | P::Expansion(X::Key(K::Encoding(E::Allocation { requested }))) => {
                assert!(header.set_numeric("requested", *requested as u128));
                TerminalRecord::incomplete(index, backend, I::ResourceExhausted)
            }
            P::Expansion(X::Expansion(stop)) => {
                if let Some(requested) = stop.allocation_requested {
                    assert!(header.set_numeric("requested", requested as u128));
                }
                if let Some(limit) = stop.limit {
                    assert!(header.set_static("resource", limit.limit_name()));
                }
                if stop.is_internal_failure() {
                    TerminalRecord::failed_with(index, backend, catalog)
                } else {
                    TerminalRecord::incomplete(index, backend, I::ResourceExhausted)
                }
            }
            P::Key(K::Denied | K::SizeOverflow)
            | P::Expansion(X::Key(K::Denied | K::SizeOverflow))
            | P::Limited { .. }
            | P::NodeWire(fsl_foundation::node_wire::NodeWireError::Denied) => {
                TerminalRecord::incomplete(index, backend, I::ResourceExhausted)
            }
            P::Poisoned
            | P::MissingBudget
            | P::ForeignBudget
            | P::IdentityPolicy { .. }
            | P::MissingCancellation
            | P::ForeignCancellation => TerminalRecord::failed_with(index, backend, catalog),
            P::Fault(invariant) => {
                assert!(header.set_static("invariant", invariant));
                TerminalRecord::failed_with(index, backend, catalog)
            }
            // Other typed original source families retain their actual catalog
            // category. This is no general summary-omission/provenance exception;
            // shared/context readers still enforce the finite admitted arms.
            _ => match fsl_foundation::Code::from_code(catalog.code())
                .map(fsl_foundation::Code::category)
            {
                Some(filament_semantic_value::catalog::Category::Unsupported) => {
                    TerminalRecord::unsupported(
                        index,
                        backend,
                        fsl_replay::UnavailabilityCause::Disposition,
                    )
                }
                Some(filament_semantic_value::catalog::Category::Incomplete) => {
                    TerminalRecord::incomplete(index, backend, I::ResourceExhausted)
                }
                Some(filament_semantic_value::catalog::Category::Refusal) => {
                    TerminalRecord::declined_with(
                        index,
                        backend,
                        fsl_replay::ProofRefusalCause::InvalidInput,
                        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                        catalog,
                    )
                }
                _ => TerminalRecord::failed_with(index, backend, catalog),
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
fn recording_owner_refusal_terminal(
    index: fsl_foundation::RequestIndex,
    refusal: &super::recording::RecordingRefusal,
    mut prepared: fsl_replay::outcome::RecordingDiagnosticStorage,
) -> TerminalRecord {
    if let Some(native) = refusal.native_prefix() {
        return recording_native_stop_terminal(index, native, prepared);
    }
    let backend = prepared
        .take_backend()
        .expect("original recording backend was prepared before assessment");
    let catalog = refusal.code();
    if refusal.is_unavailable() {
        return TerminalRecord::disposition_unsupported_by_recording(
            index,
            backend,
            prepared.finish(catalog),
        );
    }
    let terminal = if let Some((limit, value)) = refusal.reached_limit() {
        let header = prepared.header_mut();
        assert!(header.set_static("resource", limit.as_str()));
        assert!(header.set_static("setting", limit.setting()));
        assert!(header.set_u128("bound", u128::from(value)));
        TerminalRecord::incomplete(
            index,
            backend,
            fsl_replay::IncompleteCause::LimitReached {
                limit,
                value,
                required: None,
            },
        )
    } else if refusal.is_fault() {
        TerminalRecord::failed_with(index, backend, catalog)
    } else {
        // The actual owner keeps its source and catalog. No ordinary raw
        // recording failure is promoted into lifecycle-evidence authority here.
        TerminalRecord::declined_with(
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

#[implements("FR-895-AC-1", "FR-895-AC-56")]
fn recording_complete_terminal(
    index: fsl_foundation::RequestIndex,
    assessment: &super::recording::RecordingAssessment,
    backend: fsl_foundation::BackendId,
) -> TerminalRecord {
    use fsl_replay::{Certification, ProofBasis, SettlementBasis, TerminalValue};
    use fsl_replay::{Execution, ResultLabel, Truth};
    let (value, label, basis, truth) = match assessment.global.label.as_str() {
        "proved" => (
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Uncertified,
            },
            ResultLabel::Proved,
            SettlementBasis::ClosedScope,
            Truth::Satisfied,
        ),
        "refuted" => (
            TerminalValue::Refuted,
            ResultLabel::Refuted,
            SettlementBasis::DecisiveCounterexample,
            Truth::Violated,
        ),
        "inconclusive" => (
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::OpenHistory),
            ResultLabel::Inconclusive,
            SettlementBasis::Unsettled,
            Truth::Pending,
        ),
        _ => return TerminalRecord::failed(index, backend),
    };
    TerminalRecord::of_protocol_analysis(
        index,
        backend,
        fsl_replay::protocol_analysis::ProtocolAnalysisSettlement {
            value,
            label,
            basis,
            execution: Execution::Completed,
            truth,
        },
        None,
        None,
    )
}

#[implements("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-12", "FR-990-AC-20")]
fn recording_incomplete_input_with_diagnostic(
    index: fsl_foundation::RequestIndex,
    mut prepared: fsl_replay::outcome::RecordingDiagnosticStorage,
) -> TerminalRecord {
    let backend = prepared
        .take_backend()
        .expect("original backend was prepared before recording assessment");
    let catalog = CatalogCode::new("invalid_runtime_input", "missing-member");
    TerminalRecord::declined_with(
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
pub(crate) fn package_global_behavior_item<'a>(
    index: fsl_foundation::RequestIndex,
    input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    binding: crate::analyze::SubjectBinding<'a>,
    limits: crate::analyze::AnalyzeLimits,
    protocol: String,
    form: crate::analyze::TemporalItem,
) -> crate::analyze::AnalyzeItem<'a> {
    let temporal = form.clone();
    crate::analyze::AnalyzeItem::new_with_output_admission(
        index,
        fsl_semantics::check::Capability::GlobalConformance,
        Some(fsl_semantics::check::DeclarationFamily::Protocol),
        fsl_route::Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_owner| {
            let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
            let report = (|| {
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
                    .map_or(limits.expansion.max_candidates, |_| temporal.max_candidates);
                let simulation = fsl_eval::simulation::model::ModelSimulationRequest {
                    input: input.clone(),
                    packages: binding.packages,
                    normalization: limits.normalization,
                    snapshots: binding.snapshots,
                    initial: binding.initial.clone(),
                    universes: binding.universes.clone(),
                    observation: limits.observation,
                    expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates },
                    meter: limits.accounting,
                    emit: limits.emit,
                };
                let model = match fsl_eval::simulation::model::ModelSystem::new(simulation) {
                    Ok(model) => model,
                    Err(failure) => {
                        return Ok(crate::analyze::EngineReport::Refused(
                            crate::analyze::admission(&failure),
                        ));
                    }
                };
                let metadata = match super::recording_input::Protocol::package(&input, &protocol) {
                    Ok(Some(metadata)) => metadata,
                    Ok(None) => return Ok(unsupported_global_protocol()),
                    Err(refusal) => {
                        return Ok(crate::analyze::EngineReport::Refused(engine_refusal(
                            &refusal,
                        )))
                    }
                };
                let over_type = program.over_type.clone();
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
                let instances = match claim_over_instances(index, &model, &over_type) {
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
                let mut remaining = temporal.clone();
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
                    let replay_subject = clone_protocol_subject(&subject);
                    let certificate_subject = clone_protocol_subject(&subject);
                    let scan_subject = clone_protocol_subject(&subject);
                    let report = every_behavior_result(
                        index,
                        &metadata,
                        &remaining,
                        subject,
                        replay_subject,
                        certificate_subject,
                        scan_subject,
                        limits.replay,
                        temporal.limits,
                        &mut accounting,
                        output_owner,
                        cancel,
                    )?;
                    let crate::analyze::EngineReport::GlobalConformance(report) = report else {
                        return Ok(report);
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
                Ok(select_global_report(reports))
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
) -> crate::analyze::AnalyzeItem<'a> {
    crate::analyze::AnalyzeItem::new_with_output_admission(
        index,
        fsl_semantics::check::Capability::GlobalConformance,
        Some(fsl_semantics::check::DeclarationFamily::Protocol),
        fsl_route::Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, _output_owner| {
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
                    cancel,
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
    )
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
        fsl_semantics::check::Capability::GlobalConformance,
        Some(fsl_semantics::check::DeclarationFamily::Protocol),
        fsl_route::Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |_| match &refusal {
            super::SubjectRefusal::UnknownProtocol(name) => wrong_protocol_subject(index, name),
            super::SubjectRefusal::Memory(_) => wrong_over_subject(),
        },
    )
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
        fsl_semantics::check::Capability::GlobalConformance,
        Some(fsl_semantics::check::DeclarationFamily::Protocol),
        fsl_route::Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |_cancel, _engine, _claim, _diagnostic, _output_owner| {
            Ok(missing_role_report(index, &role))
        },
    )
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
pub(crate) fn global_behavior_item<'a>(
    index: fsl_foundation::RequestIndex,
    analysis: &crate::analyze::RunInput<'a>,
    binding: crate::analyze::SubjectBinding<'a>,
    limits: crate::analyze::AnalyzeLimits,
    protocol: &'a fsl_semantics::check::CheckedProtocol,
    form: &crate::analyze::TemporalItem,
) -> crate::analyze::AnalyzeItem<'a> {
    let (package, input) = (analysis.package, &analysis.model);
    let form = form.clone();
    let input = input.clone();
    crate::analyze::AnalyzeItem::new_with_output_admission(
        index,
        fsl_semantics::check::Capability::GlobalConformance,
        Some(fsl_semantics::check::DeclarationFamily::Protocol),
        fsl_route::Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_owner| {
            let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
            let report = (|| {
                let subject_builder = super::finite_replay::ReplaySubject {
                    package,
                    input: &input,
                    binding: &binding,
                    limits: &limits,
                    protocol,
                };
                if let Some(selected) = form.protocol.as_ref() {
                    if selected.protocol != protocol.name {
                        return Ok(wrong_protocol_subject(index, &selected.protocol));
                    }
                }
                let model = match ModelSystem::new(subject_builder.simulation()) {
                    Ok(model) => model,
                    Err(_) => return Ok(internal_fault()),
                };
                let Some(over_type) = protocol
                    .slots
                    .binders
                    .first()
                    .filter(|binder| binder.node.is_none())
                    .map(|binder| binder.value_type.clone())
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
                let instances = match claim_over_instances(index, &model, &over_type) {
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
                let metadata = match super::recording_input::Protocol::source(protocol, package) {
                    Ok(metadata) => metadata,
                    Err(refusal) => {
                        return Ok(crate::analyze::EngineReport::Refused(engine_refusal(
                            &refusal,
                        )))
                    }
                };
                let mut reports = Vec::with_capacity(instances.len());
                let mut remaining = form.clone();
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
                        match subject_builder.subject(over) {
                            Ok(subject) => subject,
                            Err(super::finite_replay::ReplayFault::UnboundCapacity(_)) => {
                                return Ok(crate::analyze::EngineReport::Refused(
                                    crate::analyze::Refusal::RequiresBound,
                                ));
                            }
                            Err(_) => return Ok(internal_fault()),
                        }
                    };
                    let replay_subject = clone_protocol_subject(&subject);
                    let certificate_subject = clone_protocol_subject(&subject);
                    let scan_subject = clone_protocol_subject(&subject);
                    let report = match every_behavior_result(
                        index,
                        &metadata,
                        &remaining,
                        subject,
                        replay_subject,
                        certificate_subject,
                        scan_subject,
                        limits.replay,
                        form.limits,
                        &mut accounting,
                        output_owner,
                        cancel,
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
                Ok(select_global_report(reports))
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
) -> Result<Vec<fsl_eval::model_subject::ModelInstance>, Box<crate::analyze::EngineReport>> {
    if matches!(over_type, filament_exact::ValueType::Reference(_)) {
        return model
            .claim_instances(over_type)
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
                input: input.clone(),
                packages: binding.packages,
                normalization: limits.normalization,
                snapshots: binding.snapshots,
                initial: binding.initial.clone(),
                universes: binding.universes.clone(),
                observation: limits.observation,
                expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates },
                meter: limits.accounting,
                emit: limits.emit,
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
) -> fsl_eval::model_subject::ProtocolSubject<'a> {
    fsl_eval::model_subject::ProtocolSubject {
        model: fsl_eval::model_subject::ModelSubject {
            simulation: subject.model.simulation.clone(),
            proof_bounds: subject.model.proof_bounds.clone(),
        },
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: subject.roles.clone(),
        capacities: subject.capacities.clone(),
        memory: subject.memory.clone(),
    }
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

fn select_global_report(mut reports: Vec<ConformanceReport>) -> crate::analyze::EngineReport {
    let records = reports
        .iter()
        .map(|report| &report.terminal)
        .collect::<Vec<_>>();
    let selected = crate::analyze::instance_records::decisive(&records);
    crate::analyze::EngineReport::GlobalConformance(Box::new(reports.remove(selected)))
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

    let label = if record.value.incomplete_cause().is_some() {
        "incomplete"
    } else {
        record.label.as_str()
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
        .memory_bound
        .filter(|bound| bound.bound.member == fsl_replay::MemoryBoundMember::MaxMessages)
        .map(|bound| fsl_replay::ConformanceMessageBoundOutput {
            value: bound.bound.value,
            reached: bound.reached
                || record
                    .exploration
                    .is_some_and(|stats| stats.message_bound_limited > 0),
        })
        .or_else(|| {
            (!protocol.channels.is_empty()).then_some(fsl_replay::ConformanceMessageBoundOutput {
                value: max_messages.unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND),
                reached: record.limit_reached.is_some_and(|limit| {
                    limit.limit == fsl_replay::ModelCheckLimit::ProtocolMaxMessages
                }) || record
                    .exploration
                    .is_some_and(|stats| stats.message_bound_limited > 0),
            })
        });
    let terminal = record
        .into_terminal(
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
                        .controls
                        .iter()
                        .filter(|control| {
                            matches!(
                                control.kind,
                                filament_semantic_value::protocol::ProtocolNodeKind::Case
                                    | filament_semantic_value::protocol::ProtocolNodeKind::Branch
                            )
                        })
                        .map(|control| {
                            serde_json::json!({
                                "kind": "branch",
                                "node": format!("{}::{}", protocol.name, control.path.join("::")),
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

/// What the pending-delivery search found.
#[derive(Debug)]
enum PendingFinish {
    /// A state offering `finish` with a delivery pending.
    Found(Box<TemporalCounterexample<ProtocolTransition>>),
    /// No such state in the protocol system.
    Absent,
    /// A limit or a cancellation ended the search before it covered the
    /// protocol system.
    Cut {
        cause: fsl_replay::IncompleteCause,
        limit: Option<fsl_replay::ReachedLimit>,
    },
}

/// Why the pending-delivery search could not go on.
#[derive(Debug)]
enum PendingFinishError {
    Expansion(ExpansionStop),
    Initial(Box<ProtocolRefusal>),
    Key(EncodingRefusal),
}

impl PendingFinishError {
    /// The item's refusal, with the codes the model check gives the same
    /// failure.
    #[implements("FR-896-AC-13")]
    fn into_refusal(self) -> crate::analyze::Refusal {
        use crate::model_check::ModelCheckRefusal;
        match self {
            Self::Expansion(stop) => crate::analyze::items::native_construction(stop),
            Self::Initial(refusal) => {
                crate::analyze::items::model_refusal(ModelCheckRefusal::Protocol(*refusal))
            }
            Self::Key(refusal) => {
                crate::analyze::items::model_refusal(ModelCheckRefusal::Encoding(refusal))
            }
        }
    }
}

fn pending_finish_counterexample(
    subject: &ProtocolSubject<'_>,
    limits: fsl_replay::ModelCheckLimits,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    cancel: &Cancel,
) -> Result<PendingFinish, PendingFinishError> {
    let live = live_instance_bound(max_live_instances);
    let Ok(model) = ModelSystem::new(subject.model.simulation.clone()) else {
        return Ok(PendingFinish::Absent);
    };
    let message_bound =
        max_messages.unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND);
    match SubjectMemory::of(&subject.memory, None, None) {
        SubjectMemory::Sc => {
            let Ok(system) = conformance_system(model, subject, Sc) else {
                return Ok(PendingFinish::Absent);
            };
            let system = system
                .with_channel_message_bound(message_bound)
                .with_max_live_instances(live);
            pending_finish_in::<Sc>(&system, limits, cancel)
        }
        SubjectMemory::Tso(memory) => {
            let Ok(system) = conformance_system(model, subject, memory) else {
                return Ok(PendingFinish::Absent);
            };
            let system = system
                .with_channel_message_bound(message_bound)
                .with_max_live_instances(live);
            pending_finish_in::<Tso>(&system, limits, cancel)
        }
        SubjectMemory::Ra(memory) => {
            let channel_bound = memory.max_messages();
            let Ok(system) = conformance_system(model, subject, memory) else {
                return Ok(PendingFinish::Absent);
            };
            let system = system
                .with_channel_message_bound(channel_bound)
                .with_max_live_instances(live);
            pending_finish_in::<Ra>(&system, limits, cancel)
        }
    }
}

#[implements("FR-896-AC-7")]
fn conformance_system<'a, M: fsl_eval::simulation::protocol::MemoryModel>(
    model: ModelSystem<'a>,
    subject: &'a ProtocolSubject<'a>,
    memory: M,
) -> Result<ProtocolSystem<'a, M>, ProtocolRefusal> {
    match subject
        .model
        .simulation
        .input
        .protocol_definition(&subject.protocol)
    {
        Some(fsl_eval::simulation::model::ProtocolDefinition::Source(_)) => {
            ProtocolSystem::new(model, subject, memory)
        }
        Some(fsl_eval::simulation::model::ProtocolDefinition::Package(_)) => {
            ProtocolSystem::new_package(model, subject, memory)
        }
        None => Err(ProtocolRefusal::UnknownProtocol {
            protocol: subject.protocol.clone(),
        }),
    }
}

/// The first state, breadth first, that offers `finish` while an
/// exactly-once-premise delivery is pending, as a deadlock counterexample.
///
/// # Errors
///
/// [`PendingFinishError`] for the first initial state it cannot construct,
/// or state it cannot key or expand.
#[implements("FR-896-AC-13", "FR-896-AC-14")]
fn pending_finish_in<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    limits: fsl_replay::ModelCheckLimits,
    cancel: &Cancel,
) -> Result<PendingFinish, PendingFinishError> {
    use std::collections::{BTreeSet, VecDeque};

    struct Pending<M: fsl_eval::simulation::protocol::MemoryModel> {
        initial_state: usize,
        state: fsl_eval::simulation::protocol::ProtocolState<M>,
        prefix: Vec<fsl_replay::ModelStep<ProtocolTransition>>,
    }

    let mut queue = VecDeque::new();
    let mut seen = BTreeSet::new();
    for (initial_state, state) in system.initial_iter().enumerate() {
        let state = state.map_err(|refusal| PendingFinishError::Initial(Box::new(refusal)))?;
        let (bytes, _) = system.state_key(&state).map_err(PendingFinishError::Key)?;
        if seen.insert((initial_state, bytes)) {
            queue.push_back(Pending {
                initial_state,
                state,
                prefix: Vec::new(),
            });
        }
    }
    let max_states = u64::try_from(limits.limits.max_states).unwrap_or(u64::MAX);
    let max_transitions = u64::try_from(limits.limits.max_transitions).unwrap_or(u64::MAX);
    let reached = |limit, value| PendingFinish::Cut {
        cause: fsl_replay::IncompleteCause::ResourceExhausted,
        limit: Some(fsl_replay::ReachedLimit { limit, value }),
    };
    let mut expanded = 0_u64;
    let mut transitions = 0_u64;
    while let Some(Pending {
        initial_state,
        state,
        prefix,
    }) = queue.pop_front()
    {
        if let Some(source) = cancel.cause() {
            return Ok(PendingFinish::Cut {
                cause: fsl_replay::IncompleteCause::Cancelled { source },
                limit: None,
            });
        }
        if expanded >= max_states {
            return Ok(reached(fsl_replay::ModelCheckLimit::MaxStates, max_states));
        }
        expanded += 1;
        let result = system.successors_bounded(&state);
        #[cfg(test)]
        let result =
            crate::model_check::scripted::apply(system.atom_state(&state).as_ref(), result);
        let (expansion, _) = result.map_err(PendingFinishError::Expansion)?;
        if system.has_pending_exactly_once_delivery(&state)
            && expansion
                .successors
                .iter()
                .any(|(transition, _)| transition.kind() == StepKind::Finish)
        {
            return Ok(PendingFinish::Found(Box::new(TemporalCounterexample {
                initial_state,
                prefix,
                over_binding: None,
                fairness: Vec::new(),
                kind: CounterexampleKind::Deadlock,
                lasso: None,
                blocked: Vec::new(),
                refinement: None,
                final_delay: None,
                closure_stutters: Vec::new(),
            })));
        }
        for (transition, next) in expansion.successors {
            if transitions >= max_transitions {
                return Ok(reached(
                    fsl_replay::ModelCheckLimit::MaxTransitions,
                    max_transitions,
                ));
            }
            transitions += 1;
            let (bytes, key) = system.state_key(&next).map_err(PendingFinishError::Key)?;
            if seen.insert((initial_state, bytes)) {
                let mut next_prefix = prefix.clone();
                next_prefix.push(fsl_replay::ModelStep {
                    transition,
                    post_state: key,
                    delay: None,
                });
                queue.push_back(Pending {
                    initial_state,
                    state: next,
                    prefix: next_prefix,
                });
            }
        }
    }
    Ok(PendingFinish::Absent)
}

/// The model check's outcome joined with the pending-delivery search's.
///
/// # Errors
///
/// The refusal of the search's [`PendingFinishError`], when the check found
/// no violation and would report the item as holding.
#[implements("FR-896-AC-13", "FR-896-AC-14")]
fn with_pending_finish(
    outcome: fsl_replay::ModelCheckOutcome<ProtocolTransition>,
    search: Result<PendingFinish, PendingFinishError>,
) -> Result<fsl_replay::ModelCheckOutcome<ProtocolTransition>, Box<crate::analyze::Refusal>> {
    use fsl_replay::ModelCheckOutcome as Outcome;
    let stats = outcome.stats();
    let holding = match &outcome {
        Outcome::Holds { .. }
        | Outcome::HoldsReduced { .. }
        | Outcome::FingerprintComplete { .. }
        | Outcome::BoundReached { .. } => true,
        Outcome::Reduction { .. }
        | Outcome::Memory { .. }
        | Outcome::RecoveryView { .. }
        | Outcome::Violated { .. }
        | Outcome::RefutedIgnoringConstraints { .. }
        | Outcome::Undecided { .. }
        | Outcome::Stopped { .. }
        | Outcome::StoppedShared { .. } => false,
    };
    match search {
        Ok(PendingFinish::Found(counterexample)) => Ok(Outcome::Violated {
            counterexample,
            stats,
        }),
        Ok(PendingFinish::Cut { cause, limit }) if holding => Ok(Outcome::Stopped {
            cause,
            limit,
            stats,
        }),
        Err(error) if holding => Err(Box::new(error.into_refusal())),
        Ok(PendingFinish::Cut { .. } | PendingFinish::Absent) | Err(_) => Ok(outcome),
    }
}

#[implements("FR-896-AC-11", "FR-255-AC-49")]
#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
)]
#[implements("FR-621-AC-37")]
fn every_behavior_result(
    index: fsl_foundation::RequestIndex,
    protocol: &super::recording_input::Protocol<'_>,
    form: &crate::analyze::TemporalItem,
    subject: fsl_eval::model_subject::ProtocolSubject<'_>,
    replay_subject: fsl_eval::model_subject::ProtocolSubject<'_>,
    certificate_subject: fsl_eval::model_subject::ProtocolSubject<'_>,
    scan_subject: fsl_eval::model_subject::ProtocolSubject<'_>,
    replay_limits: ReplayLimits,
    item_limits: fsl_replay::ModelCheckLimits,
    accounting: &mut AccountingCapture,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &Cancel,
) -> Result<crate::analyze::EngineReport, crate::analyze::AnalyzeRefusal> {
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
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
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
        limits: form.limits,
    };
    let Some(certificate) = crate::model_check::protocol_certificate_request(
        certificate_subject,
        &[],
        item,
        form.max_store_buffer,
        form.max_messages,
        form.max_live_instances,
        None,
    ) else {
        return Ok(internal_fault());
    };
    crate::analyze::accounting::update(accounting, |record| {
        record.set_limit(
            "max_candidates",
            request.subject.model.simulation.expansion.max_candidates,
        )?;
        record.set_limit(
            "max_states",
            u64::try_from(item_limits.limits.max_states)
                .map_err(|_| AccountingError::UnsafeCount)?,
        )?;
        record.set_limit(
            "max_transitions",
            u64::try_from(item_limits.limits.max_transitions)
                .map_err(|_| AccountingError::UnsafeCount)?,
        )?;
        record.set_limit("max_automaton_states", item_limits.max_automaton_states)
    });
    let outcome = match crate::model_check::check_protocol(request, cancel) {
        Ok(outcome) => outcome,
        Err(_) => return Ok(internal_fault()),
    };
    let run_stats = outcome.stats();
    let exactly_once = protocol.channels.iter().any(|channel| {
        channel.delivery == filament_semantic_value::protocol::ChannelDelivery::ExactlyOncePremise
    });
    let pending_delivery = if exactly_once {
        pending_finish_counterexample(
            &scan_subject,
            form.limits,
            form.max_messages,
            form.max_live_instances,
            cancel,
        )
    } else {
        Ok(PendingFinish::Absent)
    };
    let outcome = match with_pending_finish(outcome, pending_delivery) {
        Ok(outcome) => outcome,
        Err(refusal) => return Ok(crate::analyze::EngineReport::Refused(*refusal)),
    };
    let replay = |counterexample: &TemporalCounterexample<ProtocolTransition>,
                  _output_owner: &mut OutputAdmission| {
        match replay_protocol_counterexample_in(
            &replay_subject,
            counterexample,
            form.max_live_instances,
            replay_limits,
            cancel,
            &mut |reached| replay_accounting(accounting, replay_limits, reached),
        ) {
            Ok(ConformanceReplay::Reproduced) => Ok(fsl_replay::ModelTraceReplayResult {
                settlement: fsl_replay::ModelTraceSettlement::Reproduced {
                    value: fsl_replay::ModelTraceValue::Truth(false),
                    trace_position: None,
                },
                hints: Vec::new(),
                terminals: Default::default(),
            }),
            Err(refusal) if refusal.bound.is_some() => Err(fsl_replay::ReplayRefusal::Request(
                fsl_replay::ReplayRequestRefusal::BoundExceeded(
                    *refusal
                        .bound
                        .expect("the replay refusal guard retains the bound"),
                ),
            )),
            _ => {
                let refusal = counterexample
                    .prefix
                    .last()
                    .map(|step| fsl_replay::ModelTraceRefusal::ProtocolNotEnabled {
                        step: counterexample.prefix.len().saturating_sub(1),
                        transition: Box::new(step.transition.clone()),
                    })
                    .unwrap_or(fsl_replay::ModelTraceRefusal::InitialState {
                        index: counterexample.initial_state,
                        count: counterexample.initial_state,
                    });
                Err(fsl_replay::ReplayRefusal::ModelTrace(Box::new(refusal)))
            }
        }
    };
    let mut record = match fsl_replay::settle_protocol_check(
        outcome,
        &form.limits,
        &certificate,
        output_owner,
        cancel,
        replay,
    ) {
        Ok(record) => record,
        Err(stop) => {
            return Ok(crate::analyze::EngineReport::Refused(
                crate::analyze::model_settlement_refusal(stop)?,
            ))
        }
    };
    crate::analyze::accounting::update(accounting, |accounting| {
        crate::analyze::accounting::model_metadata(accounting, &record, output_owner)
    });
    // FR-896-AC-11: the closure check reads neither a requirement nor the
    // exactly-once-premise channel premise, so a proof over a protocol with
    // either is `uncertified`; FR-1052 then settles it by policy.
    let unchecked_premise = !protocol.requirements.is_empty() || exactly_once;
    if unchecked_premise {
        if matches!(&record.value, fsl_replay::TerminalValue::Shared(_))
            && matches!(
                record.value.native_value(),
                fsl_replay::TerminalValue::Proved { .. }
            )
        {
            return Err(crate::analyze::AnalyzeRefusal::ProtocolCertificationPhase(
                record,
            ));
        }
        if let fsl_replay::TerminalValue::Proved { certification, .. } = &mut record.value {
            *certification = fsl_replay::Certification::Uncertified;
        }
    }
    let counterexample = record.counterexample.as_ref().and_then(|counterexample| {
        let over = fsl_eval::simulation::protocol::over_reference(
            wire_simulation,
            &wire_protocol,
            &wire_over,
        )?;
        let subject = fsl_replay::outcome::ProtocolWire {
            protocol: wire_protocol,
            over,
            roles: wire_roles,
            capacities: wire_capacities,
            // FSpec FR-433: the instance budget the run used.
            max_live_instances: on_each.then(|| live_instance_bound(form.max_live_instances)),
        };
        fsl_replay::protocol_temporal_wire(counterexample, &subject, None).ok()
    });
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
#[derive(Clone, Debug, Eq, PartialEq)]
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
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{code:?}/{cause}: {detail}")]
pub struct ConformanceReplayRefusal {
    code: CatalogCode,
    cause: String,
    position: Option<usize>,
    detail: String,
    bound: Option<Box<fsl_replay::BoundExceeded>>,
    #[source]
    recording: Option<super::recording::RecordingRefusal>,
}

impl ConformanceReplayRefusal {
    fn invalid(detail: impl Into<String>, position: Option<usize>) -> Self {
        Self {
            code: CatalogCode::new("invalid_runtime_input", "invalid-value"),
            cause: "invalid-value".to_owned(),
            position,
            detail: detail.into(),
            bound: None,
            recording: None,
        }
    }

    /// The subject is over a package read from its bytes, whose recording
    /// assessment reads source forms the package route does not carry yet.
    fn package_route() -> Self {
        Self {
            code: CatalogCode::new("unknown_required_feature", "unsupported-feature"),
            cause: "unsupported-feature".to_owned(),
            position: None,
            detail: "the recording assessment reads source checked forms".to_owned(),
            bound: None,
            recording: None,
        }
    }

    #[implements("FR-255-AC-4")]
    fn limit(bound: fsl_replay::BoundExceeded) -> Self {
        let code = bound.catalog_code();
        Self {
            code,
            cause: code.cause().to_owned(),
            position: None,
            detail: bound.to_string(),
            bound: Some(Box::new(bound)),
            recording: None,
        }
    }

    #[implements("FR-531-AC-30")]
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
        }
    }

    /// The unchanged native denial, including its first unpaid charge and locus.
    #[implements("FR-531-AC-30")]
    pub fn native_join(&self) -> Option<&fsl_package::NativeJoinFailure> {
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
    fn catalog_fields(&self) -> Option<std::collections::BTreeMap<&'static str, String>> {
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
pub fn replay_counterexample(
    subject: &ProtocolSubject<'_>,
    counterexample: &ConformanceCounterexample,
    max_live_instances: Option<u64>,
    limits: ReplayLimits,
    cancel: &Cancel,
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<
        &super::recording_workflow_bindings::RecordingWorkflowBindings,
    >,
) -> Result<ConformanceReplay, ConformanceReplayRefusal> {
    let input = &subject.model.simulation.input;
    if matches!(counterexample, ConformanceCounterexample::Recording { .. })
        && input.source_package().is_none()
        && input.reference_budget().is_none()
    {
        return Err(ConformanceReplayRefusal::recording(
            super::recording::RecordingRefusal::unavailable(
                "the original package invocation has no native accounting authority",
            ),
        ));
    }
    replay_counterexample_in(
        subject,
        counterexample,
        max_live_instances,
        limits,
        cancel,
        &mut |_| {},
        selected_execution_instance,
        selected_workflow_bindings,
    )
}

fn replay_protocol_counterexample_in(
    subject: &ProtocolSubject<'_>,
    counterexample: &TemporalCounterexample<ProtocolTransition>,
    max_live_instances: Option<u64>,
    limits: ReplayLimits,
    cancel: &Cancel,
    capture: &mut dyn FnMut(bool),
) -> Result<ConformanceReplay, ConformanceReplayRefusal> {
    let bytes = counterexample.measured_bytes();
    replay_byte_limit(bytes, limits, capture).map_err(ConformanceReplayRefusal::limit)?;
    match SubjectMemory::of(&subject.memory, None, None) {
        SubjectMemory::Sc => {
            let model = ModelSystem::new(subject.model.simulation.clone()).map_err(|error| {
                ConformanceReplayRefusal::invalid(format!("model admission: {error:?}"), None)
            })?;
            let system = conformance_system(model, subject, Sc)
                .map_err(protocol_refusal)?
                .with_max_live_instances(live_instance_bound(max_live_instances));
            if replay_pending_finish(&system, counterexample) {
                Ok(ConformanceReplay::Reproduced)
            } else {
                replay_protocol(&system, counterexample, cancel)
            }
        }
        SubjectMemory::Tso(memory) => {
            let model = ModelSystem::new(subject.model.simulation.clone()).map_err(|error| {
                ConformanceReplayRefusal::invalid(format!("model admission: {error:?}"), None)
            })?;
            let system = conformance_system(model, subject, memory)
                .map_err(protocol_refusal)?
                .with_max_live_instances(live_instance_bound(max_live_instances));
            if replay_pending_finish(&system, counterexample) {
                Ok(ConformanceReplay::Reproduced)
            } else {
                replay_protocol(&system, counterexample, cancel)
            }
        }
        SubjectMemory::Ra(memory) => {
            let model = ModelSystem::new(subject.model.simulation.clone()).map_err(|error| {
                ConformanceReplayRefusal::invalid(format!("model admission: {error:?}"), None)
            })?;
            let system = conformance_system(model, subject, memory)
                .map_err(protocol_refusal)?
                .with_max_live_instances(live_instance_bound(max_live_instances));
            if replay_pending_finish(&system, counterexample) {
                Ok(ConformanceReplay::Reproduced)
            } else {
                replay_protocol(&system, counterexample, cancel)
            }
        }
    }
}
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[implements("FR-991-AC-4")]
fn replay_counterexample_in(
    subject: &ProtocolSubject<'_>,
    counterexample: &ConformanceCounterexample,
    max_live_instances: Option<u64>,
    limits: ReplayLimits,
    cancel: &Cancel,
    capture: &mut dyn FnMut(bool),
    selected_execution_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
    selected_workflow_bindings: Option<
        &super::recording_workflow_bindings::RecordingWorkflowBindings,
    >,
) -> Result<ConformanceReplay, ConformanceReplayRefusal> {
    match counterexample {
        ConformanceCounterexample::Protocol(counterexample) => replay_protocol_counterexample_in(
            subject,
            counterexample,
            max_live_instances,
            limits,
            cancel,
            capture,
        ),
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
                    None,
                    &subject.capacities,
                    &compensation_limits,
                    selected_execution_instance,
                    selected_workflow_bindings,
                    deciding_node,
                    cancel,
                )
                .map_err(ConformanceReplayRefusal::recording)?;
            let eligible_absence = assessment.absence_is_eligible();
            if assessment.global.label == "refuted"
                && assessment.trace_position == *trace_position
                && same_deciding_node
                && (trace_position.is_some() || eligible_absence)
            {
                Ok(ConformanceReplay::Reproduced)
            } else {
                Ok(ConformanceReplay::ReplayParity {
                    detail: format!(
                        "recording assessment was {} at {:?}, expected refuted at {:?} with the same checked target",
                        assessment.global.label, assessment.trace_position, trace_position
                    ),
                })
            }
        }
    }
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

fn replay_pending_finish<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    counterexample: &TemporalCounterexample<ProtocolTransition>,
) -> bool {
    if !matches!(counterexample.kind, CounterexampleKind::Deadlock) {
        return false;
    }
    let Ok(initial) = system.try_initial() else {
        return false;
    };
    let Some(mut state) = initial.into_iter().nth(counterexample.initial_state) else {
        return false;
    };
    for step in &counterexample.prefix {
        let Ok(expansion) = system.successors(&state) else {
            return false;
        };
        let Some((_, next)) = expansion.successors.into_iter().find(|(transition, next)| {
            if transition != &step.transition {
                return false;
            }
            system
                .state_key(next)
                .is_ok_and(|(_, key)| key == step.post_state)
        }) else {
            return false;
        };
        state = next;
    }
    let Ok(expansion) = system.successors(&state) else {
        return false;
    };
    system.has_pending_exactly_once_delivery(&state)
        && expansion
            .successors
            .iter()
            .any(|(transition, _)| transition.kind() == StepKind::Finish)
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
            output(serde_json::json!({"kind":"causal-order", "from":format!("{:?}",edge.from.node), "to":format!("{:?}",edge.to.node)}), "by-construction", verdict, cause.clone(), witness.clone())));
    }
    for control in &protocol.controls.controls {
        let class = match control.kind {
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
            let node = protocol.order_keys.subject(control.node)?;
            let subject = if enabledness {
                Subject::Enabledness(node)
            } else {
                Subject::Control(node)
            };
            rows.push((PublicationKey::new(subject, Occurrence::Static), output(
                serde_json::json!({"kind":kind,"node":format!("{}::{}",protocol.name,control.path.join("::"))}),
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
        rows.push((PublicationKey::new(Subject::Window { node, declaring }, Occurrence::Static),
            output(serde_json::json!({"kind":"window","node":format!("{:?}",awaited.node()),"clock":awaited.clock()}), "explored", verdict, cause.clone(), witness.clone())));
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
                serde_json::json!({"kind":"requirement","temporal":requirement.temporal}),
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
        &assessment,
        recording_identity,
        recording_output_plain,
        recording_output_plain,
        recording_output_plain,
        recording_output_plain,
        &mut |_, _| Ok(()),
    )
    .expect("the original plain recording projection serializes")
}

/// The wire results of a recording's obligations.
#[implements("FR-990-AC-7")]
#[implements("FR-990-AC-12", "FR-990-AC-13", "FR-990-AC-14")]
#[implements("FR-990-AC-15")]
#[implements("FSpec-FR-059-AC-8")]
#[implements("FR-990-AC-16")]
fn obligation_outputs(
    obligations: Vec<super::recording::RecordingObligation>,
) -> Vec<fsl_replay::ConformanceObligationOutput> {
    project_recording_obligations(
        &obligations,
        recording_output_plain,
        recording_output_plain,
        recording_output_plain,
        &mut |_, _| Ok(()),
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

/// Fund the existing raw recording publication before native prefix work can deny.
#[implements("FR-621-AC-42", "FSpec-FR-737-AC-10", "FSpec-FR-737-AC-12")]
pub(crate) fn recording_output_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    assessment: &super::recording::RecordingAssessment,
    recording_identity: &fsl_semantics::model::observation::DocumentRef,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<std::sync::Arc<ProtocolConformanceOutput>, super::recording::RecordingRefusal> {
    let mut admit = |kind, amount| {
        fsl_replay::protocol_analysis::admit_native_protocol_charge(
            system, original, cancel, kind, amount, locus,
        )
        .map_err(recording_output_native)
    };
    admit(
        filament_contract_model::NativeJoinChargeKind::Storage,
        (std::mem::size_of::<ProtocolConformanceOutput>() + 2 * std::mem::size_of::<usize>())
            as u128,
    )?;
    let output = project_recording_output(
        assessment,
        recording_identity,
        |value| {
            fsl_replay::project_native_protocol_output(system, original, cancel, value, locus)
                .map_err(recording_output_native)
        },
        |value| {
            fsl_replay::project_native_protocol_output(system, original, cancel, value, locus)
                .map_err(recording_output_native)
        },
        |value| {
            fsl_replay::project_native_protocol_output(system, original, cancel, value, locus)
                .map_err(recording_output_native)
        },
        |value| {
            fsl_replay::project_native_protocol_output(system, original, cancel, value, locus)
                .map_err(recording_output_native)
        },
        &mut admit,
    )?;
    Ok(std::sync::Arc::new(output))
}

#[allow(
    clippy::too_many_arguments,
    reason = "The original publication owner receives four exact closed encoders and original storage admission directly."
)]
#[implements("FR-621-AC-42")]
fn project_recording_output(
    assessment: &super::recording::RecordingAssessment,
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
    admit: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), super::recording::RecordingRefusal>,
) -> Result<ProtocolConformanceOutput, super::recording::RecordingRefusal> {
    let obligations =
        project_recording_obligations(&assessment.obligations, identity, witness, cause, admit)?;
    let mut premises = recording_output_vec(assessment.closure.premises.len(), admit)?;
    for original in &assessment.closure.premises {
        premises.push(premise(original)?);
    }
    Ok(ProtocolConformanceOutput {
        obligations,
        closure: fsl_replay::ConformanceClosureOutput {
            state: recording_output_text(&assessment.closure.state, admit)?,
            premises,
            producer: recording_output_text(assessment.closure.producer, admit)?,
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
    admit: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), super::recording::RecordingRefusal>,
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
    admit: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), super::recording::RecordingRefusal>,
) -> Result<String, super::recording::RecordingRefusal> {
    admit(
        filament_contract_model::NativeJoinChargeKind::Work,
        value.len() as u128,
    )?;
    admit(
        filament_contract_model::NativeJoinChargeKind::Storage,
        value.len() as u128,
    )?;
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
    admit: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), super::recording::RecordingRefusal>,
) -> Result<Vec<T>, super::recording::RecordingRefusal> {
    let bytes = count.checked_mul(std::mem::size_of::<T>()).ok_or_else(|| {
        recording_output_native(fsl_replay::NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
        ))
    })?;
    admit(
        filament_contract_model::NativeJoinChargeKind::Work,
        count as u128,
    )?;
    admit(
        filament_contract_model::NativeJoinChargeKind::Storage,
        bytes as u128,
    )?;
    let mut output = Vec::new();
    output
        .try_reserve_exact(count)
        .map_err(|_| recording_output_allocation(bytes))?;
    Ok(output)
}

fn recording_output_allocation(requested: usize) -> super::recording::RecordingRefusal {
    recording_output_native(fsl_replay::NativeProtocolPrefixRefusal::Key(
        fsl_eval::simulation::model::ModelKeyError::Encoding(
            fsl_eval::simulation::EncodingRefusal::Allocation { requested },
        ),
    ))
}

fn protocol_refusal(refusal: ProtocolRefusal) -> ConformanceReplayRefusal {
    ConformanceReplayRefusal::invalid(format!("protocol admission: {refusal:?}"), None)
}

fn replay_protocol<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    counterexample: &TemporalCounterexample<ProtocolTransition>,
    cancel: &Cancel,
) -> Result<ConformanceReplay, ConformanceReplayRefusal> {
    let mut state = system
        .try_initial()
        .map_err(protocol_refusal)?
        .into_iter()
        .nth(counterexample.initial_state)
        .ok_or_else(|| ConformanceReplayRefusal::invalid("initial state is out of range", None))?;
    for (position, step) in counterexample.prefix.iter().enumerate() {
        if cancel.tripped().is_some() {
            return Err(ConformanceReplayRefusal::invalid(
                "replay cancelled",
                Some(position),
            ));
        }
        let expansion = system.successors(&state).map_err(|error| {
            ConformanceReplayRefusal::invalid(format!("{error:?}"), Some(position))
        })?;
        let mut matched_identity = false;
        let mut next = None;
        for (transition, candidate) in expansion.successors {
            if transition != step.transition {
                continue;
            }
            matched_identity = true;
            let (_, key) = system.state_key(&candidate).map_err(|error| {
                ConformanceReplayRefusal::invalid(error.to_string(), Some(position))
            })?;
            if key == step.post_state {
                next = Some(candidate);
                break;
            }
        }
        state = next.ok_or_else(|| {
            let detail = if matched_identity {
                "transition reaches a different state"
            } else {
                "transition is not enabled at this position"
            };
            ConformanceReplayRefusal::invalid(detail, Some(position))
        })?;
    }
    if matches!(counterexample.kind, CounterexampleKind::Deadlock) {
        return if !system
            .successors(&state)
            .map_err(|error| {
                ConformanceReplayRefusal::invalid(
                    format!("{error:?}"),
                    Some(counterexample.prefix.len()),
                )
            })?
            .successors
            .is_empty()
        {
            Ok(ConformanceReplay::ReplayParity {
                detail: "the counterexample ends before a deadlock".to_owned(),
            })
        } else {
            Ok(ConformanceReplay::Reproduced)
        };
    }
    Ok(ConformanceReplay::ReplayParity {
        detail: "the counterexample refutation kind is not supported by this replay arm".to_owned(),
    })
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    /// FR-896-AC-13: a stopped expansion is the search's error with its
    /// cause; a holding check is refused with it, and a check that already
    /// reports a violation or a stop keeps its outcome.
    #[trace("TC-2532", "FR-896-AC-13")]
    #[test]
    fn a_stopped_pending_delivery_search_reports_its_cause() {
        use crate::model_check::scripted::{Script, Scripted};

        let document = crate::counter::symmetric_document();
        let package = crate::counter::package_with_profiles(
            &document,
            "profile p = \"filament.protocol.finite-global/v1\";\n",
            "protocol Flow using p over (input: M::Counter) on origin {\n\
                 role R on M::Counter;\n\
                 run sequence Main { event Started by R as (started: Boolean) { true }; }\n\
                 finish End as (outcome: Boolean) { true };\n\
             }\n",
        );
        let mut documents = crate::counter::Documents::new(document);
        let initial = vec![documents.start("pending-search", &[("a", 0)])];
        let model = crate::counter::subject(
            &package,
            &documents,
            initial,
            &["a"],
            crate::counter::UNLIMITED,
        );
        let subject = crate::protocol_analysis::protocol_subject_from_input(
            model,
            "Flow".to_owned(),
            fsl_eval::model_subject::ModelInstance {
                population: crate::counter::key("counters"),
                key: "a".to_owned(),
            },
            vec![fsl_eval::model_subject::RoleBinding {
                role: "R".to_owned(),
                model: crate::counter::PACKAGE.to_owned(),
            }],
            Vec::new(),
            Vec::new(),
        )
        .expect("the protocol subject builds");
        let search = || {
            pending_finish_counterexample(
                &subject,
                fsl_replay::ModelCheckLimits::default(),
                None,
                None,
                &Cancel::new(),
            )
        };
        assert!(matches!(search(), Ok(PendingFinish::Absent)));
        let check = || {
            crate::model_check::check_protocol(
                crate::model_check::ProtocolCheckRequest {
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    workers: 1,
                    subject: clone_protocol_subject(&subject),
                    temporal_clock_selections: &[],
                    item: fsl_replay::ModelCheckItem::DeadlockFreedom,
                    constraint: None,
                    max_depth: None,
                    max_store_buffer: None,
                    max_messages: None,
                    ignore_memory_constraints: false,
                    max_live_instances: None,
                    limits: fsl_replay::ModelCheckLimits::default(),
                },
                &Cancel::new(),
            )
            .expect("the protocol checks")
        };
        let holds = check();
        assert!(matches!(holds, fsl_replay::ModelCheckOutcome::Holds { .. }));
        let stats = holds.stats();

        let stop = ExpansionStop::allocation(64);
        let _scripted = Scripted::install(move |_| Some(Script::Stop(stop)));
        assert!(matches!(
            search(),
            Err(PendingFinishError::Expansion(found)) if found == stop
        ));
        let refused = |outcome, search| {
            let refusal = with_pending_finish(outcome, search).expect_err("no holding verdict");
            assert!(matches!(
                *refusal,
                crate::analyze::Refusal::Allocation { requested: 64, .. }
            ));
        };
        refused(holds, search());
        let bounded = || fsl_replay::ModelCheckOutcome::BoundReached { depth: 1, stats };
        refused(bounded(), search());

        let violated = fsl_replay::ModelCheckOutcome::Violated {
            counterexample: Box::new(TemporalCounterexample {
                initial_state: 0,
                prefix: Vec::new(),
                over_binding: None,
                fairness: Vec::new(),
                kind: CounterexampleKind::Deadlock,
                lasso: None,
                blocked: Vec::new(),
                refinement: None,
                final_delay: None,
                closure_stutters: Vec::new(),
            }),
            stats,
        };
        assert!(matches!(
            with_pending_finish(violated, search()),
            Ok(fsl_replay::ModelCheckOutcome::Violated { .. })
        ));
        let stopped = fsl_replay::ModelCheckOutcome::Stopped {
            cause: fsl_replay::IncompleteCause::ResourceExhausted,
            limit: None,
            stats,
        };
        assert!(matches!(
            with_pending_finish(stopped, search()),
            Ok(fsl_replay::ModelCheckOutcome::Stopped { .. })
        ));

        // A cancellation that ends the search leaves no holding verdict.
        let cancel = Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let cut = pending_finish_counterexample(
            &subject,
            fsl_replay::ModelCheckLimits::default(),
            None,
            None,
            &cancel,
        );
        assert!(matches!(
            with_pending_finish(bounded(), cut),
            Ok(fsl_replay::ModelCheckOutcome::Stopped {
                cause: fsl_replay::IncompleteCause::Cancelled { .. },
                limit: None,
                ..
            })
        ));
    }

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
        let output = recording_output(
            super::super::recording::RecordingAssessment {
                obligations: vec![super::super::recording::RecordingObligation {
                    publication_key: super::super::obligation_order::PublicationKey::new(
                        super::super::obligation_order::Subject::Enabledness(
                            super::super::obligation_order::NodeSubject {
                                anchor: filament_exact::NodeKey::new(
                                    "fixture",
                                    vec![filament_exact::PathSegment::Text("Ship".to_owned())],
                                    0,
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
                closure: super::super::recording::RecordingClosure {
                    state: "open".to_owned(),
                    premises: Vec::new(),
                    producer: "recording",
                },
                facts: Vec::new(),
                global: super::super::recording::RecordingGlobalResult {
                    label: "refuted".to_owned(),
                    basis: "violation".to_owned(),
                    complete: false,
                    cause: Some("violation".to_owned()),
                },
                trace_position: Some(3),
                decisive_obligation: None,
                closure_scope_complete: false,
                decisive_finish_absence: false,
                native: None,
                safe_output: None,
            },
            &fsl_semantics::model::observation::DocumentRef {
                authority: "test".to_owned(),
                identity: "recording".to_owned(),
            },
        );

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
