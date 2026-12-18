// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recording results the outcome writer produces and the complete document
//! reader admits.

use crate::outcome::read_outcome_document;
use crate::outcome::{read_recording_result_entry, OutcomeReadError, RecordingResultCause};
use fsl_replay_base::test_support::recording_result_entry as entry;
#[path = "../../../../fsl-replay-base/src/outcome/recording/refusal_fixture.rs"]
mod refusal_fixture;
use ix_trace_rs::trace;
use refusal_fixture::recording_result_refusal as refusal;
use serde_json::{json, Value};

fn native_item(
    terminal: &mut fsl_replay_settle::TerminalRecord,
    diagnostics: Vec<fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic>,
) -> Value {
    typed_item(terminal, diagnostics, true)
}

fn typed_item(
    terminal: &mut fsl_replay_settle::TerminalRecord,
    diagnostics: Vec<fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic>,
    nest_terminal_members: bool,
) -> Value {
    use crate::outcome::{
        ConformanceClosureOutput, ConformanceRecordingIdentity, OutcomeItem,
        ProtocolConformanceOutput,
    };
    let item = OutcomeItem::from_terminal(terminal)
        .with_outcome_diagnostics(diagnostics)
        .with_protocol_conformance(ProtocolConformanceOutput {
            obligations: Vec::new(),
            closure: ConformanceClosureOutput {
                state: "open".into(),
                producer: "recording".into(),
                premises: Vec::new(),
            },
            global: None,
            instance_recovery: None,
            max_messages: None,
            projections: None,
            recording: Some(ConformanceRecordingIdentity {
                authority: "test".into(),
                identity: "recording".into(),
            }),
            replay: None,
            prefixes: None,
        });
    let mut value = serde_json::to_value(item).expect("original typed item writes");
    if nest_terminal_members {
        // FR-621's native writer places these same terminal members in record.
        let mut record = value["record"]
            .as_object()
            .expect("typed settlement")
            .clone();
        for member in ["result", "cause", "diagnostic", "backend"] {
            if let Some(value) = value.as_object_mut().expect("typed item").remove(member) {
                record.insert(member.into(), value);
            }
        }
        value["record"] = Value::Object(record);
    }
    value
}

fn analyze_document(item: Value) -> Value {
    json!({"format": "filament-outcome/2", "accounting_policy": "filament.value.accounting/v2","operation":"analyze","last_stage":null,
        "category":item["category"],"items":[item],"diagnostics":[],"artifacts":[],"result":null,
        "aggregate":{"status":"incomplete","gaps":[]},"registry":[]})
}

#[trace("FR-990-AC-20", "FR-621-AC-42")]
#[test]
fn recording_identity_echo_without_result_payload_is_not_a_result_entry() {
    use fsl_foundation::diagnostic::CatalogCode;
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic;
    use fsl_replay_base::proof_result::{DeclineCode, ProofRefusalCause};
    use fsl_replay_settle::TerminalRecord;

    let identity = json!({
        "recording": {"authority": "test", "identity": "recording"}
    });
    let mut terminal = TerminalRecord::declined_with(
        RequestIndex::new(0),
        BackendId::new("fsl-analyze"),
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        CatalogCode::new("invalid_runtime_input", "invalid-value"),
    )
    .with_diagnostic_detail(serde_json::Map::new());
    let diagnostic = OutcomeDiagnostic::new(
        Some("invalid-value"),
        "invalid_runtime_input",
        None,
        "original request refused after recording identity admission",
    );
    let mut identity_item = native_item(&mut terminal, vec![diagnostic]);
    identity_item["recording"] = identity["recording"].clone();
    for member in [
        "obligations",
        "closure",
        "global",
        "max_messages",
        "projections",
        "replay",
        "prefixes",
        "instance_recovery",
    ] {
        identity_item
            .as_object_mut()
            .expect("native item")
            .remove(member);
    }
    read_recording_result_entry(&identity)
        .expect("identity-only refusal echo does not require result payload");
    let schema = crate::outcome::outcome_schema().expect("published outcome schema compiles");
    assert!(schema.is_valid(&analyze_document(identity_item)));

    let mut partial = identity;
    partial["obligations"] = json!([]);
    match read_recording_result_entry(&partial)
        .expect_err("any result payload requires the complete recording shape")
    {
        OutcomeReadError::Recording {
            cause,
            pointer,
            locus,
        } => {
            assert_eq!(cause, RecordingResultCause::MissingMember);
            assert_eq!(pointer, "/closure");
            assert!(locus.is_empty());
        }
        error => panic!("expected recording shape error, got {error}"),
    }
}

fn evidence_item(selection: bool) -> Value {
    use fsl_foundation::diagnostic::CatalogCode;
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::outcome::{diagnostic::OutcomeDiagnostic, locus::OutcomeLocus};
    use fsl_replay_base::proof_result::{DeclineCode, ProofRefusalCause};
    use fsl_replay_settle::TerminalRecord;
    let pointer = if selection {
        "/request/items/0/recording/selection"
    } else {
        "/observations/0/lifecycle"
    };
    let code = if selection {
        "invalid-request"
    } else {
        "invalid_runtime_input"
    };
    let detail = if selection {
        json!({"member":pointer})
    } else {
        json!({"pointer":pointer})
    }
    .as_object()
    .expect("details")
    .clone();
    let mut terminal = if selection {
        TerminalRecord::disposition_invalid_request(
            RequestIndex::new(0),
            CatalogCode::new(code, "invalid-value"),
            detail.clone(),
        )
    } else {
        TerminalRecord::declined_with(
            RequestIndex::new(0),
            BackendId::new("fsl-analyze"),
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new(code, "invalid-value"),
        )
        .with_diagnostic_detail(detail.clone())
    };
    let diagnostic = OutcomeDiagnostic::new(
        Some("invalid-value"),
        code,
        Some(OutcomeLocus::Document {
            document: if selection {
                None
            } else {
                Some(
                    fsl_foundation::source::provenance::RawSourceRef::new("test", "recording")
                        .expect("identity"),
                )
            },
            path: Some(
                if selection {
                    "invocation.json"
                } else {
                    "recording.json"
                }
                .into(),
            ),
            pointer: pointer.into(),
            object: None,
            member: None,
        }),
        "original lifecycle input refused",
    )
    .with_details(Some(detail));
    native_item(&mut terminal, vec![diagnostic])
}

#[trace("FR-990-AC-20", "FR-621-AC-38")]
#[test]
fn recording_lifecycle_evidence_uses_nested_terminal_and_exact_document_correlation() {
    for selection in [false, true] {
        let item = evidence_item(selection);
        read_recording_result_entry(&item).expect("carrying diagnostic establishes shape only");
        let document = analyze_document(item.clone());
        let owned = crate::outcome::read_outcome_document_owned(document.clone())
            .expect("already materialized values use the same semantic phase");
        assert_eq!(owned.items()[0], item);
        let bytes = serde_json::to_vec(&document).expect("valid envelope writes");
        let read = read_outcome_document(&bytes).expect("native nested terminal shares classifier");
        assert_eq!(read.items()[0], item);
        if !selection {
            let schema = crate::outcome::outcome_schema().expect("published schema compiles");
            let mut changed = document.clone();
            changed["items"][0]["diagnostics"][0]["details"]["extra"] = json!(true);
            assert!(!schema.is_valid(&changed), "pointer detail stays closed");
            changed = document.clone();
            changed["items"][0]["diagnostics"][0]["code"] = json!("runtime_invariant");
            assert!(
                !schema.is_valid(&changed),
                "pointer detail needs its catalog"
            );
            changed = document.clone();
            changed["items"][0]["diagnostics"][0]["locus"]["document"] = Value::Null;
            assert!(
                !schema.is_valid(&changed),
                "recording pointer needs a Document reference"
            );
            let mut changed = item.clone();
            changed["record"]["diagnostic"]["detail"]["pointer"] = json!("/foreign");
            changed["diagnostics"][0]["details"]["pointer"] = json!("/foreign");
            refusal(
                &changed,
                RecordingResultCause::InvalidValue,
                "/diagnostics/0/locus/pointer",
            );
        }
        let mut changed = item.clone();
        let mut prefix =
            json!({"observations":0,"obligations":[],"diagnostic":item["record"]["diagnostic"]});
        if !selection {
            prefix["label"] = item["record"]["result"].clone();
            prefix["cause"] = item["record"]["cause"].clone();
        }
        changed["prefixes"] = json!([prefix]);
        read_recording_result_entry(&changed)
            .expect("prefix borrows same original diagnostic correlation");
        changed["prefixes"][0]["instance_recovery"] = json!([]);
        refusal(
            &changed,
            RecordingResultCause::InvalidValue,
            "/prefixes/0/instance_recovery",
        );
        changed = item.clone();
        changed["diagnostics"][0]["locus"]["document"] =
            json!({"authority":"test","identity":"foreign"});
        refusal(
            &changed,
            RecordingResultCause::InvalidValue,
            "/diagnostics/0/locus/document",
        );
        changed = item.clone();
        changed["diagnostics"][0]["details"] = json!({"member":"/foreign"});
        refusal(
            &changed,
            RecordingResultCause::InvalidValue,
            "/diagnostics/0/details",
        );
        changed = item.clone();
        changed["diagnostics"][0]["locus"]["pointer"] = json!("/bad~pointer");
        refusal(
            &changed,
            RecordingResultCause::InvalidValue,
            "/diagnostics/0/locus/pointer",
        );
        changed = item.clone();
        changed.as_object_mut().expect("item").remove("diagnostics");
        refusal(
            &changed,
            RecordingResultCause::MissingMember,
            "/diagnostics",
        );
        changed = item.clone();
        changed["instance_recovery"] = json!([]);
        refusal(
            &changed,
            RecordingResultCause::InvalidValue,
            "/instance_recovery",
        );
        if selection {
            let mut absent_document = item.clone();
            absent_document["diagnostics"][0]["locus"]
                .as_object_mut()
                .expect("Document locus")
                .remove("document");
            read_outcome_document(
                &serde_json::to_vec(&analyze_document(absent_document)).expect("document writes"),
            )
            .expect("selection's absent Document reference has the same None applicability");
            assert!(item["record"].get("result").is_none());
            assert!(item["record"].get("cause").is_none());
            changed = item.clone();
            changed["record"]["diagnostic"]["detail"]["member"] =
                json!("/request/items/1/recording/selection");
            changed["diagnostics"][0]["details"] =
                changed["record"]["diagnostic"]["detail"].clone();
            refusal(
                &changed,
                RecordingResultCause::InvalidValue,
                "/record/diagnostic/detail/member",
            );
        }
        let mut duplicated = document;
        duplicated["items"][0]["record"]["recording"] = item["recording"].clone();
        duplicated["items"][0]["record"]["closure"] = item["closure"].clone();
        duplicated["items"][0]["record"]["obligations"] = item["obligations"].clone();
        read_outcome_document(&serde_json::to_vec(&duplicated).expect("duplicate payload writes"))
            .expect("duplicated terminal borrows original carrying diagnostics");
        duplicated["items"][0]["record"]["global"] =
            json!({"label":"proved","basis":"recording","complete":true});
        match read_outcome_document(&serde_json::to_vec(&duplicated).expect("mutant writes"))
            .expect_err("typed duplicate refusal precedes schema")
        {
            OutcomeReadError::Recording {
                cause,
                pointer,
                locus,
            } => {
                assert_eq!(cause, RecordingResultCause::InvalidValue);
                assert_eq!(pointer, "/global");
                assert_eq!(locus, "/items/0/record");
            }
            error => panic!("typed recording error expected: {error}"),
        }
    }
}

#[trace("FR-990-AC-20", "FR-621-AC-42")]
#[test]
fn recording_disposition_serializes_its_diagnostic_in_the_record_and_reads_back() {
    use fsl_replay_base::outcome::locus::OutcomeLocus;
    let pointer = "/request/items/0/recording/selection";
    let mut terminal = fsl_replay_settle::TerminalRecord::disposition_invalid_request(
        fsl_foundation::RequestIndex::new(0),
        fsl_foundation::diagnostic::CatalogCode::new("invalid-request", "invalid-value"),
        [("member".to_owned(), json!(pointer))]
            .into_iter()
            .collect(),
    );
    let diagnostic = fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic::new(
        Some("invalid-value"),
        "invalid-request",
        Some(OutcomeLocus::Document {
            document: None,
            path: Some("invocation.json".into()),
            pointer: pointer.into(),
            object: None,
            member: None,
        }),
        "recording selection refused",
    )
    .with_details(Some(
        json!({"member":pointer})
            .as_object()
            .expect("diagnostic details")
            .clone(),
    ));
    let item = typed_item(&mut terminal, vec![diagnostic], false);
    assert_eq!(
        item.pointer("/record/diagnostic/code"),
        Some(&json!("invalid-request")),
        "the record's terminal diagnostic must match the item projection"
    );
    read_recording_result_entry(&item)
        .expect("the exact producer-shaped recording disposition parses");

    // The item holds the terminal here; its record still carries no proof.
    for member in ["witness", "certificate", "basis", "evidence"] {
        let mut changed = item.clone();
        changed["record"][member] = json!([]);
        refusal(
            &changed,
            RecordingResultCause::InvalidValue,
            &format!("/record/{member}"),
        );
    }
}

#[trace("FR-990-AC-19", "FR-990-AC-20", "FR-621-AC-38")]
#[test]
fn recording_finite_native_stop_shapes_retain_actual_terminal_and_require_context_for_accounting_omission(
) {
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::proof_result::{DeclineCode, ProofRefusalCause};
    use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit};
    use fsl_replay_settle::TerminalRecord;

    use fsl_foundation::diagnostic::CatalogCode;
    let backend = || BackendId::new("fsl-analyze");
    let terminal = |cause| TerminalRecord::incomplete(RequestIndex::new(0), backend(), cause);
    let terminals = vec![
        terminal(IncompleteCause::Cancelled {
            source: filament_exact::CancelCause::Requested,
        }),
        terminal(IncompleteCause::Cancelled {
            source: filament_exact::CancelCause::Deadline,
        }),
        terminal(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::IdentityInputBytes,
            value: 17,
            required: None,
        }),
        TerminalRecord::allocation_failed(RequestIndex::new(0), backend(), 127),
        terminal(IncompleteCause::ResourceExhausted),
        TerminalRecord::declined_with(
            RequestIndex::new(0),
            backend(),
            ProofRefusalCause::Refused,
            DeclineCode::Fsl(fsl_foundation::Code::StageLimitExceeded),
            CatalogCode::new(
                "stage_limit_exceeded",
                fsl_foundation::Setting::IdentityInputBytes
                    .kind()
                    .catalog_cause(),
            ),
        ),
        TerminalRecord::failed_with(
            RequestIndex::new(0),
            backend(),
            CatalogCode::new("runtime_invariant", "established-invariant-broken"),
        ),
    ];
    for mut terminal in terminals {
        let item = native_item(&mut terminal, Vec::new());
        let document = analyze_document(item.clone());
        let read =
            read_outcome_document(&serde_json::to_vec(&document).expect("complete native frame"))
                .expect("finite original terminal shape");
        assert_eq!(read.items()[0]["record"], item["record"]);
        assert_eq!(read.items()[0]["accounting"], item["accounting"]);
        let mut omitted = item.clone();
        omitted.as_object_mut().expect("item").remove("accounting");
        refusal(&omitted, RecordingResultCause::MissingMember, "/accounting");
        let mut failure = analyze_document(omitted);
        failure["category"] = json!("refusal");
        failure["diagnostics"] = serde_json::to_value(vec![
            fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic::new(
                Some("invalid-value"),
                "invalid_result",
                None,
                "original contextual acquisition refused",
            )
            .with_details(Some(
                json!({"pointer":"/items/0/record","locus":""})
                    .as_object()
                    .expect("details")
                    .clone(),
            )),
        ])
        .expect("original diagnostic writes");
        let admitted =
            read_outcome_document(&serde_json::to_vec(&failure).expect("failure frame writes"))
                .expect("failure display shape admits absence, without asserting actual Err");
        assert!(admitted.accounting(0).is_none());
        assert_eq!(admitted.items()[0]["record"], item["record"]);
        failure["items"][0]["accounting"] = Value::Null;
        assert!(
            read_outcome_document(&serde_json::to_vec(&failure).expect("mutant writes")).is_err()
        );
    }
    let mut complete_terminal = TerminalRecord::tested(RequestIndex::new(0), backend());
    let complete = native_item(&mut complete_terminal, Vec::new());
    refusal(
        &complete,
        RecordingResultCause::MissingMember,
        "/instance_recovery",
    );
    let mut ordinary = TerminalRecord::declined_with(
        RequestIndex::new(0),
        backend(),
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        CatalogCode::new("invalid_runtime_input", "invalid-value"),
    )
    .with_diagnostic_detail(serde_json::Map::new());
    let item = native_item(&mut ordinary, Vec::new());
    refusal(&item, RecordingResultCause::MissingMember, "/diagnostics");
}

#[trace("FR-621-AC-37", "FR-621-AC-38", "FR-621-AC-42", "FR-990-AC-20")]
#[test]
fn recording_acquisition_display_requires_exact_disposition_accounting_and_carrying_failure_frame()
{
    use fsl_foundation::diagnostic::CatalogCode;
    use fsl_foundation::RequestIndex;
    use fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic;
    use fsl_replay_settle::TerminalRecord;
    let detail = json!({"pointer":"/obligations/0/bad~0~1member","locus":"/items/0"})
        .as_object()
        .expect("original read details")
        .clone();
    let mut terminal = TerminalRecord::disposition_invalid_request(
        RequestIndex::new(0),
        CatalogCode::new("invalid_result", "unknown-member"),
        detail.clone(),
    );
    let mut item = native_item(&mut terminal, Vec::new());
    // FR-621: a disposition record carries its FR-272 diagnostic.
    item["diagnostic"] = item["record"]["diagnostic"].clone();
    assert_eq!(
        item["record"],
        json!({"settled_by":"disposition", "diagnostic": item["diagnostic"]})
    );
    assert_eq!(
        item["accounting"],
        json!({"request_index":0,"settled_by":"disposition"})
    );
    let mut document = analyze_document(item.clone());
    document["diagnostics"] = serde_json::to_value(vec![OutcomeDiagnostic::new(
        Some("unknown-member"),
        "invalid_result",
        None,
        "the original acquisition refused",
    )
    .with_details(Some(detail))])
    .expect("actual read diagnostic writes");
    let admitted =
        read_outcome_document(&serde_json::to_vec(&document).expect("full frame writes"))
            .expect("exact Complete-owner failure display shape");
    assert_eq!(admitted.items()[0]["diagnostic"], item["diagnostic"]);
    assert_eq!(admitted.items()[0]["accounting"], item["accounting"]);
    for (member, value, pointer) in [
        (
            "tool",
            json!({"name":"fake","version":"1"}),
            "/accounting/tool",
        ),
        ("request_index", json!(1), "/accounting/request_index"),
        ("settled_by", json!("result"), "/accounting/settled_by"),
    ] {
        let mut changed = document.clone();
        changed["items"][0]["accounting"][member] = value;
        match read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes"))
            .expect_err("strict acquisition accounting")
        {
            OutcomeReadError::Recording {
                pointer: actual,
                locus,
                ..
            } => {
                assert_eq!(actual, pointer);
                assert_eq!(locus, "/items/0");
            }
            error => panic!("typed recording error expected: {error}"),
        }
    }
    let mut changed = document.clone();
    changed["items"][0]["diagnostic"]["detail"]["pointer"] = json!("/forged");
    changed["items"][0]["record"]["diagnostic"]["detail"]["pointer"] = json!("/forged");
    match read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes"))
        .expect_err("read detail must correlate")
    {
        OutcomeReadError::Recording { pointer, locus, .. } => {
            assert_eq!(pointer, "/diagnostic/detail/pointer");
            assert_eq!(locus, "/items/0");
        }
        error => panic!("typed recording error expected: {error}"),
    }
    changed = document.clone();
    changed["items"][0]
        .as_object_mut()
        .expect("item")
        .remove("accounting");
    assert!(read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes")).is_err());
    changed = document.clone();
    changed["items"][0]["backend"] = json!("forged-engine");
    assert!(read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes")).is_err());
    changed = document.clone();
    changed["diagnostics"] = json!([]);
    assert!(read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes")).is_err());
    changed = document.clone();
    changed["items"][0]["record"]
        .as_object_mut()
        .expect("record")
        .remove("diagnostic");
    assert!(
        read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes")).is_err(),
        "a disposition record without its diagnostic is not the display"
    );
    assert!(
        read_recording_result_entry(&item).is_err(),
        "a naked acquisition display cannot supply its carrying frame"
    );
}

fn unsupported_item() -> Value {
    use fsl_foundation::diagnostic::CatalogCode;
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_settle::TerminalRecord;
    let mut terminal = TerminalRecord::disposition_unsupported_by(
        RequestIndex::new(0),
        Some(BackendId::new("fsl-analyze")),
        CatalogCode::new("unsupported_construct", "not-yet-implemented"),
        serde_json::Map::new(),
    );
    native_item(&mut terminal, Vec::new())
}

#[trace("FR-990-AC-20")]
#[test]
fn recording_byte_reader_admits_an_unsupported_item_without_summaries() {
    let item = unsupported_item();
    assert_eq!(item["record"]["result"], "unsupported");
    assert!(item["record"].get("cause").is_none());
    let document = analyze_document(item.clone());
    read_outcome_document(&serde_json::to_vec(&document).expect("native frame"))
        .expect("the unsupported disposition omits global and recovery summaries");

    let mut changed = item.clone();
    changed["instance_recovery"] = json!([]);
    refusal(
        &changed,
        RecordingResultCause::InvalidValue,
        "/instance_recovery",
    );
    for (member, value) in [("code", "invalid_result"), ("cause", "invalid-value")] {
        let mut changed = item.clone();
        changed["record"]["diagnostic"][member] = json!(value);
        refusal(
            &changed,
            RecordingResultCause::MissingMember,
            "/instance_recovery",
        );
    }
    let mut changed = item;
    changed["record"]["settled_by"] = json!("result");
    refusal(
        &changed,
        RecordingResultCause::MissingMember,
        "/instance_recovery",
    );
}

#[trace("FR-990-AC-19", "FR-990-AC-20")]
#[test]
fn recording_byte_reader_admits_an_unsupported_prefix_without_summaries() {
    let mut item = unsupported_item();
    item["prefixes"] = json!([{
        "observations": 1,
        "label": "unsupported",
        "obligations": [],
        "diagnostic": item["record"]["diagnostic"].clone(),
    }]);
    read_outcome_document(
        &serde_json::to_vec(&analyze_document(item.clone())).expect("native frame"),
    )
    .expect("the unsupported prefix omits its summary");

    let mut changed = item.clone();
    changed["prefixes"][0]["instance_recovery"] = json!([]);
    refusal(
        &changed,
        RecordingResultCause::InvalidValue,
        "/prefixes/0/instance_recovery",
    );
    let mut changed = item.clone();
    changed["prefixes"][0]["diagnostic"]["cause"] = json!("invalid-value");
    refusal(
        &changed,
        RecordingResultCause::MissingMember,
        "/prefixes/0/instance_recovery",
    );
    let mut changed = item;
    changed["prefixes"][0]["label"] = json!("proved");
    refusal(
        &changed,
        RecordingResultCause::MissingMember,
        "/prefixes/0/instance_recovery",
    );
}

#[trace("FR-990-AC-16", "FR-990-AC-18")]
#[test]
fn complete_outcome_reader_preserves_entry_pointer_and_outer_locus_before_schema_and_accounting() {
    let mut item = entry();
    item["obligations"][0]
        .as_object_mut()
        .expect("row")
        .remove("witness");
    let bytes = serde_json::to_vec(&json!({"items":[item]})).expect("JSON bytes");
    match read_outcome_document(&bytes)
        .expect_err("typed contract precedes missing envelope/accounting")
    {
        OutcomeReadError::Recording {
            cause,
            pointer,
            locus,
        } => {
            assert_eq!(cause, RecordingResultCause::MissingMember);
            assert_eq!(pointer, "/obligations/0/witness");
            assert_eq!(locus, "/items/0");
        }
        error => panic!("expected typed contract error, got {error}"),
    }
    let duplicated = br#"{"items":[{"recording":{},"recording":{},"obligations":[]}] }"#;
    assert!(matches!(
        read_outcome_document(duplicated),
        Err(OutcomeReadError::Canonical(_))
    ));
}

#[trace("FR-990-AC-19")]
#[test]
fn incremental_prefix_omission_requires_its_own_native_incomplete_terminal() {
    use crate::outcome::ConformancePrefixOutput;
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_foundation::{BackendId, Code, RequestIndex};
    use fsl_replay_base::proof_result::{DeclineCode, ProofRefusalCause};
    use fsl_replay_settle::TerminalRecord;
    let prefix = || ConformancePrefixOutput {
        observations: 1,
        label: "inconclusive".to_owned(),
        obligations: Vec::new(),
        instance_recovery: None,
        cause: None,
        diagnostic: None,
    };
    let mut terminal = TerminalRecord::declined_with(
        RequestIndex::new(0),
        BackendId::new("fsl-analyze"),
        ProofRefusalCause::IncompleteInput,
        DeclineCode::Fsl(Code::InvalidRuntimeInput),
        CatalogCode::new("invalid_runtime_input", "missing-member"),
    )
    .with_diagnostic_detail(serde_json::Map::new());
    let projected = prefix()
        .with_incomplete_input(&mut terminal)
        .expect("actual native incomplete terminal");
    let wire = serde_json::to_value(projected).expect("prefix serializes");
    assert_eq!(wire["label"], "declined");
    assert_eq!(wire["cause"]["kind"], "incomplete-input");
    assert_eq!(wire["diagnostic"]["code"], "invalid_runtime_input");
    assert!(wire.get("instance_recovery").is_none());
    let mut tested = TerminalRecord::tested(RequestIndex::new(0), BackendId::new("fsl-analyze"));
    assert!(prefix().with_incomplete_input(&mut tested).is_none());
    let mut value = entry();
    value["prefixes"] = json!([wire]);
    read_recording_result_entry(&value)
        .expect("prefix's actual incomplete disposition permits omission");
    value["prefixes"][0]
        .as_object_mut()
        .expect("prefix")
        .remove("cause");
    refusal(
        &value,
        RecordingResultCause::MissingMember,
        "/prefixes/0/instance_recovery",
    );
}
