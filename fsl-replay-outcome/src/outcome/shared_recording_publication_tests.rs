// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use ix_trace_rs::trace;
use serde_json::json;
use std::sync::Arc;

// These are existing wire-owner values for representation checks. They
// establish no native coverage, provenance or summary eligibility.
fn raw() -> Arc<RecordingConformanceOutput> {
    Arc::new(RecordingConformanceOutput {
        obligations: vec![ConformanceObligationOutput {
            obligation: json!({"kind":"compensation","node":"Pay::Refund"}),
            verdict: "satisfied".into(),
            cause: None,
            basis: "observed".into(),
            witness: Some(json!([1, 4, 5])),
            attempt_outcomes: Some(vec![ConformanceAttemptOutcomeOutput {
                observation: 4,
                outcome: "successful".into(),
            }]),
            violations: vec![],
            awaiting: vec![],
        }],
        closure: ConformanceClosureOutput {
            state: "open".into(),
            premises: vec![],
            producer: "recording".into(),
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
    })
}

/// The same rows as an item's ordinary conformance members.
fn ordinary_rows() -> ProtocolConformanceOutput {
    Arc::try_unwrap(raw())
        .expect("the fixture owns its rows")
        .into_ordinary()
}

fn summaries() -> Arc<Vec<ConformanceInstanceRecoveryOutput>> {
    Arc::new(vec![ConformanceInstanceRecoveryOutput {
        instance: fsl_foundation::WorkflowInstanceKey::try_new(
            "test/runtime".into(),
            vec![0, 255, 128],
        )
        .unwrap(),
        outcome: ConformanceRecoveryOutcome::Recovered,
    }])
}

#[test]
#[trace("FR-990-AC-19", "FR-1052-AC-9")]
fn shared_prefix_publication_borrows_original_rows_and_matches_ordinary_proof_policy() {
    let raw_output = raw();
    let summaries = summaries();
    let terminal = TerminalRecord::proved(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("test"),
        1,
    );
    let prefix = SharedConformancePrefixOutput::from_terminal(
        6,
        Arc::clone(&raw_output),
        &terminal,
        None,
        None,
        Some(Arc::clone(&summaries)),
    )
    .unwrap();
    assert!(Arc::ptr_eq(&prefix.raw, &raw_output));
    assert!(Arc::ptr_eq(prefix.summaries.as_ref().unwrap(), &summaries));
    let ordinary_prefix = ConformancePrefixOutput {
        observations: 6,
        label: "proved".into(),
        obligations: raw_output.obligations.clone(),
        cause: None,
        diagnostic: None,
        instance_recovery: Some(summaries.as_ref().clone()),
    };
    assert_eq!(
        serde_json::to_value(&prefix).unwrap(),
        serde_json::to_value(&ordinary_prefix).unwrap()
    );
    let global = ConformanceGlobalOutput {
        label: "proved".into(),
        basis: "closed-scope".into(),
        complete: true,
        cause: None,
    };
    let mut shared = SharedRecordingOutput::try_new(Arc::clone(&raw_output))
        .unwrap()
        .with_complete_metadata(Arc::new(global.clone()), Arc::clone(&summaries))
        .with_prefixes(Arc::new(vec![prefix]));
    assert!(std::ptr::eq(
        shared.prefixes().unwrap()[0].output(),
        raw_output.as_ref()
    ));
    let mut ordinary = ordinary_rows();
    ordinary.global = Some(global);
    ordinary.instance_recovery = Some(summaries.as_ref().clone());
    ordinary.prefixes = Some(vec![ordinary_prefix]);
    assert_eq!(
        serde_json::to_value(&shared).unwrap(),
        serde_json::to_value(&ordinary).unwrap()
    );
    shared.withhold_proofs();
    ordinary.withhold_proofs();
    assert_eq!(
        serde_json::to_value(&shared).unwrap(),
        serde_json::to_value(&ordinary).unwrap()
    );
    assert_eq!(shared.global_label(), Some("inconclusive"));
    assert_eq!(shared.global_basis(), Some("unsettled"));
    assert_eq!(shared.global_complete(), Some(false));
    assert_eq!(shared.global_cause(), Some(PROOF_NOT_CERTIFIED_KIND));
    assert_eq!(
        serde_json::to_value(shared.raw_only()).unwrap(),
        serde_json::to_value(raw_output.as_ref()).unwrap()
    );
}

#[test]
#[trace("FR-990-AC-19")]
fn shared_prefix_uses_original_disposition_and_rejects_contradictory_summary_metadata() {
    let raw = raw();
    let catalog = filament_semantic_value::catalog::CatalogCode::new(
        "invalid_runtime_input",
        "invalid-value",
    );
    let detail = json!({"member":"recording.lifecycle"})
        .as_object()
        .unwrap()
        .clone();
    let terminal =
        TerminalRecord::disposition_invalid_request(RequestIndex::new(0), catalog, detail.clone());
    let diagnostic = diagnostic::item_diagnostic(
        catalog.code(),
        catalog.cause(),
        ItemDiagnosticDetail::Ordinary(detail),
    );
    let prefix = SharedConformancePrefixOutput::from_terminal(
        3,
        Arc::clone(&raw),
        &terminal,
        Some(Box::new(ItemCause::kind(
            fsl_replay_base::proof_result::ProofRefusalCause::InvalidInput.as_str(),
        ))),
        Some(diagnostic.clone()),
        None,
    )
    .unwrap();
    let wire = serde_json::to_value(&prefix).unwrap();
    assert!(wire.get("label").is_none());
    assert!(wire.get("cause").is_none());
    assert!(wire.get("instance_recovery").is_none());
    assert_eq!(
        wire["diagnostic"],
        serde_json::to_value(&diagnostic).unwrap()
    );
    assert_eq!(
        wire["obligations"],
        serde_json::to_value(&raw.obligations).unwrap()
    );
    assert!(SharedConformancePrefixOutput::from_terminal(
        3,
        raw,
        &terminal,
        None,
        Some(diagnostic),
        Some(summaries())
    )
    .is_none());

    let catalog = filament_semantic_value::catalog::CatalogCode::new(
        "invalid_runtime_input",
        "missing-member",
    );
    let terminal = TerminalRecord::declined_with(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("test"),
        fsl_replay_base::proof_result::ProofRefusalCause::IncompleteInput,
        fsl_replay_base::proof_result::DeclineCode::Fsl(Code::InvalidRuntimeInput),
        catalog,
    );
    let cause = Box::new(ItemCause {
        code: Some(Code::InvalidRuntimeInput.as_str().to_owned()),
        ..ItemCause::kind(
            fsl_replay_base::proof_result::ProofRefusalCause::IncompleteInput.as_str(),
        )
    });
    let diagnostic = diagnostic::item_diagnostic(
        catalog.code(),
        catalog.cause(),
        ItemDiagnosticDetail::Ordinary(serde_json::Map::new()),
    );
    let expected_cause = serde_json::to_value(&cause).unwrap();
    let expected_diagnostic = serde_json::to_value(&diagnostic).unwrap();
    let prefix = SharedConformancePrefixOutput::from_terminal(
        2,
        self::raw(),
        &terminal,
        Some(cause),
        Some(diagnostic),
        None,
    )
    .unwrap();
    let wire = serde_json::to_value(prefix).unwrap();
    assert_eq!(wire["label"], "declined");
    assert_eq!(wire["cause"], expected_cause);
    assert_eq!(wire["diagnostic"], expected_diagnostic);
    assert!(wire.get("instance_recovery").is_none());
    assert!(SharedConformancePrefixOutput::from_terminal(
        2,
        self::raw(),
        &terminal,
        None,
        None,
        Some(summaries()),
    )
    .is_none());
}

/// FR-990-AC-19: the exact bytes of the recording publication, plain, with its
/// supplements and with proofs withheld, and of every ordinary member.
#[test]
#[trace("FR-990-AC-19", "FR-1052-AC-9")]
fn conformance_publication_has_these_exact_bytes() {
    let text = |value: &dyn Fn() -> serde_json::Result<String>| value().unwrap();
    let raw_output = raw();
    let global = ConformanceGlobalOutput {
        label: "proved".into(),
        basis: "closed-scope".into(),
        complete: true,
        cause: None,
    };
    let terminal = TerminalRecord::proved(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("test"),
        1,
    );
    let prefix = SharedConformancePrefixOutput::from_terminal(
        6,
        Arc::clone(&raw_output),
        &terminal,
        None,
        None,
        Some(summaries()),
    )
    .unwrap();
    let mut shared = SharedRecordingOutput::try_new(Arc::clone(&raw_output))
        .unwrap()
        .with_complete_metadata(Arc::new(global.clone()), summaries())
        .with_prefixes(Arc::new(vec![prefix]));
    assert_eq!(
        text(&|| serde_json::to_string(raw_output.as_ref())),
        r#"{"obligations":[{"attempt_outcomes":[{"observation":4,"outcome":"successful"}],"obligation":{"kind":"compensation","node":"Pay::Refund"},"verdict":"satisfied","basis":"observed","witness":[1,4,5]}],"closure":{"state":"open","premises":[],"producer":"recording"},"recording":{"authority":"test","identity":"recording"}}"#
    );
    assert_eq!(
        text(&|| serde_json::to_string(&shared)),
        r#"{"obligations":[{"attempt_outcomes":[{"observation":4,"outcome":"successful"}],"obligation":{"kind":"compensation","node":"Pay::Refund"},"verdict":"satisfied","basis":"observed","witness":[1,4,5]}],"closure":{"state":"open","premises":[],"producer":"recording"},"global":{"label":"proved","basis":"closed-scope","complete":true},"instance_recovery":[{"instance":{"authority":"test/runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"recovered"}],"recording":{"authority":"test","identity":"recording"},"prefixes":[{"instance_recovery":[{"instance":{"authority":"test/runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"recovered"}],"observations":6,"label":"proved","obligations":[{"attempt_outcomes":[{"observation":4,"outcome":"successful"}],"obligation":{"kind":"compensation","node":"Pay::Refund"},"verdict":"satisfied","basis":"observed","witness":[1,4,5]}]}]}"#
    );
    shared.withhold_proofs();
    assert_eq!(
        text(&|| serde_json::to_string(&shared)),
        r#"{"obligations":[{"attempt_outcomes":[{"observation":4,"outcome":"successful"}],"obligation":{"kind":"compensation","node":"Pay::Refund"},"verdict":"satisfied","basis":"observed","witness":[1,4,5]}],"closure":{"state":"open","premises":[],"producer":"recording"},"global":{"label":"inconclusive","basis":"unsettled","complete":false,"cause":"proof-not-certified"},"instance_recovery":[{"instance":{"authority":"test/runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"recovered"}],"recording":{"authority":"test","identity":"recording"},"prefixes":[{"instance_recovery":[{"instance":{"authority":"test/runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"recovered"}],"observations":6,"label":"inconclusive","obligations":[{"attempt_outcomes":[{"observation":4,"outcome":"successful"}],"obligation":{"kind":"compensation","node":"Pay::Refund"},"verdict":"satisfied","basis":"observed","witness":[1,4,5]}]}]}"#
    );

    let mut ordinary = ordinary_rows();
    ordinary.global = Some(global);
    ordinary.instance_recovery = Some(summaries().as_ref().clone());
    ordinary.max_messages = Some(ConformanceMessageBoundOutput {
        value: 4,
        reached: true,
    });
    ordinary.projections = Some(vec![ConformanceProjectionOutput {
        role: "R".into(),
        label: "proved".into(),
        counterexample: None,
    }]);
    ordinary.replay = Some(ConformanceReplayOutput { reproduced: true });
    ordinary.prefixes = Some(vec![ConformancePrefixOutput {
        observations: 6,
        label: "proved".into(),
        obligations: Vec::new(),
        cause: None,
        diagnostic: None,
        instance_recovery: None,
    }]);
    assert_eq!(
        text(&|| serde_json::to_string(&ordinary)),
        r#"{"obligations":[{"attempt_outcomes":[{"observation":4,"outcome":"successful"}],"obligation":{"kind":"compensation","node":"Pay::Refund"},"verdict":"satisfied","basis":"observed","witness":[1,4,5]}],"closure":{"state":"open","premises":[],"producer":"recording"},"global":{"label":"proved","basis":"closed-scope","complete":true},"instance_recovery":[{"instance":{"authority":"test/runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"recovered"}],"max_messages":{"value":4,"reached":true},"projections":[{"role":"R","label":"proved"}],"recording":{"authority":"test","identity":"recording"},"replay":{"reproduced":true},"prefixes":[{"observations":6,"label":"proved","obligations":[]}]}"#
    );
    ordinary.withhold_proofs();
    assert_eq!(
        text(&|| serde_json::to_string(&ordinary)),
        r#"{"obligations":[{"attempt_outcomes":[{"observation":4,"outcome":"successful"}],"obligation":{"kind":"compensation","node":"Pay::Refund"},"verdict":"satisfied","basis":"observed","witness":[1,4,5]}],"closure":{"state":"open","premises":[],"producer":"recording"},"global":{"label":"inconclusive","basis":"unsettled","complete":false,"cause":"proof-not-certified"},"instance_recovery":[{"instance":{"authority":"test/runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"recovered"}],"max_messages":{"value":4,"reached":true},"projections":[{"role":"R","label":"inconclusive"}],"recording":{"authority":"test","identity":"recording"},"replay":{"reproduced":true},"prefixes":[{"observations":6,"label":"inconclusive","obligations":[]}]}"#
    );
}
