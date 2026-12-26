// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native correction ownership survives the public clause-item projection.

use super::*;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::progress::{ProgressClosure, ProgressCompleteness};
use fsl_replay_clause::spine::clause::{
    settle_correction, FiniteWindowPremises, FiniteWindowReport, FiniteWindowReportView,
};
use fsl_replay_spine::spine::evidence_ledger::{EvidenceKey, RunRelation};
use fsl_replay_spine::spine::{FiniteWindowAssessment, TemporalVerdict, TimestampedCover};
use ix_trace_rs::trace;

// Only the low-rank item's shape is under test here. The command integration
// test exercises the public edge writer of the complete document.
fn schema_frame(document: &OutcomeDocument) -> serde_json::Value {
    let mut wire = serde_json::json!({
        "format": "filament-outcome/1",
        "operation": document.operation(),
        "last_stage": document.last_stage(),
        "category": document.category().as_str(),
        "items": document.items(), "diagnostics": [], "artifacts": [], "result": null
    });
    if document.operation() == Operation::Analyze {
        wire["registry"] = serde_json::json!([]);
        wire["aggregate"] = serde_json::json!({"status":"incomplete","gaps":[]});
    }
    wire
}

fn original(clause: &str) -> ClauseRunReport {
    let mut report = ClauseRunReport {
        binding: None,
        disposition: ClauseDisposition::Temporal(TemporalVerdict::Holds),
        usage: Default::default(),
        basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
        witness: None,
        member_reads: Vec::new(),
        state_clause_counterexample: None,
        frame_field_values: None,
        consequent_source_events: Default::default(),
        ledger: None,
        finite_window: Some(FiniteWindowReportView::Owned(FiniteWindowReport {
            basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
            support: Vec::new(),
            atom_regions: Default::default(),
            named_atom_region: None,
            premises: FiniteWindowPremises {
                scope: ProgressClosure::Closed,
                execution: ProgressClosure::Closed,
                assessment: FiniteWindowAssessment::Completed,
                completeness: ProgressCompleteness::Complete { through: 7 },
                watermark: 7,
                authoritative_origin: true,
                cover: TimestampedCover::Exact,
                unit: "ms".to_owned(),
            },
            identity: format!("input-{clause}"),
            late: None,
            admitted_late: Vec::new(),
            unmatched_admissions: Vec::new(),
            correction: None,
            key: EvidenceKey::new(
                "package".to_owned(),
                clause.to_owned(),
                "requirement".to_owned(),
                0,
            ),
        })),
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };
    let wire = WireLimits::new(
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    );
    settle_correction(&mut report, RunRelation::Original, None, false, &wire).unwrap_or_else(
        |error| match error {
            fsl_replay_spine::spine::NativeRunResultError::Stopped(stop) => {
                std::panic::panic_any(stop)
            }
            other => std::panic::panic_any(other),
        },
    );
    report
}

#[test]
#[trace("FR-286-AC-46")]
fn clause_item_retains_native_correction_values() {
    let report = original("first");
    let native = report.finite_window.as_ref().unwrap().correction().unwrap();
    let item = OutcomeItem::from_clause_run(RequestIndex::new(0), "first", &report).unwrap();
    let FiniteWindowReportView::Owned(window) = report.finite_window.as_ref().unwrap() else {
        panic!("the fixture exercises the owned attribution");
    };
    assert!(std::sync::Arc::ptr_eq(
        window.correction.as_ref().unwrap(),
        &item.correction.as_ref().unwrap().0,
    ));
    let wire = serde_json::to_value(item).unwrap();
    assert_eq!(wire["result_identity"], native.result_identity);
    assert_eq!(wire["input_identity"], native.input_identity);
    assert_eq!(wire["relation"], native.relation.wire());
    assert_eq!(wire["lineage"], native.lineage);
    assert_eq!(wire["evidence_ledger"], native.ledger);
}

#[test]
#[trace("FR-286-AC-46")]
fn clause_correction_schema_preserves_presence_and_item_association() {
    let first = original("first");
    let second = original("second");
    let mut plain = original("plain");
    plain.finite_window = None;
    let document = OutcomeDocument::from_clause_runs(
        Some(OutcomeStage::S6a),
        [("first", &first), ("second", &second), ("plain", &plain)],
    )
    .unwrap();
    let wire = schema_frame(&document);
    let schema = fsl_replay_base::outcome::schema::outcome_schema().unwrap();
    assert!(schema.is_valid(&wire), "{wire}");
    for (index, report) in [first, second].iter().enumerate() {
        let native = report.finite_window.as_ref().unwrap().correction().unwrap();
        assert_eq!(
            wire["items"][index]["result_identity"],
            native.result_identity
        );
        assert_eq!(wire["items"][index]["evidence_ledger"], native.ledger);
    }
    assert_ne!(
        wire["items"][0]["result_identity"],
        wire["items"][1]["result_identity"]
    );
    for member in [
        "result_identity",
        "input_identity",
        "relation",
        "lineage",
        "evidence_ledger",
    ] {
        assert!(wire.get(member).is_none(), "no root {member}");
        assert!(
            wire["items"][2].get(member).is_none(),
            "plain clause omits {member}"
        );
        let mut null = wire.clone();
        null["items"][0][member] = serde_json::Value::Null;
        assert!(!schema.is_valid(&null), "null {member}");
    }
    for index in [0, 2] {
        let mut extra = wire.clone();
        extra["items"][index]["sixth_correction_field"] = serde_json::json!("invented");
        assert!(
            !schema.is_valid(&extra),
            "closure covers corrected and plain clauses"
        );
    }
}

#[test]
#[trace("FR-286-AC-46")]
fn clause_schema_change_preserves_non_clause_item_routes() {
    let mut record = fsl_replay_base::proof_result::TerminalRecord::decoded_observation(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("ordinary-fixture"),
        fsl_replay_base::proof_result::TerminalValue::Refuted,
    );
    let mut output = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 100_000,
    });
    let limits = WireLimits::new(
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    );
    let item = OutcomeItem::from_analyze_using(
        &mut record,
        Some(serde_json::json!({})),
        None,
        &mut output,
        &limits,
    )
    .unwrap();
    let document =
        OutcomeDocument::settled(Operation::Analyze, None, vec![item]).with_empty_analyze_members();
    let mut wire = schema_frame(&document);
    let schema = fsl_replay_base::outcome::schema::outcome_schema().unwrap();
    assert!(schema.is_valid(&wire), "{wire}");
    assert!(wire["items"][0].get("clause").is_none());
    wire["items"][0]["ordinary_detail"] = serde_json::json!({"ratio":1.25});
    assert!(
        schema.is_valid(&wire),
        "the existing open ordinary item route remains open"
    );
    wire["items"][0]["result_identity"] = serde_json::json!("invented");
    assert!(
        !schema.is_valid(&wire),
        "correction state requires a clause item"
    );
}

#[test]
#[trace("FR-286-AC-46")]
fn borrowed_relation_preserves_all_native_spellings_without_predecessor_allocation() {
    let _ = allocation_counter::measure(|| {});
    for relation in [
        RunRelation::Original,
        RunRelation::Superseding("previous".to_owned()),
        RunRelation::Invalidating("previous".to_owned()),
        RunRelation::Superseding("long-predecessor".repeat(16_384)),
        RunRelation::Invalidating("long-predecessor".repeat(16_384)),
    ] {
        assert_eq!(
            serde_json::to_value(ClauseRelationOutput(&relation)).unwrap(),
            relation.wire(),
        );
        let allocations = allocation_counter::measure(|| {
            serde_json::to_writer(std::io::sink(), &ClauseRelationOutput(&relation)).unwrap();
        });
        assert_eq!(
            allocations.count_total, 0,
            "relation encoding borrows its predecessor"
        );
    }
}

#[test]
#[trace("FR-286-AC-46")]
fn schema_accepts_both_empty_predecessor_relations_admitted_by_the_native_owner() {
    use fsl_replay_spine::spine::evidence_ledger::read_evidence_ledger;
    for relation in [
        RunRelation::Superseding(String::new()),
        RunRelation::Invalidating(String::new()),
    ] {
        let mut report = original("first");
        let window = report.finite_window.as_mut().unwrap();
        let mut ledger = window.correction().unwrap().ledger.clone();
        // The native ledger reader admits the entire String domain, including
        // an empty latest identity. Keep its exact instance key and null correspondence.
        ledger["results"][0]["result_identity"] = serde_json::json!("");
        assert!(ledger["results"][0]["correspondence"].is_null());
        let ledger = read_evidence_ledger(&serde_json::to_vec(&ledger).unwrap()).unwrap();
        let FiniteWindowReportView::Owned(window) = window else {
            unreachable!()
        };
        window.identity = "changed-input".to_owned();
        window.correction = None;
        let limits = WireLimits::new(
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        );
        settle_correction(&mut report, relation.clone(), Some(ledger), false, &limits)
            .unwrap_or_else(|error| match error {
                fsl_replay_spine::spine::NativeRunResultError::Stopped(stop) => {
                    std::panic::panic_any(stop)
                }
                other => std::panic::panic_any(other),
            });
        let document =
            OutcomeDocument::from_clause_runs(Some(OutcomeStage::S6a), [("first", &report)])
                .unwrap();
        let wire = schema_frame(&document);
        assert_eq!(wire["items"][0]["relation"], relation.wire());
        assert_eq!(wire["items"][0]["lineage"], 1);
        let schema = fsl_replay_base::outcome::schema::outcome_schema().unwrap();
        assert!(schema.is_valid(&wire), "{wire}");
    }
}
