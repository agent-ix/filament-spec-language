// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole typed clause halt assertions spanning clause and outcome owners.
use crate::clause_compile_fixture::compiled;
use crate::clause_request_fixture::{at_most_one, config_version_request_for};
use crate::temporal_fixture::config_version_document_ref;
use filament_eval::FamilyOutcome;
use filament_exact::Outcome;
use fsl_replay_clause::spine::clause::{
    run_clause, ClauseDisposition, ClauseRunReport,
};
use fsl_replay_spine::spine::{CallOutcome, CallRefusal, ClauseRunSelection, ClauseRunStage};
use fsl_semantics::model::observation::{ClauseSelection, ClauseSelectionInput, SelectedAnchor};
use ix_trace_rs::trace;
/// The run item a clause run of `clause` builds from `report`, as JSON.
fn run_item(clause: &str, report: &ClauseRunReport) -> serde_json::Value {
    let item = crate::OutcomeItem::from_clause_run(crate::RequestIndex::new(0), clause, report)
        .expect("a refusal is an item");
    serde_json::to_value(&item).expect("the item serializes")
}

fn report(disposition: ClauseDisposition) -> ClauseRunReport {
    ClauseRunReport {
        binding: None,
        disposition,
        usage: Default::default(),
        basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
        witness: None,
        member_reads: Vec::new(),
        state_clause_counterexample: None,
        frame_field_values: None,
        consequent_source_events: Default::default(),
        ledger: None,
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    }
}

fn sum_out_of_domain_report() -> ClauseRunReport {
    let compiled = compiled();
    let bounds = fsl_replay_spine::route::test_bounds();
    let mapped = fsl_replay_spine::spine::call::convert_outcome(
        filament_eval::Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Semantic(
                filament_exact::SemanticStop::Undefined(filament_exact::Undefined::SumOutOfDomain),
            ))),
            location: None,
            losses: Vec::new(),
            stop: None,
            peak_live_occurrences: 0,
        },
        compiled.package.checker_record(),
        std::slice::from_ref(&compiled.source),
        &fsl_replay_spine::route::route_exec(&bounds),
    )
    .expect("a typed undefined outcome maps to a clause outcome");
    report(ClauseDisposition::Evaluate(mapped))
}

/// TC-2830 step 1: the typed `sum-out-of-domain` outcome is
/// a refuted claim in a clause run, with its cause retained on the item.
#[trace("TC-2830", "FR-109-AC-14")]
#[test]
fn sum_out_of_domain_is_undefined_in_clause_run() {
    let report = sum_out_of_domain_report();
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(
        report.category(),
        filament_semantic_value::catalog::Category::Violation
    );
    assert_eq!(report.disposition.truth(), Some(false));
    assert_eq!(report.category().exit_code(), 10);

    let item = run_item("S", &report);
    assert_eq!(item["result"], "refuted", "{item}");
    assert_eq!(item["cause"]["kind"], "undefined-evaluation", "{item}");
    assert_eq!(item["cause"]["cause"], "sum-out-of-domain", "{item}");
}

/// TC-2830: a typed evaluator halt always supplies an item
/// cause, including the non-null cause for a kernel undefined result.
#[trace("TC-2830", "FR-109-AC-14")]
#[test]
fn clause_item_cause_never_null_for_typed_halt() {
    let item = run_item("S", &sum_out_of_domain_report());
    assert!(
        item["cause"].is_object(),
        "typed halt must carry a cause: {item}"
    );
    assert_eq!(item["cause"]["cause"], "sum-out-of-domain", "{item}");
}
/// FR-766-AC-6 (TC-2195): the clause run of that unit reports a compile
/// disposition whose run item names `unproved-range`.
#[trace("TC-2195", "FR-766-AC-6")]
#[test]
fn a_count_refused_at_compile_is_a_declined_run_item_with_its_cause() {
    let (unit, packages) = at_most_one("Int[0, 1]");
    let selection = ClauseSelection {
        name: "AtMostOne".to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: config_version_document_ref("snap"),
            anchor: SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Initialization,
                name: "init".to_owned(),
            },
            self_object: None,
        },
    };
    let request = config_version_request_for(
        unit,
        packages,
        "at-most-one.native",
        ClauseRunSelection::Clause(selection),
    );
    let report = run_clause(request).expect("a report");
    assert_eq!(report.disposition.stage(), ClauseRunStage::Compile);
    let item = run_item("AtMostOne", &report);
    assert_eq!(item["category"], "refusal", "{item}");
    assert_eq!(item["result"], "declined", "{item}");
    assert_eq!(item["cause"]["code"], "undefined_expression", "{item}");
    assert_eq!(item["cause"]["kind"], "unproved-range", "{item}");
}

/// FR-766-AC-7 (TC-2195): a clause-run report whose S6a outcome is a kernel
/// refusal record projects that record's code and cause onto its run item.
#[trace("TC-2195", "FR-766-AC-7")]
#[test]
fn a_kernel_refusal_record_names_its_cause_on_the_run_item() {
    use filament_semantic_value::catalog::CatalogCode;
    let report = ClauseRunReport {
        binding: None,
        usage: Default::default(),
        basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
        witness: None,
        state_clause_counterexample: None,
        member_reads: Vec::new(),
        frame_field_values: None,
        consequent_source_events: Default::default(),
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
        ledger: None,
        disposition: ClauseDisposition::Evaluate(CallOutcome::Refused(CallRefusal::Record {
            code: CatalogCode::new("integer_out_of_domain", "outside-domain"),
            fields: [("expected", "Int[0, 1]".to_owned())].into_iter().collect(),
            locus: None,
            location: None,
        })),
    };
    let item = run_item("AtMostOne", &report);
    assert_eq!(item["category"], "refusal", "{item}");
    assert_eq!(item["result"], "declined", "{item}");
    assert_eq!(item["cause"]["code"], "integer_out_of_domain", "{item}");
    assert_eq!(item["cause"]["kind"], "outside-domain", "{item}");
}
