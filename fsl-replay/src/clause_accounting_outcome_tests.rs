// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255 value-bound stop details across calls, temporal rules and state rules.

use crate::clause_request_fixture::{
    config_version_current_selection, config_version_request, config_version_snapshot,
};
use crate::temporal_fixture::config_version_document_ref;
use filament_exact::{LimitKind, Needed, Stop, ValueLimits};
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_clause::spine::clause::{run_clause, ClauseDisposition};
use fsl_replay_spine::spine::ClauseRunSelection;
use fsl_replay_spine::spine::{CallIncomplete, TemporalVerdict};
use ix_trace_rs::trace;

/// The value limits of a run that stops on the integer the state rule reads.
fn starved() -> ValueLimits {
    ValueLimits {
        integer_bits: 1,
        ..crate::limits::default_value_limits()
    }
}

fn state_rule_report(accounting: ValueLimits) -> crate::spine::clause::ClauseRunReport {
    let label = config_version_document_ref("accounting-boundary-snapshot");
    let snapshot = config_version_snapshot(&label, 1, Some(2));
    let selection = config_version_current_selection("ParentOrder", label, "child");
    let mut request = config_version_request(ClauseRunSelection::Clause(selection));
    request.accounting = accounting;
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&snapshot)
            .expect("snapshot has its own identity"),
        snapshot,
    );
    run_clause(request).expect("valid request returns a clause report")
}

fn item(report: &crate::spine::clause::ClauseRunReport) -> serde_json::Value {
    let item = crate::OutcomeItem::from_clause_run(
        crate::RequestIndex::new(0),
        "Config::ConfigVersion::ParentOrder",
        report,
    )
    .expect("a state-rule report is an outcome item");
    serde_json::to_value(item).expect("outcome item serializes")
}

/// The record of the integer-bits stop `starved` reaches.
fn reached() -> Box<StopRecord> {
    let bounds = fsl_replay_spine::route::test_bounds();
    fsl_replay_spine::route::route_exec(&bounds)
        .stop_record(Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: 1,
            needed: Needed::Exact(2),
        })
        .expect("a value limit is a stop")
}

/// FR-255: a stopped state-rule item names the same bound and setting as
/// execute and temporal results, while preserving its catalog cause.
#[trace("FR-255-AC-1", "FR-255-AC-2")]
#[test]
fn state_rule_accounting_cause_names_counter_bound_and_setting_like_call_and_temporal() {
    let state = state_rule_report(starved());
    assert_eq!(
        state.disposition.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
    let state = item(&state);
    assert_eq!(state["cause"]["code"], "resource_exhausted");
    assert_eq!(state["cause"]["kind"], "resource_exhausted");

    let mut call_outcome = fsl_replay_spine::spine::CallOutcome::Incomplete(CallIncomplete {
        stop: *reached(),
        location: None,
    });
    let call = crate::OutcomeDocument::from_call(&mut call_outcome, None)
        .expect("non-semantic call outcome serializes");
    let call: serde_json::Value =
        serde_json::to_value(call.result_data()).expect("typed call result serializes");

    let mut temporal = state_rule_report(crate::limits::default_value_limits());
    temporal.disposition = ClauseDisposition::Temporal(TemporalVerdict::Incomplete(reached()));
    let temporal = item(&temporal);

    let call_limit = &call["limit"];
    let temporal_cause = &temporal["cause"];
    let state_cause = &state["cause"];
    for member in ["bound", "setting"] {
        assert_eq!(
            state_cause[member], call_limit[member],
            "state vs call: {member}"
        );
        assert_eq!(
            state_cause[member], temporal_cause[member],
            "state vs temporal: {member}"
        );
    }
    assert_eq!(state_cause["bound"], "1");
    assert_eq!(state_cause["setting"], "value.integer_bits");
}

/// FR-255: a run that remains below its bound has no limit details.
#[trace("FR-255-AC-3")]
#[test]
fn state_rule_under_its_accounting_bound_has_no_limit_member() {
    let report = state_rule_report(crate::limits::default_value_limits());
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Success
    );
    let item = item(&report);
    assert!(item.get("cause").is_none() || item["cause"].is_null());
    assert!(item.get("limit").is_none());
}
