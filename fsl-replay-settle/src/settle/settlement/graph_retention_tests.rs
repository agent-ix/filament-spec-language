// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native graph metadata and source identity across owner-funded retention.

use super::TerminalRecordSettlement;
use crate::model_check::settle::{Execution, ResultLabel, Truth, EXPLICIT_STATE};
use crate::TerminalRecord;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::proof_result::*;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::trace;

fn storage(bytes: u64) -> filament_exact::StorageBudget {
    filament_exact::StorageBudget::new(filament_exact::StorageClass::Retained, bytes)
}

fn report(value: TerminalValue) -> crate::model_check::graph_settle::StateGraphRecord {
    crate::model_check::graph_settle::StateGraphRecord {
        transfer_context: None,
        value,
        state_constraint: true,
        label: ResultLabel::Unsupported,
        basis: SettlementBasis::Unavailable,
        execution: Execution::Unsupported,
        truth: Truth::Unavailable,
        method: EXPLICIT_STATE,
        max_depth: Some(9),
        limits: [
            (ModelCheckLimit::MaxStates, 11),
            (ModelCheckLimit::MaxTransitions, 13),
            (ModelCheckLimit::MaxAutomatonStates, 17),
        ],
        limit_reached: Some(StopRecord {
            limit: ModelCheckLimit::MaxStates,
            value: 11,
        }),
        seed: 19,
        witness_samples: 23,
        walks_stopped: 7,
        end: None,
        undefined: None,
    }
}

fn assert_metadata(record: &crate::model_check::graph_settle::StateGraphRecord) {
    assert!(record.state_constraint);
    assert_eq!(record.label, ResultLabel::Unsupported);
    assert_eq!(record.basis, SettlementBasis::Unavailable);
    assert_eq!(record.execution, Execution::Unsupported);
    assert_eq!(record.truth, Truth::Unavailable);
    assert_eq!(record.method, EXPLICIT_STATE);
    assert_eq!(record.max_depth, Some(9));
    assert_eq!(
        record.limits,
        [
            (ModelCheckLimit::MaxStates, 11),
            (ModelCheckLimit::MaxTransitions, 13),
            (ModelCheckLimit::MaxAutomatonStates, 17)
        ]
    );
    assert!(matches!(
        record.limit_reached,
        Some(StopRecord {
            limit: ModelCheckLimit::MaxStates,
            value: 11
        })
    ));
    assert_eq!(record.seed, 19);
    assert_eq!(record.witness_samples, 23);
    assert_eq!(record.walks_stopped, 7);
    assert!(record.end.is_none());
    assert!(record.undefined.is_none());
}

fn dynamic_value() -> TerminalValue {
    TerminalValue::Unsupported(UnavailabilityCause::RecoveryView {
        predicate: "graph-original".repeat(16),
    })
}

fn source_buffer(value: &TerminalValue) -> *const u8 {
    let TerminalValue::Unsupported(UnavailabilityCause::RecoveryView { predicate }) =
        value.native_value()
    else {
        panic!("original native graph value")
    };
    predicate.as_ptr()
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn graph_retaining_denial_returns_original_native_value_and_all_metadata() {
    let original = report(dynamic_value());
    let buffer = source_buffer(&original.value);
    let output = storage(0);
    let (original, failure) = *TerminalRecord::of_state_graph(
        RequestIndex::new(5),
        BackendId::new("graph"),
        original,
        fsl_replay_base::test_support::fixture_bounds(),
        &output,
    )
    .unwrap_err();
    assert_eq!(source_buffer(&original.value), buffer);
    assert!(matches!(original.value, TerminalValue::Unsupported(_)));
    assert!(matches!(
        failure,
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit {
            class: filament_exact::StorageClass::Retained,
            bound: 0,
            ..
        })
    ));
    assert_metadata(&original);
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn graph_retaining_preserves_one_source_and_reuses_actual_owner() {
    let original = report(dynamic_value());
    let buffer = source_buffer(&original.value);
    let output = storage(65536);
    let (terminal, original) = TerminalRecord::of_state_graph(
        RequestIndex::new(5),
        BackendId::new("graph"),
        original,
        fsl_replay_base::test_support::fixture_bounds(),
        &output,
    )
    .unwrap();
    assert_eq!(source_buffer(terminal.value()), buffer);
    assert_eq!(source_buffer(&original.value), buffer);
    assert!(std::ptr::eq(
        terminal.value(),
        original.value.native_value()
    ));
    assert_eq!(terminal.request_index(), RequestIndex::new(5));
    assert_eq!(terminal.backend().unwrap().as_str(), "graph");
    assert_metadata(&original);
    let (second, original) = TerminalRecord::of_state_graph(
        RequestIndex::new(6),
        BackendId::new("graph"),
        original,
        fsl_replay_base::test_support::fixture_bounds(),
        &output,
    )
    .unwrap();
    assert!(std::ptr::eq(terminal.value(), second.value()));
    assert_metadata(&original);
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn graph_retaining_fixed_value_stays_inline_without_admission() {
    let output = storage(0);
    let (terminal, original) = TerminalRecord::of_state_graph(
        RequestIndex::new(5),
        BackendId::new("graph"),
        report(TerminalValue::Failed),
        fsl_replay_base::test_support::fixture_bounds(),
        &output,
    )
    .unwrap();
    assert!(matches!(terminal.value(), TerminalValue::Failed));
    assert!(matches!(original.value, TerminalValue::Failed));
    assert_metadata(&original);
}
