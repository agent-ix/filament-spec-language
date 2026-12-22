// SPDX-License-Identifier: AGPL-3.0-or-later
//! Box and native-source custody at the hyper terminal retention boundary.

use crate::model_check::hyper_settle::{LimitOrigin, UsedLimit};
use crate::model_check::settle::{Execution, ResultLabel, Truth, EXPLICIT_STATE};
use crate::settle::settlement::{HyperTerminalRetentionError, TerminalRecordSettlement};
use crate::TerminalRecord;
use filament_exact::{Stop, StorageBudget, StorageClass};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::model_check::hyper_outcome::BoundCovers;
use fsl_replay_base::proof_result::*;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::trace;
use std::sync::Arc;

fn storage(bytes: u64) -> StorageBudget {
    StorageBudget::new(StorageClass::Retained, bytes)
}

fn report(value: TerminalValue) -> Box<crate::model_check::hyper_settle::HyperRecord> {
    Box::new(crate::model_check::hyper_settle::HyperRecord {
        certificates: Vec::new(),
        exploration: None,
        value,
        label: ResultLabel::Unsupported,
        basis: SettlementBasis::Unavailable,
        execution: Execution::Unsupported,
        truth: Truth::Unavailable,
        method: EXPLICIT_STATE,
        depth: Some(7),
        covers: Some(BoundCovers::ProductDepth),
        limits: [UsedLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 13,
            origin: LimitOrigin::Requested,
        }; 5],
        limit_reached: Some(StopRecord {
            limit: ModelCheckLimit::MaxStates,
            value: 13,
        }),
        count: Some(14),
        counterexample: None,
    })
}

fn assert_metadata(report: &crate::model_check::hyper_settle::HyperRecord) {
    assert!(report.certificates.is_empty());
    assert!(report.exploration.is_none());
    assert_eq!(report.label, ResultLabel::Unsupported);
    assert_eq!(report.basis, SettlementBasis::Unavailable);
    assert_eq!(report.execution, Execution::Unsupported);
    assert_eq!(report.truth, Truth::Unavailable);
    assert_eq!(report.method, EXPLICIT_STATE);
    assert_eq!(report.depth, Some(7));
    assert!(matches!(report.covers, Some(BoundCovers::ProductDepth)));
    assert!(report
        .limits
        .iter()
        .all(|used| used.limit == ModelCheckLimit::MaxStates
            && used.value == 13
            && used.origin == LimitOrigin::Requested));
    assert!(matches!(
        report.limit_reached,
        Some(StopRecord {
            limit: ModelCheckLimit::MaxStates,
            value: 13
        })
    ));
    assert_eq!(report.count, Some(14));
    assert!(report.counterexample.is_none());
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn hyper_retaining_denial_restores_original_box_value_and_metadata() {
    let original = report(TerminalValue::Unsupported(
        UnavailabilityCause::RecoveryView {
            predicate: "original-source".repeat(16),
        },
    ));
    let identity = original.as_ref() as *const crate::model_check::hyper_settle::HyperRecord;
    let TerminalValue::Unsupported(UnavailabilityCause::RecoveryView { predicate }) =
        &original.value
    else {
        panic!("fixture kind")
    };
    let buffer = predicate.as_ptr();
    let output = storage(0);
    let HyperTerminalRetentionError::OutputAdmission { original, failure } =
        TerminalRecord::of_hyper(
            RequestIndex::new(3),
            BackendId::new("hyper"),
            original,
            fsl_replay_base::test_support::fixture_bounds(),
            &output,
        )
        .unwrap_err()
    else {
        panic!("typed retention denial")
    };
    assert!(std::ptr::eq(original.as_ref(), identity));
    let TerminalValue::Unsupported(UnavailabilityCause::RecoveryView { predicate }) =
        &original.value
    else {
        panic!("original native value, not a substitute")
    };
    assert_eq!(predicate.as_ptr(), buffer);
    assert!(matches!(
        failure,
        Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit {
            class: StorageClass::Retained,
            bound: 0,
            ..
        })
    ));
    assert_metadata(&original);
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn hyper_retaining_preserves_box_and_one_source_with_same_owner_reuse() {
    let original = report(TerminalValue::Unsupported(
        UnavailabilityCause::RecoveryView {
            predicate: "original-source".repeat(16),
        },
    ));
    let identity = original.as_ref() as *const crate::model_check::hyper_settle::HyperRecord;
    let TerminalValue::Unsupported(UnavailabilityCause::RecoveryView { predicate }) =
        &original.value
    else {
        panic!("fixture kind")
    };
    let buffer = predicate.as_ptr();
    let output = storage(65536);
    let (terminal, original) = TerminalRecord::of_hyper(
        RequestIndex::new(3),
        BackendId::new("hyper"),
        original,
        fsl_replay_base::test_support::fixture_bounds(),
        &output,
    )
    .unwrap();
    assert!(std::ptr::eq(original.as_ref(), identity));
    let TerminalValue::Shared(native_source) = &original.value else {
        panic!("one shared native value")
    };
    let TerminalValue::Shared(terminal_source) = terminal.storage_value() else {
        panic!("same source in terminal")
    };
    assert!(Arc::ptr_eq(native_source, terminal_source));
    let TerminalValue::Unsupported(UnavailabilityCause::RecoveryView { predicate }) =
        terminal.value()
    else {
        panic!("native verdict preserved")
    };
    assert_eq!(predicate.as_ptr(), buffer);
    assert_eq!(terminal.request_index(), RequestIndex::new(3));
    assert_eq!(terminal.backend().unwrap().as_str(), "hyper");
    assert_metadata(&original);
    let (second, original) = TerminalRecord::of_hyper(
        RequestIndex::new(4),
        BackendId::new("hyper"),
        original,
        fsl_replay_base::test_support::fixture_bounds(),
        &output,
    )
    .unwrap();
    assert!(std::ptr::eq(original.as_ref(), identity));
    assert!(std::ptr::eq(terminal.value(), second.value()));
    assert_metadata(&original);
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn hyper_retaining_rejects_raw_and_shared_refutation_before_retention() {
    let source_storage = StorageBudget::new(StorageClass::Retained, 65_536);
    let source_lease = fsl_replay_base::proof_result::RetainedOutput::<TerminalValue>::reserve(
        fsl_replay_base::test_support::fixture_bounds(),
        &source_storage,
    )
    .unwrap();
    let shared = TerminalValue::Shared(
        fsl_replay_base::proof_result::RetainedOutput::from_reserved(
            TerminalValue::Refuted,
            source_lease,
        ),
    );
    for value in [TerminalValue::Refuted, shared] {
        let original = report(value);
        let identity = original.as_ref() as *const crate::model_check::hyper_settle::HyperRecord;
        let output = storage(0);
        let HyperTerminalRetentionError::Terminal { original, refusal } = TerminalRecord::of_hyper(
            RequestIndex::new(0),
            BackendId::new("hyper"),
            original,
            fsl_replay_base::test_support::fixture_bounds(),
            &output,
        )
        .unwrap_err() else {
            panic!("evidence guard must precede retention")
        };
        assert_eq!(refusal, TerminalRecordRefusal::RefutedWithoutCounterexample);
        assert!(std::ptr::eq(original.as_ref(), identity));
        assert!(matches!(
            original.value.native_value(),
            TerminalValue::Refuted
        ));
        assert_metadata(&original);
    }
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn hyper_retaining_fixed_value_keeps_original_box_without_storage_admission() {
    let original = report(TerminalValue::Failed);
    let identity = original.as_ref() as *const crate::model_check::hyper_settle::HyperRecord;
    let output = storage(0);
    let (terminal, original) = TerminalRecord::of_hyper(
        RequestIndex::new(0),
        BackendId::new("hyper"),
        original,
        fsl_replay_base::test_support::fixture_bounds(),
        &output,
    )
    .unwrap();
    assert!(std::ptr::eq(original.as_ref(), identity));
    assert!(matches!(original.value, TerminalValue::Failed));
    assert!(matches!(terminal.value(), TerminalValue::Failed));
    assert_metadata(&original);
}
