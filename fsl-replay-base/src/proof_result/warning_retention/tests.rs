// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original source, denial, wire parity and funded semantic deduplication.

use super::*;
#[cfg(test)]
use crate::outcome::accounting::{AccountingError, AccountingSettlement, ItemAccounting};
#[cfg(test)]
use crate::test_support::fixture_bounds;
#[cfg(test)]
use crate::{RequestIndex, UnavailabilityCause};
use filament_exact::{StorageBudget, StorageClass};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
#[cfg(test)]
use ix_trace_rs::trace;

/// Create the fixture's projected-node owner.
pub fn owner(projected_nodes: u64) -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits { projected_nodes })
}

/// Create the fixture's live retained storage owner.
pub fn storage(bytes: u64) -> StorageBudget {
    StorageBudget::new(StorageClass::Retained, bytes)
}

/// Build a named transition for retained warning identity checks.
pub fn transition(name: &str) -> ModelTransition {
    ModelTransition::new(
        format!("\"{name}\""),
        None,
        Vec::new(),
        filament_canonical::Limits::new(65536),
    )
    .unwrap()
}

/// Build the fixture's original load-buffering warning pair.
pub fn warnings() -> RecordWarnings {
    vec![crate::RecordWarning::LoadBufferingShape {
        load: transition("load"),
        store: transition("store"),
    }]
    .into()
}

#[test]
#[trace("FR-226-AC-6")]
fn warning_retaining_atomic_denial_returns_both_original_sources() {
    let original = warnings();
    let vector = original.as_ptr();
    let crate::RecordWarning::LoadBufferingShape { load, .. } = &original[0];
    let load_buffer = load.operation().as_ptr();
    let value = TerminalValue::Unsupported(UnavailabilityCause::RecoveryView {
        predicate: "original".repeat(32),
    });
    let TerminalValue::Unsupported(UnavailabilityCause::RecoveryView { predicate }) = &value else {
        unreachable!()
    };
    let value_buffer = predicate.as_ptr();
    // Enough for the value alone, insufficient for both source allocations.
    let limit = u64::try_from(TerminalValue::retention_bytes()).unwrap();
    let storage = storage(limit);
    let (original, value, failure) = original
        .try_split_with_value(value, fixture_bounds(), &storage)
        .unwrap_err();
    assert_eq!(original.as_ptr(), vector);
    let crate::RecordWarning::LoadBufferingShape { load, .. } = &original[0];
    assert_eq!(load.operation().as_ptr(), load_buffer);
    assert!(matches!(original.0, Storage::Owned(_)));
    let TerminalValue::Unsupported(UnavailabilityCause::RecoveryView { predicate }) = value else {
        panic!("denial must precede even native value normalization")
    };
    assert_eq!(predicate.as_ptr(), value_buffer);
    assert!(
        matches!(failure, Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { bound, .. }) if bound == limit)
    );
    assert_eq!(storage.live(), 0);
}

#[test]
#[trace("FR-226-AC-6")]
fn warning_retaining_one_source_survives_native_drop_and_reuses_owner() {
    let original = warnings();
    let vector = original.as_ptr();
    let crate::RecordWarning::LoadBufferingShape { load, .. } = &original[0];
    let load_buffer = load.operation().as_ptr();
    let storage = storage(65536);
    let (native, value, _, source) = original
        .try_split_with_value(TerminalValue::Failed, fixture_bounds(), &storage)
        .unwrap();
    assert_eq!(native.as_ptr(), vector);
    let source = source.unwrap();
    let warning = source.iter().next().unwrap();
    let used = storage.live();
    assert!(used > 0);
    let (native, _, _, second) = native
        .try_split_with_value(value, fixture_bounds(), &storage)
        .unwrap();
    assert!(std::sync::Arc::ptr_eq(&source.0, &second.unwrap().0));
    assert_eq!(storage.live(), used);
    drop(native);
    drop(source);
    let RecordedWarning::RetainedLoadBuffering(warning) = warning else {
        unreachable!()
    };
    assert_eq!(warning.pair().0.operation().as_ptr(), load_buffer);
    assert_eq!(warning.pair().0.operation(), "\"load\"");
    assert_eq!(warning.pair().1.operation(), "\"store\"");
    assert_eq!(storage.live(), used);
    drop(warning);
    assert_eq!(storage.live(), 0);
}

#[test]
#[trace("FR-226-AC-6", "FR-621-AC-37")]
fn warning_retaining_comparison_denial_keeps_existing_accounting() {
    use filament_exact::{Cancel, CancelCause};

    let storage = storage(65536);
    let mut output = owner(1024);
    let cancel = Cancel::new();
    let bounds = Bounds::new(*fixture_bounds().limits(), cancel.clone());
    let (_, _, _, source) = warnings()
        .try_split_with_value(TerminalValue::Failed, &bounds, &storage)
        .unwrap();
    let source = source.unwrap();
    let mut accounting =
        ItemAccounting::new(RequestIndex::new(0), AccountingSettlement::Result).unwrap();
    accounting
        .push_warning_once(
            source.iter().next().unwrap(),
            &mut output,
            &bounds,
            &storage,
        )
        .unwrap();
    cancel.cancel(CancelCause::Requested);
    let failure = accounting
        .push_warning_once(
            source.iter().next().unwrap(),
            &mut output,
            &bounds,
            &storage,
        )
        .unwrap_err();
    assert!(matches!(
        failure,
        AccountingError::Stopped(Stop::Cancelled {
            cause: CancelCause::Requested
        })
    ));
    assert_eq!(
        serde_json::to_value(&accounting).unwrap()["warnings"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(output.projected_nodes(), 1);
}

#[test]
#[trace("FR-226-AC-6")]
fn warning_retaining_comparator_observes_receiver_and_ordered_arguments() {
    fn with_fields(receiver: Option<&str>, arguments: &[&str]) -> ModelTransition {
        ModelTransition::new(
            "\"load\"".to_owned(),
            receiver.map(str::to_owned),
            arguments.iter().map(|value| (*value).to_owned()).collect(),
            filament_canonical::Limits::new(65536),
        )
        .unwrap()
    }
    let original = with_fields(Some("1"), &["2", "3"]);
    assert!(transitions_equal(
        &original,
        &with_fields(Some("1"), &["2", "3"]),
        fixture_bounds()
    )
    .unwrap());
    for other in [
        with_fields(None, &["2", "3"]),
        with_fields(Some("4"), &["2", "3"]),
        with_fields(Some("1"), &["3", "2"]),
        with_fields(Some("1"), &["2"]),
        with_fields(Some("1"), &["2", "4"]),
    ] {
        assert!(!transitions_equal(&original, &other, fixture_bounds()).unwrap());
    }
}
