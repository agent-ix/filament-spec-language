// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retained load-buffering warnings written as outcome items.

use crate::outcome::accounting::{AccountingError, AccountingSettlement, ItemAccounting};
use crate::outcome::OutcomeItem;
use filament_exact::{PhysicalStop, Stop};
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::BackendId;
use fsl_foundation::RequestIndex;
use fsl_replay_base::proof_result::warning_retention_fixtures::{
    owner, storage, transition, warnings,
};
use fsl_replay_base::proof_result::*;
use fsl_replay_base::result::CauseCodecError;
use fsl_replay_base::test_support::fixture_bounds;
use fsl_replay_settle::TerminalRecord;
use ix_trace_rs::trace;

fn terminal(source: RetainedWarningSource) -> TerminalRecord {
    TerminalRecord::failed(RequestIndex::new(0), BackendId::new("model"))
        .with_retained_warnings(source)
}

#[test]
#[trace("FR-226-AC-6")]
fn warning_retaining_canonical_wire_matches_owned_and_strict_read() {
    let mut output = owner(65536);
    let storage = storage(65536);
    let limits = WireLimits::new(fixture_bounds(), &storage);
    let (_, _, _, source) = warnings()
        .try_split_with_value(TerminalValue::Failed, limits.bounds, limits.storage)
        .unwrap_or_else(|(_, _, stop)| std::panic::panic_any(stop));
    let retained = terminal(source.unwrap());
    let owned = TerminalRecord::failed(RequestIndex::new(0), BackendId::new("model"))
        .with_warnings(vec![RecordedWarning::LoadBufferingShape {
            load: fsl_replay_base::shared_wire::TransitionIdentity::owned(transition("load")),
            store: fsl_replay_base::shared_wire::TransitionIdentity::owned(transition("store")),
        }]);
    let retained_wire =
        OutcomeItem::wire_from_terminal_using(&retained, &mut output, &limits)
            .unwrap_or_else(|error| std::panic::panic_any(error));
    let owned_wire = OutcomeItem::wire_from_terminal_using(&owned, &mut output, &limits)
        .unwrap_or_else(|error| std::panic::panic_any(error));
    assert_eq!(retained_wire, owned_wire);
    let warning_wire = retained_wire["accounting"]["warnings"][0].clone();
    assert_eq!(warning_wire["code"], "memory.load-buffering-shape");
    let decoded: RecordedWarning = serde_json::from_value(warning_wire.clone()).unwrap();
    assert!(retained
        .warnings()
        .next()
        .unwrap()
        .equal_using(&decoded, limits.bounds)
        .unwrap_or_else(|stop| std::panic::panic_any(stop)));
    let original = retained.warnings().next().unwrap();
    let RecordedWarning::RetainedLoadBuffering(source) = &original else {
        panic!("original retained pair")
    };
    let (load, store) = source.fixture_pair();
    let borrowed = fsl_replay_base::proof_result::RecordedWarningView::LoadBufferingShape {
        load: fsl_replay_base::shared_wire::TransitionIdentity::borrowed(load),
        store: fsl_replay_base::shared_wire::TransitionIdentity::borrowed(store),
    };
    assert!(borrowed
        .equal_using(&decoded, limits.bounds)
        .unwrap_or_else(|stop| std::panic::panic_any(stop)));
    assert!(decoded
        .equal_using(&borrowed, limits.bounds)
        .unwrap_or_else(|stop| std::panic::panic_any(stop)));
    let mut malformed = warning_wire;
    malformed
        .as_object_mut()
        .unwrap()
        .insert("retained_source".into(), true.into());
    assert!(serde_json::from_value::<RecordedWarning>(malformed).is_err());
}

#[test]
#[trace("FR-226-AC-6", "FR-621-AC-37")]
fn warning_retaining_deduplicates_decoded_identity_and_keeps_distinct_pairs() {
    let mut output = owner(65536);
    let storage = storage(65536);
    let limits = WireLimits::new(fixture_bounds(), &storage);
    let (_, _, _, source) = warnings()
        .try_split_with_value(TerminalValue::Failed, limits.bounds, limits.storage)
        .unwrap_or_else(|(_, _, stop)| std::panic::panic_any(stop));
    let source = source.unwrap();
    let mut accounting =
        ItemAccounting::new(RequestIndex::new(0), AccountingSettlement::Result).unwrap();
    accounting
        .push_warning_once(
            source.iter().next().unwrap(),
            &mut output,
            limits.bounds,
            limits.storage,
        )
        .unwrap_or_else(|error| match error {
            AccountingError::Stopped(stop) => std::panic::panic_any(stop),
            other => std::panic::panic_any(other),
        });
    let wire =
        OutcomeItem::wire_from_terminal_using(&terminal(source), &mut output, &limits)
            .unwrap_or_else(|error| std::panic::panic_any(error));
    let decoded: RecordedWarning =
        serde_json::from_value(wire["accounting"]["warnings"][0].clone()).unwrap();
    let projected = output.projected_nodes();
    accounting
        .push_warning_once(decoded, &mut output, limits.bounds, limits.storage)
        .unwrap_or_else(|error| match error {
            AccountingError::Stopped(stop) => std::panic::panic_any(stop),
            other => std::panic::panic_any(other),
        });
    assert_eq!(output.projected_nodes(), projected);
    let distinct = RecordedWarning::LoadBufferingShape {
        load: fsl_replay_base::shared_wire::TransitionIdentity::owned(transition("different-load")),
        store: fsl_replay_base::shared_wire::TransitionIdentity::owned(transition("store")),
    };
    accounting
        .push_warning_once(distinct, &mut output, limits.bounds, limits.storage)
        .unwrap_or_else(|error| match error {
            AccountingError::Stopped(stop) => std::panic::panic_any(stop),
            other => std::panic::panic_any(other),
        });
    let wire = serde_json::to_value(&accounting).unwrap();
    assert_eq!(wire["warnings"].as_array().unwrap().len(), 2);
}

#[test]
#[trace("FR-226-AC-6")]
fn warning_retaining_wire_denial_does_not_drain_original_source() {
    let bytes = u64::try_from(fsl_replay_base::proof_result::shared_storage_bytes::<
        RetainedOutput<Vec<RecordWarning>>,
    >())
    .unwrap();
    let mut output = owner(1024);
    let storage = storage(bytes);
    let limits = WireLimits::new(fixture_bounds(), &storage);
    let (native, _, _, source) = warnings()
        .try_split_with_value(TerminalValue::Failed, limits.bounds, limits.storage)
        .unwrap_or_else(|(_, _, stop)| std::panic::panic_any(stop));
    let record = terminal(source.unwrap());
    assert!(matches!(
        ItemAccounting::from_terminal(&record),
        Err(AccountingError::OutputOwnerRequired)
    ));
    assert!(matches!(
        OutcomeItem::wire_from_terminal_using(&record, &mut output, &limits),
        Err(CauseCodecError::Stopped(Stop::Physical(PhysicalStop::WorkspaceLimit {
            bound, ..
        }))) if bound == bytes
    ));
    assert_eq!(native.len(), 1);
    let warning = record.warnings().next().unwrap();
    let RecordedWarning::RetainedLoadBuffering(warning) = warning else {
        unreachable!()
    };
    assert_eq!(warning.fixture_pair().0.operation(), "\"load\"");
    assert_eq!(storage.live(), bytes);
}
