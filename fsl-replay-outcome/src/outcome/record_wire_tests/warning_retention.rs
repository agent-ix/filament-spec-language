// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retained load-buffering warnings written as outcome items.

use crate::outcome::accounting::{AccountingError, AccountingSettlement, ItemAccounting};
use crate::outcome::OutcomeItem;
use fsl_foundation::budget::OutputAdmissionFailure;
use fsl_foundation::BackendId;
use fsl_foundation::RequestIndex;
use fsl_replay_base::proof_result::warning_retention_fixtures::{owner, transition, warnings};
use fsl_replay_base::proof_result::*;
use fsl_replay_settle::TerminalRecord;
use ix_trace_rs::trace;

fn terminal(source: RetainedWarningSource) -> TerminalRecord {
    TerminalRecord::failed(RequestIndex::new(0), BackendId::new("model"))
        .with_retained_warnings(source)
}

#[test]
#[trace("FR-226-AC-6")]
fn warning_retaining_canonical_wire_matches_owned_and_strict_read() {
    let mut output = owner(65536, 65536);
    let (_, _, _, source) = warnings()
        .try_split_with_value(TerminalValue::Failed, &mut output)
        .unwrap();
    let retained = terminal(source.unwrap());
    let owned = TerminalRecord::failed(RequestIndex::new(0), BackendId::new("model"))
        .with_warnings(vec![RecordedWarning::LoadBufferingShape {
            load: fsl_replay_base::shared_wire::TransitionIdentity::owned(transition("load")),
            store: fsl_replay_base::shared_wire::TransitionIdentity::owned(transition("store")),
        }]);
    let retained_wire = OutcomeItem::wire_from_terminal_using(&retained, &mut output).unwrap();
    let owned_wire = OutcomeItem::wire_from_terminal_using(&owned, &mut output).unwrap();
    assert_eq!(retained_wire, owned_wire);
    let warning_wire = retained_wire["accounting"]["warnings"][0].clone();
    assert_eq!(warning_wire["code"], "memory.load-buffering-shape");
    let decoded: RecordedWarning = serde_json::from_value(warning_wire.clone()).unwrap();
    assert!(retained
        .warnings()
        .next()
        .unwrap()
        .equal_using(&decoded, &mut output)
        .unwrap());
    let original = retained.warnings().next().unwrap();
    let RecordedWarning::RetainedLoadBuffering(source) = &original else {
        panic!("original retained pair")
    };
    let (load, store) = source.fixture_pair();
    let borrowed = fsl_replay_base::proof_result::RecordedWarningView::LoadBufferingShape {
        load: fsl_replay_base::shared_wire::TransitionIdentity::borrowed(load),
        store: fsl_replay_base::shared_wire::TransitionIdentity::borrowed(store),
    };
    assert!(borrowed.equal_using(&decoded, &mut output).unwrap());
    assert!(decoded.equal_using(&borrowed, &mut output).unwrap());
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
    let mut output = owner(65536, 65536);
    let (_, _, _, source) = warnings()
        .try_split_with_value(TerminalValue::Failed, &mut output)
        .unwrap();
    let source = source.unwrap();
    let mut accounting =
        ItemAccounting::new(RequestIndex::new(0), AccountingSettlement::Result).unwrap();
    accounting
        .push_warning_once(source.iter().next().unwrap(), &mut output)
        .unwrap();
    let wire =
        OutcomeItem::wire_from_terminal_using(&terminal(source.clone()), &mut output).unwrap();
    let decoded: RecordedWarning =
        serde_json::from_value(wire["accounting"]["warnings"][0].clone()).unwrap();
    let work = output.work_units();
    accounting.push_warning_once(decoded, &mut output).unwrap();
    assert!(output.work_units() > work);
    let distinct = RecordedWarning::LoadBufferingShape {
        load: fsl_replay_base::shared_wire::TransitionIdentity::owned(transition("different-load")),
        store: fsl_replay_base::shared_wire::TransitionIdentity::owned(transition("store")),
    };
    accounting.push_warning_once(distinct, &mut output).unwrap();
    let wire = serde_json::to_value(&accounting).unwrap();
    assert_eq!(wire["warnings"].as_array().unwrap().len(), 2);
}

#[test]
#[trace("FR-226-AC-6")]
fn warning_retaining_wire_denial_does_not_drain_original_source() {
    let bytes = u64::try_from(fsl_replay_base::proof_result::shared_storage_bytes::<
        Vec<fsl_replay_base::proof_result::RecordWarning>,
    >())
    .unwrap();
    let mut output = owner(1024, bytes);
    let (native, _, _, source) = warnings()
        .try_split_with_value(TerminalValue::Failed, &mut output)
        .unwrap();
    let record = terminal(source.unwrap());
    assert!(matches!(
        ItemAccounting::from_terminal(&record),
        Err(AccountingError::OutputOwnerRequired)
    ));
    assert!(
        matches!(OutcomeItem::wire_from_terminal_using(&record, &mut output), Err(fsl_replay_base::result::CauseCodecError::OutputAdmission(OutputAdmissionFailure::OutputBytes { consumed, .. })) if consumed == bytes)
    );
    assert_eq!(native.len(), 1);
    let warning = record.warnings().next().unwrap();
    let RecordedWarning::RetainedLoadBuffering(warning) = warning else {
        unreachable!()
    };
    assert_eq!(warning.fixture_pair().0.operation(), "\"load\"");
    assert_eq!(output.output_bytes(), bytes);
}
