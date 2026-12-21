// SPDX-License-Identifier: AGPL-3.0-or-later
//! A proof capped from bytes, as the outcome item and the instance sum see it.

use filament_exact::{StorageBudget, StorageClass};
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::BackendId;
use fsl_foundation::RequestIndex;
use fsl_replay_base::proof_result::read_proof_cap_fixtures::{
    basis_buffer, owner, proof, with_stream,
};
use fsl_replay_base::proof_result::settling::storage_value;
use fsl_replay_base::proof_result::*;
use fsl_replay_base::test_support::fixture_bounds;
use fsl_replay_settle::{settle::TerminalRecordCrossCheck, TerminalRecord};
use ix_trace_rs::trace;
use std::sync::Arc;

#[test]
#[trace("FR-529-AC-12", "FSpec-FR-492-AC-8", "FR-622-AC-3", "FR-226-AC-13")]
fn read_proof_cap_shared_keeps_original_arc_basis_and_certified_sibling() {
    let mut output = owner(200_000);
    let storage = StorageBudget::new(StorageClass::Retained, 200_000);
    let wire_limits = WireLimits::new(fixture_bounds(), &storage);
    let (native, sibling) = proof(Certification::Certified)
        .try_split_for_retention(wire_limits.bounds, wire_limits.storage)
        .unwrap_or_else(|(_, stop)| std::panic::panic_any(stop));
    let TerminalValue::Shared(source) = &sibling else {
        panic!("one admitted original source");
    };
    let source = Arc::clone(source);
    let original_basis = basis_buffer(&native);
    let before = storage.live();
    let record = TerminalRecord::from_nonrefuting_value(
        RequestIndex::new(7),
        BackendId::new("cap-fixture"),
        native,
    )
    .expect("proof");
    let record = with_stream(record);
    let stream = std::ptr::from_ref(record.load_buffering_diagnostics().unwrap().native());
    let _ = allocation_counter::measure(|| {});
    let mut capped = None;
    let measured = allocation_counter::measure(|| {
        capped = Some(record.cap_certification_from_bytes());
    });
    assert_eq!(
        measured.count_total, 0,
        "existing custody needs no allocation"
    );
    let capped = capped.unwrap();
    assert!(std::ptr::eq(
        capped.load_buffering_diagnostics().unwrap().native(),
        stream
    ));
    assert_eq!(storage.live(), before);
    assert_eq!(capped.value().category(), sibling.category());
    assert_eq!(
        fsl_replay_base::outcome::label::ItemLabel::of(capped.value()),
        fsl_replay_base::outcome::label::ItemLabel::Proved
    );
    assert_eq!(
        capped.value().certification(),
        Some(Certification::Uncertified)
    );
    assert_eq!(sibling.certification(), Some(Certification::Certified));
    assert_eq!(basis_buffer(capped.value()), original_basis);
    assert_eq!(
        fsl_replay_base::proof_result::axes::OutcomeAxes::of_record(capped.value(), false),
        fsl_replay_base::proof_result::axes::OutcomeAxes::of_record(&sibling, false)
    );
    let TerminalValue::ProofView(view) = storage_value(&capped) else {
        panic!("checked effective proof view");
    };
    assert!(Arc::ptr_eq(view.source(), &source));
    assert_eq!(
        view.original_value().certification(),
        Some(Certification::Certified)
    );
    let capped = capped.cap_certification_from_bytes();
    assert_eq!(storage.live(), before, "idempotent cap reuses custody");
    let wire =
        crate::outcome::OutcomeItem::wire_from_terminal_using(&capped, &mut output, &wire_limits)
            .unwrap_or_else(|error| std::panic::panic_any(error));
    assert_eq!(wire["result"], "proved");
    assert_eq!(wire["category"], "success");
    assert_eq!(wire["certification"], "uncertified");
    assert!(wire["cross_check"].is_null());
    // A reduced proof has no SMT check. Exercise the matching-report cap
    // with the bounded proof the cross-check table actually admits.
    let bounded = TerminalRecord::proved_by_replay(
        RequestIndex::new(8),
        BackendId::new("cap-fixture"),
        3,
    )
    .with_cross_check(
        fsl_replay_base::proof_result::cross_check_vocabulary::CrossCheckRun::Ran(fsl_replay_base::proof_result::cross_check_vocabulary::CrossCheck {
            tool: "z3".to_owned(),
            verdict: fsl_replay_base::proof_result::cross_check_vocabulary::CrossCheckVerdict::Proved,
        }),
    ).expect("matching report");
    let bounded = bounded.cap_certification_from_bytes();
    let checked_wire =
        crate::outcome::OutcomeItem::wire_from_terminal_using(&bounded, &mut output, &wire_limits)
            .unwrap_or_else(|error| std::panic::panic_any(error));
    assert_eq!(checked_wire["certification"], "uncertified");
    assert_eq!(
        checked_wire["cross_check"],
        serde_json::to_value(fsl_replay_base::proof_result::cross_check_vocabulary::CrossCheck {
            tool: "z3".to_owned(),
            verdict: fsl_replay_base::proof_result::cross_check_vocabulary::CrossCheckVerdict::Proved,
        })
        .unwrap()
    );
    assert!(wire["cause"].is_null());
    assert_eq!(
        wire["basis"],
        serde_json::to_value(sibling.proof_basis().unwrap()).unwrap()
    );
    assert_eq!(sibling.certification(), Some(Certification::Certified));
    assert_eq!(basis_buffer(capped.value()), original_basis);
}
