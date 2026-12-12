// SPDX-License-Identifier: AGPL-3.0-or-later
//! A proof capped from bytes, as the outcome item and the instance sum see it.

use crate::proof_result::read_proof_cap_fixtures::{basis_buffer, owner, proof, with_stream};
use crate::proof_result::settling::{set_cross_check, settled_record, storage_value, SettledEvidence};
use crate::proof_result::*;
use fsl_foundation::BackendId;
use fsl_foundation::RequestIndex;
use ix_trace_rs::trace;
use std::sync::Arc;

#[test]
#[trace(
    "FR-529-AC-12",
    "FSpec-FR-492-AC-8",
    "FR-621-AC-25",
    "FR-622-AC-3",
    "FR-226-AC-13"
)]
fn read_proof_cap_shared_keeps_original_arc_basis_and_certified_sibling() {
    let mut output = owner(200_000);
    let (native, sibling) = proof(Certification::Certified)
        .try_split_for_retention(&mut output)
        .unwrap();
    let TerminalValue::Shared(source) = &sibling else {
        panic!("one admitted original source");
    };
    let source = Arc::clone(source);
    let original_basis = basis_buffer(&native);
    let before = (output.work_units(), output.output_bytes());
    let mut record = settled_record(
        RequestIndex::new(7),
        BackendId::new("cap-fixture"),
        native,
        SettledEvidence::default(),
    );
    set_cross_check(
        &mut record,
        crate::CrossCheckRun::Ran(crate::CrossCheck {
            tool: "z3".to_owned(),
            verdict: crate::CrossCheckVerdict::Proved,
        }),
    );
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
    assert_eq!((output.work_units(), output.output_bytes()), before);
    assert_eq!(capped.value().category(), sibling.category());
    assert_eq!(
        crate::ItemLabel::of(capped.value()),
        crate::ItemLabel::Proved
    );
    assert_eq!(
        capped.value().certification(),
        Some(Certification::Uncertified)
    );
    assert_eq!(sibling.certification(), Some(Certification::Certified));
    assert_eq!(basis_buffer(capped.value()), original_basis);
    assert_eq!(
        crate::OutcomeAxes::of_record(capped.value(), false),
        crate::OutcomeAxes::of_record(&sibling, false)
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
    assert_eq!(
        (output.work_units(), output.output_bytes()),
        before,
        "idempotent cap reuses custody"
    );
    let wire = crate::OutcomeItem::wire_from_terminal_using(&capped, &mut output).unwrap();
    assert_eq!(wire["result"], "proved");
    assert_eq!(wire["category"], "success");
    assert_eq!(wire["certification"], "uncertified");
    assert_eq!(
        wire["cross_check"],
        serde_json::to_value(crate::CrossCheck {
            tool: "z3".to_owned(),
            verdict: crate::CrossCheckVerdict::Proved,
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
    let original_record = settled_record(
        RequestIndex::new(8),
        BackendId::new("cap-fixture"),
        sibling,
        SettledEvidence::default(),
    );
    let trusted = settled_record(
        RequestIndex::new(9),
        BackendId::new("cap-fixture"),
        proof(Certification::Trusted),
        SettledEvidence::default(),
    );
    assert_eq!(
        crate::combine_instance_records(&[capped, original_record, trusted]),
        2,
        "a capped proof is still a proof and the trusted premise is the weakest"
    );
}
