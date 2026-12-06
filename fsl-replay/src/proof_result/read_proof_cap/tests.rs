// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native source identity, effective certification, and byte-read cap refusal.

use super::*;
use crate::proof_result::{AppliedReduction, IncompleteCause, InconclusiveCause};
use crate::{BackendId, RequestIndex};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use ix_trace_rs::trace;

fn owner(bytes: u64) -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        work_units: 1_000_000,
        output_bytes: bytes,
    })
}

fn proof(certification: Certification) -> TerminalValue {
    TerminalValue::Proved {
        basis: ProofBasis::Reduced {
            reductions: vec![AppliedReduction::CopySwap {
                classes: vec![vec!["original-a".to_owned(), "original-b".to_owned()]],
            }],
        },
        certification,
    }
}

fn basis_buffer(value: &TerminalValue) -> *const AppliedReduction {
    let Some(ProofBasis::Reduced { reductions }) = value.proof_basis() else {
        panic!("the complete dynamic reduction basis is retained");
    };
    reductions.as_ptr()
}

fn with_stream(record: TerminalRecord) -> TerminalRecord {
    use fsl_foundation::budget::{DiagnosticGrant, DiagnosticWarningStream};
    let grant = DiagnosticGrant {
        retained_bytes: 4096,
        scalar_limits: filament_exact::ScalarLimits {
            integer_bits: 1024,
            decimal_digits: 1024,
            scale_expansion: 1024,
            text_input_bytes: 1024,
            text_scalars: 1024,
            normalized_scalars: 1024,
            unit_edges: 1024,
            value_occurrences: 1024,
            work_units: 1024,
            result_units: 1024,
            projection_bytes: 1024,
        },
        max_candidates: 8,
    };
    let cancel = filament_exact::Cancel::new();
    let diagnostics = grant.budget(&cancel);
    let reservation = crate::DiagnosticStreamReservation::new(&diagnostics).unwrap();
    record.with_load_buffering_diagnostics(reservation.finish(DiagnosticWarningStream::Complete {
        warnings: vec![],
        usage: diagnostics.usage(),
    }))
}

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
    let mut record =
        TerminalRecord::with_backend(RequestIndex::new(7), BackendId::new("cap-fixture"), native);
    record.cross_check = Some(crate::CrossCheckRun::Ran(crate::CrossCheck {
        tool: "z3".to_owned(),
        verdict: crate::CrossCheckVerdict::Proved,
    }));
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
    let TerminalValue::ProofView(view) = capped.storage_value() else {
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
    let original_record =
        TerminalRecord::with_backend(RequestIndex::new(8), BackendId::new("cap-fixture"), sibling);
    let trusted = TerminalRecord::with_backend(
        RequestIndex::new(9),
        BackendId::new("cap-fixture"),
        proof(Certification::Trusted),
    );
    assert_eq!(
        crate::combine_instance_records(&[capped, original_record, trusted]),
        2,
        "a capped proof is still a proof and the trusted premise is the weakest"
    );
}

#[test]
#[trace("FR-529-AC-12", "FSpec-FR-492-AC-8", "FR-226-AC-13")]
fn read_proof_cap_owned_zero_grant_moves_basis_and_preserves_record_metadata() {
    use crate::proof_result::warning_retention::TerminalWarnings;
    let original = with_stream(
        TerminalRecord::with_backend(
            RequestIndex::new(11),
            BackendId::new("cap-fixture"),
            proof(Certification::Certified),
        )
        .with_warnings(vec![crate::RecordedWarning::CrossCheckAbsent {
            tool: "z3".to_owned(),
        }]),
    );
    let stream = std::ptr::from_ref(original.load_buffering_diagnostics().unwrap().native());
    let original_basis = basis_buffer(original.value());
    let TerminalWarnings::Owned(warnings) = &original.warnings else {
        panic!("original owned warning vector");
    };
    let warning_buffer = warnings.as_ptr();
    let output = owner(0);
    let before = (output.work_units(), output.output_bytes());
    let _ = allocation_counter::measure(|| {});
    let mut result = None;
    let measured = allocation_counter::measure(|| {
        result = Some(original.cap_certification_from_bytes());
    });
    assert_eq!(measured.count_total, 0, "owned cap moves the basis inline");
    let returned = result.unwrap();
    assert!(std::ptr::eq(
        returned.load_buffering_diagnostics().unwrap().native(),
        stream
    ));
    assert_eq!((output.work_units(), output.output_bytes()), before);
    assert!(matches!(
        returned.storage_value(),
        TerminalValue::Proved { .. }
    ));
    assert_eq!(returned.request_index(), RequestIndex::new(11));
    assert_eq!(returned.backend().unwrap().as_str(), "cap-fixture");
    assert_eq!(
        returned.value().certification(),
        Some(Certification::Uncertified)
    );
    assert_eq!(basis_buffer(returned.value()), original_basis);
    let TerminalWarnings::Owned(warnings) = &returned.warnings else {
        panic!("same owned warnings after the cap");
    };
    assert_eq!(warnings.as_ptr(), warning_buffer);
    assert!(
        matches!(&warnings[0], crate::RecordedWarning::CrossCheckAbsent { tool } if tool == "z3")
    );
}

#[test]
#[trace("FR-529-AC-12", "FSpec-FR-492-AC-8", "FR-1052-AC-1")]
fn read_proof_cap_retention_and_withholding_reuse_one_original_source() {
    let native = proof(Certification::Certified);
    let original_basis = basis_buffer(&native);
    let mut output = owner(200_000);
    let (native, certified_sibling) = native.try_split_for_retention(&mut output).unwrap();
    let capped = native.cap_certification_from_bytes();
    assert!(output.output_bytes() > 0);
    let before = (output.work_units(), output.output_bytes());
    let (left, right) = capped.try_split_for_retention(&mut output).unwrap();
    assert_eq!((output.work_units(), output.output_bytes()), before);
    let (TerminalValue::ProofView(left_view), TerminalValue::ProofView(right_view)) =
        (&left, &right)
    else {
        panic!("cap retention reuses handles without nested outer Arc");
    };
    assert!(Arc::ptr_eq(left_view.source(), right_view.source()));
    let original = Arc::clone(right_view.source());
    let record = Box::new(TerminalRecord::with_backend(
        RequestIndex::new(13),
        BackendId::new("cap-fixture"),
        left,
    ));
    let box_pointer = std::ptr::from_ref(record.as_ref());
    let withheld = record.require_certified(&mut output).unwrap();
    assert_eq!(std::ptr::from_ref(withheld.as_ref()), box_pointer);
    assert_eq!((output.work_units(), output.output_bytes()), before);
    let TerminalValue::Inconclusive(InconclusiveCause::RetainedProofNotCertified(proof)) =
        withheld.value()
    else {
        panic!("withholding is its separate existing policy");
    };
    assert_eq!(proof.certification(), Certification::Uncertified);
    assert!(Arc::ptr_eq(proof.source(), &original));
    assert_eq!(basis_buffer(&right), original_basis);
    assert_eq!(original.certification(), Some(Certification::Certified));
    assert_eq!(
        certified_sibling.certification(),
        Some(Certification::Certified)
    );
}

#[test]
#[trace("FR-529-AC-12", "FSpec-FR-492-AC-8", "FSpec-FR-331-AC-8")]
fn read_proof_cap_preserves_other_certifications_nonproofs_and_vacuity() {
    let mut output = owner(200_000);
    for certification in [Certification::Trusted, Certification::Uncertified] {
        let native = proof(certification);
        let original_basis = basis_buffer(&native);
        let before = (output.work_units(), output.output_bytes());
        let unchanged = native.cap_certification_from_bytes();
        assert_eq!(unchanged.certification(), Some(certification));
        assert_eq!(basis_buffer(&unchanged), original_basis);
        assert_eq!((output.work_units(), output.output_bytes()), before);
    }
    for native in [
        TerminalValue::Tested,
        TerminalValue::Failed,
        TerminalValue::Incomplete(IncompleteCause::TimedOut),
    ] {
        let category = native.category();
        let label = crate::ItemLabel::of(&native);
        let before = (output.work_units(), output.output_bytes());
        let unchanged = native.cap_certification_from_bytes();
        assert_eq!(unchanged.category(), category);
        assert_eq!(crate::ItemLabel::of(&unchanged), label);
        assert_eq!((output.work_units(), output.output_bytes()), before);
    }
    let native = TerminalValue::Proved {
        basis: ProofBasis::Checks { success_checks: 0 },
        certification: Certification::Certified,
    };
    let capped = native.cap_certification_from_bytes();
    assert_eq!(
        capped.category(),
        filament_semantic_value::catalog::Category::Inconclusive
    );
    assert_eq!(
        crate::ItemLabel::of(&capped),
        crate::ItemLabel::Inconclusive
    );
    assert!(capped.vacuous_proof_cause().is_some());
    assert!(capped.inconclusive_cause().is_some());
    let before = (output.work_units(), output.output_bytes());
    let unchanged = Box::new(TerminalRecord::from_value(RequestIndex::new(17), capped))
        .require_certified(&mut output)
        .unwrap();
    assert!(unchanged.value().vacuous_proof_cause().is_some());
    assert_eq!((output.work_units(), output.output_bytes()), before);
}
