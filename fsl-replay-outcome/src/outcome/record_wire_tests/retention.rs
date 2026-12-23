// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retained terminal values written as outcome items.

use crate::retention_fixtures::{original, reduction_buffer, uncertified_proof};
use filament_exact::{StorageBudget, StorageClass};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::proof_result::RetainedUncertifiedProofExt as _;
use fsl_replay_base::proof_result::*;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::test_support::fixture_bounds;
use ix_trace_rs::trace;
use std::sync::Arc;

#[test]
#[trace("FSpec-FR-331-AC-87", "FR-069-AC-1", "FR-069-AC-4")]
fn terminal_retention_has_native_wire_label_and_preserves_record_storage() {
    use crate::outcome::OutcomeItem;
    use fsl_foundation::RequestIndex;
    use fsl_replay_base::bounds::{BoundExceeded, ReplayLimits};
    use fsl_replay_base::proof_result::{
        measured_encoded_bytes, read_backend_provider_envelope, BackendProviderSource,
        ProofResultRefusal,
    };
    use fsl_replay_settle::TerminalRecord;
    let mut output = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 1024,
    });
    let storage = StorageBudget::new(StorageClass::Retained, 65536);
    let wire_limits = WireLimits::new(fixture_bounds(), &storage);
    let (left, right) = original()
        .try_split_for_retention(wire_limits.bounds, wire_limits.storage)
        .unwrap_or_else(|(_, stop)| std::panic::panic_any(stop));
    let native = left.native_value() as *const TerminalValue;
    let owned = TerminalRecord::from_nonrefuting_value(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("backend"),
        original(),
    )
    .expect("the original unsupported value is nonrefuting");
    let record = TerminalRecord::from_nonrefuting_value(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("backend"),
        left,
    )
    .expect("the retained unsupported value is nonrefuting");
    assert!(std::ptr::eq(record.value(), native));
    assert_eq!(record.value().category(), owned.value().category());
    assert_eq!(
        record.value().measured_bytes(),
        owned.value().measured_bytes()
    );
    let shared_wire = OutcomeItem::wire_from_terminal_using(&record, &mut output, &wire_limits)
        .unwrap_or_else(|error| std::panic::panic_any(error));
    let owned_wire = OutcomeItem::wire_from_terminal_using(&owned, &mut output, &wire_limits)
        .unwrap_or_else(|error| std::panic::panic_any(error));
    assert_eq!(shared_wire, owned_wire);
    assert_eq!(shared_wire["result"], "unsupported");
    assert_eq!(shared_wire["cause"]["kind"], "recovery-view");
    assert!(std::ptr::eq(right.native_value(), native));
    let source = BackendProviderSource {
        backend_identity: "backend".to_owned(),
        items: vec![record],
    };
    let owned_source = BackendProviderSource {
        backend_identity: "backend".to_owned(),
        items: vec![owned],
    };
    let limits = ReplayLimits { input_bytes: 65536 };
    let measured = measured_encoded_bytes(&source, limits).expect("measure shared native value");
    assert_eq!(
        measured,
        measured_encoded_bytes(&owned_source, limits).expect("measure owned native value")
    );
    let exact = ReplayLimits {
        input_bytes: u64::try_from(measured).unwrap(),
    };
    let envelopes = read_backend_provider_envelope(&source, exact).expect("exact bound admits");
    assert_eq!(envelopes.len(), 1);
    assert!(std::ptr::eq(envelopes[0].record().value(), native));
    let short = ReplayLimits {
        input_bytes: exact.input_bytes - 1,
    };
    assert_eq!(
        read_backend_provider_envelope(&source, short).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: short.input_bytes,
            actual: measured
        })
    );
    assert!(matches!(
        source.items.into_iter().next().unwrap().into_value(),
        TerminalValue::Shared(_)
    ));
}

#[test]
#[trace("FSpec-FR-331-AC-87", "FR-069-AC-1")]
fn shared_terminal_observations_preserve_scalar_verdict_and_evidence_guards() {
    use crate::outcome::OutcomeItem;
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::proof_result::axes::OutcomeAxes;
    use fsl_replay_base::proof_result::{Certification, TerminalRecordRefusal};
    use fsl_replay_settle::TerminalRecord;
    // Public storage may wrap a scalar even though the splitting policy
    // keeps it inline. Admit those fixture sources on the same real owner
    // so normalization is tested independently of that optimization.
    fn retained(value: TerminalValue, wire: &WireLimits<'_>) -> TerminalValue {
        TerminalValue::Shared(
            RetainedOutput::admit(value, wire.bounds, wire.storage)
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
        )
    }
    let mut output = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 1024,
    });
    let storage = StorageBudget::new(StorageClass::Retained, 65536);
    let wire_limits = WireLimits::new(fixture_bounds(), &storage);
    let proof = retained(
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        },
        &wire_limits,
    );
    assert!(matches!(proof.proof_basis(), Some(ProofBasis::Exhaustive)));
    assert_eq!(proof.certification(), Some(Certification::Certified));
    assert_eq!(
        proof.category(),
        filament_semantic_value::catalog::Category::Success
    );
    assert_eq!(
        fsl_replay_base::outcome::label::ItemLabel::of(&proof),
        fsl_replay_base::outcome::label::ItemLabel::Proved
    );
    assert_eq!(
        OutcomeAxes::of_record(&proof, false),
        OutcomeAxes::of_record(proof.native_value(), false)
    );
    let source = TerminalRecord::from_nonrefuting_value(
        RequestIndex::new(0),
        BackendId::new("backend"),
        proof,
    )
    .expect("the shared proof is nonrefuting");
    let wire = OutcomeItem::wire_from_terminal_using(&source, &mut output, &wire_limits)
        .unwrap_or_else(|error| std::panic::panic_any(error));
    assert_eq!(wire["result"], "proved");
    assert_eq!(wire["certification"], "certified");

    let record = TerminalRecord::from_nonrefuting_value(
        RequestIndex::new(1),
        BackendId::new("backend"),
        retained(
            TerminalValue::Unsupported(UnavailabilityCause::Disposition),
            &wire_limits,
        ),
    )
    .expect("non-refuted outcome");
    assert!(record.settled_by_disposition());
    assert!(
        record.diagnostic().is_some(),
        "shared disposition keeps its required diagnostic"
    );
    assert!(record.disposition_detail().is_some());

    let refuted = retained(TerminalValue::Refuted, &wire_limits);
    assert!(matches!(
        TerminalRecord::from_nonrefuting_value(
            RequestIndex::new(2),
            BackendId::new("backend"),
            refuted,
        ),
        Err(TerminalRecordRefusal::RefutedWithoutCounterexample)
    ));

    let cancelled = retained(
        TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(StopRecord::interruption(
                filament_exact::CancelCause::Requested,
            )),
        }),
        &wire_limits,
    );
    assert!(matches!(
        cancelled.incomplete_cause(),
        Some(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
    let observed = storage.live();
    assert_eq!(
        cancelled.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
    assert!(cancelled.proof_basis().is_none());
    assert!(cancelled.certification().is_none());
    assert_eq!(
        storage.live(),
        observed,
        "borrowing a source materializes nothing"
    );
}

#[test]
#[trace("FR-1052-AC-1", "FR-1052-AC-5", "FSpec-FR-331-AC-87")]
fn certification_policy_retains_basis_once_and_wire_view_keeps_same_source() {
    use crate::outcome::OutcomeItem;
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_settle::TerminalRecord;
    let record = Box::new(
        TerminalRecord::from_nonrefuting_value(
            RequestIndex::new(3),
            BackendId::new("backend"),
            uncertified_proof(),
        )
        .expect("uncertified proof"),
    );
    let address = record.as_ref() as *const TerminalRecord;
    let basis = reduction_buffer(record.value());
    let mut output = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 1024,
    });
    let storage = StorageBudget::new(StorageClass::Retained, 65536);
    let wire_limits = WireLimits::new(fixture_bounds(), &storage);
    let mut record = record
        .require_certified(wire_limits.bounds, wire_limits.storage)
        .unwrap_or_else(|(_, stop)| std::panic::panic_any(stop));
    assert!(std::ptr::eq(record.as_ref(), address));
    assert_eq!(
        storage.live(),
        u64::try_from(TerminalValue::retention_bytes()).unwrap()
    );
    let TerminalValue::Inconclusive(InconclusiveCause::RetainedProofNotCertified(proof)) =
        record.value()
    else {
        panic!("the policy retains the original proof cause")
    };
    assert_eq!(proof.certification(), Certification::Uncertified);
    let ProofBasis::Reduced { reductions } = proof.basis() else {
        panic!("original reduced basis")
    };
    assert_eq!(reductions.as_ptr(), basis);
    let lifetime = Arc::downgrade(proof.source());
    assert_eq!(lifetime.strong_count(), 1);
    let item = OutcomeItem::from_terminal_using(&mut record, &mut output, &wire_limits)
        .unwrap_or_else(|error| std::panic::panic_any(error));
    assert_eq!(
        lifetime.strong_count(),
        2,
        "the output retains the same source handle"
    );
    drop(record);
    assert_eq!(lifetime.strong_count(), 1);
    let wire = serde_json::to_value(&item).expect("native basis serializer");
    assert_eq!(wire["result"], "inconclusive");
    assert_eq!(wire["cause"]["kind"], "proof-not-certified");
    assert_eq!(wire["cause"]["certification"], "uncertified");
    assert_eq!(
        wire["cause"]["basis"],
        serde_json::json!({"type":"reduced","reductions":[{"type":"partial-order","proviso":"breadth-first-revisit"}]})
    );
    assert_eq!(reduction_buffer(&lifetime.upgrade().unwrap()), basis);
    drop(item);
    assert_eq!(lifetime.strong_count(), 0);
}
