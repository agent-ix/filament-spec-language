// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source and registry invariants of the narrow plugin-refusal constructor.

use super::*;
use crate::test_support::fixture_bounds;
use filament_exact::{StorageBudget, StorageClass};
use ix_trace_rs::trace;

fn owner() -> StorageBudget {
    StorageBudget::new(StorageClass::Retained, 65536)
}

fn shared_fixture(value: TerminalValue, storage: &StorageBudget) -> TerminalValue {
    // Exercise the public storage form independently of the scalar inline
    // optimization. Its real source allocation is admitted on this owner.
    let lease = RetainedOutput::<TerminalValue>::reserve(fixture_bounds(), storage).unwrap();
    TerminalValue::Shared(RetainedOutput::from_reserved(value, lease))
}

#[test]
#[trace("FR-069-AC-1", "FSpec-FR-331-AC-87")]
fn plugin_refusal_value_preserves_shared_source_and_backend_without_new_admission() {
    let original = TerminalValue::Unsupported(UnavailabilityCause::RecoveryView {
        predicate: "original-predicate".repeat(32),
    });
    let storage = owner();
    let (original, sibling) = original
        .try_split_for_retention(fixture_bounds(), &storage)
        .unwrap();
    let identity = original.native_value() as *const TerminalValue;
    let TerminalValue::Unsupported(UnavailabilityCause::RecoveryView { predicate }) =
        original.native_value()
    else {
        unreachable!()
    };
    let buffer = predicate.as_ptr();
    let used = storage.live();
    let backend = BackendId::new("original-provider");
    let backend_buffer = backend.as_str().as_ptr();
    let record =
        TerminalRecord::from_plugin_refusal_value(RequestIndex::new(9), backend, original).unwrap();
    assert!(std::ptr::eq(record.value(), identity));
    let TerminalValue::Unsupported(UnavailabilityCause::RecoveryView { predicate }) =
        record.value()
    else {
        panic!("original refusal kind")
    };
    assert_eq!(predicate.as_ptr(), buffer);
    assert_eq!(record.backend().unwrap().as_str().as_ptr(), backend_buffer);
    assert_eq!(record.request_index(), RequestIndex::new(9));
    assert_eq!(record.value().category(), Category::Unsupported);
    assert_eq!(storage.live(), used);
    assert!(matches!(record.into_value(), TerminalValue::Shared(_)));
    assert!(std::ptr::eq(sibling.native_value(), identity));
}

#[test]
#[trace("FR-069-AC-1", "FSpec-FR-331-AC-87")]
fn plugin_refusal_value_preserves_both_decline_registries_and_fsl_metadata() {
    let storage = owner();
    let fsl = shared_fixture(
        TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            code: DeclineCode::Fsl(Code::MissingDeclaration),
        },
        &storage,
    );
    let identity = fsl.native_value() as *const TerminalValue;
    let record = TerminalRecord::from_plugin_refusal_value(
        RequestIndex::new(0),
        BackendId::new("provider"),
        fsl,
    )
    .unwrap();
    assert!(std::ptr::eq(record.value(), identity));
    assert!(matches!(
        record.value(),
        TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            code: DeclineCode::Fsl(Code::MissingDeclaration)
        }
    ));
    let diagnostic = record
        .diagnostic()
        .expect("same FSL decline metadata as the original constructor");
    assert_eq!(diagnostic.code(), Code::MissingDeclaration.as_str());
    assert_eq!(diagnostic.cause(), ProofRefusalCause::InvalidInput.as_str());

    let code = Std001Code::new("kani_corpus_identity_collision").unwrap();
    assert!(!code.is_registered());
    let std001 = shared_fixture(
        TerminalValue::Declined {
            cause: ProofRefusalCause::Refused,
            code: DeclineCode::Std001(code),
        },
        &storage,
    );
    let identity = std001.native_value() as *const TerminalValue;
    let record = TerminalRecord::from_plugin_refusal_value(
        RequestIndex::new(1),
        BackendId::new("provider"),
        std001,
    )
    .unwrap();
    assert!(std::ptr::eq(record.value(), identity));
    assert!(
        matches!(record.value(), TerminalValue::Declined { code: DeclineCode::Std001(actual), .. } if *actual == code)
    );
    assert_eq!(record.value().category(), Category::Refusal);
    assert!(
        record.diagnostic().is_none(),
        "no remapping of STD-001 into the FSL catalog"
    );
}

#[test]
#[trace("FR-069-AC-1", "FSpec-FR-331-AC-87")]
fn plugin_refusal_value_rejects_nonrefusals_with_original_storage() {
    let storage = owner();
    for value in [
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        },
        TerminalValue::Refuted,
        TerminalValue::Tested,
        TerminalValue::Inconclusive(InconclusiveCause::NoInstance),
    ] {
        let category = value.category();
        let original = shared_fixture(value, &storage);
        let identity = original.native_value() as *const TerminalValue;
        let (returned, refusal) = *TerminalRecord::from_plugin_refusal_value(
            RequestIndex::new(0),
            BackendId::new("provider"),
            original,
        )
        .unwrap_err();
        assert_eq!(refusal, TerminalRecordRefusal::NotAPluginRefusal(category));
        assert!(std::ptr::eq(returned.native_value(), identity));
        assert!(matches!(returned, TerminalValue::Shared(_)));
        assert_eq!(returned.category(), category);
    }
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn plugin_refusal_value_keeps_existing_incomplete_shared_and_inline_failures() {
    let storage = owner();
    let original = TerminalValue::Incomplete(IncompleteCause::PrecisionBudget {
        lower: Box::new(crate::test_support::fixture_exact(0)),
        upper: Box::new(crate::test_support::fixture_exact(1)),
    });
    let (original, sibling) = original
        .try_split_for_retention(fixture_bounds(), &storage)
        .unwrap();
    assert!(matches!(original, TerminalValue::IncompleteShared(_)));
    let cause = original.incomplete_cause().unwrap() as *const IncompleteCause;
    let record = TerminalRecord::from_plugin_refusal_value(
        RequestIndex::new(0),
        BackendId::new("provider"),
        original,
    )
    .unwrap();
    assert!(std::ptr::eq(
        record.value().incomplete_cause().unwrap(),
        cause
    ));
    assert!(std::ptr::eq(sibling.incomplete_cause().unwrap(), cause));
    assert!(matches!(
        record.into_value(),
        TerminalValue::IncompleteShared(_)
    ));

    for value in [
        TerminalValue::Failed,
        TerminalValue::ToolFailed(ToolFailure::Crash),
        TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(fsl_foundation::stop_record::StopRecord::search_limit(
                "test.stop",
                1,
                2,
            )),
        }),
    ] {
        let category = value.category();
        let record = TerminalRecord::from_plugin_refusal_value(
            RequestIndex::new(1),
            BackendId::new("provider"),
            value,
        )
        .unwrap();
        assert_eq!(record.value().category(), category);
        assert!(!matches!(record.into_value(), TerminalValue::Shared(_)));
    }
}

#[test]
#[trace("FSpec-FR-331-AC-87")]
fn plugin_refusal_value_returns_malformed_native_cause_instead_of_rewriting_it() {
    let transition = fsl_eval::simulation::model::ScheduledIdentity {
        operation: r#""tick""#.to_owned(),
        receiver: crate::test_support::fixture_object_reference(
            crate::test_support::fixture_universe(1),
            crate::test_support::fixture_effective(2),
            "n",
        ),
        arguments: Vec::new(),
    };
    let drawn_transition = filament_semantic_value::model_transition::ModelTransition::new(
        r#""tick""#.to_owned(),
        Some(fsl_eval::simulation::model::reference_canonical_text(&transition.receiver).unwrap()),
        Vec::new(),
        filament_canonical::Limits::new(65536),
    )
    .unwrap();
    let cause = Box::new(fsl_eval::simulation::model::NotMarkov {
        state: fsl_eval::simulation::StateKey::from_canonical_bytes(br#""healthy""#.to_vec()),
        transition,
        drawn_transition,
        random: Vec::new(),
        post_states: 1,
        post_state_examples: Vec::new(),
    });
    let identity = cause.as_ref() as *const fsl_eval::simulation::model::NotMarkov;
    let storage = owner();
    let (original, sibling) = TerminalValue::Unsupported(UnavailabilityCause::NotMarkov(cause))
        .try_split_for_retention(fixture_bounds(), &storage)
        .unwrap();
    let used = storage.live();
    let (returned, refusal) = *TerminalRecord::from_plugin_refusal_value(
        RequestIndex::new(0),
        BackendId::new("provider"),
        original,
    )
    .unwrap_err();
    assert_eq!(refusal, TerminalRecordRefusal::InvalidNotMarkov);
    let TerminalValue::Unsupported(UnavailabilityCause::NotMarkov(cause)) = returned.native_value()
    else {
        panic!("do not rewrite the invalid source to Failed")
    };
    assert!(std::ptr::eq(cause.as_ref(), identity));
    assert_eq!(cause.post_states, 1);
    assert!(std::ptr::eq(
        returned.native_value(),
        sibling.native_value()
    ));
    assert_eq!(storage.live(), used);
}
