// SPDX-License-Identifier: AGPL-3.0-or-later
//! Terminal records written as outcome items.

use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::catalog::Category;
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_eval::temporal::TemporalOutcome;
use fsl_foundation::BackendId;
use fsl_foundation::RequestIndex;
use fsl_replay_base::bounds::{BoundExceeded, ReplayLimits};
use fsl_replay_base::proof_result::measured_encoded_bytes;
use fsl_replay_base::proof_result::refinement_values::RetainedRefinementReplayParityExt as _;
use fsl_replay_base::proof_result::tests::source;
use fsl_replay_base::proof_result::*;
use fsl_replay_base::result::terminal_data::{IncompleteCause, RetainedClauseSemanticIncomplete};
use fsl_replay_base::result::{DisagreementCause, ReplayResultVerdict};
use fsl_replay_settle::TerminalRecord;
use ix_trace_rs::trace;

/// The temporal and terminal views keep one original semantic diagnostic.
#[test]
#[ix_trace_rs::trace("FSpec-FR-331-AC-87", "FR-069-AC-4")]
fn temporal_shared_family_cause_keeps_original_arc_through_terminal_wire() {
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use fsl_foundation::semantic_incomplete::{IncompleteFields, SemanticIncomplete};
    use std::sync::Arc;

    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 100_000,
        output_bytes: 100_000,
    });
    let outcome = TemporalOutcome::FamilyIncomplete(Box::new(SemanticIncomplete {
        code: "semantic_incomplete".to_owned(),
        cause: "missing-value".to_owned(),
        fields: IncompleteFields::Projected(None),
        occurrence_index: Some(9),
        value_path: None,
        source: None,
    }))
    .try_share_family(&mut owner)
    .expect("one admitted temporal source");
    let TemporalOutcome::FamilyIncompleteShared(source) = &outcome else {
        panic!("the original temporal family cause is shared");
    };
    let original = Arc::as_ptr(source);
    let used = owner.output_bytes();
    let terminal = TerminalRecord::incomplete(
        RequestIndex::new(0),
        BackendId::new("temporal"),
        IncompleteCause::SharedFamilySemanticIncomplete(Arc::clone(source)),
    );
    assert_eq!(Arc::strong_count(source), 2);
    assert_eq!(
        owner.output_bytes(),
        used,
        "forwarding a handle needs no retention"
    );
    let cause = terminal.value().incomplete_cause().expect("incomplete");
    assert!(std::ptr::eq(
        cause.semantic_cause().expect("semantic cause"),
        original
    ));
    assert_eq!(cause.as_str(), "family-semantic-incomplete");
    assert!(terminal.value().measured_bytes() > 0);
    let wire = crate::outcome::OutcomeItem::wire_from_terminal_using(&terminal, &mut owner)
        .expect("the same owner funds canonical output");
    assert_eq!(wire["cause"]["kind"], "family-semantic-incomplete");
    assert_eq!(wire["cause"]["code"], "semantic_incomplete");
    assert_eq!(wire["cause"]["cause"], "missing-value");
    assert_eq!(wire["cause"]["occurrence_index"], 9);
    assert_eq!(Arc::strong_count(source), 2, "the encoder only borrows");
    assert!(std::ptr::eq(
        cause.semantic_cause().expect("same source"),
        original
    ));
    drop(outcome);
    assert!(std::ptr::eq(
        cause.semantic_cause().expect("terminal retains source"),
        original
    ));
}

#[test]
#[ix_trace_rs::trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15", "FR-069-AC-4")]
fn existing_shared_semantic_cause_moves_once_and_keeps_all_wire_fields() {
    use filament_semantic_value::catalog::projection::ProjectedFields;
    use filament_semantic_value::value_path::{
        InvocationBinding, InvocationIdentity, ObservationIdentity, RuntimeValuePath,
        ValuePathStep, ValuePathSubject,
    };
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use fsl_foundation::semantic_incomplete::{IncompleteFields, SemanticIncomplete};
    use std::sync::Arc;

    let make = || {
        let observation = |identity: &str| ObservationIdentity {
            authority: "test".to_owned(),
            identity: identity.to_owned(),
        };
        SemanticIncomplete {
            code: "semantic_incomplete".to_owned(),
            cause: "missing-value".to_owned(),
            fields: IncompleteFields::Projected(Some(ProjectedFields::default())),
            occurrence_index: Some(5),
            value_path: Some(RuntimeValuePath {
                observation: observation("request"),
                subject: ValuePathSubject::Invocation {
                    invocation: InvocationIdentity::Observation(observation("invocation")),
                    binding: InvocationBinding::Parameter("actual".to_owned()),
                },
                steps: vec![
                    ValuePathStep::Member("retained".to_owned()),
                    ValuePathStep::MapKey(filament_exact::Value::Boolean(true)),
                ],
            }),
            source: None,
        }
    };
    let original = Arc::new(make());
    let original_pointer = Arc::as_ptr(&original);
    let original_code = original.code.as_ptr();
    let lifetime = Arc::downgrade(&original);
    let terminal = TerminalRecord::incomplete(
        RequestIndex::new(0),
        BackendId::new("protocol"),
        IncompleteCause::SharedFamilySemanticIncomplete(original),
    );
    assert_eq!(lifetime.strong_count(), 1, "the existing handle is moved");
    let native = terminal
        .value()
        .incomplete_cause()
        .unwrap()
        .semantic_cause()
        .unwrap();
    assert!(std::ptr::eq(native, original_pointer));
    assert_eq!(native.code.as_ptr(), original_code);
    let owned = TerminalRecord::incomplete(
        RequestIndex::new(0),
        BackendId::new("protocol"),
        IncompleteCause::FamilySemanticIncomplete(Box::new(make())),
    );
    assert_eq!(
        terminal.value().measured_bytes(),
        owned.value().measured_bytes()
    );
    assert!(terminal.value().measured_bytes() > 0);
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 768, // cumulative over the three encodings below
        output_bytes: 65_536,
    });
    let wire =
        crate::outcome::OutcomeItem::wire_from_terminal_using(&terminal, &mut owner).unwrap();
    assert_eq!(
        wire,
        crate::outcome::OutcomeItem::wire_from_terminal_using(&owned, &mut owner).unwrap(),
    );
    assert_eq!(wire["cause"]["kind"], "family-semantic-incomplete");
    assert_eq!(wire["cause"]["code"], "semantic_incomplete");
    assert_eq!(wire["cause"]["cause"], "missing-value");
    assert_eq!(wire["cause"]["fields"], serde_json::json!({}));
    assert_eq!(wire["cause"]["occurrence_index"], 5);
    assert_eq!(
        wire["cause"]["value_path"]["root"]["observation"]["identity"],
        "request"
    );
    assert_eq!(
        wire["cause"]["value_path"]["steps"],
        serde_json::json!([
            {"tag": "member", "name": "retained"},
            {"tag": "map_key", "key": {"kind": "boolean", "value": true}},
        ])
    );
    let mut denied_output = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 256,
        output_bytes: 0,
    });
    assert!(matches!(
        crate::outcome::OutcomeItem::wire_from_terminal_using(&terminal, &mut denied_output),
        Err(fsl_replay_base::result::CauseCodecError::OutputAdmission(
            fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { consumed: 0, .. }
        ))
    ));
    assert_eq!(denied_output.output_bytes(), 0);
    assert!(std::ptr::eq(
        terminal
            .value()
            .incomplete_cause()
            .unwrap()
            .semantic_cause()
            .unwrap(),
        original_pointer,
    ));
    let index = terminal.request_index();
    let backend = terminal
        .backend()
        .expect("the original temporal record names its backend")
        .clone();
    let value = match terminal.into_value() {
        TerminalValue::Incomplete(cause) => TerminalValue::IncompleteShared(Arc::new(cause)),
        _ => unreachable!(),
    };
    let outer =
        fsl_replay_base::proof_result::TerminalRecord::decoded_observation(index, backend, value);
    assert_eq!(lifetime.strong_count(), 1);
    assert_eq!(
        wire,
        crate::outcome::OutcomeItem::wire_from_terminal_using(&outer, &mut owner).unwrap()
    );
    assert!(std::ptr::eq(
        outer
            .value()
            .incomplete_cause()
            .unwrap()
            .semantic_cause()
            .unwrap(),
        original_pointer,
    ));
    drop(outer);
    assert_eq!(
        lifetime.strong_count(),
        0,
        "the one native source is released"
    );
}

#[test]
#[ix_trace_rs::trace("FR-630-AC-14", "FR-069-AC-4", "FSpec-FR-331-AC-87")]
fn retained_refinement_parity_keeps_native_identity_wire_and_reader_bound() {
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement;
    use fsl_replay_base::proof_result::refinement_values::RetainedRefinementReplayParity;
    use std::sync::Arc;

    let parity = || DisagreementCause::Witness {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Violation),
        given: None,
        derived: None,
        failure: fsl_replay_base::result::WitnessFailure::Separation {
            step: fsl_foundation::witness::SeparationStep::Body,
            reason: fsl_replay_base::result::SeparationReason::Refused(
                fsl_replay_base::result::SeparationRefusal {
                    code: "invalid_runtime_input".to_owned(),
                    cause: "original-refinement-parity".repeat(64),
                    fields: std::collections::BTreeMap::new(),
                },
            ),
        },
    };
    // The fixture supplies an already shared native source. Admission of
    // the production source allocation belongs to the provider's controls.
    let original = Arc::new(RefinementTraceSettlement::Inconclusive(parity()));
    let RefinementTraceSettlement::Inconclusive(original_cause) = original.as_ref() else {
        unreachable!();
    };
    let original_cause = original_cause as *const DisagreementCause;
    let retained = RetainedRefinementReplayParity::new(Arc::clone(&original))
        .expect("the checked source is inconclusive");
    assert!(std::ptr::eq(retained.cause(), original_cause));
    drop(original);

    let retained = source(vec![TerminalRecord::from_nonrefuting_value(
        RequestIndex::new(0),
        BackendId::new("kani-backend-1"),
        TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(retained)),
    )
    .expect("the retained parity cause is nonrefuting")]);
    let owned = source(vec![TerminalRecord::from_nonrefuting_value(
        RequestIndex::new(0),
        BackendId::new("kani-backend-1"),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(parity())),
    )
    .expect("the owned parity cause is nonrefuting")]);
    let TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(handle)) =
        retained.items[0].value()
    else {
        panic!("the terminal keeps the checked original replay source");
    };
    assert!(std::ptr::eq(handle.cause(), original_cause));
    assert_eq!(
        retained.items[0]
            .value()
            .inconclusive_cause()
            .unwrap()
            .as_str(),
        "replay-parity",
    );
    assert_eq!(retained.items[0].value().category(), Category::Inconclusive);
    assert_eq!(
        retained.items[0].value().measured_bytes(),
        owned.items[0].value().measured_bytes(),
    );
    assert!(retained.items[0].value().measured_bytes() > 1024);
    let measured = measured_encoded_bytes(&retained, ReplayLimits::default()).unwrap();
    assert_eq!(
        measured,
        measured_encoded_bytes(&owned, ReplayLimits::default()).unwrap(),
    );
    let exact = ReplayLimits::default().with_input_bytes(u64::try_from(measured).unwrap());
    let envelopes = read_backend_provider_envelope(&retained, exact).unwrap();
    assert_eq!(envelopes.len(), 1);
    assert!(std::ptr::eq(envelopes[0].record(), &retained.items[0]));
    assert_eq!(
        envelopes[0].inconclusive_cause().unwrap().as_str(),
        "replay-parity"
    );
    let short = exact.with_input_bytes(exact.input_bytes - 1);
    assert_eq!(
        read_backend_provider_envelope(&retained, short).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: short.input_bytes,
            actual: measured,
        }),
    );

    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 128,
        output_bytes: 65_536,
    });
    let retained_wire =
        crate::outcome::OutcomeItem::wire_from_terminal_using(&retained.items[0], &mut owner)
            .expect("the caller funds projection of the retained native cause");
    let owned_wire =
        crate::outcome::OutcomeItem::wire_from_terminal_using(&owned.items[0], &mut owner)
            .expect("the same caller funds the existing owned projection");
    assert_eq!(retained_wire, owned_wire);
    assert_eq!(retained_wire["cause"]["kind"], "replay-parity");
    assert_eq!(retained_wire["cause"]["parity"]["reason"], "witness");

    let mut denied_output = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 128,
        output_bytes: 0,
    });
    assert!(matches!(
        crate::outcome::OutcomeItem::wire_from_terminal_using(
            &retained.items[0],
            &mut denied_output
        ),
        Err(fsl_replay_base::result::CauseCodecError::OutputAdmission(
            fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { consumed: 0, .. }
        ))
    ));
    assert_eq!(denied_output.output_bytes(), 0);
    assert!(std::ptr::eq(handle.cause(), original_cause));
}

#[test]
#[ix_trace_rs::trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
fn retained_family_cause_keeps_source_identity_and_funded_wire_parity() {
    use fsl_foundation::semantic_incomplete::{IncompleteFields, SemanticIncomplete};
    use std::sync::Arc;

    let cause = || SemanticIncomplete {
        code: "semantic_incomplete".to_owned(),
        cause: "missing-value".to_owned(),
        fields: IncompleteFields::Projected(None),
        occurrence_index: Some(2),
        value_path: None,
        source: None,
    };
    let source =
        Arc::new(fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(Box::new(cause())));
    let original = match source.as_ref() {
        fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(cause) => {
            cause.as_ref() as *const _
        }
        _ => unreachable!(),
    };
    let retained = RetainedClauseSemanticIncomplete::new(Arc::clone(&source))
        .expect("the source is semantic incomplete");
    assert!(std::ptr::eq(retained.cause(), original));
    drop(source);
    let retained = TerminalRecord::incomplete(
        RequestIndex::new(0),
        BackendId::new("en-1"),
        IncompleteCause::RetainedFamilySemanticIncomplete(retained),
    );
    let owned = TerminalRecord::incomplete(
        RequestIndex::new(0),
        BackendId::new("en-1"),
        IncompleteCause::FamilySemanticIncomplete(Box::new(cause())),
    );
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 64,
            output_bytes: 65_536,
        },
    );
    assert_eq!(
        crate::outcome::OutcomeItem::wire_from_terminal_using(&retained, &mut owner).unwrap(),
        crate::outcome::OutcomeItem::wire_from_terminal_using(&owned, &mut owner).unwrap(),
    );
    let other = Arc::new(fsl_eval::simulation::model::ClauseOutcome::NotBoolean);
    let returned = RetainedClauseSemanticIncomplete::new(Arc::clone(&other))
        .expect_err("another source variant cannot supply a family cause");
    assert!(Arc::ptr_eq(&other, &returned));
}

fn fairness(
    kind: filament_semantic_value::fairness::FairnessKind,
    name: &str,
    granularity: filament_semantic_value::fairness::FairnessGranularity,
) -> FairnessConstraint {
    use filament_semantic_value::fairness::FairnessOperation;
    FairnessConstraint::new(
        kind,
        FairnessOperation::new(
            fsl_replay_base::test_support::fixture_effective(7),
            name.to_owned(),
        ),
        granularity,
    )
}

/// FR-132-AC-1: the evaluator's missing premise settles `unsupported`
/// with the cause naming the first constraint, basis `unavailable`,
/// wire cause `unsupported_projection`/`missing-fairness-premise`,
/// category unsupported.
#[trace("TC-533", "FR-132-AC-1")]
#[test]
fn a_missing_fairness_premise_settles_unsupported_naming_the_first_constraint() {
    use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
    let first = fairness(FairnessKind::Strong, "acquire", FairnessGranularity::Each);
    let outcome = TemporalOutcome::MissingFairnessPremise {
        constraint: first.clone(),
    };
    let cause = UnavailabilityCause::from_temporal_outcome(&outcome)
        .expect("a missing premise has a cause");
    assert_eq!(
        cause,
        UnavailabilityCause::MissingFairnessPremise { constraint: first }
    );
    assert_ne!(
        cause,
        UnavailabilityCause::MissingFairnessPremise {
            constraint: fairness(FairnessKind::Weak, "release", FairnessGranularity::Whole)
        }
    );
    assert_eq!(cause.as_str(), "missing-fairness-premise");
    assert_eq!(cause.code(), Some("unsupported_projection"));
    assert_eq!(cause.basis().as_str(), "unavailable");

    let mut record =
        TerminalRecord::unsupported(RequestIndex::new(0), BackendId::new("backend"), cause);
    assert_eq!(record.value().category(), Category::Unsupported);
    let item = crate::outcome::OutcomeItem::from_terminal(&mut record);
    let wire = serde_json::to_value(&item).expect("the item serialises");
    assert_eq!(wire["result"], "unsupported");
    assert_eq!(wire["cause"]["kind"], "missing-fairness-premise");
    assert_eq!(wire["cause"]["code"], "unsupported_projection");
    assert_eq!(wire["category"], "unsupported");
}

/// FR-286: an `unsupported` record built with the disposition marker
/// still carries the FR-272 diagnostic, and the marker is never written
/// as a cause.
#[trace("TC-770")]
#[test]
fn a_disposition_marked_unsupported_record_carries_its_diagnostic_and_no_cause() {
    let mut record = TerminalRecord::unsupported(
        RequestIndex::new(0),
        BackendId::new("en-1"),
        UnavailabilityCause::Disposition,
    );
    assert_eq!(
        record.diagnostic(),
        Some(CatalogCode::new(
            "unsupported_projection",
            "unsupported-requested-capability"
        ))
    );
    let item = serde_json::to_value(crate::outcome::OutcomeItem::from_terminal(&mut record))
        .expect("an item is JSON");
    assert!(item.get("cause").is_none(), "{item}");
    assert_eq!(item["diagnostic"]["code"], "unsupported_projection");
}
