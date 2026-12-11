use super::*;
use crate::execute::ReplayRefusal;
use crate::outcome::call_site_refusal::CallSiteRefusal;
use fsl_semantics::model::observation::AdmissionFailure;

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
    let wire = crate::OutcomeItem::wire_from_terminal_using(&terminal, &mut owner)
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
    let wire = crate::OutcomeItem::wire_from_terminal_using(&terminal, &mut owner).unwrap();
    assert_eq!(
        wire,
        crate::OutcomeItem::wire_from_terminal_using(&owned, &mut owner).unwrap(),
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
        crate::OutcomeItem::wire_from_terminal_using(&terminal, &mut denied_output),
        Err(crate::CauseCodecError::OutputAdmission(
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
    let outer = terminal.map_value(|value| match value {
        TerminalValue::Incomplete(cause) => TerminalValue::IncompleteShared(Arc::new(cause)),
        _ => unreachable!(),
    });
    assert_eq!(lifetime.strong_count(), 1);
    assert_eq!(
        wire,
        crate::OutcomeItem::wire_from_terminal_using(&outer, &mut owner).unwrap()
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
    use crate::proof_result::refinement_values::RefinementTraceSettlement;
    use crate::proof_result::refinement_values::RetainedRefinementReplayParity;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use std::sync::Arc;

    let parity = || DisagreementCause::Witness {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Violation),
        given: None,
        derived: None,
        failure: crate::WitnessFailure::Separation {
            step: fsl_foundation::witness::SeparationStep::Body,
            reason: crate::SeparationReason::Refused(crate::SeparationRefusal {
                code: "invalid_runtime_input".to_owned(),
                cause: "original-refinement-parity".repeat(64),
                fields: std::collections::BTreeMap::new(),
            }),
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

    let retained = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(retained)),
    )]);
    let owned = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(parity())),
    )]);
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
        crate::OutcomeItem::wire_from_terminal_using(&retained.items[0], &mut owner)
            .expect("the caller funds projection of the retained native cause");
    let owned_wire = crate::OutcomeItem::wire_from_terminal_using(&owned.items[0], &mut owner)
        .expect("the same caller funds the existing owned projection");
    assert_eq!(retained_wire, owned_wire);
    assert_eq!(retained_wire["cause"]["kind"], "replay-parity");
    assert_eq!(retained_wire["cause"]["parity"]["reason"], "witness");

    let mut denied_output = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 128,
        output_bytes: 0,
    });
    assert!(matches!(
        crate::OutcomeItem::wire_from_terminal_using(&retained.items[0], &mut denied_output),
        Err(crate::CauseCodecError::OutputAdmission(
            fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { consumed: 0, .. }
        ))
    ));
    assert_eq!(denied_output.output_bytes(), 0);
    assert!(std::ptr::eq(handle.cause(), original_cause));
}

#[test]
#[ix_trace_rs::trace("FR-630-AC-14")]
fn retained_refinement_parity_rejects_other_original_settlements() {
    use crate::proof_result::refinement_values::RefinementTraceSettlement;
    use crate::proof_result::refinement_values::RetainedRefinementReplayParity;
    use std::sync::Arc;

    for settlement in [
        RefinementTraceSettlement::Stopped(crate::ReachedLimit {
            limit: crate::ModelCheckLimit::MaxStates,
            value: 7,
        }),
        RefinementTraceSettlement::Reproduced {
            failure: crate::refinement::RefinementFailure::InitialNotAbstract { initial: 7 },
            mapped: Vec::new(),
        },
    ] {
        let original = Arc::new(settlement);
        let returned = RetainedRefinementReplayParity::new(Arc::clone(&original))
            .expect_err("another native settlement is never replay parity");
        assert!(Arc::ptr_eq(&returned, &original));
    }
}

#[test]
#[ix_trace_rs::trace("FR-146-AC-7", "FR-146-AC-8", "FSpec-FR-331-AC-87")]
fn shared_certificate_locus_admits_once_and_returns_original_on_denial() {
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};

    let point = "/proof/0".to_owned();
    let original_text = point.as_ptr();
    let bytes = SharedCertificateLocus::retained_bytes();
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 8,
        output_bytes: u64::try_from(bytes).unwrap(),
    });
    let shared =
        SharedCertificateLocus::try_new(CertificateLocus::CertificatePointer(point), &mut owner)
            .expect("the owner admits exactly one shared locus");
    let sibling = shared.clone();
    assert!(std::ptr::eq(shared.as_locus(), sibling.as_locus()));
    let CertificateLocus::CertificatePointer(point) = shared.as_locus() else {
        panic!("the native locus kind is unchanged");
    };
    assert_eq!(point.as_ptr(), original_text);
    assert_eq!(owner.output_bytes(), u64::try_from(bytes).unwrap());

    let second = "/proof/1".to_owned();
    let second_text = second.as_ptr();
    let (returned, failure) =
        SharedCertificateLocus::try_new(CertificateLocus::CertificatePointer(second), &mut owner)
            .expect_err("the same owner cannot fund a second locus");
    assert!(matches!(
        failure,
        OutputAdmissionFailure::OutputBytes { consumed, requested, .. }
            if consumed == u64::try_from(bytes).unwrap()
                && requested == u64::try_from(bytes).unwrap()
    ));
    let CertificateLocus::CertificatePointer(point) = returned else {
        panic!("denial returns the original native locus");
    };
    assert_eq!(point.as_ptr(), second_text);
    assert_eq!(point, "/proof/1");
    assert_eq!(owner.output_bytes(), u64::try_from(bytes).unwrap());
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
        crate::OutcomeItem::wire_from_terminal_using(&retained, &mut owner).unwrap(),
        crate::OutcomeItem::wire_from_terminal_using(&owned, &mut owner).unwrap(),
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
        FairnessOperation::new(crate::test_support::fixture_effective(7), name.to_owned()),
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

/// Every other evaluator outcome is no missing premise.
#[test]
#[trace("FR-132-AC-1")]
fn no_other_outcome_is_a_missing_fairness_premise() {
    assert_eq!(
        UnavailabilityCause::from_temporal_outcome(&TemporalOutcome::Holds),
        None
    );
    assert_eq!(
        UnavailabilityCause::from_temporal_outcome(&TemporalOutcome::Pending),
        None
    );
    // A window over `max_window_values` is an incomplete run, a limit
    // reached, not a premise the trace lacks.
    assert_eq!(
        UnavailabilityCause::from_temporal_outcome(&TemporalOutcome::WindowLimitReached(
            fsl_eval::temporal::WindowLimitReached {
                limit: 10,
                value: 11,
                setting: "monitor.max_window_values",
                position: fsl_eval::temporal::TemporalPosition::new(10),
            }
        )),
        None
    );
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 64,
            output_bytes: 4096,
        },
    );
    let outcome = TemporalOutcome::FamilyIncomplete(Box::new(
        fsl_foundation::semantic_incomplete::SemanticIncomplete {
            code: "semantic_incomplete".to_owned(),
            cause: "missing-value".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Unavailable,
            occurrence_index: None,
            value_path: None,
            source: None,
        },
    ))
    .try_share_family(&mut owner)
    .expect("one admitted original family cause");
    let used = owner.output_bytes();
    assert!(matches!(
        outcome,
        TemporalOutcome::FamilyIncompleteShared(_)
    ));
    assert_eq!(UnavailabilityCause::from_temporal_outcome(&outcome), None);
    assert_eq!(
        owner.output_bytes(),
        used,
        "pure classification does not project or copy the source"
    );
}
/// V-8, cause only: an item the request writer disposed
/// `PunctualInterval` maps to the `punctual-interval` cause with basis
/// `unavailable` and category `unsupported`. No settlement path exists
/// yet, so this backs no acceptance criterion.
#[trace("TC-690")]
#[test]
fn a_punctual_item_settles_unsupported_naming_the_interval() {
    let span = fsl_foundation::Span { start: 4, end: 16 };
    let cause = UnavailabilityCause::from(&UnsupportedItem::PunctualInterval { span });
    assert_eq!(cause, UnavailabilityCause::PunctualInterval { span });
    assert_eq!(cause.as_str(), "punctual-interval");
    assert_eq!(cause.basis().as_str(), "unavailable");
    assert_eq!(
        TerminalValue::Unsupported(cause).category(),
        Category::Unsupported
    );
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
    let item = serde_json::to_value(crate::OutcomeItem::from_terminal(&mut record))
        .expect("an item is JSON");
    assert!(item.get("cause").is_none(), "{item}");
    assert_eq!(item["diagnostic"]["code"], "unsupported_projection");
}

use super::*;
use crate::bounds::DEFAULT_INPUT_BYTES;
use crate::result::ReplayResultVerdict;
use crate::scalar::{ScalarClaim, ScalarOutcome};
use crate::witness::{CanonicalAssignment, WitnessValue};
use filament_contract_model::std001_code;
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use ix_trace_rs::trace;

#[trace("FR-621-AC-30")]
#[test]
fn an_unavailable_graph_disposition_retains_the_stop_category_and_cause() {
    for (code, cause, expected) in [
        (
            Code::MissingDeclaration,
            "missing-selection",
            Category::Refusal,
        ),
        (
            Code::StageLimitExceeded,
            "output-bytes-exceeded",
            Category::Incomplete,
        ),
        (
            Code::UnsupportedConstruct,
            "not-yet-implemented",
            Category::Unsupported,
        ),
    ] {
        let diagnostic = CatalogCode::new(code.as_str(), cause);
        let record = TerminalRecord::disposition_unavailable_graph(
            RequestIndex::new(3),
            code,
            diagnostic,
            serde_json::Map::new(),
        );
        assert_eq!(record.value().category(), expected);
        assert_eq!(record.request_index(), RequestIndex::new(3));
        assert_eq!(record.diagnostic(), Some(diagnostic));
        assert!(record.settled_by_disposition());
        assert!(record.backend().is_none());
    }
}

/// A disposition an engine refused names the engine, on
/// the record and in `producer`, whether it settled `unsupported` or
/// `invalid-request`; a disposition no engine decided names none, even
/// when its item was negotiated to a backend.
#[test]
fn a_disposition_an_engine_refused_names_the_engine() {
    let diagnostic = CatalogCode::new("unsupported_projection", "unbounded-extent");
    let engine = BackendId::new("en-5");
    let negotiated = BackendId::new("en-1");
    let index = RequestIndex::new(2);

    let unsupported = TerminalRecord::disposition_unsupported_by(
        index,
        Some(engine.clone()),
        diagnostic,
        serde_json::Map::new(),
    );
    let invalid = TerminalRecord::disposition_invalid_request_by(
        index,
        Some(engine.clone()),
        CatalogCode::new("invalid_capability", "not-statistical"),
        serde_json::Map::new(),
    );
    for record in [&unsupported, &invalid] {
        assert!(record.settled_by_disposition());
        assert_eq!(record.backend(), Some(&engine));
        assert_eq!(record.producer(Some(&negotiated)), Some(&engine));
    }
    assert!(matches!(
        invalid.value(),
        TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            ..
        }
    ));

    let undecided = [
        TerminalRecord::disposition_unsupported(index, diagnostic, serde_json::Map::new()),
        TerminalRecord::disposition_invalid_request(index, diagnostic, serde_json::Map::new()),
    ];
    for record in &undecided {
        assert!(record.settled_by_disposition());
        assert_eq!(record.backend(), None);
        assert_eq!(record.producer(Some(&negotiated)), None);
    }
}

fn source(items: Vec<TerminalRecord>) -> BackendProviderSource {
    BackendProviderSource {
        backend_identity: "kani-backend-1".to_owned(),
        items,
    }
}

/// FR-069-AC-4: semantic-incomplete terminal causes retain owned catalog
/// field bytes in the reader measurement and enforce the exact boundary.
#[trace("FR-069-AC-4")]
#[test]
fn bounded_semantic_incomplete_terminal_counts_owned_field_bytes() {
    use filament_semantic_value::catalog::projection::{
        incomplete_fields_with_funding, FieldFormatter, ProjectionFailure,
    };
    use filament_semantic_value::incomplete::IncompleteCoded;
    use fsl_foundation::semantic_incomplete::SemanticIncomplete;

    #[derive(Debug)]
    struct Cause;

    impl IncompleteCoded for Cause {
        fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
            filament_semantic_value::catalog::CatalogCode::new(
                "semantic_incomplete",
                "missing-value",
            )
        }

        fn project_incomplete_fields(
            &self,
            output: &mut FieldFormatter<'_>,
        ) -> Result<Option<()>, ProjectionFailure> {
            output.text("field", "Aλ")?;
            Ok(Some(()))
        }
    }

    let mut projection_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 1_000_000,
        },
    );
    let fields = incomplete_fields_with_funding(&Cause, &mut |request| {
        projection_owner.admit_value_funding(request)
    })
    .expect("the actual fixture owner admits projection")
    .expect("the cause supports projection")
    .expect("the cause provides fields");

    let terminal = |fields| {
        TerminalRecord::incomplete(
            RequestIndex::new(0),
            BackendId::new("kani-backend-1"),
            IncompleteCause::FamilySemanticIncomplete(Box::new(SemanticIncomplete {
                code: "semantic_incomplete".to_owned(),
                cause: "missing-value".to_owned(),
                fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(fields),
                occurrence_index: Some(2),
                value_path: None,
                source: None,
            })),
        )
    };
    let bare = source(vec![terminal(None)]);
    let result = source(vec![terminal(Some(fields))]);
    let measured = measured_encoded_bytes(&result, ReplayLimits::default())
        .expect("the fixture's diagnostic traversal is admitted");
    let expected_field_bytes = "field".len() + "Aλ".len();
    assert_eq!(
        measured
            - measured_encoded_bytes(&bare, ReplayLimits::default())
                .expect("the bare fixture's diagnostic traversal is admitted"),
        u128::try_from(expected_field_bytes).expect("small field payload")
    );

    let exact = ReplayLimits::default()
        .with_input_bytes(u64::try_from(measured).expect("small semantic incomplete result"));
    assert!(read_backend_provider_envelope(&result, exact).is_ok());
    let one_short = ReplayLimits::default()
        .with_input_bytes(u64::try_from(measured - 1).expect("small semantic incomplete result"));
    assert_eq!(
        read_backend_provider_envelope(&result, one_short).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: one_short.input_bytes,
            actual: measured,
        })
    );
}

/// A completed verdict with no test and no witness.
fn verdict_of(decision: crate::statistical::Decision) -> StatisticalVerdict {
    use crate::statistical::{
        Coverage, StatisticalBasis, StatisticalConfidence, StatisticalMethod, StatisticalProvenance,
    };
    use filament_exact::{Integer, Rational};
    use filament_semantic_value::selection::DefinitionRef;

    let half = Rational::new(Integer::one(), Integer::from(2_u64)).unwrap();
    StatisticalVerdict {
        decision,
        bound: crate::statistical::VerdictBound {
            form: crate::statistical::ClaimForm::Probability,
            comparison: crate::statistical::BoundComparison::GreaterOrEqual,
            threshold: half.clone(),
            level: None,
        },
        estimate: None,
        interval: None,
        quantile: None,
        basis: StatisticalBasis {
            method: StatisticalMethod::Okamoto,
            delay_grid_bits: None,
            confidence: StatisticalConfidence::new(half.clone(), half.clone(), half.clone())
                .unwrap(),
            samples: 0,
            draws: 0,
            tests: 0,
            alpha_per_test: half.clone(),
            beta_per_test: half,
            coverage: Coverage::FiniteSample,
        },
        provenance: StatisticalProvenance {
            seed: 0,
            sampler: DefinitionRef::new("test", "sampler").unwrap(),
            timed_horizon: None,
            delay_grid_bits: None,
            max_sample_steps: None,
            tests: Vec::new(),
        },
        tests: Vec::new(),
        witnesses: Vec::new(),
        witnesses_found: 0,
    }
}

/// The spelled JSON a verdict holds per witness counts toward the
/// reader bound: a bound that admits the verdict without it refuses the
/// same verdict with it, naming exactly its bytes.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn a_spelled_witness_counts_toward_the_reader_bound() {
    use crate::statistical::{Decision, SampledWitness, WitnessValue};

    let witness = |wire: Option<serde_json::Value>| SampledWitness {
        test: 0,
        trace: 0,
        steps: Vec::new(),
        path_probability: filament_exact::Rational::new(
            filament_exact::Integer::one(),
            filament_exact::Integer::one(),
        )
        .expect("one"),
        value: WitnessValue::Event(false),
        end: None,
        wire: wire.map(Ok),
    };
    let provider = |wire: Option<serde_json::Value>| {
        let mut verdict = verdict_of(Decision::Rejected);
        verdict.witnesses = vec![witness(wire)];
        source(vec![TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Measured(Box::new(verdict)),
        )])
    };
    // `{"text":"` and `"}` are 11 bytes around 4096 more.
    let spelled = serde_json::json!({"text": "x".repeat(4096)});
    let bare = provider(None);
    let limits = ReplayLimits::default().with_input_bytes(
        u64::try_from(
            measured_encoded_bytes(&bare, ReplayLimits::default()).expect("borrowed measurement"),
        )
        .expect("a small record"),
    );

    assert!(read_backend_provider_envelope(&bare, limits).is_ok());
    assert_eq!(
        read_backend_provider_envelope(&provider(Some(spelled)), limits).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: limits.input_bytes,
            actual: u128::from(limits.input_bytes) + 4107,
        })
    );
}

/// The spelled `over` binding a verdict holds per test counts toward the
/// reader bound as well.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn a_spelled_test_binding_counts_toward_the_reader_bound() {
    use crate::statistical::{Decision, TestProvenance, TraceRange};

    let provider = |binding_wire: Option<serde_json::Value>| {
        let mut verdict = verdict_of(Decision::Rejected);
        verdict.provenance.tests = (0..2)
            .map(|index| TestProvenance {
                index,
                initial: 0,
                binding: None,
                reference: None,
                binding_wire: binding_wire.clone(),
                traces: TraceRange {
                    first: 0,
                    step: 2,
                    count: 0,
                },
            })
            .collect();
        source(vec![TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Measured(Box::new(verdict)),
        )])
    };
    // `{"text":"` and `"}` are 11 bytes around 4096 more, once per test.
    let spelled = serde_json::json!({"text": "x".repeat(4096)});
    let bare = provider(None);
    let limits = ReplayLimits::default().with_input_bytes(
        u64::try_from(
            measured_encoded_bytes(&bare, ReplayLimits::default()).expect("borrowed measurement"),
        )
        .expect("a small record"),
    );

    assert!(read_backend_provider_envelope(&bare, limits).is_ok());
    assert_eq!(
        read_backend_provider_envelope(&provider(Some(spelled)), limits).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: limits.input_bytes,
            actual: u128::from(limits.input_bytes) + 2 * 4107,
        })
    );
}

fn function_claim(assignments: Vec<CanonicalAssignment>) -> ScalarClaim {
    ScalarClaim::Function(Box::new(crate::ValueIdentity {
        obligation: crate::ObligationIdentity::new(crate::test_support::fixture_node(1), None, 0),
        package: crate::request::raw_package_descriptor("fixture", &[]),
        function: Some(
            crate::QualifiedName::new(vec![filament_exact::Identifier::new("f").unwrap()]).unwrap(),
        ),
        source: crate::ReplaySource::Input(assignments),
        limits: filament_exact::ScalarLimits {
            integer_bits: 1,
            decimal_digits: 1,
            scale_expansion: 1,
            text_input_bytes: 1,
            text_scalars: 1,
            normalized_scalars: 1,
            unit_edges: 1,
            value_occurrences: 1,
            work_units: 1,
            result_units: 1,
            projection_bytes: 1,
        },
        occurrence_key: None,
        supplied: filament_semantic_value::supplied_stop::SuppliedLimits::default(),
        generated: ScalarOutcome::OutOfRange,
    }))
}

fn agreement() -> ScalarAgreement {
    ScalarAgreement::new(function_claim(Vec::new()), ScalarOutcome::OutOfRange)
}

/// FR-357-AC-10: a copy of the cause names the claim and the outcome, and
/// is measured and printed as the original is.
#[trace("TC-904", "FR-357-AC-10")]
#[test]
fn tc_904_a_copied_agreement_names_its_claim_and_outcome() {
    let original = agreement();
    let copy = original.clone();
    assert!(matches!(copy.claim(), Some(ScalarClaim::Function(_))));
    assert_eq!(copy.outcome(), Some(&ScalarOutcome::OutOfRange));
    assert_eq!(copy.measured_bytes(), original.measured_bytes());
    let printed = format!("{copy:?}");
    assert!(
        printed.starts_with("ScalarAgreement { claim: Function("),
        "{printed}"
    );
    assert!(printed.ends_with("outcome: OutOfRange }"), "{printed}");
}

fn parity_cause() -> DisagreementCause {
    DisagreementCause::Verdicts {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Success),
    }
}

#[trace("TC-522", "FR-127-AC-2", "FR-127-AC-9")]
#[test]
fn proof_reader_preserves_every_basis_and_required_certification() {
    let bases = [
        (
            ProofBasis::Checks { success_checks: 0 },
            Category::Inconclusive,
        ),
        (ProofBasis::Checks { success_checks: 1 }, Category::Success),
        (ProofBasis::Checks { success_checks: 3 }, Category::Success),
        (ProofBasis::Exhaustive, Category::Success),
        (ProofBasis::BoundedComplete { depth: 5 }, Category::Success),
        (ProofBasis::Inductive { depth: 2 }, Category::Success),
        (ProofBasis::BoundedComplete { depth: 0 }, Category::Success),
        (ProofBasis::Inductive { depth: u64::MAX }, Category::Success),
    ];
    let certifications = [
        (Certification::Certified, "certified"),
        (Certification::Uncertified, "uncertified"),
        (Certification::Trusted, "trusted"),
    ];
    for (basis, category) in bases {
        for (certification, spelling) in certifications {
            let value = TerminalValue::Proved {
                basis: basis.clone(),
                certification,
            };
            let source = BackendProviderSource {
                backend_identity: "proof-provider".to_owned(),
                items: vec![TerminalRecord::from_value(RequestIndex::new(0), value)],
            };
            let envelopes = read_backend_provider_envelope(&source, ReplayLimits::default())
                .expect("the complete proof record admits");
            assert_eq!(envelopes.len(), 1);
            let envelope = &envelopes[0];
            assert_eq!(
                envelope.category(),
                category,
                "{basis:?}, {certification:?}"
            );
            assert!(std::ptr::eq(
                envelope.record().value(),
                source.items[0].value(),
            ));
            let TerminalValue::Proved {
                basis: retained_basis,
                certification: retained_certification,
            } = envelope.record().value()
            else {
                panic!("the reader must retain Proved");
            };
            assert_eq!(*retained_basis, basis);
            assert_eq!(retained_certification.as_str(), spelling);
            if category == Category::Inconclusive {
                assert!(matches!(
                    envelope.inconclusive_cause(),
                    Some(ReportedInconclusiveCause::KaniVacuousProof)
                ));
            } else {
                assert!(envelope.inconclusive_cause().is_none());
            }
        }
    }
}

#[trace("TC-522", "FR-127-AC-2")]
#[test]
fn temporal_inconclusive_causes_keep_depth_and_exact_category() {
    for (cause, spelling) in [
        (
            InconclusiveCause::BoundReached { depth: 1 },
            "bound-reached",
        ),
        (
            InconclusiveCause::InductionNotClosed { depth: 2 },
            "induction-not-closed",
        ),
        (InconclusiveCause::UndecidedSuccessor, "undecided-successor"),
        (InconclusiveCause::NoInitialState, "no-initial-state"),
        (InconclusiveCause::NoInstance, "no-instance"),
    ] {
        let source = BackendProviderSource {
            backend_identity: "model-provider".to_owned(),
            items: vec![TerminalRecord::from_value(
                RequestIndex::new(7),
                TerminalValue::Inconclusive(cause),
            )],
        };
        let envelopes = read_backend_provider_envelope(&source, ReplayLimits::default())
            .expect("the complete inconclusive record admits");
        assert_eq!(envelopes.len(), 1);
        assert_eq!(envelopes[0].category(), Category::Inconclusive);
        assert!(std::ptr::eq(envelopes[0].record(), &source.items[0]));
        let TerminalValue::Inconclusive(original) = source.items[0].value() else {
            panic!("the native record remains inconclusive");
        };
        let Some(ReportedInconclusiveCause::Cause(retained)) = envelopes[0].inconclusive_cause()
        else {
            panic!("the reader retains the native cause");
        };
        assert!(std::ptr::eq(*retained, original));
        assert_eq!(
            envelopes[0].inconclusive_cause().unwrap().as_str(),
            spelling
        );
    }
}

#[trace("TC-522", "FR-127-AC-2", "FR-127-AC-9")]
#[test]
fn certificate_rejections_keep_every_rule_and_complete_typed_locus() {
    use crate::certificate::QueryPart;

    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 90,
            output_bytes: u64::try_from(90 * SharedCertificateLocus::retained_bytes())
                .expect("the ninety fixture points fit the budget"),
        },
    );
    for rule in [
        CertificateRule::InitialMissing,
        CertificateRule::SuccessorMissing,
        CertificateRule::BadState,
        CertificateRule::NotPartition,
        CertificateRule::BackwardEdge,
        CertificateRule::WitnessFails,
        CertificateRule::QueryMismatch,
        CertificateRule::ShapeMismatch,
        CertificateRule::ProofStepInvalid,
        CertificateRule::NotRefutation,
    ] {
        for part in [
            QueryPart::Unrolling,
            QueryPart::Base,
            QueryPart::Step { row: None },
        ] {
            for at in [
                CertificateLocus::Query { part },
                CertificateLocus::ProofStep { part, index: 0 },
                CertificateLocus::ProofStep {
                    part,
                    index: u64::MAX,
                },
            ] {
                let at = SharedCertificateLocus::try_new(at, &mut owner)
                    .expect("the same owner funds each fixture point");
                let original = at.clone();
                let cause = InconclusiveCause::CertificateRejected { rule, at };
                let input = source(vec![TerminalRecord::from_value(
                    RequestIndex::new(4),
                    TerminalValue::Inconclusive(cause),
                )]);
                let read = read_backend_provider_envelope(&input, ReplayLimits::default())
                    .expect("the complete typed certificate rejection admits");
                assert_eq!(read.len(), 1);
                assert_eq!(read[0].category(), Category::Inconclusive);
                assert!(std::ptr::eq(read[0].record(), &input.items[0]));
                let Some(ReportedInconclusiveCause::Cause(
                    InconclusiveCause::CertificateRejected {
                        rule: actual_rule,
                        at,
                    },
                )) = read[0].inconclusive_cause()
                else {
                    panic!("the complete rejection remains a typed certificate cause");
                };
                assert_eq!(*actual_rule, rule);
                assert!(std::ptr::eq(at.as_locus(), original.as_locus()));
                assert_eq!(
                    read[0].inconclusive_cause().unwrap().as_str(),
                    "certificate-rejected"
                );
            }
        }
    }
}

#[trace("TC-522", "FR-127-AC-10", "FR-072-AC-2")]
#[test]
fn replay_verdict_disagreement_reads_as_replay_parity() {
    use crate::result::{EvaluatedValue, WitnessArmResult, WitnessCheck, WitnessSettlement};

    let proved = ReplayResultVerdict::from_category(Category::Violation);
    let replayed = ReplayResultVerdict::from_category(Category::Success);
    let replay = WitnessArmResult::settle(
        proved,
        replayed,
        Category::Success,
        Some(EvaluatedValue::Boolean(true)),
        WitnessCheck::Agrees(None),
        Vec::new(),
        filament_exact::ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
            projection_bytes: 0,
        },
    );
    assert_eq!(replay.settlement(), WitnessSettlement::Inconclusive);
    assert!(matches!(
        replay.disagreement(),
        Some(DisagreementCause::Verdicts { proved: actual_proved, replayed: actual_replayed })
            if *actual_proved == proved && *actual_replayed == replayed
    ));
    // The proof reader consumes a supplied terminal record and retains
    // the replay's typed disagreement without reclassifying it.
    let source = BackendProviderSource {
        backend_identity: "model-provider".to_owned(),
        items: vec![TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                replay
                    .into_disagreement()
                    .expect("the original disagreement moves"),
            )),
        )],
    };
    let envelopes = read_backend_provider_envelope(&source, ReplayLimits::default()).unwrap();
    assert_eq!(envelopes.len(), 1);
    assert_eq!(envelopes[0].category(), Category::Inconclusive);
    assert!(std::ptr::eq(envelopes[0].record(), &source.items[0]));
    assert!(matches!(
        envelopes[0].inconclusive_cause(),
        Some(ReportedInconclusiveCause::Cause(InconclusiveCause::ReplayParity(
            DisagreementCause::Verdicts { proved: actual_proved, replayed: actual_replayed }
        ))) if *actual_proved == proved && *actual_replayed == replayed
    ));
    assert_eq!(
        envelopes[0].inconclusive_cause().unwrap().as_str(),
        "replay-parity"
    );
}

#[trace("TC-522", "FR-127-AC-4")]
#[test]
fn cancelled_terminal_records_keep_requested_and_deadline_sources() {
    for source in [CancelCause::Requested, CancelCause::Deadline] {
        let value = TerminalValue::Incomplete(IncompleteCause::Cancelled { source });
        let input = BackendProviderSource {
            backend_identity: "model-provider".to_owned(),
            items: vec![TerminalRecord::from_value(RequestIndex::new(0), value)],
        };
        let envelopes = read_backend_provider_envelope(&input, ReplayLimits::default()).unwrap();
        assert_eq!(envelopes.len(), 1);
        assert_eq!(envelopes[0].category(), Category::Incomplete);
        assert!(matches!(
            envelopes[0].record().value(),
            TerminalValue::Incomplete(IncompleteCause::Cancelled { source: retained })
                if *retained == source
        ));
        assert_eq!(IncompleteCause::Cancelled { source }.as_str(), "cancelled");
    }
}

/// FR-069-AC-1 (TC-177): every FR-331 wire value maps to its exact
/// O-16 category, `proved`/`tested` stay distinct within `success`, and
/// a vacuous `Proved` (zero SUCCESS checks) and a value-validity
/// `Inconclusive` with `KaniVacuousProof` both map to `inconclusive` but
/// keep distinct terminal values. An `Inconclusive` value maps to
/// `inconclusive` with its own typed cause, and each record is keyed by
/// its `request_index`.
#[trace("TC-177", "FR-069-AC-1")]
#[test]
fn tc_177_every_fr331_value_maps_to_its_exact_category() {
    // Keep this sample map complete against the live FR-331 schema. A
    // newly admitted wire value must get a representative value and an
    // expected O-16 category here before this test can pass.
    let schema: serde_json::Value = serde_json::from_slice(
        filament_specification::published_file("proposals/backend-provider-v1/schema.json")
            .expect("pinned FSpec publishes FR-331 schema"),
    )
    .expect("FR-331 schema is JSON");
    let schema_values: BTreeSet<&str> = schema["$defs"]["ResultValue"]["enum"]
        .as_array()
        .expect("FR-331 ResultValue is an enum")
        .iter()
        .map(|value| {
            value
                .as_str()
                .expect("FR-331 ResultValue entry is a string")
        })
        .collect();
    let measured = |decision| TerminalValue::Measured(Box::new(verdict_of(decision)));
    let cases = [
        (
            "proved",
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 1 },
                certification: Certification::Certified,
            },
            Category::Success,
            None,
        ),
        (
            "proved",
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                certification: Certification::Certified,
            },
            Category::Inconclusive,
            Some("kani-vacuous-proof"),
        ),
        (
            "inconclusive",
            TerminalValue::Inconclusive(InconclusiveCause::KaniVacuousProof),
            Category::Inconclusive,
            Some("kani-vacuous-proof"),
        ),
        ("tested", TerminalValue::Tested, Category::Success, None),
        ("refuted", TerminalValue::Refuted, Category::Violation, None),
        (
            "declined",
            TerminalValue::Declined {
                cause: ProofRefusalCause::Refused,
                code: DeclineCode::Fsl(Code::MissingDeclaration),
            },
            Category::Refusal,
            None,
        ),
        (
            "declined",
            TerminalValue::Declined {
                cause: ProofRefusalCause::Refused,
                code: DeclineCode::Std001(Std001Code::KANI_BOUND_INVALID),
            },
            Category::Refusal,
            None,
        ),
        (
            "unsupported",
            TerminalValue::Unsupported(UnavailabilityCause::SolverAbsent),
            Category::Unsupported,
            None,
        ),
        (
            "incomplete",
            TerminalValue::Incomplete(IncompleteCause::TimedOut),
            Category::Incomplete,
            None,
        ),
        (
            "incomplete",
            TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested,
            }),
            Category::Incomplete,
            None,
        ),
        (
            "inconclusive",
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(parity_cause())),
            Category::Inconclusive,
            Some("replay-parity"),
        ),
        (
            "inconclusive",
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency)),
            Category::Inconclusive,
            Some("replay-refused"),
        ),
        (
            "inconclusive",
            TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(agreement())),
            Category::Inconclusive,
            Some("scalar-agrees"),
        ),
        (
            "measured",
            measured(Decision::Accepted),
            Category::Success,
            None,
        ),
        (
            "measured",
            measured(Decision::Rejected),
            Category::Violation,
            None,
        ),
        (
            "measured",
            measured(Decision::Undecided(
                crate::statistical::UndecidedCause::IndifferenceRegion,
            )),
            Category::Inconclusive,
            None,
        ),
        (
            "failed",
            TerminalValue::Failed,
            Category::InternalFailure,
            None,
        ),
    ];
    let covered_values: BTreeSet<&str> = cases.iter().map(|(wire, ..)| *wire).collect();
    assert_eq!(
        covered_values, schema_values,
        "TC-177 samples every current FR-331 result value exactly at the wire-value level"
    );
    let expected: Vec<_> = cases
        .iter()
        .map(|(wire, _, category, cause)| (*wire, *category, *cause))
        .collect();
    let items: Vec<TerminalRecord> = cases
        .into_iter()
        .enumerate()
        .map(|(i, (_, value, _, _))| TerminalRecord::from_value(RequestIndex::new(i), value))
        .collect();
    let input = source(items);
    let envelopes = read_backend_provider_envelope(&input, crate::ReplayLimits::default()).unwrap();
    for (i, (envelope, (_, expected_category, expected_cause))) in
        envelopes.iter().zip(expected.iter()).enumerate()
    {
        assert_eq!(
            envelope.category(),
            *expected_category,
            "item {i} should map to {expected_category:?}"
        );
        assert!(std::ptr::eq(envelope.record(), &input.items[i]));
        assert_eq!(envelope.record().request_index(), RequestIndex::new(i));
        assert_eq!(
            envelope.inconclusive_cause().map(|cause| cause.as_str()),
            *expected_cause,
            "item {i}"
        );
        if let Some(ReportedInconclusiveCause::Cause(cause)) = envelope.inconclusive_cause() {
            let TerminalValue::Inconclusive(original) = input.items[i].value() else {
                panic!("a reported native cause belongs to the original inconclusive value");
            };
            assert!(std::ptr::eq(*cause, original));
        }
    }
    // `tested` never gets rewritten to `proved`, despite sharing a
    // category with it. Find both samples from the schema-driven cases
    // instead of depending on their position in the array.
    let proved = expected
        .iter()
        .position(|(wire, category, _)| *wire == "proved" && *category == Category::Success)
        .expect("ordinary proved case");
    let tested = expected
        .iter()
        .position(|(wire, ..)| *wire == "tested")
        .expect("tested case");
    assert_eq!(envelopes[proved].category(), Category::Success);
    assert_eq!(envelopes[tested].category(), Category::Success);
    assert!(matches!(
        envelopes[tested].record().value(),
        TerminalValue::Tested
    ));
    assert!(matches!(
        envelopes[proved].record().value(),
        TerminalValue::Proved {
            basis: ProofBasis::Checks { success_checks: 1 },
            ..
        }
    ));
    // An ordinary and a vacuous `Proved` record take different
    // categories, showing the reader inspects the SUCCESS-check count
    // and not merely the outer `Proved` tag.
    assert_ne!(envelopes[0].category(), envelopes[1].category());
}

/// FR-121-AC-16 (ADR-013 C-09): a replay refusal after a backend run
/// settles `Inconclusive(ReplayRefused)` with the refusal's own code; a
/// fault settles `Failed`.
#[trace("TC-516", "FR-121-AC-16")]
#[test]
fn a_replay_refusal_settles_inconclusive_with_its_code_and_a_fault_failed() {
    use filament_semantic_value::catalog::InternalFault;

    let refusal = ReplayRefusal::UnboundParameter(crate::test_support::fixture_node(1));
    assert!(matches!(
        TerminalValue::from(&refusal),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(code))
            if code == refusal.code()
    ));
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(
        TerminalValue::from(&refusal).category(),
        Category::Inconclusive
    );

    let fault = ReplayRefusal::Fault(InternalFault::new("replay", "broken"));
    assert!(matches!(TerminalValue::from(&fault), TerminalValue::Failed));
    let admission_fault = ReplayRefusal::Admission(AdmissionFailure::Fault(InternalFault::new(
        "admission",
        "broken",
    )));
    assert!(matches!(
        TerminalValue::from(&admission_fault),
        TerminalValue::Failed
    ));
}

/// FR-285-AC-1 (TC-769 step 1): a `refuted` terminal record reports
/// its category as the one `Category::Violation`, which the exit
/// function maps to 10; no FR-331 value is undefined.
#[trace("TC-769", "FR-285-AC-1")]
#[test]
fn tc_769_refuted_terminal_record_is_violation_exit_10() {
    let input = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Refuted,
    )]);
    let envelopes = read_backend_provider_envelope(&input, crate::ReplayLimits::default()).unwrap();
    assert_eq!(envelopes[0].category(), Category::Violation);
    assert_eq!(envelopes[0].category().exit_code(), 10);
    for value in [
        TerminalValue::Proved {
            basis: ProofBasis::Checks { success_checks: 1 },
            certification: Certification::Certified,
        },
        TerminalValue::Proved {
            basis: ProofBasis::Checks { success_checks: 0 },
            certification: Certification::Certified,
        },
        TerminalValue::Tested,
        TerminalValue::Refuted,
        TerminalValue::Declined {
            cause: ProofRefusalCause::Refused,
            code: DeclineCode::Fsl(Code::MissingDeclaration),
        },
        TerminalValue::Unsupported(UnavailabilityCause::SolverAbsent),
        TerminalValue::Incomplete(IncompleteCause::TimedOut),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency)),
        TerminalValue::Failed,
    ] {
        assert_ne!(value.category(), Category::Undefined, "{value:?}");
    }
}

/// FR-069-AC-4 (TC-178): an oversized encoding refuses before any item
/// is read, with no partial envelope returned.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn tc_178_refuses_an_oversized_envelope() {
    // B3: the bound check measures the source's own content -- there is
    // no `encoded_bytes` field a caller could understate -- so an
    // oversized source has to actually carry oversized content.
    let mut oversized = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Tested,
    )]);
    oversized.backend_identity = "x".repeat(DEFAULT_INPUT_BYTES + 1);
    let result = read_backend_provider_envelope(&oversized, crate::ReplayLimits::default());
    assert!(matches!(result, Err(ProofResultRefusal::BoundExceeded(_))));
}

fn refuted_source_with_region(authority: &str, identity: String) -> BackendProviderSource {
    let source_ref = RawSourceRef::new(authority, identity).unwrap();
    let region = SourceRegion::new(source_ref, 0, 1).unwrap();
    let replay = ReplayResult::Witness(crate::WitnessArmResult::settle_range_violation(
        None,
        vec![region],
        crate::spine::default_accounting(0),
    ));
    source(vec![TerminalRecord::new(
        RequestIndex::new(0),
        BackendId::new("kani-backend-1"),
        replay,
    )
    .unwrap()])
}

/// FR-069-AC-4 (TC-178): retained replay source identity bytes count at
/// the exact bound, one byte beyond it, and beyond the default 1 MiB.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn retained_replay_bytes_obey_exact_envelope_bound() {
    let at_limit = refuted_source_with_region("registry", "source".to_owned());
    let expected = at_limit.backend_identity.len()
        + std::mem::size_of::<RequestIndex>()
        + std::mem::size_of::<TerminalValue>()
        + "kani-backend-1".len()
        + "registry".len()
        + "source".len();
    let limits = ReplayLimits::default().with_input_bytes(expected as u64);
    assert_eq!(
        read_backend_provider_envelope(&at_limit, limits)
            .unwrap()
            .len(),
        1
    );

    let over_limit = refuted_source_with_region("registry", "source!".to_owned());
    assert_eq!(
        read_backend_provider_envelope(&over_limit, limits).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: expected as u64,
            actual: (expected + 1) as u128,
        })
    );

    let huge_identity = refuted_source_with_region("registry", "x".repeat(DEFAULT_INPUT_BYTES + 1));
    assert!(matches!(
        read_backend_provider_envelope(&huge_identity, ReplayLimits::default()),
        Err(ProofResultRefusal::BoundExceeded(_))
    ));
}

/// A reproduced witness's nested value path remains part of the proof
/// envelope after the replay result is retained in a refuted record.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn retained_witness_path_cannot_bypass_envelope_bound() {
    use filament_exact::{Origin, Role, Value};
    use filament_semantic_value::provenance::OccurrenceKey;
    use filament_semantic_value::value_path::{RuntimeValuePath, ValuePathStep, ValuePathSubject};

    let occurrence = OccurrenceKey::new(
        crate::test_support::fixture_node(7),
        Origin::new(Role::new("expression"), 0),
    );
    let record = crate::SeparatingWitnessRecord {
        quantifier: Some(occurrence.clone()),
        deciding_comparison: None,
        operands: None,
        decision_path: None,
        deciding_element: crate::DecidingElement::Value(Value::Boolean(false)),
        index: Some(0),
        value_path: RuntimeValuePath {
            observation: filament_semantic_value::value_path::ObservationIdentity {
                authority: "source".to_owned(),
                identity: "item".to_owned(),
            },
            subject: ValuePathSubject::Built(occurrence),
            steps: vec![ValuePathStep::Member("x".repeat(DEFAULT_INPUT_BYTES + 1))],
        },
        trace_position: None,
    };
    let violation = ReplayResultVerdict::from_category(Category::Violation);
    let replay = ReplayResult::Witness(crate::WitnessArmResult::settle(
        violation,
        violation,
        Category::Violation,
        Some(crate::EvaluatedValue::Boolean(false)),
        crate::WitnessCheck::Agrees(Some(Box::new(record))),
        Vec::new(),
        crate::spine::default_accounting(0),
    ));
    let provider = source(vec![TerminalRecord::new(
        RequestIndex::new(0),
        BackendId::new("kani-backend-1"),
        replay,
    )
    .unwrap()]);
    assert!(matches!(
        read_backend_provider_envelope(&provider, ReplayLimits::default()),
        Err(ProofResultRefusal::BoundExceeded(_))
    ));
}

/// A range-violation witness retains its optional incomplete record;
/// the mathematical integer charge remains bounded by the proof reader.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn retained_replay_limit_charge_cannot_bypass_envelope_bound() {
    let replay = ReplayResult::Witness(
        crate::WitnessArmResult::settle_range_violation(
            None,
            Vec::new(),
            crate::spine::default_accounting(0),
        )
        .with_limit(filament_exact::Incomplete {
            limit_kind: filament_exact::LimitKind::WorkUnits,
            limit: 1,
            consumed: 1,
            next_charge: "99".parse().unwrap(),
            charge_point: filament_exact::ChargePoint::TextInputBytes,
        }),
    );
    let provider = source(vec![TerminalRecord::new(
        RequestIndex::new(0),
        BackendId::new("kani-backend-1"),
        replay,
    )
    .unwrap()]);
    let base = provider.backend_identity.len()
        + std::mem::size_of::<RequestIndex>()
        + std::mem::size_of::<TerminalValue>()
        + "kani-backend-1".len();
    let limits = ReplayLimits::default().with_input_bytes((base + 1) as u64);
    assert_eq!(
        read_backend_provider_envelope(&provider, limits).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: (base + 1) as u64,
            actual: (base + 2) as u128,
        })
    );

    let mut huge_limit = provider.items[0]
        .replay_result()
        .unwrap()
        .limit()
        .unwrap()
        .clone();
    huge_limit.next_charge = filament_exact::Integer::power_of_ten(DEFAULT_INPUT_BYTES as u64);
    let huge_replay = ReplayResult::Witness(
        crate::WitnessArmResult::settle_range_violation(
            None,
            Vec::new(),
            crate::spine::default_accounting(0),
        )
        .with_limit(huge_limit),
    );
    let huge_source = source(vec![TerminalRecord::new(
        RequestIndex::new(0),
        BackendId::new("kani-backend-1"),
        huge_replay,
    )
    .unwrap()]);
    assert!(matches!(
        read_backend_provider_envelope(&huge_source, ReplayLimits::default()),
        Err(ProofResultRefusal::BoundExceeded(_))
    ));
}

/// Every variable-length member retained in a proof result increases
/// the structural byte count when its own encoded content grows.
#[trace("TC-178", "FR-069-AC-4")]
#[trace("TC-191", "FR-072-AC-5")]
#[test]
fn retained_field_growth_increases_measured_size() {
    use filament_exact::{Integer, Origin, Role, Value};
    use filament_semantic_value::provenance::OccurrenceKey;
    use filament_semantic_value::value_path::{RuntimeValuePath, ValuePathStep, ValuePathSubject};

    fn replay_source(replay: ReplayResult) -> BackendProviderSource {
        source(vec![TerminalRecord::new(
            RequestIndex::new(0),
            BackendId::new("kani-backend-1"),
            replay,
        )
        .unwrap()])
    }

    fn witness_source(record: crate::SeparatingWitnessRecord) -> BackendProviderSource {
        let verdict = ReplayResultVerdict::from_category(Category::Violation);
        replay_source(ReplayResult::Witness(crate::WitnessArmResult::settle(
            verdict,
            verdict,
            Category::Violation,
            Some(crate::EvaluatedValue::Boolean(false)),
            crate::WitnessCheck::Agrees(Some(Box::new(record))),
            Vec::new(),
            crate::spine::default_accounting(0),
        )))
    }

    fn base_witness() -> crate::SeparatingWitnessRecord {
        let quantifier = OccurrenceKey::new(
            crate::test_support::fixture_node(7),
            Origin::new(Role::new("q"), 0),
        );
        crate::SeparatingWitnessRecord {
            quantifier: Some(quantifier.clone()),
            deciding_comparison: None,
            operands: None,
            decision_path: None,
            deciding_element: crate::DecidingElement::Value(Value::Integer(Integer::from(1_u64))),
            index: Some(0),
            value_path: RuntimeValuePath {
                observation: filament_semantic_value::value_path::ObservationIdentity {
                    authority: "a".to_owned(),
                    identity: "i".to_owned(),
                },
                subject: ValuePathSubject::Built(quantifier),
                steps: vec![ValuePathStep::Member("m".to_owned())],
            },
            trace_position: Some(crate::TracePosition::new("t".to_owned())),
        }
    }

    let base_source = || {
        replay_source(ReplayResult::Witness(
            crate::WitnessArmResult::settle_range_violation(
                None,
                Vec::new(),
                crate::spine::default_accounting(0),
            ),
        ))
    };
    let base = base_source();
    let mut cases: Vec<(&str, u128, u128)> = Vec::new();
    fn replay_size(replay: &ReplayResult) -> u128 {
        u128::try_from(crate::result::measured_encoded_bytes(replay))
            .expect("a retained usize byte count fits u128")
    }
    let mut check = |name, before: &BackendProviderSource, after: &BackendProviderSource| {
        cases.push((
            name,
            measured_encoded_bytes(before, ReplayLimits::default()).expect("borrowed measurement"),
            measured_encoded_bytes(after, ReplayLimits::default()).expect("borrowed measurement"),
        ));
    };

    let mut grown = base_source();
    grown.backend_identity.push('x');
    check("provider identity String", &base, &grown);
    let mut grown = base_source();
    grown.items.push(TerminalRecord::tested(
        RequestIndex::new(1),
        BackendId::new("kani-backend-1"),
    ));
    check("terminal records Vec", &base, &grown);
    let mut grown = base_source();
    grown.items[0].backend = Some(BackendId::new("kani-backend-1x"));
    check("record backend String", &base, &grown);

    let bare = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Refuted,
    )]);
    check("retained ReplayResult", &bare, &base);

    let refusal_cause = || DisagreementCause::Witness {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Violation),
        given: None,
        derived: None,
        failure: crate::WitnessFailure::Separation {
            step: fsl_foundation::witness::SeparationStep::Body,
            reason: crate::SeparationReason::Refused(crate::SeparationRefusal {
                code: "code".to_owned(),
                cause: "x".to_owned(),
                fields: std::collections::BTreeMap::new(),
            }),
        },
    };
    let short_cause = refusal_cause();
    let mut longer_cause = refusal_cause();
    if let DisagreementCause::Witness {
        failure:
            crate::WitnessFailure::Separation {
                reason: crate::SeparationReason::Refused(crate::SeparationRefusal { cause, .. }),
                ..
            },
        ..
    } = &mut longer_cause
    {
        cause.push('x');
    }
    let cause_source = |cause| {
        source(vec![TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(cause)),
        )])
    };
    check(
        "terminal cause String",
        &cause_source(short_cause),
        &cause_source(longer_cause),
    );

    let short_region = refuted_source_with_region("r", "i".to_owned());
    let long_region = refuted_source_with_region("r", "ii".to_owned());
    check("replay source identity String", &short_region, &long_region);
    check(
        "replay source authority String",
        &short_region,
        &refuted_source_with_region("rr", "i".to_owned()),
    );
    check("resolved regions Vec", &base, &short_region);

    check(
        "nested witness record",
        &base,
        &witness_source(base_witness()),
    );
    type WitnessEdit = (&'static str, fn(&mut crate::SeparatingWitnessRecord));
    let witness_edits: &[WitnessEdit] = &[
        ("quantifier role String", |record| {
            record.quantifier = Some(OccurrenceKey::new(
                crate::test_support::fixture_node(7),
                Origin::new(Role::new("qq"), 0),
            ));
        }),
        ("deciding Integer", |record| {
            record.deciding_element =
                crate::DecidingElement::Value(Value::Integer(Integer::from(10_u64)));
        }),
        ("observation authority String", |record| {
            record.value_path.observation.authority.push('x');
        }),
        ("observation identity String", |record| {
            record.value_path.observation.identity.push('x');
        }),
        ("subject role String", |record| {
            record.value_path.subject = ValuePathSubject::Built(OccurrenceKey::new(
                crate::test_support::fixture_node(7),
                Origin::new(Role::new("qq"), 0),
            ));
        }),
        ("value path Vec", |record| {
            record.value_path.steps.push(ValuePathStep::OptionValue);
        }),
        ("value path member String", |record| {
            record.value_path.steps[0] = ValuePathStep::Member("mm".to_owned());
        }),
        ("trace position String", |record| {
            record.trace_position = Some(crate::TracePosition::new("tt".to_owned()));
        }),
    ];
    for (name, edit) in witness_edits {
        let mut grown = base_witness();
        edit(&mut grown);
        check(
            name,
            &witness_source(base_witness()),
            &witness_source(grown),
        );
    }

    let region = SourceRegion::new(RawSourceRef::new("a", "i").unwrap(), 0, 1).unwrap();
    let input = |regions| {
        ReplayResult::Input(crate::InputArmResult::settle_range_violation(
            None,
            regions,
            crate::spine::default_accounting(0),
        ))
    };
    cases.push((
        "input resolved regions Vec",
        replay_size(&input(Vec::new())),
        replay_size(&input(vec![region])),
    ));

    let disagreeing = |cause: &str, is_witness: bool| {
        let verdict = ReplayResultVerdict::from_category(Category::Violation);
        let disagreement = crate::WitnessCheck::Disagrees {
            given: None,
            derived: None,
            failure: crate::WitnessFailure::Separation {
                step: fsl_foundation::witness::SeparationStep::Body,
                reason: crate::SeparationReason::Refused(crate::SeparationRefusal {
                    code: "code".to_owned(),
                    cause: cause.to_owned(),
                    fields: std::collections::BTreeMap::new(),
                }),
            },
        };
        if is_witness {
            ReplayResult::Witness(crate::WitnessArmResult::settle(
                verdict,
                verdict,
                Category::Violation,
                Some(crate::EvaluatedValue::Boolean(false)),
                disagreement,
                Vec::new(),
                crate::spine::default_accounting(0),
            ))
        } else {
            ReplayResult::Input(crate::InputArmResult::settle(
                verdict,
                verdict,
                Category::Violation,
                Some(crate::EvaluatedValue::Boolean(false)),
                disagreement,
                Vec::new(),
                crate::spine::default_accounting(0),
            ))
        }
    };
    for (name, is_witness) in [
        ("witness disagreement String", true),
        ("input disagreement String", false),
    ] {
        cases.push((
            name,
            replay_size(&disagreeing("x", is_witness)),
            replay_size(&disagreeing("xx", is_witness)),
        ));
    }

    for (name, is_witness) in [
        ("witness limit Integer", true),
        ("input limit Integer", false),
    ] {
        let replay = |digits: &str| {
            let limit = filament_exact::Incomplete {
                limit_kind: filament_exact::LimitKind::WorkUnits,
                limit: 1,
                consumed: 1,
                next_charge: digits.parse().unwrap(),
                charge_point: filament_exact::ChargePoint::TextInputBytes,
            };
            if is_witness {
                ReplayResult::Witness(
                    crate::WitnessArmResult::settle_range_violation(
                        None,
                        Vec::new(),
                        crate::spine::default_accounting(0),
                    )
                    .with_limit(limit),
                )
            } else {
                ReplayResult::Input(
                    crate::InputArmResult::settle_range_violation(
                        None,
                        Vec::new(),
                        crate::spine::default_accounting(0),
                    )
                    .with_limit(limit),
                )
            }
        };
        cases.push((name, replay_size(&replay("9")), replay_size(&replay("99"))));
    }

    for (name, before, after) in cases {
        assert!(after > before, "{name}: {before} -> {after}");
    }
}

/// FR-121-AC-17 (ADR-013 C-09): a call-site refusal before any backend
/// run settles `Declined` with cause `InvalidInput` and its own code;
/// `CallSiteRefusal::Fault` settles `Failed`.
#[trace("TC-516", "FR-121-AC-17")]
#[test]
fn a_call_site_refusal_settles_declined_with_its_code_and_a_fault_failed() {
    use filament_exact::Identifier;
    use filament_semantic_value::catalog::InternalFault;
    use fsl_foundation::QualifiedName;

    let compile = CallSiteRefusal::Compile {
        code: Code::StaleDependency,
        message: "refused".to_owned(),
        cause: None,
        selection: None,
        region: None,
    };
    assert!(matches!(
        TerminalValue::from(&compile),
        TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            code: DeclineCode::Fsl(Code::StaleDependency),
        }
    ));
    let unknown = CallSiteRefusal::UnknownFunction {
        selection: QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap(),
        package: fsl_semantics::library::LibraryName::new("fixture").unwrap(),
    };
    let settled = TerminalValue::from(&unknown);
    assert!(matches!(
        settled,
        TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            code: DeclineCode::Fsl(Code::MissingDeclaration),
        }
    ));
    assert_eq!(settled.category(), Category::Refusal);

    let fault = CallSiteRefusal::Fault(InternalFault::new("call_site", "broken"));
    assert!(matches!(TerminalValue::from(&fault), TerminalValue::Failed));
}

/// FR-069-AC-1 (TC-177): a `Declined` with a STD-001 code, even an
/// unregistered one, builds, compares by the code, and is distinct from a
/// FSL catalog code of the same cause: no code is remapped across
/// registries.
#[trace("TC-177", "FR-069-AC-1")]
#[test]
fn a_declined_value_carries_a_std001_code_without_remapping_it() {
    let parsed = Std001Code::new("kani_corpus_identity_collision").unwrap();
    assert!(!parsed.is_registered());

    let std001 = TerminalValue::Declined {
        cause: ProofRefusalCause::Refused,
        code: DeclineCode::Std001(parsed),
    };
    let same = TerminalValue::Declined {
        cause: ProofRefusalCause::Refused,
        code: DeclineCode::Std001(std001_code!("kani_corpus_identity_collision")),
    };
    let fsl = TerminalValue::Declined {
        cause: ProofRefusalCause::Refused,
        code: DeclineCode::Fsl(Code::MissingDeclaration),
    };
    let TerminalValue::Declined { cause, code } = &std001 else {
        panic!("STD-001 fixture is declined");
    };
    let TerminalValue::Declined {
        cause: same_cause,
        code: same_code,
    } = same
    else {
        panic!("the equal-code fixture is declined");
    };
    let TerminalValue::Declined {
        cause: fsl_cause,
        code: fsl_code,
    } = fsl
    else {
        panic!("the FSL-code fixture is declined");
    };
    assert_eq!(*cause, same_cause);
    assert_eq!(*code, same_code);
    assert_eq!(*cause, fsl_cause);
    assert_ne!(*code, fsl_code);
    assert_eq!(std001.category(), Category::Refusal);
    let record = TerminalRecord::from_value(RequestIndex::new(3), std001);
    assert!(matches!(
        record.value(),
        TerminalValue::Declined {
            cause: ProofRefusalCause::Refused,
            code: DeclineCode::Std001(retained),
        } if *retained == parsed
    ));
}

/// FR-069-AC-4 (TC-178): an oversized replay-parity cause refuses even
/// though the record's own fixed size is small -- the bound counts the
/// cause's failure strings.
#[trace("TC-178", "FR-069-AC-4")]
#[test]
fn tc_178_refuses_an_oversized_replay_parity_cause() {
    use crate::result::{SeparationReason, SeparationRefusal, WitnessFailure};
    use fsl_foundation::witness::SeparationStep;
    use std::collections::BTreeMap;

    let cause = DisagreementCause::Witness {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Violation),
        given: None,
        derived: None,
        failure: WitnessFailure::Separation {
            step: SeparationStep::Body,
            reason: SeparationReason::Refused(SeparationRefusal {
                code: "invalid_runtime_input".to_owned(),
                cause: "x".repeat(DEFAULT_INPUT_BYTES + 1),
                fields: BTreeMap::new(),
            }),
        },
    };
    let oversized = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(cause)),
    )]);
    assert!(matches!(
        read_backend_provider_envelope(&oversized, crate::ReplayLimits::default()),
        Err(ProofResultRefusal::BoundExceeded(_))
    ));
}

/// FR-069-AC-4 (TC-178), FR-357-AC-10: a scalar-agreement cause is
/// measured by its bindings, so an oversized one refuses.
#[trace("TC-178", "FR-069-AC-4", "FR-357-AC-10")]
#[test]
fn tc_178_refuses_an_oversized_scalar_agreement_cause() {
    let oversized = ScalarAgreement::new(
        function_claim(vec![
            CanonicalAssignment {
                parameter: crate::test_support::fixture_node(0),
                value: WitnessValue::Integer(0),
            };
            DEFAULT_INPUT_BYTES / 40 + 1
        ]),
        ScalarOutcome::OtherRefusal,
    );
    let source = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(oversized)),
    )]);
    assert!(matches!(
        read_backend_provider_envelope(&source, crate::ReplayLimits::default()),
        Err(ProofResultRefusal::BoundExceeded(_))
    ));
}

/// FR-069-AC-3 (TC-179), native retention: returning the original provider
/// source preserves its backend identity and complete per-item dispositions
/// across repeated reads. `to_source` borrows that source; this control does
/// not exercise byte serialization or establish a wire round trip.
#[trace("TC-179", "FR-069-AC-3")]
#[test]
fn tc_179_source_transport_preserves_backend_and_dispositions() {
    let items = vec![
        TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 3 },
                certification: Certification::Certified,
            },
        ),
        TerminalRecord::from_value(RequestIndex::new(1), TerminalValue::Refuted),
        TerminalRecord::from_value(
            RequestIndex::new(2),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency)),
        ),
        TerminalRecord::from_value(
            RequestIndex::new(3),
            TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(agreement())),
        ),
    ];
    let original = source(items);
    let first = read_backend_provider_envelope(&original, crate::ReplayLimits::default()).unwrap();
    let retained = ProofResultEnvelope::to_source(&first).unwrap();
    assert!(std::ptr::eq(retained, &original));
    let second = read_backend_provider_envelope(retained, crate::ReplayLimits::default()).unwrap();
    assert_eq!(first.len(), second.len());
    for (left, right) in first.iter().zip(&second) {
        assert!(std::ptr::eq(left.record(), right.record()));
        assert_eq!(left.category(), right.category());
        assert_eq!(left.backend(), right.backend());
    }
    assert!(matches!(
        first[0].record().value(),
        TerminalValue::Proved {
            basis: ProofBasis::Checks { success_checks: 3 },
            certification: Certification::Certified,
        }
    ));
    assert!(matches!(first[1].record().value(), TerminalValue::Refuted));
    assert!(matches!(
        first[2].record().value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency))
    ));
    assert!(matches!(
        first[3].record().value(),
        TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(_))
    ));
    for envelope in &first {
        assert_eq!(envelope.backend().as_str(), "kani-backend-1");
    }
}

/// `to_source` on an empty slice returns [`EnvelopeSourceRefusal::Empty`] instead of
/// panicking: there is no envelope to take the `backend` from.
#[test]
fn to_source_refuses_an_empty_envelope_set() {
    assert_eq!(
        ProofResultEnvelope::to_source(&[]).unwrap_err(),
        EnvelopeSourceRefusal::Empty
    );
}

#[test]
fn to_source_refuses_envelopes_from_distinct_source_documents() {
    let source_a = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Refuted,
    )]);
    let source_b = source(vec![TerminalRecord::from_value(
        RequestIndex::new(1),
        TerminalValue::Tested,
    )]);
    let a = read_backend_provider_envelope(&source_a, crate::ReplayLimits::default()).unwrap();
    let b = read_backend_provider_envelope(&source_b, crate::ReplayLimits::default()).unwrap();
    let mut mixed = a;
    mixed.extend(b);
    assert!(matches!(
        ProofResultEnvelope::to_source(&mixed),
        Err(EnvelopeSourceRefusal::MixedSources)
    ));
}

#[test]
fn partial_value_bounds_serialize_positive_infinity_and_exploration() {
    let json = serde_json::json!({
        "lower": ExactRational::new(Rational::from_integer(1_i64.into())),
        "upper": ExactBound::Infinity,
        "exploration": BoundsExploration::Partial,
    });
    assert_eq!(json["upper"], "infinity");
    assert_eq!(json["exploration"], "partial");
}

#[trace("FR-1042-AC-11", "FR-125-AC-9", "FR-267-AC-32")]
#[test]
fn exact_entry_bindings_use_the_actual_typed_reference_wire_form() {
    let reference = |identity| {
        ObjectReference::new(
            crate::test_support::fixture_universe(1),
            crate::test_support::fixture_effective(2),
            filament_exact::ObjectId::new(identity).unwrap(),
        )
    };
    let mut entry = ExactEntry {
        initial: 0,
        binding: Some(reference("m")),
        instance: Some(reference("é")),
        value: ExactOrBounds::Bounds {
            lower: ExactRational::new(Rational::from_integer(1_i64.into())),
            upper: ExactBound::Infinity,
        },
        extremum: Some(Extremum::Min),
    };
    let written = serde_json::to_value(&entry).unwrap();
    assert_eq!(written["binding"]["identity"], "6d");
    assert_eq!(written["instance"]["identity"], "c3a9");
    for member in ["binding", "instance"] {
        assert_eq!(written[member]["type"], "reference");
        assert!(!written[member]["universe"].is_null());
        assert!(!written[member]["object_type"].is_null());
    }
    entry.binding = None;
    entry.instance = None;
    let unbound = serde_json::to_value(&entry).unwrap();
    assert!(unbound["binding"].is_null());
    assert!(unbound["instance"].is_null());
}
