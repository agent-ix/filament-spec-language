// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine original-source selections and observation admission reach authority.

mod input;
mod query_input;

use filament_contract_model::CheckedPackageReadLimits;
use filament_exact::{Cancel, Origin, Role, StorageClass, StorageBudget};
use fsl_analyze::monitor_root::{PlanAuthorityRefusal, PlanAuthorityValidationCaps};
use fsl_qualification::runtime_authority::{
    admit_plan_authority, PlanAuthorityQualificationError, ProgressInput,
};
use fsl_replay::MonitorSubject;
use ix_trace_rs::trace;

fn caps() -> PlanAuthorityValidationCaps {
    PlanAuthorityValidationCaps {
        read: CheckedPackageReadLimits {
            bytes: 1 << 26,
            nodes: 1_000_000,
            edges: 10_000_000,
            occurrences: 10_000_000,
            diagnostics: 10_000,
            work: 1_000_000_000,
        },
        order: filament_canonical::Limits::new(1 << 20),
    }
}

fn route_resources() -> (filament_exact::Bounds, StorageBudget) {
    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay::CallerLimits::default().value,
        &cancel,
    );
    let storage = StorageBudget::new(StorageClass::Builder, 1 << 30);
    (bounds, storage)
}

#[test]
#[trace("FR-1060-AC-1")]
fn raw_progress_and_independent_checked_claim_retain_the_original_tick_root() {
    let fixture = input::fixture();
    let original_package = fixture.root.emission().package().bytes().to_vec();
    let original_subject = fixture.root.plan().subject().clone();
    let original_activation_capacity = fixture.root.plan().activation_capacity();
    let original_max_reading_gap = fixture.root.plan().max_reading_gap();
    let (bounds, mut storage) = route_resources();
    let original_counter = "counter";
    let original_unit = "us";
    let original_width_bits = 12;
    let original_unit_seconds_numerator = "1";
    let original_unit_seconds_denominator = "1000000";
    let original_order = fixture
        .root
        .model_step_order(caps().order, &bounds, &mut storage)
        .unwrap()
        .bytes()
        .to_vec();
    let independent = filament_observation::authority::admission::admit_progress(
        &fixture.progress_request,
        None,
        filament_observation::authority::Limits::owner_max(),
    )
    .unwrap();
    let association = independent
        .view()
        .association_canonical_bytes()
        .unwrap()
        .to_vec();
    let progress_document = independent.view().bytes().to_vec();
    let admitted = admit_plan_authority(
        fixture.root,
        &fixture.source,
        &fixture.claim,
        ProgressInput {
            request: &fixture.progress_request,
            events: None,
            limits: filament_observation::authority::Limits::owner_max(),
        },
        caps(),
        &bounds,
        &storage,
    )
    .unwrap();
    assert_eq!(
        admitted.root().emission().package().bytes(),
        original_package
    );
    let retained_plan = admitted.root().plan();
    assert_eq!(retained_plan.subject(), &original_subject);
    assert_eq!(retained_plan.binding().counter(), original_counter);
    assert_eq!(retained_plan.binding().unit(), original_unit);
    assert_eq!(retained_plan.binding().width_bits(), original_width_bits);
    assert_eq!(
        retained_plan
            .binding()
            .unit_seconds()
            .numerator()
            .to_decimal_text(&bounds, &storage)
            .expect("retained unit numerator text")
            .as_str(),
        original_unit_seconds_numerator
    );
    assert_eq!(
        retained_plan
            .binding()
            .unit_seconds()
            .denominator()
            .to_decimal_text(&bounds, &storage)
            .expect("retained unit denominator text")
            .as_str(),
        original_unit_seconds_denominator
    );
    assert_eq!(retained_plan.activation_capacity(), original_activation_capacity);
    assert_eq!(retained_plan.max_reading_gap(), original_max_reading_gap);
    assert_eq!(admitted.admitted_order(), original_order);
    assert_eq!(admitted.progress_context(), association);
    assert_eq!(admitted.progress().bytes(), progress_document);
    let tick = admitted.checked_tick_period().unwrap();
    assert_eq!(tick.numerator.as_ref(), "2");
    assert_eq!(tick.denominator.as_ref(), "1");
    assert_eq!(
        admitted.root().checked_unit().source().identity(),
        &fixture.source
    );
}

#[test]
#[trace("FR-1060-AC-2")]
fn independently_changed_claim_role_or_ordinal_cannot_gain_plan_authority() {
    for control in 0..3 {
        let fixture = input::fixture();
        let original = fixture.claim.occurrence().origin();
        let (bounds, storage) = route_resources();
        let origin = Origin::construct(
            if control == 1 {
                Role::construct("other".to_owned(), &bounds, &storage)
                    .expect("fixture role")
            } else {
                original.role().clone()
            },
            original.ordinal() + u64::from(control == 2),
            &bounds,
            &storage,
        ).expect("fixture origin");
        let node = if control == 0 {
            fixture.model_node.clone()
        } else {
            fixture.claim.clause_node().clone()
        };
        let claim = MonitorSubject::new(
            fixture.claim.package().clone(),
            node.clone(),
            filament_semantic_value::provenance::OccurrenceKey::new(node, origin),
            fixture.claim.clause_name(),
        );
        let result = admit_plan_authority(
            fixture.root,
            &fixture.source,
            &claim,
            ProgressInput {
                request: &fixture.progress_request,
                events: None,
                limits: filament_observation::authority::Limits::owner_max(),
            },
            caps(),
            &bounds,
            &storage,
        );
        assert!(matches!(
            result,
            Err(PlanAuthorityQualificationError::PlanAuthority(
                PlanAuthorityRefusal::Claim
            ))
        ));
    }
}

#[test]
#[trace("FR-1060-AC-2")]
fn foreign_checked_source_cannot_gain_authority_from_genuine_progress() {
    let fixture = input::fixture();
    let (bounds, storage) = route_resources();
    let result = admit_plan_authority(
        fixture.root,
        &fsl_foundation::SourceIdentity::new("agent-ix", "foreign-source"),
        &fixture.claim,
        ProgressInput {
            request: &fixture.progress_request,
            events: None,
            limits: filament_observation::authority::Limits::owner_max(),
        },
        caps(),
        &bounds,
        &storage,
    );
    assert!(matches!(
        result,
        Err(PlanAuthorityQualificationError::PlanAuthority(
            PlanAuthorityRefusal::Source
        ))
    ));
}

#[test]
#[trace("FR-1060-AC-2")]
fn changed_observation_clock_and_source_retain_the_owner_admission_refusal() {
    use filament_observation::authority::admission::AdmissionStage;
    use filament_observation::authority::ErrorCode;
    for (pointer, stage, code) in [
        (
            "/progress/clock/clock_identity",
            AdmissionStage::Request,
            ErrorCode::InvalidSelection,
        ),
        (
            "/observation_source",
            AdmissionStage::Progress,
            ErrorCode::ExpectedMismatch,
        ),
    ] {
        let fixture = input::fixture();
        let mut request: serde_json::Value =
            serde_json::from_slice(&fixture.progress_request).unwrap();
        *request.pointer_mut(pointer).unwrap() = serde_json::json!("foreign-selection");
        let bytes = serde_json::to_vec(&request).unwrap();
        let (bounds, storage) = route_resources();
        let result = admit_plan_authority(
            fixture.root,
            &fixture.source,
            &fixture.claim,
            ProgressInput {
                request: &bytes,
                events: None,
                limits: filament_observation::authority::Limits::owner_max(),
            },
            caps(),
            &bounds,
            &storage,
        );
        let Err(PlanAuthorityQualificationError::ProgressAdmission(error)) = result else {
            panic!("changed observation selection must fail native progress admission")
        };
        assert_eq!(error.stage(), stage, "control {pointer}");
        let filament_observation::authority::admission::AdmissionCause::Authority(cause) =
            error.cause()
        else {
            panic!("a producer or observation-qualification failure cannot satisfy this control")
        };
        assert_eq!(cause.code(), code, "control {pointer}");
    }
}

#[test]
#[trace("FR-1060-AC-5")]
fn malformed_raw_progress_stays_an_observation_admission_refusal() {
    let fixture = input::fixture();
    let (bounds, storage) = route_resources();
    let result = admit_plan_authority(
        fixture.root,
        &fixture.source,
        &fixture.claim,
        ProgressInput {
            request: b"{",
            events: None,
            limits: filament_observation::authority::Limits::owner_max(),
        },
        caps(),
        &bounds,
        &storage,
    );
    let Err(PlanAuthorityQualificationError::ProgressAdmission(error)) = result else {
        panic!("malformed JSON must fail native request decoding")
    };
    assert_eq!(
        error.stage(),
        filament_observation::authority::admission::AdmissionStage::Request
    );
    let filament_observation::authority::admission::AdmissionCause::Authority(cause) =
        error.cause()
    else {
        panic!("malformed JSON must retain the owning authority decoder refusal")
    };
    assert_eq!(
        cause.code(),
        filament_observation::authority::ErrorCode::InvalidJson
    );
}

#[test]
#[trace("FR-1060-AC-5")]
fn mixed_records_and_event_input_stay_the_closed_owner_ingress_refusal() {
    let fixture = input::fixture();
    let (bounds, storage) = route_resources();
    let result = admit_plan_authority(
        fixture.root,
        &fixture.source,
        &fixture.claim,
        ProgressInput {
            request: &fixture.progress_request,
            events: Some(b""),
            limits: filament_observation::authority::Limits::owner_max(),
        },
        caps(),
        &bounds,
        &storage,
    );
    let Err(PlanAuthorityQualificationError::ProgressAdmission(error)) = result else {
        panic!("mixed raw record modes must not reach plan authority")
    };
    assert_eq!(
        error.stage(),
        filament_observation::authority::admission::AdmissionStage::Request
    );
    let filament_observation::authority::admission::AdmissionCause::Authority(cause) =
        error.cause()
    else {
        panic!("mixed record provisions must retain the owning request refusal")
    };
    assert_eq!(
        cause.code(),
        filament_observation::authority::ErrorCode::InvalidSelection
    );
}

fn qualified_query(
    lineage: &filament_observation::authority::bundle::LineageView,
    selection: &filament_observation::authority::query::Selection,
    limits: filament_observation::authority::query::Limits,
) -> Result<
    filament_observation::authority::query::Evaluation,
    filament_observation::authority::Error,
> {
    fsl_qualification::runtime_authority::evaluate_query(
        lineage.document().bytes(),
        lineage.head(),
        &[],
        filament_observation::authority::Limits::owner_max(),
        selection,
        limits,
    )
}

#[test]
#[trace("FR-1060-AC-3")]
fn adjacent_half_open_queries_retain_complete_owner_bytes_identity_and_usage() {
    use filament_observation::authority::query::{self, AggregateValue, Outcome};
    for (effects, start, expected_count) in [
        (
            vec![("shipment:start", "1", 0), ("shipment:last", "1", 29)],
            0,
            2,
        ),
        (vec![("shipment:boundary", "1", 30)], 30, 1),
    ] {
        let order = (0..effects.len()).collect::<Vec<_>>();
        let lineage = query_input::lineage(&effects, false, start, &order);
        let selection = query_input::selection(&lineage, false);
        let reference = query::evaluate(&lineage, &selection, query::Limits::owner_max()).unwrap();
        let evaluation = qualified_query(&lineage, &selection, query::Limits::owner_max()).unwrap();
        let Outcome::Complete(result) = evaluation.outcome() else {
            panic!("the closed admitted window has a complete result")
        };
        assert_eq!(result.value(), &AggregateValue::Count(expected_count));
        assert_eq!(
            evaluation, reference,
            "the composition retains ALL native bytes, identity, typed fields and usage"
        );
        let native: serde_json::Value = serde_json::from_slice(evaluation.bytes()).unwrap();
        assert_eq!(native["contract"], query::CONTRACT);
        assert_eq!(
            evaluation.usage().members,
            usize::try_from(expected_count).unwrap()
        );
    }
}

#[test]
#[trace("FR-1060-AC-3")]
fn closed_snapshot_retains_explicit_membership_and_declared_participation_order() {
    use filament_observation::authority::query::{self, AggregateValue, Outcome};
    let lineage = query_input::lineage(
        &[("shipment:S1", "4", -100), ("shipment:S2", "6", 100)],
        true,
        0,
        &[1, 0],
    );
    let selection = query_input::selection(&lineage, false);
    let evaluation = qualified_query(&lineage, &selection, query::Limits::owner_max()).unwrap();
    let Outcome::Complete(result) = evaluation.outcome() else {
        panic!("the closed snapshot has a complete result")
    };
    assert_eq!(result.value(), &AggregateValue::Count(2));
    assert_eq!(
        result
            .participation()
            .map(|row| row.effect_identity())
            .collect::<Vec<_>>(),
        [b"shipment:S2".as_slice(), b"shipment:S1".as_slice()]
    );
    assert_eq!(
        evaluation,
        query::evaluate(&lineage, &selection, query::Limits::owner_max()).unwrap()
    );
}

#[test]
#[trace("FR-1060-AC-4")]
fn unlisted_snapshot_members_do_not_reach_query_participation() {
    let result = query_input::admit_records(
        &[("shipment:member", "4", 5), ("shipment:ambient", "6", 10)],
        &[0],
        true,
        0,
    );
    assert!(
        matches!(result,filament_observation::AdmissionOutcome::Incomplete {reasons}
        if reasons==[filament_observation::IncompleteReason::MissingMembership])
    );
}

#[test]
#[trace("FR-1060-AC-4")]
fn foreign_independent_progress_selection_retains_the_native_query_refusal() {
    use filament_observation::authority::query::{self, Outcome, RefusalReason};
    let lineage = query_input::lineage(&[("shipment:member", "4", 5)], false, 0, &[0]);
    let selection = query_input::selection(&lineage, true);
    let evaluation = qualified_query(&lineage, &selection, query::Limits::owner_max()).unwrap();
    assert!(
        matches!(evaluation.outcome(),Outcome::Refused(refusal) if refusal.reason()==RefusalReason::ForeignAuthority)
    );
    assert_eq!(
        evaluation,
        query::evaluate(&lineage, &selection, query::Limits::owner_max()).unwrap()
    );
}

#[test]
#[trace("FR-1060-AC-4", "FR-1060-AC-5")]
fn lineage_mutation_and_query_limits_keep_the_exact_owner_errors() {
    use filament_observation::authority::{self, bundle, query};
    let lineage = query_input::lineage(
        &[("shipment:a", "1", 0), ("shipment:b", "1", 29)],
        false,
        0,
        &[0, 1],
    );
    let selection = query_input::selection(&lineage, false);
    let lower = query::Limits {
        max_members: 1,
        ..query::Limits::owner_max()
    };
    let expected = query::evaluate(&lineage, &selection, lower).unwrap_err();
    assert_eq!(expected.code(), authority::ErrorCode::ResourceIncomplete);
    assert_eq!(
        qualified_query(&lineage, &selection, lower).unwrap_err(),
        expected
    );
    let mut changed = lineage.document().bytes().to_vec();
    changed.push(b' ');
    let expected = bundle::read_lineage(
        &changed,
        lineage.head(),
        &[],
        authority::Limits::owner_max(),
    )
    .unwrap_err();
    let actual = fsl_qualification::runtime_authority::evaluate_query(
        &changed,
        lineage.head(),
        &[],
        authority::Limits::owner_max(),
        &selection,
        query::Limits::owner_max(),
    )
    .unwrap_err();
    assert_eq!(actual, expected);
}
