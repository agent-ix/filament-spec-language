// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine original-source selections and observation admission reach authority.

mod input;
mod query_input;

use filament_contract_model::{
    CheckedPackageReadLimits, NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource,
};
use fsl_analyze::monitor_root::{PlanAuthorityRefusal, PlanAuthorityValidationCaps};
use fsl_qualification::conformance_support::filament_exact::{Origin, Role};
use fsl_qualification::conformance_support::fsl_replay::MonitorSubject;
use fsl_qualification::runtime_authority::{
    admit_plan_authority, PlanAuthorityQualificationError, ProgressInput,
};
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
        order: fsl_qualification::conformance_support::filament_canonical::Limits::new(1 << 20),
    }
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::ReachedRow(37),
        form: "fsl_authority_selection",
    }
}

#[test]
#[trace("FR-1060-AC-1")]
fn raw_progress_and_independent_checked_claim_retain_the_original_tick_root() {
    let fixture = input::fixture();
    let original_package = fixture.root.emission().package().bytes().to_vec();
    let original_plan = fixture.root.plan().clone();
    let original_order = fixture
        .root
        .model_step_order(caps().order)
        .unwrap()
        .bytes()
        .to_vec();
    let independent = fsl_qualification::conformance_support::filament_observation::authority::admission::admit_progress(
        &fixture.progress_request,
        None,
        fsl_qualification::conformance_support::filament_observation::authority::Limits::owner_max(),
    )
    .unwrap();
    let association = independent
        .view()
        .association_canonical_bytes()
        .unwrap()
        .to_vec();
    let progress_document = independent.view().bytes().to_vec();
    let mut budget =
        NativeJoinBudget::new(100_000_000, 100_000_000).with_read_storage_limit(100_000_000);
    let admitted = admit_plan_authority(
        fixture.root,
        &fixture.source,
        &fixture.claim,
        ProgressInput {
            request: &fixture.progress_request,
            events: None,
            limits: fsl_qualification::conformance_support::filament_observation::authority::Limits::owner_max(),
        },
        caps(),
        &mut budget,
        locus(),
    )
    .unwrap();
    assert_eq!(
        admitted.root().emission().package().bytes(),
        original_package
    );
    assert_eq!(admitted.root().plan(), &original_plan);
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
    assert!(budget.read_storage_consumed() > 0);
}

#[test]
#[trace("FR-1060-AC-2")]
fn independently_changed_claim_role_or_ordinal_cannot_gain_plan_authority() {
    for control in 0..3 {
        let fixture = input::fixture();
        let original = fixture.claim.occurrence().origin();
        let origin = Origin::new(
            if control == 1 {
                Role::new("other")
            } else {
                original.role().clone()
            },
            original.ordinal() + u64::from(control == 2),
        );
        let node = if control == 0 {
            fixture.model_node.clone()
        } else {
            fixture.claim.clause_node().clone()
        };
        let claim = MonitorSubject::new(
            fixture.claim.package().clone(),
            node.clone(),
            fsl_qualification::conformance_support::filament_semantic_value::provenance::OccurrenceKey::new(node, origin),
            fixture.claim.clause_name(),
        );
        let mut budget =
            NativeJoinBudget::new(100_000_000, 100_000_000).with_read_storage_limit(100_000_000);
        let result = admit_plan_authority(
            fixture.root,
            &fixture.source,
            &claim,
            ProgressInput {
                request: &fixture.progress_request,
                events: None,
                limits: fsl_qualification::conformance_support::filament_observation::authority::Limits::owner_max(),
            },
            caps(),
            &mut budget,
            locus(),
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
    let mut budget =
        NativeJoinBudget::new(100_000_000, 100_000_000).with_read_storage_limit(100_000_000);
    let result = admit_plan_authority(
        fixture.root,
        &fsl_qualification::conformance_support::fsl_foundation::SourceIdentity::new("agent-ix", "foreign-source"),
        &fixture.claim,
        ProgressInput {
            request: &fixture.progress_request,
            events: None,
            limits: fsl_qualification::conformance_support::filament_observation::authority::Limits::owner_max(),
        },
        caps(),
        &mut budget,
        locus(),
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
    use fsl_qualification::conformance_support::filament_observation::authority::admission::AdmissionStage;
    use fsl_qualification::conformance_support::filament_observation::authority::ErrorCode;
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
        let mut budget =
            NativeJoinBudget::new(100_000_000, 100_000_000).with_read_storage_limit(100_000_000);
        let result = admit_plan_authority(
            fixture.root,
            &fixture.source,
            &fixture.claim,
            ProgressInput {
                request: &bytes,
                events: None,
                limits: fsl_qualification::conformance_support::filament_observation::authority::Limits::owner_max(),
            },
            caps(),
            &mut budget,
            locus(),
        );
        let Err(PlanAuthorityQualificationError::ProgressAdmission(error)) = result else {
            panic!("changed observation selection must fail native progress admission")
        };
        assert_eq!(error.stage(), stage, "control {pointer}");
        let fsl_qualification::conformance_support::filament_observation::authority::admission::AdmissionCause::Authority(cause) =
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
    let mut budget =
        NativeJoinBudget::new(100_000_000, 100_000_000).with_read_storage_limit(100_000_000);
    let result = admit_plan_authority(
        fixture.root,
        &fixture.source,
        &fixture.claim,
        ProgressInput {
            request: b"{",
            events: None,
            limits: fsl_qualification::conformance_support::filament_observation::authority::Limits::owner_max(),
        },
        caps(),
        &mut budget,
        locus(),
    );
    let Err(PlanAuthorityQualificationError::ProgressAdmission(error)) = result else {
        panic!("malformed JSON must fail native request decoding")
    };
    assert_eq!(
        error.stage(),
        fsl_qualification::conformance_support::filament_observation::authority::admission::AdmissionStage::Request
    );
    let fsl_qualification::conformance_support::filament_observation::authority::admission::AdmissionCause::Authority(cause) =
        error.cause()
    else {
        panic!("malformed JSON must retain the owning authority decoder refusal")
    };
    assert_eq!(
        cause.code(),
        fsl_qualification::conformance_support::filament_observation::authority::ErrorCode::InvalidJson
    );
}

#[test]
#[trace("FR-1060-AC-5")]
fn mixed_records_and_event_input_stay_the_closed_owner_ingress_refusal() {
    let fixture = input::fixture();
    let mut budget =
        NativeJoinBudget::new(100_000_000, 100_000_000).with_read_storage_limit(100_000_000);
    let result = admit_plan_authority(
        fixture.root,
        &fixture.source,
        &fixture.claim,
        ProgressInput {
            request: &fixture.progress_request,
            events: Some(b""),
            limits: fsl_qualification::conformance_support::filament_observation::authority::Limits::owner_max(),
        },
        caps(),
        &mut budget,
        locus(),
    );
    let Err(PlanAuthorityQualificationError::ProgressAdmission(error)) = result else {
        panic!("mixed raw record modes must not reach plan authority")
    };
    assert_eq!(
        error.stage(),
        fsl_qualification::conformance_support::filament_observation::authority::admission::AdmissionStage::Request
    );
    let fsl_qualification::conformance_support::filament_observation::authority::admission::AdmissionCause::Authority(cause) =
        error.cause()
    else {
        panic!("mixed record provisions must retain the owning request refusal")
    };
    assert_eq!(
        cause.code(),
        fsl_qualification::conformance_support::filament_observation::authority::ErrorCode::InvalidSelection
    );
}

fn qualified_query(
    lineage: &fsl_qualification::conformance_support::filament_observation::authority::bundle::LineageView,
    selection: &fsl_qualification::conformance_support::filament_observation::authority::query::Selection,
    limits: fsl_qualification::conformance_support::filament_observation::authority::query::Limits,
) -> Result<
    fsl_qualification::conformance_support::filament_observation::authority::query::Evaluation,
    fsl_qualification::conformance_support::filament_observation::authority::Error,
> {
    fsl_qualification::runtime_authority::evaluate_query(
        lineage.document().bytes(),
        lineage.head(),
        &[],
        fsl_qualification::conformance_support::filament_observation::authority::Limits::owner_max(
        ),
        selection,
        limits,
    )
}

#[test]
#[trace("FR-1060-AC-3")]
fn adjacent_half_open_queries_retain_complete_owner_bytes_identity_and_usage() {
    use fsl_qualification::conformance_support::filament_observation::authority::query::{
        self, AggregateValue, Outcome,
    };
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
        assert_eq!(evaluation.usage().output_bytes, evaluation.bytes().len());
    }
}

#[test]
#[trace("FR-1060-AC-3")]
fn closed_snapshot_retains_explicit_membership_and_declared_participation_order() {
    use fsl_qualification::conformance_support::filament_observation::authority::query::{
        self, AggregateValue, Outcome,
    };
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
        matches!(result,fsl_qualification::conformance_support::filament_observation::AdmissionOutcome::Incomplete {reasons}
        if reasons==[fsl_qualification::conformance_support::filament_observation::IncompleteReason::MissingMembership])
    );
}

#[test]
#[trace("FR-1060-AC-4")]
fn foreign_independent_progress_selection_retains_the_native_query_refusal() {
    use fsl_qualification::conformance_support::filament_observation::authority::query::{
        self, Outcome, RefusalReason,
    };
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
    use fsl_qualification::conformance_support::filament_observation::authority::{
        self, bundle, query,
    };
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
