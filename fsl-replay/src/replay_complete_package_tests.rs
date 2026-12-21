// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete replay inputs are retained and natively admitted before evaluation.

use crate::replay_execution::{proved, small, spine, AUTHORITY, IDENTITY};
use crate::replay_jobs::replay;
use crate::{Code, ReplayLimits, ReplayRefusal};
use filament_contract_model::{CheckedPackageDispatchResult, CheckedPackageReadLimits};
use fsl_replay_base::result::EvaluatedValue;
use fsl_replay_base::result::ReplayResult;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureContext};
use fsl_replay_spine::spine::CompileRefusal;
use ix_trace_rs::trace;

fn emitted() -> std::sync::Arc<fsl_package_base::Emission> {
    let compiled = spine(
        &proved(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    fsl_package::emit(
        &compiled.package,
        &fsl_package::EmitRequest::new(fsl_package_base::EmitLimits::fixture())
            .through_original_operation(),
    )
    .expect("genuine checked source emits")
}

#[test]
fn complete_package_round_trips_and_native_admission_keeps_graph_and_lock() {
    let emission = emitted();
    let wire = small(7);
    assert_eq!(wire.package.bytes(), emission.package().bytes());
    let request = fsl_replay_certificate_check::request::decoder::decode(
        wire.fixture_copy(),
        ReplayLimits::default(),
    )
    .unwrap();
    assert_eq!(
        fsl_replay_certificate_check::request::decoder::to_wire(
            &request,
            fixture_bounds(),
            fixture_storage()
        )
        .expect("bounded wire conversion")
        .expect("the request has an external replay target")
        .package
        .bytes(),
        wire.package.bytes()
    );
    let admitted = request
        .package()
        .admit_bounded(
            emission.evidence(),
            fsl_package_base::V2ReadLimits::fixture(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
    assert_eq!(admitted.name(), "fixture");
    assert!(
        !admitted.resolved_graph().nodes.is_empty(),
        "the whole native graph survives admission"
    );
    assert_eq!(admitted.lock().sources[0].authority.as_ref(), AUTHORITY);
    assert_eq!(admitted.lock().sources[0].identity.as_ref(), IDENTITY);
}

#[test]
#[trace("TC-1325", "FR-350-AC-16")]
fn native_package_fault_is_not_laundered_by_its_valid_name_and_sources() {
    let emission = emitted();
    let mut wire = small(7);
    wire.package = crate::package_mutation_fixture::mutate_raw_package(&wire.package, |package| {
        package["semantic_graph"]["nodes"][0]["node_tag"] = serde_json::json!("unknown_native_tag");
    });
    let native = match filament_contract_model::read_checked_package(
        wire.package.bytes(),
        CheckedPackageReadLimits::bounded(),
        emission.evidence(),
    ) {
        CheckedPackageDispatchResult::Refused(refusal) => refusal,
        other => panic!("the native owner refuses this graph: {other:?}"),
    };
    let error = replay(wire, ReplayLimits::default()).unwrap_err();
    let ReplayRefusal::PackageWithIdentity {
        refusal:
            fsl_replay_base::request::package::ReplayPackageAdmissionRefusal::Refused {
                refusal, ..
            },
        ..
    } = &error
    else {
        panic!("the actual native cause survives replay: {error:?}");
    };
    assert_eq!(refusal.as_ref(), &native);
    let expected_package_pointer = native.loci[0].path.as_ref().unwrap().to_string();
    let expected_request_pointer = format!("/package{expected_package_pointer}");
    assert_eq!(
        error.pointer().as_deref(),
        Some(expected_request_pointer.as_str())
    );
    let expected_cause = serde_json::to_value(native.cause).unwrap();
    assert_eq!(error.cause(), expected_cause.as_str());
    let result = Err(error);
    let outcome = crate::OutcomeDocument::from_replay(&result);
    assert!(matches!(
        outcome.diagnostics()[0].locus(),
        Some(fsl_replay_base::outcome::locus::OutcomeLocus::Artifact { pointer, .. })
            if pointer == &expected_package_pointer
    ));
}

#[test]
#[trace("TC-1325", "FR-350-AC-16")]
fn original_noncanonical_package_spelling_reaches_the_native_owner_unchanged() {
    let emission = emitted();
    let mut bytes = emission.package().bytes().to_vec();
    bytes.insert(1, b' ');
    let mut wire = small(7);
    wire.package = fsl_replay_base::request::package::ReplayPackage::read(
        &bytes,
        ReplayLimits::default().input_bytes,
    )
    .unwrap();
    assert_eq!(wire.package.bytes(), bytes);
    let error = replay(wire, ReplayLimits::default()).unwrap_err();
    let ReplayRefusal::PackageWithIdentity {
        refusal:
            fsl_replay_base::request::package::ReplayPackageAdmissionRefusal::Refused {
                refusal, ..
            },
        ..
    } = &error
    else {
        panic!("native refusal: {error:?}")
    };
    assert_eq!(
        refusal.code,
        filament_contract_model::CheckedPackageRefusalCode::NoncanonicalWire
    );
    assert_eq!(error.pointer().as_deref(), Some("/package"));
}

/// The refusal of a noncanonical package names the package pointer and what
/// is wrong in words, never the native refusal's `Debug` text.
#[test]
#[trace("TC-1325", "FR-350-AC-16")]
fn noncanonical_package_refusal_message_carries_no_debug_structure() {
    let emission = emitted();
    let mut bytes = emission.package().bytes().to_vec();
    bytes.insert(1, b' ');
    let mut wire = small(7);
    wire.package = fsl_replay_base::request::package::ReplayPackage::read(
        &bytes,
        ReplayLimits::default().input_bytes,
    )
    .unwrap();
    let result = Err(replay(wire, ReplayLimits::default()).unwrap_err());
    let outcome = crate::OutcomeDocument::from_replay(&result);
    let message = outcome.diagnostics()[0].message();
    assert!(
        message.contains(
            "replay package refused at /package: the package bytes are not canonical JSON"
        ),
        "{message}"
    );
    for leak in ["CheckedPackageRefusal", "loci", "None", "{"] {
        assert!(!message.contains(leak), "{message}");
    }
}

#[test]
#[trace("TC-1325", "FR-350-AC-16")]
fn native_admission_uses_the_callers_finite_i2_input_ceiling() {
    let mut wire = small(7);
    wire.stage_limits.insert("i2.input_bytes".to_owned(), 0);
    let error = replay(wire, ReplayLimits::default()).unwrap_err();
    let ReplayRefusal::PackageWithIdentity {
        refusal: fsl_replay_base::request::package::ReplayPackageAdmissionRefusal::Incomplete(limit),
        ..
    } = &error
    else {
        panic!("native reader stop: {error:?}")
    };
    assert_eq!(limit.limit, 0);
    assert_eq!(error.code(), Code::StageLimitExceeded);
    assert_eq!(error.pointer().as_deref(), Some("/package"));
}

#[test]
#[trace("TC-1325", "FR-350-AC-16")]
fn admitted_offered_package_does_not_restore_the_retired_source_staleness_check() {
    let mut wire = small(7);
    let changed = proved().replace("x < 5", "x > 5");
    wire.byte_provision[0].2 = changed.into_bytes();
    let ReplayResult::Input(result) = replay(wire, ReplayLimits::default()).unwrap() else {
        panic!("an input replay")
    };
    assert_eq!(
        result.value(),
        Some(EvaluatedValue::Boolean(true)),
        "evaluation uses the genuine fresh recompile"
    );
}

#[test]
#[trace("TC-444", "FR-098-AC-20")]
#[trace("TC-1325", "FR-350-AC-16")]
#[trace("FR-121-AC-42")]
fn supplied_root_internal_lists_reach_the_semantic_owner_before_native_admission() {
    let mut wire = small(7);
    wire.package = crate::package_mutation_fixture::mutate_raw_package(&wire.package, |package| {
        package["lock"]["refinement_internals"] =
            serde_json::json!([{"refinement":"NoSuchRefinement", "internal":["tau"]}]);
    });
    let request = fsl_replay_certificate_check::request::decoder::decode(
        wire.fixture_copy(),
        ReplayLimits::default(),
    )
    .unwrap();
    let error = replay(wire, ReplayLimits::default()).unwrap_err();
    let expected_pointer = "/package/lock/refinement_internals/0/refinement";
    assert_eq!(
        error.pointer().as_deref(),
        Some(expected_pointer),
        "{error:?}"
    );
    let outcome = crate::OutcomeDocument::from_replay(&Err(error));
    assert!(matches!(
        outcome.diagnostics()[0].locus(),
        Some(fsl_replay_base::outcome::locus::OutcomeLocus::Document { pointer, .. })
            if pointer == expected_pointer
    ));
    // Obtain another genuine compiler failure; request-location composition
    // must retain its entire native value and its relative list locus.
    let error = replay(
        fsl_replay_certificate_check::request::decoder::to_wire(
            &request,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("bounded wire conversion")
        .expect("the request has an external replay target"),
        ReplayLimits::default(),
    )
    .unwrap_err();
    let ReplayRefusal::RefinementInternals {
        refusal,
        protocol_results,
        ..
    } = error
    else {
        panic!("the source owner checks its supplied lists: {error:?}")
    };
    let native_before = format!("{refusal:?}");
    let code = refusal.code();
    let cause = refusal.cause().map(str::to_owned);
    let ordinary = match protocol_results {
        Some(protocol_results) => ReplayRefusal::RecompileWithProtocolResults {
            refusal,
            protocol_results,
            pointer: None,
        },
        None => ReplayRefusal::Recompile {
            refusal,
            pointer: None,
        },
    };
    let located = fsl_replay_certificate_check::execute::recompile::locate_refinement_internals(
        &request, ordinary,
    );
    assert_eq!(located.code(), code);
    assert_eq!(located.cause(), cause.as_deref());
    assert_eq!(located.pointer().as_deref(), Some(expected_pointer));
    let ReplayRefusal::RefinementInternals { refusal, .. } = located else {
        panic!("located native refusal");
    };
    assert_eq!(format!("{refusal:?}"), native_before);
    let refusals = match *refusal {
        CompileRefusal::Check { refusals } => refusals,
        other => panic!("S3 list check: {other:?}"),
    };
    let fsl_semantics::check::CheckCause::Refinement(refusal) = &*refusals[0].cause else {
        panic!("typed refinement list cause: {refusals:?}")
    };
    let fsl_semantics::check::RefinementCause::InternalList(defect) = &refusal.cause else {
        panic!("typed internal list: {refusal:?}")
    };
    assert_eq!(defect.pointer, "/0/refinement");
}

#[test]
#[trace("TC-444", "FR-098-AC-20")]
fn malformed_raw_internal_list_refuses_at_its_full_carrier_location() {
    let mut wire = small(7);
    wire.package = crate::package_mutation_fixture::mutate_raw_package(&wire.package, |package| {
        package["lock"]["refinement_internals"] = serde_json::json!({});
    });
    let before = fsl_replay_certificate_check::execute::recompile::spine_run_count();
    let error = replay(wire, ReplayLimits::default()).unwrap_err();
    assert_eq!(
        fsl_replay_certificate_check::execute::recompile::spine_run_count(),
        before
    );
    assert_eq!(error.code(), Code::InvalidPackage);
    assert_eq!(error.cause(), Some("wrong-value-kind"));
    assert_eq!(
        error.pointer().as_deref(),
        Some("/package/lock/refinement_internals")
    );
    assert!(matches!(
        error,
        ReplayRefusal::Request(
            fsl_replay_base::request::ReplayRequestRefusal::PackageMember {
                cause: fsl_replay_base::request::PackageMemberCause::WrongKind,
                ..
            }
        )
    ));
}

/// FR-286-AC-40: a package the strict reader refuses as a missing import
/// writes `selection` `package-reference` and that row's hint, whichever cause
/// the reader named, for the replay's `Package` and `PackageWithIdentity`.
#[test]
#[trace("TC-3203", "FR-286-AC-40")]
fn a_missing_import_package_refusal_writes_the_package_reference_selection() {
    let emission = emitted();
    let mut wire = small(7);
    wire.package = crate::package_mutation_fixture::mutate_raw_package(&wire.package, |package| {
        package["semantic_graph"]["nodes"][0]["node_tag"] = serde_json::json!("unknown_native_tag");
    });
    let CheckedPackageDispatchResult::Refused(native) =
        filament_contract_model::read_checked_package(
            wire.package.bytes(),
            CheckedPackageReadLimits::bounded(),
            emission.evidence(),
        )
    else {
        panic!("the native owner refuses this graph");
    };
    let native = filament_contract_model::CheckedPackageRefusal::from_data(
        filament_contract_model::CheckedPackageRefusalData {
            code: filament_contract_model::CheckedPackageRefusalCode::MissingImport,
            loci: native.loci.clone(),
            cause: native.cause,
            locus: native.locus.clone(),
            contract_version: native.contract_version.clone(),
            document_pointer: native.document_pointer.clone(),
            extension_detail: native.extension_detail.clone(),
            protocol_detail: native.protocol_detail.clone(),
            type_argument_detail: native.type_argument_detail.clone(),
            selected_function_name: native.selected_function_name.clone(),
            clause_occurrence: native.clause_occurrence.clone(),
        },
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded fixture refusal");
    for named in [None, Some("invalid-value"), Some("missing-selection")] {
        let admission = fsl_replay_base::request::package::ReplayPackageAdmissionRefusal::Refused {
            refusal: Box::new(native.clone()),
            cause: named.map(Into::into),
        };
        for refusal in [
            ReplayRefusal::Package(admission.clone()),
            ReplayRefusal::PackageWithIdentity {
                refusal: admission.clone(),
                identity: None,
            },
        ] {
            assert_eq!(refusal.code(), Code::MissingImport);
            assert_eq!(refusal.cause(), Some("missing-selection"), "{named:?}");
            let document = crate::OutcomeDocument::from_replay_refusal(&refusal);
            let diagnostic = document.diagnostics().first().expect("one diagnostic");
            let wire = crate::outcome_diagnostic_fixture::assert_diagnostic_valid(diagnostic);
            assert_eq!(wire["code"], "missing_import", "{wire}");
            assert_eq!(wire["cause"], "missing-selection", "{wire}");
            assert_eq!(wire["selection"], "package-reference", "{wire}");
            assert_eq!(
                wire["hint"],
                "Supply the domain package or library that the package names, in the request's models or libraries member.",
                "{wire}"
            );
        }
    }
}

#[test]
#[trace("FR-170-AC-4", "FR-1051-AC-4")]
fn graph_preflight_refuses_a_second_genuine_compilation_before_reading_the_claim() {
    use fsl_replay_base::model_check::{
        state_graph::GraphEvidenceEnvelope, subject_identity::SubjectIdentity,
    };
    use fsl_replay_certificate_check::execute::recompile::{recompile, request_limits};
    use fsl_replay_certificate_check::model_check::graph_replay::{check_graph, preflight_graph};
    use fsl_replay_certificate_check::request::{decoder, ReplayRequestRefusal};

    let limits = ReplayLimits::default();
    let cancel = filament_exact::Cancel::new();
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let source = spine(&proved(), &packages);
    let provision = fsl_package::provide_package(
        &source.package,
        &[],
        fsl_package::EmitLimits::fixture(),
        &cancel,
    )
    .expect("genuine source provision");
    let subject = crate::ModelTraceSubject {
        initial: Vec::new(),
        universes: Vec::new(),
        expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
        timed: None,
        stutter_closure: false,
    };
    let mut wire = small(3);
    wire.replay_target = Default::default();
    wire.invocation = None;
    wire.observation = None;
    wire.source_invocation = None;
    let key = fsl_replay_base::target::test_key();
    wire.source = std::sync::Arc::new(crate::ReplaySource::ModelGraph(Box::new(
        GraphEvidenceEnvelope::new(
            wire.obligation_identity.clone(),
            fsl_route::deadlock::ItemObligation {
                subject: SubjectIdentity::default(),
                kind: fsl_route::deadlock::ObligationKind::StateGraphAuthored(key.clone()),
                reductions: Default::default(),
            },
            key.clone(),
            key.node().clone(),
            wire.profile_selections.clone(),
            wire.value_limits,
            wire.declared_domains
                .iter()
                .map(|domain| {
                    domain
                        .checked_copy(fixture_bounds(), fixture_storage())
                        .expect("fixture domain")
                })
                .collect(),
            fsl_foundation::BackendId::new(wire.backend.clone()),
            Vec::new(),
        ),
    )));
    let original_request =
        decoder::decode(wire.fixture_copy(), limits).expect("original typed request");
    let identity = request_limits(
        original_request.stage_limits(),
        original_request.value_limits(),
        limits,
    )
    .expect("the original wire selects its native limits")
    .engines
    .model_check
    .identity;
    let bounds =
        fsl_replay_spine::route::route_bounds(fsl_replay_spine::route::test_limits(), &cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let admitted = preflight_graph(
        crate::ReplayRequestInput {
            wire: wire.fixture_copy(),
            packages: &packages,
        },
        &subject,
        &provision,
        None,
        None,
        crate::GraphReplayControls {
            reference_budget: None,
            identity,
            replay_limits: limits,
            ctx: &mut ctx,
        },
    )
    .expect("graph envelope passes preflight");
    let second = decoder::decode(small(4), limits).expect("second genuine request");
    let caller = request_limits(second.stage_limits(), second.value_limits(), limits)
        .expect("second limits");
    let mut compiled = recompile::<fsl_package::UseEmissionBudget>(
        &second,
        &packages,
        &caller,
        &FixtureContext::new().exec(),
    )
    .expect("second source recompiles");
    let result = check_graph(admitted, &compiled, &mut ctx);
    assert!(
        matches!(
            result,
            Err(ReplayRefusal::Request(
                ReplayRequestRefusal::AdmissionMismatch
            ))
        ),
        "a different request reached the claim reader: {result:?}"
    );

    let original = preflight_graph(
        crate::ReplayRequestInput {
            wire,
            packages: &packages,
        },
        &subject,
        &provision,
        None,
        None,
        crate::GraphReplayControls {
            reference_budget: None,
            identity,
            replay_limits: limits,
            ctx: &mut ctx,
        },
    )
    .expect("original graph");
    let (request, limits) = original.as_ref();
    let mut genuine = recompile::<fsl_package::UseEmissionBudget>(
        request,
        &packages,
        limits,
        &FixtureContext::new().exec(),
    )
    .expect("matching compilation");
    std::mem::swap(&mut genuine.checked, &mut compiled.checked);
    assert!(matches!(
        check_graph(original, &genuine, &mut ctx),
        Err(ReplayRefusal::Request(
            ReplayRequestRefusal::AdmissionMismatch
        ))
    ));
}

/// An admitted witness is enough to enter preflight. Its claim must never be
/// consulted when the producer returns a different source compilation.
fn trace_envelope<T: fsl_eval::simulation::SubjectTransition>(
    wire: &crate::ReplayRequestWire,
) -> crate::WitnessEnvelope<crate::TemporalCounterexample<T>> {
    let occurrence = fsl_replay_base::target::test_key();
    crate::WitnessEnvelope::reconstruct(
        crate::WitnessPacket {
            obligation_identity: Some(wire.obligation_identity.clone()),
            clause_node: Some(occurrence.node().clone()),
            occurrence_key: Some(occurrence),
            replay_target: crate::ReplayTargetMembers::function(crate::replay_execution::name(&[
                "small",
            ])),
            profile_selections: Some(wire.profile_selections.clone()),
            run_limits: Some(wire.value_limits),
            declared_domains: Some(
                wire.declared_domains
                    .iter()
                    .map(|domain| {
                        domain
                            .checked_copy(fixture_bounds(), fixture_storage())
                            .expect("fixture domain")
                    })
                    .collect(),
            ),
            backend: Some(wire.backend.clone()),
            trace_position: Some(None),
            source: Some(crate::EnvelopeSource::Witness(
                crate::Witness::parse("<<<assertion|model_check|deadlock|>>>").expect("transcript"),
            )),
            family_payload: Some(crate::TemporalCounterexample {
                initial_state: 0,
                prefix: Vec::new(),
                over_binding: None,
                fairness: Vec::new(),
                kind: crate::CounterexampleKind::Formula,
                lasso: None,
                blocked: Vec::new(),
                refinement: None,
                final_delay: None,
                closure_stutters: Vec::new(),
            }),
        },
        ReplayLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("complete witness packet")
}

#[test]
#[trace("FR-128-AC-1", "FR-217-AC-1", "FR-1051-AC-4")]
fn trace_preflights_refuse_a_second_genuine_compilation_before_reading_the_claim() {
    use fsl_replay_certificate_check::execute::recompile::{recompile, request_limits};
    use fsl_replay_certificate_check::model_check::replay::{
        check_model_trace, check_protocol_trace, preflight_model_trace, preflight_protocol_trace,
        ModelTraceEvidence,
    };
    use fsl_replay_certificate_check::request::{decoder, ReplayRequestRefusal};

    let limits = ReplayLimits::default();
    let bounds = fsl_replay_spine::route::test_bounds();
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let second = decoder::decode(small(4), limits).expect("second genuine request");
    let caller = request_limits(second.stage_limits(), second.value_limits(), limits)
        .expect("second limits");
    let compiled = recompile::<fsl_package::UseEmissionBudget>(
        &second,
        &packages,
        &caller,
        &FixtureContext::new().exec(),
    )
    .expect("second source recompiles");
    let wire = small(3);
    let model = crate::ModelTraceSubject {
        initial: Vec::new(),
        universes: Vec::new(),
        expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
        timed: None,
        stutter_closure: false,
    };
    let envelope: crate::WitnessEnvelope<crate::TemporalCounterexample> = trace_envelope(&wire);
    let input = preflight_model_trace(
        wire.fixture_copy(),
        &packages,
        None,
        ModelTraceEvidence {
            subject: &model,
            envelope: &envelope,
        },
        None,
        limits,
        &mut ctx,
    )
    .expect("model preflight");
    assert!(matches!(
        check_model_trace(input, &compiled),
        Err(ReplayRefusal::Request(
            ReplayRequestRefusal::AdmissionMismatch
        ))
    ));

    let protocol = crate::ProtocolTraceSubject {
        model,
        protocol: "P".to_owned(),
        over: fsl_eval::model_subject::ModelInstance {
            population: filament_checked::key::DeclarationKey {
                package: "test/counter".to_owned(),
                node: "ix://test/counter/counters".to_owned(),
            },
            key: "c".to_owned(),
        },
        roles: Vec::new(),
        capacities: Vec::new(),
        memory: Default::default(),
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
    };
    let envelope = trace_envelope::<fsl_eval::simulation::protocol::ProtocolTransition>(&wire);
    let input = preflight_protocol_trace(
        crate::ReplayRequestInput {
            wire,
            packages: &packages,
        },
        None,
        &protocol,
        &envelope,
        crate::ReplayControls {
            reference_budget: None,
            replay_limits: limits,
            ctx: &mut ctx,
        },
    )
    .expect("protocol preflight");
    assert!(matches!(
        check_protocol_trace(input, &compiled),
        Err(ReplayRefusal::Request(
            ReplayRequestRefusal::AdmissionMismatch
        ))
    ));
}
