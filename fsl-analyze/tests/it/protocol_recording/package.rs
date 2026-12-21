// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine package-domain recording checks with explicit raw-observation oracles.

use super::*;
use fsl_analyze::protocol_analysis::recording::{
    recording_assessment_package, RecordingAssessment, RecordingCause,
};
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use std::sync::{Arc, Mutex};

fn both(body: &str, name: &str, recording: &Value, check: impl Fn(&RecordingAssessment)) {
    let case = crate::protocol_system::Case::new(body, &[0]);
    both_case(&case, name, recording, check);
}

fn both_case(
    case: &crate::protocol_system::Case,
    name: &str,
    recording: &Value,
    check: impl Fn(&RecordingAssessment),
) {
    both_subject(&case.checked, &case.subject(name), name, recording, check);
}

fn both_subject(
    checked: &fsl_package::CheckedPackage,
    subject: &fsl_eval::model_subject::ProtocolSubject<'_>,
    name: &str,
    recording: &Value,
    check: impl Fn(&RecordingAssessment),
) {
    with_subject_package_input(checked, subject, name, None, |input, original| {
        let bytes = recording.to_string();
        let cancel = original.lock().unwrap().bounds().cancel().clone();
        let root = crate::route::TestRoot::with_cancel(&cancel);
        let source = assess_recording(
            checked,
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &mut root.exec(),
        )
        .unwrap();
        let package = recording_assessment_package(
            input,
            name,
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut root.exec(),
        )
        .unwrap();
        check(&source);
        check(&package);
        assert_eq!(
            serde_json::to_value(package.obligations()).unwrap(),
            serde_json::to_value(source.obligations()).unwrap()
        );
        assert_eq!(package.facts(), source.facts());
    });
}

/// The genuine package-route input of protocol `name` in `case`, built as the
/// native-analyze package run builds it, lent to `visit` with its original
/// native-join allowance.
pub(crate) fn with_package_input<R>(
    case: &crate::protocol_system::Case,
    name: &str,
    visit: impl FnOnce(
        &fsl_eval::simulation::model::ModelCheckInput<'_>,
        &Arc<Mutex<filament_contract_model::NativeJoinBudget>>,
    ) -> R,
) -> R {
    with_subject_package_input(&case.checked, &case.subject(name), name, None, visit)
}

pub(crate) fn with_legacy_requirement_input<R>(
    case: &crate::protocol_system::Case,
    name: &str,
    visit: impl FnOnce(&fsl_eval::simulation::model::ModelCheckInput<'_>) -> R,
) -> R {
    with_subject_package_input(
        &case.checked,
        &case.subject(name),
        name,
        Some(|wire| {
            assert!(wire
                .as_object_mut()
                .unwrap()
                .remove("protocol_requirement_occurrences")
                .is_some());
        }),
        |input, _| visit(input),
    )
}

fn with_subject_package_input<R>(
    checked: &fsl_package::CheckedPackage,
    source_subject: &fsl_eval::model_subject::ProtocolSubject<'_>,
    name: &str,
    edit_wire: Option<fn(&mut Value)>,
    visit: impl FnOnce(
        &fsl_eval::simulation::model::ModelCheckInput<'_>,
        &Arc<Mutex<filament_contract_model::NativeJoinBudget>>,
    ) -> R,
) -> R {
    let graph = checked.checker_record();
    let clocks = graph
        .checked()
        .protocols()
        .iter()
        .zip(graph.protocol_facts())
        .flat_map(|(protocol, facts)| {
            let compensations = (0..protocol.obligations().compensations().len())
                .map(|index| facts.compensation_span(index));
            let awaits = (0..protocol.awaits().len()).map(|index| facts.await_span(index));
            compensations.chain(awaits)
        })
        .map(|span| {
            let span = span.expect("the checker keeps the span of each template and await");
            fsl_package::temporal_clock_selection(
                graph.source().clone(),
                span,
                fsl_package::ClockConfiguration::Timed { unit: "s".into() },
            )
        })
        .collect::<Vec<_>>();
    let mut clocks = clocks;
    clocks.extend(
        graph
            .checked()
            .temporal_clauses()
            .iter()
            .zip(graph.temporal_clause_facts())
            .filter_map(|(temporal, facts)| {
                use filament_checked::model::temporal::TemporalProfile;
                use fsl_package::ClockConfiguration;
                let clock = match temporal.clause().profile() {
                    TemporalProfile::EventPositionFalseExtension => {
                        ClockConfiguration::EventPosition {
                            sequence_authority: temporal.clause().clock().into(),
                        }
                    }
                    TemporalProfile::TimestampedEventFiniteWindow => {
                        ClockConfiguration::TimestampedEvent {
                            timestamp_unit: "ms".into(),
                        }
                    }
                    TemporalProfile::FixedSampleFalseExtension => {
                        use fsl_package::ClockExactNumber::Integer;
                        ClockConfiguration::FixedSample {
                            epoch: Integer {
                                decimal: "0".into(),
                            },
                            period: Integer {
                                decimal: "1".into(),
                            },
                            unit: "sample".into(),
                        }
                    }
                    TemporalProfile::Timed => ClockConfiguration::Timed { unit: "s".into() },
                    TemporalProfile::InfiniteTrace => return None,
                };
                Some(fsl_package::temporal_clock_selection(
                    graph.source().clone(),
                    facts.span(),
                    clock,
                ))
            }),
    );
    let emitted = fsl_package::emit(
        checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&clocks),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        }
        .through_original_operation(),
    )
    .unwrap();
    let mut evidence = emitted.evidence().clone();
    for (identity, document) in source_subject.model.simulation.packages.iter() {
        evidence
            .insert_domain_package_document(
                identity.clone(),
                document.to_json_bytes().into_boxed_slice(),
            )
            .unwrap();
    }
    let original = Arc::new(Mutex::new(V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds())));
    let bytes = emitted.package().bytes();
    let edited = edit_wire.map(|edit| {
        let mut wire = serde_json::from_slice(bytes).unwrap();
        edit(&mut wire);
        serde_json::to_vec(&wire).unwrap()
    });
    let admitted = match filament_contract_model::read_checked_package_with_budget(
        edited.as_deref().unwrap_or(bytes),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
        &mut original.lock().unwrap(),
    ) {
        filament_contract_model::CheckedPackageBudgetedDispatchResult::AdmittedV2(package) => {
            package
        }
        other => panic!("actual emitted package must admit: {other:?}"),
    };
    let (identities, equality) = {
        let original = original.lock().unwrap();
        (
            fsl_package::identity_rows(&emitted, &admitted, original.bounds(), original.storage())
                .unwrap(),
            fsl_package::equality_witness(
                &emitted,
                &admitted,
                original.bounds(),
                original.storage(),
            )
            .unwrap(),
        )
    };
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut original.lock().unwrap(),
        )
        .unwrap();
    let owner = PackageModelInput::of_with_native_budget(
        &bare,
        source_subject.model.simulation.packages,
        source_subject.model.simulation.limits.normalization,
        &mut original.lock().unwrap(),
    )
    .unwrap()
    .with_reference_budget(
        Arc::clone(&original),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let input = owner.input();
    assert!(input.package_owner().is_some());
    visit(&input, &original)
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-67", "FR-991-AC-4")]
fn exact_requirement_selection_uses_original_storage_stop_and_cancel() {
    use filament_exact::{CancelCause, PhysicalStop, Stop};
    use fsl_engine_protocol::protocol_analysis::recording_input::Protocol;
    use fsl_replay::NativeProtocolPrefixRefusal;

    let case = crate::protocol_monitor_session::requirement_case("");
    with_package_input(&case, "Flow", |input, original| {
        let (storage, cancel) = {
            let owner = original.lock().unwrap();
            (owner.storage().clone(), owner.bounds().cancel().clone())
        };
        let occupied = storage
            .reserve(storage.bound() - storage.live())
            .expect("all remaining storage is live");
        let root = crate::route::TestRoot::with_cancel(&cancel);
        let Err(refusal) = Protocol::package(input, "Flow", &root.exec()) else {
            panic!("the original storage owner must stop selection");
        };
        let Some(NativeProtocolPrefixRefusal::Stopped {
            stop:
                Stop::Physical(PhysicalStop::WorkspaceLimit {
                    bound, requested, ..
                }),
            locus: Some(locus),
        }) = refusal.native_prefix()
        else {
            panic!("retain the original live-storage limit: {refusal:?}");
        };
        assert_eq!(*bound, storage.bound());
        assert!(
            matches!(requested, filament_exact::Needed::Exact(n) | filament_exact::Needed::AtLeast(n) if n > bound)
        );
        assert_eq!(locus.form, "recording-package-metadata");
        assert_eq!(storage.live(), storage.bound());
        drop(occupied);
        assert!(Protocol::package(input, "Flow", &root.exec())
            .expect("released storage admits the selection")
            .is_some());
    });
    with_package_input(&case, "Flow", |input, original| {
        let cancel = original.lock().unwrap().bounds().cancel().clone();
        cancel.cancel(CancelCause::Requested);
        let root = crate::route::TestRoot::with_cancel(&cancel);
        let Err(refusal) = Protocol::package(input, "Flow", &root.exec()) else {
            panic!("the original cancellation stops exact requirement selection");
        };
        assert!(matches!(
            refusal.native_prefix(),
            Some(NativeProtocolPrefixRefusal::Stopped {
                stop: Stop::Cancelled {
                    cause: CancelCause::Requested
                },
                ..
            })
        ));
    });
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-67")]
fn selected_requirement_form_retains_its_typed_recording_refusal() {
    use filament_checked::model::temporal::TemporalProfile;
    use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_engine_protocol::protocol_analysis::recording_input::{form_probe, Protocol};
    use fsl_eval::simulation::model::{ModelKeyError, PendingClauseForm};
    use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded, ALLOCATION_FAILED};
    use fsl_foundation::Setting;
    use fsl_replay::NativeProtocolPrefixRefusal;
    use fsl_semantics::{family::ClassifyFailure, source::PackageClauseRefusal};

    let case = crate::protocol_monitor_session::requirement_case("");
    let clause = case
        .checked
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| clause.clause().name() == "NeverRefused")
        .expect("first authored requirement");
    let claim = OccurrenceKey::new(clause.identity().clone(), clause.claim().clone());
    let refuse = |error| {
        with_package_input(&case, "Flow", |input, original| {
            let cancel = original.lock().unwrap().bounds().cancel().clone();
            let root = crate::route::TestRoot::with_cancel(&cancel);
            let (result, selected) =
                form_probe::refuse_next(error, || Protocol::package(input, "Flow", &root.exec()));
            assert_eq!(selected.as_ref(), Some(&claim));
            let Err(refusal) = result else {
                panic!("the selected form must refuse")
            };
            refusal
        })
    };

    let requested = usize::MAX;
    let source = Vec::<u8>::new().try_reserve_exact(requested).unwrap_err();
    let refusal = refuse(PendingClauseForm::Use(
        fsl_package::BareClauseFormRefusal::NativeAllocation { requested, source },
    ));
    assert_eq!(refusal.code(), ALLOCATION_FAILED);
    assert!(
        matches!(refusal.native_prefix(), Some(NativeProtocolPrefixRefusal::Key(
        ModelKeyError::Encoding(EncodingRefusal::Allocation { requested: actual })
    )) if *actual == requested)
    );

    let horizon = LimitExceeded::new(Setting::S3WorkUnits, u64::MAX, u128::from(u64::MAX) + 1);
    let domain = LimitExceeded::new(Setting::S3Nodes, 64, 65);
    for (form, original) in [
        (PackageClauseRefusal::Horizon(horizon.clone()), horizon),
        (
            PackageClauseRefusal::Domains(ClassifyFailure::Limit(domain.clone())),
            domain,
        ),
    ] {
        let refusal = refuse(PendingClauseForm::Build(form));
        assert!(refusal.is_limit());
        assert_eq!(refusal.code(), original.catalog_code());
        assert_eq!(refusal.clause_limit(), Some(&original));
    }

    let refusal = refuse(PendingClauseForm::Build(PackageClauseRefusal::Profile(
        TemporalProfile::Timed,
    )));
    assert!(refusal.is_unavailable());
    assert_eq!(
        refusal.code(),
        CatalogCode::new("unsupported_construct", "not-yet-implemented")
    );
}

#[test]
#[trace("FR-990-AC-12", "FR-991-AC-4", "FR-531-AC-30")]
fn package_metadata_preserves_original_storage_denial() {
    use filament_exact::{Needed, PhysicalStop, Stop};
    use fsl_engine_protocol::protocol_analysis::recording_input::Protocol;
    use fsl_replay::NativeProtocolPrefixRefusal;

    let case = crate::protocol_system::Case::new(&flow(), &[0]);
    with_package_input(&case, "Flow", |input, original| {
        let (storage, cancel) = {
            let owner = original.lock().unwrap();
            (owner.storage().clone(), owner.bounds().cancel().clone())
        };
        // The six controls, metadata rows and text in Flow need 306 bytes.
        let available = 305;
        let occupied = storage
            .reserve(storage.bound() - storage.live() - available)
            .expect("earlier live storage leaves the short metadata allowance");
        let root = crate::route::TestRoot::with_cancel(&cancel);
        let before = storage.live();
        let Err(refusal) = Protocol::package(input, "Flow", &root.exec()) else {
            panic!("one byte short must stop metadata admission");
        };
        assert!(
            matches!(
                refusal.native_prefix(),
                Some(NativeProtocolPrefixRefusal::Stopped {
                    stop: Stop::Physical(PhysicalStop::WorkspaceLimit { bound, requested, .. }),
                    locus: Some(locus),
                }) if *bound == storage.bound()
                    && *requested == Needed::Exact(storage.bound() + 1)
                    && locus.form == "recording-package-metadata"
            ),
            "{refusal:?}"
        );
        assert_eq!(storage.live(), before);
        drop(occupied);
    });
}

#[test]
#[trace("FR-990-AC-12", "FR-991-AC-4")]
fn package_metadata_admits_exact_live_storage() {
    use fsl_engine_protocol::protocol_analysis::recording_input::Protocol;

    let case = crate::protocol_system::Case::new(&flow(), &[0]);
    with_package_input(&case, "Flow", |input, original| {
        let (storage, cancel) = {
            let owner = original.lock().unwrap();
            (owner.storage().clone(), owner.bounds().cancel().clone())
        };
        let available = 306;
        let occupied = storage
            .reserve(storage.bound() - storage.live() - available)
            .expect("leave exactly enough live storage for Flow's metadata");
        let before = storage.live();
        let root = crate::route::TestRoot::with_cancel(&cancel);
        let admitted = Protocol::package(input, "Flow", &root.exec())
            .expect("the exact metadata storage fits")
            .expect("Flow is supported");
        assert_eq!(storage.live(), storage.bound());
        drop(admitted);
        assert_eq!(storage.live(), before);
        drop(occupied);
    });
}

#[test]
#[trace("FR-990-AC-12", "FR-991-AC-4", "FR-531-AC-30")]
fn repeat_metadata_retains_earlier_live_storage() {
    use filament_exact::{Needed, PhysicalStop, Stop};
    use fsl_engine_protocol::protocol_analysis::recording_input::Protocol;
    use fsl_replay::NativeProtocolPrefixRefusal;

    let body = flow().replace(
        "send Placed via Order as (placed: Ack) { true };",
        "repeat Loop by Buyer visible () while { true } sequence Body { event Tick by Buyer as (tick: Boolean) { true }; } send Placed via Order as (placed: Ack) { true };",
    );
    let case = crate::protocol_system::Case::new(&body, &[0]);
    with_package_input(&case, "Flow", |input, original| {
        let form = input.evaluator.package_protocol("Flow").unwrap();
        assert_eq!(
            form.controls
                .iter()
                .filter(|control| {
                    control.operation == fsl_package::protocol_view::ControlOperation::Repeat
                })
                .count(),
            1,
        );
        let (storage, cancel) = {
            let owner = original.lock().unwrap();
            (owner.storage().clone(), owner.bounds().cancel().clone())
        };
        let prior = storage.live();
        let occupied = storage
            .reserve(storage.bound() - prior - 483)
            .expect("earlier live storage leaves one byte too few for repeat metadata");
        let before = storage.live();
        let root = crate::route::TestRoot::with_cancel(&cancel);
        let Err(refusal) = Protocol::package(input, "Flow", &root.exec()) else {
            panic!("repeat metadata must reserve its storage");
        };
        assert!(
            matches!(
                refusal.native_prefix(),
                Some(NativeProtocolPrefixRefusal::Stopped {
                    stop: Stop::Physical(PhysicalStop::WorkspaceLimit { bound, requested, .. }),
                    locus: Some(locus),
                }) if *bound == storage.bound()
                    && *requested == Needed::Exact(storage.bound() + 1)
                    && locus.form == "recording-package-metadata"
            ),
            "{refusal:?}"
        );
        assert_eq!(storage.live(), before);
        drop(occupied);
        assert_eq!(storage.live(), prior);
        let admitted = Protocol::package(input, "Flow", &root.exec())
            .expect("released storage permits the repeat")
            .expect("Flow is supported");
        assert!(storage.live() > prior);
        drop(admitted);
        assert_eq!(storage.live(), prior);
    });
}

pub(crate) fn flow() -> String {
    order_protocol(true).replace("M::Core", "M::Cell")
}

#[test]
#[trace("FR-895-AC-30", "FR-895-AC-31", "FR-895-AC-35", "FR-895-AC-36")]
fn admitted_package_predicate_joins_preserve_branch_premises_and_losing_branches() {
    for (expression, observations, wanted) in [
        (
            "left and right",
            vec!["L", "R", "Placed"],
            RecordingVerdict::Satisfied,
        ),
        (
            "left",
            vec!["L", "Placed", "R"],
            RecordingVerdict::Satisfied,
        ),
        (
            "left and not left",
            vec!["L", "Placed"],
            RecordingVerdict::Violated,
        ),
    ] {
        let body = flow().replace(
            "run sequence Main {",
            concat!(
                "run sequence Main { parallel Both memory sc { ",
                "branch left sequence Left { event L by Buyer as (l: Ack) { true }; } ",
                "branch right sequence Right { event R by Buyer as (r: Ack) { true }; } ",
                "} join predicate(joined) [right, left] outstanding cancel;"
            ),
        );
        let body = format!("function joined using v(left: Boolean, right: Boolean): Boolean pure {{ {expression} }}\n{body}");
        let observations = observations.iter().map(|name| match *name {
            "Placed" => json!({"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer",
                "instance":workflow_key(), "keys":{"message":"m", "delivery":"d"}, "record":{"ok":true}}),
            name => {
                let branch = if name == "L" { "left::Left" } else { "right::Right" };
                json!({"kind":"event", "node":format!("Flow::Main::Both::{branch}::{name}"),
                    "role":"Buyer", "instance":workflow_key(), "keys":{}, "record":{"ok":true}})
            }
        }).collect::<Vec<_>>();
        let recording = json!({
            "format":"filament.protocol-recording/1", "protocol":"Flow", "execution_instance":workflow_key(),
            "local_order":{"Buyer":(0..observations.len()).collect::<Vec<_>>()},
            "observations":observations, "correlations":[],
            "closure":{"state":"closed", "premises":[
                {"kind":"execution", "node":"Flow::Done"},
                {"kind":"branch", "node":"Flow::Main::Both::left"},
                {"kind":"branch", "node":"Flow::Main::Both::right"},
                {"kind":"branch", "node":"Flow::Main::Decide::no"},
                {"kind":"branch", "node":"Flow::Main::Decide::yes"}
            ]}
        });
        both(&body, "Flow", &recording, |assessment| {
            let placed = assessment
                .obligations()
                .iter()
                .find(|row| {
                    row.obligation.kind == "enabledness"
                        && row.obligation.node.as_deref() == Some("Flow::Main::Placed")
                })
                .expect("the actual send has an enabledness obligation");
            assert_eq!(placed.verdict, wanted, "{expression}");
            if expression == "left" {
                let losing = assessment
                    .obligations()
                    .iter()
                    .find(|row| {
                        row.obligation.kind == "enabledness"
                            && row.obligation.node.as_deref()
                                == Some("Flow::Main::Both::right::Right::R")
                    })
                    .expect("the losing branch is retained");
                assert_eq!(losing.verdict, RecordingVerdict::Violated);
                assert_eq!(losing.cause, Some(RecordingCause::Unexpected));
            }
        });
    }
}

#[test]
#[trace("FR-895-AC-1", "FSpec-FR-059-AC-14")]
fn admitted_package_duplicate_delivery_retains_distinct_delivery_keys() {
    both(
        &flow(),
        "Flow",
        &duplicate_delivery_recording(),
        |assessment| {
            assert!(assessment.facts().iter().any(|fact| matches!(fact,
            RecordingFact::DuplicateDelivery { delivery_keys,.. } if delivery_keys == &vec![json!("d-0"),json!("d-1")]
        )));
            let row = assessment
                .obligations()
                .iter()
                .find(|row| row.obligation.kind == "channel-premise")
                .unwrap();
            assert_eq!(row.verdict, RecordingVerdict::Violated);
            assert_eq!(row.cause, Some(RecordingCause::Duplicated));
        },
    );
}

#[test]
#[trace("FR-895-AC-1", "FSpec-FR-059-AC-14")]
fn admitted_package_fifo_uses_original_payload_binder_and_expression() {
    let body = flow().replace("ordering unordered", "ordering fifo by (m: Ack) { m.ok }");
    let recording = json!({
        "format":"filament.protocol-recording/1","protocol":"Flow","execution_instance":workflow_key(),
        "observations":[
            {"kind":"send","node":"Flow::Main::Placed","role":"Buyer","instance":workflow_key(),"keys":{"message":"m-1","delivery":"d-1"},"record":{"ok":true}},
            {"kind":"send","node":"Flow::Main::Placed","role":"Buyer","instance":workflow_key(),"keys":{"message":"m-2","delivery":"d-2"},"record":{"ok":true}},
            {"kind":"receive","node":"Flow::Main::Got","role":"Seller","instance":workflow_key(),"keys":{"message":"m-2","delivery":"d-2"},"record":{"ok":true}},
            {"kind":"receive","node":"Flow::Main::Got","role":"Seller","instance":workflow_key(),"keys":{"message":"m-1","delivery":"d-1"},"record":{"ok":true}}
        ],"local_order":{"Buyer":[0,1],"Seller":[2,3]},"correlations":[{"send":0,"receive":3},{"send":1,"receive":2}],
        "closure":{"state":"open","premises":[]}
    });
    both(&body, "Flow", &recording, |assessment| {
        let row = assessment
            .obligations()
            .iter()
            .find(|row| row.obligation.kind == "channel-premise")
            .unwrap();
        assert_eq!(row.verdict, RecordingVerdict::Violated);
        assert_eq!(row.cause, Some(RecordingCause::Misordered));
        assert_eq!(row.witness, [2, 3, 0, 1]);
    });
    let mut distinct = recording;
    distinct["observations"][1]["record"]["ok"] = json!(false);
    distinct["observations"][2]["record"]["ok"] = json!(false);
    both(&body, "Flow", &distinct, |assessment| {
        let row = assessment
            .obligations()
            .iter()
            .find(|row| row.obligation.kind == "channel-premise")
            .unwrap();
        assert_ne!(row.cause, Some(RecordingCause::Misordered));
    });
}

#[test]
#[trace("FR-895-AC-47", "FR-990-AC-17", "FSpec-FR-059-AC-10")]
fn admitted_package_compensation_preserves_interleaved_attempts_and_recovery() {
    use crate::recording_fixture::origin::{
        authored_checkpoint, with_fixture_routes_and_subject_for, FinalCheckpoint, FixtureModel,
        PAY,
    };
    let source = PAY.replace("attempts 2 of Attempt;", "attempts 1 of Attempt;");
    with_fixture_routes_and_subject_for(
        &source,
        "Pay",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, _, system, budget, cancel, definitions, subject, checked| {
            if route != "source" {
                return;
            }
            let seed = authored_checkpoint(
                system,
                budget,
                cancel,
                &definitions[&0],
                FinalCheckpoint::Unrecovered,
            );
            let mut recovery = seed["observations"]
                .as_array()
                .unwrap()
                .iter()
                .find(|observation| observation["kind"] == "recovery")
                .unwrap()
                .clone();
            recovery["instance"] = json!(workflow_key());
            let recording = paid_recording(json!([
                paid_effect("effect-1", "operation-1"),
                compensation_attempt("comp-1", "failed", None),
                recovery,
                compensation_attempt("comp-2", "timed-out", Some("comp-1"))
            ]));
            both_subject(checked, subject, "Pay", &recording, |assessment| {
                let row = assessment
                    .obligations()
                    .iter()
                    .find(|row| row.obligation.kind == "compensation")
                    .unwrap();
                assert_eq!(row.witness, [0, 1, 2, 3]);
                assert_eq!(row.verdict, RecordingVerdict::Violated);
                assert_eq!(row.violations, ["retry-bound-exceeded"]);
                let attempts = row.attempt_outcomes.as_ref().unwrap();
                assert_eq!(
                    serde_json::to_value(attempts).unwrap(),
                    json!([
                        {"observation":1,"outcome":"failed"},{"observation":3,"outcome":"timed-out"}
                    ])
                );
            });
        },
    );
}

#[test]
#[trace("FR-895-AC-47", "FSpec-FR-059-AC-10")]
fn admitted_package_duplicate_effect_keeps_its_distinct_raw_fact() {
    use crate::recording_fixture::origin::{
        authored_checkpoint, with_fixture_routes_and_subject_for, FinalCheckpoint, FixtureModel,
        PAY,
    };
    with_fixture_routes_and_subject_for(
        PAY,
        "Pay",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, _, system, budget, cancel, definitions, subject, checked| {
            if route != "source" {
                return;
            }
            let seed = authored_checkpoint(
                system,
                budget,
                cancel,
                &definitions[&0],
                FinalCheckpoint::Recovered,
            );
            let mut recovery = seed["observations"]
                .as_array()
                .unwrap()
                .iter()
                .find(|observation| observation["kind"] == "recovery")
                .unwrap()
                .clone();
            recovery["instance"] = json!(workflow_key());
            let recording = paid_recording(json!([
                paid_effect("effect-1", "operation-1"),
                paid_effect("effect-2", "operation-1"),
                compensation_attempt("comp-1", "successful", None),
                recovery
            ]));
            both_subject(checked, subject, "Pay", &recording, |assessment| {
                let effects = assessment
                    .facts()
                    .iter()
                    .filter_map(|fact| match fact {
                        RecordingFact::DuplicateBusinessEffect {
                            business_effect_keys,
                            ..
                        } => Some(business_effect_keys),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                assert_eq!(effects, [&vec![json!("effect-1"), json!("effect-2")]]);
                let row = assessment
                    .obligations()
                    .iter()
                    .find(|row| row.obligation.kind == "compensation")
                    .unwrap();
                assert_eq!(row.witness, [0, 2, 3]);
                assert_eq!(
                    serde_json::to_value(row.attempt_outcomes.as_ref().unwrap()).unwrap(),
                    json!([{"observation":2,"outcome":"successful"}])
                );
            });
        },
    );
}

#[test]
#[trace("FR-990-AC-12", "FR-990-AC-14", "FR-990-AC-15", "FR-895-AC-47")]
fn admitted_package_distinct_templates_keep_equal_public_rows_separate() {
    let first =
        crate::protocol_compensation::refund("Main::Paid", "dec", 1, "false", "never", "true");
    let second = first.replace("compensate Refund ", "compensate RefundAgain ");
    assert_ne!(first, second);
    let body = crate::fill::contracts("self.v = 0")
        + crate::protocol_compensation::REFUND
        + &crate::fill::protocol(
            "Pay",
            &(first + &second),
            &crate::protocol_compensation::pay_run(""),
            "d",
        );
    // A recovery observation selects exactly one checked definition. Keep
    // both equal-looking pending rows without attributing one recovery to two.
    let recording = paid_recording(json!([paid_effect("effect-1", "operation-1")]));
    both(&body, "Pay", &recording, |assessment| {
        let rows = assessment
            .obligations()
            .iter()
            .filter(|row| row.obligation.kind == "compensation")
            .collect::<Vec<_>>();
        assert_eq!(rows.len(), 2);
        assert_ne!(rows[0].publication_key, rows[1].publication_key);
        assert_eq!(
            serde_json::to_value(rows[0]).unwrap(),
            serde_json::to_value(rows[1]).unwrap()
        );
        for row in rows {
            assert_eq!(row.obligation.node.as_deref(), Some("Pay::Main::Paid"));
            assert_eq!(row.verdict, RecordingVerdict::Pending);
            assert_eq!(row.witness, [0]);
            assert_eq!(row.awaiting, ["compensation-effect"]);
            assert_eq!(row.attempt_outcomes.as_deref(), Some([].as_slice()));
        }
    });
}

#[test]
#[trace("FR-895-AC-52", "FSpec-FR-059-AC-9")]
fn admitted_package_await_keeps_actual_clock_bounds_and_empty_missing_reading_witness() {
    let body = crate::protocol_replay_mode::await_protocol();
    let mut case = crate::protocol_system::Case::new(&body, &[0]);
    case.checked = crate::fill::package_with(
        &format!(
            "{}profile t0 = \"filament.temporal.timed/v1\";\n",
            crate::fill::PROTOCOL_PROFILE,
        ),
        &body,
    );
    let mut recording = crate::protocol_replay_mode::await_recording(&[
        "Start",
        "W1::Seen1",
        "W1::Seen1",
        "W1::Seen1",
        "End",
    ]);
    recording["closure"] = json!({"state":"open","premises":[]});
    recording["observations"][1]["clocks"] = json!({"c":0});
    recording["observations"][2]["clocks"] = json!({"c":2});
    both_case(&case, "P", &recording, |assessment| {
        let rows = assessment
            .obligations()
            .iter()
            .filter(|row| {
                row.obligation.kind == "window"
                    && row.obligation.node.as_deref() == Some("P::Main::W1")
            })
            .collect::<Vec<_>>();
        assert_eq!(rows.len(), 3);
        assert_eq!(
            (rows[0].verdict, rows[0].witness.as_slice()),
            (RecordingVerdict::Satisfied, [1].as_slice())
        );
        assert_eq!(
            (rows[1].verdict, rows[1].witness.as_slice()),
            (RecordingVerdict::Violated, [2].as_slice())
        );
        assert_eq!(
            (rows[2].verdict, rows[2].witness.as_slice()),
            (RecordingVerdict::Pending, [].as_slice())
        );
    });
}

fn sample_requirement(profile: &str, formula: &str) -> crate::protocol_system::Case {
    let mut case = crate::protocol_system::Case::new(&flow(), &[0]);
    let protocol = flow()
        .replacen("record Ack { ok: Boolean; }\n", "", 1)
        .replacen(
            "run sequence Main {",
            "requires temporal Seen;\nrun sequence Main {",
            1,
        );
    let units = if profile == "timed" {
        "dimension Time;\nunit s : Time = rational(1, 1);\n"
    } else {
        ""
    };
    let profiles = format!(
        "{}profile t = \"filament.temporal.{profile}/v1\";\n",
        crate::fill::PROTOCOL_PROFILE
    );
    let body = format!(
        "{units}record Ack {{ ok: Boolean; }}\n\
         temporal Seen using t over (a: Ack) clock \"events\" on origin {{ {formula} }}\n\
         {protocol}"
    );
    case.checked = if profile == "timed" {
        timed_requirement(&crate::fill::unit_text_with(&profiles, &body))
    } else {
        crate::fill::package_with(&profiles, &body)
    };
    case
}

// Bind the timed clock at checking as well as emission so only the recording
// lacks progress evidence, and the temporal declaration itself is valid.
fn timed_requirement(text: &str) -> fsl_package::CheckedPackage {
    use crate::shared_world::{declarations, OperationClauses, UnitSource};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    let packages = fsl_model_intake::package_input(
        [crate::fill::document().as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the fixture model package admits");
    let source = UnitSource {
        authority: "test",
        identity: "flow",
        path: "flow.fsl",
    };
    let clocks = std::collections::BTreeMap::from([(
        "events".to_owned(),
        fsl_package::ClockConfiguration::Timed { unit: "s".into() },
    )]);
    let checked = declarations(
        text,
        &source,
        "package",
        &packages,
        OperationClauses::Parsed,
        Vec::new(),
    )
    .expect("assemble timed Flow")
    .with_clock_configurations(&clocks)
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("Seen has a timed clock");
    fsl_package::CheckedPackage::link(checked)
}

fn sample_run(closure: &str) -> Value {
    recording(
        complete_observations(),
        json!({"Buyer": [0], "Seller": [1, 2, 3]}),
        closure,
    )
}

fn assert_requirement(
    case: &crate::protocol_system::Case,
    closure: &str,
    verdict: RecordingVerdict,
    cause: Option<RecordingCause>,
) {
    both_case(case, "Flow", &sample_run(closure), |assessment| {
        let mut rows = assessment
            .obligations()
            .iter()
            .filter(|row| row.obligation.kind == "requirement");
        let row = rows.next().expect("Seen requirement");
        assert_eq!(row.obligation.node.as_deref(), Some("temporal:0"));
        assert_eq!(
            (row.verdict, row.cause),
            (verdict, cause),
            "{closure}: {row:?}"
        );
        assert!(rows.next().is_none());
    });
}

#[test]
#[trace("FR-895-AC-72")]
fn infinite_sample_requirement_reads_an_open_finite_prefix() {
    let case = sample_requirement("infinite-trace", "always holds(a.ok)");
    assert_requirement(&case, "open", RecordingVerdict::Pending, None);
    assert_requirement(
        &case,
        "closed",
        RecordingVerdict::Violated,
        Some(RecordingCause::Missing),
    );
    let good = sample_requirement("infinite-trace", "eventually holds(a.ok)");
    assert_requirement(&good, "open", RecordingVerdict::Satisfied, None);
    let bad = sample_requirement("infinite-trace", "always holds(not a.ok)");
    assert_requirement(
        &bad,
        "open",
        RecordingVerdict::Violated,
        Some(RecordingCause::Unexpected),
    );
}

#[test]
#[trace("FR-895-AC-72")]
fn bounded_sample_requirements_use_false_extension_after_the_last_ack() {
    // The send and receive supply exactly two true Ack samples.
    for profile in [
        "fixed-sample.false-extension",
        "event-position.false-extension",
    ] {
        let within = sample_requirement(profile, "always[0,1] holds(a.ok)");
        assert_requirement(&within, "closed", RecordingVerdict::Satisfied, None);
        let beyond = sample_requirement(profile, "always[0,2] holds(a.ok)");
        assert_requirement(
            &beyond,
            "closed",
            RecordingVerdict::Violated,
            Some(RecordingCause::Unexpected),
        );
    }
}

#[test]
#[trace("FR-895-AC-73")]
fn a_timed_requirement_refuses_a_finite_recording_without_progress() {
    let case = sample_requirement("timed", "eventually[0 s, 5 s] holds(a.ok)");
    let run = sample_run("closed").to_string();
    let source = assess_recording(
        &case.checked,
        run.as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("the samples carry no time progress");
    assert_eq!(source.code().code(), "invalid_runtime_input");
    assert_eq!(source.code().cause(), "invalid-value");
    assert!(source.to_string().contains("Seen"), "{source}");
    with_package_input(&case, "Flow", |input, original| {
        let cancel = original.lock().unwrap().bounds().cancel().clone();
        let root = crate::route::TestRoot::with_cancel(&cancel);
        let refusal = recording_assessment_package(
            input,
            "Flow",
            run.as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut root.exec(),
        )
        .expect_err("the package requires a timed trace");
        assert_eq!(refusal.code(), source.code());
        let detail = refusal.to_string();
        assert!(detail.contains("Seen"), "{detail}");
        assert!(detail.contains("timed"), "{detail}");
        assert!(detail.contains("finite"), "{detail}");
    });
}
