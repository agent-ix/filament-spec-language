// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-only public preparation; no expected value or backend dispatch.
use fsl_package_base::ObligationIdentity;
use fsl_replay::*;
use ix_trace_rs::trace;
use std::collections::BTreeMap;

const MODEL: &[u8] = include_bytes!("../../../examples/config-version/model.semantic-ir.json");
const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.model.complete/v1\";\n\
model Config = \"example/config-version\";\n\
pre Guard using v on Config::ConfigVersion::attemptUpdate { true }\n";

fn fixture() -> ReplayRequestWire {
    fixture_from(SOURCE, MODEL)
}

fn fixture_from(source: &str, model: &[u8]) -> ReplayRequestWire {
    fixture_with_package(source, model).0
}

fn fixture_with_package(source: &str, model: &[u8]) -> (ReplayRequestWire, Vec<u8>) {
    let models = fsl_model_intake::package_input([model]).unwrap();
    let operation = OperationName {
        model: Identifier::new("Config").unwrap(),
        object: Identifier::new("ConfigVersion").unwrap(),
        operation: Identifier::new("attemptUpdate").unwrap(),
    };
    let site = call_site(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("test", "unit"),
        CallSiteUnit::new("fixture", "unit.native", source.as_bytes()),
        &models,
        &DependencyInput::default(),
        &RequestClocks::default(),
        &operation,
    )
    .unwrap();
    let wire = ReplayRequestWire {
        certificate: None,
        package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes).unwrap(),
        profile_selections: vec![],
        dependencies: vec![],
        replay_target: RequestTargetWire::frame_operation(site.site.frame_operation.clone()),
        source: ReplaySource::ClaimFree,
        invocation: None,
        observation: None,
        source_invocation: None,
        obligation_identity: site.site.obligation_identity().clone(),
        backend: "fixture".to_owned(),
        state_environment: StateEnvironment::new(vec![]),
        accounting_limits: AccountingLimits::default().0,
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: vec![],
        byte_provision: vec![(
            "test".to_owned(),
            "unit".to_owned(),
            source.as_bytes().to_vec(),
        )],
        documents: vec![model.to_vec()],
    };
    (wire, site.package)
}

#[trace("FR-121-AC-39", "FR-121-AC-46")]
#[test]
fn frame_preparation_retains_genuine_site_models_and_releases_original_wire() {
    let wire = fixture();
    let prepared = prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new())
        .unwrap_or_else(|error| panic!("native preparation: {error:?}"));
    assert!(std::ptr::eq(prepared.request(), &wire));
    assert_eq!(
        prepared.site().obligation_identity(),
        &wire.obligation_identity
    );
    assert_eq!(
        prepared.site().frame_occurrence.node(),
        &prepared.site().frame
    );
    assert_eq!(
        prepared.site().frame_occurrence.origin().role().as_str(),
        "generated"
    );
    assert_eq!(
        prepared.site().frame_operation,
        wire.replay_target.members.frame_operation.clone().unwrap()
    );
    assert!(prepared
        .proved_package()
        .graph()
        .nodes()
        .any(|node| node.node_id().as_ref() == prepared.proved_anchor()));
    assert!(prepared
        .proved_package()
        .graph()
        .nodes()
        .any(|node| node.node_id().as_ref() == prepared.proved_frame()));
    assert!(prepared
        .model_inputs()
        .get("example/config-version")
        .is_some());
    let models = prepared.into_model_inputs();
    // This move is the lifetime control; no clone or repeated intake is needed.
    let original = wire;
    assert_eq!(original.documents[0], MODEL);
    assert!(models.get("example/config-version").is_some());
}

#[trace("FR-121-AC-46")]
#[test]
fn frame_preparation_transfer_has_the_existing_execution_signature() {
    let document_ref = |identity: &str| DocumentRef {
        authority: "state".to_owned(),
        identity: identity.to_owned(),
    };
    let pre = document_ref("replay-pre");
    let post = document_ref("replay-post");
    let invocation = document_ref("replay-invocation");
    let snapshot = |label: &DocumentRef, observation: &str, child_version: i64| {
        serde_json::to_vec(&serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {
                "authority": label.authority,
                "identity": label.identity,
            },
            "observation": observation,
            "model": {"identity": "example/config-version"},
            "populations": [{
                "population": "ix://example/config-version/config_history",
                "complete": true,
                "objects": [
                    {
                        "key": "root",
                        "type": "ix://example/config-version/ConfigVersion",
                        "fields": {
                            "versionNumber": {"integer": "1"},
                            "parent": {"absent": {}},
                        },
                    },
                    {
                        "key": "child",
                        "type": "ix://example/config-version/ConfigVersion",
                        "fields": {
                            "versionNumber": {"integer": child_version.to_string()},
                            "parent": {"present": {"reference": {
                                "population": "ix://example/config-version/config_history",
                                "key": "root",
                            }}},
                        },
                    },
                ],
            }],
        }))
        .expect("the ConfigVersion snapshot serializes")
    };
    let invocation_document = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.invocation/v1",
        "identity": {
            "authority": invocation.authority,
            "identity": invocation.identity,
        },
        "model": {"identity": "example/config-version"},
        "context": "ix://example/config-version/ConfigVersion",
        "operation": "attemptUpdate",
        "self": {
            "population": "ix://example/config-version/config_history",
            "key": "child",
        },
        "pre": {"identity": {
            "authority": pre.authority,
            "identity": pre.identity,
        }},
        "post": {"identity": {
            "authority": post.authority,
            "identity": post.identity,
        }},
        "parameters": {},
        "result": {"boolean": true},
        "created": [],
        "deleted": [],
    }))
    .expect("the ConfigVersion invocation serializes");
    let mut wire = fixture();
    wire.documents.extend([
        invocation_document,
        snapshot(&pre, "pre", 2),
        snapshot(&post, "post", 3),
    ]);
    let witness = Witness::parse("<<<assertion|frame_harness|frame|>>>")
        .expect("the frame witness fixture parses");
    wire.source = ReplaySource::Witness(witness.clone());
    let caller = CallerLimits::default();
    let prepared = prepare_frame_replay_selection(&wire, &caller, &Cancel::new())
        .unwrap_or_else(|error| panic!("producer-shaped preparation: {error:?}"));
    let site = prepared.site();
    let payload = FrameCounterexample {
        anchor: site.anchor.clone(),
        frame: site.frame.clone(),
        occurrence: site.frame_occurrence.clone(),
        invocation,
        change: ClaimedChange::FieldWrite {
            object: fsl_semantics::model::observation::SelectedObject {
                population: fsl_semantics::model::key::PopulationKey::decode(
                    "ix://example/config-version/config_history".to_owned(),
                ),
                key: "item".to_owned(),
            },
            field: "versionNumber".to_owned(),
        },
    };
    let envelope = WitnessEnvelope::reconstruct(
        WitnessPacket {
            obligation_identity: Some(wire.obligation_identity.clone()),
            occurrence_key: Some(payload.occurrence.clone()),
            clause_node: Some(payload.frame.clone()),
            replay_target: wire
                .replay_target
                .members
                .clone()
                .try_into()
                .expect("the fixture selects a frame operation"),
            profile_selections: Some(vec![]),
            run_limits: Some(ScalarLimits {
                integer_bits: u64::MAX,
                decimal_digits: u64::MAX,
                scale_expansion: u64::MAX,
                text_input_bytes: u64::MAX,
                text_scalars: u64::MAX,
                normalized_scalars: u64::MAX,
                unit_edges: u64::MAX,
                value_occurrences: u64::MAX,
                work_units: u64::MAX,
                result_units: u64::MAX,
                projection_bytes: u64::MAX,
            }),
            declared_domains: Some(vec![]),
            backend: Some("fixture".to_owned()),
            trace_position: Some(None),
            source: Some(EnvelopeSource::Witness(witness)),
            family_payload: Some(payload),
        },
        caller.replay,
    )
    .expect("the matching frame envelope reconstructs");
    let models = prepared.into_model_inputs();
    let result = replay_frame(wire, &models, &envelope, caller.replay);
    let result = result
        .unwrap_or_else(|error| panic!("the producer-shaped frame request replays: {error:?}"));
    let ReplayResult::Witness(arm) = result.result() else {
        panic!(
            "the replay settles on the witness arm: {:?}",
            result.result()
        );
    };
    assert_eq!(arm.settlement(), WitnessSettlement::Inconclusive);
    assert!(matches!(
        arm.disagreement(),
        Some(DisagreementCause::Verdicts { proved, replayed })
            if *proved == ReplayResultVerdict::from_category(filament_semantic_value::catalog::Category::Violation)
                && *replayed == ReplayResultVerdict::from_category(filament_semantic_value::catalog::Category::Success)
    ));
    assert!(arm.record().is_none());
    assert!(result.found().is_none());
}

#[trace("FR-121-AC-45")]
#[test]
fn frame_preparation_keeps_raw_accounting_and_does_not_admit_proving_grants() {
    let mut wire = fixture();
    wire.accounting_limits.work_units = u64::MAX;
    wire.stage_limits
        .insert("accounting.work_units".to_owned(), u64::MAX - 1);
    let before = wire.stage_limits.clone();
    let prepared = prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new())
        .unwrap_or_else(|error| {
            panic!("above-grant proving metadata is not preparation work: {error:?}")
        });
    assert_eq!(prepared.request().accounting_limits.work_units, u64::MAX);
    assert_eq!(prepared.request().stage_limits, before);
}

#[trace("FR-121-AC-39", "FR-121-AC-44")]
#[test]
fn frame_preparation_validates_each_native_sentinel_and_full_obligation() {
    for field in 0..3 {
        let mut wire = fixture();
        match field {
            0 => wire.replay_target.arguments = true,
            1 => {
                wire.replay_target.occurrence_key = Some(OccurrenceKey::new(
                    wire.obligation_identity.node().clone(),
                    Origin::new(Role::new("generated"), 0),
                ))
            }
            _ => {
                wire.replay_target.over = Some(ReplayOverBinding {
                    population: fsl_semantics::model::key::PopulationKey::decode(
                        "items".to_owned(),
                    ),
                    key: "x".to_owned(),
                })
            }
        }
        assert!(matches!(
            prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
            Err(FrameReplayPreparationRefusal::Native(_))
        ));
    }
    for field in 0..3 {
        let mut wire = fixture();
        let original = &wire.obligation_identity;
        wire.obligation_identity = match field {
            0 => ObligationIdentity::new(
                original.node().clone(),
                original.model().cloned(),
                original.ordinal() + 1,
            ),
            1 => ObligationIdentity::new(original.node().clone(), None, original.ordinal()),
            _ => ObligationIdentity::new(
                NodeKey::new(
                    "other",
                    vec![filament_exact::PathSegment::Text("function".into())],
                    0,
                )
                .unwrap(),
                original.model().cloned(),
                original.ordinal(),
            ),
        };
        assert!(matches!(
            prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
            Err(FrameReplayPreparationRefusal::Association {
                reason: FrameReplayAssociationReason::Obligation,
                ..
            })
        ));
    }
}

#[trace("FR-121-AC-44")]
#[test]
fn frame_preparation_rejects_wrong_owners_operation_pairs_and_absent_proved_items() {
    let mut wire = fixture();
    wire.replay_target
        .members
        .frame_operation
        .as_mut()
        .unwrap()
        .object = QualifiedName::new(vec![
        Identifier::new("Config").unwrap(),
        Identifier::new("VersionNumber").unwrap(),
    ])
    .unwrap();
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Selection(error)) if matches!(*error, CallSiteRefusal::NotAnOperationOwner { .. }))
    );
    let mut wire = fixture();
    wire.replay_target
        .members
        .frame_operation
        .as_mut()
        .unwrap()
        .operation = Identifier::new("absent").unwrap();
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Selection(error)) if matches!(*error, CallSiteRefusal::UnknownOperation { .. }))
    );

    let mut model: serde_json::Value = serde_json::from_slice(MODEL).unwrap();
    let operations = model["types"][1]["operations"].as_array_mut().unwrap();
    let mut probe = operations[0].clone();
    probe["identity"] = serde_json::json!("ix://example/config-version/ConfigVersion/probe");
    probe["name"] = serde_json::json!("probe");
    operations.push(probe);
    let source =
        format!("{SOURCE}pre ProbeGuard using v on Config::ConfigVersion::probe {{ true }}\n");
    let mut wire = fixture_from(&source, &serde_json::to_vec(&model).unwrap());
    wire.replay_target
        .members
        .frame_operation
        .as_mut()
        .unwrap()
        .operation = Identifier::new("probe").unwrap();
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Association { reason: FrameReplayAssociationReason::Obligation, requested, selected: Some(selected), .. }) if requested != selected)
    );

    let (mut wire, package) = fixture_with_package(SOURCE, MODEL);
    let mut missing: serde_json::Value = serde_json::from_slice(&package).unwrap();
    let nodes = missing["semantic_graph"]["nodes"].as_array_mut().unwrap();
    let frame = nodes
        .iter()
        .position(|node| node["semantic_form"] == "frame")
        .unwrap();
    nodes.remove(frame);
    if let Some(rows) = missing["semantic_graph"]["operand_rows"].as_array_mut() {
        rows.remove(frame);
    }
    wire.package = ReplayPackage::read(
        &serde_json::to_vec(&missing).unwrap(),
        ReplayLimits::default().input_bytes,
    )
    .unwrap();
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::PackageWithIdentity { .. } | ReplayRefusal::Package(_))),
        "a source-derived frame cannot replace its absent original proved item"
    );
}

#[trace("FR-121-AC-39", "FR-121-AC-44")]
#[test]
fn frame_preparation_preserves_declaring_owner_and_ambiguous_selection_refusals() {
    use serde_json::json;
    let mut model: serde_json::Value = serde_json::from_slice(MODEL).unwrap();
    let original = model["types"][1].clone();
    let id = |name: &str| format!("ix://example/config-version/{name}");
    for (name, parents, has_touch) in [
        ("A", vec![], true),
        ("B", vec![], true),
        ("C", vec![id("A"), id("B")], false),
        ("Derived", vec![id("ConfigVersion")], false),
    ] {
        let mut object = original.clone();
        object["identity"] = json!(id(name));
        object["displayName"] = json!(id(name));
        object["fields"] = json!([]);
        object["supertypes"] = json!(parents);
        object["operations"] = if has_touch {
            let mut operation = original["operations"][0].clone();
            operation["identity"] = json!(id(&format!("{name}/touch")));
            operation["name"] = json!("touch");
            operation["params"] = json!([]);
            operation["frame"] = json!({"modifies":[],"creates":[],"deletes":[]});
            json!([operation])
        } else {
            json!([])
        };
        model["types"].as_array_mut().unwrap().push(object);
    }
    let source = format!("{SOURCE}post TouchA using v on Config::A::touch {{ true }}\npost TouchB using v on Config::B::touch {{ true }}\n");
    let mut wire = fixture_from(&source, &serde_json::to_vec(&model).unwrap());
    let selected =
        prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()).unwrap();
    assert_eq!(
        selected.site().frame_operation.object.segments()[1].as_str(),
        "ConfigVersion"
    );
    drop(selected);
    wire.replay_target
        .members
        .frame_operation
        .as_mut()
        .unwrap()
        .object = QualifiedName::new(vec![
        Identifier::new("Config").unwrap(),
        Identifier::new("Derived").unwrap(),
    ])
    .unwrap();
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Association { reason: FrameReplayAssociationReason::Operation, selected_operation: Some(selected), .. }) if selected.object.segments()[1].as_str() == "ConfigVersion")
    );
    let operation = wire.replay_target.members.frame_operation.as_mut().unwrap();
    operation.object = QualifiedName::new(vec![
        Identifier::new("Config").unwrap(),
        Identifier::new("C").unwrap(),
    ])
    .unwrap();
    operation.operation = Identifier::new("touch").unwrap();
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Selection(error)) if matches!(*error, CallSiteRefusal::AmbiguousOperation { .. }))
    );
}

#[trace("FR-071-AC-35", "FR-121-AC-40")]
#[test]
fn frame_preparation_admits_original_document_bytes_before_parsing() {
    let mut wire = fixture();
    wire.documents.push(b"unread malformed document".to_vec());
    let mut caller = CallerLimits::default();
    caller.replay.input_bytes = 0;
    let measured = match prepare_frame_replay_selection(&wire, &caller, &Cancel::new()) {
        Err(FrameReplayPreparationRefusal::Native(error)) => match *error {
            ReplayRefusal::Request(ReplayRequestRefusal::BoundExceeded(bound)) => {
                bound.actual as u64
            }
            other => panic!("original byte refusal required: {other:?}"),
        },
        _ => panic!("byte admission required"),
    };
    caller.replay.input_bytes = measured - 1;
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &caller, &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::Request(ReplayRequestRefusal::BoundExceeded(_))))
    );
    caller.replay.input_bytes = measured;
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &caller, &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::DomainPackages(_)))
    );
}

#[trace("FR-121-AC-41")]
#[test]
fn frame_preparation_duplicates_and_unselected_semantics_remain_distinct() {
    let mut wire = fixture();
    wire.documents
        .push(br#"{"package":{"identity":"unselected invalid identity"},"types":false}"#.to_vec());
    assert!(
        prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()).is_ok()
    );
    let mut selected_invalid = fixture();
    let mut invalid: serde_json::Value = serde_json::from_slice(MODEL).unwrap();
    invalid["types"] = serde_json::json!(false);
    selected_invalid.documents[0] = serde_json::to_vec(&invalid).unwrap();
    assert!(
        matches!(prepare_frame_replay_selection(&selected_invalid, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::Recompile { .. } | ReplayRefusal::RecompileWithProtocolResults { .. })),
        "the same schema defect is admitted only when the native selected model reader runs"
    );
    wire.documents.push(MODEL.to_vec());
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::DomainPackages(_)))
    );
    let mut wire = fixture();
    wire.byte_provision.push(wire.byte_provision[0].clone());
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::Request(ReplayRequestRefusal::IdentityContentConflict)))
    );
    let state = br#"{"format":"filament.state.snapshot/v1","identity":{"authority":"state","identity":"current"}}"#.to_vec();
    let mut wire = fixture();
    wire.documents.push(state.clone());
    assert!(
        prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()).is_ok(),
        "Codegen carries model state documents in documents without requiring byte_provision to name them"
    );
    wire.byte_provision
        .push(("state".into(), "current".into(), state.clone()));
    assert!(
        prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()).is_ok(),
        "an explicitly provisioned state document with the same label and bytes is admitted"
    );
    wire.byte_provision.last_mut().unwrap().2.push(b' ');
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::Request(ReplayRequestRefusal::IdentityContentConflict))),
        "the same state label with different bytes refuses"
    );
    wire.byte_provision.pop();
    wire.byte_provision
        .push(("other".into(), "label".into(), state.clone()));
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::Request(ReplayRequestRefusal::IdentityContentConflict))),
        "identical state bytes under a different label refuse"
    );
    wire.byte_provision.pop();
    wire.byte_provision
        .push(("state".into(), "current".into(), state.clone()));
    assert!(
        prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()).is_ok(),
        "a two-label state channel is not a package.identity model channel"
    );
    wire.documents.push(state.clone());
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::Request(ReplayRequestRefusal::IdentityContentConflict)))
    );
    wire.documents.pop();
    wire.byte_provision.last_mut().unwrap().0 = "different".into();
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::Request(ReplayRequestRefusal::IdentityContentConflict))),
        "a state document cannot be relabelled through its outer provision key"
    );
}

#[test]
#[trace("FR-121-AC-41")]
fn frame_preparation_state_formats_cannot_divert_model_admission() {
    // Incidental state-shaped identity does not make a neutral package state.
    let mixed = br#"{"package":{"identity":"example/config-version"},"identity":{"authority":"extra","identity":"alias"}}"#.to_vec();
    let mut wire = fixture();
    wire.documents.push(mixed.clone());
    wire.byte_provision
        .push(("extra".into(), "alias".into(), mixed));
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::DomainPackages(_)))
    );

    // Conversely, a supported state format must carry its own valid identity;
    // an incidental package cannot turn malformed state into a lazy model.
    for identity in [
        serde_json::Value::Null,
        serde_json::json!({"authority":"state"}),
    ] {
        let mut wire = fixture();
        wire.documents.push(
            serde_json::to_vec(&serde_json::json!({
                "format":"filament.state.snapshot/v1", "identity":identity,
                "package":{"identity":"unselected"}
            }))
            .unwrap(),
        );
        assert!(
            matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
            Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error, ReplayRefusal::Request(ReplayRequestRefusal::IdentityContentConflict)))
        );
    }
    for format in ["filament.state.snapshot/v1", "filament.state.invocation/v1"] {
        let mut wire = fixture();
        let state = serde_json::to_vec(&serde_json::json!({
            "format":format, "identity":{"authority":"state","identity":"current"},
            "package":{"identity":"example/config-version"}
        }))
        .unwrap();
        wire.documents.push(state.clone());
        wire.byte_provision
            .push(("state".into(), "current".into(), state));
        assert!(
            prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()).is_ok()
        );
    }
    let mut wire = fixture();
    wire.documents.push(br#"{"package":{"identity":"unselected"},"identity":{"authority":"extra","identity":"alias"}}"#.to_vec());
    assert!(
        prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()).is_ok()
    );
}

#[trace("FR-121-AC-43")]
#[test]
fn frame_preparation_same_token_cancels_during_measurement_and_native_work() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};
    for trip in [0, 10, 100, 200] {
        let holder = Arc::new(Mutex::new(None::<Cancel>));
        let held = Arc::clone(&holder);
        let polls = Arc::new(AtomicUsize::new(0));
        let count = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if count.fetch_add(1, Ordering::SeqCst) == trip {
                held.lock()
                    .unwrap()
                    .as_ref()
                    .unwrap()
                    .cancel(CancelCause::Deadline);
            }
        });
        *holder.lock().unwrap() = Some(cancel.clone());
        let wire = fixture();
        let result = prepare_frame_replay_selection(&wire, &CallerLimits::default(), &cancel);
        holder.lock().unwrap().take();
        assert!(
            matches!(
                result,
                Err(FrameReplayPreparationRefusal::Cancelled(
                    CancelCause::Deadline
                ))
            ),
            "trip {trip}, polls {}",
            polls.load(Ordering::SeqCst)
        );
    }
}

#[trace("FR-121-AC-42")]
#[test]
fn frame_preparation_native_read_storage_exact_and_one_short_use_actual_charges() {
    use filament_contract_model::{
        with_native_budget_observer, NativeBudgetEvent, NativeBudgetResource,
    };
    use std::cell::Cell;
    thread_local! { static PEAK: Cell<u64> = const { Cell::new(0) }; }
    fn observe(event: NativeBudgetEvent) {
        if event.resource == NativeBudgetResource::ReadStorage && event.admitted {
            let reached = event
                .consumed_before
                .saturating_add(u64::try_from(event.amount).unwrap());
            PEAK.with(|peak| peak.set(peak.get().max(reached)));
        }
    }
    let wire = fixture();
    with_native_budget_observer(observe, || {
        assert!(
            prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()).is_ok()
        );
    });
    let actual = PEAK.with(Cell::get);
    assert!(
        actual > 0,
        "the original proved read must charge native heap bytes"
    );
    let mut caller = CallerLimits::default();
    caller.spine.imports.read_storage_bytes = actual;
    assert!(prepare_frame_replay_selection(&wire, &caller, &Cancel::new()).is_ok());
    caller.spine.imports.read_storage_bytes = actual - 1;
    match prepare_frame_replay_selection(&wire, &caller, &Cancel::new()) {
        Err(FrameReplayPreparationRefusal::Native(refusal)) => {
            let limit = match *refusal {
                ReplayRefusal::PackageWithIdentity { refusal, .. }
                | ReplayRefusal::Package(refusal) => refusal
                    .limit()
                    .expect("original native read-storage limit payload"),
                other => panic!("original proved-package read refusal required: {other:?}"),
            };
            assert_eq!(limit.setting(), fsl_foundation::Setting::I2ReadStorageBytes);
            assert_eq!(limit.configured_bound(), actual - 1);
        }
        _ => panic!("the exact native reader's one-short bound must refuse"),
    }
}

#[trace("FR-121-AC-42")]
#[test]
fn frame_preparation_native_source_check_emit_and_package_read_boundaries() {
    let wire = fixture();
    let models = fsl_model_intake::package_input([MODEL]).unwrap();
    let dependencies = DependencyInput::default();
    let emitted = compile_package(CompileRequest::new(
        CompileUnit {
            source: SourceIdentity::new("test", "unit"),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: SOURCE.as_bytes(),
        },
        &models,
        &dependencies,
        StageLimits::default(),
        ReplayLimits::default(),
    ))
    .unwrap();
    // Stage provenance counts all S3 meter polls, including assembly. The
    // checker's own work ceiling is a distinct native counter. Locate its
    // boundary through that counter's actual typed denials, not poll counts.
    let accepted = |bound: u64| {
        let operand = format!("s3.work_units={bound}");
        let caller = CallerLimits::from_operands([operand.as_str()]).unwrap();
        match prepare_frame_replay_selection(&wire, &caller, &Cancel::new()) {
            Ok(_) => true,
            Err(FrameReplayPreparationRefusal::Native(refusal)) => {
                assert_eq!(
                    refusal.code(),
                    Code::StageLimitExceeded,
                    "native checker denial required: {refusal:?}"
                );
                false
            }
            Err(other) => panic!("native checker counter must own its denial: {other:?}"),
        }
    };
    let mut denied = 0;
    assert!(!accepted(denied), "zero caller checker work must be denied");
    let mut check_work = CallerLimits::default().spine.checking.work_budget();
    assert!(accepted(check_work));
    while check_work - denied > 1 {
        let middle = denied + (check_work - denied) / 2;
        if accepted(middle) {
            check_work = middle;
        } else {
            denied = middle;
        }
    }
    let native_bytes = emitted.package().bytes().len() as u64;
    for (setting, exact) in [
        ("s1.input_bytes", SOURCE.len() as u64),
        ("s3.work_units", check_work),
        ("emit.output_bytes", native_bytes),
        ("i2.input_bytes", native_bytes),
    ] {
        assert!(exact > 0);
        let operand = format!("{setting}={exact}");
        let caller = CallerLimits::from_operands([operand.as_str()]).unwrap();
        prepare_frame_replay_selection(&wire, &caller, &Cancel::new())
            .unwrap_or_else(|error| panic!("exact {setting}={exact}: {error:?}"));
        let operand = format!("{setting}={}", exact - 1);
        let caller = CallerLimits::from_operands([operand.as_str()]).unwrap();
        match prepare_frame_replay_selection(&wire, &caller, &Cancel::new()) {
            Err(FrameReplayPreparationRefusal::Native(refusal)) => assert_eq!(
                refusal.code(),
                Code::StageLimitExceeded,
                "{setting}: {refusal:?}"
            ),
            _ => panic!("one-short {setting} must retain a native stage refusal"),
        }
    }
}

fn clocked_fixture(program_clock: &str, dependency_clock: &str) -> (ReplayRequestWire, Vec<u8>) {
    use filament_contract_model::ClockConfiguration;
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        profile u = \"filament.value.complete/v1\";\n\
        profile w = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
        import \"test/clocklib\" as L;\n\
        model Config = \"example/config-version\";\n\
        record Reading { level: Int[0, 9]; }\n\
        function own using u(): Boolean pure { true }\n\
        pre Guard using v on Config::ConfigVersion::attemptUpdate { true }\n\
        temporal UnitLate using w over (r: Reading) clock \"unit-ms\" on origin { eventually[0,5] holds(r.level > 0) }\n";
    let source = source.replace("unit-ms", program_clock);
    let library = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        profile w = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
        record Reading { level: Int[0, 9]; }\n\
        function flag using v(): Boolean pure { true }\n\
        temporal LibraryLate using w over (r: Reading) clock \"library-s\" on origin { eventually[0,5] holds(r.level > 0) }\n";
    let library = library.replace("library-s", dependency_clock);
    let dependencies = DependencyInput::new([SuppliedLibrary {
        identity: "test/clocklib".to_owned(),
        source: SourceIdentity::new("test", "clocklib"),
        path: "clocklib.native".to_owned(),
        bytes: library.as_bytes().to_vec(),
    }])
    .unwrap();
    let clock = |unit: &str| ClockConfiguration::TimestampedEvent {
        timestamp_unit: unit.into(),
    };
    let clocks = RequestClocks::for_replay(
        ("test".to_owned(), "unit".to_owned()),
        BTreeMap::from([(program_clock.to_owned(), clock("ms"))]),
        BTreeMap::from([(dependency_clock.to_owned(), clock("s"))]),
    )
    .unwrap();
    let models = fsl_model_intake::package_input([MODEL]).unwrap();
    let site = call_site(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("test", "unit"),
        CallSiteUnit::new("fixture", "unit.native", source.as_bytes()),
        &models,
        &dependencies,
        &clocks,
        &OperationName {
            model: Identifier::new("Config").unwrap(),
            object: Identifier::new("ConfigVersion").unwrap(),
            operation: Identifier::new("attemptUpdate").unwrap(),
        },
    )
    .unwrap();
    let mut wire = fixture();
    wire.package = ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes).unwrap();
    wire.obligation_identity = site.site.obligation_identity().clone();
    wire.replay_target = RequestTargetWire::frame_operation(site.site.frame_operation.clone());
    wire.dependencies = vec![DependencyEntryWire {
        identity: "test/clocklib".to_owned(),
        sources: vec![("test".to_owned(), "clocklib".to_owned())],
        refinement_internals: None,
    }];
    wire.byte_provision = vec![
        (
            "test".to_owned(),
            "unit".to_owned(),
            source.as_bytes().to_vec(),
        ),
        (
            "test".to_owned(),
            "clocklib".to_owned(),
            library.as_bytes().to_vec(),
        ),
    ];
    (wire, site.package)
}

#[trace("FR-121-AC-42")]
#[test]
fn frame_preparation_keeps_program_and_dependency_clock_namespaces() {
    let (mut wire, package) = clocked_fixture("unit-ms", "library-s");
    let prepared = prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new())
        .unwrap_or_else(|error| {
            panic!("recorded distinct clock namespaces must prepare: {error:?}")
        });
    assert!(prepared.request().package == wire.package);
    assert_eq!(
        prepared.site().obligation_identity(),
        &wire.obligation_identity
    );
    drop(prepared);
    let (conflicting, _) = clocked_fixture("shared", "shared");
    assert!(
        matches!(prepare_frame_replay_selection(&conflicting, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(&*error,
            ReplayRefusal::PackageWithIdentity { refusal: ReplayPackageAdmissionRefusal::Refused { refusal, .. }, .. }
                if refusal.cause == Some(filament_contract_model::CheckedPackageRefusalCause::ConflictingDefinition))),
        "the original strict reader rejects conflicting configurations under one clock name"
    );
    let mut missing: serde_json::Value = serde_json::from_slice(&package).unwrap();
    missing["lock"]
        .as_object_mut()
        .unwrap()
        .remove("dependency_clock_selections");
    wire.package = ReplayPackage::read(
        &serde_json::to_vec(&missing).unwrap(),
        ReplayLimits::default().input_bytes,
    )
    .unwrap();
    assert!(
        matches!(
            prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
            Err(FrameReplayPreparationRefusal::Native(_))
        ),
        "a program row must not replace its missing dependency clock row"
    );

    wire.package = ReplayPackage::read(&package, ReplayLimits::default().input_bytes).unwrap();
    wire.dependencies[0].refinement_internals =
        Some(vec![filament_contract_model::CheckedRefinementInternal {
            refinement: "Absent".into(),
            internal: vec![],
        }]);
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error,
            ReplayRefusal::RefinementInternals { ref pointer, .. } if pointer.starts_with("/dependencies/0/refinement_internals"))),
        "the dependency's original native refinement-list refusal must not disappear"
    );

    wire.dependencies[0].refinement_internals = None;
    let mut wrong_mode: serde_json::Value = serde_json::from_slice(&package).unwrap();
    let function = wrong_mode["semantic_graph"]["nodes"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["semantic_form"] == "pure_function")
        .expect("the temporal/state package emits functions");
    function["check_mode"] = serde_json::json!("invalid-mode");
    wire.package = ReplayPackage::read(
        &serde_json::to_vec(&wrong_mode).unwrap(),
        ReplayLimits::default().input_bytes,
    )
    .unwrap();
    assert!(
        matches!(prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()),
        Err(FrameReplayPreparationRefusal::Native(error)) if matches!(*error,
            ReplayRefusal::Request(ReplayRequestRefusal::PackageMember { cause: PackageMemberCause::CheckModeMismatch, .. }))),
        "original recorded function modes must still be checked"
    );
}
