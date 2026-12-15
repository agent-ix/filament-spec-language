// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-only public preparation; no expected value or backend dispatch.
use fsl_package_base::ObligationIdentity;
use fsl_replay::*;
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
    ReplayRequestWire {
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
    }
}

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

#[test]
fn frame_preparation_transfer_has_the_existing_execution_signature() {
    fn route(
        wire: ReplayRequestWire,
        caller: &CallerLimits,
        envelope: &WitnessEnvelope<FrameCounterexample>,
    ) -> Result<FrameReplayResult, FrameReplayPreparationRefusal> {
        let prepared = prepare_frame_replay_selection(&wire, caller, &Cancel::new())?;
        let models = prepared.into_model_inputs();
        replay_frame(wire, &models, envelope, caller.replay).map_err(Into::into)
    }
    // Type-check the real consuming route; this interface control dispatches
    // no frame and does not manufacture a counterexample.
    let _route = route;
}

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

#[test]
fn frame_preparation_duplicates_and_unselected_semantics_remain_distinct() {
    let mut wire = fixture();
    wire.documents
        .push(br#"{"package":{"identity":"unselected invalid identity"},"types":false}"#.to_vec());
    assert!(
        prepare_frame_replay_selection(&wire, &CallerLimits::default(), &Cancel::new()).is_ok()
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
}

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
