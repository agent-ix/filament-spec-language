// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "shared replay fixture APIs are consumed by separate integration binaries"
)]
//! Shared model replay helpers used by integration test targets.

#[path = "model_settle_support/search.rs"]
pub(crate) mod search;

use crate::counter::CounterStarts as _;
use crate::shared_world::ModelDocuments;
use std::borrow::Borrow;

use crate::counter::{
    document, package_with_mode, subject, unit_text, universe, Letters, UNLIMITED,
};
use filament_exact::{Cancel, NodeKey};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::simulation::model::ExpansionLimits;
use fsl_package::{BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits};
use fsl_replay::{
    CertificateRequest, EnvelopeSource, FamilyPayload, ModelCheckItem, ModelCheckLimits,
    ModelCheckOutcome, ModelTraceReplayResult, ModelTraceSubject, QualifiedName, ReplayLimits,
    ReplayRefusal, ReplayRequestWire, ReplaySource, StateEnvironment, TemporalCounterexample,
    Witness, WitnessEnvelope, WitnessPacket,
};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_identifier, fixture_key, fixture_origin, fixture_storage,
    FixtureCheckedCopy,
};

/// Typed allocator boundary failure, without forcing host OOM or mocking a run.
pub(crate) fn allocation_refusal(requested: usize) -> ReplayRefusal {
    use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
    ReplayRefusal::Admission(AdmissionFailure::Incomplete(Box::new(AdmissionRecord {
        catalog: fsl_foundation::diagnostic::ALLOCATION_FAILED,
        fields: std::collections::BTreeMap::from([("requested", requested.to_string())]).into(),
        path: Vec::new(),
        kernel: None,
    })))
}

pub(crate) fn assert_allocation_outcome(
    records: &mut [fsl_replay::TerminalRecord],
    requested: usize,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) {
    let document = fsl_analyze::analyze::analyze_document(
        records,
        &[],
        &crate::route::TestRoot::new().exec(),
        output_admission,
    )
    .unwrap();
    assert_eq!(document.category().exit_code(), 22);
    assert_eq!(
        records[0].diagnostic(),
        Some(fsl_foundation::diagnostic::ALLOCATION_FAILED)
    );
    assert_eq!(
        records[0].diagnostic_detail(),
        Some(&serde_json::Map::from_iter([(
            "requested".to_owned(),
            serde_json::json!(requested.to_string())
        )]))
    );
    let document: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
    )
    .unwrap();
    assert_eq!(
        document["items"][0]["diagnostic"]["cause"],
        "allocation-failed"
    );
    assert_eq!(
        document["items"][0]["diagnostic"]["detail"],
        serde_json::json!({"requested": requested.to_string()})
    );
}

fn witness_source() -> ReplaySource {
    ReplaySource::Witness(
        Witness::parse("<<<assertion|model_check|deadlock|>>>").expect("a transcript"),
    )
}

fn envelope_witness_source() -> EnvelopeSource {
    EnvelopeSource::Witness(
        Witness::parse("<<<assertion|model_check|deadlock|>>>").expect("a transcript"),
    )
}

/// The letters of a replay that reads no atom: the deadlock-freedom item has
/// none.
pub(crate) const NO_ATOMS: Letters = Letters { atom: |_| None };

/// Execute one fixture item's current data request with its original controls.
pub(crate) fn replay_model_item(
    item: fsl_analyze::analyze::ModelItem<'_>,
    payload: &TemporalCounterexample,
    cancel: &Cancel,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let root = crate::route::TestRoot::with_limits(item.value, cancel);
    let replay = item.replay.expect("the replay fixture opts into checking")?;
    replay.model(
        fsl_replay::ModelTraceReplaySelection {
            selected: item
                .certificate
                .as_ref()
                .expect("the replay fixture retains its certificate"),
            identity: item.request.limits.identity,
            clocks: &item.clocks,
            reading: None,
        },
        payload,
        item.stutter_closure,
        owner,
        &mut root.exec(),
    )
}

/// One real emitted artifact and the authenticated rows of its handoff.
pub(crate) struct Handoff {
    pub(crate) bytes: Vec<u8>,
    admitted: fsl_package::CheckedPackageV2,
    identities: fsl_package::ReadIdentityRows,
    equality: fsl_package::ReadEqualityRows,
    identity_bytes: Vec<u8>,
    equality_bytes: Vec<u8>,
    definition_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
}

pub(crate) fn handoff_package(
    package: &CheckedPackage,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> Handoff {
    let emission = fsl_package::emit(
        package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("emits");
    let bytes = emission.package().bytes().to_vec();
    let admitted = fsl_package::admit_checked_package(&bytes, packages, V2ReadLimits::fixture())
        .expect("the strict reader admits the bytes");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
    let identities =
        fsl_package::identity_rows(&emission, &admitted, witness_bounds, &witness_storage)
            .expect("the identity rows");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, witness_bounds, &witness_storage)
            .expect("the equality rows");
    Handoff {
        identity_bytes: identities
            .to_bytes(&admitted, witness_bounds, &witness_storage)
            .expect("identities.json"),
        equality_bytes: equality
            .to_bytes(&admitted, witness_bounds, &witness_storage)
            .expect("equality.json"),
        bytes,
        admitted,
        identities,
        equality,
        definition_catalog: fsl_semantics::library::bundle::DefinitionCatalog::default(),
    }
}

impl Handoff {
    pub(crate) fn bare(&self) -> BarePackage<'_> {
        BarePackage::new(&self.admitted)
            .with_canonical_bytes(&self.bytes)
            .with_supply(
                BareSupply {
                    identities: &self.identities,
                    equality: Some(&self.equality),
                },
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("the supply joins")
    }

    pub(crate) fn supply(&self) -> fsl_replay::HandoffSupply<'_> {
        fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: &self.identity_bytes,
            equality: Some(&self.equality_bytes),
            definition_catalog: &self.definition_catalog,
        }
    }
}

/// A compiled Counter unit with its documents, initial snapshots and the
/// engine's deadlock-freedom outcome over universe `{c}`.
pub(crate) struct Case {
    pub(crate) unit: Vec<u8>,
    pub(crate) documents: ModelDocuments,
    pub(crate) initial: Vec<fsl_semantics::model::observation::DocumentRef>,
    pub(crate) checked: CheckedPackage,
    pub(crate) outcome: ModelCheckOutcome,
}

impl Case {
    /// The deadlock-freedom item `analyze` runs (FR-281): the run, its
    /// closure checker's request, and the
    /// counterexample replay of [`replay`] over this case's source.
    pub(crate) fn model_item(&self) -> fsl_analyze::analyze::ModelItem<'_> {
        fsl_analyze::analyze::ModelItem {
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            request: ModelCheckRequest {
                native_execution_limits: Default::default(),
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: subject(&self.checked, &self.documents, self.initial.clone(), &["c"]),
                item: ModelCheckItem::DeadlockFreedom,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            stutter_closure: false,
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            certificate: Some(self.request()),
            engines: Default::default(),
            replay: Some(Ok(self.replay_data())),
            value: UNLIMITED,
        }
    }

    /// Original source transport; settlement supplies the actual native payload.
    pub(crate) fn replay_data(&self) -> fsl_replay::TraceReplayData<'static> {
        let (node, occurrence) = deadlock_freedom_clause();
        let source = self.checked.checker_record().source();
        fsl_replay::TraceReplayData {
            route: fsl_replay::TraceReplayRoute::Source {
                bytes: vec![(
                    source.authority().to_owned(),
                    source.identity().to_owned(),
                    self.unit.clone(),
                )],
                dependencies: Vec::new(),
                emission_selections: fsl_replay::spine::request_model_selections(&self.checked),
            },
            packet: WitnessPacket {
                obligation_identity: Some(fsl_package::ObligationIdentity::new(
                    node.clone(),
                    Some(fsl_package::ModelIdentity::new(node.package().to_owned())),
                    u32::try_from(occurrence.origin().ordinal()).expect("fixture ordinal"),
                )),
                occurrence_key: Some(occurrence),
                clause_node: Some(node),
                replay_target: Default::default(),
                profile_selections: Some(Vec::new()),
                run_limits: Some(UNLIMITED),
                declared_domains: Some(Vec::new()),
                backend: Some("fsl-en-1".to_owned()),
                trace_position: Some(None),
                source: Some(EnvelopeSource::ModelTrace),
                family_payload: Some(fsl_replay::NoPayload),
            },
            target: fsl_replay::RequestTargetWire::default(),
            limits: ReplayLimits::default(),
            stage_limits: std::collections::BTreeMap::new(),
            invocation: None,
            observation: None,
            excluded_documents: Vec::new(),
            terminals: None,
        }
    }

    /// The case's checked package.
    pub(crate) fn checked(&self) -> &CheckedPackage {
        &self.checked
    }

    /// The case's model subject, as a run reads it.
    pub(crate) fn subject(&self) -> fsl_eval::model_subject::ModelSubject<'_> {
        subject(&self.checked, &self.documents, self.initial.clone(), &["c"])
    }

    /// The deadlock-freedom item's certificate request over the case's
    /// subject.
    pub(crate) fn request(&self) -> CertificateRequest<'_> {
        CertificateRequest {
            temporal_clock_selections: &[],
            subject: fsl_analyze::analyze::checked_model_subject(
                &self.subject(),
                &crate::route::TestRoot::new().exec(),
            )
            .expect("the subject proof bounds fit")
            .expect("the subject names its package"),
            package_provision: fsl_package::provide_package(
                self.checked(),
                &[],
                fsl_package::EmitLimits::fixture(),
                &filament_exact::Cancel::new(),
            )
            .map(Some),
            item: fsl_replay::CheckItem::DeadlockFreedom,
            smt_encoding: fsl_replay::SmtEncodingLimits::default(),
        }
    }
}

pub(crate) fn case(body: &str, values: &[i64]) -> Case {
    case_in_mode(body, values, CheckMode::Linked)
}

/// [`case`] over a body whose `functions` (unit-level declarations) are checked
/// in `CheckMode::Kernel`, so a function whose divisor may be zero is checked
/// by the Kernel (FR-495-AC-3).
pub(crate) fn kernel_case(body: &str, functions: &str, values: &[i64]) -> Case {
    case_in_mode(&format!("{body}{functions}"), values, CheckMode::Kernel)
}

fn case_in_mode(body: &str, values: &[i64], mode: CheckMode) -> Case {
    let document = document(false);
    let unit = unit_text(body).into_bytes();
    let checked = package_with_mode(&document, body, mode);
    let mut documents = ModelDocuments::new(document);
    let initial: Vec<_> = values
        .iter()
        .enumerate()
        .map(|(index, value)| documents.start(&format!("s{index}-{value}"), &[("c", *value)]))
        .collect();
    let outcome = check_model(
        ModelCheckRequest {
            native_execution_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: subject(&checked, &documents, initial.clone(), &["c"]),
            item: ModelCheckItem::DeadlockFreedom,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut crate::route::TestRoot::with_limits(UNLIMITED, &Cancel::new()).exec(),
    )
    .expect("checked");
    Case {
        unit,
        documents,
        initial,
        checked,
        outcome,
    }
}

pub(crate) fn trace_subject(case: &Case) -> ModelTraceSubject {
    ModelTraceSubject {
        timed: None,
        initial: case.initial.clone(),
        universes: universe(&["c"]),
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        stutter_closure: false,
    }
}

pub(crate) fn replay<P>(
    case: &Case,
    payload: P,
    cancel: &filament_exact::Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal>
where
    P: FamilyPayload + Borrow<TemporalCounterexample>,
{
    let (node, occurrence) = deadlock_freedom_clause();
    let envelope = envelope_at(payload, node, occurrence);
    let wire = request(
        &case.checked,
        &[],
        &case.documents.document,
        case.documents.snapshot_bytes(),
        &case.unit,
    );
    crate::model_intake_support::replay_model_trace(
        wire,
        &trace_subject(case),
        &envelope,
        None,
        ReplayLimits::default(),
        cancel,
    )
}

pub(crate) fn counterexample(case: &Case) -> TemporalCounterexample {
    match &case.outcome {
        ModelCheckOutcome::Violated { counterexample, .. } => {
            counterexample.as_ref().fixture_copy()
        }
        other => panic!("expected a violation, got {other:?}"),
    }
}

fn selected() -> QualifiedName {
    QualifiedName::new(vec![fixture_identifier("Noop")]).expect("a name")
}

/// The fixture's existing external Noop transport, without executing replay.
pub(crate) fn source_trace_data(
    checked: &CheckedPackage,
    unit: &[u8],
    node: NodeKey,
    occurrence: OccurrenceKey,
    selections: &[fsl_package::TemporalClockSelection],
) -> fsl_replay::TraceReplayData<'static> {
    let source = checked.checker_record().source();
    fsl_replay::TraceReplayData {
        route: fsl_replay::TraceReplayRoute::Source {
            bytes: vec![(
                source.authority().to_owned(),
                source.identity().to_owned(),
                unit.to_vec(),
            )],
            dependencies: Vec::new(),
            emission_selections: Ok(selections.to_vec()),
        },
        packet: envelope_at(fsl_replay::NoPayload, node, occurrence)
            .to_packet(fixture_bounds(), fixture_storage())
            .expect("the existing fixture target is external"),
        target: fsl_replay::RequestTargetWire::function(
            selected(),
            OccurrenceKey::new(
                crate::fixture_ids::node_key([7]),
                fixture_origin("declaration", 0),
            ),
        ),
        limits: ReplayLimits::default(),
        stage_limits: Default::default(),
        invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "ix://test/observation/model-settle-support".to_owned(),
        }),
        excluded_documents: Vec::new(),
        terminals: None,
    }
}

/// [`request`] for a model-graph source, which has no function target: it
/// clears every function-only member.
pub(crate) fn model_graph_request<'a>(
    checked: &CheckedPackage,
    document: &[u8],
    snapshots: impl Iterator<
        Item = (
            &'a fsl_semantics::model::observation::DocumentRef,
            &'a Vec<u8>,
        ),
    >,
    unit: &[u8],
) -> ReplayRequestWire {
    let mut wire = request(checked, &[], document, snapshots, unit);
    wire.replay_target = fsl_replay::RequestTargetWire::default();
    wire.invocation = None;
    wire.source_invocation = None;
    wire.observation = None;
    wire
}

/// FR-098's request retaining the original checked package's emission,
/// with its source, domain package and snapshots in the byte provision.
pub(crate) fn request<'a>(
    checked: &CheckedPackage,
    temporal_clock_selections: &[fsl_package::TemporalClockSelection],
    document: &[u8],
    snapshots: impl Iterator<
        Item = (
            &'a fsl_semantics::model::observation::DocumentRef,
            &'a Vec<u8>,
        ),
    >,
    unit: &[u8],
) -> ReplayRequestWire {
    let source = checked.checker_record().source();
    let byte_provision = vec![(
        source.authority().to_owned(),
        source.identity().to_owned(),
        unit.to_vec(),
    )];
    let mut documents = vec![document.to_vec()];
    for (_, bytes) in snapshots {
        documents.push(bytes.clone());
    }
    let emission = fsl_package::emit(
        checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(temporal_clock_selections),
            ..fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
        }
        .through_original_operation(),
    )
    .expect("the original checked replay package emits");
    ReplayRequestWire {
        certificate: None,
        package: fsl_replay::ReplayPackage::read(
            emission.package().bytes(),
            ReplayLimits::default().input_bytes,
        )
        .expect("the emitted package is bounded JSON"),
        profile_selections: Vec::new(),
        dependencies: Vec::new(),
        replay_target: fsl_replay::RequestTargetWire::function(
            selected(),
            OccurrenceKey::new(
                crate::fixture_ids::node_key([7]),
                fixture_origin("declaration", 0),
            ),
        ),
        source: std::sync::Arc::new(witness_source()),
        invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "ix://test/observation/model-settle-support".to_owned(),
        }),
        source_invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        obligation_identity: crate::fixture_ids::obligation_identity(),
        backend: "fsl-en-1".to_owned(),
        state_environment: StateEnvironment::new(Vec::new()),
        value_limits: UNLIMITED,
        stage_limits: std::collections::BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision,
        documents,
    }
}

/// The identity of a package-level freedom item over a model subject: the
/// selected model's `model_root` node of the domain package `identity`, with
/// the `generated` occurrence 0.
pub(crate) fn model_anchor(identity: &str) -> (NodeKey, OccurrenceKey) {
    let node = fixture_key(
        identity,
        vec![
            filament_exact::PathSegment::Text("model".to_owned()),
            filament_exact::PathSegment::Text("model_root".to_owned()),
        ],
        0,
    );
    let occurrence = OccurrenceKey::new(node.clone(), fixture_origin("generated", 0));
    (node, occurrence)
}

/// The identity of a package-level freedom item over the protocol `protocol`
/// of `package`: its `protocol_clause` node with the `declaration`
/// occurrence 0.
pub(crate) fn protocol_anchor(
    package: &CheckedPackage,
    protocol: &str,
) -> (NodeKey, OccurrenceKey) {
    // A package that selects no protocol profile has no clause node: the
    // fixture node is then unknown to the replay, which refuses it.
    let node = package
        .checked()
        .protocol_node_keys(protocol)
        .and_then(|keys| keys.clause().cloned())
        .unwrap_or_else(|| crate::fixture_ids::node_key("protocol-clause"));
    let occurrence = OccurrenceKey::new(node.clone(), fixture_origin("declaration", 0));
    (node, occurrence)
}

/// The identity of the derived deadlock-freedom item over the counter unit's
/// model.
pub(crate) fn deadlock_freedom_clause() -> (NodeKey, OccurrenceKey) {
    model_anchor(crate::counter::PACKAGE)
}

/// The envelope carrying `payload`, naming the
/// item by `node` and `occurrence`.
pub(crate) fn envelope_at<P: FamilyPayload>(
    payload: P,
    node: NodeKey,
    occurrence: OccurrenceKey,
) -> WitnessEnvelope<P> {
    WitnessEnvelope::reconstruct(
        WitnessPacket {
            obligation_identity: Some(crate::fixture_ids::obligation_identity()),
            occurrence_key: Some(occurrence),
            clause_node: Some(node),
            replay_target: fsl_replay::ReplayTargetMembers::function(selected()),
            profile_selections: Some(Vec::new()),
            run_limits: Some(UNLIMITED),
            declared_domains: Some(Vec::new()),
            backend: Some("fsl-en-1".to_owned()),
            trace_position: Some(None),
            source: Some(envelope_witness_source()),
            family_payload: Some(payload),
        },
        ReplayLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("a complete packet reconstructs")
}
