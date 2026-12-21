// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored inputs use public compiler and observation admissions independently.

use filament_checked::model::temporal::TimeSourceKind;
use filament_exact::{Bounds, Cancel, Integer, Rational, StorageBudget, StorageClass};
use filament_observation::authority::{
    self, clock, progress, AuthoritySelection, Context, History, OpenClosed, SubjectSelection,
    TemporalBoundary,
};
use filament_observation::{
    admit, AdmissionOutcome, AdmissionRequest, AdmittedRecord, Anchor, ClockRange, Digest,
    Identity, Member, ObservationBinding, PackageSelection, ProducerConfiguration,
    QualifiedSubject, ResourceLimits, Revision, ScopeKind, ScopeSelection, StaticProducerBundle,
    SubjectIdentity, SubjectKind, ValueState, Visibility, NATIVE_LINKED_PACKAGE_FORMAT,
    PRODUCER_INTERFACE_VERSION,
};
use fsl_analyze::monitor_root::{emit_plan_root, PlanRoot, PlanRootRequest};
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{self, DependencyInput, ParseRequest, SpineLimits};
use fsl_replay::{MonitorSubject, MonitorTarget};
use fsl_semantics::library::LibraryName;
use serde_json::{json, Value};

pub(super) struct Fixture {
    pub root: PlanRoot,
    pub source: SourceIdentity,
    pub claim: MonitorSubject,
    pub model_node: filament_exact::NodeKey,
    pub progress_request: Vec<u8>,
}

fn id(text: &str) -> Identity {
    Identity::new(text)
}
fn ratio(numerator: i64, denominator: i64, bounds: &Bounds, storage: &StorageBudget) -> Rational {
    Rational::from_parts(&Integer::from(numerator), &Integer::from(denominator), bounds, storage)
    .expect("fixture rational fits route bounds")
}
fn hex(digest: &[u8; 32]) -> String {
    digest.iter().map(|byte| format!("{byte:02x}")).collect()
}

pub(super) fn assets() -> (Vec<u8>, &'static str) {
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../../../../examples/config-version/model.semantic-ir.json"
    ))
    .unwrap();
    let frame = &mut model["types"][1]["operations"][0]["frame"];
    assert_eq!(frame["modifies"].as_array().unwrap().len(), 1);
    let field = frame["modifies"][0].clone();
    *frame = json!({"modifies":[],"modifies_receiver":[field],"creates":[],"deletes":[]});
    let model_bytes = serde_json::to_vec(&model).unwrap();
    let text = concat!(
        "language \"ix:native\" edition \"1-draft\";\n",
        "profile v = \"filament.value.complete/v1\";\n",
        "profile t = \"filament.temporal.timed/v1\";\n",
        "profile tc = \"filament.temporal.complete/v1\";\n",
        "model M = \"example/config-version\";\n",
        "dimension Time;\nunit s : Time = rational(1, 1);\n",
        "unit ms : Time = rational(1, 1000) * s;\n",
        "unit us : Time = rational(1, 1000000) * s;\n",
        "unit step : Time = rational(1, 1) * s;\n",
        "time M tick M::ConfigVersion::attemptUpdate period 2 ms unit ms;\n",
        "temporal C using t over (c: M::ConfigVersion) clock \"model-time\" on origin { ",
        "always (holds(c.versionNumber = 2) implies eventually[0 ms, 3 ms] holds(c.versionNumber = 3)) }\n"
    );
    (model_bytes, text)
}

pub(super) fn fixture() -> Fixture {
    let (model_bytes, text) = assets();
    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay::CallerLimits::default().value,
        &cancel,
    );
    let storage = StorageBudget::new(StorageClass::Builder, 1 << 30);
    let packages = fsl_model_intake::package_input(
        [model_bytes.as_slice()],
        &bounds,
        &storage,
    )
    .expect("fixture model package admits");
    let source = SourceIdentity::new("agent-ix", "monitor-root");
    let target = MonitorTarget {
        counter: "counter".to_owned(),
        unit: "us".to_owned(),
        width_bits: 12,
        uncertainty: ratio(0, 1, &bounds, &storage),
        max_event_rate: Some(ratio(2, 1000, &bounds, &storage)),
        max_reading_gap: 3600,
        max_activations: 8,
    };
    let mut limits = SpineLimits::default();
    // Root emission strictly rereads the generated monitor implementation
    // under the same value and storage context used to admit its inputs.
    limits.imports.work = 100_000_000;
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "monitor.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .unwrap()
    .into_value();
    let selected = spine::select(&parsed, &packages, limits.model, &bounds, &storage)
        .unwrap()
        .into_value();
    let independently_checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &selected,
            &DependencyInput::default(),
            limits,
            &bounds,
            &storage,
        ),
    )
    .unwrap()
    .into_value();
    let package = independently_checked.package();
    let plan = fsl_analyze::monitor_plan::produce(
        package,
        LibraryName::new("fixture").unwrap(),
        package.checked().temporal_clauses()[0].clause(),
        &target,
        &cancel,
    )
    .unwrap();
    let claim = plan.subject().clone();
    let time = &package.checker_record().time_sources()[0];
    let model_node = time.model_node.clone();
    let node = |key| progress::NodeIdentity::from_key(key, authority::Limits::owner_max()).unwrap();
    let TimeSourceKind::Tick { operation, .. } = &time.source else {
        panic!("the authored source selects a tick")
    };
    let row = progress::AssociationRow {
        model: time.model.clone(),
        model_node: node(time.model_node.clone()),
        claim: progress::ClaimOccurrence::new(
            node(claim.clause_node().clone()),
            claim.occurrence().origin(),
        ),
        source: progress::TimeSource::Tick {
            operation: operation.clone(),
            operation_node: node(time.tick_operation_anchor.as_ref().unwrap().clone()),
            period_numerator: "2".to_owned(),
            period_denominator: "1".to_owned(),
        },
        unit: time.unit.clone(),
        unit_node: node(time.unit_node.clone()),
        time_dimension: node(time.time_dimension.clone()),
        observation_source: "source:monitor-events".to_owned(),
        observation_clock: "clock:monitor-events".to_owned(),
        observation_revision: "1".to_owned(),
    };
    let progress_request = progress_request(row);
    authority::admission::admit_progress(&progress_request, None, authority::Limits::owner_max())
        .expect("the original raw progress fixture must be admitted before a control mutates it");
    let root = emit_plan_root(
        &PlanRootRequest {
            source: &source,
            path: "monitor.native",
            bytes: text.as_bytes(),
            packages: &packages,
            package_name: &LibraryName::new("fixture").unwrap(),
            limits,
            clause: "C",
            target: &target,
            settings: &Default::default(),
            bounds: &bounds,
            storage: &storage,
        },
        &cancel,
    )
    .unwrap();
    Fixture {
        root,
        source,
        claim,
        model_node,
        progress_request,
    }
}

fn progress_request(row: progress::AssociationRow) -> Vec<u8> {
    let limits = authority::Limits::owner_max();
    let mut candidate = StaticProducerBundle {
        bundle_identity: Some("bundle:monitor-observations".to_owned()),
        bundle_revision: Some(Revision::producer("1")),
        interface_version: Some(PRODUCER_INTERFACE_VERSION.to_owned()),
        configuration: Some(ProducerConfiguration {
            configuration_identity: "configuration:monitor-observations".to_owned(),
            digest: StaticProducerBundle::default()
                .canonical_digest_selection()
                .unwrap(),
        }),
        ..Default::default()
    };
    candidate.digest = Some(candidate.canonical_digest_selection().unwrap());
    let mut producer_wire = serde_json::to_value(&candidate).unwrap();
    // Static-bundle intake has a different digest declaration from the folded
    // ProducerDigest used by admitted subjects and the in-memory candidate.
    for (pointer, digest) in [
        ("/digest", candidate.digest.as_ref().unwrap()),
        (
            "/configuration/digest",
            &candidate.configuration.as_ref().unwrap().digest,
        ),
    ] {
        let (domain, version) = digest.label.rsplit_once('/').unwrap();
        *producer_wire.pointer_mut(pointer).unwrap() = json!({
            "algorithm":"sha256", "domain":domain, "version":version, "value":digest.value
        });
    }
    let producer_bytes = serde_json::to_vec(&producer_wire).unwrap();
    let producer = StaticProducerBundle::admit_json(&producer_bytes).unwrap();
    assert_eq!(producer.key(), candidate.admit().unwrap().key());
    let subject = QualifiedSubject::new(
        &producer,
        SubjectKind::new(b"type:monitor".to_vec()).unwrap(),
        SubjectIdentity::new(b"object:monitor".to_vec()).unwrap(),
    );
    let authority = subject.authority();
    let subject_wire = json!({"authority":{"bundleIdentity":authority.bundle_identity,"bundleRevision":authority.bundle_revision,
        "digest":{"label":authority.digest.label,"value":authority.digest.value}},"kind":subject.kind().as_bytes(),"identity":subject.identity().as_bytes()});
    let mut request = AdmissionRequest {
        package: PackageSelection {
            format: NATIVE_LINKED_PACKAGE_FORMAT.to_owned(),
            identity: id("package:monitor-observations"),
            revision: id("1"),
            digest: Digest::new([1; 32]),
        },
        producer,
        binding: ObservationBinding {
            identity: id("binding:monitor"),
            source_identity: id("source:monitor-events"),
            schema_identity: id("schema:monitor"),
            signal_identity: id("signal:monitor"),
            trigger_identity: id("trigger:monitor"),
            unit: id("unit:reading"),
            subject_kind: subject.kind().clone(),
            required: true,
        },
        expected_subject: subject.clone(),
        relationships: vec![],
        relationship_extents: vec![],
        required_relationships: vec![],
        scope: ScopeSelection {
            population_identity: id("unassigned"),
            membership_rule_identity: id("unassigned"),
            membership_digest: Digest::new([0; 32]),
            membership_document: vec![],
            required_member_identities: vec![id("member:monitor")],
            observation_sources: vec![id("source:monitor-events")],
            completeness_dependencies: vec![id("completeness:monitor")],
            progress_dependencies: vec![id("progress:monitor")],
            clock_identity: id("clock:monitor-events"),
            clock_revision: id("1"),
            membership_complete: true,
            closure_identity: Some(id("closure:monitor")),
            closure_digest: Some(Digest::new([2; 32])),
            kind: ScopeKind::Window {
                window_identity: id("window:monitor"),
            },
            range: ClockRange::Timestamp {
                start_nanos: 0,
                end_nanos: 30,
            },
            members: vec![Member {
                object_identity: id("member:monitor"),
                record_identity: id("unassigned"),
                anchor: Anchor::TimestampNanos(10),
            }],
        },
        records: vec![AdmittedRecord {
            identity: id("unassigned"),
            binding_identity: id("binding:monitor"),
            source_identity: id("source:monitor-events"),
            schema_identity: id("schema:monitor"),
            subject,
            signal_identity: id("signal:monitor"),
            trigger_identity: id("trigger:monitor"),
            unit: id("unit:reading"),
            value: ValueState::Present {
                value_type: id("type:reading"),
                canonical_value: "1".to_owned(),
            },
            visibility: Visibility::External,
            anchor: Anchor::TimestampNanos(10),
            event_time_nanos: 10,
            ingestion_time_nanos: Some(11),
            causal_relationship_identity: None,
            clock_identity: id("clock:monitor-events"),
            clock_revision: id("1"),
            clock_uncertainty_nanos: 0,
        }],
        limits: ResourceLimits {
            max_records: 1,
            max_members: 1,
            max_relationships: 0,
            max_required_relationships: 0,
        },
    };
    let record_identity =
        authority::observation::record_identity(&request.records[0], limits).unwrap();
    request.records[0].identity = record_identity.clone();
    request.scope.members[0].record_identity = record_identity;
    authority::population::assign_request_identities(&mut request, limits).unwrap();
    let qualified = match admit(request) {
        AdmissionOutcome::Available { observation } => observation,
        other => panic!("genuine observation admission: {other:?}"),
    };
    let scope = qualified.scope();
    let subject_selection = SubjectSelection {
        scope_identity: id("window:monitor"),
        population_identity: scope.population_identity.clone(),
    };
    let owner = AuthoritySelection {
        definition_identity: id("definition:monitor-progress"),
        definition_revision: id("1"),
        definition_digest: Digest::new([3; 32]),
    };
    let context = Context::new(
        History::batch(&qualified),
        &owner,
        &subject_selection,
        1,
        None,
    );
    let selection = progress::Selection::new(
        clock::Selection::new(id("clock:monitor-events"), id("1")),
        vec![id("source:monitor-events")],
        TemporalBoundary::TimestampedEvent {
            lower_nanos: 0,
            upper_inclusive_nanos: 29,
            carrier_end_exclusive_nanos: 30,
            watermark_nanos: 30,
        },
        OpenClosed::Closed,
        id("trigger:monitor"),
        authority::observation::CutoffSelection::new(
            id("clock:monitor-events"),
            id("1"),
            40,
            authority::observation::CutoffRule::IngestionTimeAtOrBefore,
            id("1"),
        ),
        id("restoration:monitor"),
    )
    .with_association(vec![row.clone()]);
    let progress_document = progress::derive(context, &selection, limits).unwrap();
    let record = &qualified.records()[0];
    serde_json::to_vec(&json!({
        "contract":authority::admission::REQUEST_CONTRACT,"producer":producer_wire,
        "package":{"format":NATIVE_LINKED_PACKAGE_FORMAT,"identity":"package:monitor-observations","revision":"1","digest":hex(&[1;32])},
        "binding":{"identity":"binding:monitor","source_identity":"source:monitor-events","schema_identity":"schema:monitor","signal_identity":"signal:monitor","trigger_identity":"trigger:monitor","unit":"unit:reading","subject_kind":b"type:monitor".as_slice(),"required":true},
        "expected_subject":subject_wire,"relationships":[],"required_relationships":[],
        "scope":{"population_identity":scope.population_identity.as_str(),"membership_rule_identity":scope.membership_rule_identity.as_str(),"membership_digest":hex(scope.membership_digest.as_bytes()),"membership_document":String::from_utf8(scope.membership_document.clone()).unwrap(),"required_member_identities":["member:monitor"],"observation_sources":["source:monitor-events"],"completeness_dependencies":["completeness:monitor"],"progress_dependencies":["progress:monitor"],"clock_identity":"clock:monitor-events","clock_revision":"1","membership_complete":true,"closure_identity":"closure:monitor","closure_digest":hex(&[2;32]),"kind":{"kind":"window","window_identity":"window:monitor"},"range":{"clock_family":"timestamped-event","start_nanos":"0","end_nanos":"30"},"members":[{"object_identity":"member:monitor","record_identity":record.identity.as_str(),"anchor":{"kind":"timestamp","instant_nanos":"10"}}]},
        "limits":{"max_records":"1","max_members":"1","max_relationships":"0","max_required_relationships":"0"},
        "records":[{"identity":record.identity.as_str(),"binding_identity":"binding:monitor","source_identity":"source:monitor-events","schema_identity":"schema:monitor","subject":subject_wire,"signal_identity":"signal:monitor","trigger_identity":"trigger:monitor","unit":"unit:reading","value":{"state":"present","value_type":"type:reading","canonical_value":"1"},"visibility":"external","anchor":{"kind":"timestamp","instant_nanos":"10"},"event_time_nanos":"10","ingestion_time_nanos":"11","causal_relationship_identity":null,"clock_identity":"clock:monitor-events","clock_revision":"1","clock_uncertainty_nanos":"0"}],
        "authority":{"definition_identity":"definition:monitor-progress","definition_revision":"1","definition_digest":hex(&[3;32])},"subject":{"scope_identity":"window:monitor","population_identity":scope.population_identity.as_str()},"revision":"1",
        "progress":{"clock":{"clock_identity":"clock:monitor-events","clock_revision":"1"},"required_sources":["source:monitor-events"],"boundary":{"clock_family":"timestamped-event","lower_nanos":"0","upper_inclusive_nanos":"29","carrier_end_exclusive_nanos":"30","watermark_nanos":"30"},"state":"closed","captured_trigger_identity":"trigger:monitor","cutoff":{"clock_identity":"clock:monitor-events","clock_revision":"1","instant_nanos":"40","rule":"ingestion-time-at-or-before","rule_revision":"1"},"restoration_basis_identity":"restoration:monitor","association":[row]},
        "progress_document":String::from_utf8(progress_document.bytes().to_vec()).unwrap(),"observation_source":"source:monitor-events"
    })).unwrap()
}
