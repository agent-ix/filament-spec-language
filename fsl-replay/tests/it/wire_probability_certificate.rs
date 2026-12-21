// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201's public replay-wire certificate facade.

use filament_exact::{Cancel, ValueLimits};
use fsl_eval::simulation::model::{ExpansionLimits, PopulationUniverse};
use fsl_foundation::SourceIdentity;
use fsl_model_intake::package_input;
use fsl_package::ObligationIdentity;
use fsl_replay::spine::{self, DependencyInput, ParseRequest, SpineLimits};
use fsl_replay::{
    check_probability_certificate, CertificateCheck, ExactProbabilityGraphError, Identifier,
    ModelTraceSubject, ProbabilityCertificateDocument, ProbabilityCertificateWireError,
    ProbabilityDocumentError, ProbabilityDocumentLimits, ProbabilityObjective,
    ProbabilitySourceError, QualifiedName, ReplayLimits, ReplayPackage, ReplayRequest,
    ReplayRequestWire, ReplaySource, RequestTargetWire, StateEnvironment,
};
use fsl_replay_base::test_support::fixture_storage;
use fsl_replay_spine::route::{route_bounds, test_limits};
use fsl_semantics::model::observation::ObservationLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::collections::BTreeMap;

#[path = "../../../fsl-analyze/tests/support/timed_world.rs"]
mod timed_world;

const CLAIM: &str = "probabilistic EmptyInitial using inf on M under every scheduler on origin { probability >= 0.5 [ eventually holds(true) ] }\n";
const BOUND_CLAIM: &str = "probabilistic BoundFirst using inf on M over (c: M::Coin) under every scheduler on origin { probability >= 0.5 [ eventually holds(c.heads) ] }\n";
const SOURCE: &str =
    include_str!("../../../tools/fsl-probability-check/tests/fixtures/coin.native");
const MODEL: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/coin.semantic-ir.json");
const EMPTY_COIN_SNAPSHOT: &[u8] = br#"{"anchor":{"kind":"initialization","name":"start"},"format":"filament.state.snapshot/v1","identity":{"authority":"test","identity":"empty"},"model":{"identity":"test/coin-atom"},"observation":"current","populations":[{"complete":true,"objects":[],"population":"ix://test/coin-atom/coins"}]}"#;

const UNLIMITED: ValueLimits = ValueLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
};

fn subject(
    initial: Vec<fsl_semantics::model::observation::DocumentRef>,
    universes: Vec<PopulationUniverse>,
) -> ModelTraceSubject {
    ModelTraceSubject {
        initial,
        universes,
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        timed: None,
        stutter_closure: false,
    }
}

fn wire_and_item(
    cancel: &Cancel,
    claim_index: usize,
    extra_document: Option<&[u8]>,
) -> (ReplayRequestWire, ObligationIdentity) {
    let source = format!(
        "{SOURCE}\nfunction probeFunction using v(): Boolean pure {{ true }}\n{CLAIM}{BOUND_CLAIM}"
    );
    let identity = SourceIdentity::new("test", "coin.native");
    let limits = SpineLimits::default();
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "coin.native",
            bytes: source.as_bytes(),
        },
        limits.source,
        cancel,
    )
    .expect("the probabilistic fixture parses")
    .into_value();
    let models = fsl_model_intake::package_input(
        std::iter::once(MODEL),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the checked domain model is admitted");
    let bounds = route_bounds(test_limits(), cancel);
    let selected = spine::select(&parsed, &models, limits.model, &bounds, fixture_storage())
        .expect("the model is selected")
        .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "test/coin".to_owned(),
            &selected,
            &DependencyInput::default(),
            limits,
            &bounds,
            fixture_storage(),
        ),
    )
    .expect("the probabilistic claim checks")
    .into_value();
    let item_node = checked
        .package()
        .checked()
        .probabilistic_model()
        .claims()
        .get(claim_index)
        .and_then(|claim| claim.occurrence())
        .expect("the fixture has a checked probabilistic claim")
        .node()
        .clone();
    let item = ObligationIdentity::new(item_node.clone(), None, 0);
    let target = QualifiedName::new(vec![fsl_replay_base::test_support::fixture_identifier(
        "probeFunction",
    )])
    .expect("the target name is valid");
    let target_node = checked
        .package()
        .checked()
        .functions()
        .callable("probeFunction")
        .expect("the target function is checked")
        .identity()
        .clone();
    let emitted = spine::package(&checked, limits.package, cancel)
        .expect("the checked package emits")
        .into_value();
    let bytes = emitted.package().bytes();
    let request = ReplayRequestWire {
        certificate: None,
        profile_selections: Vec::new(),
        package: ReplayPackage::read(bytes, ReplayLimits::default().input_bytes)
            .expect("the emitted package reads"),
        dependencies: Vec::new(),
        replay_target: RequestTargetWire::function(
            target,
            fsl_replay::OccurrenceKey::declaration(
                target_node,
                fsl_replay_base::test_support::fixture_bounds(),
                fixture_storage(),
            )
            .expect("the fixture occurrence admits"),
        ),
        source: std::sync::Arc::new(ReplaySource::Input(Vec::new())),
        invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "ix://test/observation/probability-certificate-coin".to_owned(),
        }),
        source_invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        obligation_identity: item.clone(),
        backend: "wire-test".to_owned(),
        state_environment: StateEnvironment::default(),
        value_limits: UNLIMITED,
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(
            "test".to_owned(),
            "coin.native".to_owned(),
            source.into_bytes(),
        )],
        documents: std::iter::once(MODEL.to_vec())
            .chain(extra_document.map(<[u8]>::to_vec))
            .collect(),
    };
    (request, item)
}

fn limits() -> fsl_replay::ProbabilitySourceLimits {
    fsl_replay::ProbabilitySourceLimits {
        spine: SpineLimits::default(),
        observation: ObservationLimits::default(),
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        scalar: UNLIMITED,
        document: ProbabilityDocumentLimits {
            bytes: 1 << 20,
            storage_bytes: 1 << 24,
            states: 128,
            edges: 1024,
            scalar_bits: 256,
            state_edge_visits: u64::MAX,
        },
    }
}

fn admitted_request(wire: ReplayRequestWire) -> ReplayRequest {
    fsl_replay::decode_replay_request(wire, ReplayLimits::default())
        .expect("the replay request admits")
}

fn conflicting_identity_wire(
    cancel: &Cancel,
) -> (ReplayRequestWire, ObligationIdentity, ModelTraceSubject) {
    let mut model: Value = serde_json::from_slice(&timed_world::document(&[], &[]))
        .expect("the domain fixture is JSON");
    for (name, supertypes, population) in [
        ("Animal", vec![], "animals"),
        ("Dog", vec![timed_world::ident("Animal")], "dogs"),
    ] {
        let identity = timed_world::ident(name);
        model["types"]
            .as_array_mut()
            .expect("types")
            .push(timed_world::wire_type(
                &identity,
                "object_type",
                json!({
                    "supertypes": supertypes,
                    "fields": [],
                    "operations": [],
                    "relationships": []
                }),
            ));
        let mut added = model["populations"][0].clone();
        added["identity"] = json!(timed_world::ident(population));
        added["displayName"] = json!(timed_world::ident(population));
        added["members"] = json!([identity]);
        model["populations"]
            .as_array_mut()
            .expect("populations")
            .push(added);
    }
    let model = serde_json::to_vec(&model).expect("the domain fixture serializes");
    let source = concat!(
        "language \"ix:native\" edition \"1-draft\";\n",
        "profile v = \"filament.model.complete/v1\";\n",
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        "model M = \"test/timed\";\n",
        "function probeFunction using v(): Boolean pure { true }\n",
        "probabilistic Conflict using inf on M over (a: M::Animal) under every scheduler on origin { probability >= 0.5 [ eventually holds(true) ] }\n"
    )
    .as_bytes()
    .to_vec();
    let source_id = SourceIdentity::new("test", "conflict.native");
    let spine_limits = SpineLimits::default();
    let parsed = spine::parse(
        &ParseRequest {
            source: &source_id,
            path: "conflict.native",
            bytes: &source,
        },
        spine_limits.source,
        cancel,
    )
    .expect("the conflict fixture parses")
    .into_value();
    let models = fsl_model_intake::package_input(
        std::iter::once(model.as_slice()),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the overlapping type model admits");
    let bounds = route_bounds(test_limits(), cancel);
    let selected = spine::select(
        &parsed,
        &models,
        spine_limits.model,
        &bounds,
        fixture_storage(),
    )
    .expect("the model is selected")
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "test/conflict-source".to_owned(),
            &selected,
            &DependencyInput::default(),
            spine_limits,
            &bounds,
            fixture_storage(),
        ),
    )
    .expect("the claim checks")
    .into_value();
    let item_node = checked
        .package()
        .checked()
        .probabilistic_model()
        .claims()
        .first()
        .and_then(|claim| claim.occurrence())
        .expect("the fixture has a probabilistic claim")
        .node()
        .clone();
    let item = ObligationIdentity::new(item_node, None, 0);
    let target = QualifiedName::new(vec![fsl_replay_base::test_support::fixture_identifier(
        "probeFunction",
    )])
    .expect("the target name is valid");
    let target_node = checked
        .package()
        .checked()
        .functions()
        .callable("probeFunction")
        .expect("the target is checked")
        .identity()
        .clone();
    let emitted = spine::package(&checked, spine_limits.package, cancel)
        .expect("the checked package emits")
        .into_value();
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "conflict"},
        "observation": "current",
        "model": {"identity": "test/timed"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [
            {"population": timed_world::ident("animals"), "complete": true,
                "objects": [{"key": "k", "type": timed_world::ident("Animal"), "fields": {}}]},
            {"population": timed_world::ident("dogs"), "complete": true,
                "objects": [{"key": "k", "type": timed_world::ident("Dog"), "fields": {}}]}
        ]
    });
    let snapshot = serde_json::to_vec(&snapshot).expect("the snapshot serializes");
    let wire = ReplayRequestWire {
        certificate: None,
        profile_selections: Vec::new(),
        package: ReplayPackage::read(
            emitted.package().bytes(),
            ReplayLimits::default().input_bytes,
        )
        .expect("the emitted package reads"),
        dependencies: Vec::new(),
        replay_target: RequestTargetWire::function(
            target,
            fsl_replay::OccurrenceKey::declaration(
                target_node,
                fsl_replay_base::test_support::fixture_bounds(),
                fixture_storage(),
            )
            .expect("the fixture occurrence admits"),
        ),
        source: std::sync::Arc::new(ReplaySource::Input(Vec::new())),
        invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "ix://test/observation/probability-certificate-conflict".to_owned(),
        }),
        source_invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        obligation_identity: item.clone(),
        backend: "wire-test".to_owned(),
        state_environment: StateEnvironment::default(),
        value_limits: UNLIMITED,
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![("test".to_owned(), "conflict.native".to_owned(), source)],
        documents: vec![model, snapshot],
    };
    let universe = |name: &str| PopulationUniverse {
        population: filament_checked::key::DeclarationKey {
            package: "test/timed".to_owned(),
            node: timed_world::ident(name),
        },
        keys: vec!["k".to_owned()],
    };
    let subject = ModelTraceSubject {
        initial: vec![fsl_semantics::model::observation::DocumentRef {
            authority: "test".to_owned(),
            identity: "conflict".to_owned(),
        }],
        universes: vec![universe("animals"), universe("dogs")],
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        timed: None,
        stutter_closure: false,
    };
    (wire, item, subject)
}

#[trace("TC-3241", "FR-201-AC-85")]
#[test]
fn wire_facade_returns_no_initial_state_for_a_well_formed_claim_document() {
    let cancel = Cancel::new();
    let (wire, item) = wire_and_item(&cancel, 0, None);
    let package_bytes = wire.package.bytes().len();
    let document_bytes = wire.documents.iter().map(Vec::len).sum::<usize>();
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: item,
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: ProbabilityObjective::Minimum,
        timed: None,
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let certificate =
        fsl_replay::write_probability_certificate(&document, limits().document, &cancel)
            .expect("the certificate document is well formed");

    let packages = package_input(
        [MODEL],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the model package admits");
    let result = check_probability_certificate(
        admitted_request(wire),
        &packages,
        &subject(Vec::new(), Vec::new()),
        &certificate,
        limits(),
        &cancel,
    );
    eprintln!(
        "QSL4938 decoded-input-measure route=wire-probability-certificate outcome=no-initial-state package_input_bytes={} decoded_document_bytes={} location=fsl-replay/tests/it/wire_probability_certificate.rs::wire_facade_returns_no_initial_state_for_a_well_formed_claim_document",
        package_bytes,
        document_bytes,
    );
    assert_eq!(
        result.expect("the wire request checks"),
        CertificateCheck::NoInitialState
    );
}

#[trace("TC-3241", "FR-201-AC-85")]
#[test]
fn wire_facade_returns_no_instance_for_an_empty_bounded_population() {
    let cancel = Cancel::new();
    let (wire, item) = wire_and_item(&cancel, 1, Some(EMPTY_COIN_SNAPSHOT));
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: item,
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: ProbabilityObjective::Minimum,
        timed: None,
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let certificate =
        fsl_replay::write_probability_certificate(&document, limits().document, &cancel)
            .expect("the certificate document is well formed");
    let packages = package_input(
        [MODEL],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the model package admits");
    let result = check_probability_certificate(
        admitted_request(wire),
        &packages,
        &subject(
            vec![fsl_semantics::model::observation::DocumentRef {
                authority: "test".to_owned(),
                identity: "empty".to_owned(),
            }],
            vec![PopulationUniverse {
                population: filament_checked::key::DeclarationKey {
                    package: "test/coin-atom".to_owned(),
                    node: "ix://test/coin-atom/coins".to_owned(),
                },
                keys: Vec::new(),
            }],
        ),
        &certificate,
        limits(),
        &cancel,
    );
    assert_eq!(
        result.expect("the wire request checks"),
        CertificateCheck::NoInstance
    );
}

#[trace("TC-3241", "FR-201-AC-86")]
#[test]
fn wire_facade_preserves_requires_bound_before_no_initial_state() {
    let cancel = Cancel::new();
    let (wire, item) = wire_and_item(&cancel, 1, None);
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: item,
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: ProbabilityObjective::Minimum,
        timed: None,
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let certificate =
        fsl_replay::write_probability_certificate(&document, limits().document, &cancel)
            .expect("the certificate document is well formed");
    let packages = package_input(
        [MODEL],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the model package admits");
    let result = check_probability_certificate(
        admitted_request(wire),
        &packages,
        &subject(Vec::new(), Vec::new()),
        &certificate,
        limits(),
        &cancel,
    );
    assert!(matches!(
        result,
        Err(ProbabilityCertificateWireError::Check(
            ProbabilitySourceError::Document(ProbabilityDocumentError::Graph(
                ExactProbabilityGraphError::RequiresBound
            ))
        ))
    ));
}

#[trace("TC-3241", "FR-201-AC-86")]
#[test]
fn wire_facade_preserves_conflicting_identity_refusal() {
    let cancel = Cancel::new();
    let (wire, item, subject) = conflicting_identity_wire(&cancel);
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: item,
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: ProbabilityObjective::Minimum,
        timed: None,
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let certificate =
        fsl_replay::write_probability_certificate(&document, limits().document, &cancel)
            .expect("the certificate document is well formed");
    let packages = fsl_model_intake::package_input_from_documents(
        wire.documents.iter().map(Vec::as_slice),
        fsl_replay_base::test_support::fixture_bounds(),
        fixture_storage(),
    )
    .expect("the conflict fixture supplies its own test/timed model");
    let request = admitted_request(wire);
    let result = check_probability_certificate(
        request,
        &packages,
        &subject,
        &certificate,
        limits(),
        &cancel,
    );
    assert!(
        matches!(
            result,
            Err(ProbabilityCertificateWireError::Check(
                ProbabilitySourceError::Document(ProbabilityDocumentError::Graph(
                    ExactProbabilityGraphError::ConflictingIdentity
                ))
            ))
        ),
        "unexpected conflict result: {result:?}"
    );
}
