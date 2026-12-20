// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-883 (TC-2507): evaluate population reads in protocol slots that may
//! read model state, while keeping the protocol guard boundary at S3.

use crate::support::route;
use std::collections::BTreeMap;
use std::num::NonZeroUsize;

use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{EffectiveId, OriginalDeclarationKey, Value};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::model_subject::{ModelInstance, ModelSubject, ProtocolSubject, RoleBinding};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::protocol::{ProtocolSystem, ResolvedMemory, Sc, StepKind};
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::model::observation::{document_reference, DocumentProvision, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

#[path = "../../../fsl-semantics/tests/support/tc1070.rs"]
#[allow(
    dead_code,
    clippy::duplicate_mod,
    reason = "the shared TC-1070 model fixture is used by sibling integration tests"
)]
mod tc1070;

const SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile P = "filament.protocol.finite-global/v1";
model M = "test/orders";
protocol Census using P over (view: M::Node) on origin {
  capture populationCount: Integer = size(allInstances<M::Node>(M::otherNodes));
  role Seller on M::Node;
  role Buyer on M::Node;
  channel Notes from Seller to Buyer carries M::Flag
      ordering unordered delivery at-least-once capacity 1 overflow block;
  run sequence Main {
    send Sent via Notes as (sent: M::Flag) {
      size(allInstances<M::Node>(M::otherNodes)) >= 1 and populationCount = 2
    };
  }
  finish Closed as (closed: M::Flag) { true };
}
"#;

const LOOKUP_SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile P = "filament.protocol.finite-global/v1";
model M = "test/orders";
protocol Lookup using P over (view: M::Node) on origin {
  capture found: Option<M::Node> = lookup<M::Node>(M::nodes, view) absent empty;
  capture missing: Option<M::Node> = lookup<M::Node>(M::otherNodes, view) absent empty;
  role Observer on M::Node;
  run sequence Main { }
  finish Closed as (closed: M::Flag) { true };
}
"#;

const LOOKUP_UNDEFINED_SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile P = "filament.protocol.finite-global/v1";
model M = "test/orders";
protocol LookupUndefined using P over (view: M::Node) on origin {
  capture missing: M::Node = lookup<M::Node>(M::otherNodes, view) absent undefined;
  role Observer on M::Node;
  run sequence Main { }
  finish Closed as (closed: M::Flag) { true };
}
"#;

const CHECK_GUARD_SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile P = "filament.protocol.finite-global/v1";
profile S = "filament.state.graph/v1";
model M = "test/orders";
protocol Guard using P over (view: M::Node) on origin {
  role Observer on M::Node;
  run sequence Main {
    check HasNodes using S { size(allInstances<M::Node>(M::nodes)) > 0 };
  }
  finish Closed as (closed: M::Flag) { true };
}
"#;

const CHOICE_GUARD_SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile P = "filament.protocol.finite-global/v1";
profile S = "filament.state.graph/v1";
model M = "test/orders";
protocol Guard using P over (view: M::Node) on origin {
  role Observer on M::Node;
  run sequence Main {
    choice Decide by Observer visible () {
      case HasNodes when { size(allInstances<M::Node>(M::nodes)) > 0 } sequence HasNodes { }
      case NoNodes when { true } sequence NoNodes { }
    }
  }
  finish Closed as (closed: M::Flag) { true };
}
"#;

const EVENT_AND_FINISH_SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile P = "filament.protocol.finite-global/v1";
model M = "test/orders";
protocol SlotReads using P over (view: M::Node) on origin {
  role Observer on M::Node;
  run sequence Main {
    event Seen by Observer as (seen: M::Flag) {
      size(allInstances<M::Node>(M::otherNodes)) >= 0
    };
  }
  finish Closed as (closed: M::Flag) {
    size(allInstances<M::Node>(M::otherNodes)) >= 0
  };
}
"#;

/// Build a checked package with an additional population of `Node` values.
fn package(
    source: &str,
) -> (
    CheckedPackage,
    fsl_semantics::model::intake::ModelPackageInput,
) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("qsl-2216", "unit.native"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");

    let mut domain = tc1070::document();
    domain["populations"]
        .as_array_mut()
        .expect("population list")
        .push(json!({
            "identity": tc1070::model::id("otherNodes"),
            "displayName": "otherNodes",
            "kind": {"module": tc1070::model::BUSINESS, "name": "population"},
            "members": [tc1070::model::id("Node")],
            "extent": "closed",
            "origin": tc1070::model::origin("otherNodes")
        }));
    let domain_bytes = serde_json::to_vec(&domain).expect("domain serializes");
    let packages = fsl_model_intake::package_input(
        [domain_bytes.as_slice()],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("domain admits");
    let models = admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("I1 admits the model");
    let checked = CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "qsl-2216".to_owned(),
            unit,
            models,
            Vec::new(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the protocol package checks: {refusals:?}")),
    );
    (checked, packages)
}

/// Run a protocol over one node and list `other_nodes` in the current state.
fn run_protocol(
    source: &str,
    protocol_name: &str,
    roles: &[&str],
    other_nodes: &[&str],
) -> (Json, bool) {
    let (package, packages) = package(source);
    let population = filament_checked::key::DeclarationKey {
        package: tc1070::model::PACKAGE.to_owned(),
        node: tc1070::model::id("nodes"),
    };
    let other_population = filament_checked::key::DeclarationKey {
        package: tc1070::model::PACKAGE.to_owned(),
        node: tc1070::model::id("otherNodes"),
    };
    let mut populations = vec![json!({
        "population": tc1070::model::id("nodes"),
        "complete": true,
        "objects": [{"key":"node-1", "type":tc1070::model::id("Node"), "fields":{"total":{"integer":"5"}}}]
    })];
    let objects: Vec<Json> = other_nodes
        .iter()
        .map(|key| {
            json!({
                "key": key,
                "type": tc1070::model::id("Node"),
                "fields": {"total": {"integer": "5"}}
            })
        })
        .collect();
    populations.push(json!({
        "population": tc1070::model::id("otherNodes"),
        "complete": true,
        "objects": objects
    }));
    let snapshot = serde_json::to_vec(&json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority":"test", "identity":"qsl-2216-start"},
        "observation": "current",
        "model": {"identity": tc1070::model::PACKAGE},
        "anchor": {"kind":"initialization", "name":"start"},
        "populations": populations
    }))
    .expect("snapshot serializes");
    let initial = document_reference(&snapshot).expect("snapshot has identity");
    let snapshots: DocumentProvision = BTreeMap::from([(initial.clone(), snapshot)]);
    let request = ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(&package),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![initial],
        universes: vec![
            PopulationUniverse {
                population: population.clone(),
                keys: vec!["node-1".to_owned()],
            },
            PopulationUniverse {
                population: other_population,
                keys: other_nodes.iter().map(|key| (*key).to_owned()).collect(),
            },
        ],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 100_000,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let model = ModelSystem::new(request.clone(), &mut route::root(&route::bounds()))
        .expect("model subject built");
    let checked = package
        .checked()
        .protocol(protocol_name)
        .expect("protocol checked");
    let roles = roles
        .iter()
        .map(|role| RoleBinding {
            role: (*role).to_owned(),
            model: tc1070::model::PACKAGE.to_owned(),
        })
        .collect();
    let subject = ProtocolSubject {
        model: ModelSubject {
            simulation: request,
            proof_bounds: Vec::new(),
        },
        protocol: protocol_name.to_owned(),
        over: ModelInstance {
            population,
            key: "node-1".to_owned(),
        },
        roles,
        capacities: Vec::new(),
        memory: ResolvedMemory::resolve(checked, &[]).expect("sequential consistency selected"),
    };
    let system = ProtocolSystem::new(model, &subject, Sc, &mut route::root(&route::bounds()))
        .expect("protocol subject built");
    // `ProtocolSystem` borrows package, request data and subject; return only
    // its reachable result so those inputs can remain local to this helper.
    let graph = system
        .reachable(
            NonZeroUsize::new(1).expect("one worker"),
            fsl_eval::simulation::ExplorationLimits::default().max_states,
        )
        .expect("finite protocol reachability");
    let constructed_before_restore = system.constructed_initial_count();
    let last = graph
        .states
        .len()
        .checked_sub(1)
        .expect("the finite protocol graph has an initial state");
    graph
        .state_at(&system, last, &route::root(&route::bounds()))
        .expect("expanded protocol state restores from its captured metadata");
    let initial = graph
        .state_at(&system, 0, &route::root(&route::bounds()))
        .expect("initial protocol state restores from its captured metadata");
    assert_eq!(
        system.constructed_initial_count(),
        constructed_before_restore,
        "restoration does not rebuild initial states or replay successors"
    );
    let capture = system
        .capture_bytes(&initial)
        .expect("initial captures have typed canonical forms");
    let (_, bytes) = capture.first().expect("one protocol instance");
    let captures = serde_json::from_slice(bytes).expect("captures are canonical JSON");
    let has_send = graph.states.iter().any(|state| {
        state
            .steps
            .iter()
            .any(|(transition, _)| transition.kind() == StepKind::Send)
    });
    (captures, has_send)
}

/// Provenance: QSL-2216.
#[trace("TC-2507", "FR-883-AC-1", "FR-126-AC-32")]
#[test]
fn all_instances_populates_a_protocol_capture_and_send_constraint() {
    let (captures, has_send) = run_protocol(
        SOURCE,
        "Census",
        &["Seller", "Buyer"],
        &["other-1", "other-2"],
    );
    assert_eq!(
        captures["entries"][0]["value"]["value"],
        json!("2"),
        "{captures}"
    );
    assert!(has_send, "the populated send constraint is enabled");

    let (captures, has_send) = run_protocol(SOURCE, "Census", &["Seller", "Buyer"], &[]);
    assert_eq!(captures["entries"][0]["value"]["value"], json!("0"));
    assert!(!has_send, "the empty-population send is disabled");
}

/// Provenance: QSL-2216.
#[trace("TC-2507", "FR-883-AC-2")]
#[test]
fn lookup_in_a_protocol_capture_matches_present_and_empty_absent_results() {
    let (captures, _) = run_protocol(LOOKUP_SOURCE, "Lookup", &["Observer"], &[]);
    assert_eq!(captures["entries"][0]["key"], json!("found"));
    assert_eq!(
        captures["entries"][0]["value"]["type"],
        json!("option"),
        "{captures}"
    );
    assert_eq!(
        captures["entries"][0]["value"]["value"]["type"],
        json!("reference")
    );
    assert_eq!(
        captures["entries"][0]["value"]["value"]["identity"],
        json!("node-1"),
        "{captures}"
    );
    assert_eq!(captures["entries"][1]["key"], json!("missing"));
    assert_eq!(captures["entries"][1]["value"]["type"], json!("option"));
    assert!(captures["entries"][1]["value"]["value"].is_null());
}

/// Provenance: QSL-2216.
#[trace("TC-2507", "FR-883-AC-2")]
#[test]
fn an_undefined_missing_lookup_in_a_protocol_capture_keeps_absent_key() {
    let (package, packages) = package(LOOKUP_UNDEFINED_SOURCE);
    let population = filament_checked::key::DeclarationKey {
        package: tc1070::model::PACKAGE.to_owned(),
        node: tc1070::model::id("nodes"),
    };
    let other_population = filament_checked::key::DeclarationKey {
        package: tc1070::model::PACKAGE.to_owned(),
        node: tc1070::model::id("otherNodes"),
    };
    let snapshot = serde_json::to_vec(&json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority":"test", "identity":"qsl-2216-undefined"},
        "observation": "current",
        "model": {"identity": tc1070::model::PACKAGE},
        "anchor": {"kind":"initialization", "name":"start"},
        "populations": [
            {
                "population": tc1070::model::id("nodes"),
                "complete": true,
                "objects": [{"key":"node-1", "type":tc1070::model::id("Node"), "fields":{"total":{"integer":"5"}}}]
            },
            {
                "population": tc1070::model::id("otherNodes"),
                "complete": true,
                "objects": []
            }
        ]
    }))
    .expect("snapshot serializes");
    let initial = document_reference(&snapshot).expect("snapshot has identity");
    let snapshots: DocumentProvision = BTreeMap::from([(initial.clone(), snapshot)]);
    let request = ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(&package),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![initial],
        universes: vec![
            PopulationUniverse {
                population,
                keys: vec!["node-1".to_owned()],
            },
            PopulationUniverse {
                population: other_population,
                keys: Vec::new(),
            },
        ],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 100_000,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let model =
        ModelSystem::new(request, &mut route::root(&route::bounds())).expect("model subject built");
    let over = ModelInstance {
        population: filament_checked::key::DeclarationKey {
            package: tc1070::model::PACKAGE.to_owned(),
            node: tc1070::model::id("nodes"),
        },
        key: "node-1".to_owned(),
    };
    let reference = model
        .bound_reference(
            EffectiveId::construct(
                None,
                OriginalDeclarationKey::construct(
                    tc1070::model::PACKAGE,
                    tc1070::model::id("Node"),
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                ),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            ),
            &over,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the selected model declares node-1");
    let observation = model
        .observe(
            model
                .initial_states(&route::root(&route::bounds()))
                .expect("the fixture native initial domain constructs")[0]
                .state(),
            &route::root(&route::bounds()),
        )
        .expect("initial state is observable");
    let protocol = package
        .checked()
        .protocol("LookupUndefined")
        .expect("protocol checked");
    let capture = protocol
        .obligations()
        .captures()
        .iter()
        .find(|capture| capture.name() == "missing")
        .expect("missing lookup capture checked");
    let evaluation = fsl_eval::value::evaluate_protocol_slot(
        &package,
        capture.initializer(),
        vec![Some(Value::Reference(reference))],
        observation.environment(),
        &mut crate::support::route::root(&crate::support::route::bounds()),
    )
    .expect("protocol capture evaluation completes with its semantic outcome");
    match evaluation.outcome {
        FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => {
            let record = cause.undefined_record();
            assert_eq!(
                record.reason,
                filament_semantic_value::catalog::UndefinedReason::AbsentKey
            );
            assert_eq!(record.fields.get("key").map(String::as_str), Some("node-1"));
            assert_eq!(
                record.fields.get("binding").map(String::as_str),
                Some(tc1070::model::id("otherNodes").to_string().as_str())
            );
        }
        other => panic!("expected absent-key undefined outcome, got {other:?}"),
    }
}

/// Provenance: QSL-2216.
#[trace("TC-2507", "FR-883-AC-4")]
#[test]
fn all_instances_in_a_check_guard_is_refused_at_checking() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    for (name, source, expected_node, expected_slot) in [
        (
            "check",
            CHECK_GUARD_SOURCE,
            "HasNodes",
            fsl_semantics::check::SlotKind::Condition,
        ),
        (
            "choice",
            CHOICE_GUARD_SOURCE,
            "Decide",
            fsl_semantics::check::SlotKind::Guard,
        ),
    ] {
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("qsl-2216", format!("{name}-guard.native")),
            format!("{name}-guard.native"),
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 reads the unit");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
        let domain_bytes = serde_json::to_vec(&tc1070::document()).expect("domain serializes");
        let packages = fsl_model_intake::package_input(
            [domain_bytes.as_slice()],
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("domain admits");
        let models = admit_unit(
            &unit.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("I1 admits the model");
        let graph = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "qsl-2216".to_owned(),
            unit,
            models,
            Vec::new(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the unit assembles")
        .check_with_protocol_results(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the protocol refusal is retained in its result");
        let refusals: Vec<_> = graph
            .protocol_refusals()
            .iter()
            .flat_map(|result| result.refusals.iter())
            .collect();
        let [refusal] = refusals.as_slice() else {
            panic!("expected one FR-883 S3 {name} slot refusal, got {refusals:?}");
        };
        assert_eq!(refusal.cause.code(), fsl_foundation::Code::IllTyped);
        assert_eq!(refusal.cause.cause(), Some("operator-ineligible"));
        let fsl_semantics::check::CheckCause::ProtocolAnchor(cause) = &*refusal.cause else {
            panic!("expected a protocol-slot refusal, got {refusal:?}");
        };
        let fsl_semantics::check::ProtocolAnchorCause::SlotModelState { node, slot, span } =
            cause.as_ref()
        else {
            panic!("expected the named slot's model-state refusal, got {cause:?}");
        };
        assert_eq!(node, expected_node, "the refusal identifies its node");
        assert_eq!(slot, &expected_slot, "the refusal identifies its slot");
        let locus = &source[span.start..span.end];
        assert_eq!(locus, "allInstances<M::Node>(M::nodes)");
        let detail = format!("{cause:?}");
        assert!(detail.contains(expected_node));
        assert!(detail.contains(&format!("slot: {expected_slot:?}")));
    }
}

/// Provenance: QSL-2216.
#[trace("TC-2507")]
#[test]
fn event_and_finish_constraints_resolve_named_model_populations() {
    let _ = package(EVENT_AND_FINISH_SOURCE);
}
