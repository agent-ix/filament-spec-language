// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-520-AC-4 / TC-1315 row 5: compensation attempt bounds at the engine.

mod native_key;
mod recording_view;

use crate::support::route;
use filament_semantic_value::checking::CheckMode;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::model_subject::{ModelInstance, ModelSubject, ProtocolSubject, RoleBinding};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, ResolvedMemory, Sc, StepKind,
};
use fsl_package::{AnalysisView, CheckedPackage};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::model::observation::{
    document_reference, DocumentProvision, DocumentRef, ObservationLimits,
};
use ix_trace_rs::trace;
use serde_json::json;

#[path = "../../../fsl-semantics/tests/support/tc1070.rs"]
#[allow(
    dead_code,
    clippy::duplicate_mod,
    reason = "shared TC-1070 fixture constructors are used by sibling integration tests"
)]
mod tc1070;

struct Fixture {
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: DocumentProvision,
    initial: DocumentRef,
}

fn fixture(bound: u64) -> Fixture {
    fixture_with_recovery_view(bound, false)
}

fn fixture_with_recovery_view(bound: u64, recovery_view: bool) -> Fixture {
    fixture_with_recovery_predicate(bound, recovery_view.then_some("recovered.bal = 0"))
}

fn fixture_with_recovery_predicate(bound: u64, recovery_predicate: Option<&str>) -> Fixture {
    fixture_for_template(bound, recovery_predicate, "Refund")
}

fn fixture_for_template(bound: u64, recovery_predicate: Option<&str>, template: &str) -> Fixture {
    fixture_for_template_with_event(bound, recovery_predicate, template, false)
}

fn fixture_for_template_with_event(
    bound: u64,
    recovery_predicate: Option<&str>,
    template: &str,
    targeted_event: bool,
) -> Fixture {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let recovery_view = recovery_predicate.is_some();
    let mut domain = tc1070::document();
    let total = domain["types"]
        .as_array_mut()
        .expect("domain types")
        .iter_mut()
        .find(|ty| ty["displayName"] == "Total")
        .expect("bounded Node total");
    let max = total["constraints"]
        .as_array_mut()
        .expect("Total constraints")
        .iter_mut()
        .find(|constraint| constraint["keyword"] == "max")
        .expect("Total maximum");
    max["operands"]["value"] = "5".into();
    total["constraints"]
        .as_array_mut()
        .expect("Total constraints")
        .iter_mut()
        .find(|constraint| constraint["keyword"] == "min")
        .expect("Total minimum")["operands"]["value"] = "5".into();
    // A single attempt record and enabled poststate keep the three outcome
    // histories exhaustive without multiplying them by unrelated values.
    let tally = domain["types"]
        .as_array_mut()
        .expect("domain types")
        .iter_mut()
        .find(|ty| ty["displayName"] == "Tally")
        .expect("attempt tally");
    tally["constraints"]
        .as_array_mut()
        .expect("Tally constraints")
        .iter_mut()
        .find(|constraint| constraint["keyword"] == "max")
        .expect("Tally maximum")["operands"]["value"] = "0".into();
    let node = domain["types"]
        .as_array_mut()
        .expect("domain types")
        .iter_mut()
        .find(|ty| ty["displayName"] == "Node")
        .expect("Node operation owner");
    node["operations"][0]["returns"]["typeRef"] = "ix://filament/native/Boolean".into();
    node["operations"][0]["frame"]["modifies"] =
        serde_json::json!([tc1070::model::id("Node/total")]);
    if recovery_view {
        domain["types"]
            .as_array_mut()
            .expect("domain types")
            .push(tc1070::model::declaration(
                "Recovery",
                "record",
                json!({
                    "fields": [tc1070::model::field("Recovery", "bal", &tc1070::model::id("Count"))]
                }),
            ));
        let count = domain["types"]
            .as_array_mut()
            .expect("domain types")
            .iter_mut()
            .find(|ty| ty["displayName"] == "Count")
            .expect("Count bounded record member type");
        count["constraints"]
            .as_array_mut()
            .expect("Count constraints")
            .iter_mut()
            .find(|constraint| constraint["keyword"] == "max")
            .expect("Count maximum")["operands"]["value"] = "1".into();
    }
    let domain = serde_json::to_vec(&domain).expect("domain fixture serializes");
    let packages = fsl_model_intake::package_input(
        [domain.as_slice()],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("domain package admitted");
    let mut source = tc1070::SOURCE.to_owned();
    source = source
        .replace("  capture order: M::Total = view.total;\n", "")
        .replace("order >= 0", "true")
        .replace("trigger: M::Flag", "trigger: Boolean")
        .replace("partialTrigger: M::Flag", "partialTrigger: Boolean")
        .replace("trigger.ready", "trigger")
        .replace("partialTrigger.ready", "partialTrigger")
        .replace("as (forward: M::Receipt)", "as (forward: Boolean)")
        .replace("as (partialForward: M::Receipt)", "as (partialForward: Boolean)")
        .replace("as (applied: M::Receipt)", "as (applied: Boolean)")
        .replace("as (attempted: M::Flag)", "as (attempted: Boolean)")
        .replace("attempted.ready", "attempted")
        .replace(
            "as (attempted: Boolean) { attempted }",
            "as (attempted: Boolean) { true }",
        )
        .replace("as (committed: M::Flag)", "as (committed: Boolean)")
        .replace("as (closed: M::Receipt)", "as (closed: Boolean)")
        .replace("committed.ready", "committed")
        .replace("capture wanted: M::Total = forward.total;\n", "")
        .replace("capture partialTarget: M::Total = partialForward.total;\n", "")
        .replace("wanted >= 0", "true")
        .replace("partialTarget >= 0", "true")
        .replace("wanted >= 0 and not activated", "not activated")
        .replace("partialTarget >= 0 and not partialActivated", "not partialActivated")
        .replace("recover (recovered: M::Receipt)", "recover (recovered: Boolean)")
        .replace("recover (partialRecovered: M::Receipt)", "recover (partialRecovered: Boolean)")
        .replace("recovered.total = wanted and not activated", "true")
        .replace(
            "partialRecovered.total = partialTarget and not partialActivated",
            "true",
        )
        .replace(
            "on each (opened: M::Tick) when (opened.ready) {",
            "on origin {",
        )
        .replace(
            "not trigger.ready and wanted >= 0",
            "trigger.ready and wanted >= 0",
        )
        .replace(
            "not partialTrigger.ready and partialTarget >= 0",
            "partialTrigger.ready and partialTarget >= 0",
        )
        .replace("not trigger and true", "trigger and true")
        .replace("not partialTrigger and true", "partialTrigger and true")
        .replace(
            "capture activated: Boolean = trigger.ready;",
            "capture activated: Boolean = false;",
        )
        .replace(
            "capture partialActivated: Boolean = partialTrigger.ready;",
            "capture partialActivated: Boolean = false;",
        )
        .replace(
            "attempts 3 of M::Attempt",
            &format!("attempts {bound} of M::Attempt"),
        )
        .replace("    commit Main::Committed;\n", "    commit never;\n")
        .replace(
            "earlier.tally < 3 and later.tally = earlier.tally + 1\n      and true and not activated",
            "true",
        )
        .replace(
            "partialEarlier.tally < 3 and partialLater.tally = partialEarlier.tally + 1\n      and true and not partialActivated",
            "true",
        );
    if recovery_view {
        source = source
            .replace(
                "on origin {",
                "on each (opened: M::Tick) when (opened.ready) {",
            )
            .replace(
                "recover (recovered: Boolean) { true }",
                &format!(
                    "recover (recovered: M::Recovery) {{ {} }}",
                    recovery_predicate.expect("a recovery-view predicate is present")
                ),
            )
            .replace(
                "recover (partialRecovered: Boolean) {\n      true\n    };",
                "recover (partialRecovered: M::Recovery) {\n      partialRecovered.bal = 0\n    };",
            )
            .replace(
                "effect Applied of Main::Tried as (applied: Boolean) { true };",
                "effect Applied of Main::Tried as (applied: Boolean) { true };\n\
                 event Signal by Service as (signal: Boolean) { true };",
            );
    }
    let refund = source
        .find("  compensate Refund for")
        .expect("Refund template");
    let partial = source
        .find("  compensate Partial for")
        .expect("Partial template");
    let main = source[partial..]
        .find("  run sequence Main")
        .map(|offset| partial + offset)
        .expect("run tree follows compensation templates");
    match template {
        "Refund" => source.replace_range(partial..main, ""),
        "Partial" => source.replace_range(refund..partial, ""),
        _ => panic!("unknown fixture template {template}"),
    }
    if targeted_event {
        source = source
            .replace(
                "    commit Committed by Service",
                &format!(
                    "    event Targeted by Service for {template} as (signal: Boolean) {{ true }};\n\
                     parallel Fairness {{\n\
                       branch left sequence Left {{ check LeftCheck using S {{ true }}; }}\n\
                       branch right sequence Right {{ check RightCheck using S {{ true }}; }}\n\
                     }} join all [left, right];\n\
                     commit Committed by Service"
                ),
            )
            .replace(
                "finish Closed as (closed: Boolean) { true }",
                "finish Closed as (closed: Boolean) { closed }",
            );
    }
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("qsl-1757", "unit.native"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("unit parses");
    assert!(
        parsed.is_admissible(),
        "{:?}\n{source}",
        parsed.diagnostics()
    );
    let unit = fsl_forms::build_unit(&parsed).expect("unit forms built");
    let models = admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("domain model selected");
    let package = CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "qsl-1757".to_owned(),
            unit,
            models,
            Vec::new(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("unit assembled")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("protocol checks: {refusals:?}")),
    );

    let bytes = serde_json::to_vec(&json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": format!("qsl-1757-{bound}")},
        "observation": "current",
        "model": {"identity": tc1070::model::PACKAGE},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{
            "population": tc1070::model::id("nodes"),
            "complete": true,
            "objects": [{
                "key": "node-1",
                "type": tc1070::model::id("Node"),
                "fields": {"total": {"integer": "5"}}
            }]
        }]
    }))
    .expect("snapshot serializes");
    let identity = document_reference(&bytes).expect("snapshot identity");
    let initial = DocumentRef {
        authority: "test".to_owned(),
        identity: format!("qsl-1757-{bound}"),
    };
    let snapshots = BTreeMap::from([(identity, bytes)]);
    Fixture {
        package,
        packages,
        snapshots,
        initial,
    }
}

fn subject(fixture: &Fixture) -> ProtocolSubject<'_> {
    let population = filament_checked::key::DeclarationKey {
        package: tc1070::model::PACKAGE.to_owned(),
        node: tc1070::model::id("nodes"),
    };
    let request = ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(&fixture.package),
        packages: &fixture.packages,
        snapshots: &fixture.snapshots,
        initial: vec![fixture.initial.clone()],
        universes: vec![PopulationUniverse {
            population: population.clone(),
            keys: vec!["node-1".to_owned()],
        }],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 100_000,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let protocol = fixture
        .package
        .checked()
        .protocol("Refunds")
        .expect("checked protocol");
    ProtocolSubject {
        model: ModelSubject {
            simulation: request,
            proof_bounds: Vec::new(),
        },
        protocol: "Refunds".to_owned(),
        over: ModelInstance {
            population,
            key: "node-1".to_owned(),
        },
        roles: vec![RoleBinding {
            role: "Service".to_owned(),
            model: tc1070::model::PACKAGE.to_owned(),
        }],
        capacities: Vec::new(),
        memory: ResolvedMemory::resolve(protocol, &[]).expect("sc memory selected"),
    }
}

fn system(fixture: &Fixture) -> ProtocolSystem<'_, Sc> {
    let subject = subject(fixture);
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut route::root(&route::bounds()),
    )
    .expect("model subject built");
    ProtocolSystem::new(model, &subject, Sc, &mut route::root(&route::bounds()))
        .expect("protocol subject built")
}

/// The package adapter executes the same retry histories, records and
/// transition footprints as the shared source compensation engine.
#[test]
#[trace("FR-1048-AC-2", "FR-1048-AC-3", "TC-3215")]
fn package_protocol_forms_two_attempt_compensation_graph_and_footprints_match_source() {
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_package::{AnalysisView, BarePackage, BareSupply, EmitLimits, V2ReadLimits};

    let fixture = fixture_for_template_with_event(2, None, "Refund", true);
    let source = system(&fixture);
    let emission = fsl_package::emit(
        &fixture.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .expect("the checked protocol emits");
    let read = fsl_package::read_evaluation_emission(
        &fixture.package,
        &emission,
        fsl_semantics::library::LibraryName::new("qsl-1757").expect("library name"),
        &fixture.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("the authentic package admits");
    let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let identities = fsl_package::identity_rows(
        &emission,
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("identity witness");
    let equality = fsl_package::equality_witness(
        &emission,
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("the selected witnesses admit");
    let input = PackageModelInput::of_bounded(
        &bare,
        &fixture.packages,
        ModelNormalizationLimits::default(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("package model input");
    let mut native = subject(&fixture);
    native.model.simulation.input = input.input();
    native.memory = ResolvedMemory::resolve_package(
        &bare
            .protocol_execution_named("Refunds")
            .expect("protocol projection")
            .expect("Refunds"),
        &[],
    )
    .expect("native memory selection");
    assert!(native.model.simulation.source_package().is_none());
    let model = ModelSystem::new(
        native.model.simulation.clone(),
        &mut route::root(&route::bounds()),
    )
    .expect("package model subject");
    let package =
        ProtocolSystem::new_package(model, &native, Sc, &mut route::root(&route::bounds()))
            .expect("package protocol subject");
    let expected = complete_fixture_graph(&source);
    let actual = complete_fixture_graph(&package);
    assert!(actual.states.iter().flat_map(|state| &state.steps)
        .any(|(step, _)| step.kind() == StepKind::Event && step.node() == Some("Main/Targeted")),
        "the ordinary non-observe event-for executes against its retained template target");
    assert_eq!(
        maximum_attempts(&actual, "Refunds::Refund"),
        2,
        "both dispatches execute and no third is enabled"
    );
    for kind in [
        StepKind::CAttempt,
        StepKind::CFail,
        StepKind::CTimeout,
        StepKind::CEnd,
        StepKind::CExpire,
    ] {
        assert!(
            actual
                .states
                .iter()
                .flat_map(|state| &state.steps)
                .any(|(step, _)| step.kind() == kind),
            "the package graph includes {kind:?}"
        );
    }
    let graph = |system: &ProtocolSystem<'_, Sc>,
                 reachable: &fsl_eval::simulation::protocol::Reachable<Sc>| {
        reachable
            .states
            .iter()
            .map(|state| {
                let live = state.state.as_ref().expect("the fixture retains states");
                let mut edges = state
                    .steps
                    .iter()
                    .map(|(transition, next)| {
                        let id = serde_json::to_string(
                            &fsl_eval::simulation::protocol::transition_json(transition)
                                .expect("transition identity"),
                        )
                        .unwrap();
                        let footprint = format!(
                            "{:?}",
                            system
                                .footprint(live, transition, &mut route::root(&route::bounds()))
                                .expect("transition footprint")
                        );
                        (id, reachable.states[*next].key.clone(), footprint)
                    })
                    .collect::<Vec<_>>();
                edges.sort();
                (state.key.clone(), edges)
            })
            .collect::<BTreeMap<_, _>>()
    };
    assert_eq!(
        graph(&source, &expected),
        graph(&package, &actual),
        "canonical states, binder lifetimes, transitions and footprints agree"
    );
}

/// Authored root fairness has the same member and ordering through source
/// and package routes; genuinely absent control targets still refuse.
#[test]
#[trace(
    "FR-212-AC-3",
    "FR-940-AC-74",
    "FSpec-FR-430-AC-4",
    "FSpec-FR-430-AC-6"
)]
fn package_route_resolves_authored_root_and_refuses_unknown_protocol_targets() {
    use filament_checked::model::protocol::CheckedProtocolTarget;
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_eval::simulation::protocol::ProtocolFairnessError;
    use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};

    let fixture = fixture_for_template_with_event(2, None, "Refund", true);
    let emission = fsl_package::emit(
        &fixture.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .expect("the checked protocol emits");
    let read = fsl_package::read_evaluation_emission(
        &fixture.package,
        &emission,
        fsl_semantics::library::LibraryName::new("qsl-1757").expect("library name"),
        &fixture.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("the authentic package admits");
    let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let identities = fsl_package::identity_rows(
        &emission,
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("identity witness");
    let equality = fsl_package::equality_witness(
        &emission,
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("the selected witnesses admit");
    let input = PackageModelInput::of_bounded(
        &bare,
        &fixture.packages,
        ModelNormalizationLimits::default(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("package model input");
    let mut native = subject(&fixture);
    native.model.simulation.input = input.input();
    native.memory = ResolvedMemory::resolve_package(
        &bare
            .protocol_execution_named("Refunds")
            .expect("protocol projection")
            .expect("Refunds"),
        &[],
    )
    .expect("native memory selection");
    let model = ModelSystem::new(
        native.model.simulation.clone(),
        &mut route::root(&route::bounds()),
    )
    .expect("package model subject");
    let package =
        ProtocolSystem::new_package(model, &native, Sc, &mut route::root(&route::bounds()))
            .expect("package protocol subject");

    let scheduler = package
        .fairness_set_with_targets(&[], &[])
        .expect("the package route builds the scheduler set without authored targets");
    let source = system(&fixture);
    assert_eq!(
        scheduler,
        source.fairness_set_with_targets(&[], &[]).unwrap()
    );
    let root = filament_checked::construct::checked_protocol_fairness(
        "Refunds".to_owned(),
        CheckedProtocolTarget::Root,
        filament_semantic_value::fairness::FairnessKind::Weak,
        filament_semantic_value::fairness::FairnessGranularity::Whole,
    );
    let actual = package
        .fairness_set_with_targets(&[], std::slice::from_ref(&root))
        .unwrap();
    let expected = source.fairness_set_with_targets(&[], &[root]).unwrap();
    assert_eq!(
        actual, expected,
        "complete source/package fairness membership and order"
    );
    let authored = fsl_eval::simulation::protocol::ProtocolFairness::new(
        filament_semantic_value::fairness::FairnessKind::Weak,
        fsl_eval::simulation::protocol::ProtocolTarget::Root,
        filament_semantic_value::fairness::FairnessGranularity::Whole,
        fsl_eval::simulation::protocol::FairnessOrigin::Authored,
    );
    assert!(actual.contains(&authored));
    assert_eq!(actual.len(), scheduler.len() + 1);
    assert!(scheduler.iter().all(|member| actual.contains(member)));

    let checked = fixture.package.checked().protocol("Refunds").unwrap();
    let controls = &checked.controls().controls();
    let attempt = controls
        .iter()
        .find(|control| {
            control.kind() == filament_semantic_value::protocol::ProtocolNodeKind::Attempt
        })
        .expect("checked attempt target")
        .node();
    let parallel = controls
        .iter()
        .find(|control| {
            control.kind() == filament_semantic_value::protocol::ProtocolNodeKind::Parallel
        })
        .expect("checked parallel target")
        .node();
    let target_kind = filament_semantic_value::fairness::FairnessKind::Weak;
    let target_granularity = filament_semantic_value::fairness::FairnessGranularity::Whole;
    let valid_targets = [
        CheckedProtocolTarget::AttemptNode {
            node: filament_checked::model::protocol::ProtocolNodeId::new(attempt.index()),
        },
        CheckedProtocolTarget::Branch {
            parallel: filament_checked::model::protocol::ProtocolNodeId::new(parallel.index()),
            branch: "left".to_owned(),
        },
        CheckedProtocolTarget::CompensationTemplate { index: 0 },
    ]
    .into_iter()
    .map(|target| {
        filament_checked::construct::checked_protocol_fairness(
            "Refunds".to_owned(),
            target,
            target_kind,
            target_granularity,
        )
    })
    .collect::<Vec<_>>();
    assert_eq!(
        package
            .fairness_set_with_targets(&[], &valid_targets)
            .unwrap(),
        source
            .fairness_set_with_targets(&[], &valid_targets)
            .unwrap(),
        "package route preserves typed target identities and authored properties"
    );

    let absent = filament_checked::model::protocol::ProtocolNodeId::new(usize::MAX);
    assert!(
        fixture
            .package
            .checked()
            .protocol("Refunds")
            .unwrap()
            .controls()
            .controls()
            .iter()
            .all(|control| control.node().index() != absent.index()),
        "the negative target is genuinely absent"
    );
    for target in [
        CheckedProtocolTarget::AttemptNode { node: absent },
        CheckedProtocolTarget::Branch {
            parallel: absent,
            branch: "left".to_owned(),
        },
        CheckedProtocolTarget::CompensationTemplate { index: usize::MAX },
    ] {
        let authored = filament_checked::construct::checked_protocol_fairness(
            "Refunds".to_owned(),
            target.clone(),
            filament_semantic_value::fairness::FairnessKind::Weak,
            filament_semantic_value::fairness::FairnessGranularity::Whole,
        );
        let refusal = package
            .fairness_set_with_targets(&[], &[authored])
            .expect_err("the package route refuses the genuinely absent control target");
        assert!(
            matches!(
                &refusal,
                ProtocolFairnessError::UnknownProtocolTarget { name } if name == "Refunds"
            ),
            "{target:?}: {refusal:?}"
        );
    }
}

fn named_member<'a>(value: &'a serde_json::Value, name: &str) -> Option<&'a serde_json::Value> {
    match value {
        serde_json::Value::Object(object) => object
            .get(name)
            .or_else(|| {
                (object.get("name").and_then(serde_json::Value::as_str) == Some(name))
                    .then(|| object.get("value"))
                    .flatten()
            })
            .or_else(|| object.values().find_map(|value| named_member(value, name))),
        serde_json::Value::Array(values) => {
            values.iter().find_map(|value| named_member(value, name))
        }
        _ => None,
    }
}

fn scalar_text(value: &serde_json::Value) -> Option<&str> {
    match value {
        serde_json::Value::String(text) => Some(text),
        serde_json::Value::Object(object) => object
            .get("value")
            .and_then(scalar_text)
            .or_else(|| object.values().find_map(scalar_text)),
        serde_json::Value::Array(values) => values.iter().find_map(scalar_text),
        _ => None,
    }
}

fn registration_status<'a>(
    state: &'a serde_json::Value,
    registration: &serde_json::Value,
) -> Option<&'a str> {
    match state {
        serde_json::Value::Object(object) => {
            if object.get("key") == Some(registration) {
                return object
                    .get("value")
                    .and_then(|value| named_member(value, "status"))
                    .and_then(scalar_text);
            }
            object
                .values()
                .find_map(|value| registration_status(value, registration))
        }
        serde_json::Value::Array(values) => values
            .iter()
            .find_map(|value| registration_status(value, registration)),
        _ => None,
    }
}

/// A recovery path's wire steps and the cend successors reached after it.
type CendSuccessors = (
    Vec<serde_json::Value>,
    Vec<(ProtocolTransition, ProtocolState<Sc>)>,
);

#[derive(Debug)]
enum ProtocolWalkFailure {
    Initial(fsl_eval::simulation::protocol::ProtocolRefusal),
    Expansion(fsl_eval::simulation::ExpansionFailure),
    StateKey(fsl_eval::simulation::StateKeyError),
    StateJson(serde_json::Error),
}

/// Find the first recovery step in a bounded breadth-first walk. This visits
/// only the prefix needed by the assertion and stops after 256 unique states.
fn recovery_cend_successors(
    system: &ProtocolSystem<'_, Sc>,
) -> Result<Option<CendSuccessors>, ProtocolWalkFailure> {
    bounded_step_successors(system, StepKind::CEnd)
}

fn bounded_step_successors(
    system: &ProtocolSystem<'_, Sc>,
    kind: StepKind,
) -> Result<Option<CendSuccessors>, ProtocolWalkFailure> {
    use fsl_eval::simulation::{SubjectSystem, TransitionSystem};

    const MAX_STATES: usize = 256;
    let initial = system
        .try_initial(&mut route::root(&route::bounds()))
        .map_err(ProtocolWalkFailure::Initial)?
        .into_iter()
        .next();
    let Some(initial) = initial else {
        return Ok(None);
    };
    let (key, _) = SubjectSystem::state_key(system, &initial, &route::root(&route::bounds()))
        .map_err(ProtocolWalkFailure::StateKey)?;
    let mut queue = VecDeque::from([(initial, Vec::new())]);
    let mut visited = BTreeSet::from([key]);
    while let Some((state, prefix)) = queue.pop_front() {
        let expansion = system
            .successors(&state, &mut route::root(&route::bounds()))
            .map_err(ProtocolWalkFailure::Expansion)?;
        let cends: Vec<_> = expansion
            .successors
            .iter()
            .filter(|(transition, _)| transition.kind() == kind)
            .cloned()
            .collect();
        if !cends.is_empty() {
            return Ok(Some((prefix, cends)));
        }
        for (transition, next) in expansion.successors {
            let (key, _) = SubjectSystem::state_key(system, &next, &route::root(&route::bounds()))
                .map_err(ProtocolWalkFailure::StateKey)?;
            if visited.contains(&key) {
                continue;
            }
            if visited.len() == MAX_STATES {
                return Ok(None);
            }
            visited.insert(key);
            let Some(identity) = fsl_eval::simulation::protocol::transition_json(&transition)
            else {
                return Ok(None);
            };
            let mut path = prefix.clone();
            path.push(identity);
            queue.push_back((next, path));
        }
    }
    Ok(None)
}

/// Explore the complete small fixture, failing rather than treating a prefix
/// as a universal result if its shape changes. Permanent outcome histories
/// yield 1 + 3 + ... + 3^5 prefixes; the cap allows lifecycle steps around
/// those histories while bounding retained states and canonical keys.
fn complete_fixture_graph(
    system: &ProtocolSystem<'_, Sc>,
) -> fsl_eval::simulation::protocol::Reachable<Sc> {
    use fsl_eval::simulation::protocol::{Reachable, ReachedState};
    use fsl_eval::simulation::{SubjectSystem, TransitionSystem};

    const MAX_STATES: usize = 16_384;
    const MAX_KEY_BYTES: usize = 32 * 1024 * 1024;
    let mut states: Vec<ReachedState<Sc>> = Vec::new();
    let mut known = fsl_eval::simulation::StateKeyMap::default();
    let mut key_bytes = 0;
    for state in system
        .try_initial(&mut route::root(&route::bounds()))
        .expect("initial states settle")
    {
        let key = system
            .canonical_state_key(&state, &route::root(&route::bounds()))
            .expect("initial state key");
        let reconstruction = system
            .reconstruction(&state)
            .expect("initial state reconstruction");
        key_bytes += key.as_bytes().len();
        assert!(key_bytes <= MAX_KEY_BYTES, "fixture key budget exceeded");
        known.insert(key.clone(), states.len());
        states.push(ReachedState {
            state: Some(state),
            reconstruction,
            key,
            steps: Vec::new(),
            parent: None,
        });
    }
    let mut at = 0;
    while at < states.len() {
        let expansion = system
            .successors(
                states[at].state.as_ref().expect("fixture retains states"),
                &mut route::root(&route::bounds()),
            )
            .expect("fixture expands completely");
        for (transition, state) in expansion.successors {
            let key = system
                .canonical_state_key(&state, &route::root(&route::bounds()))
                .expect("successor state key");
            let next = if let Some(&index) = known.get(&key) {
                index
            } else {
                assert!(states.len() < MAX_STATES, "fixture state budget exceeded");
                key_bytes += key.as_bytes().len();
                assert!(key_bytes <= MAX_KEY_BYTES, "fixture key budget exceeded");
                let index = states.len();
                known.insert(key.clone(), index);
                let reconstruction = system
                    .reconstruction(&state)
                    .expect("successor state reconstruction");
                states.push(ReachedState {
                    state: Some(state),
                    reconstruction,
                    key,
                    steps: Vec::new(),
                    parent: None,
                });
                index
            };
            states[at].steps.push((transition, next));
        }
        at += 1;
    }
    Reachable { states, workers: 1 }
}

fn replay_transition_path(
    system: &ProtocolSystem<'_, Sc>,
    path: &[serde_json::Value],
) -> Result<Option<serde_json::Value>, ProtocolWalkFailure> {
    use fsl_eval::simulation::{SubjectSystem, TransitionSystem};

    let mut state = system
        .try_initial(&mut route::root(&route::bounds()))
        .map_err(ProtocolWalkFailure::Initial)?
        .into_iter()
        .next();
    let Some(mut state) = state else {
        return Ok(None);
    };
    for expected in path {
        let expansion = system
            .successors(&state, &mut route::root(&route::bounds()))
            .map_err(ProtocolWalkFailure::Expansion)?;
        let Some((_, next)) = expansion.successors.into_iter().find(|(transition, _)| {
            fsl_eval::simulation::protocol::transition_json(transition).as_ref() == Some(expected)
        }) else {
            return Ok(None);
        };
        state = next;
    }
    let (bytes, _) = system
        .state_key(&state, &route::root(&route::bounds()))
        .map_err(ProtocolWalkFailure::StateKey)?;
    serde_json::from_slice(&bytes)
        .map(Some)
        .map_err(ProtocolWalkFailure::StateJson)
}

fn unrecovered_successor<'a>(
    system: &ProtocolSystem<'_, Sc>,
    cends: &'a [(ProtocolTransition, ProtocolState<Sc>)],
) -> Result<Option<&'a (ProtocolTransition, ProtocolState<Sc>)>, ProtocolWalkFailure> {
    for cend in cends {
        let Some(record) = system
            .binder_record_json(&cend.0)
            .map_err(ProtocolWalkFailure::Expansion)?
        else {
            continue;
        };
        if named_member(&record, "bal")
            .and_then(scalar_text)
            .map(str::to_owned)
            .as_deref()
            == Some("1")
        {
            return Ok(Some(cend));
        }
    }
    Ok(None)
}

fn replace_named_scalar(value: &mut serde_json::Value, name: &str, from: &str, to: &str) -> bool {
    match value {
        serde_json::Value::Object(object) => {
            if object.get("name").and_then(serde_json::Value::as_str) == Some(name) {
                if let Some(value) = object.get_mut("value") {
                    return replace_scalar(value, from, to);
                }
            }
            object
                .values_mut()
                .any(|value| replace_named_scalar(value, name, from, to))
        }
        serde_json::Value::Array(values) => values
            .iter_mut()
            .any(|value| replace_named_scalar(value, name, from, to)),
        _ => false,
    }
}

fn replace_scalar(value: &mut serde_json::Value, from: &str, to: &str) -> bool {
    match value {
        serde_json::Value::String(text) if text == from => {
            *text = to.to_owned();
            true
        }
        serde_json::Value::Object(object) => object
            .values_mut()
            .any(|value| replace_scalar(value, from, to)),
        serde_json::Value::Array(values) => values
            .iter_mut()
            .any(|value| replace_scalar(value, from, to)),
        _ => false,
    }
}

fn maximum_attempts(
    reachable: &fsl_eval::simulation::protocol::Reachable<Sc>,
    template: &str,
) -> usize {
    fn longest(
        reachable: &fsl_eval::simulation::protocol::Reachable<Sc>,
        index: usize,
        template: &str,
        memo: &mut [Option<usize>],
        active: &mut [bool],
    ) -> usize {
        if let Some(value) = memo[index] {
            return value;
        }
        assert!(
            !active[index],
            "the finite retry fixture has no state cycle"
        );
        active[index] = true;
        let maximum = reachable.states[index]
            .steps
            .iter()
            .map(|(transition, next)| {
                let increment = usize::from(
                    matches!(
                        transition.kind(),
                        StepKind::CAttempt | StepKind::CFail | StepKind::CTimeout
                    ) && transition.template() == Some(template),
                );
                increment + longest(reachable, *next, template, memo, active)
            })
            .max()
            .unwrap_or(0);
        active[index] = false;
        memo[index] = Some(maximum);
        maximum
    }

    let mut memo = vec![None; reachable.states.len()];
    let mut active = vec![false; reachable.states.len()];
    longest(reachable, 0, template, &mut memo, &mut active)
}

#[test]
#[trace("FR-520-AC-4", "TC-1315")]
fn compensation_attempt_bound_admits_n_and_refuses_attempt_n_plus_one() {
    for bound in [1_u64, 3, 5] {
        for name in ["Refund", "Partial"] {
            let fixture = fixture_for_template(bound, None, name);
            let keys = fixture
                .package
                .checked()
                .protocol_node_keys("Refunds")
                .expect("protocol node keys");
            let read = fsl_package::read_evaluation_package(
                &fixture.package,
                fsl_semantics::library::LibraryName::new("qsl-1757").expect("package name"),
                &fixture.packages,
                fsl_package::V2ReadLimits::fixture(),
                fsl_package::EmitLimits::fixture(),
            )
            .expect("strict reader admits the protocol");
            let compensation_key = keys
                .compensations()
                .get(&0)
                .unwrap_or_else(|| panic!("compensation {name} has an emitted node"));
            let compensation = fsl_package::wire_id::structural_id(compensation_key);
            assert_eq!(
                fsl_package::protocol_view::attempts_maximum(read.admitted(), &compensation)
                    .expect("protocol view reads attempts maximum"),
                bound,
                "{name}: the read bound equals the authored count",
            );
            let system = system(&fixture);
            let reachable = complete_fixture_graph(&system);
            let template = format!("Refunds::{name}");
            assert_eq!(
                maximum_attempts(&reachable, &template),
                usize::try_from(bound).expect("test bound fits usize"),
                "{name}: exactly n dispatches are admitted across all outcomes; n+1 has no successor",
            );
            for kind in [StepKind::CAttempt, StepKind::CFail, StepKind::CTimeout] {
                assert!(
                    reachable.states.iter().flat_map(|state| &state.steps).any(
                        |(transition, _)| {
                            transition.kind() == kind
                                && transition.template() == Some(template.as_str())
                        }
                    ),
                    "{name}: the complete graph includes {kind:?}"
                );
            }
        }
    }
}

#[test]
#[trace("FSpec-FR-426-AC-1", "FSpec-FR-426-AC-9")]
fn finish_is_stepped() {
    let fixture = fixture(1);
    let system = system(&fixture);
    let (_, finishes) = bounded_step_successors(&system, StepKind::Finish)
        .expect("the bounded walk preserves a Stop")
        .expect("the bounded prefix reaches finish");
    use fsl_eval::simulation::TransitionSystem;
    assert!(
        finishes.iter().any(|(_, state)| system
            .successors(state, &mut route::root(&route::bounds()))
            .expect("finished state expands")
            .successors
            .is_empty()),
        "the prefix includes an end state after finish"
    );
}

#[test]
#[trace("FSpec-FR-427-AC-6")]
fn the_compensation_template_is_stepped() {
    let fixture = fixture_with_recovery_view(1, true);
    let system = system(&fixture);
    let (_, cends) = recovery_cend_successors(&system)
        .expect("the bounded walk preserves a Stop")
        .expect("the bounded prefix reaches cend");
    assert!(!cends.is_empty(), "an activation creates a stepped thread");
    let mut threads = BTreeMap::<_, BTreeSet<_>>::new();
    for (transition, _) in cends {
        let registration = transition.registration().expect("cend has registration");
        let thread = transition.thread().expect("cend has a compensation thread");
        threads
            .entry(registration.clone())
            .or_default()
            .insert(thread.clone());
    }
    assert!(
        threads.values().all(|threads| threads.len() == 1),
        "each activation has one compensation thread"
    );
}

#[test]
#[trace("FSpec-FR-730-AC-1", "FSpec-FR-730-AC-3", "FSpec-FR-427-AC-6")]
fn a_recovery_predicate_over_the_recovery_view_is_evaluated() {
    let fixture = fixture_with_recovery_view(1, true);
    let protocol_system = system(&fixture);
    let (mut path, cends) = recovery_cend_successors(&protocol_system)
        .expect("the bounded walk preserves a Stop")
        .expect("the fixed prefix reaches a recovery step");
    assert!(!cends.is_empty(), "the recovery predicate is evaluated");
    assert!(
        cends
            .iter()
            .all(|(transition, _)| transition.binder_record().is_some()),
        "each cend identity carries its recovery binder record"
    );
    let mut records = BTreeMap::<_, BTreeSet<String>>::new();
    for (transition, next) in &cends {
        let record = protocol_system
            .binder_record_json(transition)
            .expect("record encoding succeeds")
            .expect("recovery-view cend carries its record");
        let balance =
            scalar_text(named_member(&record, "bal").expect("the recovery record has bal"))
                .expect("bal is a bounded integer");
        use fsl_eval::simulation::SubjectSystem;
        let (bytes, _) =
            SubjectSystem::state_key(&protocol_system, next, &route::root(&route::bounds()))
                .expect("state key encodes");
        let state_key: serde_json::Value =
            serde_json::from_slice(&bytes).expect("state key is canonical JSON");
        let transition_json = fsl_eval::simulation::protocol::transition_json(transition)
            .expect("cend transition encodes");
        let registration = named_member(&transition_json, "registration")
            .expect("cend transition names its registration");
        let status = registration_status(&state_key, registration)
            .expect("registration status is in the successor state key");
        assert_eq!(
            status,
            if balance == "0" {
                "recovered"
            } else {
                "unrecovered"
            },
            "the recovery status follows bal={balance}"
        );
        records
            .entry(
                transition
                    .registration()
                    .expect("cend has registration")
                    .clone(),
            )
            .or_default()
            .insert(serde_json::to_string(&record).expect("record JSON serializes"));
    }
    assert!(!records.is_empty(), "a registered template is compensated");
    assert!(
        records.values().all(|records| records.len() == 2),
        "each cend has one successor per recovery record"
    );

    let (unrecovered, _) = unrecovered_successor(&protocol_system, &cends)
        .expect("the successor selector preserves an expansion Stop")
        .expect("bal 1 gives an unrecovered successor");
    path.push(
        fsl_eval::simulation::protocol::transition_json(unrecovered)
            .expect("cend transition encodes"),
    );
    let cend = path.last().expect("the counterexample ends at cend");
    assert_eq!(cend["step"], "cend");
    assert_eq!(
        scalar_text(named_member(&cend["record"], "bal").expect("cend carries its record")),
        Some("1"),
        "the counterexample carries the unrecovered bal 1 record"
    );

    let replay_fixture = fixture_with_recovery_view(1, true);
    let replay_system = system(&replay_fixture);
    let replayed_state = replay_transition_path(&replay_system, &path)
        .expect("replay preserves a Stop")
        .expect("the recorded cend path replays");
    let registration = named_member(cend, "registration")
        .cloned()
        .expect("cend names its registration");
    assert_eq!(
        registration_status(&replayed_state, &registration),
        Some("unrecovered"),
        "replay reproduces the unrecovered registration"
    );

    let mut changed = path;
    assert!(replace_named_scalar(
        &mut changed.last_mut().expect("cend is the final transition")["record"],
        "bal",
        "1",
        "0"
    ));
    let changed_state = replay_transition_path(&replay_system, &changed)
        .expect("replay preserves a Stop")
        .expect("the cend transition with bal 0 replays");
    assert_eq!(
        registration_status(&changed_state, &registration),
        Some("recovered"),
        "changing the carried record to bal 0 no longer reproduces the counterexample"
    );
}

#[test]
#[trace("FSpec-FR-730-AC-2", "FSpec-FR-427-AC-6")]
fn a_recovery_predicate_that_does_not_read_its_binder_binds_no_record() {
    let baseline_fixture = fixture(1);
    let baseline_system = system(&baseline_fixture);
    let (_, baseline_cends) = recovery_cend_successors(&baseline_system)
        .expect("the bounded walk preserves a Stop")
        .expect("the baseline prefix reaches a recovery step");
    let baseline_statuses: Vec<_> = baseline_cends
        .iter()
        .map(|(transition, state)| {
            let identity = fsl_eval::simulation::protocol::transition_json(transition)
                .expect("cend transition encodes");
            let registration =
                named_member(&identity, "registration").expect("cend names its registration");
            use fsl_eval::simulation::SubjectSystem;
            let (bytes, _) =
                SubjectSystem::state_key(&baseline_system, state, &route::root(&route::bounds()))
                    .expect("state key encodes");
            let state: serde_json::Value =
                serde_json::from_slice(&bytes).expect("state key is canonical JSON");
            registration_status(&state, registration)
                .expect("baseline cend records its status")
                .to_owned()
        })
        .collect();

    let fixture = fixture_with_recovery_predicate(1, Some("true"));
    let system = system(&fixture);
    let (_, cends) = recovery_cend_successors(&system)
        .expect("the bounded walk preserves a Stop")
        .expect("the no-read prefix reaches a recovery step");
    assert!(!cends.is_empty(), "the fixture reaches cend");
    assert!(
        cends
            .iter()
            .all(|(transition, _)| transition.binder_record().is_none()),
        "a no-read cend binds no recovery record"
    );
    let statuses: Vec<_> = cends
        .iter()
        .map(|(transition, state)| {
            let identity = fsl_eval::simulation::protocol::transition_json(transition)
                .expect("cend transition encodes");
            let registration =
                named_member(&identity, "registration").expect("cend names its registration");
            use fsl_eval::simulation::SubjectSystem;
            let (bytes, _) =
                SubjectSystem::state_key(&system, state, &route::root(&route::bounds()))
                    .expect("state key encodes");
            let state: serde_json::Value =
                serde_json::from_slice(&bytes).expect("state key is canonical JSON");
            registration_status(&state, registration)
                .expect("no-read cend records its status")
                .to_owned()
        })
        .collect();
    assert_eq!(
        statuses, baseline_statuses,
        "an unread binder preserves the result"
    );
}
