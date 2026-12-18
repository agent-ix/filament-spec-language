// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-880-AC-8 and FR-882-AC-6: evaluate a compiled post-test repeat whose
//! guard reads the binder produced by its body.

use std::collections::BTreeMap;
use std::num::NonZeroUsize;

use filament_exact::{Cancel, EffectiveId, OriginalDeclarationKey, ScalarLimits};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::model_subject::{ModelInstance, ModelSubject, ProtocolSubject, RoleBinding};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::protocol::{
    over_reference, ProtocolSystem, Reachable, ResolvedMemory, Sc, StepKind,
};
use fsl_eval::simulation::{Location, TransitionSystem};
use fsl_foundation::budget::Budget;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::model::observation::{document_reference, DocumentRef, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::json;

#[path = "../../../fsl-semantics/tests/support/tc1070.rs"]
#[allow(
    dead_code,
    clippy::duplicate_mod,
    reason = "the shared TC-1070 model fixture is used by sibling integration tests"
)]
mod tc1070;

const METER: ScalarLimits = ScalarLimits {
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
};

const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile p = "filament.protocol.finite-global/v1";
model M = "test/orders";
protocol Flow using p over (view: M::Node) on origin {
  role Service on M::Node;
  run sequence Main {
    repeat Poll by Service visible (ready.ready) max 2 while { ready.ready }
      sequence Body { event Ready by Service as (ready: M::Flag) { true }; }
    exhausted sequence Done { }
  }
  finish End as (outcome: Boolean) { true };
}
"#;

struct Fixture {
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    initial: DocumentRef,
}

fn fixture() -> Fixture {
    fixture_of(
        SOURCE,
        &tc1070::document(),
        json!({"total": {"integer": "5"}}),
    )
}

fn fixture_of(source: &str, document: &serde_json::Value, fields: serde_json::Value) -> Fixture {
    let domain = serde_json::to_vec(document).expect("domain fixture serializes");
    let packages =
        fsl_model_intake::package_input([domain.as_slice()]).expect("domain package admitted");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("qsl-2220", "unit.native"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("unit parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("unit forms built");
    let models = admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("domain model selected");
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "qsl-2220".to_owned(),
        unit,
        models,
        Vec::new(),
    )
    .expect("unit assembled");
    declarations
        .profile_selections
        .retain(|selection| selection.selection.alias != "p");
    declarations.protocol_profile = None;
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("protocol checks: {refusals:?}")),
    );

    let bytes = serde_json::to_vec(&json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "qsl-2220-repeat"},
        "observation": "current",
        "model": {"identity": tc1070::model::PACKAGE},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{
            "population": tc1070::model::id("nodes"),
            "complete": true,
            "objects": [{
                "key": "node-1",
                "type": tc1070::model::id("Node"),
                "fields": fields
            }]
        }]
    }))
    .expect("snapshot serializes");
    let snapshot_identity = document_reference(&bytes).expect("snapshot identity");
    let initial = DocumentRef {
        authority: "test".to_owned(),
        identity: "qsl-2220-repeat".to_owned(),
    };
    Fixture {
        package,
        packages,
        snapshots: BTreeMap::from([(snapshot_identity, bytes)]),
        initial,
    }
}

fn simulation(fixture: &Fixture) -> (ModelSimulationRequest<'_>, ModelInstance) {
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
            meter: METER,
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let over = ModelInstance {
        population,
        key: "node-1".to_owned(),
    };
    (request, over)
}

fn system(fixture: &Fixture) -> ProtocolSystem<'_, Sc> {
    let (request, over) = simulation(fixture);
    let model = ModelSystem::new(request.clone()).expect("model subject built");
    let protocol = fixture
        .package
        .checked()
        .protocol("Flow")
        .expect("protocol");
    let subject = ProtocolSubject {
        model: ModelSubject {
            simulation: request,
            proof_bounds: Vec::new(),
        },
        protocol: "Flow".to_owned(),
        over,
        roles: vec![RoleBinding {
            role: "Service".to_owned(),
            model: tc1070::model::PACKAGE.to_owned(),
        }],
        capacities: Vec::new(),
        memory: ResolvedMemory::resolve(protocol, &[]).expect("SC memory selected"),
    };
    ProtocolSystem::new(model, &subject, Sc).expect("protocol subject built")
}

#[trace("FR-520-AC-7", "FR-533-AC-9")]
#[test]
fn accounting_repeated_protocol_slots_share_the_item_work() {
    let source = SOURCE.replace(
        "as (ready: M::Flag) { true }",
        "as (ready: M::Flag) { view.total + 1 > view.total }",
    );
    let fixture = fixture_of(
        &source,
        &tc1070::document(),
        json!({"total": {"integer": "5"}}),
    );
    let system = system(&fixture);
    let state = system.initial_iter().next().unwrap().unwrap();
    let spent = || system.slot_work_for_test();
    let before = spent();
    let expand = || {
        let expanded = system.successors(&state).unwrap();
        assert!(expanded
            .successors
            .iter()
            .any(|(transition, _)| transition.kind() == StepKind::Event));
    };
    expand();
    let first = spent();
    assert!(first > before, "the fixture reaches a paid protocol slot");
    expand();
    let second = spent();
    assert_eq!(second - first, first - before);
    expand();
    assert_eq!(spent() - second, second - first);

    let first_call_work = first - before;
    let mut one_call = METER;
    one_call.work_units = first_call_work;
    let budget = Budget::from_settings(
        &fsl_foundation::IntakeLimits::default(),
        one_call,
        &Cancel::new(),
    );
    let limited = system(&fixture).with_slot_budget(&budget);
    let limited_state = limited.initial_iter().next().unwrap().unwrap();
    let admitted = limited.successors(&limited_state).expect("the paid slot fits");
    assert!(admitted
        .successors
        .iter()
        .any(|(transition, _)| transition.kind() == StepKind::Event));
    assert_eq!(budget.work_scope().consumed_work(), first_call_work);
    let denied = limited.successors(&limited_state);
    assert!(match denied {
        Err(_) => true,
        Ok(expanded) => !expanded
            .successors
            .iter()
            .any(|(transition, _)| transition.kind() == StepKind::Event),
    });
    assert_eq!(budget.work_scope().consumed_work(), first_call_work);
}

fn terminal_event_paths(reachable: &Reachable<Sc>) -> Vec<Vec<String>> {
    fn visit(
        reachable: &Reachable<Sc>,
        at: usize,
        prefix: &mut Vec<String>,
        paths: &mut Vec<Vec<String>>,
    ) {
        let state = &reachable.states[at];
        if state.steps.is_empty() {
            paths.push(prefix.clone());
            return;
        }
        for (transition, next) in &state.steps {
            let named = match transition.kind() {
                StepKind::Event | StepKind::Finish => transition
                    .node()
                    .and_then(|node| node.rsplit('/').next())
                    .map(str::to_owned),
                _ => None,
            };
            let tracked = named.is_some();
            if let Some(name) = named {
                prefix.push(name);
            }
            visit(reachable, *next, prefix, paths);
            if tracked {
                prefix.pop();
            }
        }
    }

    let mut paths = Vec::new();
    visit(reachable, 0, &mut Vec::new(), &mut paths);
    paths
}

/// FR-880-AC-8 / FR-882-AC-6: exploration enters the body before evaluating
/// the post-test guard, then repeats only when the latest body binder is true.
#[trace("FR-880-AC-8", "FR-882-AC-6", "TC-2506")]
#[test]
fn the_newly_compiled_forms_are_explored() {
    let fixture = fixture();
    let system = system(&fixture);
    let reachable = system
        .reachable(
            NonZeroUsize::new(1).expect("one worker"),
            fsl_eval::simulation::ExplorationLimits::default().max_states,
        )
        .expect("finite repeat exploration completes");
    let paths = terminal_event_paths(&reachable);
    assert!(
        paths
            .iter()
            .any(|steps| steps.iter().filter(|name| *name == "Ready").count() == 1),
        "a false latest binder exits after one body pass: {paths:?}"
    );
    assert!(
        paths
            .iter()
            .any(|steps| steps.iter().filter(|name| *name == "Ready").count() == 2),
        "a true latest binder permits the second pass: {paths:?}"
    );
    assert!(
        reachable.states.iter().any(|state| state.steps.is_empty()),
        "the finite exploration settles after the repeat"
    );
}

/// FR-125 "Instancing": the reference a protocol's `over (view: M::Base)`
/// binds at the key `node-1` has the type of the admitted record, `Node`.
#[trace("TC-520", "FR-125-AC-9", "FR-940-AC-61")]
#[test]
fn a_protocol_over_binding_names_the_admitted_member_type() {
    let fixture = base_fixture(SOURCE);
    let (request, over) = simulation(&fixture);
    let model = ModelSystem::new(request.clone()).expect("the genuine protocol subject admits");
    let protocol = request
        .input
        .evaluator
        .protocol("Flow")
        .expect("the checked protocol exists");
    let binder = protocol
        .slots()
        .scopes()
        .binders()
        .first()
        .expect("the over binder exists");
    let instances = model
        .instances(binder.value_type())
        .expect("the original over domain reads");
    assert!(
        instances.contains(&over),
        "the selected binding belongs to the original domain: {instances:?}"
    );
    let filament_exact::ValueType::Reference(declared) = &binder.value_type() else {
        panic!("a reference over binder");
    };
    model
        .written_reference(declared.clone(), &over)
        .expect("the original admitted subtype reference writes");
    let reference = over_reference(request, "Flow", &over).expect("the instance binds");

    assert_eq!(
        reference.object_type(),
        &EffectiveId::new(
            None,
            OriginalDeclarationKey::new(tc1070::model::PACKAGE, tc1070::model::id("Node")),
        )
    );
}

/// [`fixture`] with `Node` extending a `Base` that declares `tag`, and the
/// protocol of `source` over `M::Base`.
fn base_fixture(source: &str) -> Fixture {
    let mut document = tc1070::document();
    let types = document["types"].as_array_mut().expect("types");
    let node_id = serde_json::Value::from(tc1070::model::id("Node"));
    let node = types
        .iter_mut()
        .find(|declared| declared["identity"] == node_id)
        .expect("Node is declared");
    node["supertypes"] = json!([tc1070::model::id("Base")]);
    let mut base = node.clone();
    base["identity"] = json!(tc1070::model::id("Base"));
    base["displayName"] = json!("Base");
    base["supertypes"] = json!([]);
    base["identityFields"] = json!([tc1070::model::id("Base/tag")]);
    base["fields"] = json!([tc1070::model::field(
        "Base",
        "tag",
        &tc1070::model::id("Total")
    )]);
    base["operations"] = json!([]);
    base["relationships"] = json!([]);
    base["origin"] = tc1070::model::origin("Base");
    types.push(base);
    // A role takes a type its population names, so every population names
    // `Base` too.
    for population in document["populations"].as_array_mut().expect("populations") {
        population["members"]
            .as_array_mut()
            .expect("members")
            .push(json!(tc1070::model::id("Base")));
    }
    let source = source.replace("over (view: M::Node)", "over (view: M::Base)");
    fixture_of(
        &source,
        &document,
        json!({"total": {"integer": "5"}, "tag": {"integer": "1"}}),
    )
}

/// FR-125 "Instancing": a replicated role over `M::Base` holds the admitted
/// `Node` reference, so `w = view` holds for the `over` object and the
/// role's footprint covers a field read of that reference.
#[trace("TC-520")]
#[test]
fn a_replicated_role_object_is_the_over_binding() {
    let source = SOURCE.replace(
        "  role Service on M::Node;\n",
        "  role Service on M::Node;\n  \
         role w each M::Base from nodes max 1 lifetime until(w = view and w.tag = 1);\n",
    );
    let fixture = base_fixture(&source);
    let system = system(&fixture);
    let reachable = system
        .reachable(
            NonZeroUsize::new(1).expect("one worker"),
            fsl_eval::simulation::ExplorationLimits::default().max_states,
        )
        .expect("finite exploration completes");
    let admitted = EffectiveId::new(
        None,
        OriginalDeclarationKey::new(tc1070::model::PACKAGE, tc1070::model::id("Node")),
    );
    let (state, retire) = reachable
        .states
        .iter()
        .enumerate()
        .find_map(|(index, state)| {
            state
                .steps
                .iter()
                .find(|(step, _)| step.kind() == StepKind::Retire)
                .map(|(step, _)| (index, step))
        })
        .expect("`w = view` holds, so the spawned object retires");
    let state = reachable
        .state_at(&system, state)
        .expect("the retire state replays from its parent path");
    let footprint = system
        .footprint(&state, retire)
        .expect("the retire step has a footprint");
    // The footprint of a read through `w` lists the field of the admitted
    // reference, so it covers the reference the role holds.
    assert!(
        footprint.enabling.iter().any(|location| matches!(
            location,
            Location::Field { object, .. } if *object.object_type() == admitted
        )),
        "{footprint:?}"
    );
}
