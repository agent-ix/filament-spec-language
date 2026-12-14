// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine compiler/package inputs for origin recording lifecycle fixtures.

mod await_window;
mod clocks;
mod closed_public;
mod corpus;
mod lifecycle;
mod monitor_stream;
mod raw_replay;
mod transport;

use crate::fill::CellStarts as _;
use std::path::Path;
use std::sync::{Arc, Mutex};

use filament_contract_model::NativeJoinBudget;
use filament_exact::{Cancel, FieldValue, NodeKey, Value as NativeValue};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelSystem, PackageModelInput, ReferenceBudget};
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, ResolvedMemory, Sc, Status, StepKind,
};
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use fsl_package::{AnalysisView, BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{package_selection, request_over, Workspace, HANDOFF};

// This supplied runtime identity is independent of all native ordinals.
const EXECUTION_INSTANCE: &[u8] = b"w-1";

const PAY: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.timed/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
record Attempt { n: Int[0,0]; }
record Recovery { bal: Int[0,1]; }
pre IncPre using v on M::Cell::inc { self.v < 3 }
post IncPost using v on M::Cell::inc { self.v - pre(self.v) = 1 }
pre DecPre using v on M::Cell::dec { self.v >= 1 }
post DecPost using v on M::Cell::dec { pre(self.v) - self.v = 1 }
protocol Pay using pp over (k: M::Cell) on origin {
role w on M::Cell;
compensate Refund for Main::Paid as (fwd: M::Cell)
by w on M::Cell::dec using t0 clock "c" {
activate first (f: Boolean) when { f } { }
within [0,10];
attempts 2 of Attempt;
retry (earlier: Attempt, later: Attempt) { true };
commit never;
recover (r: Recovery) { r.bal = 0 };
}
run sequence Main {
attempt C by w on M::Cell::inc contracts [IncPre, IncPost] as (charged: Boolean) { true };
effect Paid of Main::C as (pd: M::Cell) { true };
event Fail by w as (failed: Boolean) { true };
}
finish Done as (d: Boolean) { d };
}
"#;

fn with_routes(inspect: impl Fn(&ProtocolSystem<'_, Sc>)) {
    with_fixture_routes(|_, _, system, _, _, _| inspect(system));
}

fn original_controls() -> (ReferenceBudget, Cancel) {
    (
        (
            Arc::new(Mutex::new(NativeJoinBudget::new(
                1_000_000_000,
                1_000_000_000,
            ))),
            IdentityLimits {
                input_bytes: 8_000_000,
            },
        ),
        Cancel::new(),
    )
}

#[derive(Clone, Copy)]
pub(super) enum FixtureModel {
    Fill,
    Litmus,
}

enum FixtureDocuments {
    Fill(
        crate::shared_world::ModelDocuments,
        fsl_semantics::model::observation::DocumentRef,
    ),
    Litmus(crate::litmus::Documents),
}

impl FixtureDocuments {
    fn new(model: FixtureModel) -> Self {
        match model {
            FixtureModel::Fill => {
                let mut documents = crate::fill::documents();
                let initial = documents.start("pay-start", &[("c", 0)]);
                Self::Fill(documents, initial)
            }
            FixtureModel::Litmus => Self::Litmus(crate::litmus::Documents::new()),
        }
    }
    fn model_document(&self) -> Vec<u8> {
        match self {
            Self::Fill(..) => crate::fill::document(),
            Self::Litmus(_) => crate::litmus::document(),
        }
    }
    fn snapshots(&self) -> &fsl_semantics::model::observation::DocumentProvision {
        match self {
            Self::Fill(documents, _) => &documents.snapshots,
            Self::Litmus(documents) => &documents.snapshots,
        }
    }
    fn packages(&self) -> &fsl_semantics::model::intake::ModelPackageInput {
        match self {
            Self::Fill(documents, _) => &documents.packages,
            Self::Litmus(documents) => &documents.packages,
        }
    }
    fn set_packages(&mut self, packages: fsl_semantics::model::intake::ModelPackageInput) {
        match self {
            Self::Fill(documents, _) => documents.packages = packages,
            Self::Litmus(documents) => documents.packages = packages,
        }
    }
    fn subject<'a>(
        &'a self,
        checked: &'a fsl_package::CheckedPackage,
        protocol: &str,
    ) -> fsl_eval::model_subject::ProtocolSubject<'a> {
        let mut subject = match self {
            Self::Fill(documents, initial) => {
                crate::fill::subject(checked, documents, vec![initial.clone()], protocol, "c")
            }
            Self::Litmus(documents) => documents.subject(checked, protocol, &[]),
        };
        let model = match self {
            Self::Fill(..) => "test/fill",
            Self::Litmus(_) => "test/litmus",
        };
        subject.roles = checked
            .checked()
            .protocol(protocol)
            .expect("actual checked protocol")
            .roles()
            .iter()
            .map(|role| fsl_eval::model_subject::RoleBinding {
                role: role.name().to_owned(),
                model: model.to_owned(),
            })
            .collect();
        subject
    }
}

pub(super) fn with_fixture_routes(
    inspect: impl Fn(&str, &Workspace, &ProtocolSystem<'_, Sc>, &ReferenceBudget, &Cancel, &NodeKey),
) {
    with_fixture_routes_for(
        PAY,
        "Pay",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, workspace, system, budget, cancel, definitions| {
            inspect(
                route,
                workspace,
                system,
                budget,
                cancel,
                definitions.get(&0).expect("the declared Refund definition"),
            );
        },
    );
}

pub(super) fn with_fixture_routes_for(
    source_text: &str,
    protocol: &str,
    model: FixtureModel,
    clock: Option<(&str, &str)>,
    inspect: impl Fn(
        &str,
        &Workspace,
        &ProtocolSystem<'_, Sc>,
        &ReferenceBudget,
        &Cancel,
        &std::collections::BTreeMap<usize, NodeKey>,
    ),
) {
    with_fixture_routes_and_subject_for(
        source_text,
        protocol,
        model,
        clock,
        |route, workspace, system, budget, cancel, definitions, _subject, _expected_owner| {
            inspect(route, workspace, system, budget, cancel, definitions);
        },
    );
}

pub(super) fn with_fixture_routes_and_subject_for(
    source_text: &str,
    protocol: &str,
    model: FixtureModel,
    clock: Option<(&str, &str)>,
    inspect: impl Fn(
        &str,
        &Workspace,
        &ProtocolSystem<'_, Sc>,
        &ReferenceBudget,
        &Cancel,
        &std::collections::BTreeMap<usize, NodeKey>,
        &fsl_eval::model_subject::ProtocolSubject<'_>,
        &fsl_package::CheckedPackage,
    ),
) {
    with_fixture_routes_and_unbound_subject_for(
        source_text,
        protocol,
        model,
        clock,
        inspect,
        |_, _, _| {},
    );
}

pub(super) fn with_fixture_routes_and_unbound_subject_for(
    source_text: &str,
    protocol: &str,
    model: FixtureModel,
    clock: Option<(&str, &str)>,
    inspect: impl Fn(
        &str,
        &Workspace,
        &ProtocolSystem<'_, Sc>,
        &ReferenceBudget,
        &Cancel,
        &std::collections::BTreeMap<usize, NodeKey>,
        &fsl_eval::model_subject::ProtocolSubject<'_>,
        &fsl_package::CheckedPackage,
    ),
    inspect_unbound_package: impl Fn(
        &fsl_eval::model_subject::ProtocolSubject<'_>,
        &fsl_package::CheckedPackage,
        &Cancel,
    ),
) {
    let ws = Workspace::new("recording-origin-handoff");
    let mut documents = FixtureDocuments::new(model);
    let roles = match model {
        FixtureModel::Fill => json!({"w": {"type": "model-binding", "selection": "test/fill"}}),
        FixtureModel::Litmus => json!({
            "Buyer": {"type": "model-binding", "selection": "test/litmus"},
            "Seller": {"type": "model-binding", "selection": "test/litmus"}}),
    };
    let (population, over) = match model {
        FixtureModel::Fill => ("ix://test/fill/cells", "c"),
        FixtureModel::Litmus => ("ix://test/litmus/cores", "core"),
    };
    let mut options = json!({"subject": {"protocol": {"protocol": protocol,
        "over": {"reference": {"population": population, "key": over}}, "roles": roles}},
        "items": [{"claim": protocol, "kind": "global-conformance",
            "execution_instance": {"authority": "test/workflow", "kind": "workflow-instance",
                "identity": EXECUTION_INSTANCE}}]});
    if let Some((name, unit)) = clock {
        options["clocks"] = json!({});
        options["clocks"][name] = json!({"kind": "timed", "unit": unit});
    }
    let path = request_over(
        &ws,
        source_text,
        &documents.model_document(),
        &documents.snapshots().values().cloned().collect::<Vec<_>>(),
        options,
    );
    let request: Value = serde_json::from_slice(&std::fs::read(path).expect("source request"))
        .expect("source request JSON");
    let (package_request, package_bytes) = package_selection(&ws, &request["request"]);
    assert!(package_request.get("program").is_none());
    ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": package_request})
            .to_string()
            .as_bytes(),
    );
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("the real compiler handoff recompiles and admits");
    assert_eq!(
        package_bytes,
        std::fs::read(ws.path("handoff/checked-package.json")).expect("emitted package")
    );
    documents.set_packages(compiled.packages().clone());
    let protocol_keys = compiled
        .checked()
        .checked()
        .protocol_node_keys(protocol)
        .expect("original checked protocol keys");
    let definitions = protocol_keys.compensations();
    let (source_budget, source_cancel) = original_controls();
    let mut source = documents.subject(compiled.checked(), protocol);
    source.model.simulation.input = source
        .model
        .simulation
        .input
        .clone()
        .with_reference_budget(Arc::clone(&source_budget.0), source_budget.1);
    let source_model = ModelSystem::new(source.model.simulation.clone()).expect("source model");
    source_model.cancel_plan_with(&source_cancel);
    let source_system = ProtocolSystem::new(source_model, &source, Sc)
        .expect("source protocol")
        .with_identity_limits(source_budget.1);
    inspect(
        "source",
        &ws,
        &source_system,
        &source_budget,
        &source_cancel,
        definitions,
        &source,
        compiled.checked(),
    );

    let emission = fsl_package::emit(
        compiled.checked(),
        &fsl_package::EmitRequest {
            temporal_selections: Some(compiled.sources().temporal_selections()),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        }
        .through_original_operation(),
    )
    .expect("actual checked source emission");
    let identities = fsl_package::identity_rows(
        &emission,
        compiled.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("owner-produced identity rows");
    let equality = fsl_package::equality_witness(
        &emission,
        compiled.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("owner-produced equality witness");
    let bare = BarePackage::new(compiled.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("admitted original package supply");
    let input = PackageModelInput::of(
        &bare,
        documents.packages(),
        source.model.simulation.limits.normalization,
    )
    .expect("package model input");
    let mut package = documents.subject(compiled.checked(), protocol);
    let (package_budget, package_cancel) = original_controls();
    package.model.simulation.input = input
        .input()
        .with_reference_budget(Arc::clone(&package_budget.0), package_budget.1);
    package.memory = ResolvedMemory::resolve_package(
        &bare
            .protocol_execution_named(protocol)
            .expect("package protocol selection")
            .expect("Pay"),
        &[],
    )
    .expect("package memory");
    assert!(package.model.simulation.source_package().is_none());
    std::fs::remove_file(ws.path("program.fsl"))
        .expect("remove original source before package execution");
    std::fs::remove_dir_all(ws.path("handoff/sources"))
        .expect("remove retained source before package execution");
    let package_model = ModelSystem::new(package.model.simulation.clone()).expect("package model");
    package_model.cancel_plan_with(&package_cancel);
    let package_system = ProtocolSystem::new_package(package_model, &package, Sc)
        .expect("package protocol")
        .with_identity_limits(package_budget.1);
    inspect(
        "package",
        &ws,
        &package_system,
        &package_budget,
        &package_cancel,
        definitions,
        &package,
        compiled.checked(),
    );
    // The actual native borrow ends before this same owned subject enters the
    // legitimate raw-package caller mode without an invocation allowance.
    drop(package_system);
    package.model.simulation.input = input.input();
    inspect_unbound_package(&package, compiled.checked(), &package_cancel);
}

#[trace("FR-207-AC-1")]
#[test]
fn origin_empty_initial_selector_is_enumerated_on_source_and_package() {
    with_routes(|system| {
        let initials = system
            .initial_iter()
            .enumerate()
            .map(|(selector, state)| (selector, state.expect("authentic initial state")))
            .collect::<Vec<_>>();
        assert_eq!(initials.len(), 1, "one supplied initial model snapshot");
        let (selector, initial) = &initials[0];
        assert_eq!(*selector, 0);
        assert!(
            initial.has_live_instance(),
            "origin activation belongs to the initial state"
        );
        let (expansion, cut) = system
            .successors_bounded(initial)
            .expect("initial successors");
        assert_eq!(
            cut,
            Default::default(),
            "the genuine initial expansion is complete"
        );
        assert!(expansion
            .successors
            .iter()
            .any(|(step, _)| step.kind() == StepKind::Attempt));
        assert!(!expansion
            .successors
            .iter()
            .any(|(step, _)| matches!(step.kind(), StepKind::CAttempt | StepKind::CEnd)));
    });
}

#[trace("FR-207-AC-1")]
#[test]
fn origin_compensation_path_is_enumerated_on_source_and_package() {
    with_routes(|system| {
        let initial = system
            .initial_iter()
            .next()
            .expect("initial selector")
            .expect("initial state");
        let mut states = vec![initial];
        for kind in [
            StepKind::Attempt,
            StepKind::Event,
            StepKind::Event,
            StepKind::CAttempt,
            StepKind::CEnd,
        ] {
            let mut next_states = Vec::new();
            for state in states {
                let (expansion, cut) = system
                    .successors_bounded(&state)
                    .expect("bounded genuine successors");
                assert_eq!(
                    cut,
                    Default::default(),
                    "the fixture must not hide incomplete expansion"
                );
                for (step, next) in expansion.successors {
                    if step.kind() == kind {
                        if kind == StepKind::CAttempt {
                            assert_eq!(step.compensation_outcome(), Some("successful"));
                        }
                        next_states.push(next);
                    }
                }
            }
            assert!(
                !next_states.is_empty(),
                "the authored Pay path has an enabled {kind:?}"
            );
            states = next_states;
        }
    });
}

#[derive(Clone, Copy)]
pub(super) enum FinalCheckpoint {
    Activated,
    Recovered,
    Unrecovered,
}

impl FinalCheckpoint {
    fn summary(self) -> &'static str {
        match self {
            Self::Activated => "pending",
            Self::Recovered => "recovered",
            Self::Unrecovered => "unrecovered",
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Activated => "activated-live",
            Self::Recovered => "recovered",
            Self::Unrecovered => "unrecovered",
        }
    }

    fn balance(self) -> Option<&'static str> {
        match self {
            Self::Activated => None,
            Self::Recovered => Some("0"),
            Self::Unrecovered => Some("1"),
        }
    }
}

pub(super) fn advance(
    system: &ProtocolSystem<'_, Sc>,
    state: &ProtocolState<Sc>,
    select: impl Fn(&ProtocolTransition) -> bool,
) -> (ProtocolTransition, ProtocolState<Sc>) {
    let (expansion, cut) = system
        .successors_bounded(state)
        .expect("genuine bounded expansion");
    assert_eq!(cut, Default::default(), "no hidden method-bound cut");
    assert!(
        expansion.findings.is_empty(),
        "the authored path has no model findings"
    );
    let mut selected = expansion
        .successors
        .into_iter()
        .filter(|(step, _)| select(step));
    let next = selected
        .next()
        .expect("the authored action is genuinely enabled");
    assert!(
        selected.next().is_none(),
        "the authored record selects one physical action"
    );
    next
}

pub(super) fn raw_step(
    system: &ProtocolSystem<'_, Sc>,
    transition: &ProtocolTransition,
    next: &ProtocolState<Sc>,
) -> Value {
    let key = system
        .encoded_state_key(next, system.identity_limits())
        .expect("original native concrete post-state writer");
    let mut raw = json!({
        "transition": fsl_replay::shared_wire::protocol_transition_wire(transition)
            .expect("original native transition writer"),
        "post_state": fsl_replay::shared_wire::StateLocus::from(&key),
    });
    if let Some(send) = transition.send_record() {
        raw["send_record"] = fsl_replay::shared_wire::protocol_send_record_wire(send)
            .expect("original native send record writer");
    }
    raw
}

fn authored_observation(kind: &str, node: &str, keys: Value) -> Value {
    json!({"kind": kind, "node": node, "role": "w",
        "instance": {"authority": "test/workflow", "kind": "workflow-instance", "identity": EXECUTION_INSTANCE},
        "keys": keys})
}

fn copy_inputs(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("input destination");
    for entry in std::fs::read_dir(from).expect("real handoff directory") {
        let entry = entry.expect("handoff member");
        let destination = to.join(entry.file_name());
        if entry.file_type().expect("handoff member type").is_dir() {
            copy_inputs(&entry.path(), &destination);
        } else {
            std::fs::copy(entry.path(), destination).expect("retain original handoff bytes");
        }
    }
}

pub(super) fn authored_checkpoint(
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    definition: &NodeKey,
    final_checkpoint: FinalCheckpoint,
) -> Value {
    authored_checkpoint_with_retry(system, budget, cancel, definition, final_checkpoint, false)
}

pub(super) fn authored_retry_checkpoint(
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    definition: &NodeKey,
) -> Value {
    authored_checkpoint_with_retry(
        system,
        budget,
        cancel,
        definition,
        FinalCheckpoint::Recovered,
        true,
    )
}

fn authored_checkpoint_with_retry(
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    definition: &NodeKey,
    final_checkpoint: FinalCheckpoint,
    retry_failed_first: bool,
) -> Value {
    let (selector, mut state) = system
        .initial_iter()
        .enumerate()
        .next()
        .map(|(selector, initial)| (selector, initial.expect("authentic initial state")))
        .expect("an enumerated initial selector");
    let mut instances = system.recording_instances(&state);
    let native_instance = instances.next().expect("the one genuine origin instance");
    assert!(instances.next().is_none());
    drop(instances);
    let mut prefix = Vec::new();
    let mut bindings = Vec::new();
    let mut observations = Vec::new();

    let (charge, next) = advance(system, &state, |step| step.kind() == StepKind::Attempt);
    assert!(
        charge.binder_record().is_none(),
        "inc has no result; no Boolean is supplied for its unused binder"
    );
    let mut observation =
        authored_observation("attempt", "Pay::Main::C", json!({"attempt": "charge-1"}));
    observation["outcome"] = json!("successful");
    observations.push(observation);
    bindings.push(json!({"observation": 0, "transition": prefix.len()}));
    prefix.push(raw_step(system, &charge, &next));
    state = next;

    let (paid, next) = advance(system, &state, |step| step.business_effect().is_some());
    let effect = paid.business_effect().expect("actual business effect");
    assert_eq!(effect.instance(), native_instance);
    let occurrence_path: Value = serde_json::from_slice(
        &filament_canonical::to_vec(effect.path(), filament_canonical::Limits::new(8_000_000))
            .expect("original native thread-path encoder"),
    )
    .expect("encoded thread path JSON");
    let mut observation = authored_observation(
        "effect",
        "Pay::Main::Paid",
        json!({"business_effect": "effect-1", "attempt": "charge-1", "registration": "registration-1"}),
    );
    observation["record"] =
        json!({"reference": {"population": "ix://test/fill/cells", "key": "c"}});
    observation["occurrence"] = json!({"path": occurrence_path, "ordinal": effect.ordinal()});
    observations.push(observation);
    bindings.push(json!({"observation": 1, "transition": prefix.len()}));
    prefix.push(raw_step(system, &paid, &next));
    state = next;
    let registrations = system
        .recording_registrations(&state, native_instance)
        .expect("actual live origin instance")
        .collect::<Result<Vec<_>, _>>()
        .expect("native registration views");
    assert_eq!(registrations.len(), 1);
    assert_eq!(registrations[0].status(), Status::Registered);
    assert_eq!(registrations[0].thread(), effect.path());
    assert_eq!(registrations[0].effect_node(), effect.node());
    drop(registrations);

    let (fail, next) = advance(system, &state, |step| {
        step.kind() == StepKind::Event
            && matches!(step.binder_record(), Some(NativeValue::Boolean(true)))
    });
    let mut observation = authored_observation("event", "Pay::Main::Fail", json!({}));
    observation["record"] = json!(true);
    observations.push(observation);
    bindings.push(json!({"observation": 2, "transition": prefix.len()}));
    let mut activation = authored_observation(
        "activate",
        "Pay::Main::Paid",
        json!({"registration": "registration-1"}),
    );
    activation["evidence"] = json!({"trigger": 2, "checkpoint": prefix.len() + 1});
    observations.push(activation);
    bindings.push(json!({"observation": 3, "transition": prefix.len()}));
    prefix.push(raw_step(system, &fail, &next));
    state = next;

    let mut recovery_observation = None;
    if retry_failed_first {
        let (failed, next) = advance(system, &state, |step| step.kind() == StepKind::CFail);
        assert_eq!(failed.compensation_outcome(), Some("failed"));
        let mut observation = authored_observation(
            "compensation-attempt",
            "Pay::Main::Paid",
            json!({"compensation_attempt": "a-1", "registration": "registration-1"}),
        );
        observation["record"] = json!({"n": 0});
        observation["outcome"] = json!("failed");
        observation["clocks"] = json!({"c": "1"});
        let at = observations.len();
        observations.push(observation);
        bindings.push(json!({"observation": at, "transition": prefix.len()}));
        prefix.push(raw_step(system, &failed, &next));
        state = next;
    }
    if let Some(balance) = final_checkpoint.balance() {
        let (attempt, next) = advance(system, &state, |step| step.kind() == StepKind::CAttempt);
        assert_eq!(attempt.compensation_outcome(), Some("successful"));
        let raw = raw_step(system, &attempt, &next);
        assert_eq!(raw["transition"]["record"]["type"], "record");
        assert_eq!(
            raw["transition"]["record"]["fields"],
            json!([{"name": "n", "value": {"type": "integer", "value": "0"}}]),
            "the real Enc record is the independently authored single n=0 attempt"
        );
        let mut observation = authored_observation(
            "compensation-attempt",
            "Pay::Main::Paid",
            json!({"compensation_attempt": "a-1", "registration": "registration-1"}),
        );
        if retry_failed_first {
            observation["keys"]["compensation_attempt"] = json!("a-2");
            observation["keys"]["retry_of"] = json!("a-1");
        }
        observation["record"] = json!({"n": 0});
        observation["outcome"] = json!("successful");
        observation["clocks"] = json!({"c": "1"});
        let at = observations.len();
        observations.push(observation);
        bindings.push(json!({"observation": at, "transition": prefix.len()}));
        prefix.push(raw);
        state = next;

        let (completion, next) = advance(system, &state, |step| {
            step.kind() == StepKind::CEnd
                && matches!(step.binder_record(), Some(NativeValue::Composite(record))
                if matches!(record.slots(), [FieldValue::Present(NativeValue::Integer(actual))]
                    if actual.to_string() == balance))
        });
        let mut recovery = authored_observation(
            "recovery",
            "Pay::Main::Paid",
            json!({"registration": "registration-1"}),
        );
        recovery["record"] = match final_checkpoint {
            FinalCheckpoint::Recovered => json!({"bal": 0}),
            FinalCheckpoint::Unrecovered => json!({"bal": 1}),
            FinalCheckpoint::Activated => unreachable!("activated checkpoints have no cend"),
        };
        recovery["outcome"] = json!(match final_checkpoint {
            FinalCheckpoint::Recovered => "successful",
            FinalCheckpoint::Unrecovered => "failed",
            FinalCheckpoint::Activated =>
                unreachable!("activated checkpoints have no completion label"),
        });
        recovery["evidence"] = json!({"checkpoint": prefix.len() + 1});
        let at = observations.len();
        recovery_observation = Some(at);
        observations.push(recovery);
        bindings.push(json!({"observation": at, "transition": prefix.len()}));
        prefix.push(raw_step(system, &completion, &next));
        state = next;
    }

    let steps = prefix
        .iter()
        .enumerate()
        .map(|(at, step)| {
            fsl_replay::read_protocol_step(step, &format!("/lifecycle/prefix/{at}"))
                .expect("the original shared raw-step reader")
        })
        .collect::<Vec<_>>();
    let expected_status = match final_checkpoint {
        FinalCheckpoint::Activated => Status::Activated,
        FinalCheckpoint::Recovered => Status::Recovered,
        FinalCheckpoint::Unrecovered => Status::Unrecovered,
    };
    let expected_summary = final_checkpoint.summary();
    let definition = fsl_engine_protocol::protocol_analysis::with_producer_native_protocol_prefix(
        system,
        budget,
        selector,
        &steps,
        cancel,
        |verified| {
            assert_eq!(verified.len(), prefix.len());
            let final_state = verified
                .checkpoint(prefix.len())
                .expect("the exact final checkpoint");
            let rows = system
                .recording_registrations(final_state, native_instance)
                .expect("genuine origin lifetime")
                .collect::<Result<Vec<_>, _>>()
                .expect("native registration view");
            assert_eq!(rows.len(), 1);
            assert_eq!(rows[0].status(), expected_status);
            if retry_failed_first {
                let attempts = rows[0].attempts().collect::<Vec<_>>();
                assert_eq!(attempts.len(), 2);
                assert_eq!(attempts[0].retry_of(), None);
                assert_eq!(
                    attempts[1].retry_of(),
                    Some(1),
                    "native predecessor is one-based"
                );
            }
            assert_eq!(
                rows[0].live_compensation_threads().count(),
                usize::from(matches!(final_checkpoint, FinalCheckpoint::Activated))
            );
            assert_eq!(
                system.recording_recovery_summary(final_state, native_instance),
                Some(expected_summary)
            );
            assert_eq!(
                verified
                    .business_effect_path_matches(1, &observations[1]["occurrence"]["path"])
                    .expect("original funded BEO path comparison"),
                Some(true)
            );
            verified
                .node_key_json(definition)
                .expect("original funded structural writer for the actual checked compensation key")
        },
    )
    .expect("the original funded factory validates every real full-key step");
    observations[3]["evidence"]["definition"] = definition.clone();
    if final_checkpoint.balance().is_some() {
        observations[recovery_observation.expect("the actual appended recovery")]["evidence"]
            ["definition"] = definition;
    }
    assert_eq!(
        system.recording_recovery_summary(&state, native_instance),
        Some(expected_summary)
    );

    let n = observations.len();
    let l = prefix.len();
    json!({"format": "filament.protocol-recording/1", "protocol": "Pay",
        "identity": {"authority": "test", "identity": "recording"},
        "execution_instance": {"authority": "test/workflow", "kind": "workflow-instance", "identity": EXECUTION_INSTANCE},
        "observations": observations, "local_order": {"w": (0..n).collect::<Vec<_>>()},
        "correlations": [], "closure": {"state": "open", "premises": []},
        "lifecycle": {"initial_state": selector, "prefix": prefix, "bindings": bindings,
            "horizon": {"observations": n, "checkpoint": l}}})
}

#[derive(Clone, Copy)]
pub(super) enum MixedCheckpoint {
    PartiallyRecovered,
    PendingPrecedence,
}

pub(super) const PAY_OTHER_EFFECT: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.timed/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
record Attempt { n: Int[0,0]; }
record Recovery { bal: Int[0,1]; }
pre IncPre using v on M::Cell::inc { self.v < 3 }
post IncPost using v on M::Cell::inc { self.v - pre(self.v) = 1 }
pre DecPre using v on M::Cell::dec { self.v >= 1 }
post DecPost using v on M::Cell::dec { pre(self.v) - self.v = 1 }
protocol Pay using pp over (k: M::Cell) on origin {
role w on M::Cell;
compensate Refund for Main::Paid as (fwd: M::Cell)
by w on M::Cell::dec using t0 clock "c" {
activate first (f: Boolean) when { f } { }
within [0,10];
attempts 2 of Attempt;
retry (earlier: Attempt, later: Attempt) { true };
commit never;
recover (r: Recovery) { r.bal = 0 };
}
compensate Refund2 for Main::OtherPaid as (fwd: M::Cell)
by w on M::Cell::dec using t0 clock "c" {
activate first (f: Boolean) when { f } { }
within [0,10];
attempts 2 of Attempt;
retry (earlier: Attempt, later: Attempt) { true };
commit never;
recover (r: Recovery) { r.bal = 0 };
}
run sequence Main {
attempt C by w on M::Cell::inc contracts [IncPre, IncPost] as (charged: Boolean) { true };
effect Paid of Main::C as (pd: M::Cell) { true };
event Fail by w as (failed: Boolean) { true };
attempt D by w on M::Cell::inc contracts [IncPre, IncPost] as (charged2: Boolean) { true };
effect OtherPaid of Main::D as (pd2: M::Cell) { true };
}
finish Done as (d: Boolean) { d };
}
"#;

pub(super) const PAY_TWO: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.timed/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
record Attempt { n: Int[0,0]; }
record Recovery { bal: Int[0,1]; }
pre IncPre using v on M::Cell::inc { self.v < 3 }
post IncPost using v on M::Cell::inc { self.v - pre(self.v) = 1 }
pre DecPre using v on M::Cell::dec { self.v >= 1 }
post DecPost using v on M::Cell::dec { pre(self.v) - self.v = 1 }
protocol Pay using pp over (k: M::Cell) on origin {
role w on M::Cell;
compensate Refund for Main::Paid as (fwd: M::Cell)
by w on M::Cell::dec using t0 clock "c" {
activate first (f: Boolean) when { f } { }
within [0,10];
attempts 2 of Attempt;
retry (earlier: Attempt, later: Attempt) { true };
commit never;
recover (r: Recovery) { r.bal = 0 };
}
compensate Refund2 for Main::Paid as (fwd: M::Cell)
by w on M::Cell::dec using t0 clock "c" {
activate first (f: Boolean) when { f } { }
within [0,10];
attempts 2 of Attempt;
retry (earlier: Attempt, later: Attempt) { true };
commit never;
recover (r: Recovery) { r.bal = 0 };
}
run sequence Main {
attempt C by w on M::Cell::inc contracts [IncPre, IncPost] as (charged: Boolean) { true };
effect Paid of Main::C as (pd: M::Cell) { true };
event Fail by w as (failed: Boolean) { true };
}
finish Done as (d: Boolean) { d };
}
"#;

pub(super) const PAY_THREE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.timed/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
record Attempt { n: Int[0,0]; }
record Recovery { bal: Int[0,1]; }
pre IncPre using v on M::Cell::inc { self.v < 3 }
post IncPost using v on M::Cell::inc { self.v - pre(self.v) = 1 }
pre DecPre using v on M::Cell::dec { self.v >= 1 }
post DecPost using v on M::Cell::dec { pre(self.v) - self.v = 1 }
protocol Pay using pp over (k: M::Cell) on origin {
role w on M::Cell;
compensate Refund for Main::Paid as (fwd: M::Cell)
by w on M::Cell::dec using t0 clock "c" {
activate first (f: Boolean) when { f } { }
within [0,10];
attempts 2 of Attempt;
retry (earlier: Attempt, later: Attempt) { true };
commit never;
recover (r: Recovery) { r.bal = 0 };
}
compensate Refund2 for Main::Paid as (fwd: M::Cell)
by w on M::Cell::dec using t0 clock "c" {
activate first (f: Boolean) when { f } { }
within [0,10];
attempts 2 of Attempt;
retry (earlier: Attempt, later: Attempt) { true };
commit never;
recover (r: Recovery) { r.bal = 0 };
}
compensate Refund3 for Main::Paid as (fwd: M::Cell)
by w on M::Cell::dec using t0 clock "c" {
activate first (f: Boolean) when { f } { }
within [0,10];
attempts 2 of Attempt;
retry (earlier: Attempt, later: Attempt) { true };
commit never;
recover (r: Recovery) { r.bal = 0 };
}
run sequence Main {
attempt C by w on M::Cell::inc contracts [IncPre, IncPost] as (charged: Boolean) { true };
effect Paid of Main::C as (pd: M::Cell) { true };
event Fail by w as (failed: Boolean) { true };
}
finish Done as (d: Boolean) { d };
}
"#;

fn advance_registered(
    system: &ProtocolSystem<'_, Sc>,
    state: &ProtocolState<Sc>,
    instance: u64,
    template: usize,
    kind: StepKind,
    balance: Option<&str>,
) -> (ProtocolTransition, ProtocolState<Sc>) {
    let registrations = system
        .recording_registrations(state, instance)
        .expect("actual instance")
        .collect::<Result<Vec<_>, _>>()
        .expect("actual original registrations");
    let row = registrations
        .iter()
        .find(|row| row.template_index() == template)
        .expect("the actual originally checked template");
    advance(system, state, |step| {
        step.kind() == kind && step.registration().is_some_and(|key| {
            key.template == row.template() && key.thread == *row.thread() && key.ordinal == row.ordinal()
        }) && balance.is_none_or(|balance| matches!(step.binder_record(), Some(NativeValue::Composite(record))
            if matches!(record.slots(), [FieldValue::Present(NativeValue::Integer(actual))] if actual.to_string() == balance)))
    })
}

/// Explicit same-label, same-effect definitions over genuine original native actions.
/// Its final permutation preserves the held mixed-case original observation positions.
pub(super) fn authored_mixed_checkpoint(
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    definitions: &std::collections::BTreeMap<usize, NodeKey>,
    mode: MixedCheckpoint,
) -> Value {
    let expected_count = match mode {
        MixedCheckpoint::PartiallyRecovered => 2,
        MixedCheckpoint::PendingPrecedence => 3,
    };
    assert_eq!(definitions.len(), expected_count);
    let mut initial = system.initial_iter().enumerate();
    let (selector, initial_state) = initial.next().expect("the actual initial selector");
    let mut state = initial_state.expect("actual initial state");
    assert!(initial.next().is_none(), "one supplied initial snapshot");
    drop(initial);
    let mut instances = system.recording_instances(&state);
    let instance = instances.next().expect("actual origin instance");
    assert!(instances.next().is_none());
    drop(instances);
    let mut prefix = Vec::new();
    let mut observations = Vec::new();
    let mut bindings = Vec::new();
    let (forward, next) = advance(system, &state, |step| step.kind() == StepKind::Attempt);
    let mut observation =
        authored_observation("attempt", "Pay::Main::C", json!({"attempt":"charge-1"}));
    observation["outcome"] = json!("successful");
    observations.push(observation);
    bindings.push(json!({"observation":0,"transition":0}));
    prefix.push(raw_step(system, &forward, &next));
    state = next;
    let (paid, next) = advance(system, &state, |step| step.business_effect().is_some());
    let effect = paid.business_effect().unwrap();
    let path: Value = serde_json::from_slice(
        &filament_canonical::to_vec(effect.path(), filament_canonical::Limits::new(8_000_000))
            .unwrap(),
    )
    .unwrap();
    let mut observation = authored_observation(
        "effect",
        "Pay::Main::Paid",
        json!({"business_effect":"effect-1","attempt":"charge-1","registration":"registration-1"}),
    );
    observation["record"] = json!({"reference":{"population":"ix://test/fill/cells","key":"c"}});
    observation["occurrence"] = json!({"path":path,"ordinal":effect.ordinal()});
    observations.push(observation);
    bindings.push(json!({"observation":1,"transition":prefix.len()}));
    prefix.push(raw_step(system, &paid, &next));
    state = next;
    let (fail, next) = advance(system, &state, |step| {
        step.kind() == StepKind::Event
            && matches!(step.binder_record(), Some(NativeValue::Boolean(true)))
    });
    let mut event = authored_observation("event", "Pay::Main::Fail", json!({}));
    event["record"] = json!(true);
    observations.push(event);
    bindings.push(json!({"observation":2,"transition":prefix.len()}));
    for _ in 0..expected_count {
        let at = observations.len();
        let mut activation = authored_observation(
            "activate",
            "Pay::Main::Paid",
            json!({"registration":"registration-1"}),
        );
        activation["evidence"] = json!({"trigger":2,"checkpoint":prefix.len()+1});
        observations.push(activation);
        bindings.push(json!({"observation":at,"transition":prefix.len()}));
    }
    prefix.push(raw_step(system, &fail, &next));
    state = next;
    let mut attempt_positions = Vec::new();
    let mut recovery_positions = Vec::new();
    for (template, balance) in [(0, "0"), (1, "1")] {
        let (attempt, next) =
            advance_registered(system, &state, instance, template, StepKind::CFail, None);
        assert_eq!(attempt.compensation_outcome(), Some("failed"));
        let at = observations.len();
        attempt_positions.push(at);
        let mut observation = authored_observation(
            "compensation-attempt",
            "Pay::Main::Paid",
            json!({"compensation_attempt":"a-1","registration":"registration-1"}),
        );
        observation["record"] = json!({"n":0});
        observation["outcome"] = json!("failed");
        observation["clocks"] = json!({"c":"1"});
        observations.push(observation);
        bindings.push(json!({"observation":at,"transition":prefix.len()}));
        prefix.push(raw_step(system, &attempt, &next));
        state = next;
        let (recovery, next) = advance_registered(
            system,
            &state,
            instance,
            template,
            StepKind::CEnd,
            Some(balance),
        );
        let at = observations.len();
        recovery_positions.push(at);
        let mut observation = authored_observation(
            "recovery",
            "Pay::Main::Paid",
            json!({"registration":"registration-1"}),
        );
        observation["record"] = if balance == "0" {
            json!({"bal":0})
        } else {
            json!({"bal":1})
        };
        observation["outcome"] = json!(if balance == "0" {
            "successful"
        } else {
            "failed"
        });
        observation["clocks"] = json!({"c":"1"});
        observation["evidence"] = json!({"checkpoint":prefix.len()+1});
        observations.push(observation);
        bindings.push(json!({"observation":at,"transition":prefix.len()}));
        prefix.push(raw_step(system, &recovery, &next));
        state = next;
    }
    let steps = prefix
        .iter()
        .enumerate()
        .map(|(at, step)| {
            fsl_replay::read_protocol_step(step, &format!("/lifecycle/prefix/{at}")).unwrap()
        })
        .collect::<Vec<_>>();
    let encoded = fsl_engine_protocol::protocol_analysis::with_producer_native_protocol_prefix(
        system,
        budget,
        selector,
        &steps,
        cancel,
        |view| {
            let rows = system
                .recording_registrations(view.checkpoint(prefix.len()).unwrap(), instance)
                .unwrap()
                .collect::<Result<Vec<_>, _>>()
                .unwrap();
            assert_eq!(rows.len(), expected_count);
            assert_eq!(
                rows.iter()
                    .find(|row| row.template_index() == 0)
                    .unwrap()
                    .status(),
                Status::Recovered
            );
            assert_eq!(
                rows.iter()
                    .find(|row| row.template_index() == 1)
                    .unwrap()
                    .status(),
                Status::Unrecovered
            );
            if expected_count == 3 {
                let row = rows.iter().find(|row| row.template_index() == 2).unwrap();
                assert_eq!(row.status(), Status::Activated);
                assert_eq!(row.live_compensation_threads().count(), 1);
            }
            assert_eq!(
                system.recording_recovery_summary(&state, instance),
                Some(if expected_count == 2 {
                    "partially-recovered"
                } else {
                    "pending"
                })
            );
            definitions
                .values()
                .map(|key| {
                    view.node_key_json(key)
                        .expect("funded original definition writer")
                })
                .collect::<Vec<_>>()
        },
    )
    .expect("every supplied full step is a genuine original bounded successor");
    for template in 0..expected_count {
        observations[3 + template]["evidence"]["definition"] = encoded[template].clone();
    }
    for template in 0..2 {
        observations[attempt_positions[template]]["evidence"] =
            json!({"definition":encoded[template]});
        observations[recovery_positions[template]]["evidence"]["definition"] =
            encoded[template].clone();
    }
    // Local order follows actual physical actions, with verified same-trigger activation folds.
    let old_to_original: &[usize] = match mode {
        MixedCheckpoint::PartiallyRecovered => &[6, 0, 2, 3, 5, 7, 1, 8, 4],
        MixedCheckpoint::PendingPrecedence => &[7, 0, 2, 3, 5, 6, 8, 1, 9, 4],
    };
    let count = observations.len();
    assert_eq!(count, old_to_original.len());
    let mut placed = vec![Value::Null; count];
    for (old, mut observation) in observations.into_iter().enumerate() {
        if observation["kind"] == "activate" {
            observation["evidence"]["trigger"] = json!(old_to_original[2]);
        }
        placed[old_to_original[old]] = observation;
    }
    for binding in &mut bindings {
        let old = binding["observation"].as_u64().unwrap() as usize;
        binding["observation"] = json!(old_to_original[old]);
    }
    json!({"format":"filament.protocol-recording/1","protocol":"Pay",
        "identity":{"authority":"test","identity":"recording"},
        "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":EXECUTION_INSTANCE},
        "observations":placed,"local_order":{"w":old_to_original},"correlations":[],
        "closure":{"state":"closed","premises":[{"kind":"execution","node":"Pay::Done"},{"kind":"workflow","node":"Pay::Main::Paid"}]},
        "lifecycle":{"initial_state":selector,"prefix":prefix,"bindings":bindings,"horizon":{"observations":count,"checkpoint":steps.len()}}})
}

/// Factor the existing input exporter; all inputs still come from its original
/// public compiler, selected model, supplied snapshots and checked package.
fn export_recording_input(
    route: &str,
    ws: &Workspace,
    system: &ProtocolSystem<'_, Sc>,
    model: FixtureModel,
    destination: &Path,
    recording: &Value,
    independent_oracle: &Value,
    claim_observation: fsl_replay::ObservationIdentity,
) {
    std::fs::create_dir_all(destination).expect("held input directory");
    let request_file = if route == "source" {
        "analyze.json"
    } else {
        "package-analyze.json"
    };
    let mut request: Value = serde_json::from_slice(
        &std::fs::read(ws.path(request_file)).expect("original selected request"),
    )
    .expect("request JSON");
    request["request"]["documents"]
        .as_array_mut()
        .expect("selected document list")
        .push(
            json!({"file":"recording.json","identity":{"authority":"test","identity":"recording"}}),
        );
    request["request"]["items"][0]["recording"] =
        json!({"authority":"test","identity":"recording"});
    let root = match model {
        FixtureModel::Fill => crate::recording_root_input::caller_root(
            system.model(),
            &crate::fill::key("Cell"),
            &crate::fill::instance("c"),
            claim_observation,
        ),
        FixtureModel::Litmus => crate::recording_root_input::caller_root(
            system.model(),
            &crate::litmus::key("Core"),
            &crate::litmus::core(),
            claim_observation,
        ),
    };
    request["request"]["items"][0]["assessed_root"] = root;
    // Both existing fixture document owners supply their one actual original
    // snapshot through request_over; package inputs keep the real handoff too.
    for name in ["model.json", "snapshot-0.json"] {
        std::fs::copy(ws.path(name), destination.join(name))
            .expect("retain actual model/snapshot input");
    }
    if route == "source" {
        std::fs::copy(ws.path("program.fsl"), destination.join("program.fsl"))
            .expect("retain authored source");
    } else {
        assert!(!ws.path("program.fsl").exists());
        assert!(!ws.path("handoff/sources").exists());
        copy_inputs(&ws.path(HANDOFF), &destination.join(HANDOFF));
    }
    for (name, document) in [
        ("recording.json", recording),
        ("analyze.json", &request),
        ("oracle.json", independent_oracle),
    ] {
        std::fs::write(
            destination.join(name),
            serde_json::to_vec_pretty(document).expect("input JSON"),
        )
        .expect("write held input");
    }
}
fn export_checkpoint(
    route: &str,
    ws: &Workspace,
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    definition: &NodeKey,
    final_checkpoint: FinalCheckpoint,
) {
    let recording = authored_checkpoint(system, budget, cancel, definition, final_checkpoint);
    let expected_summary = final_checkpoint.summary();
    let destination = Path::new("/tmp/qsl4282-genuine-fixtures")
        .join(final_checkpoint.name())
        .join(route);
    let witness = if final_checkpoint.balance().is_some() {
        vec![1, 4, 5]
    } else {
        vec![1]
    };
    let oracle = json!({"status": "independently-authored-held", "native_final": expected_summary,
        "compensation_witness": witness,
        "derivation": "Pay registers on Paid, activates on Boolean Fail=true, and recover(r) is r.bal=0. bal=0 is Recovered; bal=1 is Unrecovered. Activated has a live native compensation thread and no offered recovery completion.",
        "publication": "Unqualified: native prefix validation does not prove full recording coverage, normalization, final publication, or source/package recording equality."});
    export_recording_input(
        route,
        ws,
        system,
        FixtureModel::Fill,
        &destination,
        &recording,
        &oracle,
        fsl_replay::ObservationIdentity {
            authority: "test/recording-claim".into(),
            identity: "pay-recovery".into(),
        },
    );
}
#[trace("FR-207-AC-5", "FR-895-AC-54", "FR-895-AC-56")]
#[test]
fn recovered_and_unrecovered_origin_inputs_use_real_source_and_package_prefixes() {
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        for final_checkpoint in [FinalCheckpoint::Recovered, FinalCheckpoint::Unrecovered] {
            export_checkpoint(
                route,
                ws,
                system,
                budget,
                cancel,
                definition,
                final_checkpoint,
            );
        }
    });
}

#[trace("FR-207-AC-2", "FR-895-AC-54", "FSpec-FR-737-AC-8")]
#[test]
fn activated_live_origin_inputs_have_no_offered_pending_completion() {
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        export_checkpoint(
            route,
            ws,
            system,
            budget,
            cancel,
            definition,
            FinalCheckpoint::Activated,
        );
    });
}

#[test]
#[trace("FR-207-AC-5")]
fn mixed_family_provider_inputs_keep_independent_raw_and_native_expectations() {
    for (source, name, mode) in [
        (
            PAY_TWO,
            "partially-recovered",
            MixedCheckpoint::PartiallyRecovered,
        ),
        (
            PAY_THREE,
            "pending-precedence",
            MixedCheckpoint::PendingPrecedence,
        ),
    ] {
        with_fixture_routes_for(
            source,
            "Pay",
            FixtureModel::Fill,
            Some(("c", "s")),
            |route, ws, system, budget, cancel, definitions| {
                let recording =
                    authored_mixed_checkpoint(system, budget, cancel, definitions, mode);
                let oracle = match mode {
                    MixedCheckpoint::PartiallyRecovered => json!({
                        "native_final":"partially-recovered",
                        "compensation_rows":[
                            {"template":"Refund","verdict":"satisfied","witness":[0,1,7],"attempt_outcomes":[{"observation":7,"outcome":"failed"}]},
                            {"template":"Refund2","verdict":"satisfied","witness":[0,4,8],"attempt_outcomes":[{"observation":8,"outcome":"failed"}]}],
                        "derivation":"FR059AC10 observed recovery satisfies both raw rows; actual record-reading CEnd bal0 and bal1 separately yield Recovered and Unrecovered. Shared labels are qualified by original checked definitions under SR007.",
                        "publication":"Held provider input only; no public producer/reader qualification claimed."}),
                    MixedCheckpoint::PendingPrecedence => json!({
                        "native_final":"pending",
                        "compensation_rows":[
                            {"template":"Refund","verdict":"satisfied","witness":[0,1,8],"attempt_outcomes":[{"observation":8,"outcome":"failed"}]},
                            {"template":"Refund2","verdict":"satisfied","witness":[0,4,9],"attempt_outcomes":[{"observation":9,"outcome":"failed"}]},
                            {"template":"Refund3","verdict":"violated","cause":"missing","witness":[0],"attempt_outcomes":[]}],
                        "derivation":"Observed recoveries satisfy A/B raw rows. C has an actual Activated registration/live thread but no raw recovery, so its closed raw row remains Missing independently of genuine native Pending precedence.",
                        "publication":"Held provider input only; no public producer/reader qualification claimed."}),
                };
                export_recording_input(
                    route,
                    ws,
                    system,
                    FixtureModel::Fill,
                    &Path::new("/tmp/qsl4282-genuine-fixtures")
                        .join(name)
                        .join(route),
                    &recording,
                    &oracle,
                    fsl_replay::ObservationIdentity {
                        authority: "test/recording-claim".into(),
                        identity: name.into(),
                    },
                );
            },
        );
    }
}

#[test]
#[trace("FR-207-AC-5")]
fn transport_family_provider_inputs_keep_actual_copies_and_independent_adverse_expectations() {
    with_fixture_routes_for(
        transport::FLOW,
        "Flow",
        FixtureModel::Litmus,
        None,
        |route, ws, system, _, _, _| {
            for name in [
                "transport-copies",
                "transport-unobserved-copy",
                "transport-wrong-copy-label",
            ] {
                let mut recording =
                    transport::checkpoint(system, name == "transport-unobserved-copy");
                if name == "transport-wrong-copy-label" {
                    recording["observations"][1]["keys"]["delivery"] = json!("d-0");
                }
                let authority = match name {
                    "transport-copies" => json!({"native_final":"untriggered"}),
                    "transport-unobserved-copy" => {
                        json!({"native_authority":"incomplete","summary_absent":true})
                    }
                    "transport-wrong-copy-label" => {
                        json!({"evidence_refusal":"/observations/1/keys/delivery","summary_absent":true})
                    }
                    _ => unreachable!("the explicit authored fixture names are closed"),
                };
                let oracle = json!({
                    "channel_row":{"node":"Order","verdict":"satisfied","witness":[]},
                    "fact":{"kind":"duplicate-delivery","channel":"Order","message":"m-1","distinct_observed_deliveries":2},
                    "authority":authority,
                    "derivation":"AtLeastOnce has no upper bound. Two genuine copies are observed through distinct correlated receives; an extra unobserved copy lacks reverse coverage; a supplied alias of d0 contradicts the actual copied occurrence.",
                    "publication":"Held provider input only; no public producer/reader qualification claimed."});
                export_recording_input(
                    route,
                    ws,
                    system,
                    FixtureModel::Litmus,
                    &Path::new("/tmp/qsl4282-genuine-fixtures")
                        .join(name)
                        .join(route),
                    &recording,
                    &oracle,
                    fsl_replay::ObservationIdentity {
                        authority: "test/recording-claim".into(),
                        identity: name.into(),
                    },
                );
            }
        },
    );
}

/// A protocol whose one run event and finish close a complete execution.
pub(super) const COMPLETE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
protocol Complete using pp over (k: M::Cell) on origin {
role w on M::Cell;
run sequence Main { event Work by w as (worked: Boolean) { worked }; }
finish Done as (done: Boolean) { done };
}
"#;

/// The closed recording of `COMPLETE`'s one execution, with the native
/// lifecycle prefix that covers its two observations.
pub(super) fn complete_recording(system: &ProtocolSystem<'_, Sc>) -> Value {
    let (selector, initial) = system.initial_iter().enumerate().next().unwrap();
    let initial = initial.unwrap();
    let (work, after_work) = advance(system, &initial, |step| {
        step.kind() == StepKind::Event
            && matches!(
                step.binder_record(),
                Some(filament_exact::Value::Boolean(true))
            )
    });
    let (finish, after_finish) = advance(system, &after_work, |step| {
        step.kind() == StepKind::Finish
            && matches!(
                step.binder_record(),
                Some(filament_exact::Value::Boolean(true))
            )
    });
    let mut observed_work = authored_observation("event", "Complete::Main::Work", json!({}));
    observed_work["record"] = json!(true);
    let mut observed_finish = authored_observation("finish", "Complete::Done", json!({}));
    observed_finish["record"] = json!(true);
    json!({"format":"filament.protocol-recording/1","protocol":"Complete",
    "identity":{"authority":"test","identity":"recording"},
    "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":EXECUTION_INSTANCE},
    "observations":[observed_work,observed_finish],"local_order":{"w":[0,1]},"correlations":[],
    "closure":{"state":"closed","premises":[{"kind":"execution","node":"Complete::Done"}]},
    "lifecycle":{"initial_state":selector,"prefix":[raw_step(system,&work,&after_work),raw_step(system,&finish,&after_finish)],
        "bindings":[{"observation":0,"transition":0},{"observation":1,"transition":1}],
        "horizon":{"observations":2,"checkpoint":2}}})
}
