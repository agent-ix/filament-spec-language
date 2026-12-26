// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine source/package owner routes and authored origin checkpoints.

use super::native_fixture_bounds;
use crate::analyze_cli_support::{package_selection, request_over, Workspace, HANDOFF};
use crate::fill::CellStarts as _;
use filament_exact::{Cancel, FieldValue, NodeKey, Value as NativeValue};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{
    ModelSystem, PackageModelInput, ReferenceBudget, ReferenceExecution,
};
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, ResolvedMemory, Sc, Status, StepKind,
};
use fsl_eval::simulation::{InitialStream, SubjectSystem, TransitionSystem};
use fsl_package::{AnalysisView, BarePackage, BareSupply, EmitLimits};
use fsl_replay_base::test_support::prelude::{FixtureContext, FixtureNumberExt};
use serde_json::{json, Value};
use std::sync::Arc;

// This supplied runtime identity is independent of all native ordinals.
pub(crate) const EXECUTION_INSTANCE: &[u8] = b"w-1";

pub(crate) const PAY: &str = r#"language "ix:native" edition "1-draft";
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

pub(crate) fn original_controls() -> (ReferenceBudget, Cancel) {
    let fixture = FixtureContext::new();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1_000_000_000);
    (
        (
            Arc::new(ReferenceExecution::new(fixture.bounds(), &storage)),
            IdentityLimits {
                input_bytes: 8_000_000,
            },
        ),
        fixture.bounds().cancel().clone(),
    )
}

#[derive(Clone, Copy)]
pub(crate) enum FixtureModel {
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

pub(crate) fn with_fixture_routes(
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

pub(crate) fn with_fixture_routes_for(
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

pub(crate) fn with_fixture_routes_and_subject_for(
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

pub(crate) fn with_fixture_routes_and_unbound_subject_for(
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
    let source_root = crate::route::TestRoot::with_cancel(&source_cancel);
    let mut source_exec = source_root.exec();
    let source_model =
        ModelSystem::new(source.model.simulation.clone(), &mut source_exec).expect("source model");
    let source_system = ProtocolSystem::new(source_model, &source, Sc, &mut source_exec)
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
    let (package_budget, package_cancel) = original_controls();
    let fixture = FixtureContext::new().with_cancel(package_cancel.clone());
    let identities = fsl_package::identity_rows(
        &emission,
        compiled.admitted(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("owner-produced identity rows");
    let equality = fsl_package::equality_witness(
        &emission,
        compiled.admitted(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("owner-produced equality witness");
    let bare = BarePackage::new(compiled.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            package_budget.0.bounds(),
            package_budget.0.storage(),
        )
        .expect("admitted original package supply");
    let package_input = || {
        PackageModelInput::of_bounded(
            &bare,
            documents.packages(),
            source.model.simulation.limits.normalization,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("package model input")
    };
    // The invocation's native-join allowance is bound on the package owner
    // itself, as the production routes do, so the recording's original
    // preparation budget is the one the caller supplied.
    let bound_input =
        package_input().with_reference_budget(Arc::clone(&package_budget.0), package_budget.1);
    let input = package_input();
    let mut package = documents.subject(compiled.checked(), protocol);
    package.model.simulation.input = bound_input.input();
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
    let package_root = crate::route::TestRoot::with_cancel(&package_cancel);
    let mut package_exec = package_root.exec();
    let package_model = ModelSystem::new(package.model.simulation.clone(), &mut package_exec)
        .expect("package model");
    let package_system =
        ProtocolSystem::new_package(package_model, &package, Sc, &mut package_exec)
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

#[derive(Clone, Copy)]
pub(crate) enum FinalCheckpoint {
    Activated,
    Recovered,
    Unrecovered,
}

impl FinalCheckpoint {
    pub(crate) fn summary(self) -> &'static str {
        match self {
            Self::Activated => "pending",
            Self::Recovered => "recovered",
            Self::Unrecovered => "unrecovered",
        }
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Activated => "activated-live",
            Self::Recovered => "recovered",
            Self::Unrecovered => "unrecovered",
        }
    }

    pub(crate) fn balance(self) -> Option<&'static str> {
        match self {
            Self::Activated => None,
            Self::Recovered => Some("0"),
            Self::Unrecovered => Some("1"),
        }
    }
}

pub(crate) fn advance(
    system: &ProtocolSystem<'_, Sc>,
    state: &ProtocolState<Sc>,
    select: impl Fn(&ProtocolTransition) -> bool,
) -> (ProtocolTransition, ProtocolState<Sc>) {
    let bounds = native_fixture_bounds(system);
    let mut exec = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
    let (expansion, cut) = system
        .successors_bounded(state, &mut exec)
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

pub(crate) fn raw_step(
    system: &ProtocolSystem<'_, Sc>,
    transition: &ProtocolTransition,
    next: &ProtocolState<Sc>,
) -> Value {
    let bounds = native_fixture_bounds(system);
    let exec = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
    let key = system
        .encoded_state_key(next, system.identity_limits(), &exec)
        .expect("original native concrete post-state writer");
    let mut raw = json!({
        "transition": fsl_replay::shared_wire::protocol_transition_wire(transition)
            .expect("original native transition writer"),
        "post_state": fsl_replay::shared_wire::StateLocus::from(&key),
    });
    if let Some(summary) = transition.finished_recovery_summary() {
        raw["recovery_summary"] = json!(summary);
    }
    if let Some(send) = transition.send_record() {
        raw["send_record"] = fsl_replay::shared_wire::protocol_send_record_wire(send)
            .expect("original native send record writer");
    }
    raw
}

pub(crate) fn authored_observation(kind: &str, node: &str, keys: Value) -> Value {
    json!({"kind": kind, "node": node, "role": "w",
        "instance": {"authority": "test/workflow", "kind": "workflow-instance", "identity": EXECUTION_INSTANCE},
        "keys": keys})
}

pub(crate) fn authored_checkpoint(
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    definition: &NodeKey,
    final_checkpoint: FinalCheckpoint,
) -> Value {
    authored_checkpoint_with_retry(system, budget, cancel, definition, final_checkpoint, false)
}

pub(crate) fn authored_retry_checkpoint(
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
    let root = crate::route::TestRoot::with_cancel(cancel);
    let mut exec = root.exec();
    let selector = 0;
    let mut state = system
        .initial_iter()
        .next_with(&mut exec)
        .expect("an enumerated initial selector")
        .expect("authentic initial state");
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
                    if actual.fixture_to_string() == balance))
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
        &mut exec,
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
