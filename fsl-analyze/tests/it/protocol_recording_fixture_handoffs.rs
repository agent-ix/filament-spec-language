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

use std::path::Path;
use std::sync::Arc;

use filament_exact::{Cancel, FieldValue, NodeKey, Value as NativeValue};
use fsl_eval::simulation::model::ReferenceBudget;
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, Sc, Status, StepKind,
};
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use fsl_replay_base::test_support::prelude::FixtureNumberExt;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{Workspace, HANDOFF};
use crate::recording_fixture::native_fixture_bounds;

pub(super) use crate::recording_fixture::origin::{
    advance, authored_checkpoint, authored_observation, authored_retry_checkpoint, raw_step,
    with_fixture_routes, with_fixture_routes_and_subject_for,
    with_fixture_routes_and_unbound_subject_for, with_fixture_routes_for, FinalCheckpoint,
    FixtureModel, EXECUTION_INSTANCE, PAY,
};

fn with_routes(inspect: impl Fn(&ProtocolSystem<'_, Sc>)) {
    with_fixture_routes(|_, _, system, _, _, _| inspect(system));
}

#[trace("FR-207-AC-1")]
#[test]
fn origin_empty_initial_selector_is_enumerated_on_source_and_package() {
    with_routes(|system| {
        let bounds = native_fixture_bounds(system);
        let mut ctx = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
        let initials = system
            .try_initial(&mut ctx)
            .expect("authentic initial states")
            .into_iter()
            .enumerate()
            .collect::<Vec<_>>();
        assert_eq!(initials.len(), 1, "one supplied initial model snapshot");
        let (selector, initial) = &initials[0];
        assert_eq!(*selector, 0);
        assert!(
            initial.has_live_instance(),
            "origin activation belongs to the initial state"
        );
        let (expansion, cut) = system
            .successors_bounded(initial, &mut ctx)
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
        let bounds = native_fixture_bounds(system);
        let mut ctx = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
        let initial = system
            .try_initial(&mut ctx)
            .expect("initial states")
            .into_iter()
            .next()
            .expect("initial selector");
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
                    .successors_bounded(&state, &mut ctx)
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
            if matches!(record.slots(), [FieldValue::Present(NativeValue::Integer(actual))] if actual.fixture_to_string() == balance)))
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
    let root = crate::route::TestRoot::with_cancel(cancel);
    let mut ctx = root.exec();
    let mut initial = system
        .try_initial(&mut ctx)
        .expect("actual initial states")
        .into_iter()
        .enumerate();
    let (selector, mut state) = initial.next().expect("the actual initial selector");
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
        &mut ctx,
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
    let output = std::env::var_os("FSL_RECORDING_FIXTURE_OUTPUT")
        .unwrap_or_else(|| "/tmp/qsl4282-genuine-fixtures".into());
    let destination = Path::new(&output).join(final_checkpoint.name()).join(route);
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
    let bounds = native_fixture_bounds(system);
    let mut ctx = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
    let (selector, initial) = system
        .try_initial(&mut ctx)
        .expect("initial states")
        .into_iter()
        .enumerate()
        .next()
        .expect("initial selector");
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
