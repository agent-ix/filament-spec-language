// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-418: an edge binds a source-state place at the declared Clock position.

use super::*;
use crate::provider_schema_support::{assert_valid, provider_definition};
use crate::zone_certificate::{assert_verdict, claim_within, rejected, verdict_within};
use fsl_replay::{CertificateLocus, CertificateRule, TaskProductShapeReason};

mod resources;

type Certificate = ZoneCertificate<ItemObligation<Value>>;

pub(super) fn parameter(name: &str, ty: &str) -> Value {
    let mut field = wire_field(name, ty);
    let identity = ident(&format!("Call/work/{name}"));
    field["identity"] = json!(identity);
    field["origin"]["generated"]["generatorIdentity"] = json!(identity);
    field["origin"]["generated"]["inputIdentities"] = json!([identity]);
    field
}

fn flat(clock: usize) -> World {
    let mut model: Value = serde_json::from_slice(&document(&["x"], &[("work", &[])])).unwrap();
    let mut reference = wire_type(
        &ident("ClockRef"),
        "unused",
        json!({"target":"ix://filament/native/Clock"}),
    );
    reference["kind"] = json!("reference");
    model["types"].as_array_mut().unwrap().push(reference);
    let mut params = [
        parameter("age", "ix://filament/native/Clock"),
        parameter("gate", "ix://filament/native/Boolean"),
        parameter("picked", &ident("ClockRef")),
    ];
    params.swap(0, clock);
    model["types"][1]["operations"][0]["params"] = json!(params);
    world_holding(
        model.to_string().as_bytes(),
        INFINITE,
        &format!(
            r#"{DENSE}pre Work using v on M::Call::work {{ gate and age >= 5 ms }}
temporal Safe using inf over (c: M::Call) clock "model-steps" on origin {{ always holds(true) }}
"#
        ),
        &json!({}),
    )
}

fn round_trip(
    world: &World,
    timed: &TimedSystem<'_, '_>,
    certificate: &Certificate,
    wire: &Value,
    clock: usize,
) -> usize {
    let (read, identity) = Certificate::from_wire_with_source(
        wire,
        certificate.obligation.clone(),
        timed,
        &crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    assert_eq!(
        read.to_wire_with_source(identity, timed, &crate::route::TestRoot::new().exec())
            .unwrap(),
        *wire
    );
    assert_verdict(
        &verdict_within(world, NonZeroU64::MIN, &read),
        &ZoneCertificateVerdict::Accepted,
    );
    let edge = wire["edges"]
        .as_array()
        .unwrap()
        .iter()
        .position(|edge| edge["transition"]["arguments"][clock]["type"] == "clock_place")
        .expect("a live Clock binding");
    let transition = &wire["edges"][edge]["transition"];
    let place = &transition["arguments"][clock];
    assert_eq!(transition["operation"], ident("Call/work"));
    assert_eq!(place["object"], transition["receiver"]);
    assert_eq!(place["object"]["identity"], "63");
    let before = certificate.edges[edge].transition.as_ref().unwrap();
    let after = read.edges[edge].transition.as_ref().unwrap();
    assert_eq!(before.arguments(), after.arguments());
    let mut native: Value = serde_json::from_str(before.arguments().last().unwrap()).unwrap();
    assert_eq!(native["object"]["identity"], "c");
    native["object"]["identity"] = json!("63");
    assert_eq!(native, *place);
    resources::check(world, timed, certificate, wire, edge, clock);
    edge
}

#[trace("FSpec-FR-418-AC-23", "FR-230-AC-78", "FR-244-AC-9")]
#[test]
fn flat_zone_clock_binding_preserves_declared_argument_order() {
    check_flat(0, 1);
}

#[trace("FSpec-FR-418-AC-23", "FR-244-AC-9")]
#[test]
fn interleaved_zone_clock_binding_keeps_data_on_both_sides() {
    check_flat(1, 0);
}

fn check_flat(clock: usize, gate: usize) {
    let world = flat(clock);
    let system = world.system();
    let timed = TimedSystem::with_max_clocks(
        &system,
        "M",
        NonZeroU64::MIN,
        &crate::route::TestRoot::new().exec(),
    )
    .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
    let certificate = proved(claim_within(&world, NonZeroU64::MIN)).checked();
    let wire = certificate
        .to_wire_with_source(json!({}), &timed, &crate::route::TestRoot::new().exec())
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
    let edge = round_trip(&world, &timed, &certificate, &wire, clock);
    let transition = &wire["edges"][edge]["transition"];
    let schema = provider_definition("SourceTransitionIdentity");
    assert_valid(&schema, transition, "flat Clock binding");
    let args = &transition["arguments"];
    assert_eq!(
        args[clock]["field"],
        json!({"package":"test/timed","node":ident("Call/x")})
    );
    assert_eq!(args[clock]["path"], json!([{"type":"field","name":"x"}]));
    assert_eq!(args[gate], json!({"type":"boolean","value":true}));
    assert_eq!(args[2]["type"], "clock_reference");
    assert!(args[2]["place_id"]
        .as_str()
        .is_some_and(|id| !id.is_empty()));
    let internal = certificate.edges[edge]
        .transition
        .as_ref()
        .unwrap()
        .arguments();
    assert_eq!(internal.len(), 3);
    assert_eq!(
        serde_json::from_str::<Value>(&internal[0]).unwrap(),
        args[gate]
    );
    assert_eq!(
        serde_json::from_str::<Value>(&internal[1]).unwrap(),
        args[2]
    );

    let refuse = |arguments: Value, index: usize| {
        let mut forged = wire.clone();
        let step = &mut forged["edges"][edge]["transition"];
        step["arguments"] = arguments;
        assert_valid(&schema, step, "structural shape does not bind parameters");
        let read = Certificate::from_wire_with_source(
            &forged,
            certificate.obligation.clone(),
            &timed,
            &crate::route::TestRoot::new().exec(),
        );
        assert!(
            matches!(&read, Err(ZoneCertificateWireError::Shape(error))
                if error.reason == TaskProductShapeReason::NotCanonical
                    && error.pointer == format!("/edges/{edge}/transition/arguments/{index}")),
            "{read:?}"
        );
    };
    refuse(json!([args[gate], args[2], args[clock]]), clock);
    for index in [gate, 2] {
        let mut misplaced = args.clone();
        misplaced[index] = args[clock].clone();
        refuse(misplaced, index);
    }
}

fn schema_boundaries(transition: &Value) {
    let schema = provider_definition("SourceTransitionIdentity");
    assert_valid(&schema, transition, "nested Clock binding");
    let place = &transition["arguments"][0];
    for (pointer, replacement) in [
        ("/receiver", place.clone()),
        ("/arguments/0", json!({"type":"option","value":place})),
        ("/arguments/0/path/1/index", json!(2)),
    ] {
        let mut bad = transition.clone();
        *bad.pointer_mut(pointer).unwrap() = replacement;
        assert!(!schema.is_valid(&bad), "{bad}");
    }
    let mut extra = transition.clone();
    extra["arguments"][0]["rank"] = json!(0);
    assert!(!schema.is_valid(&extra));

    let task = provider_definition("TaskTransitionTemplate");
    let mut template = json!({
        "type":"task-transition-template", "action":"dispatch", "taskset":"Workers",
        "task":"Work", "job_rank":0, "slot":0, "release":transition, "source_transition":null
    });
    assert_valid(
        &task,
        &template,
        "task release retains its source arguments",
    );
    template["slot"] = place.clone();
    assert!(!task.is_valid(&template));
}

pub(super) fn check_nested(
    world: &World,
    timed: &TimedSystem<'_, '_>,
    certificate: &Certificate,
    wire: &Value,
) {
    let edge = round_trip(world, timed, certificate, wire, 0);
    let transition = &wire["edges"][edge]["transition"];
    schema_boundaries(transition);
    let place = &transition["arguments"][0];
    assert_eq!(
        place["field"],
        json!({"package":"test/timed","node":ident("Call/hs")})
    );
    assert_eq!(
        place["path"],
        json!([
            {"type":"field","name":"hs"}, {"type":"slot","index":"2"},
            {"type":"field","name":"ts"}, {"type":"slot","index":"0"},
            {"type":"field","name":"x"}
        ])
    );
    let reject = |wire: &Value, index: usize| {
        let (read, _) = Certificate::from_wire_with_source(
            wire,
            certificate.obligation.clone(),
            timed,
            &crate::route::TestRoot::new().exec(),
        )
        .unwrap();
        assert_verdict(
            &verdict_within(world, NonZeroU64::MIN, &read),
            &rejected(
                CertificateRule::SuccessorsDiffer,
                CertificateLocus::ZoneEdge {
                    edge: u64::try_from(index).unwrap(),
                    verdict: None,
                },
            ),
        );
    };
    let mut stale = wire.clone();
    stale["edges"][edge]["transition"]["arguments"][0]["path"][1]["index"] = json!("0");
    reject(&stale, edge);
    let mut extra = wire.clone();
    let edges = extra["edges"].as_array_mut().unwrap();
    let index = edges.len();
    edges.push(stale["edges"][edge].clone());
    reject(&extra, index);
    let mut substituted = wire.clone();
    substituted["edges"][edge]["transition"]["arguments"][0]["object"]["identity"] = json!("64");
    reject(&substituted, edge);
}

#[trace("FR-245-AC-20")]
#[test]
fn earlier_missing_successor_precedes_later_stale_place() {
    // Give the first initial three empty holders in phase zero. Only idle is
    // enabled there. Phase one still binds work to the last holder's timer.
    let mut world = snapshots(false, true, true);
    let bytes = world
        .documents
        .snapshots
        .get_mut(&world.initial[0])
        .unwrap();
    let mut initial: Value = serde_json::from_slice(bytes).unwrap();
    let fields = &mut initial["populations"][0]["objects"][0]["fields"];
    fields["phase"] = json!({"integer":"0"});
    let empty = json!({"record":{"type":ident("Holder"),"fields":{"ts":{"sequence":[]}}}});
    fields["hs"]["sequence"] = json!([empty, empty, empty]);
    *bytes = initial.to_string().into_bytes();

    let max = NonZeroU64::MIN;
    let system = world.system();
    let timed =
        TimedSystem::with_max_clocks(&system, "M", max, &crate::route::TestRoot::new().exec())
            .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
    let certificate = proved(claim_within(&world, max)).checked();
    let mut wire = certificate
        .to_wire_with_source(json!({}), &timed, &crate::route::TestRoot::new().exec())
        .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
    let edges = wire["edges"].as_array_mut().unwrap();
    let find = |name: &str| {
        let operation = ident(&format!("Call/{name}"));
        edges
            .iter()
            .position(|edge| edge["transition"]["operation"] == operation)
            .unwrap()
    };
    let idle = find("idle");
    let work = find("work");
    let earlier = certificate.edges[idle].from;
    let later = certificate.edges[work].from;
    assert!(earlier < later);
    assert!(certificate.initials.contains(&earlier) && certificate.initials.contains(&later));
    assert_eq!(edges[idle]["transition"]["arguments"], json!([]));
    let mut stale = edges[work].clone();
    let slot = &mut stale["transition"]["arguments"][0]["path"][1]["index"];
    assert_eq!(*slot, "2");
    *slot = json!("0");
    edges.remove(idle);
    edges.push(stale);
    let (read, _) = Certificate::from_wire_with_source(
        &wire,
        certificate.obligation.clone(),
        &timed,
        &crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    assert_verdict(
        &verdict_within(&world, max, &read),
        &rejected(
            CertificateRule::SuccessorMissing,
            crate::zone_certificate::node(earlier),
        ),
    );
}
