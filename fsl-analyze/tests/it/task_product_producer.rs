// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-418 (S5 of QSL-2240): the producer side. EN-6's symbolic pass
//! explores the task automaton with the engine's own DBM and region walk and
//! writes the certificate; the checker accepts the certificate read back from
//! its JSON; and the engine's quotient equals the checker's, so a mistake the
//! two shared would still show as a disagreement here.

use fsl_replay::TaskTransitionTemplateWire;
use fsl_semantics::check::capability_wire;
use std::collections::BTreeSet;

use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::zone_check::{
    explore_task_symbolic, no_release_task_product_certificate, task_product_certificate,
    SymbolicGraph, SymbolicStop, ZoneCheckLimits,
};
use fsl_eval::simulation::model::{TaskAutomaton, TaskProductSystem, TimedSystem};
use fsl_foundation::stop_record::StopCause;
use fsl_foundation::Setting;
use fsl_replay::ZoneCertificateWire as _;
use fsl_replay::{
    CertificateCheckLimits, CertificateRule, DivergentTarget, QuotientIdentity, Zone,
    ZoneCertificate, ZoneCertificateVerdict,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::route::TestRoot;
use crate::task_product_certificate::{
    accounted_verdict, checked, claim_of, no_release, over_utilised, preempting, rejected,
    releasable, solo, tied, verdict, world_for, Certificate, Stored,
};
use crate::timed_world::{document, world, World, DENSE};
use crate::zone_search::TIMED;

/// These EN-6 correctness fixtures exercise quotient/certificate correctness
/// with an explicit work allowance above the default. FR-239 permits that
/// positive bound; the published 100000 default remains unchanged and is
/// tested separately.
pub(crate) const TASK_PRODUCT_CORRECTNESS_WORK_BOUND: u64 = 1_000_000;

fn assert_search_stop(stop: &SymbolicStop, setting: Setting, bound: u64) {
    assert!(
        matches!(stop,
            SymbolicStop::Stopped(record)
                if record.cause == StopCause::SearchLimit
                    && record.setting == Some(setting.name())
                    && record.bound == Some(bound)
                    && record.needed.is_some_and(|needed| needed.amount == filament_exact::Needed::Exact(bound + 1))
        ),
        "{stop:?}"
    );
}

/// FR-239 "Task-product symbolic pass": the pass charges each symbolic state
/// before storing it, so a bound of one state keeps the initial one and stops
/// at the second.
#[trace("FR-239-AC-8")]
#[test]
fn the_symbolic_pass_charges_each_state_before_storing_it() {
    let world = world_for(
        "H",
        &["a"],
        "taskset H {\n\
         task a periodic 2 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo;\n\
         }\n\
         schedulable HFp on H under fixed_priority;\n",
    );
    let model = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&model, "M", &exec).expect("dense timed model");
    let product = TaskProductSystem::new(timed, "HFp", &exec).expect("checked task product");
    let automaton = TaskAutomaton::new(&product, &exec).expect("checked task automaton");

    let stop = explore_task_symbolic(
        &automaton,
        ZoneCheckLimits { max_symbolic_states: 1, ..ZoneCheckLimits::default() },
        &mut exec,
        <fsl_replay::TaskTransitionTemplate as fsl_replay::TaskTransitionTemplateWire>::same_identity,
    )
    .err();

    assert_search_stop(
        &stop.expect("the state ceiling stops"),
        Setting::ZoneCheckMaxSymbolicStates,
        1,
    );
}

/// FR-239 "Task-product symbolic pass": each distinct discrete task location
/// is one automaton state, charged before it is stored.
#[trace("FR-239-AC-8")]
#[test]
fn the_symbolic_pass_charges_each_automaton_state() {
    let world = world_for(
        "H",
        &["a"],
        "taskset H {\n\
         task a periodic 2 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo;\n\
         }\n\
         schedulable HFp on H under fixed_priority;\n",
    );
    let model = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&model, "M", &exec).expect("dense timed model");
    let product = TaskProductSystem::new(timed, "HFp", &exec).expect("checked task product");
    let automaton = TaskAutomaton::new(&product, &exec).expect("checked task automaton");

    let stop = explore_task_symbolic(
        &automaton,
        ZoneCheckLimits { max_automaton_states: 1, ..ZoneCheckLimits::default() },
        &mut exec,
        <fsl_replay::TaskTransitionTemplate as fsl_replay::TaskTransitionTemplateWire>::same_identity,
    )
    .err();

    assert_search_stop(
        &stop.expect("the automaton ceiling stops"),
        Setting::ZoneCheckMaxAutomatonStates,
        1,
    );
}

fn no_release_emitted(
    world: &World,
    limits: ZoneCheckLimits,
    cancel: &Cancel,
) -> Result<Option<Stored>, fsl_analyze::zone_check::ZoneCheckRefusal> {
    let model = world.system();
    let root = TestRoot::new();
    let exec = root.exec();
    let timed = TimedSystem::new(&model, "M", &exec).expect("a timed source");
    let product = TaskProductSystem::new(timed, "NFp", &exec).expect("a task product");
    let search_root = TestRoot::with_cancel(cancel);
    no_release_task_product_certificate(
        &product,
        fsl_semantics::source::schedule_claim_occurrence(
            claim_of(world, "NFp"),
            exec.bounds(),
            exec.builder(),
        )
        .expect("bounded occurrence")
        .expect("occurrence"),
        limits,
        &mut search_root.exec(),
    )
}

pub(crate) fn unreachable_release() -> World {
    world(&document(&[], &[("fire_a", &["phase"])]), TIMED, &format!(
        "{DENSE}taskset N {{ task a periodic 4 ms deadline 4 ms bcet 1 ms wcet 2 ms priority 1 lo; }}\n\
         schedulable NFp on N under fixed_priority;\n\
         pre Blocked using v on M::Call::fire_a {{ self.phase = 1 }}\n\
         post Fire using v on M::Call::fire_a {{ self.phase = pre(self.phase) }}\n\
         release N.a on M::Call::fire_a;\n"
    ))
}

pub(crate) fn release_after_enable() -> World {
    world(&document(&[], &[("fire_a", &["phase"]), ("enable", &["phase"])]), TIMED, &format!(
        "{DENSE}taskset N {{ task a periodic 4 ms deadline 4 ms bcet 1 ms wcet 2 ms priority 1 lo; }}\n\
         schedulable NFp on N under fixed_priority;\n\
         pre Blocked using v on M::Call::fire_a {{ self.phase = 1 }}\n\
         post Fire using v on M::Call::fire_a {{ self.phase = pre(self.phase) }}\n\
         post Enable using v on M::Call::enable {{ self.phase = 1 }}\n\
         release N.a on M::Call::fire_a;\n"
    ))
}

fn clockful_unreachable_release() -> World {
    world(&document(&["x"], &[("fire_a", &["phase"]), ("tick", &["phase", "x"])]), TIMED, &format!(
        "{DENSE}taskset N {{ task a periodic 4 ms deadline 4 ms bcet 1 ms wcet 2 ms priority 1 lo; }}\n\
         schedulable NFp on N under fixed_priority;\n\
         pre Blocked using v on M::Call::fire_a {{ self.phase = 1 }}\n\
         post Fire using v on M::Call::fire_a {{ self.phase = pre(self.phase) }}\n\
         pre Tick using v on M::Call::tick {{ (self.x >= 1 ms and self.x <= 2 ms) or self.x >= 3 ms }}\n\
         post Ticked using v on M::Call::tick {{ self.phase = pre(self.phase) and self.x = 0 ms }}\n\
         release N.a on M::Call::fire_a;\n"
    ))
}

/// The original clock-place encoding and every source guard part survive
/// transport; the independent checker accepts only the genuine source proof.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-14")]
#[test]
fn clockful_no_release_transport_preserves_context_and_rejects_tampering() {
    let world = clockful_unreachable_release();
    let model = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&model, "M", &exec).expect("timed source");
    let product = TaskProductSystem::new(timed, "NFp", &exec).expect("task product");
    let built = no_release_task_product_certificate(
        &product,
        fsl_semantics::source::schedule_claim_occurrence(
            claim_of(&world, "NFp"),
            exec.bounds(),
            exec.builder(),
        )
        .expect("bounded occurrence")
        .expect("occurrence"),
        ZoneCheckLimits::default(),
        &mut exec,
    )
    .expect("source closes")
    .expect("no reachable release");
    assert!(!built.lu_bounds.lower.is_empty());
    assert!(built.edges.iter().any(|edge| edge.part == Some(0)));
    assert!(
        built.edges.iter().any(|edge| edge.part == Some(1)),
        "both convex source guard parts are retained"
    );
    let wire = checked(&built)
        .to_wire_with_source(json!({}), product.source(), &exec)
        .expect("genuine source metadata writes");
    let (read, identity) = ZoneCertificate::from_wire_with_source(
        &wire,
        built.obligation.clone(),
        product.source(),
        &exec,
    )
    .expect("genuine source metadata reads");
    assert_eq!(identity, json!({}));
    assert_eq!(read.admitted, built.admitted);
    assert_eq!(read.edges.len(), built.edges.len());
    assert_eq!(
        read.edges
            .iter()
            .map(|edge| (edge.from, edge.to, edge.part, &edge.horizon, &edge.silent))
            .collect::<Vec<_>>(),
        built
            .edges
            .iter()
            .map(|edge| (edge.from, edge.to, edge.part, &edge.horizon, &edge.silent))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        read.to_wire_with_source(identity, product.source(), &exec)
            .expect("read source metadata writes"),
        wire
    );
    assert_eq!(
        wire["bounds"][0]["clock"],
        product
            .source()
            .clock_place_identity(0)
            .expect("original clock identity")
    );
    assert_eq!(read.lu_bounds, built.lu_bounds);
    crate::zone_certificate::assert_verdict(
        &verdict(&world, "NFp", &read, CertificateCheckLimits::default())
            .expect("the actual certificate check completes"),
        &ZoneCertificateVerdict::Accepted,
    );
    let decode = |wire: &Value| {
        ZoneCertificate::from_wire_with_source(
            wire,
            built.obligation.clone(),
            product.source(),
            &exec,
        )
        .expect("mutant retains wire shape")
        .0
    };
    let mut lu = wire.clone();
    for row in lu["bounds"].as_array_mut().expect("bounds") {
        row["lower"] = json!({"bound":"-100","strict":false});
        row["upper"] = json!({"bound":"-100","strict":false});
    }
    assert_eq!(
        rejected(verdict(
            &world,
            "NFp",
            &decode(&lu),
            CertificateCheckLimits::default()
        ))
        .0,
        CertificateRule::Malformed
    );
    let mut wrong_clock = wire.clone();
    wrong_clock["bounds"][0]["clock"] = json!("not-the-source-clock");
    assert!(ZoneCertificate::from_wire_with_source(
        &wrong_clock,
        built.obligation.clone(),
        product.source(),
        &exec,
    )
    .is_err());
    let mut fragment = wire.clone();
    fragment["edges"][0]["part"] = json!(999);
    assert!(matches!(
        verdict(
            &world,
            "NFp",
            &decode(&fragment),
            CertificateCheckLimits::default()
        ),
        Ok(ZoneCertificateVerdict::Rejected(_))
    ));
    let mut data = wire.clone();
    data["edges"][0]["transition"]["operation"] = json!("M::Call::not_tick");
    assert!(matches!(
        verdict(
            &world,
            "NFp",
            &decode(&data),
            CertificateCheckLimits::default()
        ),
        Ok(ZoneCertificateVerdict::Rejected(_))
    ));
    let mut horizon = wire.clone();
    horizon["edges"][0]["horizon"] =
        json!([{"place":0,"operator":">=","bound":{"numerator":"1","denominator":"1"}}]);
    let read = decode(&horizon);
    assert_eq!(
        read.edges[0]
            .horizon
            .as_ref()
            .expect("horizon retained")
            .len(),
        1
    );
    assert!(matches!(
        verdict(&world, "NFp", &read, CertificateCheckLimits::default()),
        Ok(ZoneCertificateVerdict::Rejected(_))
    ));
    let mut delay = wire.clone();
    delay["edges"]
        .as_array_mut()
        .expect("edges")
        .push(json!({"node":0,"target":0,"transition":null,"horizon":[]}));
    let read = decode(&delay);
    assert!(read.edges.last().expect("delay").transition.is_none());
    assert_eq!(read.edges.last().expect("delay").horizon, Some(Vec::new()));
    assert_eq!(
        read.to_wire_with_source(json!({}), product.source(), &exec)
            .expect("delay and horizon write unchanged"),
        delay
    );
    let mut delay_part = delay.clone();
    delay_part["edges"]
        .as_array_mut()
        .expect("edges")
        .last_mut()
        .expect("delay")["part"] = json!(0);
    assert!(ZoneCertificate::from_wire_with_source(
        &delay_part,
        built.obligation.clone(),
        product.source(),
        &exec,
    )
    .is_err());
    assert!(matches!(
        verdict(&world, "NFp", &read, CertificateCheckLimits::default()),
        Ok(ZoneCertificateVerdict::Rejected(_))
    ));
}

/// A declared but unreachable release uses the same genuine source closure
/// as a release-free source, including the engine's admission witness.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-14")]
#[test]
fn the_no_reachable_release_producer_certificate_is_accepted_from_its_json() {
    for world in [no_release(), unreachable_release()] {
        let built = no_release_emitted(&world, ZoneCheckLimits::default(), &Cancel::new())
            .expect("source closure runs")
            .expect("no release is reachable");
        assert_eq!(
            built
                .task_product
                .as_ref()
                .expect("member")
                .time_progress
                .method,
            fsl_replay::TaskClosureMethod::ClosedNoReleaseProduct
        );
        let wire = checked(&built)
            .to_wire(json!({}))
            .expect("certificate writes");
        let (read, identity) =
            ZoneCertificate::from_wire(&wire, built.obligation.clone()).expect("certificate reads");
        assert_eq!(identity, json!({}));
        assert_eq!(read.admitted, built.admitted);
        assert_eq!(read.lu_bounds, built.lu_bounds);
        assert_eq!(read.edges.len(), built.edges.len());
        assert_eq!(
            read.edges
                .iter()
                .map(|edge| (edge.from, edge.to, edge.part, &edge.horizon, &edge.silent))
                .collect::<Vec<_>>(),
            built
                .edges
                .iter()
                .map(|edge| (edge.from, edge.to, edge.part, &edge.horizon, &edge.silent))
                .collect::<Vec<_>>()
        );
        assert_eq!(
            read.to_wire(identity).expect("read certificate writes"),
            wire
        );
        crate::zone_certificate::assert_verdict(
            &verdict(&world, "NFp", &read, CertificateCheckLimits::default())
                .expect("the actual certificate check completes"),
            &ZoneCertificateVerdict::Accepted,
        );
    }
    for world in [releasable(), release_after_enable()] {
        assert!(
            no_release_emitted(&world, ZoneCheckLimits::default(), &Cancel::new())
                .expect("source search runs")
                .is_none()
        );
    }
}

/// Release absence alone is insufficient: the source must admit a genuine
/// time-divergent behaviour for the emitted certificate's witness.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-14")]
#[test]
fn a_no_release_source_without_admitted_behaviour_builds_no_certificate() {
    let world = world(&document(&["x"], &[]), TIMED, &format!(
        "{DENSE}taskset N {{ task a periodic 4 ms deadline 4 ms bcet 1 ms wcet 2 ms priority 1 lo; }}\n\
         schedulable NFp on N under fixed_priority;\n\
         time invariant Cap when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n"
    ));
    assert!(
        no_release_emitted(&world, ZoneCheckLimits::default(), &Cancel::new())
            .expect("source search runs")
            .is_none()
    );
}

/// Mutating the emitted member cannot turn the source closure into a
/// different proof; the independent reader rejects the changed bytes.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-14")]
#[test]
fn a_tampered_no_reachable_release_producer_certificate_is_rejected() {
    let world = unreachable_release();
    let built = no_release_emitted(&world, ZoneCheckLimits::default(), &Cancel::new())
        .expect("search")
        .expect("certificate");
    let mut wire = checked(&built).to_wire(json!({})).expect("wire");
    wire["task_product"]["queue_bounds"][0]["work_upper"]["numerator"] = json!("3");
    let (read, _) =
        ZoneCertificate::from_wire(&wire, built.obligation.clone()).expect("shape reads");
    assert_eq!(
        rejected(verdict(
            &world,
            "NFp",
            &read,
            CertificateCheckLimits::default()
        ))
        .0,
        CertificateRule::Malformed
    );
}

/// Source limits and cancellation remain typed; neither produces a certificate.
#[trace("FSpec-TC-371")]
#[test]
fn the_no_release_producer_preserves_source_limits_and_cancellation() {
    let world = unreachable_release();
    assert!(matches!(
        no_release_emitted(
            &world,
            ZoneCheckLimits {
                max_symbolic_states: 0,
                ..ZoneCheckLimits::default()
            },
            &Cancel::new()
        ),
        Err(fsl_analyze::zone_check::ZoneCheckRefusal::Stopped(
            fsl_analyze::zone_check::ZoneStop::LimitReached(
                fsl_analyze::zone_check::ZoneCheckLimit::MaxSymbolicStates(0)
            )
        ))
    ));
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancel);
    assert!(matches!(
        no_release_emitted(&world, ZoneCheckLimits::default(), fixture.bounds().cancel()),
        Err(fsl_analyze::zone_check::ZoneCheckRefusal::Stopped(
            fsl_analyze::zone_check::ZoneStop::Cancelled
        ))
    ));
}

type Cells = Vec<Option<(String, bool)>>;

fn zone_cells(zone: &Zone) -> Cells {
    let root = TestRoot::new();
    let exec = root.exec();
    let mut cells = Vec::new();
    for i in 0..zone.dim() {
        for j in 0..zone.dim() {
            cells.push(
                zone.bound(i, j, &exec)
                    .expect("a bound")
                    .map(|(value, strict)| (value.fixture_to_string(), strict)),
            );
        }
    }
    cells
}

fn dbm_cells(zone: &fsl_analyze::zone_check::Dbm) -> Cells {
    let mut cells = Vec::new();
    for i in 0..zone.dim() {
        for j in 0..zone.dim() {
            cells.push(match zone.bound(i, j).expect("a bound") {
                fsl_analyze::zone_check::Bound::Finite { value, strict } => {
                    Some((value.to_string(), *strict))
                }
                fsl_analyze::zone_check::Bound::Infinite => None,
            });
        }
    }
    cells
}

fn engine_graph_with_work_bound(
    world: &World,
    claim: &str,
    max_check_work: u64,
) -> (SymbolicGraph, Stored) {
    let model = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&model, "M", &exec).expect("dense timed model");
    let product = TaskProductSystem::new(timed, claim, &exec).expect("checked task product");
    let automaton = TaskAutomaton::new(&product, &exec).expect("checked task automaton");
    let graph = explore_task_symbolic(
        &automaton,
        ZoneCheckLimits { max_check_work: Some(max_check_work), ..ZoneCheckLimits::default() },
        &mut exec,
        <fsl_replay::TaskTransitionTemplate as fsl_replay::TaskTransitionTemplateWire>::same_identity,
    )
    .expect("the engine closes the product");
    let occurrence = fsl_semantics::source::schedule_claim_occurrence(
        claim_of(world, claim),
        exec.bounds(),
        exec.builder(),
    )
    .expect("bounded occurrence")
    .expect("an occurrence");
    let certificate =
        task_product_certificate(&automaton, &graph, occurrence, &exec).expect("a certificate");
    (graph, certificate)
}

fn engine_graph(world: &World, claim: &str) -> (SymbolicGraph, Stored) {
    engine_graph_with_work_bound(
        world,
        claim,
        Setting::ZoneCheckMaxCheckWork.default_bound().unwrap(),
    )
}

/// One vertex: key octets and its zone cells.
type Vertex = (Vec<u8>, Cells);

/// The sets compared: vertices as (key octets, zone), discrete edges and
/// delay edges between such vertices.
#[derive(Debug, Eq, PartialEq)]
struct Shape {
    vertices: BTreeSet<Vertex>,
    discrete: BTreeSet<(Vertex, String, Vertex)>,
    time: BTreeSet<(Vertex, Vertex)>,
    initials: BTreeSet<Vertex>,
    subtractions: BTreeSet<(String, String, String)>,
}

fn engine_shape(graph: &SymbolicGraph) -> Shape {
    let at = |index: usize| {
        let vertex = &graph.vertices[index];
        (vertex.key.as_bytes().to_vec(), dbm_cells(&vertex.zone))
    };
    let identity = |index: usize| match &graph.identities[index] {
        fsl_analyze::zone_check::SymbolicIdentity::Source(transition) => {
            fsl_replay::task_source_transition_wire(transition)
                .expect("a spelling")
                .to_string()
        }
        fsl_analyze::zone_check::SymbolicIdentity::Template(template) => {
            template.to_wire().expect("a spelling").to_string()
        }
    };
    Shape {
        vertices: (0..graph.vertices.len()).map(at).collect(),
        discrete: graph
            .discrete
            .iter()
            .map(|edge| (at(edge.from), identity(edge.identity), at(edge.to)))
            .collect(),
        time: graph.time.iter().map(|&(a, b)| (at(a), at(b))).collect(),
        initials: graph
            .initials
            .iter()
            .flat_map(|initial| initial.vertices.iter().map(|&v| at(v)))
            .collect(),
        subtractions: graph
            .subtractions
            .iter()
            .map(|row| {
                (
                    row.template.to_wire().expect("a spelling").to_string(),
                    row.clock.clone(),
                    row.constant.to_string(),
                )
            })
            .collect(),
    }
}

fn checker_shape(world: &World, claim: &str, certificate: &Certificate) -> Shape {
    let (verdict, quotient) = accounted_verdict(
        world,
        claim,
        certificate,
        CertificateCheckLimits {
            max_check_work: 100_000_000,
            ..CertificateCheckLimits::default()
        },
        &Cancel::new(),
    )
    .expect("the actual independent check completes");
    crate::zone_certificate::assert_verdict(&verdict, &ZoneCertificateVerdict::Accepted);
    let quotient = quotient.expect("the accepted task-product check returns its actual graph");
    let at = |index: usize| {
        let vertex = &quotient.vertices[index];
        (vertex.key.as_bytes().to_vec(), zone_cells(&vertex.zone))
    };
    let identity = |index: usize| match &quotient.identities[index] {
        QuotientIdentity::Source(transition) => fsl_replay::task_source_transition_wire(transition)
            .expect("a spelling")
            .to_string(),
        QuotientIdentity::Template(template) => template.to_wire().expect("a spelling").to_string(),
    };
    Shape {
        vertices: (0..quotient.vertices.len()).map(at).collect(),
        discrete: quotient
            .discrete
            .iter()
            .map(|edge| (at(edge.from), identity(edge.identity), at(edge.to)))
            .collect(),
        time: quotient.time.iter().map(|&(a, b)| (at(a), at(b))).collect(),
        initials: quotient
            .initials
            .iter()
            .flat_map(|initial| initial.vertices.iter().map(|&v| at(v)))
            .collect(),
        subtractions: quotient
            .subtractions
            .iter()
            .map(|row| {
                (
                    row.transition.to_wire().expect("a spelling").to_string(),
                    row.clock.clone(),
                    row.constant.fixture_to_string(),
                )
            })
            .collect(),
    }
}

const SETS: &[(&str, &str)] = &[
    ("solo", "SFp"),
    ("solo", "SEdf"),
    ("tied", "EEdf"),
    ("preempting", "QFp"),
    ("preempting", "QEdf"),
];

fn set(name: &str) -> World {
    match name {
        "solo" => solo(),
        "tied" => tied(),
        "preempting" => preempting(),
        other => panic!("no set {other}"),
    }
}

/// A round trip retains an emitted witness. Its divergent target is not
/// written, so canonical wire equality alone cannot attest that target.
#[trace("FSpec-TC-371")]
#[test]
fn the_wire_omits_the_admitted_witness_target() {
    for (name, claim) in SETS {
        let world = set(name);
        let (_, certificate) =
            engine_graph_with_work_bound(&world, claim, TASK_PRODUCT_CORRECTNESS_WORK_BOUND);
        let occurrence = certificate.obligation.clone();
        let original_wire = checked(&certificate)
            .to_wire(json!({}))
            .expect("the emitted certificate writes");
        let (original_read, identity) =
            ZoneCertificate::from_wire(&original_wire, occurrence.clone())
                .expect("the emitted certificate reads");
        assert_eq!(identity, json!({}));
        assert_eq!(original_read.admitted, certificate.admitted, "{claim}");
        assert_eq!(
            original_read
                .to_wire(identity)
                .expect("read certificate writes"),
            original_wire
        );
        let mut changed = checked(&certificate);
        changed
            .admitted
            .as_mut()
            .expect("a divergence witness")
            .target = DivergentTarget::Quiescent(certificate.nodes.len());
        let wire = changed
            .to_wire(json!({}))
            .expect("the target is not encoded");
        let (read, identity) =
            ZoneCertificate::from_wire(&wire, occurrence.clone()).expect("the wire still decodes");
        assert_ne!(read.admitted, changed.admitted, "{claim}");
        assert_eq!(
            read.to_wire(identity).expect("read certificate writes"),
            wire
        );
    }
}

/// FR-418: the engine's closed quotient (its own DBM and region walk) equals
/// the quotient the checker recomputes, vertex for vertex, edge for edge, so
/// a bug in one that the certificates of one side alone would hide shows.
#[trace("FSpec-TC-371")]
#[test]
fn the_engine_quotient_equals_the_checker_quotient() {
    for (name, claim) in SETS {
        let world = set(name);
        let (graph, certificate) =
            engine_graph_with_work_bound(&world, claim, TASK_PRODUCT_CORRECTNESS_WORK_BOUND);
        assert_eq!(
            engine_shape(&graph),
            checker_shape(&world, claim, &checked(&certificate)),
            "{claim}"
        );
    }
}

/// FR-418-AC-11, AC-13: the certificate the engine writes is accepted by the
/// checker after a round trip through its JSON, so the proof rests on the
/// emitted bytes.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-11")]
#[test]
fn the_engine_certificate_is_accepted_by_the_checker_from_its_json() {
    for (name, claim) in SETS {
        let world = set(name);
        let (_, certificate) =
            engine_graph_with_work_bound(&world, claim, TASK_PRODUCT_CORRECTNESS_WORK_BOUND);
        let check_limits = CertificateCheckLimits {
            max_check_work: TASK_PRODUCT_CORRECTNESS_WORK_BOUND,
            ..CertificateCheckLimits::default()
        };
        crate::zone_certificate::assert_verdict(
            &verdict(&world, claim, &checked(&certificate), check_limits).expect("the check runs"),
            &ZoneCertificateVerdict::Accepted,
        );
        let wire = checked(&certificate).to_wire(json!({})).expect("a wire");
        let (read, _) =
            ZoneCertificate::<OccurrenceKey>::from_wire(&wire, certificate.obligation.clone())
                .expect("the wire reads");
        assert_eq!(read.to_wire(json!({})).expect("a wire"), wire, "{claim}");
        crate::zone_certificate::assert_verdict(
            &verdict(&world, claim, &read, check_limits).expect("the check runs"),
            &ZoneCertificateVerdict::Accepted,
        );
    }
}

/// FR-418-AC-11: the JSON the engine's certificate is written as, by digest.
#[trace("FSpec-FR-418-AC-11")]
#[test]
fn the_engine_certificate_wire_bytes_are_pinned() {
    use sha2::{Digest, Sha256};
    let digests: Vec<String> = SETS
        .iter()
        .map(|(name, claim)| {
            let world = set(name);
            let (_, certificate) =
                engine_graph_with_work_bound(&world, claim, TASK_PRODUCT_CORRECTNESS_WORK_BOUND);
            let wire = checked(&certificate)
                .to_wire(json!({}))
                .expect("a wire")
                .to_string();
            let digest: String = Sha256::digest(wire.as_bytes())
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect();
            format!("{claim} {} {digest}", wire.len())
        })
        .collect();
    assert_eq!(
        digests,
        [
            "SFp 20107 fc7e6144f309353f53187ab40841869924e8352b2b6bd915289be5381b7899e3",
            "SEdf 20107 fc7e6144f309353f53187ab40841869924e8352b2b6bd915289be5381b7899e3",
            "EEdf 124107 b5d00098bf8fb717ceeabb6101257001421b258a8e1c03e1ebdbea09cba3a99c",
            "QFp 147316 fc83fe60517883c8267022ae24609fc89066b474da74683762dd763fa62ecaf1",
            "QEdf 147999 acde8058d4569d9820e03686243efbc5501df7453fe8e65c058c9a057c726cee",
        ]
    );
}

fn tampered(
    world: &World,
    claim: &str,
    change: impl FnOnce(&mut Value),
) -> Result<ZoneCertificateVerdict, fsl_replay::ZoneCertificateRefusal<OccurrenceKey>> {
    tampered_with_limits(world, claim, CertificateCheckLimits::default(), change)
}

fn tampered_with_limits(
    world: &World,
    claim: &str,
    limits: CertificateCheckLimits,
    change: impl FnOnce(&mut Value),
) -> Result<ZoneCertificateVerdict, fsl_replay::ZoneCertificateRefusal<OccurrenceKey>> {
    let (_, certificate) = engine_graph(world, claim);
    let mut wire = checked(&certificate).to_wire(json!({})).expect("a wire");
    change(&mut wire);
    let (read, _) = ZoneCertificate::<OccurrenceKey>::from_wire(&wire, certificate.obligation)
        .expect("the tampered wire still reads");
    verdict(world, claim, &read, limits)
}

/// The rule `QFp`'s certificate is rejected with after `change` edits its
/// wire.
fn rule_after(change: impl FnOnce(&mut Value)) -> CertificateRule {
    rejected(tampered_with_limits(
        &preempting(),
        "QFp",
        super::task_product_certificate::correctness_limits(),
        change,
    ))
    .0
}

/// An emitted certificate edited on the wire is rejected with the checker's
/// own rule: a changed member (FR-418-AC-11), a dropped edge, a retargeted
/// edge, squeezed zones, and (FR-418-AC-19) an extra node and an extra edge.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-19")]
#[test]
fn a_tampered_emitted_certificate_is_rejected() {
    // `max_jobs` of the first task one too many.
    assert_eq!(
        rule_after(|wire| {
            let jobs = wire["task_product"]["queue_bounds"][0]["max_jobs"]
                .as_u64()
                .expect("a count");
            wire["task_product"]["queue_bounds"][0]["max_jobs"] = json!(jobs + 1);
        }),
        CertificateRule::Malformed,
    );
    // The last edge dropped.
    assert_eq!(
        rule_after(|wire| {
            wire["edges"].as_array_mut().expect("edges").pop();
        }),
        CertificateRule::SuccessorMissing,
    );
    // Every node squeezed to a point.
    assert_eq!(
        rule_after(|wire| {
            for node in wire["nodes"].as_array_mut().expect("nodes") {
                for row in node["zone"].as_array_mut().expect("a zone") {
                    for entry in row.as_array_mut().expect("a row") {
                        if entry != "infinity" {
                            entry["bound"] = json!("0");
                            entry["strict"] = json!(false);
                        }
                    }
                }
            }
        }),
        CertificateRule::SuccessorMissing,
    );
    // A node nothing reaches.
    assert_eq!(
        rule_after(|wire| {
            let nodes = wire["nodes"].as_array_mut().expect("nodes");
            let copy = nodes[0].clone();
            nodes.push(copy);
        }),
        CertificateRule::UnreachedNode,
    );
    // An edge the recomputation does not produce.
    assert_eq!(
        rule_after(|wire| {
            let edges = wire["edges"].as_array_mut().expect("edges");
            let copy = edges[0].clone();
            edges.push(copy);
        }),
        CertificateRule::ExtraEdge,
    );
}

/// FR-418: the engine does not state a proof for an over-utilised set: a
/// deadline miss is reachable in its quotient, so no certificate is built.
#[trace("FSpec-TC-371")]
#[test]
fn no_certificate_is_built_for_a_reachable_miss() {
    let world = over_utilised();
    let model = world.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&model, "M", &exec).expect("dense timed model");
    let product = TaskProductSystem::new(timed, "OFp", &exec).expect("checked task product");
    let automaton = TaskAutomaton::new(&product, &exec).expect("checked task automaton");
    // The pass stops at the first reachable miss, so the whole quotient is
    // never explored and the concrete search refutes promptly.
    assert!(matches!(
        explore_task_symbolic(
            &automaton,
            ZoneCheckLimits::default(),
            &mut exec,
            <fsl_replay::TaskTransitionTemplate as fsl_replay::TaskTransitionTemplateWire>::same_identity,
        ),
        Err(SymbolicStop::Missed)
    ));
}

/// The engine's pass obeys its work limit and the cancel (the analyze-level
/// FR-418-AC-20 test is `a_small_max_check_work_settles_limit_reached`).
#[trace("FSpec-TC-371", "FR-239-AC-8", "FR-277-AC-1", "FR-281-AC-12")]
#[test]
fn the_symbolic_pass_stops_at_its_work_limit_and_on_cancel() {
    let world = preempting();
    let model = world.system();
    let root = TestRoot::new();
    let exec = root.exec();
    let timed = TimedSystem::new(&model, "M", &exec).expect("dense timed model");
    let product = TaskProductSystem::new(timed, "QFp", &exec).expect("checked task product");
    let automaton = TaskAutomaton::new(&product, &exec).expect("checked task automaton");
    for bound in [0, 1, 10] {
        let root = TestRoot::new();
        let stop = explore_task_symbolic(
                &automaton,
                ZoneCheckLimits { max_check_work: Some(bound), ..ZoneCheckLimits::default() },
                &mut root.exec(),
                <fsl_replay::TaskTransitionTemplate as fsl_replay::TaskTransitionTemplateWire>::same_identity,
            ).err().expect("the visit ceiling stops");
        assert_search_stop(&stop, Setting::ZoneCheckMaxCheckWork, bound);
    }
    for cause in [
        filament_exact::CancelCause::Requested,
        filament_exact::CancelCause::Deadline,
    ] {
        let (fixture, expected) = match cause {
            CancelCause::Requested => {
                let cancel = Cancel::new();
                cancel.cancel(cause);
                (
                    FixtureContext::new().with_cancel(cancel),
                    StopCause::Cancelled,
                )
            }
            CancelCause::Deadline => (FixtureContext::new().with_deadline(), StopCause::Deadline),
        };
        let root = TestRoot::with_cancel(fixture.bounds().cancel());
        assert!(matches!(
            explore_task_symbolic(
                &automaton,
                ZoneCheckLimits::default(),
                &mut root.exec(),
                <fsl_replay::TaskTransitionTemplate as fsl_replay::TaskTransitionTemplateWire>::same_identity,
            ),
            Err(SymbolicStop::Stopped(record)) if record.cause == expected
        ));
    }
}

/// A receiver reference whose `object_type` is `null` is not an effective-id
/// object (the spine's `read_effective` refuses a null root), so the wire is
/// not read.
#[trace("FSpec-TC-371")]
#[test]
fn a_null_receiver_object_type_is_not_read() {
    let world = preempting();
    let (_, certificate) = engine_graph(&world, "QFp");
    let mut wire = checked(&certificate).to_wire(json!({})).expect("a wire");
    let edge = wire["edges"]
        .as_array_mut()
        .expect("edges")
        .iter_mut()
        .find(|edge| edge["transition"]["source_transition"]["receiver"].is_object())
        .expect("an edge with a source receiver");
    edge["transition"]["source_transition"]["receiver"]["object_type"] = Value::Null;
    let refusal = ZoneCertificate::<OccurrenceKey>::from_wire(&wire, certificate.obligation)
        .expect_err("a null object type is refused");
    assert!(
        format!("{refusal:?}").contains("object_type"),
        "the refusal names the member: {refusal:?}"
    );
}
