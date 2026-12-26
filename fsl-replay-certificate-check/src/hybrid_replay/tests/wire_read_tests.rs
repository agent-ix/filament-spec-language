// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-450-AC-21: `from_wire` reads back what `to_wire` writes, and refuses
//! each one-member mutation at that member's pointer.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::*;
use crate::shared_wire::WireDefectKind as Kind;

fn shape(pointer: &str, kind: Kind) -> HybridWireRefusal {
    HybridWireRefusal::Shape {
        pointer: pointer.parse().expect("a pointer"),
        kind,
    }
}

fn refused(pointer: &str, fault: TraceFault) -> HybridWireRefusal {
    HybridWireRefusal::Trace(TraceRefusal {
        pointer: pointer.parse().expect("a pointer"),
        fault,
    })
}

fn with_wire<R>(read: impl FnOnce(&fsl_foundation::identity_text::WireLimits<'_>) -> R) -> R {
    fsl_eval::simulation::test_route::with_ctx(|ctx| {
        read(&fsl_foundation::identity_text::WireLimits::new(
            ctx.bounds(),
            ctx.builder(),
        ))
    })
}

fn write_trace(trace: &HybridTrace, model: &CheckedHybridModel) -> Value {
    with_wire(|limits| trace.to_wire(model, limits).expect("trace fits"))
}

fn read_trace(wire: &Value, model: &CheckedHybridModel) -> Result<HybridTrace, HybridWireRefusal> {
    with_wire(|limits| HybridTrace::from_wire(wire, model, limits))
}

fn write_counterexample(input: &HybridCounterexample, model: &CheckedHybridModel) -> Value {
    with_wire(|limits| {
        input
            .to_wire(model, &|_| Value::Null, limits)
            .expect("counterexample fits")
    })
}

fn read_counterexample(
    wire: &Value,
    model: &CheckedHybridModel,
) -> Result<HybridCounterexample, HybridWireRefusal> {
    with_wire(|limits| HybridCounterexample::from_wire(wire, model, limits))
}

fn read_counterexample_with_package(
    wire: &Value,
    model: &CheckedHybridModel,
    package: Option<&UndefinedPackage<'_>>,
) -> Result<HybridCounterexample, HybridWireRefusal> {
    with_wire(|limits| HybridCounterexample::from_wire_with(wire, model, package, limits))
}

#[trace("FR-450-AC-21")]
#[test]
fn a_trace_and_a_formula_counterexample_read_back_to_themselves() {
    let unit = braking_unit(FLOW, "v = 0");
    let model = &unit.graph.hybrid_models()[0];
    let plain = braking_trace(10, 0);
    let mut with_delta = braking_trace(10, 0);
    with_delta.delta = Some(q(1, 100));
    with_delta.loop_to = Some(0);
    let mut finite = braking_trace(10, 0);
    finite.end = Some(before(n(12), &[n(0), n(2), n(12)]));
    for trace in [plain, with_delta, finite] {
        assert_eq!(
            read_trace(&write_trace(&trace, model), model),
            Ok(copy_trace(
                &trace,
                &HybridCheck::replay(&HybridReplayBounds::unlimited())
            ))
        );
        let counterexample = HybridCounterexample {
            kind: HybridCounterexampleKind::Formula,
            trace,
        };
        let wire = write_counterexample(&counterexample, model);
        assert_eq!(read_counterexample(&wire, model), Ok(counterexample));
    }
}

#[trace("FR-450-AC-21")]
#[test]
fn each_trace_member_mutation_is_refused_at_its_pointer() {
    let unit = braking_unit(FLOW, "v = 0");
    let model = &unit.graph.hybrid_models()[0];
    let base = write_trace(&braking_trace(10, 0), model);
    let set = |at: &str, value: Value| {
        let mut wire = base.clone();
        let (parent, key) = at.rsplit_once('/').unwrap();
        let target = wire.pointer_mut(parent).unwrap();
        match target {
            Value::Array(items) => items[key.parse::<usize>().unwrap()] = value,
            _ => {
                target[key] = value;
            }
        }
        wire
    };
    let remove = |at: &str| {
        let mut wire = base.clone();
        let (parent, key) = at.rsplit_once('/').unwrap();
        wire.pointer_mut(parent)
            .unwrap()
            .as_object_mut()
            .unwrap()
            .remove(key);
        wire
    };
    let half = json!({"numerator": "2", "denominator": "4"});
    let cases: Vec<(Value, HybridWireRefusal)> = vec![
        (remove("/start"), shape("/start", Kind::Missing)),
        (remove("/jumps"), shape("/jumps", Kind::Missing)),
        (
            remove("/jumps/0/transition"),
            shape("/jumps/0/transition", Kind::Missing),
        ),
        (
            remove("/jumps/0/state"),
            shape("/jumps/0/state", Kind::Missing),
        ),
        (
            remove("/start/enclosure/v"),
            shape("/start/enclosure/v", Kind::Missing),
        ),
        (
            remove("/jumps/0/before/time"),
            shape("/jumps/0/before/time", Kind::Missing),
        ),
        (
            set("/extra", json!(1)),
            shape("/extra", Kind::UnknownMember),
        ),
        (
            set("/start/enclosure/zz", json!(1)),
            shape("/start/enclosure/zz", Kind::Invalid),
        ),
        (
            set("/jumps/0/extra", json!(1)),
            shape("/jumps/0/extra", Kind::UnknownMember),
        ),
        (set("/jumps", json!(1)), shape("/jumps", Kind::WrongKind)),
        (set("/start", json!([])), shape("/start", Kind::WrongKind)),
        (
            set("/start/mode", json!(5)),
            shape("/start/mode", Kind::WrongKind),
        ),
        (
            set("/jumps/0/transition", json!("0")),
            shape("/jumps/0/transition", Kind::WrongKind),
        ),
        (
            set("/jumps/0/transition", json!(-1)),
            shape("/jumps/0/transition", Kind::Invalid),
        ),
        (
            set("/start/time/lower/numerator", json!(5)),
            shape("/start/time/lower/numerator", Kind::WrongKind),
        ),
        (
            set("/start/time/lower/numerator", json!("01")),
            shape("/start/time/lower/numerator", Kind::Invalid),
        ),
        (
            set("/start/time/lower", half),
            shape("/start/time/lower", Kind::Invalid),
        ),
        (
            set("/jumps/0/state/time/upper/denominator", json!("0")),
            shape("/jumps/0/state/time/upper", Kind::Invalid),
        ),
        (
            set("/start/mode", json!("Nope")),
            refused("/start/mode", TraceFault::UnknownMode),
        ),
        (
            set("/delta", json!({"numerator": "-1", "denominator": "1"})),
            refused("/delta", TraceFault::NegativeDelta),
        ),
        (
            set("/loop", json!(1)),
            refused("/loop", TraceFault::LoopNotBeforeLast),
        ),
        (
            set(
                "/start/time/lower",
                json!({"numerator": "5", "denominator": "1"}),
            ),
            refused("/start/time", TraceFault::InvertedInterval),
        ),
    ];
    for (wire, expected) in cases {
        assert_eq!(read_trace(&wire, model), Err(expected), "{wire}");
    }
}

#[trace("FR-450-AC-21")]
#[test]
fn a_counterexample_refusal_is_prefixed_with_the_trace_pointer() {
    let unit = braking_unit(FLOW, "v = 0");
    let model = &unit.graph.hybrid_models()[0];
    let formula = HybridCounterexample {
        kind: HybridCounterexampleKind::Formula,
        trace: braking_trace(10, 0),
    };
    let base = write_counterexample(&formula, model);
    let mut missing = base.clone();
    missing["trace"].as_object_mut().unwrap().remove("start");
    assert_eq!(
        read_counterexample(&missing, model),
        Err(shape("/trace/start", Kind::Missing))
    );
    let mut looped = base.clone();
    looped["trace"]["loop"] = json!(1);
    assert_eq!(
        read_counterexample(&looped, model),
        Err(refused("/trace/loop", TraceFault::LoopNotBeforeLast))
    );
    let mut undefined = base.clone();
    undefined["kind"] = json!({"type": "undefined-evaluation"});
    assert_eq!(
        read_counterexample(&undefined, model),
        Err(shape("/kind", Kind::Invalid))
    );
    let mut tagged = base.clone();
    tagged["type"] = json!("model-counterexample");
    assert_eq!(
        read_counterexample(&tagged, model),
        Err(shape("/type", Kind::Invalid))
    );
    let mut extra = base;
    extra["extra"] = json!(1);
    assert_eq!(
        read_counterexample(&extra, model),
        Err(shape("/extra", Kind::UnknownMember))
    );
}

/// FR-450-AC-21: kind `undefined-evaluation` reads back through the one
/// decoder the provider answer reader also uses, and each mutation of its
/// members is refused at its pointer.
#[trace("FR-450-AC-21")]
#[test]
fn an_undefined_evaluation_counterexample_reads_back_and_refuses_each_mutation() {
    use crate::hybrid::hybrid_locus_wire;
    let unit = braking_unit(FLOW, "v = 0");
    let text = format!("{HEADER}{FUNCTIONS}{}{CLAIMS}", braking(FLOW, "v = 0"));
    let compiled = crate::compile_package(crate::CompileRequest::new(
        crate::CompileUnit {
            source: SourceIdentity::new("test", "hybrid-readback"),
            package_name: "fixture".into(),
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &crate::spine::DependencyInput::default(),
        crate::StageLimits::default(),
        crate::ReplayLimits::default(),
    ))
    .expect("the unit compiles");
    let graph_value: Value =
        serde_json::from_slice(compiled.package().bytes()).expect("the emitted graph document");
    let wire = with_wire(|limits| {
        fsl_package_base::wire_id::WireGraph::of_package_value(
            &graph_value,
            limits.bounds,
            limits.storage,
        )
        .expect("the emitted graph")
    });
    let index = unit
        .claims
        .iter()
        .position(|name| name == "Defined")
        .expect("the claim");
    let model = &unit.graph.hybrid_models()[0];
    let Ok(ExactReplay::Reproduced(mut found)) =
        exact_replay(&unit, claim(&unit, "Defined"), &braking_trace(10, 0))
    else {
        panic!("the trace reproduces the undefined evaluation");
    };
    let HybridCounterexampleKind::UndefinedEvaluation { at, .. } = &mut found.kind else {
        panic!("the kind is undefined-evaluation");
    };
    let locus = hybrid_locus_wire(&unit, &wire, index, &at.locus).expect("a term node");
    // The wire carries the instant as an interval: a read value holds it.
    at.time_interval = Some(with_wire(|limits| {
        ExactInterval::point(q(15, 2), limits.bounds, limits.storage).expect("time fits")
    }));
    let package = UndefinedPackage::Source {
        graph: &unit.graph,
        claim: index,
        wire: &wire,
    };
    let base = with_wire(|limits| {
        found
            .to_wire(model, &|_| locus.clone(), limits)
            .expect("found fits")
    });
    let round_trip = read_counterexample_with_package(&base, model, Some(&package))
        .expect("the undefined counterexample reads back");
    assert_eq!(round_trip.kind, found.kind);
    assert_eq!(round_trip.trace, found.trace);
    assert_eq!(
        read_counterexample(&base, model),
        Err(shape("/kind", Kind::Invalid))
    );
    let mutate = |at: &str, value: Value| {
        let mut wire = base.clone();
        let (parent, key) = at.rsplit_once('/').unwrap();
        wire.pointer_mut(parent).unwrap()[key] = value;
        wire
    };
    let mut no_locus = base.clone();
    no_locus["kind"]["where"]
        .as_object_mut()
        .unwrap()
        .remove("locus");
    let cases = vec![
        (no_locus, shape("/kind/where/locus", Kind::Missing)),
        (
            mutate("/kind/cause", json!("outside-capture-range")),
            shape("/kind/cause", Kind::Invalid),
        ),
        (
            mutate("/kind/cause", json!(1)),
            shape("/kind/cause", Kind::WrongKind),
        ),
        (
            mutate("/kind/cause", json!("")),
            shape("/kind/cause", Kind::Invalid),
        ),
        (
            mutate("/kind/where/position", json!(-1)),
            shape("/kind/where/position", Kind::Invalid),
        ),
        (
            mutate("/kind/where/position", json!("0")),
            shape("/kind/where/position", Kind::WrongKind),
        ),
        (
            mutate("/kind/where/locus", json!({"node": 999_999})),
            shape("/kind/where/locus", Kind::Invalid),
        ),
        (
            mutate(
                "/kind/where/time/lower",
                json!({"numerator": "9", "denominator": "1"}),
            ),
            shape("/kind/where/time", Kind::Invalid),
        ),
        (
            mutate("/kind/where/extra", json!(1)),
            shape("/kind/where/extra", Kind::UnknownMember),
        ),
    ];
    for (wire, expected) in cases {
        assert_eq!(
            read_counterexample_with_package(&wire, model, Some(&package)),
            Err(expected),
            "{wire}"
        );
    }
}
