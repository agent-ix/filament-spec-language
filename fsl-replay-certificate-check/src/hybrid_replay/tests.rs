// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-450 (TC-1221): static and exact replay of hybrid traces against
//! models and claims checked from real source: S1 (`fsl_cst::parse`), S2
//! (`fsl_forms::build_unit`), the assembler, then
//! `PackageDeclarations::check`.

use filament_exact::Rational;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::SourceIdentity;
use fsl_replay_base::hybrid_replay::real::ExactRealExt as _;
use fsl_replay_base::test_support::prelude::*;
use crate::certificate::exact_ops::Route;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckedHybridClaim, HybridTerm, ModeIndex, PackageDeclarations};
use ix_trace_rs::trace;

use super::expand::Expander;
use super::interval::{IValue, Interval, IntervalEvaluator};
use super::poly::Poly;
use super::*;
use crate::hybrid_plugin_proof_record;

mod activation_tests;
mod certificate_tests;
mod quantifier_tests;
mod wire_read_tests;

fn limited(steps: u64) -> HybridReplayBounds {
    HybridReplayBounds::new(steps, filament_exact::Cancel::new())
}

fn read_graph(bytes: &[u8]) -> fsl_package_base::wire_id::WireGraph {
    let value: serde_json::Value = serde_json::from_slice(bytes).expect("the emitted graph document");
    fsl_eval::simulation::test_route::with_ctx(|ctx| {
        fsl_package_base::wire_id::WireGraph::of_package_value(
            &value,
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("the emitted graph")
    })
}

fn is_step_stop<T>(result: &Result<T, HybridReplayRefusal>) -> bool {
    matches!(
        result,
        Err(HybridReplayRefusal::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::SearchLimit
                && stop.setting == Some(MAX_REPLAY_STEPS)
    )
}

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     profile p = \"filament.temporal.infinite-trace/v1\";\n\
     profile t = \"filament.temporal.timed/v1\";\n\
     dimension Time;\n\
     unit s : Time = rational(1, 1);\n\
     unit ms : Time = rational(1, 1000) * s;\n";

/// `drag` is not recursive, but its body calls the recursive `slow`, whose
/// `decreases` measure is its `Int` parameter: the only way a hybrid term
/// reaches a recursive call, since a hybrid term passes no real to an
/// `Integer` or `Int` parameter (FSpec FR-193).
const FUNCTIONS: &str = "function slow using v(s: Rational[-100, 100; 1, 1], n: Int[0, 9]): \
     Rational[-100, 100; 1, 1] pure decreases(n) \
     { if n > 0 and s > rational(0, 1) then slow(s, n - 1) else s }\n\
     function drag using v(s: Rational[-100, 100; 1, 1]): Rational[-100, 100; 1, 1] pure \
     { slow(s, if s > rational(0, 1) then 1 else 2) }\n";

/// FR-447's `Braking`, with `Moving`'s flow and guard replaceable.
fn braking(flow: &str, guard: &str) -> String {
    format!(
        "hybrid Braking using p {{\n\
           mode Moving invariant {{ v >= 0 and v <= 20 and a >= 1 and a <= 2 }}\n\
             flow {{ {flow} }}\n\
             transition to Stopped when {{ {guard} }} reset {{ v = 0 }};\n\
           mode Stopped invariant {{ v = 0 }}\n\
             flow {{ v' = 0; a' = 0; t' = 1; }}\n\
         }}\n"
    )
}

const FLOW: &str = "v' = -a; a' = 0; t' = 1;";

const CLAIMS: &str =
    "temporal SlowEnough using p over (h: Braking) clock \"model-time\" on origin {\n\
       always [0, 10] holds(h.v < 30)\n\
     }\n\
     temporal Positive using p over (h: Braking) clock \"model-time\" on origin {\n\
       always [0, 12] holds(h.v > 0)\n\
     }\n\
     temporal Defined using p over (h: Braking) clock \"model-time\" on origin {\n\
       always [0, 12] holds(1 / (h.v - 5) != 0)\n\
     }\n\
     temporal Bounded using p over (h: Braking) clock \"model-time\" on origin {\n\
       always [0, 12] holds(1 / (h.v - 5) < 100)\n\
     }\n\
     temporal BoundedTo using t over (h: Braking) clock \"model-time\" on origin {\n\
       always [0 s, 7495 ms] holds(1 / (h.v - 5) < 100)\n\
     }\n\
     temporal BoundedBefore using t over (h: Braking) clock \"model-time\" on origin {\n\
       always [0 s, 7495 ms) holds(1 / (h.v - 5) < 100)\n\
     }\n\
     temporal Dragged using p over (h: Braking) clock \"model-time\" on origin {\n\
       always [0, 12] holds(drag(h.v) < 100)\n\
     }\n";

/// A checked unit and the declared names of its hybrid claims, in the order
/// `SourceCheckedGraph::hybrid_claims` lists them (a checked claim keeps no name).
struct Unit {
    graph: SourceCheckedGraph,
    claims: Vec<String>,
}

impl std::ops::Deref for Unit {
    type Target = SourceCheckedGraph;

    fn deref(&self) -> &SourceCheckedGraph {
        &self.graph
    }
}

fn check(declarations: &str) -> Unit {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{FUNCTIONS}{declarations}");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let graph = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_owned(),
            unit,
            Vec::new(),
            Vec::new(),
            ctx.bounds(),
            ctx.builder(),
        )
        .unwrap_or_else(|refusal| panic!("{text}: the unit assembles: {refusal:?}"))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"))
    });
    let claims = text
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("temporal "))
        .filter_map(|rest| rest.split_whitespace().next())
        .map(str::to_owned)
        .collect();
    Unit { graph, claims }
}

pub(super) fn graph_for_class_walk() -> SourceCheckedGraph {
    check(&braking(FLOW, "v >= 0")).graph
}

fn braking_unit(flow: &str, guard: &str) -> Unit {
    check(&format!("{}{CLAIMS}", braking(flow, guard)))
}

fn claim<'g>(unit: &'g Unit, name: &str) -> &'g CheckedHybridClaim {
    let position = unit
        .claims
        .iter()
        .position(|claim| claim == name)
        .unwrap_or_else(|| panic!("no claim {name}"));
    &unit.graph.hybrid_claims()[position]
}

fn static_replay(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    trace: &HybridTrace,
) -> Result<StaticReplay, HybridReplayRefusal> {
    super::static_replay(graph, claim, trace, &HybridReplayBounds::unlimited())
}

fn exact_replay(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    trace: &HybridTrace,
) -> Result<ExactReplay, HybridReplayRefusal> {
    super::exact_replay(graph, claim, trace, &HybridReplayBounds::unlimited())
}

fn q(numerator: i64, denominator: i64) -> Rational {
    super::check::ratio_of(numerator, denominator)
}

/// Run `body` with a meter no test reaches.
fn with_meter<T>(body: impl FnOnce(&HybridCheck<'_>) -> T) -> T {
    let bounds = HybridReplayBounds::unlimited();
    body(&HybridCheck::replay(&bounds))
}

fn n(value: i64) -> Rational {
    q(value, 1)
}

fn point(value: Rational) -> ExactInterval {
    with_meter(|meter| {
        ExactInterval::point(value, meter.bounds(), meter.storage()).expect("point fits")
    })
}

fn points(values: &[Rational]) -> Vec<ExactInterval> {
    with_meter(|meter| {
        values
            .iter()
            .map(|value| {
                let value = value
                    .checked_copy(meter.bounds(), meter.storage())
                    .expect("fixture value fits");
                ExactInterval::point(value, meter.bounds(), meter.storage())
                    .expect("point fits")
            })
            .collect()
    })
}

fn state(mode: usize, time: Rational, values: &[Rational]) -> TraceState {
    TraceState {
        mode: ModeIndex::new(mode),
        time: point(time),
        enclosure: points(values),
    }
}

fn before(time: Rational, values: &[Rational]) -> TraceBefore {
    TraceBefore {
        time: point(time),
        enclosure: points(values),
    }
}

fn pointer(text: &str) -> JsonPointer {
    text.parse().expect("an RFC 6901 pointer")
}

/// AC-2's point trace over `Braking` (`v`, `a`, `t`): from
/// `(Moving, v = 20, a = 2, t = 0)`, `before` `(time 10, v = 0, a = 2,
/// t = 10)`, and transition 0 to `(Stopped, time 10, v = 0, a = 2, t = 10)`.
fn braking_trace(before_time: i64, before_v: i64) -> HybridTrace {
    HybridTrace {
        start: state(0, n(0), &[n(20), n(2), n(0)]),
        jumps: vec![TraceJump {
            transition: 0,
            before: Some(before(n(before_time), &[n(before_v), n(2), n(10)])),
            state: state(1, n(10), &[n(0), n(2), n(10)]),
        }],
        delta: None,
        loop_to: None,
        end: None,
    }
}

fn copy_interval(value: &ExactInterval, meter: &HybridCheck<'_>) -> ExactInterval {
    ExactInterval::new(
        value
            .lower
            .checked_copy(meter.bounds(), meter.storage())
            .expect("interval lower fits"),
        value
            .upper
            .checked_copy(meter.bounds(), meter.storage())
            .expect("interval upper fits"),
    )
}

fn copy_state(value: &TraceState, meter: &HybridCheck<'_>) -> TraceState {
    TraceState {
        mode: value.mode,
        time: copy_interval(&value.time, meter),
        enclosure: value
            .enclosure
            .iter()
            .map(|interval| copy_interval(interval, meter))
            .collect(),
    }
}

fn copy_before(value: &TraceBefore, meter: &HybridCheck<'_>) -> TraceBefore {
    TraceBefore {
        time: copy_interval(&value.time, meter),
        enclosure: value
            .enclosure
            .iter()
            .map(|interval| copy_interval(interval, meter))
            .collect(),
    }
}

fn copy_trace(value: &HybridTrace, meter: &HybridCheck<'_>) -> HybridTrace {
    HybridTrace {
        start: copy_state(&value.start, meter),
        jumps: value
            .jumps
            .iter()
            .map(|jump| TraceJump {
                transition: jump.transition,
                before: jump.before.as_ref().map(|before| copy_before(before, meter)),
                state: copy_state(&jump.state, meter),
            })
            .collect(),
        delta: value.delta.as_ref().map(|delta| {
            delta
                .checked_copy(meter.bounds(), meter.storage())
                .expect("trace delta fits")
        }),
        loop_to: value.loop_to,
        end: value.end.as_ref().map(|end| copy_before(end, meter)),
    }
}

fn copy_undefined_instant(value: &UndefinedInstant, meter: &HybridCheck<'_>) -> UndefinedInstant {
    UndefinedInstant {
        state: value.state,
        time: value.time.copy(meter).expect("instant time fits"),
        time_interval: value
            .time_interval
            .as_ref()
            .map(|interval| copy_interval(interval, meter)),
        locus: value.locus.clone(),
    }
}

fn copy_counterexample(
    value: &HybridCounterexample,
    meter: &HybridCheck<'_>,
) -> HybridCounterexample {
    let kind = match &value.kind {
        HybridCounterexampleKind::Formula => HybridCounterexampleKind::Formula,
        HybridCounterexampleKind::UndefinedEvaluation { at, cause } => {
            HybridCounterexampleKind::UndefinedEvaluation {
                at: Box::new(copy_undefined_instant(at, meter)),
                cause: *cause,
            }
        }
    };
    HybridCounterexample {
        kind,
        trace: copy_trace(&value.trace, meter),
    }
}

fn reproduced_formula(trace: &HybridTrace) -> ExactReplay {
    let trace = with_meter(|meter| copy_trace(trace, meter));
    ExactReplay::Reproduced(Box::new(HybridCounterexample {
        kind: HybridCounterexampleKind::Formula,
        trace,
    }))
}

/// FR-450-AC-1 (replay half): static replay over `Braking` reports the
/// first definitely false check in trace order with its member's pointer,
/// widened by `delta`; a negative `delta` is refused at `/delta`.
#[trace("TC-1221", "FR-450-AC-1")]
#[test]
fn static_replay_reports_the_first_definitely_false_check() {
    let graph = braking_unit(FLOW, "v = 0");
    let claim = claim(&graph, "SlowEnough");

    // `start`'s `v` in [25, 26] meets no initial entry: `Moving`'s
    // invariant has `v <= 20`.
    let mut start_outside = braking_trace(10, 0);
    start_outside.start.enclosure[0] = ExactInterval::new(n(25), n(26));
    assert_eq!(
        static_replay(&graph, claim, &start_outside),
        Ok(StaticReplay::Inconsistent {
            at: pointer("/start"),
            check: StaticCheck::Initial,
        })
    );

    // `before`'s `v` in [1/200, 1/100] misses the guard `v = 0` by less
    // than the `delta` 1/100, and by more than none.
    let mut near_guard = braking_trace(10, 0);
    if let Some(before) = &mut near_guard.jumps[0].before {
        before.enclosure[0] = ExactInterval::new(q(1, 200), q(1, 100));
    }
    near_guard.delta = Some(q(1, 100));
    assert_eq!(
        static_replay(&graph, claim, &near_guard),
        Ok(StaticReplay::Consistent)
    );
    near_guard.delta = None;
    assert_eq!(
        static_replay(&graph, claim, &near_guard),
        Ok(StaticReplay::Inconsistent {
            at: pointer("/jumps/0"),
            check: StaticCheck::Jump,
        })
    );

    // The second state's `time.upper` is below the first's `time.lower`.
    let mut backwards = braking_trace(10, 0);
    backwards.jumps[0].before = None;
    backwards.jumps[0].state.time = point(n(-1));
    assert_eq!(
        static_replay(&graph, claim, &backwards),
        Ok(StaticReplay::Inconsistent {
            at: pointer("/jumps/0/state/time"),
            check: StaticCheck::Time,
        })
    );

    let mut negative = braking_trace(10, 0);
    negative.delta = Some(q(-1, 100));
    let refusal = TraceRefusal {
        pointer: pointer("/delta"),
        fault: TraceFault::NegativeDelta,
    };
    assert_eq!(
        (refusal.code(), refusal.cause()),
        ("invalid_result", "invalid-value")
    );
    assert_eq!(
        static_replay(&graph, claim, &negative),
        Err(HybridReplayRefusal::Trace(refusal.clone()))
    );
    assert_eq!(
        exact_replay(&graph, claim, &negative),
        Err(HybridReplayRefusal::Trace(refusal))
    );
}

/// FR-450-AC-2 (replay half): AC-2's point trace reproduces with kind
/// `Formula` against `always [0, 12] holds(h.v > 0)`, `v(t) = 20 - 2t`
/// reaching 0 at time 10; against `SlowEnough` it is not reproduced at check
/// `Claim`. Replay reads only the trace, so a trace from a
/// `solver-inconclusive` cause and from a provider's `refuted` entry replay
/// alike.
#[trace("TC-1221", "FR-450-AC-2")]
#[test]
fn the_point_trace_reproduces_a_violated_claim_and_not_a_held_one() {
    let graph = braking_unit(FLOW, "v = 0");
    let trace = braking_trace(10, 0);
    assert_eq!(
        exact_replay(&graph, claim(&graph, "Positive"), &trace),
        Ok(reproduced_formula(&braking_trace(10, 0)))
    );
    assert_eq!(
        exact_replay(&graph, claim(&graph, "SlowEnough"), &trace),
        Ok(ExactReplay::NotReproduced {
            at: JsonPointer::root(),
            check: ExactCheck::Claim,
        })
    );
}

/// FR-450-AC-3 (replay half): the AC-2 trace with `before` `v = 1`, and
/// with `before.time` 9, is not reproduced at check `Dwell`: the solution
/// reaches `v = 0` at time 10 only.
#[trace("TC-1221", "FR-450-AC-3")]
#[test]
fn a_before_the_dwell_does_not_reach_is_not_reproduced_at_dwell() {
    let graph = braking_unit(FLOW, "v = 0");
    let claim = claim(&graph, "Positive");
    let dwell = Ok(ExactReplay::NotReproduced {
        at: pointer("/jumps/0/before"),
        check: ExactCheck::Dwell,
    });
    assert_eq!(exact_replay(&graph, claim, &braking_trace(10, 1)), dwell);
    assert_eq!(exact_replay(&graph, claim, &braking_trace(9, 0)), dwell);
}

/// FR-450-AC-4 (replay half): with `v' = -v` the trace is not exact and
/// replays statically only; with `v' = -a` and `a' = -1 / 10` the solution
/// is `a(t) = 2 - t / 10`, `v(t) = 20 - 2t + t^2 / 20`, and `v(10) = 5`
/// fails check `Dwell`; with `v' = drag(v)`, whose expansion calls the
/// recursive `slow`, the trace is not exact.
#[trace("TC-1221", "FR-450-AC-4")]
#[test]
fn only_a_polynomial_acyclic_flow_replays_exactly() {
    let trace = braking_trace(10, 0);

    let cyclic = braking_unit("v' = -v; a' = 0; t' = 1;", "v = 0");
    assert_eq!(
        exact_replay(&cyclic, claim(&cyclic, "Positive"), &trace),
        Ok(ExactReplay::NotExact)
    );
    assert_eq!(
        static_replay(&cyclic, claim(&cyclic, "Positive"), &trace),
        Ok(StaticReplay::Consistent)
    );

    let falling = braking_unit("v' = -a; a' = -1 / 10; t' = 1;", "v = 0");
    let solution = super::exact::probe::solution(
        &falling.hybrid_models()[0],
        &mut Expander::new(&falling),
        0,
        &[n(20), n(2), n(0)],
    )
    .expect("a polynomial flow");
    assert_eq!(
        solution,
        [
            Poly::new(vec![n(20), n(-2), q(1, 20)]),
            Poly::new(vec![n(2), q(-1, 10)]),
            Poly::new(vec![n(0), n(1)]),
        ]
    );
    assert_eq!(
        with_meter(|meter| solution[0].eval(&n(10), meter)),
        Ok(n(5))
    );
    assert_eq!(
        exact_replay(&falling, claim(&falling, "Positive"), &trace),
        Ok(ExactReplay::NotReproduced {
            at: pointer("/jumps/0/before"),
            check: ExactCheck::Dwell,
        })
    );

    let dragged = braking_unit("v' = drag(v); a' = 0; t' = 1;", "v = 0");
    assert_eq!(
        exact_replay(&dragged, claim(&dragged, "Positive"), &trace),
        Ok(ExactReplay::NotExact)
    );
}

/// FR-450-AC-5 (replay half): `1 / (h.v - 5)` has no value at time 15/2 in
/// `Moving`, where `v = 5`: true up to that instant, the claim reproduces
/// with kind `UndefinedEvaluation` naming the division; false from time
/// 1499/200, before it, the claim reproduces with kind `Formula`, and the
/// same window closed at 1499/200 reproduces as `Formula` while one open
/// there reproduces as `UndefinedEvaluation`, so 1499/200 is the decisive
/// instant. A claim atom calling a recursive function is not exact, and
/// static replay of a guard calling it terminates with the call's result
/// range when the measure is undecided.
#[trace("TC-1221", "FR-450-AC-5")]
#[test]
fn the_decisive_instant_decides_formula_or_undefined_evaluation() {
    let graph = braking_unit(FLOW, "v = 0");
    let trace = braking_trace(10, 0);
    let undefined = Ok(ExactReplay::Reproduced(Box::new(HybridCounterexample {
        kind: HybridCounterexampleKind::UndefinedEvaluation {
            at: Box::new(UndefinedInstant {
                state: 0,
                time: ExactReal::Rational(q(15, 2)),
                time_interval: None,
                locus: ExpressionLocus {
                    site: ExpressionSite::ClaimAtom { atom: 0 },
                    term: TermLocus {
                        term: vec![0],
                        body: Vec::new(),
                    },
                },
            }),
            cause: UndefinedCause::DivisionByZero,
        },
        trace: braking_trace(10, 0),
    })));
    assert_eq!(
        exact_replay(&graph, claim(&graph, "Defined"), &trace),
        undefined
    );
    assert_eq!(
        exact_replay(&graph, claim(&graph, "Bounded"), &trace),
        Ok(reproduced_formula(&braking_trace(10, 0)))
    );
    assert_eq!(
        exact_replay(&graph, claim(&graph, "BoundedTo"), &trace),
        Ok(reproduced_formula(&braking_trace(10, 0)))
    );
    assert_eq!(
        exact_replay(&graph, claim(&graph, "BoundedBefore"), &trace),
        undefined
    );
    assert_eq!(
        exact_replay(&graph, claim(&graph, "Dragged"), &trace),
        Ok(ExactReplay::NotExact)
    );

    // A guard `drag(v) = 0`: `drag` passes `slow` the measure `if v > 0
    // then 1 else 2`, undecided over `v` in [0, 1/100], so the call takes
    // `slow`'s whole result range; over the point 1/2 it is evaluated.
    let guarded = braking_unit(FLOW, "drag(v) = 0");
    let mut near = braking_trace(10, 0);
    if let Some(before) = &mut near.jumps[0].before {
        before.enclosure[0] = ExactInterval::new(n(0), q(1, 100));
    }
    assert_eq!(
        static_replay(&guarded, claim(&guarded, "SlowEnough"), &near),
        Ok(StaticReplay::Consistent)
    );
    let HybridTerm::Compare(_, call_term, _) = &guarded.hybrid_models()[0].modes[0].transitions[0].guard
    else {
        panic!("the guard is a comparison");
    };
    let mut expander = Expander::new(&guarded);
    let call = expander
        .term(call_term, &HybridCheck::replay(&HybridReplayBounds::unlimited()))
        .expect("expands");
    let second_call = expander
        .term(call_term, &HybridCheck::replay(&HybridReplayBounds::unlimited()))
        .expect("expands again");
    let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
    let meter = HybridCheck::replay(&meter_bounds);
    let mut evaluator = IntervalEvaluator::new(&mut expander, n(0), &meter);
    let over = |lower: Rational, upper: Rational| {
        vec![
            Interval {
                lower: Some(lower),
                upper: Some(upper),
            },
            Interval::point(n(2), &meter).expect("point fits"),
            Interval::point(n(10), &meter).expect("point fits"),
        ]
    };
    assert_eq!(
        evaluator.evaluate(call, &over(n(0), q(1, 100))),
        Ok(IValue::Number(Box::new(Interval {
            lower: Some(n(-100)),
            upper: Some(n(100)),
        })))
    );
    assert_eq!(
        evaluator.evaluate(second_call, &over(q(1, 2), q(1, 2))),
        Ok(IValue::Number(Box::new(
            Interval::point(q(1, 2), &meter).expect("point fits"),
        )))
    );
}

/// FSpec FR-193-AC-23 / FR-450-AC-10: a finite endpoint closes the final
/// dwell for static and exact replay, and cannot also name a lasso.
#[trace("TC-1221", "FR-450-AC-10")]
#[trace("FSpec-TC-373", "FSpec-FR-193-AC-23")]
#[test]
fn an_end_cuts_the_last_dwell_and_replays_the_bad_prefix() {
    let unit = check(&format!(
        "{}\
         temporal TooSlow using p over (h: Braking) clock \"model-time\" on origin {{\
           always [0, 10] holds(h.v > 5)\
         }}\n",
        braking("v' = -2; a' = 0; t' = 1;", "v = 0"),
    ));
    let trace_with_end = |v: i64| HybridTrace {
        start: state(0, n(0), &[n(20), n(2), n(0)]),
        jumps: Vec::new(),
        delta: None,
        loop_to: None,
        end: Some(before(n(8), &[n(v), n(2), n(8)])),
    };
    let trace = trace_with_end(4);
    assert_eq!(
        static_replay(&unit, claim(&unit, "TooSlow"), &trace),
        Ok(StaticReplay::Consistent)
    );
    assert_eq!(
        exact_replay(&unit, claim(&unit, "TooSlow"), &trace),
        Ok(reproduced_formula(&trace_with_end(4)))
    );

    assert_eq!(
        exact_replay(&unit, claim(&unit, "TooSlow"), &trace_with_end(5)),
        Ok(ExactReplay::NotReproduced {
            at: pointer("/end"),
            check: ExactCheck::Loop,
        })
    );
    assert_eq!(
        static_replay(&unit, claim(&unit, "TooSlow"), &trace_with_end(25)),
        Ok(StaticReplay::Inconsistent {
            at: pointer("/end"),
            check: StaticCheck::End,
        })
    );
    let mut both = trace;
    both.loop_to = Some(0);
    let refusal = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        admit(
            &unit.hybrid_models()[0],
            &both,
            &fsl_foundation::identity_text::WireLimits::new(ctx.bounds(), ctx.builder()),
        )
    })
    .expect("the route does not stop");
    assert_eq!(refusal.map_err(|error| error.pointer.to_string()), Err("/end".to_owned()));
}

/// FR-450-AC-5: a definite recursive measure still yields a bounded
/// approximation before a long call chain can exhaust the process stack.
#[trace("TC-1221", "FR-450-AC-5")]
#[test]
fn static_replay_bounds_a_deep_definite_recursive_call() {
    let source = format!(
        "function long using v(s: Rational[-100, 100; 1, 1], n: Int[0, 100000]): \
           Rational[-100, 100; 1, 1] pure decreases(n) \
           {{ if n > 0 then long(s, n - 1) else s }}\n\
         function deep using v(s: Rational[-100, 100; 1, 1]): \
           Rational[-100, 100; 1, 1] pure {{ long(s, 300) }}\n\
         {}",
        braking(FLOW, "deep(v) = 0")
    );
    let graph = check(&source);
    let HybridTerm::Compare(_, call_term, _) = &graph.hybrid_models()[0].modes[0].transitions[0].guard
    else {
        panic!("the guard is a comparison");
    };
    let limited_bounds = limited(100);
    let limited_meter = HybridCheck::replay(&limited_bounds);
    let full_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
    let full = HybridCheck::replay(&full_bounds);
    let mut expander = Expander::new(&graph);
    let limited_call = expander
        .term(call_term, &limited_meter)
        .expect("expands under the bounded replay");
    let full_call = expander
        .term(call_term, &full)
        .expect("expands under the full replay");
    let variables = [
        Interval::point(n(1), &full).expect("point fits"),
        Interval::point(n(2), &full).expect("point fits"),
        Interval::point(n(0), &full).expect("point fits"),
    ];
    assert!(is_step_stop(
        &IntervalEvaluator::new(&mut expander, n(0), &limited_meter)
            .evaluate(limited_call, &variables)
    ));
    assert_eq!(
        IntervalEvaluator::new(&mut expander, n(0), &full).evaluate(full_call, &variables),
        Ok(IValue::Number(Box::new(
            Interval::point(n(1), &full).expect("point fits"),
        )))
    );
}

/// FR-450-AC-8: a deep, definite recursive guard counts under the caller's step
/// bound and completes without using the Rust call stack for its depth.
#[trace("TC-1221", "FR-450-AC-8")]
#[test]
fn static_replay_uses_caller_fuel_for_twenty_thousand_recursive_edges() {
    let source = format!(
        "function descend using v(n: Int[0, 20000]): Boolean pure decreases(n) \
           {{ if n = 0 then true else descend(n - 1) }}\n\
         function descending using v(s: Rational[-100, 100; 1, 1]): Boolean pure \
           {{ descend(20000) }}\n\
         {}{CLAIMS}",
        braking(FLOW, "descending(v) and v = 0")
    );
    let graph = check(&source);
    let trace = braking_trace(10, 0);
    let checked_claim = claim(&graph, "SlowEnough");
    assert!(is_step_stop(&super::static_replay(
        &graph,
        checked_claim,
        &trace,
        &limited(100)
    )));
    let full_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
    assert_eq!(
        super::static_replay(&graph, checked_claim, &trace, &full_bounds),
        Ok(StaticReplay::Consistent)
    );
}

const BOUNCE: &str = "hybrid Bounce using p {\n\
       mode Up invariant { x >= 0 and x <= 1 } flow { x' = 1; }\n\
         transition to Down when { x = 1 } reset { true };\n\
       mode Down invariant { x >= 0 and x <= 1 } flow { x' = -1; }\n\
         transition to Up when { x = 0 } reset { true };\n\
     }\n\
     temporal Settles using p over (h: Bounce) clock \"model-time\" on origin {\n\
       eventually always holds(h.x < 1)\n\
     }\n\
     temporal FairlySettles using p over (h: Bounce) clock \"model-time\" on origin {\n\
       fair Up;\n\
       eventually always holds(h.x < 1)\n\
     }\n";

/// The `Bounce` lasso from `(Up, x = 0)` through `Down` at time 1 back to
/// `Up` at time 2, its last `x` given.
fn bounce_trace(last_x: Rational, loop_to: u64) -> HybridTrace {
    HybridTrace {
        start: state(0, n(0), &[n(0)]),
        jumps: vec![
            TraceJump {
                transition: 0,
                before: Some(before(n(1), &[n(1)])),
                state: state(1, n(1), &[n(1)]),
            },
            TraceJump {
                transition: 0,
                before: Some(before(n(2), &[n(0)])),
                state: state(0, n(2), &[last_x]),
            },
        ],
        delta: None,
        loop_to: Some(loop_to),
        end: None,
    }
}

/// FR-450-AC-6 (replay half): the `Bounce` lasso with `loop_to` 0
/// reproduces `eventually always holds(h.x < 1)` as a periodic behaviour,
/// with and without `fair Up;`; with `loop_to` 1 it is not reproduced at
/// check `Loop`; with a last `x = 1/2` at check `Jump`, the reset `true`
/// keeping `x = 0`; and a `loop_to` 2, naming the last state, is refused at
/// `/loop`.
#[trace("TC-1221", "FR-450-AC-6")]
#[test]
fn a_lasso_reproduces_as_a_periodic_behaviour() {
    let graph = check(BOUNCE);
    let lasso = bounce_trace(n(0), 0);
    for name in ["Settles", "FairlySettles"] {
        assert_eq!(
            exact_replay(&graph, claim(&graph, name), &lasso),
            Ok(reproduced_formula(&bounce_trace(n(0), 0))),
            "{name}"
        );
    }
    let settles = claim(&graph, "Settles");
    assert_eq!(
        exact_replay(&graph, settles, &bounce_trace(n(0), 1)),
        Ok(ExactReplay::NotReproduced {
            at: pointer("/loop"),
            check: ExactCheck::Loop,
        })
    );
    assert_eq!(
        exact_replay(&graph, settles, &bounce_trace(q(1, 2), 0)),
        Ok(ExactReplay::NotReproduced {
            at: pointer("/jumps/1"),
            check: ExactCheck::Jump,
        })
    );
    let past_last = Err(HybridReplayRefusal::Trace(TraceRefusal {
        pointer: pointer("/loop"),
        fault: TraceFault::LoopNotBeforeLast,
    }));
    assert_eq!(
        exact_replay(&graph, settles, &bounce_trace(n(0), 2)),
        past_last
    );
    assert_eq!(
        static_replay(&graph, settles, &bounce_trace(n(0), 2)).map(|_| ()),
        past_last.map(|_: ExactReplay| ())
    );
}

/// FR-450-AC-7: the same point lasso fits a nearby window within the
/// caller's replay step bound, while a far finite window stops at that bound.
#[trace("TC-1221", "FR-450-AC-7")]
#[test]
fn a_large_future_window_exhausts_the_replay_step_bound() {
    let graph = check(&format!(
        "{BOUNCE}temporal Far using p over (h: Bounce) clock \"model-time\" on origin {{\n\
           eventually [999999, 1000000] holds(h.x = 2)\n\
         }}\n"
    ));
    let lasso = bounce_trace(n(0), 0);
    assert_eq!(
        super::exact_replay(&graph, claim(&graph, "Settles"), &lasso, &limited(100)),
        Ok(reproduced_formula(&bounce_trace(n(0), 0)))
    );
    assert!(is_step_stop(&super::exact_replay(
        &graph,
        claim(&graph, "Far"),
        &lasso,
        &limited(100_000)
    )));
}

/// FR-450-AC-6: a lasso with an undefined claim atom does not reproduce
/// when a continuously enabled fair transition is never taken.
#[trace("TC-1221", "FR-450-AC-6")]
#[test]
fn an_unfair_lasso_with_an_undefined_atom_is_not_reproduced() {
    let graph = check(
        "hybrid Idle using p {\n\
           mode Staying invariant { x = 0 } flow { x' = 0; }\n\
             transition to Staying when { true } reset { x = 0 };\n\
             transition to Exiting when { true } reset { x = 0 };\n\
           mode Exiting invariant { x = 0 } flow { x' = 0; }\n\
         }\n\
         temporal UndefinedFair using p over (h: Idle) clock \"model-time\" on origin {\n\
           fair Staying::Exiting;\n\
           always holds(1 / h.x != 0)\n\
         }\n",
    );
    let trace = HybridTrace {
        start: state(0, n(0), &[n(0)]),
        jumps: vec![TraceJump {
            transition: 0,
            before: Some(before(n(1), &[n(0)])),
            state: state(0, n(1), &[n(0)]),
        }],
        delta: None,
        loop_to: Some(0),
        end: None,
    };
    assert_eq!(
        exact_replay(&graph, claim(&graph, "UndefinedFair"), &trace),
        Ok(ExactReplay::NotReproduced {
            at: JsonPointer::root(),
            check: ExactCheck::Claim,
        })
    );
}

/// Exact real arithmetic under exact replay's sign decisions: the
/// irrational roots of `t^2 - 2` order against rationals and each other,
/// and a polynomial's sign at one is exact.
#[trace("TC-1221")]
#[test]
fn irrational_roots_compare_and_sign_exactly() {
    use std::cmp::Ordering::{Equal, Greater, Less};
    with_meter(|meter| {
        let square = Poly::new(vec![n(-2), n(0), n(1)]);
        let roots = square.roots_in(&n(-2), &n(2), meter).expect("roots");
        let [negative, positive] = roots.as_slice() else {
            panic!("two roots: {roots:?}");
        };
        assert_eq!(negative.compare(positive, meter), Ok(Less));
        assert_eq!(
            positive.compare(&ExactReal::Rational(q(7, 5)), meter),
            Ok(Greater)
        );
        assert_eq!(
            positive.compare(&ExactReal::Rational(q(3, 2)), meter),
            Ok(Less)
        );
        // t^3 - 2t vanishes at sqrt(2); t - 1 is positive there.
        assert_eq!(
            positive.sign_of(&Poly::new(vec![n(0), n(-2), n(0), n(1)]), meter),
            Ok(Equal)
        );
        assert_eq!(
            positive.sign_of(&Poly::new(vec![n(-1), n(1)]), meter),
            Ok(Greater)
        );
        // sqrt(2) + 1 is the root of t^2 - 2t - 1 above 2.
        let other = Poly::new(vec![n(-1), n(-2), n(1)])
            .roots_in(&n(2), &n(3), meter)
            .expect("roots");
        assert_eq!(other.len(), 1);
        let shifted = positive.shifted(&n(1), meter).expect("shifted");
        assert_eq!(shifted.compare(&other[0], meter), Ok(Equal));
    });
}

/// FR-751-AC-8: a coefficient that fits `hybrid.max_coefficient_bits` exactly
/// is computed and admitted; one bit over stops the check, as an operand
/// read off a certificate, as a constructed rational and as a product.
#[trace("TC-2101", "FR-751-AC-8")]
#[test]
fn a_coefficient_at_the_cap_fits_and_one_bit_over_stops() {
    use filament_exact::Integer;
    use fsl_foundation::stop_record::StopCause;

    let limits = HybridCheckLimits {
        max_boxes: u64::MAX,
        max_constraints: u64::MAX,
        max_witnesses: u64::MAX,
        max_coefficient_bits: 63,
    };
    let bounds = HybridCheckBounds::new(limits, filament_exact::Cancel::new());
    let meter = HybridCheck::certificate(&bounds);
    let over_the_cap = |result: Result<Rational, HybridReplayRefusal>| {
        matches!(
            result,
            Err(HybridReplayRefusal::Stopped { stop })
                if stop.cause == StopCause::ValueLimit && stop.bound == Some(63)
        )
    };

    // 2^31 and 2^32 have 32 and 33 bits; their products 2^62 and 2^63 have
    // 63 (the cap) and 64.
    let half = meter.rational_u64(1 << 31).expect("32 bits fit");
    let whole = meter.rational_u64(1 << 32).expect("33 bits fit");
    let fits = meter.mul(&half, &half).expect("63 bits fit exactly");
    assert_eq!(fits.max_part_bits(), 63);
    assert!(over_the_cap(meter.mul(&half, &whole)));
    assert!(over_the_cap(meter.rational_u64(1 << 63)));

    let wire = |bits_value: u64| {
        super::check::wire_ratio(&fixture_integer_value(i128::from(bits_value)), &Integer::one())
            .expect("the route does not stop")
            .expect("a nonzero denominator")
    };
    assert_eq!(meter.admit_coefficient(&wire(1 << 62)), Ok(()));
    assert!(matches!(
        meter.admit_coefficient(&wire(1 << 63)),
        Err(HybridReplayRefusal::Stopped { stop })
            if stop.cause == StopCause::ValueLimit && stop.bound == Some(63)
    ));
}

/// FR-751-AC-8: a cancellation or a deadline observed inside arithmetic stops
/// the check with the common stop record; a zero divisor is an arithmetic
/// refusal of the content, never a stop.
#[trace("TC-2101", "FR-751-AC-8")]
#[test]
fn arithmetic_polls_cancellation_and_a_zero_divisor_is_a_refusal() {
    use filament_exact::CancelCause;
    use fsl_foundation::stop_record::StopCause;

    for (cause, expected) in [
        (CancelCause::Requested, StopCause::Cancelled),
        (CancelCause::Deadline, StopCause::Deadline),
    ] {
        let cancel = filament_exact::Cancel::new();
        let bounds = HybridReplayBounds::new(u64::MAX, cancel.clone());
        let meter = HybridCheck::replay(&bounds);
        let two = meter.rational_i64(2).expect("a live handle computes");
        assert_eq!(meter.mul(&two, &two), Ok(q(4, 1)));
        cancel.cancel(cause);
        for result in [
            meter.add(&two, &two),
            meter.sub(&two, &two),
            meter.mul(&two, &two),
            meter.div(&two, &two),
            meter.neg(&two),
        ] {
            assert!(
                matches!(
                    &result,
                    Err(HybridReplayRefusal::Stopped { stop }) if stop.cause == expected
                ),
                "{cause:?}: {result:?}"
            );
        }
    }

    with_meter(|meter| {
        let two = meter.rational_i64(2).expect("two");
        let zero = meter.rational_i64(0).expect("zero");
        assert!(matches!(
            meter.div(&two, &zero),
            Err(HybridReplayRefusal::Arithmetic(_))
        ));
    });
}

/// FR-450-AC-8: expression expansion counts under the same caller step bound.
#[trace("TC-1221", "FR-450-AC-8")]
#[test]
fn expanding_a_deep_term_uses_caller_fuel() {
    let graph = check(&braking(FLOW, "v = 0"));
    let mut term = HybridTerm::Boolean(true);
    for _ in 0..1024 {
        term = HybridTerm::Not(Box::new(term));
    }
    let mut expander = Expander::new(&graph);
    let limited_bounds = limited(1);
    assert!(is_step_stop(
        &expander.term(&term, &HybridCheck::replay(&limited_bounds))
    ));
    let enough_bounds = HybridReplayBounds::unlimited();
    assert!(expander
        .term(&term, &HybridCheck::replay(&enough_bounds))
        .is_ok());
}

// ----------------------------------------------------- settlement (FR-250)

mod settlement {
    use super::*;
    use crate::hybrid::{
        BoundDimension, HybridSettlement, SolverCoverage, SolverHorizon, SolverMethod,
        SolverOutcome, SolverResult,
    };
    use crate::proof_result::plugin_read::{
        read_first_party_solver_basis,
        read_plugin_hybrid_counterexample as read_plugin_hybrid_counterexample_raw,
        read_plugin_inconclusive_cause_over,
    };
    use crate::proof_result::{
        Certification, InconclusiveCause, PluginResultRefusal, ProofBasis, TerminalRecord,
        TerminalValue, ValueFault,
    };
    use crate::result::{DisagreementCause, HybridTraceDisagreement};
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_package_base::wire_id::WireGraph;
    use fsl_replay_base::model_check::outcome::{AppliedReduction, Proviso};
    use fsl_replay_base::result::terminal_data::IncompleteCause;
    use fsl_semantics::check::VariableIndex;
    use serde_json::{json, Value};
    use std::collections::BTreeSet;

    fn read_plugin_hybrid_counterexample(
        value: &Value,
        model: Option<&fsl_semantics::check::CheckedHybridModel>,
    ) -> Result<HybridCounterexample, PluginResultRefusal> {
        read_plugin_hybrid_counterexample_raw(value, model).expect("the route does not stop")
    }

    fn result(outcome: SolverOutcome) -> SolverResult {
        let horizon = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            SolverHorizon::new(n(10), ctx.bounds(), ctx.builder()).expect("non-negative")
        });
        SolverResult {
            method: SolverMethod::FlowpipeOutwardRounded,
            outcome,
            coverage: SolverCoverage::Bounded {
                horizon,
                jumps: 3,
                exhaustive: BTreeSet::from([BoundDimension::Time]),
            },
        }
    }

    fn settle(
        unit: &Unit,
        name: &str,
        result: &SolverResult,
        count: u64,
    ) -> Result<crate::hybrid::HybridSettlement, HybridReplayRefusal> {
        let (replay, check) = super::check::test_bounds(count);
        result.settle(
            &unit.graph,
            claim(unit, name),
            crate::hybrid_replay::HybridBounds {
                replay: &replay,
                check: &check,
            },
        )
    }

    /// FR-250-AC-4, FR-450-AC-2: a solver's reported trace is kept on the
    /// `inconclusive` record with its static (and not-reproduced exact)
    /// replay outcome and no counterexample; the same trace settles
    /// `refuted` with its counterexample only where exact replay reproduces
    /// it; a result with no trace keeps `trace: None`.
    #[trace("TC-705", "FR-250-AC-4")]
    #[test]
    fn a_reported_trace_is_replayed_and_refutes_only_through_exact_replay() {
        let unit = braking_unit(FLOW, "v = 0");
        let trace = braking_trace(10, 0);
        let meets = result(SolverOutcome::EnclosureMeetsUnsafe(Some(Box::new(
            with_meter(|meter| copy_trace(&trace, meter)),
        ))));

        let kept = settle(&unit, "SlowEnough", &meets, u64::MAX).expect("settles");
        assert_eq!(kept.counterexample, None);
        let TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive {
            trace: Some(kept_trace),
            replay: Some(replay),
        }) = kept.value
        else {
            panic!("the original trace and replay are retained");
        };
        assert_eq!(*kept_trace, trace);
        assert_eq!(
            *replay,
            ReplayRecord {
                static_outcome: StaticReplay::Consistent,
                exact: Some(ExactRecord::NotReproduced {
                    at: JsonPointer::root(),
                    check: ExactCheck::Claim,
                }),
            }
        );

        let refuted = settle(&unit, "Positive", &meets, u64::MAX).expect("settles");
        assert!(matches!(
            refuted.value.native_value(),
            TerminalValue::Refuted
        ));
        let Some(counterexample) = refuted.counterexample else {
            panic!("a reproduced trace is the item's counterexample");
        };
        assert_eq!(counterexample.kind, HybridCounterexampleKind::Formula);
        assert_eq!(counterexample.trace, trace);

        let untraced = settle(
            &unit,
            "SlowEnough",
            &result(SolverOutcome::DeltaSat(None)),
            u64::MAX,
        )
        .expect("settles");
        assert!(matches!(
            untraced.value,
            TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive {
                trace: None,
                replay: None,
            })
        ));
        assert_eq!(untraced.counterexample, None);
    }

    /// FR-250-AC-4: a trace taking transition 1, one whose enclosure lacks a
    /// variable, and one with a time interval whose lower bound exceeds its
    /// upper bound are each refused at the member; FR-450: a replay that
    /// exhausts the caller's step bound settles `incomplete` with no
    /// verdict or counterexample.
    #[trace("TC-705", "FR-250-AC-4")]
    #[test]
    fn a_trace_that_breaks_the_model_is_refused_and_a_spent_bound_is_incomplete() {
        let unit = braking_unit(FLOW, "v = 0");
        let refused = |trace: HybridTrace| {
            settle(
                &unit,
                "SlowEnough",
                &result(SolverOutcome::DeltaSat(Some(Box::new(trace)))),
                u64::MAX,
            )
            .expect_err("a refusal")
        };

        let mut transition = braking_trace(10, 0);
        transition.jumps[0].transition = 1;
        assert_eq!(
            refused(transition),
            HybridReplayRefusal::Trace(TraceRefusal {
                pointer: pointer("/jumps/0/transition"),
                fault: TraceFault::UnknownTransition,
            })
        );
        let mut missing = braking_trace(10, 0);
        missing.start.enclosure.pop();
        assert_eq!(
            refused(missing),
            HybridReplayRefusal::Trace(TraceRefusal {
                pointer: pointer("/start/enclosure"),
                fault: TraceFault::EnclosureArity,
            })
        );
        let mut inverted = braking_trace(10, 0);
        inverted.start.time = ExactInterval::new(n(3), n(2));
        assert_eq!(
            refused(inverted),
            HybridReplayRefusal::Trace(TraceRefusal {
                pointer: pointer("/start/time"),
                fault: TraceFault::InvertedInterval,
            })
        );

        let spent = settle(
            &unit,
            "Positive",
            &result(SolverOutcome::DeltaSat(Some(Box::new(braking_trace(
                10, 0,
            ))))),
            0,
        )
        .expect("settles");
        assert!(matches!(
            spent.value,
            TerminalValue::Incomplete(IncompleteCause::Stopped { .. })
        ));
        assert_eq!(spent.counterexample, None);
    }

    fn rational_json(value: i64) -> Value {
        json!({"numerator": value.to_string(), "denominator": "1"})
    }

    fn interval_json(value: i64) -> Value {
        json!({"lower": rational_json(value), "upper": rational_json(value)})
    }

    fn state_json(mode: &str, time: i64, values: [i64; 3]) -> Value {
        json!({
            "mode": mode,
            "time": interval_json(time),
            "enclosure": {
                "v": interval_json(values[0]),
                "a": interval_json(values[1]),
                "t": interval_json(values[2]),
            },
        })
    }

    fn cause_json(trace: Value) -> Value {
        json!({"type": "solver-inconclusive", "trace": trace})
    }

    fn trace_json() -> Value {
        json!({
            "start": state_json("Moving", 0, [20, 2, 0]),
            "jumps": [{
                "transition": 0,
                "before": {
                    "time": interval_json(10),
                    "enclosure": {
                        "v": interval_json(0),
                        "a": interval_json(2),
                        "t": interval_json(10),
                    },
                },
                "state": state_json("Stopped", 10, [0, 2, 10]),
            }],
        })
    }

    /// FR-250-AC-4, FR-290: through the plugin reader a `solver-inconclusive`
    /// cause carrying a trace in FSpec FR-193's wire form reads
    /// `SolverInconclusive{trace: Some(..)}` with the same trace on a hybrid
    /// claim and is `Malformed` at `/cause/trace` on any other item; a
    /// correspondence failure is `Malformed` at its member and a provider's
    /// `replay` member is an unknown member.
    #[trace("TC-705", "FR-250-AC-4")]
    #[test]
    fn the_plugin_reader_resolves_a_wire_trace_against_the_claims_model() {
        let unit = braking_unit(FLOW, "v = 0");
        let model = &unit.graph.hybrid_models()[0];
        let read = |cause: &Value| {
            read_plugin_inconclusive_cause_over(cause, Some(model))
                .expect("the route does not stop")
        };
        let malformed = |pointer: &str| PluginResultRefusal::Malformed {
            pointer: pointer.to_owned(),
            cause: ValueFault::InvalidValue,
        };

        let read_cause = read(&cause_json(trace_json())).expect("the trace reads");
        let InconclusiveCause::SolverInconclusive {
            trace: Some(trace),
            replay: None,
        } = read_cause
        else {
            panic!("the native trace is retained without a provider replay");
        };
        assert_eq!(*trace, braking_trace(10, 0));
        assert!(matches!(
            read_plugin_inconclusive_cause_over(
                &json!({"type": "solver-inconclusive"}),
                Some(model)
            )
            .expect("the route does not stop"),
            Ok(InconclusiveCause::SolverInconclusive {
                trace: None,
                replay: None,
            })
        ));
        assert_eq!(
            read_plugin_inconclusive_cause_over(&cause_json(trace_json()), None)
                .expect("the route does not stop")
                .expect_err("a model is required"),
            malformed("/cause/trace")
        );

        let mut wrong_transition = trace_json();
        wrong_transition["jumps"][0]["transition"] = json!(1);
        assert_eq!(
            read(&cause_json(wrong_transition)).expect_err("the transition is foreign"),
            malformed("/cause/trace/jumps/0/transition")
        );
        let mut missing_variable = trace_json();
        missing_variable["start"]["enclosure"]
            .as_object_mut()
            .expect("an object")
            .remove("t");
        assert_eq!(
            read(&cause_json(missing_variable)).expect_err("the variable is required"),
            PluginResultRefusal::MissingMember {
                pointer: "/cause/trace/start/enclosure/t".to_owned()
            }
        );
        let mut inverted = trace_json();
        inverted["start"]["time"] = json!({"lower": rational_json(3), "upper": rational_json(2)});
        assert_eq!(
            read(&cause_json(inverted)).expect_err("time is inverted"),
            malformed("/cause/trace/start/time")
        );
        let mut unknown_mode = trace_json();
        unknown_mode["start"]["mode"] = json!("Halted");
        assert_eq!(
            read(&cause_json(unknown_mode)).expect_err("the mode is unknown"),
            malformed("/cause/trace/start/mode")
        );

        let mut replayed = cause_json(trace_json());
        replayed["replay"] = json!({"static": {"outcome": "consistent"}});
        assert_eq!(
            read(&replayed).expect_err("provider replay is not admitted"),
            PluginResultRefusal::UnknownMember {
                pointer: "/cause/replay".to_owned()
            }
        );
    }

    /// FR-750-AC-9 (the formula kind of the writer): a reproduced
    /// counterexample's wire form is the form the provider reader takes back.
    #[trace("TC-3035", "FR-750-AC-9")]
    #[test]
    fn a_counterexample_wire_reads_back_to_itself() {
        let unit = braking_unit(FLOW, "v = 0");
        let model = &unit.graph.hybrid_models()[0];
        let input = HybridCounterexample {
            kind: HybridCounterexampleKind::Formula,
            trace: braking_trace(10, 0),
        };
        let wire = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            input.to_wire(
                model,
                &|_| serde_json::Value::Null,
                &fsl_foundation::identity_text::WireLimits::new(ctx.bounds(), ctx.builder()),
            )
        })
        .expect("the route does not stop");
        assert_eq!(
            read_plugin_hybrid_counterexample(&json!({"counterexample": wire}), Some(model)),
            Ok(input)
        );
    }

    /// FR-290-AC-19: provider formula counterexamples are strictly read
    /// against the routed model before exact replay settles them.
    #[trace("TC-1221", "FR-290-AC-19")]
    #[test]
    fn provider_formula_counterexample_is_read_and_exactly_settled() {
        let unit = braking_unit(FLOW, "v = 0");
        let model = &unit.graph.hybrid_models()[0];
        let entry = json!({"counterexample": {
            "type": "hybrid-counterexample",
            "kind": "formula",
            "trace": trace_json(),
        }});
        let input = HybridCounterexample {
            kind: HybridCounterexampleKind::Formula,
            trace: braking_trace(10, 0),
        };
        assert_eq!(
            read_plugin_hybrid_counterexample(&entry, Some(model)),
            Ok(HybridCounterexample {
                kind: HybridCounterexampleKind::Formula,
                trace: braking_trace(10, 0),
            })
        );
        assert_eq!(
            read_plugin_hybrid_counterexample(&entry, None),
            Err(PluginResultRefusal::MissingCounterexample {
                pointer: "/counterexample/type".to_owned(),
                cause: ValueFault::InvalidValue,
            })
        );
        let mut undefined_kind = entry.clone();
        undefined_kind["counterexample"]["kind"] = json!("undefined-evaluation");
        assert_eq!(
            read_plugin_hybrid_counterexample(&undefined_kind, Some(model)),
            Err(PluginResultRefusal::Malformed {
                pointer: "/counterexample/kind".to_owned(),
                cause: ValueFault::InvalidValue,
            })
        );

        let refuted = crate::hybrid::HybridSettlement::from_provider_counterexample(
            &unit.graph,
            claim(&unit, "Positive"),
            HybridCounterexample {
                kind: HybridCounterexampleKind::Formula,
                trace: braking_trace(10, 0),
            },
            super::check::OwnedBounds::unlimited().bounds(),
        )
        .expect("the provider's formula counterexample reproduces");
        assert!(matches!(
            refuted.value.native_value(),
            TerminalValue::Refuted
        ));
        assert_eq!(
            refuted.counterexample,
            Some(HybridCounterexample {
                kind: HybridCounterexampleKind::Formula,
                trace: braking_trace(10, 0),
            })
        );

        let not_reproduced_input = HybridCounterexample {
            kind: HybridCounterexampleKind::Formula,
            trace: braking_trace(10, 1),
        };
        let not_reproduced = crate::hybrid::HybridSettlement::from_provider_counterexample(
            &unit.graph,
            claim(&unit, "Positive"),
            HybridCounterexample {
                kind: HybridCounterexampleKind::Formula,
                trace: braking_trace(10, 1),
            },
            super::check::OwnedBounds::unlimited().bounds(),
        )
        .expect("a non-reproducing provider trace settles inconclusive");
        let TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
            DisagreementCause::HybridTrace(HybridTraceDisagreement::NotReproduced {
                counterexample,
            }),
        )) = not_reproduced.value
        else {
            panic!("the original non-reproducing witness is retained");
        };
        assert_eq!(*counterexample, not_reproduced_input);
        assert_eq!(not_reproduced.counterexample, None);

        let changed_model = braking_unit("v' = -v; a' = 0; t' = 1;", "v = 0");
        let not_exact = crate::hybrid::HybridSettlement::from_provider_counterexample(
            &changed_model.graph,
            claim(&changed_model, "Positive"),
            HybridCounterexample {
                kind: HybridCounterexampleKind::Formula,
                trace: braking_trace(10, 1),
            },
            super::check::OwnedBounds::unlimited().bounds(),
        )
        .expect("a non-exact provider trace settles inconclusive");
        let TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
            DisagreementCause::HybridTrace(HybridTraceDisagreement::NotExact { counterexample }),
        )) = not_exact.value
        else {
            panic!("the original inexact witness is retained");
        };
        assert_eq!(
            *counterexample,
            HybridCounterexample {
                kind: HybridCounterexampleKind::Formula,
                trace: braking_trace(10, 1),
            }
        );
        assert_eq!(not_exact.counterexample, None);
    }

    fn proof(method: SolverMethod, seconds: i64) -> SolverResult {
        fsl_eval::simulation::test_route::with_ctx(|ctx| SolverResult {
            method,
            outcome: SolverOutcome::Unsat,
            coverage: SolverCoverage::Bounded {
                horizon: SolverHorizon::new(n(seconds), ctx.bounds(), ctx.builder())
                    .expect("non-negative"),
                jumps: 3,
                exhaustive: BTreeSet::from([BoundDimension::Time]),
            },
        })
    }

    /// FR-250-AC-7: coverage is decided from the checked claim's own clock
    /// and horizon, so the same `Bounded{10, 3, {Time}}` proof settles
    /// `proved` over `SlowEnough` (10 s) and `insufficient-horizon` over
    /// `Positive` (12 s); a plugin's `trusted` proof is checked the same way,
    /// and the plain plugin path admits no `bounded-solver` basis.
    #[trace("TC-705", "FR-250-AC-7")]
    #[test]
    fn coverage_is_decided_from_the_checked_claims_own_horizon() {
        let unit = braking_unit(FLOW, "v = 0");
        let bounds = HybridReplayBounds::unlimited();
        let proved = settle(
            &unit,
            "SlowEnough",
            &proof(SolverMethod::DeltaComplete, 10),
            u64::MAX,
        )
        .expect("settles");
        assert!(matches!(proved.value, TerminalValue::Proved { .. }));
        let short = settle(
            &unit,
            "Positive",
            &proof(SolverMethod::DeltaComplete, 10),
            u64::MAX,
        )
        .expect("settles");
        assert!(matches!(
            short.value,
            TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon { .. })
        ));
        assert_eq!(
            proof(SolverMethod::DeltaComplete, 10)
                .settlement_basis(claim(&unit, "Positive"), &bounds),
            Ok(crate::proof_result::SettlementBasis::Unsettled)
        );

        let basis = |seconds: i64| ProofBasis::BoundedSolver {
            method: SolverMethod::Unclassified,
            horizon: fsl_eval::simulation::test_route::with_ctx(|ctx| {
                SolverHorizon::new(n(seconds), ctx.bounds(), ctx.builder())
                    .expect("non-negative")
            }),
            jumps: 1,
            exhaustive: BTreeSet::from([BoundDimension::Time]),
        };
        let plugin = || BackendId::new("acme");
        let record = |name: &str, basis| {
            hybrid_plugin_proof_record(
                RequestIndex::new(0),
                plugin(),
                basis,
                claim(&unit, name),
                &bounds,
            )
            .expect("route continues")
            .expect("admitted")
        };
        assert!(matches!(
            record("SlowEnough", basis(1)).value(),
            TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon { .. })
        ));
        assert!(matches!(
            record("SlowEnough", basis(10)).value(),
            TerminalValue::Proved {
                certification: Certification::Trusted,
                ..
            }
        ));
        assert!(matches!(
            record("Positive", basis(10)).value(),
            TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon { .. })
        ));
        assert!(matches!(
            record(
                "SlowEnough",
                ProofBasis::InductiveSolver {
                    method: SolverMethod::InductiveEnclosure
                }
            )
            .value(),
            TerminalValue::Proved { .. }
        ));
        assert_eq!(
            TerminalRecord::from_plugin_proof(RequestIndex::new(0), plugin(), basis(10)).err(),
            Some(PluginResultRefusal::Malformed {
                pointer: "/basis/type".to_owned(),
                cause: ValueFault::InvalidValue,
            })
        );
    }

    /// The whole of FR-290-AC-5 and FR-289-AC-9: every plugin basis spelling
    /// reads as the typed value; a non-hybrid basis settles `proved` and
    /// `trusted` naming the plugin; a `bounded-solver` basis is refused by
    /// the generic entry, and on a hybrid claim settles `proved` when its
    /// coverage satisfies the claim and `inconclusive` when it does not.
    #[trace("TC-774", "FR-290-AC-5")]
    #[trace("TC-773", "FR-289-AC-9")]
    #[test]
    fn plugin_bases_read_and_settle_by_item_kind() {
        use crate::proof_result::plugin_read::read_plugin_basis;
        let plugin = || BackendId::new("acme");
        let solver = |method: &str, horizon: Value| {
            json!({"type": "bounded-solver", "exhaustive": ["time"], "horizon": horizon,
                   "jumps": 3, "method": method})
        };
        let five_halves = json!({"denominator": "2", "numerator": "5"});
        let horizon = |value: Rational| {
            fsl_eval::simulation::test_route::with_ctx(|ctx| {
                SolverHorizon::new(value, ctx.bounds(), ctx.builder()).expect("non-negative")
            })
        };
        let bounded = |method, value: Rational| ProofBasis::BoundedSolver {
            method,
            horizon: horizon(value),
            jumps: 3,
            exhaustive: BTreeSet::from([BoundDimension::Time]),
        };
        let read = |value: Value| {
            read_plugin_basis(&value)
                .expect("route continues")
                .expect("reads")
        };

        assert_eq!(read(json!({"type": "exhaustive"})), ProofBasis::Exhaustive);
        assert_eq!(
            read(json!({"type": "bounded-complete", "depth": 4})),
            ProofBasis::BoundedComplete { depth: 4 }
        );
        assert_eq!(
            read(json!({"type": "inductive", "depth": 0})),
            ProofBasis::Inductive { depth: 0 }
        );
        let delta = read(solver("delta-complete", five_halves.clone()));
        assert_eq!(delta, bounded(SolverMethod::DeltaComplete, q(5, 2)));
        assert_eq!(
            read(solver("flowpipe-unrounded", five_halves.clone())),
            bounded(SolverMethod::FlowpipeUnrounded, q(5, 2))
        );
        let reduced = read(json!({"type": "reduced", "reductions": [
            {"parameters": {"proviso": "breadth-first-revisit"}, "reduction": "partial-order", "row": "invariant"},
            {"parameters": {"classes": [["a", "b"]]}, "reduction": "copy-swap", "row": "hyper"}
        ]}));
        assert_eq!(
            reduced,
            ProofBasis::Reduced {
                reductions: vec![
                    AppliedReduction::PartialOrder {
                        proviso: Proviso::BreadthFirstRevisit
                    },
                    AppliedReduction::CopySwap {
                        classes: vec![vec!["a".to_owned(), "b".to_owned()]]
                    },
                ]
            }
        );

        for basis in [
            ProofBasis::Exhaustive,
            ProofBasis::BoundedComplete { depth: 4 },
            ProofBasis::Inductive { depth: 0 },
            reduced,
        ] {
            let expected = match &basis {
                ProofBasis::Exhaustive => ProofBasis::Exhaustive,
                ProofBasis::BoundedComplete { depth } => {
                    ProofBasis::BoundedComplete { depth: *depth }
                }
                ProofBasis::Inductive { depth } => ProofBasis::Inductive { depth: *depth },
                ProofBasis::Reduced { reductions } => ProofBasis::Reduced {
                    reductions: reductions.clone(),
                },
                _ => panic!("the fixture basis is a non-hybrid plugin basis"),
            };
            let record =
                TerminalRecord::from_plugin_proof(RequestIndex::new(2), plugin(), basis)
                    .expect("admitted");
            assert!(matches!(
                record.value(),
                TerminalValue::Proved {
                    basis: actual,
                    certification: Certification::Trusted,
                } if actual == &expected
            ));
            assert_eq!(record.backend(), Some(&plugin()));
        }

        assert_eq!(
            TerminalRecord::from_plugin_proof(
                RequestIndex::new(2),
                plugin(),
                bounded(SolverMethod::DeltaComplete, q(5, 2)),
            )
            .err(),
            Some(invalid_basis_type())
        );

        let unit = braking_unit(FLOW, "v = 0");
        let bounds = HybridReplayBounds::unlimited();
        let hybrid = |name: &str, basis| {
            hybrid_plugin_proof_record(
                RequestIndex::new(2),
                plugin(),
                basis,
                claim(&unit, name),
                &bounds,
            )
            .expect("route continues")
            .expect("admitted")
        };
        let covering = read(solver(
            "delta-complete",
            json!({"denominator": "1", "numerator": "10"}),
        ));
        let proved = hybrid("SlowEnough", covering);
        assert!(matches!(
            proved.value(),
            TerminalValue::Proved {
                basis,
                certification: Certification::Trusted,
            } if basis == &read(solver(
                "delta-complete",
                json!({"denominator": "1", "numerator": "10"}),
            ))
        ));
        assert_eq!(proved.backend(), Some(&plugin()));
        let short = hybrid("SlowEnough", read(solver("delta-complete", five_halves)));
        assert!(matches!(
            short.value(),
            TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon {
                horizon: actual,
                jumps: 3,
                exhaustive,
            }) if *actual == horizon(q(5, 2)) && *exhaustive == BTreeSet::from([BoundDimension::Time])
        ));
    }

    fn invalid_basis_type() -> PluginResultRefusal {
        PluginResultRefusal::Malformed {
            pointer: "/basis/type".to_owned(),
            cause: ValueFault::InvalidValue,
        }
    }

    /// FR-250-AC-6: a first-party `uncertified` `bounded-solver` entry whose
    /// method is `flowpipe-unrounded` or `unclassified` is refused
    /// `invalid_result`/`invalid-value` at `/basis/method`; a classified
    /// method and an `inductive-solver` entry read.
    #[trace("TC-705", "FR-250-AC-6")]
    #[test]
    fn a_first_party_entry_with_an_unsound_method_is_refused() {
        let bounded = |method: &str| {
            json!({"type": "bounded-solver", "method": method, "jumps": 3,
                "exhaustive": ["time"],
                "horizon": {"numerator": "10", "denominator": "1"}})
        };
        for method in ["flowpipe-unrounded", "unclassified"] {
            assert_eq!(
                read_first_party_solver_basis(&bounded(method)),
                Ok(Err(PluginResultRefusal::Malformed {
                    pointer: "/basis/method".to_owned(),
                    cause: ValueFault::InvalidValue,
                }))
            );
        }
        assert!(matches!(
            read_first_party_solver_basis(&bounded("delta-complete")),
            Ok(Ok(ProofBasis::BoundedSolver {
                method: SolverMethod::DeltaComplete,
                ..
            }))
        ));
        assert!(matches!(
            read_first_party_solver_basis(
                &json!({"type": "inductive-solver", "method": "inductive-enclosure"})
            ),
            Ok(Ok(ProofBasis::InductiveSolver { .. }))
        ));
        assert!(matches!(
            read_first_party_solver_basis(&json!({"type": "exhaustive"})),
            Ok(Err(PluginResultRefusal::Unsupported { .. }))
        ));
    }

    fn solved_horizon(
        answer: &crate::hybrid::HybridAnswer,
    ) -> Result<Option<SolverHorizon>, filament_exact::Stop> {
        match &answer.verdict {
            crate::hybrid::HybridVerdict::Solved(SolverResult {
                coverage: SolverCoverage::Bounded { horizon, .. },
                ..
            }) => fsl_eval::simulation::test_route::with_ctx(|ctx| {
                horizon
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map(Some)
            }),
            _ => Ok(None),
        }
    }

    /// FR-750-AC-6: `read_entry` reads an exact number only as the FSpec
    /// FR-331 `Rational` object; a string or a JSON number refuses
    /// `wrong-value-kind` at the member, as does a trace interval end that
    /// is a string.
    #[trace("TC-3035", "FR-750-AC-6")]
    #[test]
    fn read_entry_reads_exact_numbers_only_as_rational_objects() {
        use crate::hybrid::{HybridAnswer, HybridEntryRefusal};
        let unit = braking_unit(FLOW, "v = 0");
        let proved = |horizon: Value| {
            json!({"result": "proved", "certification": "uncertified",
                "basis": {"type": "bounded-solver", "method": "delta-complete",
                    "horizon": horizon, "jumps": 1, "exhaustive": ["time"]}})
        };
        let read = |entry: &Value| {
            HybridAnswer::read_entry(
                entry,
                &[],
                &unit.graph,
                claim(&unit, "SlowEnough"),
                &WireGraph::default(),
            )
        };
        let answer = read(&proved(rational_json(10))).expect("the object form is read");
        assert_eq!(
            solved_horizon(&answer).unwrap_or_else(|stop| std::panic::panic_any(stop)),
            Some(fsl_eval::simulation::test_route::with_ctx(|ctx| {
                SolverHorizon::new(n(10), ctx.bounds(), ctx.builder()).expect("non-negative")
            }))
        );
        for plain in [json!("10"), json!(10)] {
            assert_eq!(
                read(&proved(plain)),
                Err(HybridEntryRefusal::Entry(PluginResultRefusal::Malformed {
                    pointer: "/basis/horizon".to_owned(),
                    cause: ValueFault::WrongValueKind,
                }))
            );
        }
        let mut trace = trace_json();
        trace["start"]["time"]["lower"] = json!("0");
        assert_eq!(
            read(&json!({"result": "inconclusive", "cause": cause_json(trace)})),
            Err(HybridEntryRefusal::Entry(PluginResultRefusal::Malformed {
                pointer: "/cause/trace/start/time/lower".to_owned(),
                cause: ValueFault::WrongValueKind,
            }))
        );
    }

    /// FR-750-AC-11: `read_entry(entry, counterexamples, graph, claim, wire)` reads a
    /// `refuted` entry's position in `counterexamples` into `Refuted`; a
    /// position outside the array, and a trace naming a mode the model lacks,
    /// refuse `invalid-value` at their pointers; an entry that is not a
    /// solver answer is `NotRead`.
    #[trace("TC-3035", "FR-750-AC-11")]
    #[test]
    fn read_entry_reads_refuted_entries_against_the_frames_counterexamples() {
        use crate::hybrid::{HybridAnswer, HybridEntryRefusal, HybridVerdict};
        let unit = braking_unit(FLOW, "v = 0");
        let the_claim = claim(&unit, "SlowEnough");
        let counterexamples = vec![json!({"type": "hybrid-counterexample",
            "kind": "formula", "trace": trace_json()})];
        let refuted = |position: u64| json!({"result": "refuted", "counterexample": position});
        assert_eq!(
            HybridAnswer::read_entry(
                &refuted(0),
                &counterexamples,
                &unit.graph,
                the_claim,
                &WireGraph::default()
            ),
            Ok(HybridAnswer {
                verdict: HybridVerdict::Refuted(Box::new(HybridCounterexample {
                    kind: HybridCounterexampleKind::Formula,
                    trace: braking_trace(10, 0),
                })),
                certificate: None,
            })
        );
        assert_eq!(
            HybridAnswer::read_entry(
                &refuted(1),
                &counterexamples,
                &unit.graph,
                the_claim,
                &WireGraph::default()
            ),
            Err(HybridEntryRefusal::Entry(PluginResultRefusal::Malformed {
                pointer: "/counterexample".to_owned(),
                cause: ValueFault::InvalidValue,
            }))
        );
        let mut halted = trace_json();
        halted["start"]["mode"] = json!("Halted");
        assert_eq!(
            HybridAnswer::read_entry(
                &json!({"result": "inconclusive", "cause": cause_json(halted)}),
                &[],
                &unit.graph,
                the_claim,
                &WireGraph::default()
            ),
            Err(HybridEntryRefusal::Entry(PluginResultRefusal::Malformed {
                pointer: "/cause/trace/start/mode".to_owned(),
                cause: ValueFault::InvalidValue,
            }))
        );
        for entry in [
            json!({"result": "failed", "cause": {"type": "tool-failure"}}),
            json!({"result": "unsupported"}),
        ] {
            let name = entry["result"].as_str().expect("a result").to_owned();
            assert_eq!(
                HybridAnswer::read_entry(
                    &entry,
                    &counterexamples,
                    &unit.graph,
                    the_claim,
                    &WireGraph::default()
                ),
                Err(HybridEntryRefusal::NotRead(name))
            );
        }
    }

    /// FR-750-AC-9: an undefined-evaluation counterexample is written, with
    /// the instant as a point interval and the locus of the term node that
    /// has no value; the locus names a term node of the emitted package, and
    /// a site or term the package does not have has none.
    #[trace("TC-3035", "FR-750-AC-9")]
    #[test]
    fn an_undefined_evaluation_counterexample_is_written_with_its_term_locus() {
        use crate::hybrid::hybrid_locus_wire;
        let unit = braking_unit(FLOW, "v = 0");
        let text = format!("{HEADER}{FUNCTIONS}{}{CLAIMS}", braking(FLOW, "v = 0"));
        let package = crate::compile_package(crate::CompileRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("test", "hybrid-locus"),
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
        let wire = read_graph(package.package().bytes());
        let defined = unit
            .claims
            .iter()
            .position(|name| name == "Defined")
            .expect("the claim");
        let Ok(ExactReplay::Reproduced(found)) =
            exact_replay(&unit, claim(&unit, "Defined"), &braking_trace(10, 0))
        else {
            panic!("the trace reproduces the undefined evaluation");
        };
        let HybridCounterexampleKind::UndefinedEvaluation { at, .. } = &found.kind else {
            panic!("the kind is undefined-evaluation");
        };
        let locus = hybrid_locus_wire(&unit, &wire, defined, &at.locus)
            .expect("the division is a term node of the package");
        assert_eq!(locus["occurrence"]["role"], "expression", "{locus}");
        let written = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            found
                .to_wire(
                    &unit.hybrid_models()[0],
                    &|_| locus.clone(),
                    &fsl_foundation::identity_text::WireLimits::new(
                        ctx.bounds(),
                        ctx.builder(),
                    ),
                )
                .expect("the counterexample fits")
        });
        let kind = &written["kind"];
        assert_eq!(kind["type"], "undefined-evaluation", "{written}");
        assert_eq!(kind["cause"], "division-by-zero", "{written}");
        assert_eq!(kind["where"]["position"], 0, "{written}");
        let half_way = json!({"numerator": "15", "denominator": "2"});
        assert_eq!(
            kind["where"]["time"],
            json!({"lower": half_way, "upper": half_way}),
            "{written}"
        );
        assert_eq!(kind["where"]["locus"], locus, "{written}");
        assert_eq!(
            written["trace"],
            fsl_eval::simulation::test_route::with_ctx(|ctx| {
                found
                    .trace
                    .to_wire(
                        &unit.hybrid_models()[0],
                        &fsl_foundation::identity_text::WireLimits::new(
                            ctx.bounds(),
                            ctx.builder(),
                        ),
                    )
                    .expect("the trace fits")
            })
        );

        // The flow `v' = -a` of `Moving` is a term node too; a mode the model
        // lacks and a term path past a leaf are not.
        let flow = ExpressionLocus {
            site: ExpressionSite::Rate {
                mode: 0,
                variable: 0,
            },
            term: TermLocus::default(),
        };
        assert!(hybrid_locus_wire(&unit, &wire, defined, &flow).is_some());
        let no_mode = ExpressionLocus {
            site: ExpressionSite::Invariant { mode: 9 },
            term: TermLocus::default(),
        };
        assert_eq!(hybrid_locus_wire(&unit, &wire, defined, &no_mode), None);
        let past_a_leaf = ExpressionLocus {
            site: flow.site,
            term: TermLocus {
                term: vec![0, 0, 0],
                body: Vec::new(),
            },
        };
        assert_eq!(hybrid_locus_wire(&unit, &wire, defined, &past_a_leaf), None);
    }

    /// FR-750-AC-9: the plugin reader decodes the wire locus and retains the
    /// rational interval claimed for an irrational instant.
    #[trace("TC-3035", "FR-750-AC-9")]
    #[test]
    fn an_undefined_evaluation_counterexample_reads_back_with_its_interval() {
        use crate::hybrid::hybrid_locus_wire;
        use crate::proof_result::plugin_read::read_plugin_hybrid_counterexample_over;
        let unit = braking_unit(FLOW, "v = 0");
        let text = format!("{HEADER}{FUNCTIONS}{}{CLAIMS}", braking(FLOW, "v = 0"));
        let package = crate::compile_package(crate::CompileRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("test", "hybrid-locus-read"),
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
        let wire = read_graph(package.package().bytes());
        let claim_index = unit
            .claims
            .iter()
            .position(|name| name == "Defined")
            .expect("the claim");
        let checked_claim = claim(&unit, "Defined");
        let Ok(ExactReplay::Reproduced(found)) =
            exact_replay(&unit, checked_claim, &braking_trace(10, 0))
        else {
            panic!("the trace reproduces the undefined evaluation");
        };
        let HybridCounterexampleKind::UndefinedEvaluation { at, .. } = &found.kind else {
            panic!("the kind is undefined-evaluation");
        };
        let locus = hybrid_locus_wire(&unit, &wire, claim_index, &at.locus)
            .expect("the division is a term node of the package");
        let value = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            found
                .to_wire(
                    &unit.hybrid_models()[0],
                    &|_| locus.clone(),
                    &fsl_foundation::identity_text::WireLimits::new(
                        ctx.bounds(),
                        ctx.builder(),
                    ),
                )
                .expect("counterexample fits")
        });
        let read = read_plugin_hybrid_counterexample_over(
            &json!({"counterexample": value}),
            &unit,
            checked_claim,
            &wire,
        )
        .expect("the route continues")
        .expect("the undefined counterexample reads back against the checked graph");
        let HybridCounterexampleKind::UndefinedEvaluation { at: read_at, cause } = read.kind else {
            panic!("read-back preserves the undefined-evaluation kind");
        };
        assert_eq!(cause, UndefinedCause::DivisionByZero);
        assert_eq!(read_at.state, at.state);
        assert_eq!(read_at.locus, at.locus);
        assert_eq!(read_at.time_interval, Some(point(q(15, 2))));

        let mut malformed = value;
        malformed["kind"]["cause"] = json!("undefined");
        assert!(matches!(
            read_plugin_hybrid_counterexample_over(
                &json!({"counterexample": malformed}),
                &unit,
                checked_claim,
                &wire,
            ),
            Ok(Err(PluginResultRefusal::Malformed { pointer, cause: ValueFault::InvalidValue }))
                if pointer == "/kind/cause"
        ));

        let irrational =
            with_meter(|meter| Poly::new(vec![n(-2), n(0), n(1)]).roots_in(&n(1), &n(2), meter))
                .expect("roots")
                .into_iter()
                .next()
                .expect("sqrt(2) is isolated in (1, 2)");
        let ExactReal::Root(root) = irrational else {
            panic!("sqrt(2) is irrational");
        };
        let root = ExactReal::Root(root);
        let mut irrational = with_meter(|meter| copy_counterexample(&found, meter));
        let HybridCounterexampleKind::UndefinedEvaluation { at, .. } = &mut irrational.kind else {
            panic!("the kind is undefined-evaluation");
        };
        at.time = with_meter(|meter| root.copy(meter).expect("the isolated root fits"));
        at.time_interval = None;
        let irrational_wire = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            irrational
                .to_wire(
                    &unit.hybrid_models()[0],
                    &|_| locus.clone(),
                    &fsl_foundation::identity_text::WireLimits::new(
                        ctx.bounds(),
                        ctx.builder(),
                    ),
                )
                .expect("the irrational counterexample fits")
        });
        with_meter(|meter| {
            use std::cmp::Ordering::Less;
            let ExactReal::Root(root_parts) = &root else {
                panic!("sqrt(2) is irrational");
            };
            let lower = ExactReal::Rational(
                root_parts
                    .lower()
                    .checked_copy(meter.bounds(), meter.storage())
                    .expect("the lower endpoint fits"),
            );
            let upper = ExactReal::Rational(
                root_parts
                    .upper()
                    .checked_copy(meter.bounds(), meter.storage())
                    .expect("the upper endpoint fits"),
            );
            let root_copy = root.copy(meter).expect("the root fits");
            assert_eq!(
                lower.compare(&root_copy, meter),
                Ok(Less)
            );
            assert_eq!(
                root_copy.compare(&upper, meter),
                Ok(Less)
            );
        });
        let read = read_plugin_hybrid_counterexample_over(
            &json!({"counterexample": irrational_wire}),
            &unit,
            checked_claim,
            &wire,
        )
        .expect("the route continues")
        .expect("the irrational instant's interval reads back");
        let HybridCounterexampleKind::UndefinedEvaluation { at, .. } = read.kind else {
            panic!("read-back preserves the undefined-evaluation kind");
        };
        assert_eq!(
            at.time_interval,
            Some(with_meter(|meter| {
                let ExactReal::Root(root) = &root else {
                    panic!("sqrt(2) is irrational");
                };
                ExactInterval {
                    lower: root
                        .lower()
                        .checked_copy(meter.bounds(), meter.storage())
                        .expect("the lower endpoint fits"),
                    upper: root
                        .upper()
                        .checked_copy(meter.bounds(), meter.storage())
                        .expect("the upper endpoint fits"),
                }
            }))
        );
    }

    /// FR-750-AC-14: the four catalogued undefined causes round-trip, with
    /// function and capture identities reconstructed from the emitted term.
    #[trace("TC-3037", "FR-750-AC-14")]
    #[trace("FSpec-TC-2051", "FSpec-FR-193-AC-26")]
    #[test]
    fn the_four_undefined_causes_round_trip_through_wire_read_back() {
        use crate::hybrid::hybrid_locus_wire;
        use crate::hybrid_replay::locus::term_at_locus as hybrid_term_at_locus;
        use crate::proof_result::plugin_read::read_plugin_hybrid_counterexample_over;

        let claims = concat!(
            "temporal DivisionCase using p over (h: Braking) clock \"model-time\" on origin { ",
            "always holds(1 / (h.v - 5) != 0) }\n",
            "temporal ParameterCase using p over (h: Braking) clock \"model-time\" on origin { ",
            "always holds(1 + drag(120) > 0) }\n",
            "temporal RootParameterCase using p over (h: Braking) clock \"model-time\" on origin { ",
            "always holds(accept(120)) }\n",
            "temporal ResultCase using p over (h: Braking) clock \"model-time\" on origin { ",
            "always holds(limited(2) > 0) }\n",
            "temporal CaptureCase using p over (h: Braking) clock \"model-time\" on origin { ",
            "capture v0: Rational[0, 10; 1, 1] = h.v + 1; always holds(v0 > 0) }\n",
        );
        let declarations = format!(
            "{}\
             function limited using v(s: Rational[-100, 100; 1, 1]): Rational[-100, 100; 1, 1] pure {{ s }}\n\
             function accept using v(r: Rational[-100, 100; 1, 1]): Boolean pure {{ r > rational(0, 1) }}\n\
             {}",
            braking(FLOW, "v = 0"),
            claims,
        );
        let unit = check(&declarations);
        let source = format!("{HEADER}{FUNCTIONS}{declarations}");
        let package = crate::compile_package(crate::CompileRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("test", "hybrid-undefined-causes"),
                package_name: "fixture".into(),
                path: "unit.native",
                bytes: source.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &crate::spine::DependencyInput::default(),
            crate::StageLimits::default(),
            crate::ReplayLimits::default(),
        ))
        .expect("all four undefined expressions compile");
        let wire = read_graph(package.package().bytes());
        let cases = [
            (
                "DivisionCase",
                ExpressionLocus {
                    site: ExpressionSite::ClaimAtom { atom: 0 },
                    term: TermLocus {
                        term: vec![0],
                        body: Vec::new(),
                    },
                },
                UndefinedCause::DivisionByZero,
            ),
            (
                "ParameterCase",
                ExpressionLocus {
                    site: ExpressionSite::ClaimAtom { atom: 0 },
                    term: TermLocus {
                        term: vec![0, 1],
                        body: Vec::new(),
                    },
                },
                UndefinedCause::OutsideParameterRange {
                    function: fsl_semantics::check::CheckedFunctionRef::new(0),
                    parameter: 0,
                },
            ),
            (
                "RootParameterCase",
                ExpressionLocus {
                    site: ExpressionSite::ClaimAtom { atom: 0 },
                    term: TermLocus {
                        term: Vec::new(),
                        body: Vec::new(),
                    },
                },
                UndefinedCause::OutsideParameterRange {
                    function: fsl_semantics::check::CheckedFunctionRef::new(0),
                    parameter: 0,
                },
            ),
            (
                "ResultCase",
                ExpressionLocus {
                    site: ExpressionSite::ClaimAtom { atom: 0 },
                    term: TermLocus {
                        term: vec![0],
                        body: Vec::new(),
                    },
                },
                UndefinedCause::OutsideResultRange {
                    function: fsl_semantics::check::CheckedFunctionRef::new(0),
                },
            ),
            (
                "CaptureCase",
                ExpressionLocus {
                    site: ExpressionSite::Capture { capture: 0 },
                    term: TermLocus::default(),
                },
                UndefinedCause::OutsideCaptureRange { capture: 0 },
            ),
        ];
        for (name, locus, expected) in cases {
            let claim_index = unit
                .claims
                .iter()
                .position(|candidate| candidate == name)
                .expect("the named claim exists");
            let checked_claim = claim(&unit, name);
            let actual_expected = match expected {
                UndefinedCause::OutsideParameterRange { parameter, .. } => {
                    let HybridTerm::Call(function, _) =
                        hybrid_term_at_locus(&unit, claim_index, &locus)
                            .expect("the parameter locus names its function call")
                    else {
                        panic!("the parameter locus names a call");
                    };
                    UndefinedCause::OutsideParameterRange {
                        function: *function,
                        parameter,
                    }
                }
                UndefinedCause::OutsideResultRange { .. } => {
                    let HybridTerm::Call(function, _) =
                        hybrid_term_at_locus(&unit, claim_index, &locus)
                            .expect("the result locus names its function call")
                    else {
                        panic!("the result locus names a call");
                    };
                    UndefinedCause::OutsideResultRange {
                        function: *function,
                    }
                }
                cause => cause,
            };
            let locus_wire = hybrid_locus_wire(&unit, &wire, claim_index, &locus)
                .unwrap_or_else(|| panic!("{name}: the expression has an emitted term node"));
            let counterexample = HybridCounterexample {
                kind: HybridCounterexampleKind::UndefinedEvaluation {
                    at: Box::new(UndefinedInstant {
                        state: 0,
                        time: ExactReal::Rational(q(1, 1)),
                        time_interval: None,
                        locus: locus.clone(),
                    }),
                    cause: expected,
                },
                trace: braking_trace(10, 0),
            };
            let value = fsl_eval::simulation::test_route::with_ctx(|ctx| {
                counterexample
                    .to_wire(
                        &unit.hybrid_models()[0],
                        &|_| locus_wire.clone(),
                        &fsl_foundation::identity_text::WireLimits::new(
                            ctx.bounds(),
                            ctx.builder(),
                        ),
                    )
                    .expect("counterexample fits")
            });
            let read = read_plugin_hybrid_counterexample_over(
                &json!({"counterexample": value}),
                &unit,
                checked_claim,
                &wire,
            )
            .expect("the route continues")
            .expect("the catalogued cause and locus read back");
            let HybridCounterexampleKind::UndefinedEvaluation { at, cause } = read.kind else {
                panic!("read-back retains the undefined-evaluation variant");
            };
            assert_eq!(cause, actual_expected, "{name}");
            assert_eq!(at.locus, locus, "{name}");
            assert_eq!(at.state, 0, "{name}");
        }
    }

    /// The graph of the package emitted for `text`, which spells a `Locus`.
    fn emitted_wire(text: &str) -> fsl_package_base::wire_id::WireGraph {
        let package = crate::compile_package(crate::CompileRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("test", "hybrid-locus"),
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
        read_graph(package.package().bytes())
    }

    /// FR-750-AC-13: `read_entry` resolves an `unsupported`
    /// `expression-form` entry's `locus` through the graph to the flow site
    /// of `v` in `Moving` and the division's term path, never `NotRead`; a
    /// locus naming another expression, or a node outside the model, refuses
    /// at `/diagnostic/detail/locus` and a `mode` the model lacks at
    /// `/diagnostic/detail/mode`; another diagnostic is not a solver answer.
    #[trace("TC-3037", "FR-750-AC-13")]
    #[trace("FSpec-TC-2051", "FSpec-FR-193-AC-25")]
    #[test]
    fn read_entry_resolves_an_unsupported_entrys_locus_through_the_graph() {
        use crate::hybrid::{
            hybrid_locus_wire, HybridAnswer, HybridEntryRefusal, HybridVerdict,
            UnsupportedConstruct,
        };
        let flow = "v' = -a / (1 + v); a' = 0; t' = 1;";
        let unit = braking_unit(flow, "v = 0");
        let text = format!("{HEADER}{FUNCTIONS}{}{CLAIMS}", braking(flow, "v = 0"));
        let emitted = emitted_wire(&text);
        let found = claim(&unit, "SlowEnough");
        let position = 0;
        let node = |site: ExpressionSite| {
            hybrid_locus_wire(
                &unit,
                &emitted,
                position,
                &ExpressionLocus {
                    site,
                    term: TermLocus::default(),
                },
            )
            .expect("the site is a term node of the package")
        };
        let division = node(ExpressionSite::Rate {
            mode: 0,
            variable: 0,
        });
        let entry = |mode: &str, locus: &Value| {
            json!({"result": "unsupported", "diagnostic": {
                "code": "unsupported_construct", "cause": "expression-form",
                "detail": {"form": "division", "declaration": "Braking",
                    "mode": mode, "variable": "v", "locus": locus}}})
        };
        let read =
            |entry: &Value| HybridAnswer::read_entry(entry, &[], &unit.graph, found, &emitted);
        assert_eq!(
            read(&entry("Moving", &division)),
            Ok(HybridAnswer {
                verdict: HybridVerdict::Unsupported(UnsupportedConstruct {
                    form: "division".to_owned(),
                    site: ExpressionSite::Rate {
                        mode: 0,
                        variable: 0,
                    },
                    term: TermLocus::default(),
                    mode: ModeIndex::new(0),
                    variable: Some(VariableIndex::new(0)),
                }),
                certificate: None,
            })
        );
        let refused = |member: &str| {
            Err(HybridEntryRefusal::Entry(PluginResultRefusal::Malformed {
                pointer: format!("/diagnostic/detail/{member}"),
                cause: ValueFault::InvalidValue,
            }))
        };
        let guard = node(ExpressionSite::Guard {
            mode: 0,
            transition: 0,
        });
        assert_eq!(read(&entry("Moving", &guard)), refused("locus"));
        let outside = node(ExpressionSite::ClaimAtom { atom: 0 });
        assert_eq!(read(&entry("Moving", &outside)), refused("locus"));
        assert_eq!(read(&entry("Halted", &division)), refused("mode"));
        let tool = json!({"result": "unsupported", "diagnostic": {
            "code": "unsupported_projection", "cause": "tool-unavailable"}});
        assert_eq!(
            read(&tool),
            Err(HybridEntryRefusal::NotRead("unsupported".to_owned()))
        );
    }

    /// FR-750 "Replay refusals", FR-750-AC-14 (comparison half): a provider's
    /// `undefined-evaluation` claim agrees with the reproduced one only at
    /// the reproduced position, locus and cause with a `time` that contains
    /// the reproduced instant; any other claim is `NotReproduced`.
    #[trace("TC-3037", "FR-750-AC-14")]
    #[trace("FSpec-TC-2051", "FSpec-FR-193-AC-26")]
    #[test]
    fn an_undefined_evaluation_claim_agrees_only_with_the_reproduced_one() {
        let unit = braking_unit(FLOW, "v = 0");
        let defined = claim(&unit, "Defined");
        let Ok(ExactReplay::Reproduced(found)) =
            exact_replay(&unit, defined, &braking_trace(10, 0))
        else {
            panic!("the trace reproduces the undefined evaluation");
        };
        let settle = |claimed: &HybridCounterexample| {
            HybridSettlement::from_provider_counterexample(
                &unit,
                defined,
                with_meter(|meter| copy_counterexample(claimed, meter)),
                super::check::OwnedBounds::unlimited().bounds(),
            )
            .expect("the claim replays")
        };
        assert!(matches!(
            settle(&found).value.native_value(),
            TerminalValue::Refuted
        ));
        let HybridCounterexampleKind::UndefinedEvaluation { at, cause } = &found.kind else {
            panic!("the kind is undefined-evaluation");
        };
        let claim_with = |at: UndefinedInstant, cause: UndefinedCause| HybridCounterexample {
            kind: HybridCounterexampleKind::UndefinedEvaluation {
                at: Box::new(at),
                cause,
            },
            trace: with_meter(|meter| copy_trace(&found.trace, meter)),
        };
        let disagrees = |claimed: HybridCounterexample| {
            assert!(
                matches!(
                    settle(&claimed).value,
                    TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                        DisagreementCause::HybridTrace(
                            HybridTraceDisagreement::NotReproduced { .. }
                        )
                    ))
                ),
                "{claimed:?}"
            );
        };
        disagrees(claim_with(
            with_meter(|meter| copy_undefined_instant(at, meter)),
            UndefinedCause::OutsideCaptureRange { capture: 0 },
        ));
        let mut later = with_meter(|meter| copy_undefined_instant(at, meter));
        later.time = ExactReal::Rational(q(8, 1));
        disagrees(claim_with(later, *cause));
        let mut elsewhere = with_meter(|meter| copy_undefined_instant(at, meter));
        elsewhere.state = 1;
        disagrees(claim_with(elsewhere, *cause));
        // A claimed formula counterexample against an undefined one.
        disagrees(HybridCounterexample {
            kind: HybridCounterexampleKind::Formula,
            trace: with_meter(|meter| copy_trace(&found.trace, meter)),
        });
    }
}
