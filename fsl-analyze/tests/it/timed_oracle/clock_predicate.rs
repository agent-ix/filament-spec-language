// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-420 "Windows on an idle tail": a claim predicate, `when` guard or
//! `elapsed` `A` that reads a clock can start its window at an idle-tail
//! stutter position. The sampler and the record checker end a run by one
//! rule (FSpec FR-410 `idle-tail`): a quiescent run whose window has not
//! started ends `idle-tail` where a clock-reading start can still start it,
//! and `complete` where it never can. Until a claim predicate that reads a
//! clock has a package form, the checker refuses such a claim with a typed
//! `unsupported_construct`/`not-yet-implemented` cause naming the construct
//! at the read, and a claim that reads no clock checks unchanged. The
//! refusal is the interim for FR-254-AC-11 (either typed stop, never
//! `measured`) and for FR-254-AC-12's decided claims; an `on each` claim
//! whose `when` guard reads a clock is refused at checking (FR-254-AC-13).

use filament_exact::{Cancel, Integer, ObjectReference, Rational, ValueType};
use fsl_eval::simulation::model::{
    sample_timed_from, PlaceConstraint, PredicateReading, TimedReading, TimedSample, TimedState,
    TimedSystem, WindowStart,
};
use fsl_eval::simulation::{
    replay_timed_record, ChoicePoint, SampleEnd, SampledDisagreement, TimedRecord, TimedReplay,
};
use fsl_semantics::check::SemanticCheckRefusal;
use fsl_semantics::check::{
    BoundedMeasure, CheckCause, CheckedPredicate, ClockId, ClockOp, Event, ProbForm, TemporalCause,
    TimedConstruct,
};
use ix_trace_rs::trace;

use super::models::{formula, sampled, PROFILES};
use crate::timed_world::{self, DENSE};

/// The hand model of QSL-3678: `go` takes `phase` 0 to 1 after exactly
/// 1 ms; the clock `x` is never reset, so it equals the model time. Over the
/// sampled run the only stamps are the initial state at 0 ms, the post-state
/// of `go` at 1 ms and the idle tail from 1 ms on.
pub(super) fn body(claims: &str) -> String {
    format!(
        "{DENSE}pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
         post Went using v on M::Call::go {{ self.phase = 1 }}\n\
         delay M::Call::go ~ discrete {{ 1 ms: 1 }};\n\
         workload W on M {{ weight Call::go = 1; }}\n\
         {claims}"
    )
}

pub(super) fn document() -> Vec<u8> {
    timed_world::document(&["x"], &[("go", &["phase"])])
}

/// The FR-254-AC-11 claims over `Wake` (`go` at 1 ms, then an idle tail with
/// `x` = 1 ms and never reset), as (activation, event): each reads a clock in
/// a predicate, so its reading differs between completions.
const AC_11: [(&str, &str); 2] = [
    (
        "on origin",
        "quantile 0.5 of (elapsed from holds(c.x >= 2 ms) until holds(c.phase = 0) \
         within 2 ms) <= 1 ms",
    ),
    (
        "on origin",
        "mean of (fraction holds(c.x >= 2 ms) over [0, 4 ms]) <= 0.25",
    ),
];

/// The FR-254-AC-13 claim over `Wake`: an `on each` claim whose `when` guard
/// reads a clock.
const AC_13: (&str, &str) = (
    "on each (k: M::Call) when (k.x >= 2 ms)",
    "probability >= 0.5 [eventually[0 ms, 1 ms] holds(k.phase = 0)]",
);

/// The FR-254-AC-12 claims over `Wake`: decided by step 2, each reads a clock
/// in a predicate, so each is refused until step 2 admits it.
const AC_12: [(&str, &str); 2] = [
    (
        "on origin",
        "probability >= 0.5 [elapsed from holds(c.x >= 1 ms) until holds(c.phase = 1) \
         within 2 ms <= 1 ms]",
    ),
    (
        "on origin",
        "mean of (fraction holds(c.x >= 2 ms) over [0, 1 ms]) <= 0.25",
    ),
];

/// The quantile claim of FR-254-AC-11: `A` is `holds(c.x >= 2 ms)`.
fn clock_claim() -> String {
    claim_on(AC_11[0].0, AC_11[0].1)
}

/// FSpec FR-420 "Windows on an idle tail" (FR-420-AC-20): each claim of
/// FR-254-AC-11 reads a clock, so a completion with a stutter at 2 ms or
/// later starts the window while the empty completion does not, and the
/// sampler (which reads the discrete state only) would end every run
/// `complete` as if no window ever started. Until step 2 settles them with
/// one of the two typed stops, the check refuses each
/// `unsupported_construct`/`not-yet-implemented`, naming the clock-reading
/// predicate, and never `UnknownField`. The AC-12 claims, decided by step 2,
/// are refused the same way until it lands.
#[trace("TC-709", "FR-254-AC-11", "FSpec-TC-374", "FSpec-FR-420-AC-20")]
#[test]
fn a_clock_reading_claim_predicate_is_refused_as_unsupported() {
    for (on, form) in AC_11.into_iter().chain(AC_12) {
        let claim = claim_on(on, form);
        let refusals = timed_world::refusals(&document(), PROFILES, &body(&claim));
        let [refusal] = refusals.as_slice() else {
            panic!("{form}: one refusal: {refusals:?}");
        };
        assert_eq!(
            (refusal.cause.code(), refusal.cause.cause()),
            (
                fsl_foundation::diagnostic::Code::UnsupportedConstruct,
                Some("not-yet-implemented")
            ),
            "{form}: {refusal:?}"
        );
        assert!(is_clock_predicate_refusal(refusal), "{form}: {refusal:?}");
    }
}

fn is_clock_predicate_refusal(refusal: &SemanticCheckRefusal) -> bool {
    matches!(
        refusal.cause.as_ref(),
        CheckCause::TimedNotChecked {
            construct: TimedConstruct::ClockReadingPredicate,
            ..
        }
    )
}

/// The claim `form` with the activation `on` and the `over` binder `c`.
fn claim_on(on: &str, form: &str) -> String {
    format!(
        "probabilistic Clk using ev on M over (c: M::Call) under W {on} \
         with alpha 0.1, beta 0.1, indifference 0.005 {{ {form} }}\n"
    )
}

/// [`claim_on`] with no `over` binder.
fn claim_free(form: &str) -> String {
    format!(
        "probabilistic Clk using ev on M under W on origin \
         with alpha 0.1, beta 0.1, indifference 0.005 {{ {form} }}\n"
    )
}

/// The guard test: no checked claim reads a clock in a predicate. A claim
/// whose `A`, `B`, predicate or `when` guard reads a clock is refused at the
/// check, so it cannot reach the sampler's window start, which reads
/// `state.discrete()` only and ends a run with no started window `complete`.
/// Each form fails this test if the refusal is bypassed, that is if the claim
/// checks.
#[trace("TC-709", "FR-254-AC-11", "FSpec-TC-374", "FSpec-FR-420-AC-20")]
#[test]
fn a_clock_reading_claim_never_reaches_the_sampler() {
    let elapsed = "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
                   within 2 ms <= 1 ms]";
    let extra: [(&str, &str); 4] = [
        (
            "on origin",
            "probability >= 0.5 [elapsed from holds(c.x >= 2 ms) until holds(c.phase = 0) \
             within 2 ms <= 1 ms]",
        ),
        (
            "on origin",
            "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.x >= 2 ms) \
             within 2 ms <= 1 ms]",
        ),
        ("on each (q: M::Call) when (q.x >= 2 ms)", elapsed),
        ("on each (q: M::Call) when (c.x >= 2 ms)", elapsed),
    ];
    for (on, form) in AC_11.into_iter().chain(AC_12).chain([AC_13]).chain(extra) {
        let claim = claim_on(on, form);
        let refusals = timed_world::try_refusals(&document(), PROFILES, &body(&claim))
            .expect_err("the clock-reading claim must be refused, not checked");
        assert!(
            refusals.iter().any(is_clock_predicate_refusal),
            "{on} {form}: {refusals:?}"
        );
    }
    // A claim with no `over` binder reads objects through a population.
    for form in [
        "probability >= 0.5 [elapsed from holds(exists(d in M::calls: d.x >= 2 ms)) \
         until holds(exists(d in M::calls: d.phase = 1)) within 2 ms <= 1 ms]",
        "mean of (fraction holds(forall(d in M::calls: d.x >= 2 ms)) over [0, 4 ms]) <= 0.25",
    ] {
        let refusals = timed_world::try_refusals(&document(), PROFILES, &body(&claim_free(form)))
            .expect_err("the clock-reading claim must be refused, not checked");
        assert!(
            refusals.iter().any(is_clock_predicate_refusal),
            "{form}: {refusals:?}"
        );
    }
}

/// FR-230 "Clock constraints and guards": a clock in a measure's threshold
/// is no predicate or guard, and no atomic clock constraint: it is read as a
/// value the measure is compared with, so it refuses
/// `invalid_timed_model`/`clock-read-outside-constraint` at the read, through
/// the `over` binder (`c.x`) and through the `on each` binder (`k.x`) alike.
#[trace("TC-709")]
#[test]
fn a_clock_in_a_threshold_is_read_outside_a_constraint() {
    for (on, binder) in [("on origin", "c"), ("on each (k: M::Call)", "k")] {
        let claim = claim_on(
            on,
            &format!(
                "probability >= 0.5 [elapsed from holds({binder}.phase = 0) \
                 until holds({binder}.phase = 1) within 2 ms <= {binder}.x]"
            ),
        );
        let body = body(&claim);
        let refusals = timed_world::refusals(&document(), PROFILES, &body);
        let [refusal] = refusals.as_slice() else {
            panic!("{on}: one refusal: {refusals:?}");
        };
        assert_eq!(
            (refusal.cause.code(), refusal.cause.cause()),
            (
                fsl_foundation::diagnostic::Code::InvalidTimedModel,
                Some("clock-read-outside-constraint")
            ),
            "{on}: {refusal:?}"
        );
        let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
            panic!("{on}: a timed-model refusal: {refusal:?}");
        };
        let TemporalCause::ClockReadOutsideConstraint { span } = cause.as_ref() else {
            panic!("{on}: a read outside a constraint: {cause:?}");
        };
        let unit = timed_world::unit_text(timed_world::PACKAGE, PROFILES, &body);
        assert_eq!(&unit[span.start..span.end], format!("{binder}.x"), "{on}");
    }
}

/// FR-254-AC-13: the `on each` claim whose `when` guard reads `k.x` is
/// refused at checking `unsupported_construct`/`not-yet-implemented`
/// (`TimedNotChecked{ClockReadingPredicate}`) at the read `k.x`, never
/// `UnknownField`; the unit emits no package, so no sample is drawn.
#[trace("TC-709", "FR-254-AC-13", "FSpec-TC-374", "FSpec-FR-420-AC-22")]
#[test]
fn an_on_each_claim_whose_guard_reads_a_clock_is_refused_at_checking() {
    let body = body(&claim_on(AC_13.0, AC_13.1));
    let refusals = timed_world::try_refusals(&document(), PROFILES, &body)
        .expect_err("the unit emits no package");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(
        (refusal.cause.code(), refusal.cause.cause()),
        (
            fsl_foundation::diagnostic::Code::UnsupportedConstruct,
            Some("not-yet-implemented")
        ),
        "{refusal:?}"
    );
    let CheckCause::TimedNotChecked {
        construct: TimedConstruct::ClockReadingPredicate,
        span,
    } = refusal.cause.as_ref()
    else {
        panic!("a clock-reading predicate refusal: {refusal:?}");
    };
    let unit = timed_world::unit_text(timed_world::PACKAGE, PROFILES, &body);
    assert_eq!(&unit[span.start..span.end], "k.x");
}

/// The refusal is at the read: its span is the text `c.x`, not the start of
/// the unit.
#[trace("TC-709", "FR-254-AC-11", "FSpec-TC-374", "FSpec-FR-420-AC-20")]
#[test]
fn the_refusal_is_located_at_the_clock_read() {
    let claim = clock_claim();
    let body = body(&claim);
    let refusals = timed_world::refusals(&document(), PROFILES, &body);
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    let CheckCause::TimedNotChecked { span, .. } = refusal.cause.as_ref() else {
        panic!("a timed refusal: {refusal:?}");
    };
    let unit = timed_world::unit_text(timed_world::PACKAGE, PROFILES, &body);
    assert_eq!(&unit[span.start..span.end], "c.x");
}

/// The same claim over the discrete `phase` reads no clock and checks.
#[trace("TC-709")]
#[test]
fn a_claim_predicate_reading_no_clock_checks() {
    let claims = sampled(
        "W",
        "Idle",
        "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
         within 2 ms <= 1 ms]",
    ) + &formula("Moved", "holds(c.phase = 1)");
    let _ = timed_world::world(&document(), PROFILES, &body(&claims));
}

/// A start predicate over `Wake`'s call, read as FR-230 reads a guard part:
/// the data predicate `data` at the discrete state (`true` when absent), and
/// where it holds the clock constraint `x op bound` on the call's clock.
struct ClockStart<'t, 's, 'a> {
    timed: &'t TimedSystem<'s, 'a>,
    over: ObjectReference,
    data: Option<&'t CheckedPredicate>,
    op: ClockOp,
    bound: Rational,
}

impl ClockStart<'_, '_, '_> {
    fn reading(&self, state: &TimedState) -> TimedReading {
        let holds = match self.data {
            None => true,
            Some(data) => {
                let readings = self
                    .timed
                    .claim_readings(state, &[(data, Some(&self.over))])
                    .expect("the data predicate reads");
                readings.first().map(|reading| reading.at(state.clocks()))
                    == Some(PredicateReading::True)
            }
        };
        let place = self
            .timed
            .place(&self.over, ClockId::from_index(0))
            .expect("the call has its clock");
        TimedReading::Clocked(if holds {
            vec![vec![PlaceConstraint::new(
                place,
                evaluator_clock_op(self.op),
                self.bound.clone(),
            )]]
        } else {
            Vec::new()
        })
    }
}

impl WindowStart for ClockStart<'_, '_, '_> {
    fn starts(&mut self, state: &TimedState) -> bool {
        self.reading(state).at(state.clocks()) == PredicateReading::True
    }

    fn can_start_on_idle_tail(&mut self, state: &TimedState) -> bool {
        self.reading(state)
            .holds_after(state.clocks())
            .is_some_and(|delays| !delays.is_empty())
    }
}

fn ms(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

fn evaluator_clock_op(op: ClockOp) -> filament_checked::model::task::ClockOp {
    use filament_checked::model::task::ClockOp as EvaluatorClockOp;

    match op {
        ClockOp::Less => EvaluatorClockOp::Less,
        ClockOp::LessOrEqual => EvaluatorClockOp::LessOrEqual,
        ClockOp::Equal => EvaluatorClockOp::Equal,
        ClockOp::GreaterOrEqual => EvaluatorClockOp::GreaterOrEqual,
        ClockOp::Greater => EvaluatorClockOp::Greater,
    }
}

/// `Wake` with a claim over the discrete `phase` only, whose `A` is the data
/// predicate `phase = 0` the window starts read. With `still`, `go` is
/// never enabled, so the initial state is quiescent at stamp 0.
fn wake(still: bool) -> crate::timed_world::World {
    let claim = claim_on(
        "on origin",
        "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
         within 2 ms <= 1 ms]",
    );
    let body = if still {
        body(&claim).replace("{ self.phase = 0 }\npost", "{ self.phase = 1 }\npost")
    } else {
        body(&claim)
    };
    timed_world::world(&document(), PROFILES, &body)
}

/// The `phase = 0` predicate of [`wake`]'s claim.
fn phase_zero(world: &crate::timed_world::World) -> &CheckedPredicate {
    let claim = world
        .package
        .graph()
        .probabilistic_model()
        .claim("Clk")
        .expect("the claim checks");
    let ProbForm::Probability {
        event:
            Event::Compare {
                measure: BoundedMeasure::Elapsed { from, .. },
                ..
            },
        ..
    } = &claim.form
    else {
        panic!("an elapsed comparison: {:?}", claim.form);
    };
    from
}

/// The run of trace 0 under seed 7 through a 2 ms window that `start` opens,
/// and its replay from its own steps with `end` as recorded.
fn run_and_replay(
    world: &crate::timed_world::World,
    data: bool,
    op: ClockOp,
    bound: Rational,
    recorded_end: Option<SampleEnd>,
) -> (TimedSample, TimedReplay) {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let workload = world
        .package
        .graph()
        .evaluator_probabilistic_model()
        .workload("W")
        .expect("the workload checks");
    let object = match &world
        .package
        .graph()
        .probabilistic_model()
        .claim("Clk")
        .and_then(|claim| claim.over.as_ref())
        .expect("an over binder")
        .value_type
    {
        ValueType::Reference(object) => object.clone(),
        other => panic!("an object type: {other:?}"),
    };
    let instances = system
        .claim_instances(&ValueType::Reference(object.clone()))
        .expect("one call");
    let over = system
        .written_reference(object, instances.first())
        .expect("the call's reference");
    let predicate = phase_zero(world);
    let mut start = ClockStart {
        timed: &timed,
        over,
        data: data.then_some(predicate),
        op,
        bound,
    };
    let initial = timed.initial().remove(0);
    let at = ChoicePoint {
        seed: 7,
        trace: 0,
        step: 0,
        choice: 0,
    };
    let run = sample_timed_from(&timed, &initial, workload, at, 64, &ms(2), &mut start, 100)
        .expect("the run samples");
    let end = recorded_end.unwrap_or_else(|| run.end.clone());
    let replayed = replay_timed_record(
        &timed,
        &initial,
        workload,
        at,
        64,
        TimedRecord {
            steps: &run.steps,
            end: &end,
        },
        &ms(2),
        &mut start,
        &Cancel::new(),
    )
    .expect("the record replays");
    (run, replayed)
}

/// Whether `replayed` reproduced a run ending `end`.
fn reproduced(replayed: &TimedReplay, end: &SampleEnd) -> bool {
    matches!(replayed, TimedReplay::Reproduced(run) if run.end == *end)
}

/// FSpec FR-410 `idle-tail` (#4185 FND-006): on `Wake`, `x >= 2 ms` holds at
/// neither sampled position (0 and 1 ms) and after a delay of 1 ms from the
/// idle tail's first position (`x = 1 ms`), so the quiescent run ends
/// `idle-tail` with no window started, never `complete`, in the sampler and
/// in the record checker; a record of it that says `complete` disagrees at
/// its end.
#[trace("TC-709")]
#[test]
fn a_window_a_clock_can_still_start_ends_its_run_on_the_idle_tail() {
    let world = wake(false);
    let (run, replayed) = run_and_replay(&world, false, ClockOp::GreaterOrEqual, ms(2), None);
    assert_eq!(
        (run.steps.len(), &run.end, &run.window_end),
        (1, &SampleEnd::DenseIdleTail, &None)
    );
    assert!(reproduced(&replayed, &SampleEnd::DenseIdleTail));
    let (_, rewritten) = run_and_replay(
        &world,
        false,
        ClockOp::GreaterOrEqual,
        ms(2),
        Some(SampleEnd::Complete),
    );
    assert!(matches!(
        rewritten,
        TimedReplay::Disagrees(SampledDisagreement::End)
    ));
}

/// FSpec FR-410 `complete` (T7): `x >= 2 ms and phase = 0` is false at 0
/// (`x = 0`) and at 1 ms (`phase = 1`), and on the idle tail its data part
/// `phase = 0` is false, so no delay starts it: the quiescent run ends
/// `complete` in the sampler and the record checker, and a record of it
/// that says `idle-tail` disagrees at its end.
#[trace("TC-709")]
#[test]
fn a_window_no_stutter_can_start_ends_its_run_complete() {
    let world = wake(false);
    let (run, replayed) = run_and_replay(&world, true, ClockOp::GreaterOrEqual, ms(2), None);
    assert_eq!(
        (run.steps.len(), &run.end, &run.window_end),
        (1, &SampleEnd::Complete, &None)
    );
    assert!(reproduced(&replayed, &SampleEnd::Complete));
    let (_, rewritten) = run_and_replay(
        &world,
        true,
        ClockOp::GreaterOrEqual,
        ms(2),
        Some(SampleEnd::DenseIdleTail),
    );
    assert!(matches!(
        rewritten,
        TimedReplay::Disagrees(SampledDisagreement::End)
    ));
}

/// `x >= 1 ms` holds at the sampled position stamped exactly 1 ms, so the
/// window starts there, ends at 3 ms and is open on the idle tail; `x > 1 ms`
/// is false there and starts no sampled window, but can at any stutter.
#[trace("TC-709")]
#[test]
fn a_clock_start_at_its_bound_starts_on_the_sampled_position() {
    let world = wake(false);
    let (run, replayed) = run_and_replay(&world, false, ClockOp::GreaterOrEqual, ms(1), None);
    assert_eq!(
        (&run.end, &run.window_end),
        (&SampleEnd::DenseIdleTail, &Some(ms(3)))
    );
    assert!(reproduced(&replayed, &SampleEnd::DenseIdleTail));
    let (strict, replayed) = run_and_replay(&world, false, ClockOp::Greater, ms(1), None);
    assert_eq!(
        (&strict.end, &strict.window_end),
        (&SampleEnd::DenseIdleTail, &None)
    );
    assert!(reproduced(&replayed, &SampleEnd::DenseIdleTail));
}

/// An idle tail at stamp 0: with `go` never enabled the initial state is
/// quiescent with `x = 0`. `x >= 2 ms` can start the window after 2 ms, so
/// the run of no step ends `idle-tail`; `x < 0 ms` fails at 0 and after
/// every delay, so it ends `complete`.
#[trace("TC-709")]
#[test]
fn an_idle_tail_at_the_first_position_ends_by_the_same_rule() {
    let world = wake(true);
    let (run, replayed) = run_and_replay(&world, false, ClockOp::GreaterOrEqual, ms(2), None);
    assert_eq!(
        (run.steps.len(), &run.end, &run.window_end),
        (0, &SampleEnd::DenseIdleTail, &None)
    );
    assert!(reproduced(&replayed, &SampleEnd::DenseIdleTail));
    let (never, replayed) = run_and_replay(&world, false, ClockOp::Less, ms(0), None);
    assert_eq!(
        (&never.end, &never.window_end),
        (&SampleEnd::Complete, &None)
    );
    assert!(reproduced(&replayed, &SampleEnd::Complete));
}
