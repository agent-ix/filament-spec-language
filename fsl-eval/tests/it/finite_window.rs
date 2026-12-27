// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-501 (TC-1295): a temporal clause under the timestamped-event
//! finite-window profile evaluated over a timestamped trace.
//!
//! Each clause is real source taken through S1, S2, the assembler and the
//! `TemporalTrace` family's check. The `holds` conditions are not checked at
//! S3, so the letter reads each atom by name (`holds(p)`) from the
//! valuations the test authors per position; the expected values come from
//! the authored stamps and from FSpec's vectors, never from the evaluator.

use std::collections::HashMap;

use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;

use filament_exact::{CancelCause, Undefined};
use fsl_eval::automaton::{Read, Stamp, WindowClaim};
use fsl_eval::temporal::{
    evaluate, evaluate_finite_window, Assessment, AtomReading, Basis, CaptureReading, ClockCover,
    Containment, IndeterminateReason, LetterStop, LowerBoundary, OrderKey, StampInterval,
    TemporalLetters, TemporalOutcome, TemporalPosition, TemporalRefusal, TemporalTrace,
    TimestampedObservation, TimestampedTrace, UndefinedCause, Valuation, Watermark, WindowClock,
    WindowProgress, WindowVerdict,
};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::progress::{ProgressClosure, ProgressCompleteness};
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

use crate::temporal_trace::{fixture, Fixture, EVENT, INFINITE};

const FINITE_WINDOW: &str = "filament.temporal.timestamped-event.finite-window/v1";

/// One finite observation request owns comparison across a fixture's results.
fn comparison_owner() -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 100_000,
    })
}

/// Compare every native verdict field while charging retained semantic causes
/// to the caller's separate observation owner.
fn assert_window_verdict(
    actual: &WindowVerdict,
    expected: &WindowVerdict,
    oracle: &mut OutputAdmission,
) {
    match (actual, expected) {
        (WindowVerdict::Holds, WindowVerdict::Holds)
        | (WindowVerdict::Inactive, WindowVerdict::Inactive)
        | (WindowVerdict::ActivationUnknown, WindowVerdict::ActivationUnknown) => {}
        (WindowVerdict::Violated { at: actual }, WindowVerdict::Violated { at: expected })
        | (
            WindowVerdict::PendingNextEvent { at: actual },
            WindowVerdict::PendingNextEvent { at: expected },
        )
        | (
            WindowVerdict::ActivationIncomplete { at: actual },
            WindowVerdict::ActivationIncomplete { at: expected },
        ) => assert_eq!(actual, expected),
        (
            WindowVerdict::Pending {
                at: actual,
                deadline: actual_deadline,
            },
            WindowVerdict::Pending {
                at: expected,
                deadline: expected_deadline,
            },
        ) => {
            assert_eq!(actual, expected);
            assert_eq!(actual_deadline, expected_deadline);
        }
        (
            WindowVerdict::Indeterminate {
                at: actual,
                reason: actual_reason,
            },
            WindowVerdict::Indeterminate {
                at: expected,
                reason: expected_reason,
            },
        ) => {
            assert_eq!(actual, expected);
            assert_eq!(actual_reason, expected_reason);
        }
        (WindowVerdict::Undefined(actual), WindowVerdict::Undefined(expected)) => {
            assert_eq!(actual, expected)
        }
        (WindowVerdict::Incomplete(actual), WindowVerdict::Incomplete(expected)) => {
            assert_eq!(actual, expected)
        }
        (
            WindowVerdict::WindowLimitReached(actual),
            WindowVerdict::WindowLimitReached(expected),
        ) => assert_eq!(actual, expected),
        (WindowVerdict::FamilyIncomplete(actual), WindowVerdict::FamilyIncomplete(expected)) => {
            assert!(
                fsl_foundation::runtime_value_path::semantic_incomplete_equal(
                    actual,
                    expected,
                    crate::shared_bounds(),
                    &crate::support::route::builder(1 << 24),
                    oracle,
                )
                .expect("the declared observation owner admits exact typed cause comparison")
            );
        }
        other => panic!("different native window verdicts: {other:?}"),
    }
}

fn clause(activation: &str, body: &str) -> Fixture {
    fixture(FINITE_WINDOW, "c: Counter", activation, body)
}

fn origin(body: &str) -> Fixture {
    clause("on origin", body)
}

/// IR-1783 X7: the source-free window automaton consumes the same admitted
/// timestamped prefix as TemporalTrace. Completeness through the deadline
/// closes the automaton without adding a synthetic event position.
#[trace("FR-501-AC-5", "FR-501-AC-6", "FR-501-AC-7")]
#[test]
fn a_finite_window_claim_closes_only_after_complete_watermark_progress() {
    let fixture = origin("eventually[0 ms, 1 ms] holds(p)");
    let make_claim = || {
        WindowClaim::new(
            fixture.clause.formula(),
            1,
            None,
            4096,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("the finite-window formula has a window automaton")
    };
    let read = |holds: bool| {
        let value = if holds {
            AtomReading::True
        } else {
            AtomReading::False
        };
        move |_: usize, _: FormulaNodeId| Ok::<_, core::convert::Infallible>(value.clone())
    };
    let initial = |claim: &mut WindowClaim, holds: bool| {
        let mut atoms = read(holds);
        match claim.initial(&mut atoms, crate::shared_bounds(), &crate::builder()) {
            Read::State(state) => state,
            Read::Fault(fault) => panic!("initial window fault: {fault:?}"),
            Read::Atom(_) | Read::Stopped(_) | Read::AutomatonStates => {
                panic!("initial window read did not settle")
            }
        }
    };
    let close = |claim: &mut WindowClaim, state: usize, watermark: u64| match claim.close_at(
        state,
        &filament_exact::Rational::from_integer(filament_exact::Integer::from(watermark)),
        crate::shared_bounds(),
        &crate::builder(),
    ) {
        Read::State(state) => state,
        Read::Fault(fault) => panic!("watermark closure fault: {fault:?}"),
        Read::Atom(_) | Read::Stopped(_) | Read::AutomatonStates => {
            panic!("watermark closure did not settle")
        }
    };
    let status = |claim: &WindowClaim, state| claim.value(state, 0).expect("one instance");

    let open = request(vec![p(0, "F")], 0, None);
    assert!(matches!(
        verdict(&fixture, &open),
        WindowVerdict::Pending { .. }
    ));
    let mut open_claim = make_claim();
    let open_state = initial(&mut open_claim, false);
    assert_eq!(
        status(&open_claim, open_state),
        fsl_eval::automaton::WindowValue::Unknown
    );

    let watermark_only = request(vec![p(0, "F")], 1, None);
    assert!(matches!(
        verdict(&fixture, &watermark_only),
        WindowVerdict::Pending { .. }
    ));
    let mut incomplete_claim = make_claim();
    let incomplete_state = initial(&mut incomplete_claim, false);
    assert_eq!(
        status(&incomplete_claim, incomplete_state),
        fsl_eval::automaton::WindowValue::Unknown
    );

    let complete = request(vec![p(0, "F")], 1, Some(1));
    assert!(matches!(verdict(&fixture, &complete), WindowVerdict::Violated { at } if at == at(0)));
    let mut complete_claim = make_claim();
    let complete_state = initial(&mut complete_claim, false);
    let closed = close(&mut complete_claim, complete_state, 1);
    assert_eq!(
        status(&complete_claim, closed),
        fsl_eval::automaton::WindowValue::False
    );
}

/// A valuation spelled as the vectors do: `T`, `F`, `absent`.
fn valuation(word: &str) -> Valuation {
    match word {
        "T" => Valuation::True,
        "F" => Valuation::False,
        "absent" => Valuation::Missing,
        other => panic!("unknown valuation {other}"),
    }
}

/// One supplied position: stamp, the valuation of each named atom, and an
/// order key.
#[derive(Clone)]
struct Row {
    stamp: u64,
    atoms: Vec<(&'static str, &'static str)>,
    key: Option<(&'static str, i64)>,
}

fn p(stamp: u64, value: &'static str) -> Row {
    Row {
        stamp,
        atoms: vec![("p", value)],
        key: None,
    }
}

/// A request: the rows as supplied, and the progress.
#[derive(Clone)]
struct Request {
    rows: Vec<Row>,
    watermark: Watermark,
    complete: ProgressCompleteness,
    scope: ProgressClosure,
    execution: ProgressClosure,
    lower: LowerBoundary,
    cover: ClockCover,
    unit: &'static str,
    /// Each row's own interval stamp, in row order; empty when none has one.
    intervals: Vec<Option<StampInterval>>,
}

fn request(rows: Vec<Row>, watermark: u64, complete: Option<u64>) -> Request {
    Request {
        rows,
        watermark: Watermark::Inclusive(watermark),
        complete: complete.map_or(ProgressCompleteness::Incomplete, |through| {
            ProgressCompleteness::Complete { through }
        }),
        scope: ProgressClosure::Closed,
        execution: ProgressClosure::Closed,
        lower: LowerBoundary::AuthoritativeOrigin,
        cover: ClockCover::Exact,
        unit: "ms",
        intervals: Vec::new(),
    }
}

impl Request {
    fn open(mut self) -> Self {
        self.scope = ProgressClosure::Open;
        self
    }

    fn cutoff(mut self) -> Self {
        self.lower = LowerBoundary::HistoryCutoff;
        self
    }

    fn counter(mut self, uncertainty: u64) -> Self {
        self.cover = ClockCover::Counter { uncertainty };
        self
    }

    fn bounded(mut self, uncertainty: u64) -> Self {
        self.cover = ClockCover::Bounded { uncertainty };
        self
    }

    fn admit(&self, fixture: &Fixture) -> Result<TimestampedTrace, TemporalRefusal> {
        let progress = WindowProgress {
            watermark: self.watermark,
            completeness: self.complete,
            scope: self.scope,
            execution: self.execution,
            lower_boundary: self.lower,
        };
        let clock = WindowClock {
            name: "clock".to_owned(),
            profile: "profile".to_owned(),
            unit: self.unit.to_owned(),
            cover: self.cover,
        };
        let observation = |row: &Row| TimestampedObservation {
            stamp: row.stamp,
            order_key: row.key.map(|(authority, key)| OrderKey {
                authority: authority.to_owned(),
                key,
            }),
            observation: format!("{:?}", row.atoms),
        };
        if !self.intervals.is_empty() {
            return TimestampedTrace::admit_uncertain(
                fixture.clause.name(),
                clock,
                self.rows
                    .iter()
                    .map(observation)
                    .zip(self.intervals.iter().copied())
                    .collect(),
                progress,
            );
        }
        TimestampedTrace::admit(
            fixture.clause.name(),
            clock,
            self.rows.iter().map(observation).collect(),
            progress,
        )
    }
}

/// The letter: reads `holds(<name>)` by name from the valuations of the
/// supplied position that the admitted position names.
struct Letters<'a> {
    fixture: &'a Fixture,
    by_admitted: Vec<HashMap<&'static str, &'static str>>,
    /// What the `when` guard reads at every position; `None` for a clause
    /// without one.
    guard: Option<bool>,
    /// The position whose first reading cancels the handle, when one is.
    cancel_at: Option<(TemporalPosition, filament_exact::Cancel)>,
}

impl<'a> Letters<'a> {
    fn new(fixture: &'a Fixture, request: &Request, trace: &TimestampedTrace) -> Self {
        let by_admitted = (0..trace.len())
            .map(|position| {
                let supplied = trace
                    .supplied_index(TemporalPosition::new(position as u64))
                    .expect("a supplied index");
                request.rows[supplied].atoms.iter().copied().collect()
            })
            .collect();
        Self {
            fixture,
            by_admitted,
            guard: None,
            cancel_at: None,
        }
    }

    /// The same letter whose reading at `position` passes `cancel`'s
    /// deadline.
    fn cancelling_at(mut self, position: TemporalPosition, cancel: filament_exact::Cancel) -> Self {
        self.cancel_at = Some((position, cancel));
        self
    }

    /// The same letter with its `when` guard reading `reading` everywhere.
    fn guarded(mut self, reading: bool) -> Self {
        self.guard = Some(reading);
        self
    }

    fn name(&self, atom: FormulaNodeId) -> &str {
        let Some(FormulaNode::Holds) = self
            .fixture
            .source_clause
            .formula()
            .nodes()
            .get(atom.index())
        else {
            panic!("the letter reads only holds atoms");
        };
        let span = self
            .fixture
            .facts
            .atom_span(atom.index())
            .expect("a holds atom has its source span");
        self.fixture.text[span.start..span.end]
            .strip_prefix("holds(")
            .and_then(|rest| rest.strip_suffix(')'))
            .expect("a holds atom")
    }
}

impl TemporalLetters for Letters<'_> {
    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        false
    }

    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        match self.valuation(atom, position, _meter)? {
            Valuation::True => Ok(AtomReading::True),
            Valuation::False => Ok(AtomReading::False),
            other => panic!("the control reads definite valuations, not {other:?}"),
        }
    }

    fn valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Valuation, LetterStop> {
        if let Some((at, cancel)) = &self.cancel_at {
            if *at == position {
                cancel.cancel(CancelCause::Deadline);
                ctx.poll()?;
            }
        }
        let name = self.name(atom).to_owned();
        let word = self
            .by_admitted
            .get(position.index() as usize)
            .and_then(|atoms| atoms.get(name.as_str()))
            .copied()
            .unwrap_or("absent");
        Ok(valuation(word))
    }

    fn atom_class(&self, atom: FormulaNodeId) -> usize {
        let name = self.name(atom);
        let nodes = self.fixture.source_clause.formula().nodes();
        (0..nodes.len())
            .find(|index| {
                self.fixture
                    .clause
                    .formula()
                    .node_id(*index)
                    .is_some_and(|id| {
                        matches!(nodes.get(*index), Some(FormulaNode::Holds))
                            && self.name(id) == name
                    })
            })
            .unwrap_or(atom.index())
    }

    fn activation(
        &mut self,
        _position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        match self.guard {
            Some(true) => Ok(AtomReading::True),
            Some(false) => Ok(AtomReading::False),
            None => panic!("these clauses have no `when` condition"),
        }
    }
}

/// The report under a context over `bounds`, or over the shared bounds that
/// nothing cancels when none are given.
fn run_with(
    fixture: &Fixture,
    request: &Request,
    bounds: Option<&filament_exact::Bounds>,
) -> Result<fsl_eval::temporal::WindowEvaluation, TemporalRefusal> {
    let trace = request.admit(fixture).expect("the trace admits");
    let mut letters = Letters::new(fixture, request, &trace);
    run_over(fixture, &trace, &mut letters, bounds)
}

/// [`run_with`] over an admitted `trace` read through `letters`.
fn run_over(
    fixture: &Fixture,
    trace: &TimestampedTrace,
    letters: &mut Letters<'_>,
    bounds: Option<&filament_exact::Bounds>,
) -> Result<fsl_eval::temporal::WindowEvaluation, TemporalRefusal> {
    let mut ctx = match bounds {
        Some(bounds) => crate::support::route::root(bounds),
        None => crate::ctx(),
    };
    evaluate_finite_window(
        &fsl_eval::temporal::evidence::ClauseFacts::of_checked(
            &fixture.clause,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("admitted"),
        trace,
        letters,
        &mut ctx,
    )
}

fn verdict(fixture: &Fixture, request: &Request) -> WindowVerdict {
    run_with(fixture, request, None)
        .expect("the trace is readable")
        .verdict
}

fn at(index: u64) -> TemporalPosition {
    TemporalPosition::new(index)
}

fn violated(index: u64) -> WindowVerdict {
    WindowVerdict::Violated { at: at(index) }
}

struct GuardProvenanceLetters<'a> {
    fixture: &'a Fixture,
    values: [i64; 3],
    refused_at: u64,
    refuse_capture: bool,
}

impl GuardProvenanceLetters<'_> {
    fn reading(&self, atom: FormulaNodeId, position: TemporalPosition) -> AtomReading {
        let Some(FormulaNode::Holds) = self
            .fixture
            .source_clause
            .formula()
            .nodes()
            .get(atom.index())
        else {
            panic!("the letter reads only holds atoms");
        };
        let span = self
            .fixture
            .facts
            .atom_span(atom.index())
            .expect("a holds atom has its source span");
        let text = &self.fixture.text[span.start..span.end];
        let value = self.values[position.index() as usize];
        if text.starts_with("holds(3 mod (2 - c.level)") && value == 2 {
            return AtomReading::Undefined(UndefinedCause::Kernel(Undefined::DivisionByZero));
        }
        AtomReading::True
    }
}

impl TemporalLetters for GuardProvenanceLetters<'_> {
    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        false
    }

    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        Ok(self.reading(atom, position))
    }

    fn valuation(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Valuation, LetterStop> {
        Ok(match self.reading(atom, position) {
            AtomReading::True => Valuation::True,
            AtomReading::False => Valuation::False,
            AtomReading::Undefined(cause) => Valuation::Undefined(cause),
        })
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        if position.index() == self.refused_at {
            Err(LetterStop::Refused)
        } else {
            Ok(AtomReading::True)
        }
    }

    fn captures(
        &mut self,
        position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<CaptureReading, LetterStop> {
        if self.refuse_capture && position.index() == self.refused_at {
            Err(LetterStop::Refused)
        } else {
            Ok(CaptureReading::Fixed)
        }
    }
}

/// FR-327-AC-6: an undefined atom retained at the refused position outside
/// an earlier activation's closure does not outrank its later guard refusal.
#[trace("TC-1295", "FR-327-AC-6")]
#[test]
fn a_same_position_guard_refusal_wins_over_an_unreached_lower_class_undefined() {
    let source = fixture(
        EVENT,
        "c: Counter",
        "on each (q: Counter) when (q.level >= 0)",
        "holds(3 mod (2 - c.level) >= 0) and eventually[0,2] holds(c.level >= 0)",
    );

    for (values, stamps, refused_at) in [
        ([0, 0, 2], [0, 1, 2], 2),
        ([0, 2, 0], [0, 1, 2], 1),
        ([0, 2, 1], [0, 1, 2], 1),
        ([0, 2, 2], [0, 1, 2], 1),
    ] {
        let mut event_letters = GuardProvenanceLetters {
            fixture: &source,
            values,
            refused_at,
            refuse_capture: false,
        };
        let mut event_meter = crate::ctx();
        let event_result = evaluate(
            &source.clause,
            TemporalTrace::Finite { len: 3 },
            &mut event_letters,
            &mut event_meter,
        );

        let request = request(
            stamps
                .iter()
                .zip(values)
                .map(|(stamp, value)| Row {
                    stamp: *stamp,
                    atoms: vec![("p", if value >= 0 { "T" } else { "F" })],
                    key: None,
                })
                .collect(),
            2,
            Some(2),
        );
        let trace = request
            .admit(&source)
            .expect("the timestamped trace admits");
        let mut window_letters = GuardProvenanceLetters {
            fixture: &source,
            values,
            refused_at,
            refuse_capture: false,
        };
        let mut window_meter = crate::ctx();
        let window_result = evaluate_finite_window(
            &fsl_eval::temporal::evidence::ClauseFacts::of_checked(
                &source.clause,
                crate::shared_bounds(),
                &crate::builder(),
            )
            .expect("admitted"),
            &trace,
            &mut window_letters,
            &mut window_meter,
        );
        assert!(
            matches!(&event_result, Err(TemporalRefusal::ConditionRefused { at: actual }) if *actual == at(refused_at)),
            "values {values:?}: {event_result:?}"
        );
        assert!(
            matches!(&window_result, Err(TemporalRefusal::ConditionRefused { at: actual }) if *actual == at(refused_at)),
            "values {values:?}: {window_result:?}"
        );
    }
}

/// FR-327-AC-6: capture refusal has the same precedence as guard refusal.
#[trace("TC-1295", "FR-327-AC-6")]
#[test]
fn a_same_position_capture_refusal_wins_over_an_unreached_lower_class_undefined() {
    let source = fixture(
        EVENT,
        "c: Counter",
        "on each (q: Counter)",
        "capture snapshot: Int[0,9] = c.level; holds(3 mod (2 - c.level) >= 0) and eventually[0,2] holds(c.level >= 0)",
    );
    let values = [0, 0, 2];
    let refused_at = 2;
    let mut event_letters = GuardProvenanceLetters {
        fixture: &source,
        values,
        refused_at,
        refuse_capture: true,
    };
    let mut event_meter = crate::ctx();
    let event_result = evaluate(
        &source.clause,
        TemporalTrace::Finite { len: 3 },
        &mut event_letters,
        &mut event_meter,
    );

    let request = request(rows(&[0, 1, 2], &["T", "T", "T"]), 2, Some(2));
    let trace = request
        .admit(&source)
        .expect("the timestamped trace admits");
    let mut window_letters = GuardProvenanceLetters {
        fixture: &source,
        values,
        refused_at,
        refuse_capture: true,
    };
    let mut window_meter = crate::ctx();
    let window_result = evaluate_finite_window(
        &fsl_eval::temporal::evidence::ClauseFacts::of_checked(
            &source.clause,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("admitted"),
        &trace,
        &mut window_letters,
        &mut window_meter,
    );
    assert!(
        matches!(&event_result,
        Err(TemporalRefusal::ConditionRefused { at: actual }) if *actual == at(refused_at)),
        "{event_result:?}"
    );
    assert!(
        matches!(&window_result,
        Err(TemporalRefusal::ConditionRefused { at: actual }) if *actual == at(refused_at)),
        "{window_result:?}"
    );
}

fn indeterminate(index: u64, reason: IndeterminateReason) -> WindowVerdict {
    WindowVerdict::Indeterminate {
        at: at(index),
        reason,
    }
}

fn rows(stamps: &[u64], values: &[&'static str]) -> Vec<Row> {
    stamps.iter().zip(values).map(|(s, v)| p(*s, v)).collect()
}

fn atom_id(fixture: &Fixture) -> FormulaNodeId {
    let index = fixture
        .source_clause
        .formula()
        .nodes()
        .iter()
        .position(|node| matches!(node, FormulaNode::Holds))
        .expect("an atom");
    fixture.clause.formula().node_id(index).expect("a node id")
}

/// FR-501-AC-1 (TC-1295 rows 1 to 3): only positions whose stamp distance
/// lies in the closed interval take part; a position stamped at the bound
/// does, one past it does not.
#[trace("TC-1295", "FR-501-AC-1", "FR-043-AC-4")]
#[test]
fn the_interval_selects_positions_by_stamp_distance() {
    let stamps = [0, 2, 5];
    let always = origin("always[0,5] holds(p)");
    {
        let actual = &(verdict(
            &always,
            &request(rows(&stamps, &["T", "F", "T"]), 5, Some(5)),
        ));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    assert!(matches!(
        &(verdict(
            &always,
            &request(rows(&stamps, &["T", "T", "T"]), 5, Some(5))
        )),
        WindowVerdict::Holds
    ));
    let short = origin("eventually[0,1] holds(p)");
    {
        let actual = &(verdict(
            &short,
            &request(rows(&stamps, &["F", "T", "F"]), 5, Some(5)),
        ));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    let wide = origin("eventually[0,2] holds(p)");
    assert!(matches!(
        &(verdict(&wide, &request(rows(&stamps, &["F", "T", "F"]), 5, Some(5)))),
        WindowVerdict::Holds
    ));
    // A position stamped 6 is outside [0, 5]; one stamped 5 is inside.
    let beyond = request(rows(&[0, 2, 5, 6], &["T", "T", "T", "F"]), 6, Some(6));
    assert!(matches!(&(verdict(&always, &beyond)), WindowVerdict::Holds));
}

/// FR-501-AC-2 (rows 4 and 5): no synthetic false atom after closure, where
/// event-position false extension gives false; empty windows of an
/// established activation settle.
#[trace("TC-1295", "FR-501-AC-2", "FR-043-AC-2")]
#[test]
fn an_established_window_adds_no_synthetic_atom() {
    let single = origin("always[0,1] holds(p)");
    assert!(matches!(
        &(verdict(&single, &request(vec![p(0, "T")], 1, Some(1)))),
        WindowVerdict::Holds
    ));
    // The control: event-position false extension reads the missing second
    // position as false.
    let control = fixture(EVENT, "c: Counter", "on origin", "always[0,1] holds(p)");
    let request_control = request(vec![p(0, "T")], 1, Some(1));
    let trace = request_control.admit(&control).expect("admits");
    let mut letters = Letters::new(&control, &request_control, &trace);
    let mut meter = crate::ctx();
    let outcome = evaluate(
        &control.clause,
        TemporalTrace::Finite { len: 1 },
        &mut letters,
        &mut meter,
    )
    .expect("readable");
    {
        let actual = &(outcome);
        let expected = TemporalOutcome::Violated { at: at(0) };
        let (TemporalOutcome::Violated { at: actual }, TemporalOutcome::Violated { at: expected }) =
            (actual, &expected)
        else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(actual, expected);
    };
    let later = request(vec![p(0, "T")], 3, Some(3));
    {
        let actual = &(verdict(&origin("eventually[2,3] holds(p)"), &later));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    assert!(matches!(
        &(verdict(&origin("always[2,3] holds(p)"), &later)),
        WindowVerdict::Holds
    ));
}

/// FR-501-AC-3 (rows 6 and 7): pending until progress closes the window;
/// the same positions with later progress settle; a decisive witness or
/// counterexample settles an open window.
#[trace("TC-1295", "FR-501-AC-3", "FR-043-AC-11")]
#[test]
fn an_open_window_is_pending_until_progress_or_a_decisive_event() {
    let eventually = origin("eventually[0,5] holds(p)");
    let two = rows(&[0, 1], &["F", "F"]);
    {
        let actual = &(verdict(&eventually, &request(two.clone(), 1, Some(1)).open()));
        let WindowVerdict::Pending {
            at: actual_at,
            deadline,
        } = actual
        else {
            panic!("expected pending, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(*deadline, 5);
    };
    {
        let actual = &(verdict(&eventually, &request(two, 5, Some(5)).open()));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    assert!(matches!(
        &(verdict(
            &eventually,
            &request(rows(&[0, 1], &["F", "T"]), 1, Some(1)).open()
        )),
        WindowVerdict::Holds
    ));
    {
        let actual = &(verdict(
            &origin("always[0,5] holds(p)"),
            &request(rows(&[0, 1], &["T", "F"]), 1, Some(1)).open(),
        ));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
}

/// FR-501-AC-4 (rows 8 to 11): a missing or conflicting valuation is never
/// read as false.
#[trace("TC-1295", "FR-501-AC-4", "FR-043-AC-7")]
#[trace("TC-1295", "FR-501-AC-23")]
#[test]
fn missing_and_conflicting_valuations_are_never_false() {
    let mut oracle = comparison_owner();

    let eventually = origin("eventually[0,5] holds(p)");
    let atom = atom_id(&eventually);
    let stamps = [0, 2, 5];
    {
        let actual = &(verdict(
            &eventually,
            &request(rows(&stamps, &["F", "absent", "F"]), 5, Some(5)),
        ));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(
            reason,
            &(IndeterminateReason::MissingValuation {
                position: at(1),
                atom
            })
        );
    };
    assert!(matches!(
        &(verdict(
            &eventually,
            &request(rows(&stamps, &["F", "absent", "T"]), 5, Some(5))
        )),
        WindowVerdict::Holds
    ));
    // Two observations of stamp 2 that read differently: a conflict at the
    // lowest canonical position of the stamp, in either listing order.
    let conflicting = rows(&[0, 2, 2, 5], &["F", "T", "F", "F"]);
    let conflict = indeterminate(
        0,
        IndeterminateReason::ConflictingValuation {
            position: at(1),
            atom,
        },
    );
    assert_window_verdict(
        &(verdict(&eventually, &request(conflicting.clone(), 5, Some(5)))),
        &(conflict),
        &mut oracle,
    );
    let mut reversed = conflicting;
    reversed.reverse();
    assert_window_verdict(
        &(verdict(&eventually, &request(reversed, 5, Some(5)))),
        &(conflict),
        &mut oracle,
    );
    // FR-501-AC-23: equal readings at one stamp are not a conflict.
    assert!(matches!(
        &(verdict(
            &eventually,
            &request(rows(&[0, 2, 2, 5], &["F", "T", "T", "F"]), 5, Some(5))
        )),
        WindowVerdict::Holds
    ));
    {
        let actual = &(verdict(
            &eventually,
            &request(rows(&stamps, &["F", "absent", "F"]), 3, Some(3)),
        ));
        let WindowVerdict::Pending {
            at: actual_at,
            deadline,
        } = actual
        else {
            panic!("expected pending, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(*deadline, 5);
    };
}

/// FR-501-AC-5 (rows 12 and 13): an incomplete input never admits the
/// empty-window truth.
#[trace("TC-1295", "FR-501-AC-5", "FR-043-AC-8")]
#[test]
fn an_incomplete_input_is_indeterminate_never_closed() {
    let always = origin("always[0,5] holds(p)");
    let incomplete = IndeterminateReason::IncompleteInput;
    {
        let actual = &(verdict(&always, &request(vec![p(0, "T")], 5, None)));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(incomplete.clone()));
    };
    assert!(matches!(
        &(verdict(&always, &request(vec![p(0, "T")], 5, Some(5)))),
        WindowVerdict::Holds
    ));
    let empty = origin("eventually[2,3] holds(p)");
    {
        let actual = &(verdict(&empty, &request(vec![p(0, "T")], 3, None)));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(incomplete.clone()));
    };
    {
        let actual = &(verdict(&empty, &request(vec![p(0, "T")], 3, Some(2))));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(incomplete));
    };
}

/// FR-501-AC-6 (rows 14 to 16): the inclusive deadline participates, silence
/// settles a window, and a half-open watermark without a mapping is the
/// inclusive watermark one below its end.
#[trace("TC-1295", "FR-501-AC-6")]
#[test]
fn the_inclusive_deadline_participates_and_silence_settles() {
    let clause = origin("eventually[0,3] holds(q)");
    let q = |stamp, value| Row {
        stamp,
        atoms: vec![("q", value)],
        key: None,
    };
    assert!(matches!(
        &(verdict(&clause, &request(vec![q(0, "F"), q(3, "T")], 3, Some(3)))),
        WindowVerdict::Holds
    ));
    {
        let actual = &(verdict(&clause, &request(vec![q(0, "F"), q(4, "T")], 4, Some(4))));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    let silent = origin("eventually[0,3] holds(p)");
    {
        let actual = &(verdict(&silent, &request(vec![p(0, "F")], 3, Some(3))));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    let mut half_open = request(vec![p(0, "F")], 3, Some(3));
    half_open.watermark = Watermark::HalfOpen { end: 3 };
    {
        let actual = &(verdict(&silent, &half_open));
        let WindowVerdict::Pending {
            at: actual_at,
            deadline,
        } = actual
        else {
            panic!("expected pending, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(*deadline, 3);
    };
    let report = run_with(&silent, &half_open, None).expect("readable");
    assert_eq!(report.premises.watermark, 2);
}

/// FR-501-AC-7 (rows 17 and 18): equal stamps need comparable order keys at
/// an order-sensitive operator, refused at the later position.
#[trace("TC-1295", "FR-501-AC-7", "FR-043-AC-5")]
#[test]
fn equal_stamps_need_comparable_order_keys() {
    let mut oracle = comparison_owner();

    let plain = request(
        vec![
            Row {
                stamp: 0,
                atoms: vec![("p", "T"), ("q", "F")],
                key: None,
            },
            Row {
                stamp: 1,
                atoms: vec![("p", "T"), ("q", "F")],
                key: None,
            },
            Row {
                stamp: 1,
                atoms: vec![("p", "T"), ("q", "F")],
                key: None,
            },
        ],
        1,
        Some(1),
    );
    let refused = |body: &str, activation: &str| {
        let fixture = clause(activation, body);
        run_with(&fixture, &plain, None)
    };
    for (body, activation) in [
        ("holds(p) until[0,1] holds(q)", "on origin"),
        ("holds(p) release[0,1] holds(q)", "on origin"),
        ("holds(p) since[0,1] holds(q)", "on each (q: Counter)"),
        ("holds(p) triggered[0,1] holds(q)", "on each (q: Counter)"),
    ] {
        assert!(
            matches!(&(refused(body, activation).err()), Some(TemporalRefusal::UnorderedTie { position }) if *position == at(2))
        );
    }
    assert!(refused("eventually[0,1] holds(p)", "on origin").is_ok());
    // Keys from one authority order the run, whatever the supply order.
    let keyed_rows = |first: i64, second: i64, second_authority: &'static str| {
        let atoms = vec![("p", "T"), ("q", "F")];
        let row = |stamp, key| Row {
            stamp,
            atoms: atoms.clone(),
            key,
        };
        request(
            vec![
                row(0, None),
                row(1, Some(("A", first))),
                row(1, Some((second_authority, second))),
            ],
            1,
            Some(1),
        )
    };
    let until = clause("on origin", "holds(p) until[0,1] holds(q)");
    let one_authority = keyed_rows(1, 2, "A");
    let forward = run_with(&until, &one_authority, None).expect("evaluates");
    let swapped = keyed_rows(2, 1, "A");
    let reordered = run_with(&until, &swapped, None).expect("evaluates");
    assert_window_verdict(&(forward.verdict), &(reordered.verdict), &mut oracle);
    assert_eq!(
        swapped.admit(&until).expect("admits").supplied_index(at(1)),
        Some(2),
        "the key order, not the supply order, is the admitted order"
    );
    let two_authorities = keyed_rows(1, 2, "B");
    assert!(matches!(&(run_with(&until, &two_authorities, None)
            .err()), Some(TemporalRefusal::UnorderedTie { position }) if *position == at(2)));
}

/// FR-501-AC-8 (row 19): a past operator reaching before a history cutoff is
/// indeterminate unless history already decides; an authoritative origin
/// gives a definite verdict.
#[trace("TC-1295", "FR-501-AC-8", "FR-043-AC-9")]
#[test]
fn a_history_cutoff_is_missing_history_unless_decided() {
    let once = clause("on each (q: Counter)", "once[0,4] holds(p)");
    let none = request(rows(&[3, 4], &["F", "F"]), 4, Some(4));
    {
        let actual = &(verdict(&once, &none.clone().cutoff()));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(IndeterminateReason::MissingHistory));
    };
    {
        let actual = &(verdict(&once, &none));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    let witnessed = request(rows(&[3, 4], &["T", "F"]), 4, Some(4));
    assert!(matches!(
        &(verdict(&once, &witnessed.clone().cutoff())),
        WindowVerdict::Holds
    ));
    assert!(matches!(
        &(verdict(&once, &witnessed)),
        WindowVerdict::Holds
    ));
}

/// A counter-cover trace of AC-9: `req` at tick 0 and `ack` at `ack`, with
/// progress and completeness through `through`.
fn handshake(ack: u64, through: u64, uncertainty: Option<u64>) -> Request {
    let row = |stamp, req, ack| Row {
        stamp,
        atoms: vec![("req", req), ("ack", ack)],
        key: None,
    };
    let base = request(
        vec![row(0, "T", "F"), row(ack, "F", "T")],
        through,
        Some(through),
    );
    match uncertainty {
        Some(u) => base.counter(u),
        None => base,
    }
}

/// FR-501-AC-9 (rows 20 and 21): a counter cover that straddles the bound is
/// indeterminate; the exact cover is not; the comparison functions agree
/// with FSpec's tick-cover vectors.
#[trace("TC-1295", "FR-501-AC-9")]
#[test]
fn a_counter_cover_straddling_the_bound_is_indeterminate() {
    let mut oracle = comparison_owner();

    let clause = origin("holds(req) implies eventually[0,3000] holds(ack)");
    let straddles = IndeterminateReason::StraddlesBound;
    for (ack, counter, exact) in [
        (2998, WindowVerdict::Holds, WindowVerdict::Holds),
        (
            3000,
            indeterminate(0, straddles.clone()),
            WindowVerdict::Holds,
        ),
        (3001, violated(0), violated(0)),
    ] {
        assert_window_verdict(
            &(verdict(&clause, &handshake(ack, 3001, Some(0)))),
            &(counter),
            &mut oracle,
        );
        assert_window_verdict(
            &(verdict(&clause, &handshake(ack, 3001, None))),
            &(exact),
            &mut oracle,
        );
    }
    // TCV-06 to TCV-08 with uncertainty 1.
    for (ack, expected) in [
        (2997, WindowVerdict::Holds),
        (2998, indeterminate(0, straddles.clone())),
        (3003, violated(0)),
    ] {
        assert_window_verdict(
            &(verdict(&clause, &handshake(ack, 3003, Some(1)))),
            &(expected),
            &mut oracle,
        );
    }
}

/// The comparison functions on FSpec's published vectors (TCV-01 to
/// TCV-15), whose expected values are the file's.
#[trace("TC-1295", "FR-501-AC-9")]
#[test]
fn the_comparison_functions_agree_with_the_tick_cover_vectors() {
    let document =
        crate::published_fspec::json("proposals/checked-package-v2/tick-cover-vectors.json");
    let cases = document["cases"].as_array().expect("cases");
    assert_eq!(cases.len(), 15);
    for case in cases {
        let id = case["id"].as_str().expect("id");
        let cover = match case["uncertainty"].as_u64().expect("uncertainty") {
            0 => ClockCover::Counter { uncertainty: 0 },
            uncertainty => ClockCover::Counter { uncertainty },
        };
        match case["kind"].as_str().expect("kind") {
            "within_bound" => {
                let got = cover.within_bound(
                    case["bound"].as_i64().expect("bound"),
                    case["request_tick"].as_u64().expect("request"),
                    case["ack_tick"].as_u64().expect("ack"),
                );
                let want = match case["expected"].as_str().expect("expected") {
                    "true" => Containment::True,
                    "false" => Containment::False,
                    "indeterminate" => Containment::Indeterminate,
                    other => panic!("{id}: {other}"),
                };
                assert_eq!(got, want, "{id}");
            }
            "definitely_before" => {
                let got = cover.definitely_before(
                    case["a_tick"].as_u64().expect("a"),
                    case["b_tick"].as_u64().expect("b"),
                );
                assert_eq!(got, case["expected"].as_bool().expect("expected"), "{id}");
            }
            other => panic!("{id}: {other}"),
        }
    }
}

/// FR-501-AC-10 (row 22): a definitely false activation outranks a later
/// pending one; an unresolved earlier one is returned when none is false.
#[trace("TC-1295", "FR-501-AC-10")]
#[test]
fn a_false_activation_outranks_a_pending_one() {
    let each = clause("on each (q: Counter)", "eventually[0,2] holds(p)");
    {
        let actual = &(verdict(&each, &request(rows(&[0, 10], &["F", "F"]), 10, Some(10))));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    {
        let actual = &(verdict(&each, &request(rows(&[0, 10], &["T", "F"]), 10, Some(10))));
        let WindowVerdict::Pending {
            at: actual_at,
            deadline,
        } = actual
        else {
            panic!("expected pending, got {actual:?}");
        };
        assert_eq!(*actual_at, at(1));
        assert_eq!(*deadline, 12);
    };
}

#[test]
#[trace("FR-501-AC-34")]
fn exact_windows_visit_only_their_indexed_positions() {
    let each = clause("on each (q: Counter)", "always[0,2] holds(p)");
    for count in [8_000, 16_000] {
        let rows = (0..count).map(|stamp| p(stamp, "T")).collect();
        let input = request(rows, count + 1, Some(count + 1));
        let started = std::time::Instant::now();
        let evaluation = run_with(&each, &input, None).expect("point windows evaluate");
        assert!(matches!(evaluation.verdict, WindowVerdict::Holds));
        let scans = 3 * count - 3;
        assert_eq!(evaluation.visits, scans + count + count);
        println!(
            "{count} point observations: {} visits in {:?}",
            evaluation.visits,
            started.elapsed()
        );
    }
}

/// FR-501-AC-12 (row 23, 26): a run whose deadline has passed returns
/// `Incomplete`, the same request completes under a live handle, and equal
/// inputs give equal results.
#[trace("TC-1295", "FR-501-AC-12")]
#[test]
fn a_stopped_visit_returns_incomplete() {
    let mut oracle = comparison_owner();

    let clause = origin("eventually[0,5] holds(p)");
    let request = request(rows(&[0, 2, 5], &["F", "T", "F"]), 5, Some(5));
    let cancelled = crate::support::route::cancelled(CancelCause::Deadline);
    let denied = run_with(&clause, &request, Some(&cancelled));
    match denied.expect("readable").verdict {
        WindowVerdict::Incomplete(incomplete) => {
            assert_eq!(incomplete.cause, StopCause::Deadline);
        }
        other => panic!("expected Incomplete, not {other:?}"),
    }
    let first = run_with(&clause, &request, None).expect("readable");
    let second = run_with(&clause, &request, None).expect("readable");
    assert!(matches!(&first.verdict, WindowVerdict::Holds));
    assert_members(&first, &second, &mut oracle);
}

/// FR-501-AC-12: a sibling activation settled before the deadline passes
/// keeps its verdict.
#[trace("TC-1295", "FR-501-AC-12")]
#[test]
fn a_settled_sibling_keeps_its_verdict_when_a_later_activation_stops() {
    let each = clause("on each (q: Counter)", "eventually[0,0] holds(p)");
    let request = request(rows(&[0, 1], &["F", "T"]), 1, Some(1));
    let full = run_with(&each, &request, None);
    {
        let actual = &(full.expect("readable").verdict);
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    // The deadline passes as the second activation reads its position, after
    // the first activation is settled.
    let cancel = filament_exact::Cancel::new();
    let bounds = filament_exact::Bounds::new(crate::support::route::LIMITS, cancel.clone());
    let trace = request.admit(&each).expect("the trace admits");
    let mut letters = Letters::new(&each, &request, &trace).cancelling_at(at(1), cancel.clone());
    let stopped = run_over(&each, &trace, &mut letters, Some(&bounds));
    assert_eq!(cancel.tripped(), Some(CancelCause::Deadline));
    {
        let actual = &(stopped.expect("readable").verdict);
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    // With no sibling settled, a passed deadline is Incomplete.
    let alone = origin("eventually[0,0] holds(p)");
    let cancelled = crate::support::route::cancelled(CancelCause::Deadline);
    let denied = run_with(
        &alone,
        &self::request(vec![p(0, "T")], 0, Some(0)),
        Some(&cancelled),
    );
    let denied = denied.expect("readable");
    assert!(
        matches!(&denied.verdict, WindowVerdict::Incomplete(record) if record.cause == StopCause::Deadline),
        "{:?}",
        denied.verdict
    );
}

/// FR-501-AC-13 (row 27): the margin 2u holds a counter-cover activation
/// pending until 3002; the exact cover settles at 3000.
#[trace("TC-1295", "FR-501-AC-13")]
#[test]
fn the_counter_margin_delays_establishment() {
    let clause = origin("holds(req) implies eventually[0,3000] holds(ack)");
    let only_req = |watermark: u64, through: u64, u: Option<u64>| {
        let base = request(
            vec![Row {
                stamp: 0,
                atoms: vec![("req", "T"), ("ack", "F")],
                key: None,
            }],
            watermark,
            Some(through),
        );
        u.map_or(base.clone(), |u| base.counter(u))
    };
    {
        let actual = &(verdict(&clause, &only_req(3001, 3002, Some(1))));
        let WindowVerdict::Pending {
            at: actual_at,
            deadline,
        } = actual
        else {
            panic!("expected pending, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(*deadline, 3002);
    };
    {
        let actual = &(verdict(&clause, &only_req(3002, 3002, Some(1))));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    {
        let actual = &(verdict(&clause, &only_req(3000, 3000, None)));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
}

/// FR-501-AC-14 (row 28): basis, verdict and decision support are separate
/// fields.
#[trace("TC-1295", "FR-501-AC-14")]
#[test]
fn the_report_gives_basis_and_decision_support() {
    let always = origin("always[0,5] holds(p)");
    let atom = atom_id(&always);
    let stamps = [0, 2, 5];
    let closed = request(rows(&stamps, &["T", "F", "T"]), 5, Some(5));
    let report = run_with(&always, &closed, None).expect("r");
    {
        let actual = &(report.verdict);
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    assert_eq!(report.basis, Basis::ClosedScope);
    assert_eq!(report.support.len(), 1);
    assert_eq!(
        (report.support[0].position, report.support[0].atom),
        (at(1), atom)
    );
    let open = run_with(&always, &closed.clone().open(), None).expect("r");
    {
        let actual = &(open.verdict);
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    assert_eq!(open.basis, Basis::DecisiveCounterexample);
    assert_eq!(open.support, report.support);
    let eventually = origin("eventually[0,5] holds(p)");
    let witnessed = request(rows(&stamps, &["F", "F", "T"]), 5, Some(5));
    let report = run_with(&eventually, &witnessed, None).expect("r");
    assert!(matches!(&(report.verdict), WindowVerdict::Holds));
    assert_eq!(report.basis, Basis::ClosedScope);
    assert_eq!(report.support.len(), 1);
    assert_eq!(report.support[0].position, at(2));
    let pending_report = run_with(
        &eventually,
        &request(rows(&[0, 1], &["F", "F"]), 1, Some(1)).open(),
        None,
    )
    .expect("r");
    assert_eq!(pending_report.basis, Basis::Unsettled);
    let open_witness = run_with(
        &eventually,
        &request(rows(&[0, 1], &["F", "T"]), 1, Some(1)),
        None,
    )
    .expect("r");
    assert_eq!(open_witness.basis, Basis::DecisiveWitness);
    let unknown = run_with(
        &eventually,
        &request(rows(&stamps, &["F", "absent", "F"]), 5, Some(5)),
        None,
    )
    .expect("r");
    assert_eq!(unknown.basis, Basis::Unavailable);
    // Every valuation of the window would decide it: the missing one either
    // way, and a false one flipped to true.
    let positions: Vec<TemporalPosition> =
        unknown.support.iter().map(|pair| pair.position).collect();
    assert_eq!(positions, vec![at(0), at(1), at(2)]);
}

/// FR-501-AC-15 (row 29): scope, execution, assessment and completeness stay
/// four independent fields.
#[trace("TC-1295", "FR-501-AC-15", "FR-043-AC-10")]
#[test]
fn the_four_dimensions_stay_independent() {
    let mut oracle = comparison_owner();

    let always = origin("always[0,5] holds(p)");
    let base = request(rows(&[0, 2, 5], &["T", "F", "T"]), 5, Some(5));
    let closed = run_with(&always, &base, None).expect("r");
    let open = run_with(&always, &base.clone().open(), None).expect("r");
    assert_window_verdict(&(open.verdict), &(closed.verdict), &mut oracle);
    assert_eq!(open.support, closed.support);
    assert_ne!(open.basis, closed.basis);
    assert_eq!(open.premises.scope, ProgressClosure::Open);
    assert_eq!(
        (open.premises.execution, open.premises.completeness),
        (closed.premises.execution, closed.premises.completeness)
    );
    let mut surrounding = base.clone();
    surrounding.execution = ProgressClosure::Open;
    let moved = run_with(&always, &surrounding, None).expect("r");
    assert_eq!(moved.premises.execution, ProgressClosure::Open);
    assert_eq!(moved.premises.scope, closed.premises.scope);
    {
        assert_window_verdict(&moved.verdict, &closed.verdict, &mut oracle);
        assert_eq!(moved.basis, closed.basis);
        assert_eq!(moved.support, closed.support);
    };
    assert_eq!(closed.premises.assessment, Assessment::Completed);
    let cancelled = crate::support::route::cancelled(CancelCause::Deadline);
    let stopped = run_with(&always, &base, Some(&cancelled)).expect("readable");
    assert!(
        matches!(&stopped.verdict, WindowVerdict::Incomplete(record) if record.cause == StopCause::Deadline),
        "{:?}",
        stopped.verdict
    );
    assert_eq!(stopped.premises.assessment, Assessment::Failed);
    let incomplete = run_with(
        &always,
        &request(rows(&[0, 2, 5], &["T", "T", "T"]), 5, None),
        None,
    )
    .expect("r");
    {
        let actual = &(incomplete.verdict);
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(IndeterminateReason::IncompleteInput));
    };
    assert_eq!(incomplete.premises.scope, ProgressClosure::Closed);
    assert_eq!(incomplete.premises.execution, ProgressClosure::Closed);
}

/// FR-501-AC-16 (row 30): one result identity per input; each input changed
/// alone changes it.
#[trace("TC-1295", "FR-501-AC-16", "FR-043-AC-13")]
#[test]
fn the_result_identity_follows_every_input() {
    let always = origin("always[0,5] holds(p)");
    let base = request(rows(&[0, 2, 5], &["T", "F", "T"]), 5, Some(5));
    let identity = |request: &Request| run_with(&always, request, None).expect("r").identity;
    let original = identity(&base);
    assert_eq!(original, identity(&base));
    let mut changes: Vec<(&str, Request)> = Vec::new();
    let mut unit = base.clone();
    unit.unit = "us";
    changes.push(("unit", unit));
    changes.push(("cover", base.clone().counter(0)));
    let mut stamp = base.clone();
    stamp.rows[1].stamp = 3;
    changes.push(("stamp", stamp));
    let mut value = base.clone();
    value.rows[0].atoms = vec![("p", "F")];
    changes.push(("valuation", value));
    let mut key = base.clone();
    key.rows[2].key = Some(("A", 1));
    changes.push(("order key", key));
    let mut watermark = base.clone();
    watermark.watermark = Watermark::Inclusive(6);
    changes.push(("watermark", watermark));
    let mut through = base.clone();
    through.complete = ProgressCompleteness::Complete { through: 6 };
    changes.push(("through", through));
    changes.push(("lower boundary", base.clone().cutoff()));
    let mut seen = vec![original.clone()];
    for (name, changed) in changes {
        let changed = identity(&changed);
        assert!(
            !seen.contains(&changed),
            "{name} did not change the identity"
        );
        seen.push(changed);
    }
    assert_eq!(original, identity(&base));
}

/// FR-501-AC-17 (row 31): completeness may run ahead of the watermark; an
/// empty or decreasing trace is refused before any position is visited.
#[trace("TC-1295", "FR-501-AC-17")]
#[test]
fn completeness_may_run_ahead_and_a_malformed_trace_is_refused() {
    let eventually = origin("eventually[0,5] holds(p)");
    let falses = rows(&[0, 2, 5], &["F", "F", "F"]);
    {
        let actual = &(verdict(&eventually, &request(falses.clone(), 5, Some(9))));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    {
        let actual = &(verdict(&eventually, &request(falses, 3, Some(9))));
        let WindowVerdict::Pending {
            at: actual_at,
            deadline,
        } = actual
        else {
            panic!("expected pending, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(*deadline, 5);
    };
    let empty = request(Vec::new(), 5, Some(5)).admit(&eventually);
    assert!(matches!(&(empty.err()), Some(TemporalRefusal::EmptyTrace)));
    // A listing whose stamps decrease is not refused: the evaluator reads the
    // observations in canonical order, whatever order they were listed in.
    {
        let actual = &(verdict(
            &eventually,
            &request(rows(&[0, 5, 2], &["F", "F", "F"]), 5, Some(5)),
        ));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
}

/// The row 1 request listed as the stamps `listing` in order, `p` true at
/// stamps 0 and 5 and false at 2.
fn listed(listing: &[u64]) -> Request {
    let value = |stamp: u64| if stamp == 2 { "F" } else { "T" };
    request(
        listing
            .iter()
            .map(|stamp| p(*stamp, value(*stamp)))
            .collect(),
        5,
        Some(5),
    )
}

/// FR-501-AC-18 (row 32): the outcome, decision support and result identity
/// do not depend on the order the observations were listed in.
#[trace("TC-1295", "FR-501-AC-18")]
#[test]
fn the_listing_order_changes_neither_outcome_support_nor_identity() {
    let mut oracle = comparison_owner();

    let always = origin("always[0,5] holds(p)");
    let canonical = run_with(&always, &listed(&[0, 2, 5]), None).expect("readable");
    for listing in [[5, 0, 2], [2, 5, 0], [5, 2, 0], [2, 0, 5], [0, 5, 2]] {
        let got = run_with(&always, &listed(&listing), None).expect("readable");
        assert_window_verdict(&(got.verdict), &(canonical.verdict), &mut oracle);
        assert_eq!(got.support, canonical.support, "{listing:?}");
        assert_eq!(got.identity, canonical.identity, "{listing:?}");
    }
}

/// FR-501-AC-19 (row 33): positions are indices in canonical order, not in the
/// listed order.
#[trace("TC-1295", "FR-501-AC-19")]
#[test]
fn positions_are_canonical_indices() {
    let always = origin("always[0,5] holds(p)");
    let atom = atom_id(&always);
    let report = run_with(&always, &listed(&[5, 0, 2]), None).expect("readable");
    {
        let actual = &(report.verdict);
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    assert_eq!(report.support.len(), 1);
    assert_eq!(
        (report.support[0].position, report.support[0].atom),
        (at(1), atom)
    );
    // The observation at canonical position 1 is the one listed second last:
    // stamp 2, listed at index 2.
    let trace = listed(&[5, 0, 2]).admit(&always).expect("admits");
    assert_eq!(trace.supplied_index(at(1)), Some(2));
    assert_eq!(trace.supplied_index(at(0)), Some(1));
    assert_eq!(trace.supplied_index(at(2)), Some(0));
}

/// FR-501-AC-20 (row 34): the `until` of AC-7 over keys from one authority
/// gives one outcome for the listed order and for its reverse.
#[trace("TC-1295", "FR-501-AC-20")]
#[test]
fn a_reversed_listing_gives_one_outcome() {
    let mut oracle = comparison_owner();

    let until = clause("on origin", "holds(p) until[0,1] holds(q)");
    let row = |stamp, key: Option<i64>| Row {
        stamp,
        atoms: vec![("p", "T"), ("q", "F")],
        key: key.map(|key| ("A", key)),
    };
    let listing = vec![row(0, None), row(1, Some(1)), row(1, Some(2))];
    let mut reversed = listing.clone();
    reversed.reverse();
    let forward = run_with(&until, &request(listing, 1, Some(1)), None).expect("evaluates");
    let backward = run_with(&until, &request(reversed, 1, Some(1)), None).expect("evaluates");
    assert_window_verdict(&(forward.verdict), &(backward.verdict), &mut oracle);
    assert_eq!(forward.identity, backward.identity);
}

/// FR-501-AC-21 (row 35): four observations at one stamp, keyed A1, A2 (A),
/// B1 (B) and none, listed in three orders, give one canonical order and one
/// result identity.
#[trace("TC-1295", "FR-501-AC-21")]
#[test]
fn mixed_authorities_have_one_canonical_order() {
    let eventually = origin("eventually[0,1] holds(p)");
    // The tag is an extra atom nothing reads: it gives each observation an
    // identity of its own.
    let row = |tag: &'static str, key: Option<(&'static str, i64)>| Row {
        stamp: 1,
        atoms: vec![("p", "F"), (tag, "")],
        key,
    };
    let a1 = row("a1", Some(("A", 1)));
    let a2 = row("a2", Some(("A", 2)));
    let b1 = row("b1", Some(("B", 1)));
    let none = row("none", None);
    let listings = [
        vec![none.clone(), b1.clone(), a2.clone(), a1.clone()],
        vec![a2.clone(), none.clone(), a1.clone(), b1.clone()],
        vec![b1, a1, none, a2],
    ];
    let mut identities = Vec::new();
    for listing in listings {
        let request = request(listing, 1, Some(1));
        let trace = request.admit(&eventually).expect("admits");
        let order: Vec<&str> = trace
            .positions()
            .iter()
            .map(|position| {
                ["a1", "a2", "b1", "none"]
                    .into_iter()
                    .find(|tag| position.observation.contains(tag))
                    .expect("a tag")
            })
            .collect();
        assert_eq!(order, vec!["a1", "a2", "b1", "none"]);
        identities.push(
            run_with(&eventually, &request, None)
                .expect("evaluates")
                .identity,
        );
    }
    assert!(identities.windows(2).all(|pair| pair[0] == pair[1]));
}

/// FR-501 "Verdicts": a clause under a profile that carries no progress is
/// refused. The event-position and fixed-sample profiles are read through the
/// same evaluator by FR-504, so the refused profile here is infinite-trace.
#[trace("TC-1295", "FR-501-AC-1", "FR-043-AC-4")]
#[test]
fn a_clause_under_another_profile_is_refused() {
    let control = fixture(INFINITE, "c: Counter", "on origin", "always[0,1] holds(p)");
    let request = request(vec![p(0, "T")], 1, Some(1));
    let trace = request.admit(&control).expect("admits");
    let mut letters = Letters::new(&control, &request, &trace);
    let mut meter = crate::ctx();
    let refused = evaluate_finite_window(
        &fsl_eval::temporal::evidence::ClauseFacts::of_checked(
            &control.clause,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("admitted"),
        &trace,
        &mut letters,
        &mut meter,
    );
    assert!(matches!(
        refused,
        Err(TemporalRefusal::NotFiniteWindowProfile { .. })
    ));
}

/// FR-501 "Verdicts": nested operators lift over the possibility sets of
/// the positions they read, and an atom that is undefined at an eligible
/// position is returned as FR-327 states.
#[trace("TC-1295", "FR-501-AC-4", "FR-043-AC-7")]
#[test]
fn a_nested_clause_lifts_over_missing_valuations() {
    let nested = origin("always[0,2] eventually[0,2] holds(p)");
    // p is true at stamp 1 and 2, missing at 0: each inner window has a
    // true witness, so the missing valuation changes nothing.
    assert!(matches!(
        &(verdict(
            &nested,
            &request(
                rows(&[0, 1, 2, 3, 4], &["absent", "T", "T", "T", "T"]),
                4,
                Some(4)
            )
        )),
        WindowVerdict::Holds
    ));
    // The inner window of the anchor at stamp 2 is {2, 3, 4}: all false,
    // so the outer always is false at the origin.
    {
        let actual = &(verdict(
            &nested,
            &request(
                rows(&[0, 1, 2, 3, 4], &["T", "T", "F", "F", "F"]),
                4,
                Some(4),
            ),
        ));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
}

/// FR-501 "Verdicts" (TC-1295 rows 8 to 10): the lift is over every
/// consistent valuation, so an atom correlated with itself is not `Unknown`:
/// `p or not p` with `p` absent is true, `p and not p` false.
#[trace("TC-1295", "FR-501-AC-4", "FR-043-AC-7")]
#[test]
fn a_correlated_atom_lifts_over_its_one_valuation() {
    let tautology = origin("holds(p) or not holds(p)");
    let absent = request(vec![p(0, "absent")], 0, Some(0));
    assert!(matches!(
        &(verdict(&tautology, &absent)),
        WindowVerdict::Holds
    ));
    let contradiction = origin("holds(p) and not holds(p)");
    {
        let actual = &(verdict(&contradiction, &absent));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    // Uncorrelated atoms stay open.
    let open = origin("holds(p) or holds(q)");
    {
        let actual = &(verdict(&open, &absent));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(
            reason,
            &(IndeterminateReason::MissingValuation {
                position: at(0),
                atom: atom_id(&open)
            })
        );
    };
}

/// FR-501 "Verdicts": a history cutoff is `MissingHistory` only when the
/// window reaches before the trace and the history present does not already
/// decide; `once`, `historically` and `since` over activations at later
/// positions.
#[trace("TC-1295", "FR-501-AC-8", "FR-043-AC-9")]
#[test]
fn a_history_cutoff_is_missing_history_only_when_unsettled() {
    let each = |body: &str| clause("on each (q: Counter)", body);
    let cutoff = |stamps: &[u64], values: &[&'static str]| {
        request(rows(stamps, values), 6, Some(6)).cutoff()
    };
    let history = IndeterminateReason::MissingHistory;
    // `historically` is false from the first false stamp, whatever precedes.
    let historically = each("historically[0,4] holds(p)");
    {
        let actual = &(verdict(&historically, &cutoff(&[3, 4], &["F", "T"])));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    // All true: unseen history could still hold a false.
    {
        let actual = &(verdict(&historically, &cutoff(&[3, 4], &["T", "T"])));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(history.clone()));
    };
    // `once` is true from the first true stamp; otherwise unseen history
    // could hold one.
    let once = each("once[0,4] holds(p)");
    assert!(matches!(
        &(verdict(&once, &cutoff(&[3, 4], &["T", "F"]))),
        WindowVerdict::Holds
    ));
    {
        let actual = &(verdict(&once, &cutoff(&[3, 4], &["F", "F"])));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(history.clone()));
    };
    // Activations after position 0 whose window lies inside the trace are
    // definite under a cutoff; the first activation is not, but a later
    // definite false outranks it.
    let short = each("once[0,1] holds(p)");
    {
        let actual = &(verdict(&short, &cutoff(&[3, 4, 5], &["F", "F", "F"])));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(1));
    };
    // `since`: the guard failing at the first stamp rules out an unseen
    // witness behind it; the guard holding leaves it open.
    let since = |p_value: &'static str| {
        let row = |stamp, q: &'static str| Row {
            stamp,
            atoms: vec![("p", p_value), ("q", q)],
            key: None,
        };
        request(vec![row(3, "F"), row(4, "F")], 6, Some(6)).cutoff()
    };
    let since_clause = each("holds(p) since[0,4] holds(q)");
    {
        let actual = &(verdict(&since_clause, &since("F")));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    {
        let actual = &(verdict(&since_clause, &since("T")));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(history));
    };
}

/// FR-501 "Counter cover": a straddled bound is judged by the covers over any
/// clause shape and any activation, never by the shape of the clause.
#[trace("TC-1295", "FR-501-AC-9")]
#[test]
fn a_straddled_bound_is_judged_by_the_covers_over_every_clause_shape() {
    let straddles = IndeterminateReason::StraddlesBound;
    // A lower bound straddled: the reading at 2 is within [1,2] only if its
    // cover lies there.
    let lower = origin("eventually[1,2] holds(p)");
    let at_two = request(rows(&[0, 2], &["F", "T"]), 4, Some(4)).counter(0);
    {
        let actual = &(verdict(&lower, &at_two));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(straddles.clone()));
    };
    // The universal form of the same bound.
    let always = origin("always[0,2] holds(p)");
    let universal = request(rows(&[0, 2], &["T", "F"]), 4, Some(4)).counter(0);
    {
        let actual = &(verdict(&always, &universal));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(straddles.clone()));
    };
    // Several activations: one straddles, a later one is definitely false and
    // outranks it.
    let each = clause("on each (q: Counter)", "eventually[0,1] holds(p)");
    let activations = request(rows(&[0, 1, 10], &["F", "T", "F"]), 20, Some(20)).counter(0);
    {
        let actual = &(verdict(&each, &activations));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(2));
    };
    // With nothing definitely false the straddling activation is reported.
    let settled = request(rows(&[0, 1, 10], &["F", "T", "T"]), 20, Some(20)).counter(0);
    {
        let actual = &(verdict(&each, &settled));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(straddles));
    };
    // The exact cover has no straddle for the same positions.
    let exact = request(rows(&[0, 2], &["F", "T"]), 4, Some(4));
    assert!(matches!(&(verdict(&lower, &exact)), WindowVerdict::Holds));
}

/// FR-501 "Established window" (TC-1295 rows 6, 12 and 31): the watermark and
/// completeness settle at exactly the deadline, and short of it only the
/// short one decides between pending and indeterminate.
#[trace("TC-1295", "FR-501-AC-3", "FR-043-AC-11")]
#[test]
fn a_window_settles_at_exactly_the_deadline() {
    let eventually = origin("eventually[0,5] holds(p)");
    let two = rows(&[0, 1], &["F", "F"]);
    {
        let actual = &(verdict(&eventually, &request(two.clone(), 5, Some(5)).open()));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    {
        let actual = &(verdict(&eventually, &request(two.clone(), 4, Some(5)).open()));
        let WindowVerdict::Pending {
            at: actual_at,
            deadline,
        } = actual
        else {
            panic!("expected pending, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(*deadline, 5);
    };
    {
        let actual = &(verdict(&eventually, &request(two.clone(), 5, Some(4)).open()));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(IndeterminateReason::IncompleteInput));
    };
    // Never a pending result whose deadline the watermark has reached.
    for through in [None, Some(0), Some(4)] {
        match verdict(&eventually, &request(two.clone(), 9, through)) {
            WindowVerdict::Pending { deadline, .. } => {
                panic!("pending with deadline {deadline} at watermark 9")
            }
            WindowVerdict::Indeterminate { .. } => {}
            other => panic!("expected indeterminate, not {other:?}"),
        }
    }
}

/// FR-501-AC-26 (row 40): two observations of one stamp keyed with the same
/// key of one order authority have no usable order, so an order-sensitive
/// operator (`until` and `release` on origin, `since` and `triggered` on each,
/// anchored at position 2) refuses at the later position in either listing,
/// and the observation identity never breaks the tie; an order-insensitive
/// operator evaluates, with one outcome and one result identity for both
/// listings.
#[trace("TC-1295", "FR-501-AC-26")]
#[test]
fn a_repeated_key_of_one_authority_is_not_a_usable_order() {
    let mut oracle = comparison_owner();

    let row = |tag: &'static str| Row {
        stamp: 1,
        atoms: vec![("p", "T"), ("q", "F"), (tag, "")],
        key: Some(("A", 1)),
    };
    let start = Row {
        stamp: 0,
        atoms: vec![("p", "T"), ("q", "F")],
        key: None,
    };
    let forward = request(vec![start.clone(), row("x"), row("y")], 1, Some(1));
    let backward = request(vec![start, row("y"), row("x")], 1, Some(1));
    for (body, activation) in [
        ("holds(p) until[0,1] holds(q)", "on origin"),
        ("holds(p) release[0,1] holds(q)", "on origin"),
        ("holds(p) since[0,1] holds(q)", "on each (q: Counter)"),
        ("holds(p) triggered[0,1] holds(q)", "on each (q: Counter)"),
    ] {
        let fixture = clause(activation, body);
        for listing in [&forward, &backward] {
            assert!(
                matches!(&(run_with(&fixture, listing, None).err()), Some(TemporalRefusal::UnorderedTie { position }) if *position == at(2))
            );
        }
    }
    let eventually = clause("on origin", "eventually[0,1] holds(p)");
    let first = run_with(&eventually, &forward, None).expect("evaluates");
    let second = run_with(&eventually, &backward, None).expect("evaluates");
    assert!(matches!(&(first.verdict), WindowVerdict::Holds));
    assert_window_verdict(&(first.verdict), &(second.verdict), &mut oracle);
    assert_eq!(first.identity, second.identity);
}

/// Every member of a finite-window report but `visits`, which counts the
/// evaluation's own work (FR-643 "Usage").
fn assert_members(
    actual: &fsl_eval::temporal::WindowEvaluation,
    expected: &fsl_eval::temporal::WindowEvaluation,
    oracle: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_window_verdict(&actual.verdict, &expected.verdict, oracle);
    assert_eq!(actual.undefined_atom, expected.undefined_atom);
    assert_eq!(actual.basis, expected.basis);
    assert_eq!(actual.support, expected.support);
    assert_eq!(actual.premises, expected.premises);
    assert_eq!(actual.identity, expected.identity);
}

/// FR-820 over `fixture` and the rows of `full`, admitted one stamp at a
/// time with progress through each stamp (scope `scope`): after each step
/// the carried state's report equals FR-501's batch report over the prefix,
/// member for member, and it holds at most `bound` positions. Returns the
/// largest number held.
fn carried_equals_batch(fixture: &Fixture, full: &Request, scope: ProgressClosure) -> usize {
    let mut oracle = comparison_owner();

    let facts = fsl_eval::temporal::evidence::ClauseFacts::of_checked(
        &fixture.clause,
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("admitted");
    let whole = full.admit(fixture).expect("the trace admits");
    let mut letters = Letters::new(fixture, full, &whole);
    let mut state =
        fsl_eval::temporal::WindowState::open(&facts, fixture.clause.name(), whole.clock().clone())
            .expect("the state opens");
    let positions = whole.positions();
    let mut held = 0;
    for (index, position) in positions.iter().enumerate() {
        state.admit(position.clone());
        if positions
            .get(index + 1)
            .is_some_and(|next| next.stamp == position.stamp)
        {
            continue;
        }
        let progress = WindowProgress {
            watermark: Watermark::Inclusive(position.stamp),
            completeness: ProgressCompleteness::Complete {
                through: position.stamp,
            },
            scope: if index + 1 == positions.len() {
                scope
            } else {
                ProgressClosure::Open
            },
            execution: ProgressClosure::Open,
            lower_boundary: full.lower,
        };
        let mut prefix = full.clone();
        prefix.rows = positions[..=index]
            .iter()
            .map(|admitted| {
                let supplied = whole
                    .supplied_index(TemporalPosition::new(
                        positions
                            .iter()
                            .position(|p| p == admitted)
                            .expect("an admitted position") as u64,
                    ))
                    .expect("a supplied index");
                full.rows[supplied].clone()
            })
            .collect();
        prefix.watermark = progress.watermark;
        prefix.complete = progress.completeness;
        prefix.scope = progress.scope;
        prefix.execution = progress.execution;
        let batch = run_with(fixture, &prefix, None);
        let mut meter = crate::ctx();
        let carried = state.evaluate(&facts, &[], progress, progress, &mut letters, &mut meter);
        match (&batch, &carried) {
            (Ok(batch), Ok(carried)) => assert_members(carried, batch, &mut oracle),
            (
                Err(TemporalRefusal::UnorderedTie { position: batch }),
                Err(TemporalRefusal::UnorderedTie { position: carried }),
            ) => assert_eq!(carried, batch, "{} after position {index}", fixture.text),
            other => panic!("batch and carried requests must agree at position {index}: {other:?}"),
        }
        held = held.max(state.retained());
    }
    held
}

/// Rows at stamps `0, 2, 3, ...` whose `p` and `q` follow `pattern`, with a
/// shared stamp whose two observations disagree on `p`.
fn mixed_rows(count: u64) -> Vec<Row> {
    let words = ["T", "F", "absent"];
    let mut rows: Vec<Row> = (0..count)
        .map(|index| Row {
            stamp: index * 2 + u64::from(index % 3 == 0),
            atoms: vec![
                ("p", words[(index % 3) as usize]),
                ("q", words[((index * 7 + 1) % 3) as usize]),
            ],
            key: None,
        })
        .collect();
    rows.push(Row {
        stamp: count * 2 + 1,
        atoms: vec![("p", "T"), ("q", "T")],
        key: None,
    });
    rows.push(Row {
        stamp: count * 2 + 1,
        atoms: vec![("p", "F"), ("q", "T")],
        key: None,
    });
    rows
}

/// FR-820-AC-1 (finite-window route): a carried finite-window state reports,
/// after each step, FR-501's batch report over the prefix, verdict, basis,
/// decision support, premises and result identity included, for future,
/// past, nested and implication clauses, `on origin` and `on each`, over
/// definite, absent and conflicting valuations, under open and closed
/// scope, an exact and a counter cover, and an authoritative origin and a
/// history cutoff.
#[trace("TC-2320", "FR-820-AC-1", "FR-501-AC-16")]
#[test]
fn a_carried_window_state_reports_the_batch_report_over_each_prefix() {
    let each = "on each (q: Counter)";
    let clauses = [
        origin("always[0,5] holds(p)"),
        origin("eventually[2,6] holds(q)"),
        origin("always[0,2] eventually[0,2] holds(p)"),
        clause(each, "eventually[0,2] holds(p)"),
        clause(each, "once[0,4] holds(p)"),
        clause(each, "holds(q) implies eventually[0,3] holds(p)"),
        clause(each, "always[1,3] (holds(p) or once[2,3] holds(q))"),
        clause(each, "holds(p) until[0,4] holds(q)"),
        clause(each, "holds(p) since[0,4] holds(q)"),
        clause(each, "holds(p) or not holds(p)"),
    ];
    let rows = mixed_rows(14);
    let base = request(rows, 0, None);
    for fixture in &clauses {
        for full in [base.clone(), base.clone().cutoff(), base.clone().counter(1)] {
            for scope in [ProgressClosure::Open, ProgressClosure::Closed] {
                carried_equals_batch(fixture, &full, scope);
            }
        }
    }
}

/// FR-820 "Summarized positions": over 300 observations a carried
/// finite-window state holds only the positions an open activation can
/// still read, so the number it holds stays bounded by the clause's reach,
/// while its reports equal the batch reports.
#[trace("TC-2320", "FR-820-AC-2")]
#[test]
fn a_carried_window_state_holds_only_the_positions_it_still_reads() {
    let rows: Vec<Row> = (0..300)
        .map(|index| p(index, if index % 4 == 0 { "T" } else { "F" }))
        .collect();
    let full = request(rows, 0, None);
    for (body, bound) in [
        ("eventually[0,4] holds(p)", 6),
        ("once[0,4] holds(p)", 6),
        ("holds(p) or not holds(p)", 1),
    ] {
        let held = carried_equals_batch(
            &clause("on each (q: Counter)", body),
            &full,
            ProgressClosure::Open,
        );
        assert!(held <= bound, "{body} held {held} positions");
    }
}

/// FR-944-AC-5 (TC-2624): under a bounded cover with interval stamps whose
/// ends are open, the bound a doubly-open difference straddles is
/// indeterminate (a half-tick mapping would read it as met), and an
/// acknowledgement wholly inside the bound holds.
#[trace("TC-2624", "FR-944-AC-5")]
#[test]
fn a_doubly_open_difference_straddling_the_bound_is_indeterminate() {
    let clause = origin("holds(req) implies eventually[0,3] holds(ack)");
    let row = |stamp, req, ack| Row {
        stamp,
        atoms: vec![("req", req), ("ack", ack)],
        key: None,
    };
    let interval = |earliest, latest, earliest_open, latest_open| {
        Some(StampInterval {
            earliest,
            latest,
            earliest_open,
            latest_open,
        })
    };
    let with_ack = |stamp, ack_interval| {
        let mut request =
            request(vec![row(1, "T", "F"), row(stamp, "F", "T")], 10, Some(10)).bounded(0);
        request.intervals = vec![interval(0, 1, true, false), ack_interval];
        request
    };
    {
        let actual = &(verdict(&clause, &with_ack(3, interval(3, 4, false, true))));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(
            *actual_at,
            at(0),
            "an acknowledgement stamped 3 with interval [3, 4)"
        );
        assert_eq!(
            reason,
            &(IndeterminateReason::StraddlesBound),
            "an acknowledgement stamped 3 with interval [3, 4)"
        );
    };
    assert!(
        matches!(
            &(verdict(&clause, &with_ack(2, interval(2, 3, false, true)))),
            WindowVerdict::Holds
        ),
        "an acknowledgement stamped 2 with interval [2, 3)"
    );
}

/// FR-944-AC-6 (TC-2624): the one-sided bounds of a scan, decided on the
/// scaled endpoints, read through the verdict. The anchor is a `p = F`
/// position at stamp 0 with its own interval; the candidate is the `p = T`
/// position that the bound selects or does not.
#[trace("TC-2624", "FR-944-AC-6")]
#[test]
fn one_sided_bounds_decide_eligibility_on_the_scaled_endpoints() {
    let straddles = IndeterminateReason::StraddlesBound;
    let interval = |earliest, latest, earliest_open, latest_open| {
        Some(StampInterval {
            earliest,
            latest,
            earliest_open,
            latest_open,
        })
    };
    let scan = |bound: &str,
                anchor: (u64, Option<StampInterval>),
                candidate: (u64, Option<StampInterval>),
                counter: u64| {
        let clause = origin(&format!("eventually[{bound}] holds(p)"));
        let keyed = |row: Row, key| Row {
            key: Some(("order", key)),
            ..row
        };
        let mut request = request(
            vec![keyed(p(anchor.0, "F"), 0), keyed(p(candidate.0, "T"), 1)],
            2000,
            Some(2000),
        )
        .counter(counter);
        request.intervals = vec![anchor.1, candidate.1];
        verdict(&clause, &request)
    };
    let exact_anchor = (0, interval(0, 0, false, false));
    // at_least 2: reading 2 is eligible, reading 1 is not, reading 2 under
    // a counter cover of uncertainty 1 straddles.
    assert!(matches!(
        &(scan("2,1000", exact_anchor, (2, None), 0)),
        WindowVerdict::Holds
    ));
    {
        let actual = &(scan("2,1000", exact_anchor, (1, None), 0));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    {
        let actual = &(scan("2,1000", exact_anchor, (2, None), 1));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(straddles.clone()));
    };
    // at_most 2: reading 1 is eligible, reading 3 is not, reading 2
    // straddles.
    assert!(matches!(
        &(scan("0,2", exact_anchor, (1, None), 0)),
        WindowVerdict::Holds
    ));
    {
        let actual = &(scan("0,2", exact_anchor, (3, None), 0));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    {
        let actual = &(scan("0,2", exact_anchor, (2, None), 0));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(straddles.clone()));
    };
    // Candidates of interval (1, 2] and [0, 1).
    assert!(matches!(
        &(scan("1,1000", exact_anchor, (2, interval(1, 2, true, false)), 0)),
        WindowVerdict::Holds
    ));
    {
        let actual = &(scan("1,1000", exact_anchor, (0, interval(0, 1, false, true)), 0));
        let WindowVerdict::Violated { at: actual_at } = actual else {
            panic!("expected violation, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
    };
    // `at_most 0` of a candidate of interval [0, 1) is decided on the extents
    // in the `cover.rs` test of this AC: the anchor itself lies at distance 0,
    // so the verdict would read the anchor, not the candidate.
    // An anchor of interval (0, 1] and a candidate of interval [3, 4).
    let open_anchor = (1, interval(0, 1, true, false));
    let open_candidate = (3, interval(3, 4, false, true));
    {
        let actual = &(scan("0,3", open_anchor, open_candidate, 0));
        let WindowVerdict::Indeterminate {
            at: actual_at,
            reason,
        } = actual
        else {
            panic!("expected indeterminate, got {actual:?}");
        };
        assert_eq!(*actual_at, at(0));
        assert_eq!(reason, &(straddles));
    };
    assert!(matches!(
        &(scan("2,1000", open_anchor, open_candidate, 0)),
        WindowVerdict::Holds
    ));
}

/// FR-820-AC-1 (finite-window route), FR-044-AC-7: a guarded `on each` clause
/// whose every guard reads false, carried one stamp at a time with a silent
/// sample after each admitted observation, reports after each step the
/// verdict, basis and premises of FR-501's batch run over the prefix: not
/// decided while the scope is open, inactive once it is closed and complete,
/// even after the state has dropped every observation it held.
#[trace("TC-2320", "FR-820-AC-1", "FR-044-AC-7")]
#[test]
fn a_carried_window_state_with_every_guard_false_reports_the_batch_result() {
    let mut oracle = comparison_owner();

    let fixture = clause(
        "on each (q: Counter) when (q.value = 1)",
        "eventually[0,2] holds(p)",
    );
    let facts = fsl_eval::temporal::evidence::ClauseFacts::of_checked(
        &fixture.clause,
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("admitted");
    let rows: Vec<Row> = (0..8).map(|index| p(index * 3, "F")).collect();
    let full = request(rows, 0, None);
    for scope in [ProgressClosure::Open, ProgressClosure::Closed] {
        let whole = full.admit(&fixture).expect("the trace admits");
        let mut letters = Letters::new(&fixture, &full, &whole).guarded(false);
        let mut state = fsl_eval::temporal::WindowState::open(
            &facts,
            fixture.clause.name(),
            whole.clock().clone(),
        )
        .expect("the state opens");
        let positions = whole.positions();
        // One step per observation, then a closing step that admits nothing and
        // advances the progress past every observation.
        for index in 0..=positions.len() {
            let admitted = index.min(positions.len() - 1);
            let stamp = if index < positions.len() {
                state.admit(positions[index].clone());
                positions[index].stamp
            } else {
                100
            };
            let last = index == positions.len();
            let progress = WindowProgress {
                watermark: Watermark::Inclusive(stamp),
                completeness: ProgressCompleteness::Complete { through: stamp },
                scope: if last { scope } else { ProgressClosure::Open },
                execution: ProgressClosure::Open,
                lower_boundary: full.lower,
            };
            let mut prefix = full.clone();
            prefix.rows = full.rows[..=admitted].to_vec();
            prefix.watermark = progress.watermark;
            prefix.complete = progress.completeness;
            prefix.scope = progress.scope;
            prefix.execution = progress.execution;
            let batch = {
                let whole = prefix.admit(&fixture).expect("the prefix admits");
                let mut letters = Letters::new(&fixture, &prefix, &whole).guarded(false);
                let mut meter = crate::ctx();
                fsl_eval::temporal::evaluate_finite_window(&facts, &whole, &mut letters, &mut meter)
                    .expect("the batch run evaluates")
            };
            let silent: Vec<TimestampedObservation> = (!last)
                .then(|| TimestampedObservation {
                    stamp: stamp + 1,
                    order_key: None,
                    observation: format!("silent-{index}"),
                })
                .into_iter()
                .collect();
            let mut meter = crate::ctx();
            let carried = state
                .evaluate(
                    &facts,
                    &silent,
                    progress,
                    progress,
                    &mut letters,
                    &mut meter,
                )
                .expect("the carried run evaluates");
            assert_window_verdict(&(carried.verdict), &(batch.verdict), &mut oracle);
            assert_eq!(carried.basis, batch.basis, "step {index}, {scope:?}");
            assert_eq!(carried.premises, batch.premises, "step {index}, {scope:?}");
            let expected = if last && scope == ProgressClosure::Closed {
                (WindowVerdict::Inactive, Basis::ClosedScope)
            } else {
                (WindowVerdict::ActivationUnknown, Basis::Unsettled)
            };
            {
                assert_window_verdict(&carried.verdict, &expected.0, &mut oracle);
                assert_eq!(carried.basis, expected.1, "step {index}");
            };
        }
        assert!(state.retained() < positions.len());
    }
}
