// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-234 (TC-689): the layer-5 reference evaluator of a clause under the
//! timed profile over a timed trace, whose positions carry exact rational
//! time stamps (FSpec FR-416's pointwise meaning).
//!
//! Each clause is real complete-V1 source over the `test/counters` model
//! `M`, taken through S1, S2, the assembler and the `TemporalTrace` family's
//! check, with `M` made timed (`dense`, unit `ms`) by its supplied time
//! source: no `time` member reaches S3 (FR-230's facet gate). The letter
//! reads `holds(c.level = k)` from the atom's source text over the trace's
//! `c.level` at each position.

use ix_trace_rs::trace;
use std::collections::HashMap;

use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::temporal::TimeSourceKind;
use filament_exact::{Integer, Rational, Undefined};
use fsl_eval::automaton::{
    translate_position_negation, Atom, AutomatonError, Letter, TimedClaim, TimedClaimError,
};
use fsl_eval::temporal::{
    evaluate, evaluate_timed_at, AtomReading, LetterStop, PositionRefusal, TemporalLetters,
    TemporalOutcome, TemporalPosition, TemporalRefusal, TemporalTrace, TimedTrace, UndefinedCause,
};
use fsl_foundation::stop_record::StopCause;
use fsl_foundation::SourceIdentity;
use fsl_semantics::check::{check_clauses, ModelTimeSource, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;

use crate::model_simulation::{counters_document, increment, PACKAGE};
use crate::property_automata::accepts;

const VALUE: &str = "filament.value.complete/v1";
const TIMED: &str = "filament.temporal.timed/v1";

#[path = "timed_automaton_checked_formulas.rs"]
mod timed_automaton_checked_formulas;

pub(crate) struct Fixture {
    text: String,
    pub(crate) clause: filament_checked::model::temporal::CheckedTemporalClause,
    pub(crate) source_clause: CheckedTemporalClause,
    pub(crate) facts: fsl_semantics::source::TemporalClauseFacts,
}

/// The clause `C` under the timed profile over `c: M::Counter`, `M` timed in
/// `ms`, whose formula is `body`.
pub(crate) fn timed(body: &str) -> Fixture {
    timed_on("on origin", body)
}

/// [`timed`] under `activation`.
pub(crate) fn timed_on(activation: &str, body: &str) -> Fixture {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let document = counters_document(vec![increment()], false);
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        crate::shared_bounds(),
        &crate::builder(),
    )
    .unwrap();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"{VALUE}\";\n\
         profile t0 = \"{TIMED}\";\n\
         model M = \"{PACKAGE}\";\n\
         dimension Time;\n\
         unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         temporal C using t0 over (c: M::Counter) clock \"model-time\" {activation} {{ {body} }}\n",
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the model selection admits");
    let mut package = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        models,
        Vec::new(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the unit assembles");
    package.time_sources = vec![ModelTimeSource {
        model: "M".to_owned(),
        span: fsl_foundation::Span { start: 0, end: 1 },
        declared_in: None,
        // The model node of `M`'s state object, which names the timed
        // model's package.
        model_node: fsl_semantics::model::key::object_type_node_key(
            &filament_checked::key::DeclarationKey {
                package: PACKAGE.to_owned(),
                node: format!("ix://{PACKAGE}/Counter"),
            },
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("a model node key"),
        tick_operation_key: None,
        source: TimeSourceKind::Dense,
        unit: "ms".to_owned(),
        unit_node: crate::support::ids::node_key([0]),
        time_dimension: crate::support::ids::node_key([0]),
        nominal_nodes: Vec::new(),
        tick_operation_span: None,
        tick_operation_anchor: None,
    }];
    let mut checked = check_clauses(&package);
    let (clause, facts) = match checked.pop() {
        Some(Ok((clause, facts))) if checked.is_empty() => (clause, facts),
        other => panic!("{body}: one checked clause, not {other:?}"),
    };
    assert_eq!(clause.profile(), TemporalProfile::Timed);
    let evaluator_clause = crate::clause_copy(&clause);
    Fixture {
        text,
        clause: evaluator_clause,
        source_clause: clause,
        facts,
    }
}

/// Checker-builds a deterministic corpus in one source/checker pass for the
/// kernel's private recursive-oracle tests.
pub(crate) fn timed_bodies(bodies: &[String]) -> Vec<CheckedTemporalClause> {
    let parser = fsl_cst::ParserContext::new();
    let document = counters_document(vec![increment()], false);
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        crate::shared_bounds(),
        &crate::builder(),
    )
    .unwrap();
    let mut text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile t0 = \"{TIMED}\";\n\
         model M = \"{PACKAGE}\";\n\
         dimension Time;\n\
         unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n"
    );
    for (index, body) in bodies.iter().enumerate() {
        text.push_str(&format!(
            "temporal C{index} using t0 over (c: M::Counter) clock \"model-time\" on origin {{ {body} }}\n"
        ));
    }
    let parsed = fsl_cst::parse(
        &parser,
        SourceIdentity::new("timed-oracle", "corpus"),
        "timed-oracle.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default()
            .with_tokens(1_000_000)
            .with_nodes(500_000),
    )
    .expect("the corpus source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("the corpus source builds");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the selected counter model admits");
    let mut package = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "timed-oracle".to_owned(),
        built,
        models,
        Vec::new(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the corpus package assembles");
    package.time_sources = vec![ModelTimeSource {
        model: "M".to_owned(),
        span: fsl_foundation::Span { start: 0, end: 1 },
        declared_in: None,
        model_node: fsl_semantics::model::key::object_type_node_key(
            &filament_checked::key::DeclarationKey {
                package: PACKAGE.to_owned(),
                node: format!("ix://{PACKAGE}/Counter"),
            },
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("the counter model node has a key"),
        tick_operation_key: None,
        source: TimeSourceKind::Dense,
        unit: "ms".to_owned(),
        unit_node: crate::support::ids::node_key([0]),
        time_dimension: crate::support::ids::node_key([0]),
        nominal_nodes: Vec::new(),
        tick_operation_span: None,
        tick_operation_anchor: None,
    }];
    let checked = check_clauses(&package);
    assert_eq!(checked.len(), bodies.len(), "one result per source clause");
    checked
        .into_iter()
        .enumerate()
        .map(|(index, result)| {
            result
                .map(|(clause, _facts)| clause)
                .unwrap_or_else(|failure| {
                    panic!("checker rejected corpus case {index}: {failure:?}")
                })
        })
        .collect()
}

/// Reads `holds(c.level = k)` over the trace's `c.level` at each position.
struct Levels<'a> {
    fixture: &'a Fixture,
    levels: Vec<i64>,
    /// The position whose atoms are undefined (division by zero), if any.
    undefined_at: Option<usize>,
}

impl TemporalLetters for Levels<'_> {
    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        false
    }

    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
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
        let level: i64 = self.fixture.text[span.start..span.end]
            .strip_prefix("holds(c.level = ")
            .and_then(|rest| rest.strip_suffix(')'))
            .expect("a `holds(c.level = k)` atom")
            .parse()
            .expect("an integer level");
        let at = usize::try_from(position.index()).expect("a small position");
        if self.undefined_at == Some(at) {
            return Ok(AtomReading::Undefined(UndefinedCause::Kernel(
                Undefined::DivisionByZero,
            )));
        }
        Ok(if self.levels[at] == level {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }

    fn activation(
        &mut self,
        _position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        panic!("these clauses have no `when` condition");
    }
}

fn ms(value: u64) -> Rational {
    crate::support::kernel::whole(Integer::from(value))
}

#[test]
#[trace("FSpec-FR-370-AC-23")]
fn timed_population_denial_cannot_be_replaced_by_formula_work() {
    use filament_exact::{BoundViolation, CardinalityBound, CollectionKind, Refusal};

    struct Denied<'a> {
        letters: Levels<'a>,
        refusal: Refusal,
    }

    impl TemporalLetters for Denied<'_> {
        fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
            false
        }

        fn begin_position(
            &mut self,
            at: TemporalPosition,
            _: &fsl_eval::context::EvalContext<'_>,
        ) -> Result<(), LetterStop> {
            if at.index() == 1 {
                return Err(LetterStop::PopulationRefused {
                    at,
                    refusal: self.refusal.clone(),
                });
            }
            Ok(())
        }

        fn atom(
            &mut self,
            atom: FormulaNodeId,
            at: TemporalPosition,
            meter: &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<AtomReading, LetterStop> {
            assert_eq!(at.index(), 0, "only the admitted position reads atoms");
            self.letters.atom(atom, at, meter)
        }

        fn activation(
            &mut self,
            at: TemporalPosition,
            meter: &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<AtomReading, LetterStop> {
            self.letters.activation(at, meter)
        }
    }

    let refusal = Refusal::CardinalityOutOfBound {
        violation: BoundViolation::AboveMaximum,
        kind: CollectionKind::Set,
        bound: CardinalityBound::new(0, 1).unwrap(),
        count: 2,
    };
    let trace = TimedTrace::through(vec![ms(0), ms(2)], ms(2), &crate::ctx()).unwrap();
    for (body, earlier_violation) in [
        ("true", false),
        ("eventually[2 ms, 2 ms] holds(c.level = 1)", false),
        ("always holds(c.level = 1)", true),
    ] {
        let fixture = timed(body);
        let mut letters = Denied {
            letters: Levels {
                fixture: &fixture,
                levels: vec![0],
                undefined_at: None,
            },
            refusal: refusal.clone(),
        };
        let mut meter = crate::ctx();
        let result = evaluate_timed_at(
            &fixture.clause,
            &trace,
            TemporalPosition::new(0),
            &mut letters,
            &mut meter,
        );
        if earlier_violation {
            assert!(
                matches!(result, Ok(TemporalOutcome::Violated { at }) if at.index() == 0),
                "{body}: {result:?}"
            );
        } else {
            assert!(
                matches!(&result, Err(TemporalRefusal::PopulationRefused { at, refusal: actual })
                if at.index() == 1 && actual == &refusal),
                "{body}: {result:?}"
            );
        }
    }
}

/// The value of `body` at `position` of the trace with `stamps` (in `ms`)
/// and `c.level` `levels`.
fn at_fixture(fixture: &Fixture, stamps: &[u64], levels: &[i64], position: u64) -> TemporalOutcome {
    let trace = TimedTrace::new(stamps.iter().copied().map(ms).collect(), &crate::ctx())
        .expect("a timed trace");
    let mut letters = Levels {
        fixture,
        levels: levels.to_vec(),
        undefined_at: None,
    };
    let mut meter = crate::ctx();
    evaluate_timed_at(
        &fixture.clause,
        &trace,
        TemporalPosition::new(position),
        &mut letters,
        &mut meter,
    )
    .expect("the trace is readable")
}

fn at(body: &str, stamps: &[u64], levels: &[i64], position: u64) -> TemporalOutcome {
    at_fixture(&timed(body), stamps, levels, position)
}

fn assert_holds(outcome: TemporalOutcome) {
    assert!(matches!(&outcome, TemporalOutcome::Holds), "{outcome:?}");
}

fn assert_pending(outcome: TemporalOutcome) {
    assert!(matches!(&outcome, TemporalOutcome::Pending), "{outcome:?}");
}

fn assert_violated(outcome: TemporalOutcome, position: u64) {
    let TemporalOutcome::Violated { at } = outcome else {
        panic!("expected violation at {position}, got {outcome:?}")
    };
    assert_eq!(at, TemporalPosition::new(position));
}

/// FR-234-AC-4: on stamps `0, 1, 3` with `q` (`c.level = 2`) only at
/// position 2, `eventually[0 ms, 3 ms] holds(q)` at 0 is true and
/// `eventually[0 ms, 3 ms) holds(q)` at 0 false; with `p` (`c.level = 1`)
/// only at position 1, `once(1 ms, 2 ms] holds(p)` at 2 is true. Inserting a
/// step that repeats position 1's discrete state at stamp 1 leaves each
/// value unchanged.
#[trace("TC-689", "FR-234-AC-4")]
#[test]
fn timed_operators_read_stamp_differences_with_each_ends_openness() {
    let closed = "eventually[0 ms, 3 ms] holds(c.level = 2)";
    let open = "eventually[0 ms, 3 ms) holds(c.level = 2)";
    let once = "once(1 ms, 2 ms] holds(c.level = 1)";
    let (stamps, levels) = ([0, 1, 3], [0, 1, 2]);
    assert_holds(at(closed, &stamps, &levels, 0));
    assert_violated(at(open, &stamps, &levels, 0), 0);
    assert_holds(at(once, &stamps, &levels, 2));

    // Position 1 repeated at stamp 1: the old position 2 is now 3.
    let (stamps, levels) = ([0, 1, 1, 3], [0, 1, 1, 2]);
    assert_holds(at(closed, &stamps, &levels, 0));
    assert_violated(at(open, &stamps, &levels, 0), 0);
    assert_holds(at(once, &stamps, &levels, 3));
}

/// FR-234-AC-3: the unbounded `always (holds(p) implies eventually[2 ms,
/// 2 ms] holds(q))`, which a timed subject does not admit, evaluates on a
/// supplied timed trace, punctual interval included: a `p` with no `q`
/// exactly 2 ms later on a trace that has passed that instant is a
/// violation, and with the `q` there the prefix decides nothing.
#[trace("TC-689", "FR-234-AC-3")]
#[test]
fn a_punctual_unbounded_claim_evaluates_on_a_timed_trace() {
    let body = "always (holds(c.level = 1) implies eventually[2 ms, 2 ms] holds(c.level = 2))";
    assert_violated(at(body, &[0, 1, 3], &[1, 0, 2], 0), 0);
    assert_pending(at(body, &[0, 2, 3], &[1, 2, 0], 0));
}

/// "Pointwise meaning": `until`, `since` and the duals read their
/// left operand over the positions between; a future window still reaching
/// past the last stamp leaves the prefix undecided, and one that closed
/// before it decides.
#[trace("TC-689")]
#[test]
fn timed_until_since_and_the_duals_read_the_positions_between() {
    let (stamps, levels) = ([0, 1, 2, 4], [1, 1, 2, 0]);
    let until = "holds(c.level = 1) until[1 ms, 2 ms] holds(c.level = 2)";
    assert_holds(at(until, &stamps, &levels, 0));
    // The witness at 2 ms is outside `[0 ms, 1 ms]` and the window closed.
    let early = "holds(c.level = 1) until[0 ms, 1 ms] holds(c.level = 2)";
    assert_violated(at(early, &stamps, &levels, 0), 0);
    let since = "holds(c.level = 2) since[2 ms, 3 ms] holds(c.level = 1)";
    // At 4 ms: `c.level = 1` at 0 ms (4 ms back) is outside, at 1 ms (3 ms
    // back) inside, but position 3 breaks the `c.level = 2` run.
    assert_violated(at(since, &stamps, &levels, 3), 3);
    assert_holds(at(
        "historically[0 ms, 1 ms] holds(c.level = 1)",
        &stamps,
        &levels,
        1,
    ));
    // `always[0 ms, 5 ms]` reaches past the last stamp: the prefix holds it
    // so far and decides nothing.
    assert_pending(at(
        "always[0 ms, 5 ms] holds(c.level = 1)",
        &[0, 1],
        &[1, 1],
        0,
    ));
    assert_holds(at(
        "always[0 ms, 1 ms] holds(c.level = 1)",
        &[0, 1, 2],
        &[1, 1, 0],
        0,
    ));
    assert_pending(at("eventually holds(c.level = 3)", &[0, 1], &[1, 1], 0));
}

/// A timed trace refuses an empty, negative or decreasing stamp sequence;
/// the timed evaluator refuses a position past the trace, and the step
/// evaluator refuses a timed clause.
#[trace("TC-689")]
#[test]
fn timed_traces_and_timed_clauses_are_read_by_the_timed_evaluator_only() {
    assert!(matches!(
        TimedTrace::new(Vec::new(), &crate::ctx()),
        Err(TemporalRefusal::EmptyTrace)
    ));
    assert!(matches!(
        TimedTrace::new(vec![ms(0), ms(2), ms(1)], &crate::ctx()),
        Err(TemporalRefusal::DecreasingStamp { position })
            if position == TemporalPosition::new(2)
    ));
    assert!(matches!(
        TimedTrace::new(vec![crate::support::kernel::whole(Integer::from(-1_i64))], &crate::ctx()),
        Err(TemporalRefusal::NegativeStamp { position })
            if position == TemporalPosition::new(0)
    ));
    let fixture = timed("eventually[0 ms, 3 ms] holds(c.level = 2)");
    let trace = TimedTrace::new(vec![ms(0)], &crate::ctx()).expect("a timed trace");
    let mut letters = Levels {
        fixture: &fixture,
        levels: vec![0],
        undefined_at: None,
    };
    let mut meter = crate::ctx();
    assert!(matches!(
        evaluate_timed_at(
            &fixture.clause,
            &trace,
            TemporalPosition::new(1),
            &mut letters,
            &mut meter
        ),
        Err(TemporalRefusal::Position(PositionRefusal::OutsideTrace { position }))
            if position == TemporalPosition::new(1)
    ));
    assert!(matches!(
        evaluate(
            &fixture.clause,
            TemporalTrace::Finite { len: 1 },
            &mut letters,
            &mut meter
        ),
        Err(TemporalRefusal::ProfileNotEvaluated {
            profile: filament_checked::model::temporal::TemporalProfile::Timed
        })
    ));
}

/// The value of `body` at `position` of the timed lasso with `stamps` (in
/// `ms`), `c.level` `levels`, re-entering position `loop_start` after
/// `delay` ms.
fn lasso_at(
    body: &str,
    stamps: &[u64],
    levels: &[i64],
    loop_start: u64,
    delay: u64,
    position: u64,
) -> TemporalOutcome {
    let fixture = timed(body);
    let trace = TimedTrace::lasso(
        stamps.iter().copied().map(ms).collect(),
        loop_start,
        ms(delay),
        &crate::ctx(),
    )
    .expect("a timed lasso");
    let mut letters = Levels {
        fixture: &fixture,
        levels: levels.to_vec(),
        undefined_at: None,
    };
    let mut meter = crate::ctx();
    evaluate_timed_at(
        &fixture.clause,
        &trace,
        TemporalPosition::new(position),
        &mut letters,
        &mut meter,
    )
    .expect("the lasso is readable")
}

/// "Evaluation": a position past the represented trace is the loop
/// position it wraps to, with stamps growing by the loop's total delay. On
/// stamps `0, 1` (levels `0, 2`) looping to 0 with delay 2, `c.level = 2`
/// holds at 1, 3, 5, ... ms, so `eventually[5 ms, 5 ms]` of it holds at
/// position 0 and not at 1, where the finite prefix decides neither.
#[trace("TC-686")]
#[test]
fn a_timed_lasso_grows_its_stamps_by_the_loops_delay() {
    let body = "eventually[5 ms, 5 ms] holds(c.level = 2)";
    assert_holds(lasso_at(body, &[0, 1], &[0, 2], 0, 2, 0));
    assert_violated(lasso_at(body, &[0, 1], &[0, 2], 0, 2, 1), 1);
    assert_pending(at(body, &[0, 1], &[0, 2], 0));
    // Position 5 wraps to position 1, and position 4 to position 0.
    assert_violated(lasso_at(body, &[0, 1], &[0, 2], 0, 2, 5), 5);
    assert_holds(lasso_at(body, &[0, 1], &[0, 2], 0, 2, 4));
}

/// "Evaluation": an unbounded operator over a lasso is decided, not
/// left to the prefix. `always eventually holds(c.level = 2)` holds when
/// the loop contains the level and is violated when it does not, and a
/// level seen only before the loop is no help.
#[trace("TC-686")]
#[test]
fn an_unbounded_claim_is_decided_on_a_timed_lasso() {
    let body = "always eventually holds(c.level = 2)";
    assert_holds(lasso_at(body, &[0, 1, 2], &[0, 2, 0], 1, 3, 0));
    assert_violated(lasso_at(body, &[0, 1, 2], &[2, 0, 0], 1, 3, 0), 0);
    // `until` needs its guard on every position before the witness.
    let until = "holds(c.level = 0) until holds(c.level = 2)";
    assert_holds(lasso_at(until, &[0, 1, 2], &[0, 0, 2], 0, 4, 0));
    assert_violated(lasso_at(until, &[0, 1, 2], &[0, 1, 2], 0, 4, 0), 0);
}

/// "Evaluation": a past operator over a lasso reads the unrolled
/// history. On stamps `0, 1` (levels `0, 2`) looping to 0 with delay 2,
/// `always once holds(c.level = 2)` fails at position 0, which has not seen
/// the level yet, and holds from position 1 on, repetitions included.
#[trace("TC-686")]
#[test]
fn a_past_operator_reads_the_unrolled_loop() {
    let body = "always once holds(c.level = 2)";
    assert_violated(lasso_at(body, &[0, 1], &[0, 2], 0, 2, 0), 0);
    assert_holds(lasso_at(body, &[0, 1], &[0, 2], 0, 2, 1));
    assert_holds(lasso_at(body, &[0, 1], &[0, 2], 0, 2, 7));
}

/// A timed lasso refuses a loop start that is not a represented position,
/// a loop of no positive delay, and a delay that re-enters before the last
/// represented stamp.
#[trace("TC-686")]
#[test]
fn a_timed_lasso_refuses_a_loop_that_is_not_time_divergent() {
    let stamps = || vec![ms(0), ms(3)];
    assert!(matches!(
        TimedTrace::lasso(stamps(), 2, ms(1), &crate::ctx()),
        Err(TemporalRefusal::EmptyLoop)
    ));
    assert!(matches!(
        TimedTrace::lasso(stamps(), 0, ms(0), &crate::ctx()),
        Err(TemporalRefusal::NonPositiveLoopDelay)
    ));
    assert!(matches!(
        TimedTrace::lasso(stamps(), 0, ms(2), &crate::ctx()),
        Err(TemporalRefusal::LoopReentersBeforeLastStamp)
    ));
    assert!(TimedTrace::lasso(stamps(), 0, ms(3), &crate::ctx())
        .expect("a loop that re-enters at the last stamp")
        .is_lasso());
}

/// One run of `body` on a timed lasso, with the stamps in `ms`, a loop
/// delay of `delay`, the bounds `bounds` and an optional undefined atom.
fn lasso_run(
    body: &str,
    (stamps, levels): (&[u64], &[i64]),
    (loop_start, delay): (u64, Rational),
    position: u64,
    bounds: &filament_exact::Bounds,
    undefined_at: Option<usize>,
) -> Result<TemporalOutcome, TemporalRefusal> {
    let fixture = timed(body);
    let trace = TimedTrace::lasso(
        stamps.iter().copied().map(ms).collect(),
        loop_start,
        delay,
        &crate::ctx(),
    )
    .expect("a timed lasso");
    let mut letters = Levels {
        fixture: &fixture,
        levels: levels.to_vec(),
        undefined_at,
    };
    let mut meter = crate::support::route::root(bounds);
    evaluate_timed_at(
        &fixture.clause,
        &trace,
        TemporalPosition::new(position),
        &mut letters,
        &mut meter,
    )
}

/// SR-12265 FND-001: positions of one loop that share a stamp are separate
/// classes of the tail scan. On stamps `0, 0, 0` (levels `0, 2, 0`) looping
/// to 0 with delay 1 ms, the level occurs at every repetition, so
/// `always eventually` of it holds at 0, `eventually` of it holds at 5, and
/// `eventually (0 ms, 1 ms]` of it holds at 0 (the open lower end drops
/// offset 0 and keeps the next repetition).
#[trace("TC-686")]
#[test]
fn a_tail_scan_reads_every_position_that_shares_a_stamp() {
    let run = |body, position| lasso_at(body, &[0, 0, 0], &[0, 2, 0], 0, 1, position);
    assert_holds(run("always eventually holds(c.level = 2)", 0));
    assert_holds(run("eventually holds(c.level = 2)", 5));
    assert_holds(run("eventually(0 ms, 1 ms] holds(c.level = 2)", 0));
}

/// A bounded `until` whose witness lies past the represented trace reads
/// its witness and its guard through the tail: on stamps `0, 1, 2` (levels
/// `2, 0, 0`) looping with delay 3, the level is at 0, 3, 6, ... ms, so from
/// position 1 its first occurrence is 2 ms ahead, past the last position.
#[trace("TC-686")]
#[test]
fn a_bounded_until_reads_its_window_in_the_tail() {
    let until = |body| lasso_at(body, &[0, 1, 2], &[2, 0, 0], 0, 3, 1);
    assert_holds(until(
        "holds(c.level = 0) until[2 ms, 2 ms] holds(c.level = 2)",
    ));
    assert_violated(
        until("holds(c.level = 0) until[3 ms, 3 ms] holds(c.level = 2)"),
        1,
    );
}

/// A cancellation observed while a lasso is unrolled or scanned is
/// `Incomplete`, not a truth value.
#[trace("TC-686")]
#[test]
fn a_timed_lasso_stops_on_a_cancelled_handle() {
    let bounds = crate::support::route::cancelled(filament_exact::CancelCause::Deadline);
    let outcome = lasso_run(
        "always eventually holds(c.level = 2)",
        (&[0, 1], &[0, 2]),
        (0, ms(2)),
        0,
        &bounds,
        None,
    )
    .expect("the lasso is readable");
    assert!(
        matches!(&outcome, TemporalOutcome::Incomplete(record) if record.cause == StopCause::Deadline),
        "{outcome:?}"
    );
}

/// A loop delay so small that the unrolling count overflows `u64` refuses
/// `TraceTooLong` instead of allocating.
#[trace("TC-686")]
#[test]
fn a_timed_lasso_refuses_an_unrolling_that_overflows() {
    let tiny = crate::support::kernel::rational(
        Integer::one(),
        Integer::from(10_u64)
            .pow(
                &Integer::from(30_u64),
                crate::shared_bounds(),
                &crate::builder(),
            )
            .expect("admitted"),
    )
    .expect("a non-zero denominator");
    assert!(matches!(
        lasso_run(
            "eventually[0 ms, 3 ms] holds(c.level = 2)",
            (&[0], &[0]),
            (0, tiny),
            0,
            &crate::support::route::bounds(),
            None,
        ),
        Err(TemporalRefusal::TraceTooLong)
    ));
}

/// An atom undefined at a represented position leaves that position and
/// every later one, repetitions included, without a value: the claim is
/// `Undefined` there, not decided by the repeated earlier positions.
#[trace("TC-686")]
#[test]
fn an_undefined_atom_on_a_timed_lasso_is_reported_at_its_position() {
    let outcome = lasso_run(
        "always eventually holds(c.level = 2)",
        (&[0, 1, 2], &[0, 2, 0]),
        (0, ms(3)),
        0,
        &crate::support::route::bounds(),
        Some(1),
    )
    .expect("the lasso is readable");
    assert!(
        matches!(outcome, TemporalOutcome::Undefined(ref undefined) if undefined.at == TemporalPosition::new(1)),
        "{outcome:?}"
    );
}

/// the requirement's claim automaton, `translate_position_negation`, answers to the
/// timed evaluator: for each timed-profile body with no interval, over
/// every lasso of 1 to 4 positions with `c.level` in `0..=2` and stamps
/// one `ms` apart, its loop re-entered 1 `ms` after its last position, the
/// automaton of the negation
/// accepts the lasso exactly when the evaluator finds the clause violated
/// at position 0.
#[trace("TC-695")]
#[test]
fn the_position_negation_answers_to_the_timed_evaluator() {
    let bodies = [
        "always holds(c.level = 1)",
        "eventually holds(c.level = 1)",
        "always eventually holds(c.level = 1)",
        "eventually always holds(c.level = 1)",
        "always (holds(c.level = 1) implies eventually holds(c.level = 2))",
        "holds(c.level = 1) until holds(c.level = 2)",
        "holds(c.level = 1) release holds(c.level = 2)",
        "always (holds(c.level = 2) implies once holds(c.level = 1))",
        "eventually (holds(c.level = 1) and always not holds(c.level = 2))",
    ];
    for body in bodies {
        let fixture = timed(body);
        let mut property =
            translate_position_negation(&fixture.clause, 1 << 16, filament_exact::Cancel::new())
                .unwrap_or_else(|why| panic!("{body}: {why}"));
        let gba = property
            .explore()
            .unwrap_or_else(|why| panic!("{body}: {why}"));
        // The level each atom of the automaton's letter reads.
        let atom_levels: Vec<i64> = property
            .atoms()
            .iter()
            .map(|node| {
                let Some(FormulaNode::Holds) =
                    fixture.source_clause.formula().nodes().get(node.index())
                else {
                    panic!("{body}: an atom is a holds atom");
                };
                let span = fixture
                    .facts
                    .atom_span(node.index())
                    .expect("a holds atom has its source span");
                fixture.text[span.start..span.end]
                    .strip_prefix("holds(c.level = ")
                    .and_then(|rest| rest.strip_suffix(')'))
                    .and_then(|level| level.parse().ok())
                    .expect("a `holds(c.level = k)` atom")
            })
            .collect();
        let (mut compared, mut violated) = (0, 0);
        for length in 1..=4_u32 {
            for code in 0..3_u32.pow(length) {
                let levels: Vec<i64> = (0..length)
                    .map(|position| i64::from(code / 3_u32.pow(position) % 3))
                    .collect();
                let word: Vec<Letter> = levels
                    .iter()
                    .map(|level| {
                        atom_levels
                            .iter()
                            .enumerate()
                            .filter(|(_, atom)| *atom == level)
                            .fold(Letter::default(), |letter, (index, _)| {
                                letter.with(Atom::new(index).expect("a small atom"))
                            })
                    })
                    .collect();
                let stamps: Vec<u64> = (0..u64::from(length)).collect();
                for loop_start in 0..length {
                    let trace = TimedTrace::lasso(
                        stamps.iter().copied().map(ms).collect(),
                        u64::from(loop_start),
                        ms(u64::from(length - loop_start)),
                        &crate::ctx(),
                    )
                    .expect("a timed lasso");
                    let mut letters = Levels {
                        fixture: &fixture,
                        levels: levels.clone(),
                        undefined_at: None,
                    };
                    let outcome = evaluate_timed_at(
                        &fixture.clause,
                        &trace,
                        TemporalPosition::new(0),
                        &mut letters,
                        &mut crate::ctx(),
                    )
                    .expect("the lasso is readable");
                    let refuted = match outcome {
                        TemporalOutcome::Holds => false,
                        TemporalOutcome::Violated { .. } => true,
                        other => panic!("{body} over {levels:?}: {other:?}"),
                    };
                    let loop_start = usize::try_from(loop_start).expect("a small position");
                    assert_eq!(
                        accepts(&gba, &word, loop_start),
                        refuted,
                        "{body} over {levels:?} looping to {loop_start}"
                    );
                    compared += 1;
                    violated += usize::from(refuted);
                }
            }
        }
        assert_eq!(compared, 426);
        assert!(
            violated > 0 && violated < compared,
            "{body}: {violated} violated"
        );
    }
}

/// A deterministic stream of pseudo-random numbers (xorshift64).
struct Stream(u64);

impl Stream {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % bound
    }

    fn pick<'a>(&mut self, choices: &[&'a str]) -> &'a str {
        choices[usize::try_from(self.below(choices.len() as u64)).expect("small")]
    }
}

/// An interval for a random operator, of any shape: none, from a closed 0,
/// from an open 0, from a positive lower end (wide and narrow against it),
/// and punctual. A narrow one far from 0, whose copies run to ten clocks,
/// is read form by form in
/// [`the_repeated_interval_forms_agree_with_the_evaluator`] instead.
fn random_interval(stream: &mut Stream) -> &'static str {
    stream.pick(&[
        "",
        "[0 ms, 1 ms]",
        "[0 ms, 2 ms)",
        "[0 ms, 0 ms]",
        "(0 ms, 1 ms]",
        "(0 ms, 1 ms)",
        "[1 ms, 2 ms]",
        "(1 ms, 2 ms)",
        "[1 ms, 3 ms)",
        "(1 ms, 2 ms]",
        "[1 ms, 1 ms]",
    ])
}

/// The number of timed intervals written in `body`.
fn intervals_in(body: &str) -> usize {
    body.matches(" ms]").count() + body.matches(" ms)").count()
}

/// A random past-only formula over `p` and `q`.
fn random_past(stream: &mut Stream, depth: u32) -> String {
    if depth == 0 || stream.below(3) == 0 {
        return stream
            .pick(&[
                "holds(c.level = 1)",
                "holds(c.level = 2)",
                "not holds(c.level = 1)",
            ])
            .to_owned();
    }
    let interval = random_interval(stream);
    match stream.below(4) {
        0 => format!("once{interval} ({})", random_past(stream, depth - 1)),
        1 => format!(
            "historically{interval} ({})",
            random_past(stream, depth - 1)
        ),
        2 => format!(
            "({}) since{interval} ({})",
            random_past(stream, depth - 1),
            random_past(stream, depth - 1)
        ),
        _ => format!(
            "({}) or ({})",
            random_past(stream, depth - 1),
            random_past(stream, depth - 1)
        ),
    }
}

/// A random timed formula over `p` (`c.level = 1`) and `q` (`c.level =
/// 2`).
fn random_formula(stream: &mut Stream, depth: u32) -> String {
    if depth == 0 || stream.below(4) == 0 {
        return match stream.below(4) {
            0 => random_past(stream, 1),
            1 => "not holds(c.level = 2)".to_owned(),
            2 => "holds(c.level = 1)".to_owned(),
            _ => "holds(c.level = 2)".to_owned(),
        };
    }
    let interval = random_interval(stream);
    let sub = |stream: &mut Stream| random_formula(stream, depth - 1);
    match stream.below(8) {
        0 => format!("eventually{interval} ({})", sub(stream)),
        1 => format!("always{interval} ({})", sub(stream)),
        2 => format!("({}) until{interval} ({})", sub(stream), sub(stream)),
        3 => format!("({}) release{interval} ({})", sub(stream), sub(stream)),
        4 => format!(
            "({}) and ({})",
            random_formula(stream, depth - 1),
            random_formula(stream, depth - 1)
        ),
        5 => format!(
            "({}) or ({})",
            random_formula(stream, depth - 1),
            random_formula(stream, depth - 1)
        ),
        6 => format!(
            "({}) implies ({})",
            random_formula(stream, depth - 1),
            random_formula(stream, depth - 1)
        ),
        _ => format!("not ({})", random_formula(stream, depth - 1)),
    }
}

fn quarters(value: u64) -> Rational {
    crate::support::kernel::rational(Integer::from(value), Integer::from(4_u64))
        .expect("a rational")
}

/// Whether `claim` accepts the timed lasso of `stamps` (quarters of a ms),
/// letters `word`, re-entering `loop_start` `period` quarters after it:
/// some reachable cycle of its run graph visits every acceptance set. Clock
/// values past `ceiling` are held at `ceiling + 1`, which every guard reads
/// alike.
fn claim_accepts(
    claim: &mut TimedClaim,
    stamps: &[u64],
    word: &[Letter],
    loop_start: usize,
    period: u64,
) -> bool {
    // Every constant, in quarters of a ms; clock values past the ceiling
    // are held one past it, which every guard reads alike.
    let in_quarters = |value: &Rational| -> u64 {
        let four = crate::num::mul(value, &quarters(16));
        assert!(four.is_integer(), "a constant in quarters of a ms");
        four.numerator().to_u64().expect("a small constant")
    };
    let ceiling = claim
        .all_constants(crate::shared_bounds(), &crate::builder())
        .expect("admitted constants")
        .iter()
        .map(in_quarters)
        .max()
        .unwrap_or(0);
    let cap = u8::try_from(ceiling + 1).expect("a small ceiling");
    let clocks = claim.clock_count();
    // Clock values in quarters of a ms.
    let after = |position: usize| -> (usize, u64) {
        if position + 1 < stamps.len() {
            (position + 1, stamps[position + 1] - stamps[position])
        } else {
            (loop_start, stamps[loop_start] + period - stamps[position])
        }
    };
    // Each state's transitions at each position: target, guard in quarters
    // and the reset clocks as a mask.
    type Read = (usize, Vec<(usize, ClockOp, u64)>, u64);
    let mut reads: HashMap<(usize, usize), Vec<Read>> = HashMap::new();
    type Key = (usize, usize, Vec<u8>);
    let start = claim
        .initial(crate::shared_bounds(), &crate::builder())
        .expect("the initial state");
    let mut numbers: HashMap<Key, usize> = HashMap::new();
    let mut nodes: Vec<Key> = Vec::new();
    let mut edges: Vec<Vec<usize>> = Vec::new();
    let first = (0, start.index(), vec![0_u8; clocks]);
    numbers.insert(first.clone(), 0);
    nodes.push(first);
    edges.push(Vec::new());
    let mut at = 0;
    while at < nodes.len() {
        let (position, q, values) = nodes[at].clone();
        let transitions = reads.entry((q, position)).or_insert_with(|| {
            let state = claim.reached_state(q).expect("a reached state");
            claim
                .successors(
                    state,
                    word[position],
                    crate::shared_bounds(),
                    &crate::builder(),
                )
                .expect("the automaton reads the letter")
                .into_iter()
                .map(|edge| {
                    let guard = edge
                        .guard
                        .iter()
                        .map(|constraint| {
                            (
                                constraint.place(),
                                constraint.op(),
                                in_quarters(constraint.bound()),
                            )
                        })
                        .collect();
                    let mask = edge
                        .resets
                        .iter()
                        .fold(0_u64, |mask, clock| mask | (1 << clock));
                    (edge.target.index(), guard, mask)
                })
                .collect()
        });
        let (next, delay) = after(position);
        for (target, guard, mask) in transitions.iter() {
            let holds = guard.iter().all(|&(clock, op, bound)| {
                let value = u64::from(values[clock]);
                match op {
                    ClockOp::Less => value < bound,
                    ClockOp::LessOrEqual => value <= bound,
                    ClockOp::Equal => value == bound,
                    ClockOp::GreaterOrEqual => value >= bound,
                    ClockOp::Greater => value > bound,
                }
            });
            if !holds {
                continue;
            }
            let moved: Vec<u8> = values
                .iter()
                .enumerate()
                .map(|(clock, value)| {
                    let base = if mask & (1 << clock) != 0 {
                        0
                    } else {
                        u64::from(*value)
                    };
                    u8::try_from((base + delay).min(u64::from(cap))).expect("capped")
                })
                .collect();
            let key = (next, *target, moved);
            let count = nodes.len();
            let to = *numbers.entry(key.clone()).or_insert(count);
            if to == count {
                nodes.push(key);
                edges.push(Vec::new());
            }
            edges[at].push(to);
        }
        at += 1;
    }
    // A cycle visiting every acceptance set: within one strongly connected
    // component of the reachable graph that holds a cycle.
    strongly_connected(&edges).into_iter().any(|component| {
        let cyclic = component.len() > 1 || edges[component[0]].contains(&component[0]);
        cyclic
            && (0..claim.acceptance_set_count()).all(|set| {
                component.iter().any(|&node| {
                    let q = claim.reached_state(nodes[node].1).expect("a reached state");
                    claim.is_accepting_in(set, q)
                })
            })
    })
}

/// The strongly connected components of the graph `edges`, by Tarjan's
/// algorithm without recursion.
fn strongly_connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let count = edges.len();
    let (mut index, mut low) = (vec![usize::MAX; count], vec![0; count]);
    let (mut on_stack, mut stack) = (vec![false; count], Vec::new());
    let (mut next, mut components) = (0, Vec::new());
    for root in 0..count {
        if index[root] != usize::MAX {
            continue;
        }
        // Each frame: a node and its next edge.
        let mut frames = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (node, ref mut at)) = frames.last_mut() {
            if let Some(&to) = edges[node].get(*at) {
                *at += 1;
                if index[to] == usize::MAX {
                    index[to] = next;
                    low[to] = next;
                    next += 1;
                    stack.push(to);
                    on_stack[to] = true;
                    frames.push((to, 0));
                } else if on_stack[to] {
                    low[node] = low[node].min(index[to]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(parent, _)) = frames.last() {
                low[parent] = low[parent].min(low[node]);
            }
            if low[node] == index[node] {
                let mut component = Vec::new();
                while let Some(member) = stack.pop() {
                    on_stack[member] = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                components.push(component);
            }
        }
    }
    components
}

/// (TC-697): the timed claim automaton of the negation answers to
/// the evaluator. For random timed-profile formulas over `p` and `q` that
/// nest `eventually`, `always`, `until`, `release` and past operators with
/// intervals of every shape at every depth, on random timed lassos of
/// length at most 6 with stamps in steps of 1/4 ms, the automaton accepts a
/// lasso exactly when the evaluator returns `false` on it. At least 40 of
/// the 200 formulas start an interval operator at many positions with an
/// interval not from a closed 0, read by bounded copies; a formula refused
/// is one with a punctual interval started at many positions.
#[trace("TC-697")]
#[test]
fn the_timed_claim_automaton_agrees_with_the_evaluator_on_random_lassos() {
    let mut stream = Stream(0x9e37_79b9_7f4a_7c15);
    let (mut formulas, mut held, mut violated) = (0, 0, 0);
    let (mut copies, mut refused) = (0, 0);
    while formulas < 200 {
        let body = random_formula(&mut stream, 3);
        if ![
            "eventually",
            "always",
            "until",
            "release",
            "once",
            "historically",
            "since",
        ]
        .iter()
        .any(|operator| body.contains(operator))
        {
            continue;
        }
        let fixture = timed(&body);
        let mut claim = match TimedClaim::new(
            &fixture.clause,
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        ) {
            Ok(claim) => claim,
            Err(TimedClaimError::Automaton(AutomatonError::ProfileNotTranslated { .. })) => {
                continue
            }
            Err(TimedClaimError::Automaton(AutomatonError::RepeatedPunctualInterval)) => {
                assert!(body.contains("[1 ms, 1 ms]"), "{body}");
                refused += 1;
                continue;
            }
            Err(why) => panic!("{body}: {why}"),
        };
        formulas += 1;
        copies += usize::from(claim.clock_count() > intervals_in(&body));
        let atom_levels = levels_of(&fixture, claim.atoms());
        for _ in 0..80 {
            let length = usize::try_from(stream.below(6) + 1).expect("small");
            let loop_start = usize::try_from(stream.below(length as u64)).expect("small");
            let mut stamps = vec![0_u64];
            for _ in 1..length {
                let last = *stamps.last().expect("a stamp");
                stamps.push(last + stream.below(5));
            }
            let period = stamps[length - 1] - stamps[loop_start] + 1 + stream.below(4);
            let levels: Vec<i64> = (0..length)
                .map(|_| i64::try_from(stream.below(3)).expect("small"))
                .collect();
            let word: Vec<Letter> = levels
                .iter()
                .map(|level| letter_of(&atom_levels, *level))
                .collect();
            let trace = TimedTrace::lasso(
                stamps.iter().copied().map(quarters).collect(),
                u64::try_from(loop_start).expect("small"),
                quarters(period),
                &crate::ctx(),
            )
            .expect("a timed lasso");
            let mut letters = Levels {
                fixture: &fixture,
                levels: levels.clone(),
                undefined_at: None,
            };
            let outcome = evaluate_timed_at(
                &fixture.clause,
                &trace,
                TemporalPosition::new(0),
                &mut letters,
                &mut crate::ctx(),
            )
            .expect("the lasso is readable");
            let refuted = match outcome {
                TemporalOutcome::Holds => false,
                TemporalOutcome::Violated { .. } => true,
                other => panic!("{body}: {other:?}"),
            };
            assert_eq!(
                claim_accepts(&mut claim, &stamps, &word, loop_start, period),
                refuted,
                "{body} over stamps {stamps:?} (quarters), levels {levels:?}, loop to \
                 {loop_start} after {period}"
            );
            held += usize::from(!refuted);
            violated += usize::from(refuted);
        }
    }
    assert!(
        held > 100 && violated > 100,
        "{held} held, {violated} violated"
    );
    assert!(copies >= 40, "{copies} formulas read by bounded copies");
    assert!(refused > 0, "no repeated punctual interval drawn");
}

/// FR-242-AC-1 (TC-697): tied timestamp positions remain ordered samples.
/// The timed claim automaton and TemporalTrace receive the same stamps and
/// letters, including two events at 1 ms, and agree for both a witness and a
/// refuted eventuality on the lasso.
#[trace("TC-697", "FR-242-AC-1")]
#[test]
fn the_timed_claim_automaton_agrees_on_a_tied_timestamp_lasso() {
    let oracle: serde_json::Value =
        serde_json::from_str(include_str!("../fixtures/ir-1783-temporal-oracle.json"))
            .expect("the published IR-1783 oracle vectors are valid JSON");
    let tied = &oracle["tied_timestamp_lasso"];
    let body = tied["body"].as_str().expect("a formula");
    let fixture = timed(body);
    let stamps: Vec<u64> = tied["stamps_quarters_ms"]
        .as_array()
        .expect("timestamp vector")
        .iter()
        .map(|stamp| stamp.as_u64().expect("an integer stamp"))
        .collect();
    let loop_start = usize::try_from(tied["loop_start"].as_u64().expect("loop start"))
        .expect("small loop start");
    let period = tied["period_quarters_ms"]
        .as_u64()
        .expect("period quarters");

    for level_vector in tied["levels"].as_array().expect("level vectors") {
        let levels: Vec<i64> = level_vector
            .as_array()
            .expect("one level vector")
            .iter()
            .map(|level| level.as_i64().expect("an integer level"))
            .collect();
        let mut claim = TimedClaim::new(
            &fixture.clause,
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("the tied-time clause translates");
        let atom_levels = levels_of(&fixture, claim.atoms());
        let word: Vec<Letter> = levels
            .iter()
            .map(|level| letter_of(&atom_levels, *level))
            .collect();
        let trace = TimedTrace::lasso(
            stamps.iter().copied().map(quarters).collect(),
            u64::try_from(loop_start).expect("small loop index"),
            quarters(period),
            &crate::ctx(),
        )
        .expect("the tied-time lasso admits");
        let mut letters = Levels {
            fixture: &fixture,
            levels: levels.to_vec(),
            undefined_at: None,
        };
        let outcome = evaluate_timed_at(
            &fixture.clause,
            &trace,
            TemporalPosition::new(0),
            &mut letters,
            &mut crate::ctx(),
        )
        .expect("the tied-time lasso is readable");
        let refuted = matches!(&outcome, TemporalOutcome::Violated { .. });
        assert!(
            refuted || matches!(&outcome, TemporalOutcome::Holds),
            "{body}: {outcome:?}"
        );
        assert_eq!(
            claim_accepts(&mut claim, &stamps, &word, loop_start, period),
            refuted,
            "{body} on tied stamps {stamps:?} with levels {levels:?}"
        );
    }
}

/// (TC-697): MightyL's bounded copies, form by form. For an
/// interval operator the negation starts at many positions with an
/// interval not from a closed 0 (`eventually` and `always` from a positive
/// lower end, narrow and wide, and from an open 0; `once` read at every
/// position), on 1,000 random timed lassos (20 for the ten-clock
/// `[2 ms, 3 ms)` and `always(1 ms, 2 ms)`) with stamps in steps of 1/4 ms and length at most 8, the automaton accepts exactly the lassos on which
/// the evaluator returns `false`; each form needs more clocks than one per
/// operator. A punctual interval started at many positions is refused.
#[trace("TC-697")]
#[test]
fn the_repeated_interval_forms_agree_with_the_evaluator() {
    let mut stream = Stream(0x0dd5_eed5_1234_5678);
    // The capacity-5 form, `[2 ms, 3 ms)` started at many positions with
    // ten clocks, and `always(1 ms, 2 ms)`, read fewer lassos: their run graphs
    // are the largest, a lasso taking seconds, and twenty already start the
    // copies at many positions.
    for (body, lassos) in [
        ("eventually always[1 ms, 2 ms] holds(c.level = 2)", 1_000),
        ("eventually always[2 ms, 3 ms) holds(c.level = 2)", 20),
        ("eventually always (0 ms, 1 ms] holds(c.level = 2)", 1_000),
        ("eventually always (holds(c.level = 1) implies eventually[1 ms, 2 ms] holds(c.level = 2))", 1_000),
        ("eventually always (holds(c.level = 1) implies eventually(0 ms, 1 ms) holds(c.level = 2))", 1_000),
        ("always (holds(c.level = 2) implies once[1 ms, 2 ms] holds(c.level = 1))", 1_000),
        ("always (holds(c.level = 2) implies (holds(c.level = 1) since(1 ms, 2 ms] holds(c.level = 2)))", 1_000),
        // Forced starts, which pin a `release` block's `m + 1` copies and
        // an `until`'s `2m + 1`, and the both-open `floor + 1`. The
        // ten-clock `always(1 ms, 2 ms)` and `always[2 ms, 3 ms]` forced
        // starts take minutes per hundred lassos and pin no bound these
        // forms leave free.
        ("eventually (holds(c.level = 1) and eventually[1 ms, 2 ms] holds(c.level = 2))", 1_000),
        ("eventually (holds(c.level = 1) and eventually(1 ms, 2 ms) holds(c.level = 2))", 1_000),
        ("eventually (holds(c.level = 1) and eventually[2 ms, 3 ms] holds(c.level = 2))", 500),
        ("eventually (holds(c.level = 1) and always[1 ms, 2 ms] holds(c.level = 2))", 500),
        ("eventually always(1 ms, 2 ms) holds(c.level = 2)", 20),
    ] {
        let fixture = timed(body);
        let mut claim = TimedClaim::new(&fixture.clause, 1 << 20, crate::shared_bounds(), &crate::builder()).expect("the clause translates");
        assert!(claim.clock_count() > intervals_in(body), "{body}");
        let atom_levels = levels_of(&fixture, claim.atoms());
        let (mut held, mut violated) = (0, 0);
        for _ in 0..lassos {
            let length = usize::try_from(stream.below(8) + 1).expect("small");
            let loop_start = usize::try_from(stream.below(length as u64)).expect("small");
            let mut stamps = vec![0_u64];
            for _ in 1..length {
                let last = *stamps.last().expect("a stamp");
                stamps.push(last + stream.below(4));
            }
            let period = stamps[length - 1] - stamps[loop_start] + 1 + stream.below(4);
            let levels: Vec<i64> = (0..length)
                .map(|_| i64::try_from(stream.below(3)).expect("small"))
                .collect();
            let word: Vec<Letter> = levels
                .iter()
                .map(|level| letter_of(&atom_levels, *level))
                .collect();
            let trace = TimedTrace::lasso(
                stamps.iter().copied().map(quarters).collect(),
                u64::try_from(loop_start).expect("small"),
                quarters(period),
                &crate::ctx(),
            )
            .expect("a timed lasso");
            let mut letters = Levels {
                fixture: &fixture,
                levels: levels.clone(),
                undefined_at: None,
            };
            let refuted = match evaluate_timed_at(
                &fixture.clause,
                &trace,
                TemporalPosition::new(0),
                &mut letters,
                &mut crate::ctx(),
            )
            .expect("the lasso is readable")
            {
                TemporalOutcome::Holds => false,
                TemporalOutcome::Violated { .. } => true,
                other => panic!("{body}: {other:?}"),
            };
            assert_eq!(
                claim_accepts(&mut claim, &stamps, &word, loop_start, period),
                refuted,
                "{body} over stamps {stamps:?} (quarters), levels {levels:?}, loop to \
                 {loop_start} after {period}"
            );
            held += usize::from(!refuted);
            violated += usize::from(refuted);
        }
        assert!(
            held > 0 && violated > 0,
            "{body}: {held} held, {violated} violated"
        );
    }
    for body in [
        "eventually always[1 ms, 1 ms] holds(c.level = 2)",
        "eventually (holds(c.level = 2) and once[1 ms, 1 ms] holds(c.level = 1))",
    ] {
        assert_eq!(
            TimedClaim::new(
                &timed(body).clause,
                1 << 20,
                crate::shared_bounds(),
                &crate::builder()
            )
            .err(),
            Some(TimedClaimError::Automaton(
                AutomatonError::RepeatedPunctualInterval
            )),
            "{body}"
        );
    }
    // More clocks than the construction builds: `[32 ms, 33 ms]` started
    // at many positions takes 65 `until` blocks of two clocks, and
    // `[100 ms, 101 ms]` is refused before its copies are counted, naming
    // the lower bound of two clocks for each of its at least 100 blocks.
    for (body, clocks) in [
        ("eventually always[32 ms, 33 ms] holds(c.level = 2)", 130),
        ("eventually always[100 ms, 101 ms] holds(c.level = 2)", 200),
    ] {
        assert_eq!(
            TimedClaim::new(
                &timed(body).clause,
                1 << 20,
                crate::shared_bounds(),
                &crate::builder()
            )
            .err(),
            Some(TimedClaimError::Automaton(AutomatonError::ClockLimit {
                clocks,
                limit: 64
            })),
            "{body}"
        );
    }
}

/// FR-242-AC-1 (TC-697): for each of `eventually[0 ms, 3 ms] holds(q)`,
/// `eventually[0 ms, 3 ms) holds(q)`, `holds(p) until(1 ms, 2 ms] holds(q)`
/// and `always (holds(p) implies eventually[0 ms, 2 ms] holds(q))`, on
/// 1,000 random timed lassos with stamps in steps of 1/4 ms and length at
/// most 8, the timed claim automaton of the negation accepts exactly the
/// lassos on which the evaluator returns `false`.
#[trace("TC-697", "FR-242-AC-1")]
#[test]
fn the_mitl_vectors_agree_with_the_evaluator() {
    let mut stream = Stream(0x5eed_1234_abcd_ef01);
    for body in [
        "eventually[0 ms, 3 ms] holds(c.level = 2)",
        "eventually[0 ms, 3 ms) holds(c.level = 2)",
        "holds(c.level = 1) until(1 ms, 2 ms] holds(c.level = 2)",
        "always (holds(c.level = 1) implies eventually[0 ms, 2 ms] holds(c.level = 2))",
    ] {
        let fixture = timed(body);
        let mut claim = TimedClaim::new(
            &fixture.clause,
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("the clause translates");
        let atom_levels = levels_of(&fixture, claim.atoms());
        let (mut held, mut violated) = (0, 0);
        for _ in 0..1_000 {
            let length = usize::try_from(stream.below(8) + 1).expect("small");
            let loop_start = usize::try_from(stream.below(length as u64)).expect("small");
            let mut stamps = vec![0_u64];
            for _ in 1..length {
                let last = *stamps.last().expect("a stamp");
                stamps.push(last + stream.below(5));
            }
            let period = stamps[length - 1] - stamps[loop_start] + 1 + stream.below(4);
            let levels: Vec<i64> = (0..length)
                .map(|_| i64::try_from(stream.below(3)).expect("small"))
                .collect();
            let word: Vec<Letter> = levels
                .iter()
                .map(|level| letter_of(&atom_levels, *level))
                .collect();
            let trace = TimedTrace::lasso(
                stamps.iter().copied().map(quarters).collect(),
                u64::try_from(loop_start).expect("small"),
                quarters(period),
                &crate::ctx(),
            )
            .expect("a timed lasso");
            let mut letters = Levels {
                fixture: &fixture,
                levels: levels.clone(),
                undefined_at: None,
            };
            let refuted = match evaluate_timed_at(
                &fixture.clause,
                &trace,
                TemporalPosition::new(0),
                &mut letters,
                &mut crate::ctx(),
            )
            .expect("the lasso is readable")
            {
                TemporalOutcome::Holds => false,
                TemporalOutcome::Violated { .. } => true,
                other => panic!("{body}: {other:?}"),
            };
            assert_eq!(
                claim_accepts(&mut claim, &stamps, &word, loop_start, period),
                refuted,
                "{body} over stamps {stamps:?} (quarters), levels {levels:?}, loop to \
                 {loop_start} after {period}"
            );
            held += usize::from(!refuted);
            violated += usize::from(refuted);
        }
        assert!(
            held > 0 && violated > 0,
            "{body}: {held} held, {violated} violated"
        );
    }
}

/// The level each atom of the letter reads, by atom.
fn levels_of(fixture: &Fixture, atoms: &[FormulaNodeId]) -> Vec<i64> {
    atoms
        .iter()
        .map(|node| {
            let Some(FormulaNode::Holds) =
                fixture.source_clause.formula().nodes().get(node.index())
            else {
                panic!("an atom is a holds atom");
            };
            let span = fixture
                .facts
                .atom_span(node.index())
                .expect("a holds atom has its source span");
            fixture.text[span.start..span.end]
                .strip_prefix("holds(c.level = ")
                .and_then(|rest| rest.strip_suffix(')'))
                .and_then(|level| level.parse().ok())
                .expect("a `holds(c.level = k)` atom")
        })
        .collect()
}

/// The letter of a position at `level`.
fn letter_of(atom_levels: &[i64], level: i64) -> Letter {
    atom_levels
        .iter()
        .enumerate()
        .filter(|(_, atom)| **atom == level)
        .fold(Letter::default(), |letter, (index, _)| {
            letter.with(Atom::new(index).expect("a small atom"))
        })
}

/// Whether the evaluator refutes `fixture`'s clause on the timed lasso of
/// `stamps` (quarters), `levels`, re-entering `loop_start` `period`
/// quarters after it: at position 0 under `on origin`; under `on each`, at
/// some position. The evaluator reads a position past the represented
/// trace at its settled loop copy, so the lasso is first written with its
/// loop unrolled, the same timed word with every earlier copy represented:
/// `12 / period + 2` copies, after which a past window of at most 3 ms (12
/// quarters) has settled.
fn evaluator_refutes(
    fixture: &Fixture,
    body: &str,
    stamps: &[u64],
    levels: &[i64],
    loop_start: usize,
    period: u64,
) -> bool {
    let each = matches!(
        fixture.source_clause.activation(),
        filament_checked::model::temporal::Activation::Each { .. }
    );
    let copies = if each { 12 / period + 2 } else { 0 };
    let (mut long_stamps, mut long_levels) = (stamps.to_vec(), levels.to_vec());
    for copy in 1..=copies {
        for at in loop_start..stamps.len() {
            long_stamps.push(stamps[at] + copy * period);
            long_levels.push(levels[at]);
        }
    }
    let long_start =
        loop_start + usize::try_from(copies).expect("small") * (stamps.len() - loop_start);
    let trace = TimedTrace::lasso(
        long_stamps.iter().copied().map(quarters).collect(),
        u64::try_from(long_start).expect("small"),
        quarters(period),
        &crate::ctx(),
    )
    .expect("a timed lasso");
    let mut letters = Levels {
        fixture,
        levels: long_levels.clone(),
        undefined_at: None,
    };
    let last = if each { long_stamps.len() } else { 1 };
    (0..last).any(|position| {
        match evaluate_timed_at(
            &fixture.clause,
            &trace,
            TemporalPosition::new(u64::try_from(position).expect("small")),
            &mut letters,
            &mut crate::ctx(),
        )
        .expect("the lasso is readable")
        {
            TemporalOutcome::Holds => false,
            TemporalOutcome::Violated { .. } => true,
            other => panic!("{body} at {position}: {other:?}"),
        }
    })
}

/// The automaton of `fixture` against the evaluator on `lassos` random
/// lassos of length at most `max_length`, as [`evaluator_refutes`] reads
/// them: the numbers held and violated.
fn agreement(
    fixture: &Fixture,
    body: &str,
    stream: &mut Stream,
    lassos: usize,
    max_length: u64,
) -> (usize, usize) {
    let mut claim = TimedClaim::new(
        &fixture.clause,
        1 << 20,
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the clause translates");
    let atom_levels = levels_of(fixture, claim.atoms());
    let (mut held, mut violated) = (0, 0);
    for _ in 0..lassos {
        let length = usize::try_from(stream.below(max_length) + 1).expect("small");
        let loop_start = usize::try_from(stream.below(length as u64)).expect("small");
        let mut stamps = vec![0_u64];
        for _ in 1..length {
            let last = *stamps.last().expect("a stamp");
            stamps.push(last + stream.below(5));
        }
        let period = stamps[length - 1] - stamps[loop_start] + 1 + stream.below(4);
        let levels: Vec<i64> = (0..length)
            .map(|_| i64::try_from(stream.below(3)).expect("small"))
            .collect();
        let word: Vec<Letter> = levels
            .iter()
            .map(|level| letter_of(&atom_levels, *level))
            .collect();
        let refuted = evaluator_refutes(fixture, body, &stamps, &levels, loop_start, period);
        assert_eq!(
            claim_accepts(&mut claim, &stamps, &word, loop_start, period),
            refuted,
            "{body} over stamps {stamps:?} (quarters), levels {levels:?}, loop to \
             {loop_start} after {period}"
        );
        held += usize::from(!refuted);
        violated += usize::from(refuted);
    }
    (held, violated)
}

/// (TC-697, SR-1650002 FND-001): the one-clock subsumption rules,
/// read where they decide. The negation of `eventually (p and
/// eventually[0 ms, 1 ms] q)` restarts `always[0, 1]` at every `p`, kept
/// once by the newer start; that of `eventually (p and (p until[0 ms,
/// 1 ms] q))` restarts `release[0, 1]` alike; that of `eventually (p and
/// always[0 ms, 1 ms] not q)` restarts `eventually[0, 1]`, kept by the older.
/// Under `on origin` and `on each`, on 1,000 random timed lassos each, the
/// automaton accepts exactly where the evaluator refutes the clause.
/// Keeping the older `release` instead fails the first two at once.
#[trace("TC-697")]
#[test]
fn the_subsumption_rules_answer_to_the_evaluator() {
    let mut stream = Stream(0x1650_5ab5_0000_0001);
    for activation in ["on origin", "on each (q: M::Counter)"] {
        for body in [
            "eventually (holds(c.level = 1) and eventually[0 ms, 1 ms] holds(c.level = 2))",
            "eventually (holds(c.level = 1) and \
             (holds(c.level = 1) until[0 ms, 1 ms] holds(c.level = 2)))",
            "eventually (holds(c.level = 1) and always[0 ms, 1 ms] not holds(c.level = 2))",
        ] {
            let fixture = timed_on(activation, body);
            let (held, violated) = agreement(&fixture, body, &mut stream, 1_000, 8);
            assert!(
                held > 0 && violated > 0,
                "{activation} {body}: {held} held, {violated} violated"
            );
        }
    }
}

/// (TC-697, SR-1650002 FND-004): the agreement test under `on
/// each`, where every operator is read below the activating `until`. For
/// 100 random formulas, on 40 random timed lassos each, the automaton
/// accepts exactly where the evaluator refutes the clause at some position.
#[trace("TC-697")]
#[test]
fn the_timed_claim_automaton_agrees_under_each_activation() {
    let mut stream = Stream(0x1650_eac4_0000_0002);
    let (mut formulas, mut held, mut violated) = (0, 0, 0);
    while formulas < 100 {
        let body = random_formula(&mut stream, 3);
        let fixture = timed_on("on each (q: M::Counter)", &body);
        match TimedClaim::new(
            &fixture.clause,
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        ) {
            Ok(_) => {}
            Err(TimedClaimError::Automaton(
                AutomatonError::ProfileNotTranslated { .. }
                | AutomatonError::RepeatedPunctualInterval,
            )) => continue,
            Err(why) => panic!("{body}: {why}"),
        }
        formulas += 1;
        let (more_held, more_violated) = agreement(&fixture, &body, &mut stream, 40, 6);
        held += more_held;
        violated += more_violated;
    }
    assert!(
        held > 50 && violated > 50,
        "{held} held, {violated} violated"
    );
}

/// (FR-251-AC-34): a timed interval with a lower bound and no upper
/// bound reads every stamp difference from the lower bound on. With `p`
/// (`c.level = 1`) at stamp 0 only, `once[5 ms, *] holds(p)` is false at 4 ms,
/// where the witness is too near, and true at 6 ms, the batch verdicts the
/// monitor's `indeterminate` at 4000 us and `true` at 6000 us refine. An
/// open lower end excludes the stamp at the bound itself.
#[trace("TC-2623")]
#[test]
fn a_timed_interval_with_no_upper_bound_reads_every_difference_from_its_lower_bound() {
    let once = "once[5 ms, *] holds(c.level = 1)";
    let (stamps, levels) = ([0, 4, 6], [1, 0, 0]);
    assert_violated(at(once, &stamps, &levels, 1), 1);
    assert_holds(at(once, &stamps, &levels, 2));
    let open = "once(6 ms, *) holds(c.level = 1)";
    assert_violated(at(open, &[0, 6], &[1, 0], 1), 1);
    assert_holds(at(open, &[0, 7], &[1, 0], 1));
    // `[0 ms, *]` is the operator written with no interval.
    // Both include the true observation at stamp 0.
    assert_holds(at("once[0 ms, *] holds(c.level = 1)", &stamps, &levels, 2));
    assert_holds(at("once holds(c.level = 1)", &stamps, &levels, 2));
    let eventually = "eventually[2 ms, *] holds(c.level = 2)";
    assert_holds(at(eventually, &[0, 1, 3], &[0, 2, 2], 0));
    assert_pending(at(eventually, &[0, 1, 3], &[0, 2, 0], 0));
}

/// FR-1034-AC-1 (TC-2969): an interval with a lower bound and no upper
/// bound translates to the lower-bound-only component, never refused
/// `OpenTimedInterval` or `ClockLimit`, and on 1,000 random timed lassos per
/// formula the automaton accepts exactly where the evaluator refutes.
#[trace("TC-2969", "FR-1034-AC-1")]
#[test]
fn an_open_upper_interval_automaton_agrees_with_the_evaluator() {
    let mut stream = Stream(0x2408_0e2e_0000_0001);
    let (mut held, mut violated) = (0, 0);
    for body in [
        "eventually[1 ms, *] holds(c.level = 2)",
        "always (holds(c.level = 1) implies eventually[1 ms, *] holds(c.level = 2))",
        "holds(c.level = 1) until(1 ms, *] holds(c.level = 2)",
        "eventually always[1 ms, *] holds(c.level = 2)",
        "always (holds(c.level = 2) implies once[1 ms, *] holds(c.level = 1))",
        "eventually (holds(c.level = 2) and \
         (holds(c.level = 1) since(1 ms, *] holds(c.level = 0)))",
    ] {
        let fixture = timed(body);
        let (h, v) = agreement(&fixture, body, &mut stream, 1_000, 8);
        held += h;
        violated += v;
    }
    assert!(held > 0 && violated > 0, "{held} held, {violated} violated");
}

/// FR-1034-AC-2 (TC-2969): one clock per `[q, *]` operator, however many
/// positions start it, whose only constant is the lower bound.
#[trace("TC-2969", "FR-1034-AC-2")]
#[test]
fn an_open_upper_interval_takes_one_clock_with_its_lower_bound() {
    for body in [
        "always (holds(c.level = 1) implies eventually[2 ms, *] holds(c.level = 2))",
        "eventually always[2 ms, *] holds(c.level = 2)",
        "eventually (holds(c.level = 2) and once[2 ms, *] holds(c.level = 1))",
    ] {
        let claim = TimedClaim::new(
            &timed(body).clause,
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .unwrap_or_else(|why| panic!("{body}: {why}"));
        assert_eq!(claim.clock_count(), 1, "{body}");
        assert_eq!(
            claim
                .constants(crate::shared_bounds(), &crate::builder())
                .expect("admitted constants"),
            vec![ms(2)],
            "{body}"
        );
        assert_eq!(
            claim
                .all_constants(crate::shared_bounds(), &crate::builder())
                .expect("admitted constants"),
            vec![ms(2)],
            "{body}"
        );
    }
}

/// FR-1034-AC-4 (TC-2980): the acceptance set of `until[q, *]` is fulfilled
/// where the operator is kept pending at a position holding both its guard
/// and its witness. With `p` and `r` true at every position of a
/// time-divergent lasso, `always (p implies eventually[1 ms, *] r)` holds
/// and the automaton does not accept; with `r` never true the operator is
/// never discharged and the automaton accepts.
#[trace("TC-2980", "FR-1034-AC-4")]
#[test]
fn an_open_upper_until_kept_pending_with_its_witness_is_fulfilled() {
    // Stamps 0 ms and 0.5 ms (in quarters), both level 1, re-entering
    // position 0 1 ms after it: every gap is below 1 ms, so the claim is
    // fulfilled only where the operator is kept pending with its witness.
    let (stamps, levels, loop_start, period) = ([0_u64, 2], [1_i64, 1], 0, 4);
    for (body, refuted) in [
        (
            "always (holds(c.level = 1) implies eventually[1 ms, *] holds(c.level = 1))",
            false,
        ),
        (
            "always (holds(c.level = 1) implies eventually[1 ms, *] holds(c.level = 2))",
            true,
        ),
    ] {
        let fixture = timed(body);
        let mut claim = TimedClaim::new(
            &fixture.clause,
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .unwrap_or_else(|why| panic!("{body}: {why}"));
        let atom_levels = levels_of(&fixture, claim.atoms());
        let word: Vec<Letter> = levels
            .iter()
            .map(|level| letter_of(&atom_levels, *level))
            .collect();
        assert_eq!(
            evaluator_refutes(&fixture, body, &stamps, &levels, loop_start, period),
            refuted,
            "{body}: the evaluator"
        );
        assert_eq!(
            claim_accepts(&mut claim, &stamps, &word, loop_start, period),
            refuted,
            "{body}: the automaton"
        );
    }
}
