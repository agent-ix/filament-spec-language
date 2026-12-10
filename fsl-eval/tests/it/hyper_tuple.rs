// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-175 (TC-600): the layer-5 evaluator reads a hyper body over a tuple of
//! behaviours in lockstep. FR-178 (TC-603): it reads one three-valued over a
//! tuple of projected prefixes.
//!
//! Each clause is real complete-V1 source taken through S1, S2, the assembler
//! and the hyper check (FR-172). The `holds` conditions are checked nodes
//! (FR-487); these tests' letter still reads each atom from its source text
//! over the components' observations, as it did before the lowering.

use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, CancelCause, LimitKind, Meter, ScalarLimits, Undefined};
use fsl_eval::smt::{MonitorTable, SmtEncodingLimits};
use fsl_eval::temporal::{
    evaluate_projected_prefix, evaluate_tuple, AtomReading, ComponentPosition, ComponentTrace,
    LetterStop, TemporalOutcome, TemporalPosition, TemporalRefusal, TupleLetters, UndefinedCause,
};
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::SourceIdentity;
use fsl_semantics::check::{
    check_hyper_clauses, CheckCause, CheckedHyper, PackageDeclarations,
    SCALAR_LIMITS_UNLIMITED,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::value::{admit_integer_division, DefinitionRole};
use ix_trace_rs::trace;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use crate::model_simulation::{acquire, counters_document, increment, PACKAGE};

const INFINITE: &str = "filament.temporal.infinite-trace/v1";

/// A unit over the `test/counters` model `M` with one infinite-trace hyper
/// clause `H` over two traces `a` and `b` of `M`, and its checked clause.
struct Fixture {
    text: String,
    clause: filament_checked::model::hyper::CheckedHyperClause,
    facts: fsl_semantics::source::HyperClauseFacts,
}

impl Fixture {
    /// The source text of the `holds(..)` atom at arena index `index`. The
    /// provider hyper clause carries no spans, so the atom's ordinal among
    /// the formula's holds atoms picks the same occurrence in the source.
    fn holds_text(&self, index: usize) -> &str {
        let nodes = self.clause.formula().nodes();
        assert!(
            matches!(nodes.get(index), Some(FormulaNode::Holds)),
            "the letter reads only holds atoms"
        );
        let ordinal = nodes[..index]
            .iter()
            .filter(|node| matches!(node, FormulaNode::Holds))
            .count();
        let mut found = 0;
        let mut from = 0;
        while let Some(offset) = self.text[from..].find("holds(") {
            let start = from + offset;
            let mut depth = 0_usize;
            let mut end = start;
            for (at, ch) in self.text[start..].char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 {
                            end = start + at + 1;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if found == ordinal {
                return &self.text[start..end];
            }
            found += 1;
            from = end;
        }
        panic!("no holds atom number {ordinal} in the source");
    }
}

fn fixture(body: &str) -> Fixture {
    fixture_with(vec![increment()], "", body)
}

/// [`fixture`] over a model that declares `operations`, with `alignment`
/// (`align skip {...}` or empty) after the second trace variable.
fn fixture_with(operations: Vec<serde_json::Value>, alignment: &str, body: &str) -> Fixture {
    let (text, package) = fixture_package(operations, alignment, body);
    let mut checked = check_hyper_clauses(&package);
    let clause = match checked.pop() {
        Some(Ok(CheckedHyper::Behaviours(clause))) if checked.is_empty() => (*clause),
        other => panic!("{body}: one checked hyper clause, not {other:?}"),
    };
    let (clause, facts) = clause;
    Fixture {
        text,
        clause,
        facts,
    }
}

fn fixture_package(
    operations: Vec<serde_json::Value>,
    alignment: &str,
    body: &str,
) -> (String, PackageDeclarations) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let document = counters_document(operations, false);
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile inf = \"{INFINITE}\";\n\
         model M = \"{PACKAGE}\";\n\
         function Noop using v(): Boolean pure {{ true }}\n\
         hyper H using inf over behaviours (c: M::Counter) \
         forall trace a of M forall trace b of M {alignment} {{ {body} }}\n",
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
    )
    .expect("the model selection admits");
    let mut package = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        models,
        Vec::new(),
    )
    .expect("the unit assembles");
    // `mod` reads truncating integer division.
    package.integer_division = Some(
        admit_integer_division(
            &[DefinitionRole::IntegerDivisionTruncating.reference()],
            None,
        )
        .expect("the division profile admits"),
    );
    (text, package)
}

fn assert_division_refused(body: &str, divisor: &str) {
    assert_division_refused_with("", body, divisor);
}

fn assert_division_refused_with(alignment: &str, body: &str, divisor: &str) {
    let operations = if alignment.is_empty() {
        vec![increment()]
    } else {
        vec![increment(), acquire()]
    };
    let (text, package) = fixture_package(operations, alignment, body);
    let mut checked = check_hyper_clauses(&package);
    let refusal = match checked.pop() {
        Some(Err(StageFailure::Refused(refusal))) if checked.is_empty() => refusal,
        Some(Err(StageFailure::RefusedWithPayload(refusal, _))) if checked.is_empty() => *refusal,
        other => panic!("{body}: expected one S3 refusal, got {other:?}"),
    };

    assert_eq!(refusal.cause.code().as_str(), "undefined_expression");
    assert_eq!(refusal.cause.cause(), Some("unproved-nonzero"));
    let span = match &*refusal.cause {
        CheckCause::Hyper(cause) => cause.span().expect("the refusal has an expression span"),
        other => panic!("expected a hyper refusal, got {other:?}"),
    };
    assert_eq!(
        &text[span.start as usize..span.end as usize],
        divisor,
        "the refusal is located at the divisor"
    );
}

/// A letter over one observation sequence per component, indexed by the
/// component's own position. It reads `holds(c.value @ x = c.value @ y)` and
/// `holds(c.value @ x = k)`, and records the joint positions and the stutter
/// flags it was given.
struct Letters<'a> {
    fixture: &'a Fixture,
    observations: Vec<Vec<i64>>,
    joints: Vec<u64>,
    reads: Vec<(FormulaNodeId, u64)>,
    stutters: Vec<(u64, Vec<bool>)>,
}

impl<'a> Letters<'a> {
    fn new(fixture: &'a Fixture, observations: Vec<Vec<i64>>) -> Self {
        Self {
            fixture,
            observations,
            joints: Vec::new(),
            reads: Vec::new(),
            stutters: Vec::new(),
        }
    }

    fn component(name: &str) -> usize {
        match name {
            "a" => 0,
            "b" => 1,
            other => panic!("unmodelled trace variable {other}"),
        }
    }
}

impl TupleLetters for Letters<'_> {
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        joint: TemporalPosition,
        components: &[ComponentPosition],
        _meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        self.joints.push(joint.index());
        self.reads.push((atom, joint.index()));
        self.stutters.push((
            joint.index(),
            components.iter().map(|c| c.stutter).collect(),
        ));
        let text = self.fixture.holds_text(atom.index());
        let inner = text
            .strip_prefix("holds(")
            .and_then(|rest| rest.strip_suffix(')'))
            .expect("a holds atom");
        let words: Vec<&str> = inner.split_whitespace().collect();
        let read = |name: &str| {
            let index = Self::component(name);
            let position =
                usize::try_from(components[index].position.index()).expect("a small position");
            self.observations[index][position]
        };
        let holds = match words.as_slice() {
            ["c.value", "@", x, "=", "c.value", "@", y] => read(x) == read(y),
            ["1", "mod", "c.value", "@", x, "=", k] => {
                let divisor = read(x);
                if divisor == 0 {
                    return Ok(AtomReading::Undefined(UndefinedCause::Kernel(
                        Undefined::DivisionByZero,
                    )));
                }
                1 % divisor == k.parse::<i64>().expect("an integer")
            }
            ["c.value", "@", x, "=", k] => read(x) == k.parse::<i64>().expect("an integer"),
            other => panic!("unmodelled atom {other:?}"),
        };
        Ok(if holds {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }
}

const ALWAYS_EQUAL: &str = "always holds(c.value @ a = c.value @ b)";

fn run<'a>(
    fixture: &'a Fixture,
    components: &[ComponentTrace],
    observations: Vec<Vec<i64>>,
) -> (TemporalOutcome, Letters<'a>) {
    let mut letters = Letters::new(fixture, observations);
    let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
    let outcome = evaluate_tuple(&fixture.clause, components, &mut letters, &mut meter)
        .expect("the tuple is readable");
    (outcome, letters)
}

fn violated(index: u64) -> TemporalOutcome {
    TemporalOutcome::Violated {
        at: TemporalPosition::new(index),
    }
}

/// Compare only the complete decisions these fixtures admit; typed stops fail.
fn assert_decision(actual: &TemporalOutcome, expected: &TemporalOutcome) {
    match (actual, expected) {
        (TemporalOutcome::Holds, TemporalOutcome::Holds)
        | (TemporalOutcome::Pending, TemporalOutcome::Pending) => {}
        (TemporalOutcome::Violated { at: actual }, TemporalOutcome::Violated { at: expected }) => {
            assert_eq!(actual, expected);
        }
        _ => panic!("expected {expected:?}, got {actual:?}"),
    }
}

fn lasso(prefix: u64, loop_len: u64) -> ComponentTrace {
    ComponentTrace::Lasso { prefix, loop_len }
}

/// ADR-023 section 8: the vault `V`, an object with a secret `h` and a public
/// output `l`, and the `step(i)` operation under its two post clauses. The
/// tuple evaluator takes the traces' observations, so the test drives the
/// vault's transition relation to produce them; the counters model's `value`
/// stands for `l`, the observation the clause reads.
#[derive(Clone, Copy)]
enum Vault {
    /// `self.l = (i + self.h) mod 2`.
    Leaky,
    /// `self.l = i`.
    Secure,
}

impl Vault {
    /// The state `(h, l)` after `step(input)` from `(h, _)`.
    fn step(self, (h, _): (i64, i64), input: i64) -> (i64, i64) {
        match self {
            Self::Leaky => (h, (input + h) % 2),
            Self::Secure => (h, input),
        }
    }

    /// The `l` observations of the behaviour from `initial` taking `step(0)`
    /// at every joint step, up to and including its loop entry position.
    fn observations(self, initial: (i64, i64), positions: usize) -> Vec<i64> {
        let mut state = initial;
        let mut seen = vec![state.1];
        for _ in 1..positions {
            state = self.step(state, 0);
            seen.push(state.1);
        }
        seen
    }
}

/// FR-175-AC-1: ADR-023 section 8.1's leaky counterexample, `a` from `(0, 0)`
/// and `b` from `(1, 0)` each taking `step(0)` with loop entry 1, is `false`
/// at joint position 1; the same pair over the secure model is `true`.
#[trace("TC-600", "FR-175-AC-1")]
#[test]
fn the_vault_pair_is_false_at_joint_position_one_when_leaky_and_true_when_secure() {
    let fixture = fixture(ALWAYS_EQUAL);
    // Two positions, the second the loop entry: loop entry 1.
    let shape = [lasso(1, 1), lasso(1, 1)];
    let pair = |vault: Vault| vec![vault.observations((0, 0), 2), vault.observations((1, 0), 2)];
    assert_eq!(pair(Vault::Leaky), [vec![0, 0], vec![0, 1]]);
    let (leaky, _) = run(&fixture, &shape, pair(Vault::Leaky));
    assert_decision(&leaky, &violated(1));
    let (secure, _) = run(&fixture, &shape, pair(Vault::Secure));
    assert_decision(&secure, &TemporalOutcome::Holds);
}

/// FR-175-AC-2: a lasso with loop length 2 and one with loop length 3 are
/// read over a joint period of 6. Joint offsets 0..=2 pair equal outputs and
/// offset 3 pairs `a`'s second loop position with `b`'s first, so the body
/// is `false` at joint position 3 and `trace_position` names it. A reading
/// over the longer loop alone (period 3) would never reach offset 3.
#[trace("TC-600", "FR-175-AC-2")]
#[test]
fn a_tuple_of_two_and_three_position_loops_is_read_over_a_joint_period_of_six() {
    let fixture = fixture(ALWAYS_EQUAL);
    let shape = [lasso(0, 2), lasso(0, 3)];
    let (differing, _) = run(&fixture, &shape, vec![vec![0, 1], vec![0, 1, 0]]);
    assert_decision(&differing, &violated(3));
    // A difference at offset 2 is found at offset 2.
    let (earlier, _) = run(&fixture, &shape, vec![vec![0, 1], vec![0, 1, 2]]);
    assert_decision(&earlier, &violated(2));
    // Equal outputs hold and read exactly one period: joint positions 0..=5.
    let (equal, letters) = run(&fixture, &shape, vec![vec![5, 5], vec![5, 5, 5]]);
    assert_decision(&equal, &TemporalOutcome::Holds);
    assert_eq!(letters.joints, [0, 1, 2, 3, 4, 5]);
}

/// FR-175-AC-2: the joint stem is the longest component stem. `a` has a stem
/// of 3 and a loop of 2, `b` a loop of 3, so the joint stem is 3; joint
/// positions 0..=3 pair equal outputs and joint position 4 pairs `a`'s
/// second loop position (7) with `b`'s position 1 (1).
#[trace("TC-600", "FR-175-AC-2")]
#[test]
fn the_joint_stem_is_the_longest_component_stem() {
    let fixture = fixture(ALWAYS_EQUAL);
    let shape = [lasso(3, 2), lasso(0, 3)];
    let (differing, letters) = run(&fixture, &shape, vec![vec![0, 1, 2, 0, 7], vec![0, 1, 2]]);
    assert_decision(&differing, &violated(4));
    assert_eq!(letters.joints.iter().max(), Some(&8));
    let (equal, letters) = run(&fixture, &shape, vec![vec![5, 5, 5, 5, 5], vec![5, 5, 5]]);
    assert_decision(&equal, &TemporalOutcome::Holds);
    assert_eq!(letters.joints.iter().max(), Some(&8));
}

/// FR-175-AC-2: a past operator under `always` gives the same value at a loop
/// position and at its unrolled copy, so a tuple and the same behaviours
/// written with unrolled loops evaluate alike, `trace_position` included.
#[trace("TC-600", "FR-175-AC-2")]
#[test]
fn a_past_operator_gives_the_same_outcome_at_a_loop_position_and_its_unrolled_copy() {
    let past =
        fixture("always (holds(c.value @ a = 1) implies not once[2,2] holds(c.value @ b = 2))");
    let unrolled = |values: &[i64], times: usize| values.repeat(times);
    // The violation needs loop history: `a` reads 1 at joint position 2, two
    // joint steps after `b` read 2 at position 0, which is only so in the
    // second copy of a loop of length 2. Both encodings fix it at position 2.
    let compact = run(
        &past,
        &[lasso(0, 2), lasso(0, 2)],
        vec![vec![1, 0], vec![2, 0]],
    )
    .0;
    let twice = run(
        &past,
        &[lasso(0, 4), lasso(0, 4)],
        vec![unrolled(&[1, 0], 2), unrolled(&[2, 0], 2)],
    )
    .0;
    assert_decision(&compact, &violated(2));
    assert_decision(&compact, &twice);

    // The 2-and-3 pair against its common unrolling (4 and 6).
    for (a, b) in [
        (vec![1, 0], vec![2, 0, 0]),
        (vec![1, 0], vec![0, 0, 0]),
        (vec![0, 1], vec![2, 0, 3]),
    ] {
        let compact = run(
            &past,
            &[lasso(0, 2), lasso(0, 3)],
            vec![a.clone(), b.clone()],
        )
        .0;
        let twice = run(
            &past,
            &[lasso(0, 4), lasso(0, 6)],
            vec![unrolled(&a, 2), unrolled(&b, 2)],
        )
        .0;
        assert_decision(&compact, &twice);
    }
}

/// FR-175 "Work": one unit per (node, joint position) visit, whether the
/// tuple holds or is violated, so locating `trace_position` costs the caller
/// nothing more; and each atom is read once per represented joint position.
#[trace("TC-600")]
#[test]
fn locating_the_false_position_costs_no_more_work_than_the_evaluation() {
    let fixture = fixture(ALWAYS_EQUAL);
    let shape = [lasso(0, 8), lasso(0, 8)];
    let holding = vec![vec![5; 8], vec![5; 8]];
    let mut differing = holding.clone();
    differing[1][6] = 6;
    let consumed = |limits: ScalarLimits, values: Vec<Vec<i64>>| {
        let mut letters = Letters::new(&fixture, values);
        let mut meter = Meter::new(limits);
        let outcome =
            evaluate_tuple(&fixture.clause, &shape, &mut letters, &mut meter).expect("readable");
        (outcome, meter.consumed(LimitKind::WorkUnits), letters.reads)
    };
    let (held, held_work, _) = consumed(SCALAR_LIMITS_UNLIMITED, holding);
    assert_decision(&held, &TemporalOutcome::Holds);
    let (violated_outcome, work, reads) = consumed(SCALAR_LIMITS_UNLIMITED, differing.clone());
    assert_decision(&violated_outcome, &violated(6));
    assert_eq!(work, held_work);
    let distinct: std::collections::BTreeSet<_> = reads.iter().collect();
    assert_eq!(distinct.len(), reads.len());
    assert!(reads.iter().all(|(_, joint)| *joint < 8));
    let within = |work_units| ScalarLimits {
        work_units,
        ..SCALAR_LIMITS_UNLIMITED
    };
    // Headroom above what the evaluation needs still gives the verdict.
    assert_decision(
        &consumed(within(work + 2), differing.clone()).0,
        &violated(6),
    );
    let (short, _, _) = consumed(within(work - 1), differing);
    assert!(matches!(short, TemporalOutcome::Incomplete(_)), "{short:?}");
}

/// FR-276: the position search polls the caller's cancel handle, so a
/// cancellation after the evaluation's own charges stops the search with no
/// position.
#[trace("TC-600")]
#[test]
fn a_cancellation_during_the_position_search_stops_the_evaluation() {
    let fixture = fixture(ALWAYS_EQUAL);
    let shape = [lasso(0, 8), lasso(0, 8)];
    let mut values = vec![vec![5; 8], vec![5; 8]];
    values[1][6] = 6;
    // The charges the evaluation itself polls, with a handle that never trips.
    let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED).with_cancel(Cancel::new());
    let mut letters = Letters::new(&fixture, values.clone());
    evaluate_tuple(&fixture.clause, &shape, &mut letters, &mut meter).expect("readable");
    let own = meter.admission_count();

    // A handle that cancels at the first poll after those.
    let polls = Arc::new(AtomicU64::new(0));
    let handle: Arc<OnceLock<Cancel>> = Arc::new(OnceLock::new());
    let cancel = {
        let (polls, handle) = (polls.clone(), handle.clone());
        Cancel::observing(move || {
            if polls.fetch_add(1, Ordering::Relaxed) == own {
                if let Some(cancel) = handle.get() {
                    cancel.cancel(CancelCause::Deadline);
                }
            }
        })
    };
    handle.set(cancel.clone()).expect("set once");
    let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED).with_cancel(cancel.clone());
    let mut letters = Letters::new(&fixture, values);
    let outcome =
        evaluate_tuple(&fixture.clause, &shape, &mut letters, &mut meter).expect("readable");
    assert!(
        matches!(outcome, TemporalOutcome::Incomplete(_)),
        "{outcome:?}"
    );
    assert_eq!(cancel.tripped(), Some(CancelCause::Deadline));
}

/// A violation at the last unrolled position whose bounded-future part reads
/// beyond it: the position search runs past the unrolled length by the
/// body's future reach, so the compact and the unrolled encodings agree.
#[trace("TC-600", "FR-175-AC-2")]
#[test]
fn a_violation_at_the_last_unrolled_position_is_located_through_the_future_reach() {
    let fixture = fixture(
        "always ((holds(c.value @ a = 1) and once[2,2] holds(c.value @ b = 2)) \
         implies eventually[1,1] holds(c.value @ a = 1))",
    );
    let compact = run(
        &fixture,
        &[lasso(0, 2), lasso(0, 2)],
        vec![vec![0, 1], vec![0, 2]],
    )
    .0;
    let unrolled = run(
        &fixture,
        &[lasso(0, 4), lasso(0, 4)],
        vec![vec![0, 1, 0, 1], vec![0, 2, 0, 2]],
    )
    .0;
    assert_decision(&compact, &unrolled);
    assert_decision(&compact, &violated(4));
}

/// FR-175 "Outputs": a body that is undefined on the tuple is undefined at
/// the first joint position an atom is, with its cause.
#[trace("TC-600")]
#[test]
fn a_tuple_atom_with_an_unproved_divisor_is_refused_at_s3() {
    assert_division_refused("always holds(1 mod c.value @ a = 0)", "c.value @ a");
}

/// FR-175 covers lockstep only: a clause with `align skip` (FR-178) is read
/// over projected prefixes, and the lockstep evaluator refuses it for good.
#[trace("TC-600")]
#[test]
fn a_clause_with_align_skip_is_refused_in_lockstep() {
    let fixture = fixture_with(
        vec![increment(), acquire()],
        "align skip { M::Counter::acquire }",
        ALWAYS_EQUAL,
    );
    let mut letters = Letters::new(&fixture, vec![vec![0], vec![0]]);
    let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
    let refusal = evaluate_tuple(
        &fixture.clause,
        &[lasso(0, 1), lasso(0, 1)],
        &mut letters,
        &mut meter,
    )
    .expect_err("align skip is not lockstep");
    assert!(matches!(refusal, TemporalRefusal::AlignSkipNotLockstep));
    assert_eq!(
        refusal.catalog_code(),
        filament_semantic_value::catalog::CatalogCode::new(
            "unsupported_construct",
            "expression-form"
        )
    );
    assert_eq!(
        refusal.to_string(),
        "a clause with `align skip` is read over projected prefixes, not in lockstep"
    );
}

/// FR-175-AC-3: a component that ends at a terminal state reads its terminal
/// observation at every later joint position and takes the `stutter` step
/// there; an interval counts joint positions.
#[trace("TC-600", "FR-175-AC-3")]
#[test]
fn a_terminal_component_stutters_at_its_terminal_state_and_intervals_count_joint_positions() {
    let fixture = fixture(ALWAYS_EQUAL);
    // `a` ends at its terminal state (position 1, value 1); `b` loops over
    // three positions, so the joint behaviour runs to joint position 4. `a`
    // reads its terminal value 1 at every later joint position, so the pair
    // is equal throughout, and `a`'s step into joint positions 2 and 3 is the
    // stutter step.
    let shape = [ComponentTrace::Terminal { len: 2 }, lasso(0, 3)];
    let (outcome, letters) = run(&fixture, &shape, vec![vec![1, 1], vec![1, 1, 1]]);
    assert_decision(&outcome, &TemporalOutcome::Holds);
    assert_eq!(
        letters.stutters,
        [
            (0, vec![false, false]),
            (1, vec![false, false]),
            (2, vec![true, false]),
            (3, vec![true, false]),
            (4, vec![true, false]),
        ]
    );
    // The terminal observation is what `a` reads: a `b` that differs from it
    // at joint position 2 is false there.
    let (outcome, _) = run(&fixture, &shape, vec![vec![1, 1], vec![1, 1, 2]]);
    assert_decision(&outcome, &violated(2));

    // The other component has period 1: the joint stem is `a`'s stutter
    // position, so the flag is read there and at every later joint step.
    let (outcome, letters) = run(
        &fixture,
        &[ComponentTrace::Terminal { len: 2 }, lasso(0, 1)],
        vec![vec![1, 1], vec![1]],
    );
    assert_decision(&outcome, &TemporalOutcome::Holds);
    assert_eq!(
        letters.stutters,
        [
            (0, vec![false, false]),
            (1, vec![false, false]),
            (2, vec![true, false]),
        ]
    );

    let interval = self::fixture("eventually[0,2] holds(c.value @ a = 1)");
    let a_terminal = |len, values: Vec<i64>| {
        run(
            &interval,
            &[ComponentTrace::Terminal { len }, lasso(0, 1)],
            vec![values, vec![0]],
        )
        .0
    };
    // The 1 at joint position 2 is inside [0, 2]; at joint position 3 it is
    // not, and the `false` is fixed once position 2 is read.
    assert_decision(&a_terminal(3, vec![0, 0, 1]), &TemporalOutcome::Holds);
    assert_decision(&a_terminal(4, vec![0, 0, 0, 1]), &violated(2));
}

/// FR-175 "Inputs": one component per variable, none empty.
#[trace("TC-600")]
#[test]
fn a_tuple_of_the_wrong_size_or_with_an_empty_component_is_refused() {
    let fixture = fixture(ALWAYS_EQUAL);
    let mut letters = Letters::new(&fixture, vec![vec![0]]);
    let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
    assert!(matches!(
        evaluate_tuple(&fixture.clause, &[lasso(0, 1)], &mut letters, &mut meter,),
        Err(TemporalRefusal::TupleArity {
            expected: 2,
            found: 1
        })
    ));
    assert!(matches!(
        evaluate_tuple(
            &fixture.clause,
            &[lasso(0, 1), lasso(0, 0)],
            &mut letters,
            &mut meter,
        ),
        Err(TemporalRefusal::EmptyLoop)
    ));
}

/// The tuple of projected prefixes `observations`, one per component, read by
/// `evaluate_projected_prefix` over `len` projected positions.
fn prefix<'a>(
    fixture: &'a Fixture,
    len: u64,
    observations: Vec<Vec<i64>>,
) -> (TemporalOutcome, Letters<'a>) {
    let mut letters = Letters::new(fixture, observations);
    let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
    let outcome = evaluate_projected_prefix(&fixture.clause, len, &mut letters, &mut meter)
        .expect("the prefix is readable");
    (outcome, letters)
}

/// The fixture of FR-178: `always holds(c.value @ a = c.value @ b)` with
/// `align skip { M::Counter::acquire }`.
fn projected(body: &str) -> Fixture {
    fixture_with(
        vec![increment(), acquire()],
        "align skip { M::Counter::acquire }",
        body,
    )
}

/// FR-178-AC-3: over a joint projected prefix whose last projected position
/// has unequal values the three-valued reading is false, whichever of the
/// positions before it agree; over one with equal values throughout it
/// returns no false, only `Pending`, since a position past the prefix is
/// neither true nor false.
#[trace("TC-603", "FR-178-AC-3")]
#[test]
fn a_prefix_ending_in_unequal_values_is_false_and_an_equal_one_is_not() {
    let fixture = projected(ALWAYS_EQUAL);
    let (unequal, _) = prefix(&fixture, 3, vec![vec![0, 1, 2], vec![0, 1, 3]]);
    assert_decision(&unequal, &violated(0));
    let (equal, _) = prefix(&fixture, 3, vec![vec![0, 1, 2], vec![0, 1, 2]]);
    assert_decision(&equal, &TemporalOutcome::Pending);
}

/// FR-178-AC-3, the extent of the prefix: only the projected positions below
/// `len` are read. The values differ at position 2, so a prefix of 2
/// positions is no bad prefix and one of 3 is; a prefix whose unequal values
/// are in the middle is false too.
#[trace("TC-603", "FR-178-AC-3")]
#[test]
fn only_the_projected_positions_of_the_prefix_are_read() {
    let fixture = projected(ALWAYS_EQUAL);
    let observations = || vec![vec![0, 1, 5], vec![0, 1, 6]];
    let (short, letters) = prefix(&fixture, 2, observations());
    assert_decision(&short, &TemporalOutcome::Pending);
    assert!(letters.joints.iter().all(|joint| *joint < 2));
    let (long, _) = prefix(&fixture, 3, observations());
    assert_decision(&long, &violated(0));
    let (middle, _) = prefix(&fixture, 3, vec![vec![0, 4, 2], vec![0, 1, 2]]);
    assert_decision(&middle, &violated(0));
}

/// FR-178-AC-3, indexing: joint position `j` is projected position `j` of
/// every component, and no component stutters at any of them.
#[trace("TC-603", "FR-178-AC-3")]
#[test]
fn every_component_reads_the_same_projected_position_without_stuttering() {
    let fixture = projected(ALWAYS_EQUAL);
    let (_, letters) = prefix(&fixture, 2, vec![vec![3, 3], vec![3, 3]]);
    assert!(!letters.stutters.is_empty());
    for (joint, stutters) in &letters.stutters {
        assert!(*joint < 2);
        assert_eq!(stutters, &[false, false]);
    }
}

/// FR-178 three-valued prefix evaluation, undefined: an atom with no value at a projected position makes
/// the body undefined there, with its cause; the prefix is neither true nor
/// false.
#[trace("TC-603")]
#[test]
fn a_projected_atom_with_an_unproved_divisor_is_refused_at_s3() {
    assert_division_refused_with(
        "align skip { M::Counter::acquire }",
        "always holds(1 mod c.value @ a = 0)",
        "c.value @ a",
    );
}

/// FR-178 "Three-valued prefix evaluation": a prefix holds the initial
/// position at least.
#[trace("TC-603")]
#[test]
fn a_prefix_of_no_position_is_refused() {
    let fixture = projected(ALWAYS_EQUAL);
    let mut letters = Letters::new(&fixture, vec![vec![], vec![]]);
    let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
    let refusal = evaluate_projected_prefix(&fixture.clause, 0, &mut letters, &mut meter)
        .expect_err("an empty prefix");
    assert!(matches!(refusal, TemporalRefusal::EmptyTrace));
}

/// A projected prefix is read for a projection-aligned clause only: a
/// lockstep clause, which has no `align skip`, is refused rather than read
/// with a form it was not checked under.
#[trace("TC-603")]
#[test]
fn a_clause_without_align_skip_is_refused_a_projected_prefix() {
    let fixture = fixture(ALWAYS_EQUAL);
    let mut letters = Letters::new(&fixture, vec![vec![0], vec![0]]);
    let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
    let refusal = evaluate_projected_prefix(&fixture.clause, 1, &mut letters, &mut meter)
        .expect_err("a lockstep clause has no projection");
    assert!(matches!(refusal, TemporalRefusal::NotProjectionAligned));
    assert_eq!(
        refusal.catalog_code(),
        filament_semantic_value::catalog::CatalogCode::new(
            "unsupported_construct",
            "expression-form"
        )
    );
}

/// FR-315-AC-50: the constructor over a hyper body's `CheckedFormula` and
/// profile gives the table of a safety body that is not `always` over a state
/// predicate, with the state count, initial state, rejecting state and
/// numbered moves of the TP-3 item of the same shape.
#[trace("TC-1264", "FR-315-AC-50")]
#[test]
fn a_hyper_body_is_tabulated_through_the_formula_constructor() {
    let fixture = fixture(
        "always (holds(c.value @ a = c.value @ b) implies always holds(c.label @ a = c.label @ b))",
    );
    let limits = SmtEncodingLimits::default();
    let table = MonitorTable::over(
        fixture.clause.formula(),
        fixture.clause.profile(),
        limits.max_monitor_atoms,
        limits.max_monitor_states,
    )
    .expect("the body tabulates");
    assert_eq!(table.atoms().len(), 2);
    assert_eq!((table.states(), table.initial()), (3, 0));
    assert!(table.rejecting().is_some());
    let moves: Vec<(usize, u64, usize)> = table
        .moves()
        .iter()
        .map(|step| (step.from, step.letter, step.to))
        .collect();
    assert_eq!(moves, crate::smt_query::IMPLIES_ALWAYS_MOVES);
}
