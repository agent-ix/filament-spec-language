// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-642 (TC-1664, TC-1665): a timed clause over a declared record trace
//! subject, its clock role bound by the request's `timed` clock selection,
//! is admitted by the checker and evaluated pointwise over a recorded timed
//! trace (FSpec FR-416, FR-541).

use std::collections::BTreeMap;

use filament_checked::model::temporal::FormulaNodeId;
use ix_trace_rs::trace;

use crate::temporal_laws::assert_temporal_outcome;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Integer, Rational};
use fsl_eval::temporal::{
    evaluate_timed_at, AtomReading, LetterStop, TemporalLetters, TemporalOutcome, TemporalPosition,
    TimedTrace,
};
use fsl_foundation::SourceIdentity;
use fsl_package::ClockConfiguration;
use fsl_semantics::check::{check_clauses, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::source::{ClauseCheck, TemporalClauseFacts};

/// `Ack` over the record trace subject `r: Reading` on the clock role
/// `"plant"` (FR-642-AC-1).
const ACK: &str = "always (holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack))";

fn unit(clock: &str, body: &str) -> String {
    unit_on(clock, "on origin", body)
}

fn unit_on(clock: &str, activation: &str, body: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t0 = \"filament.temporal.timed/v1\";\n\
         dimension Time;\n\
         unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         record Reading {{ req: Boolean; ack: Boolean; }}\n\
         temporal Ack using t0 over (r: Reading) clock \"{clock}\" {activation} {{ {body} }}\n"
    )
}

/// The unit through S1, S2, the assembler and the temporal check, with no
/// model and no time source: the clock role is a trace-subject role, and
/// `timed_unit` is the `unit` of its `{"kind": "timed"}` configuration
/// (FR-933), `None` for no configuration. The check takes it as the request
/// path does, keyed by clock name.
fn check(text: &str, timed_unit: Option<&str>) -> Vec<Result<ClauseCheck, String>> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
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
    let packages = fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("no packages");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("no model selection");
    let package = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        models,
        Vec::new(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the unit assembles");
    let clocks: BTreeMap<String, ClockConfiguration> = timed_unit
        .map(|unit| {
            (
                "plant".to_owned(),
                ClockConfiguration::Timed { unit: unit.into() },
            )
        })
        .into_iter()
        .collect();
    let package = package.with_clock_configurations(&clocks);
    check_clauses(&package)
        .into_iter()
        .map(|result| result.map_err(|cause| format!("{cause:?}")))
        .collect()
}

/// Reads `holds(r.req)` and `holds(r.ack)` from the samples at each position.
struct Samples<'a> {
    text: &'a str,
    clause: &'a CheckedTemporalClause,
    facts: &'a TemporalClauseFacts,
    samples: Vec<(bool, bool)>,
}

impl TemporalLetters for Samples<'_> {
    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        false
    }

    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let Some(FormulaNode::Holds) = self.clause.formula().nodes().get(atom.index()) else {
            panic!("the letter reads only holds atoms");
        };
        let span = self
            .facts
            .atom_span(atom.index())
            .expect("a holds atom has its source span");
        let at = usize::try_from(position.index()).expect("a small position");
        let (req, ack) = self.samples[at];
        let value = match &self.text[span.start..span.end] {
            "holds(r.req)" => req,
            "holds(r.ack)" => ack,
            other => panic!("unexpected atom {other}"),
        };
        Ok(if value {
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
        panic!("no `when` condition");
    }
}

fn ms(value: u64) -> Rational {
    crate::support::kernel::whole(Integer::from(value))
}

/// FR-642-AC-1 and AC-2: the clause is admitted with a role clock; over the
/// finite trace `req`@0, `ack`@150 the unbounded `always` is pending, and
/// over the timed lasso of FR-642-AC-3 it holds at period 200 and is
/// violated at period 400.
#[test]
#[trace(
    "TC-1664",
    "FR-642-AC-1",
    "FR-642-AC-2",
    "FR-642-AC-3",
    "FSpec-TC-1161",
    "FSpec-FR-541-AC-1"
)]
fn a_timed_clause_over_a_record_trace_subject_is_checked_and_evaluated_pointwise() {
    let text = unit("plant", ACK);
    let mut checked = check(&text, Some("ms"));
    let (clause, facts) = match checked.pop() {
        Some(Ok((clause, facts))) if checked.is_empty() => (clause, facts),
        other => panic!("one admitted clause, not {other:?}"),
    };
    assert_eq!(clause.profile(), TemporalProfile::Timed);

    let run = |trace: TimedTrace, samples: Vec<(bool, bool)>| {
        let mut letters = Samples {
            text: &text,
            clause: &clause,
            facts: &facts,
            samples,
        };
        let mut meter = crate::ctx();
        evaluate_timed_at(
            &clause,
            &trace,
            TemporalPosition::new(0),
            &mut letters,
            &mut meter,
        )
        .expect("the trace is readable")
    };

    let finite = TimedTrace::new(vec![ms(0), ms(150)], &crate::ctx()).unwrap();
    assert_temporal_outcome(
        &run(finite, vec![(true, false), (false, true)]),
        &TemporalOutcome::Pending,
    );

    let samples = vec![(true, false), (false, true), (true, false)];
    let held = TimedTrace::lasso(vec![ms(0), ms(100), ms(120)], 1, ms(200), &crate::ctx()).unwrap();
    assert_temporal_outcome(&run(held, samples.clone()), &TemporalOutcome::Holds);
    let late = TimedTrace::lasso(vec![ms(0), ms(100), ms(120)], 1, ms(400), &crate::ctx()).unwrap();
    assert!(
        matches!(run(late, samples), TemporalOutcome::Violated { .. }),
        "a loop request answered 380 ms later violates the 200 ms window"
    );
}

/// FR-642 "Checking": `clock "model-time"` over a record trace subject is
/// refused as `model-time-on-trace-subject`, not as a timed trace subject
/// that is not checked yet.
#[test]
#[trace("TC-1664", "FR-642-AC-1")]
fn model_time_over_a_record_trace_subject_names_the_missing_time_source() {
    let mut checked = check(&unit("model-time", ACK), Some("ms"));
    let refusal = match checked.pop() {
        Some(Err(refusal)) if checked.is_empty() => refusal,
        other => panic!("one refused clause, not {other:?}"),
    };
    assert!(
        refusal.contains("ModelTimeOnTraceSubject"),
        "expected the model-time-on-trace-subject refusal, got {refusal}"
    );
}

/// FR-642-AC-4, FSpec FR-541-AC-2 (TC-1664, FSpec TC-1161): a timed interval
/// is compared exactly on rational stamps: `eventually[0 ms, 500 us]` holds
/// over stamps 0 and 1/3 ms with the answer at the second, and over stamps 0
/// and 2/3 ms it does not.
#[test]
#[trace("TC-1664", "FR-642-AC-4", "FSpec-TC-1161", "FSpec-FR-541-AC-2")]
fn timed_intervals_compare_rational_stamps_exactly() {
    let text = unit("plant", "eventually[0 ms, 500 us] holds(r.ack)").replace(
        "unit ms :",
        "unit us : Time = rational(1, 1000000) * s;\nunit ms :",
    );
    let mut checked = check(&text, Some("ms"));
    let (clause, facts) = match checked.pop() {
        Some(Ok((clause, facts))) if checked.is_empty() => (clause, facts),
        other => panic!("one admitted clause, not {other:?}"),
    };
    let third = |numerator: i64| {
        crate::support::kernel::rational(Integer::from(numerator), Integer::from(3_i64))
            .expect("a rational stamp")
    };
    let run = |late: Rational| {
        let trace = TimedTrace::new(vec![ms(0), late], &crate::ctx()).unwrap();
        let mut letters = Samples {
            text: &text,
            clause: &clause,
            facts: &facts,
            samples: vec![(false, false), (false, true)],
        };
        let mut meter = crate::ctx();
        evaluate_timed_at(
            &clause,
            &trace,
            TemporalPosition::new(0),
            &mut letters,
            &mut meter,
        )
        .expect("the trace is readable")
    };
    assert_temporal_outcome(&run(third(1)), &TemporalOutcome::Holds);
    // FR-933-AC-1: the binding unit is `ms`, so `500 us` is `1/2`; the stamp
    // `2/3` completes the window `[0, 1/2]` with no `ack` in it.
    assert!(
        matches!(run(third(2)), TemporalOutcome::Violated { .. }),
        "the window [0, 1/2] ms is complete and unanswered"
    );
}

/// FR-642-AC-6 (TC-2444): with no `through`, a later stamp completes a
/// window: `req`@0 and `ack`@250 violate `[0, 200]` at position 0, while
/// `ack`@200, and `req`@0 alone, leave the clause pending.
#[test]
#[trace("TC-2444", "FR-642-AC-6")]
fn a_later_stamp_completes_a_timed_window_without_through() {
    let text = unit("plant", ACK);
    let mut checked = check(&text, Some("ms"));
    let (clause, facts) = match checked.pop() {
        Some(Ok((clause, facts))) if checked.is_empty() => (clause, facts),
        other => panic!("one admitted clause, not {other:?}"),
    };
    let run = |stamps: Vec<Rational>, samples: Vec<(bool, bool)>| {
        let mut letters = Samples {
            text: &text,
            clause: &clause,
            facts: &facts,
            samples,
        };
        let mut meter = crate::ctx();
        evaluate_timed_at(
            &clause,
            &TimedTrace::new(stamps, &crate::ctx()).unwrap(),
            TemporalPosition::new(0),
            &mut letters,
            &mut meter,
        )
        .expect("the trace is readable")
    };
    assert!(
        matches!(
            run(vec![ms(0), ms(250)], vec![(true, false), (false, true)]),
            TemporalOutcome::Violated { .. }
        ),
        "the stamp 250 completes the window [0, 200], which holds no ack"
    );
    assert_temporal_outcome(
        &run(vec![ms(0), ms(200)], vec![(true, false), (false, true)]),
        &TemporalOutcome::Pending,
    );
    assert_temporal_outcome(
        &run(vec![ms(0)], vec![(true, false)]),
        &TemporalOutcome::Pending,
    );
}

/// FR-933-AC-1 (TC-2605): checked in process with the `timed` configuration
/// `{"kind": "timed", "unit": "ms"}` for `plant`, every bound is read in `ms`,
/// unit-free bounds as magnitudes in it; with no configuration the check
/// refuses `missing-clock-selection` and infers no unit.
#[test]
#[trace("TC-2605", "FR-933-AC-1")]
fn a_role_clock_clause_reads_its_bounds_in_its_binding_unit() {
    let text = |body: &str| {
        unit("plant", body).replace(
            "unit ms :",
            "unit us : Time = rational(1, 1000000) * s;\nunit ms :",
        )
    };
    let outcome = |body: &str, stamps: Vec<Rational>| {
        let text = text(body);
        let mut checked = check(&text, Some("ms"));
        let (clause, facts) = match checked.pop() {
            Some(Ok((clause, facts))) if checked.is_empty() => (clause, facts),
            other => panic!("{body}: one admitted clause, not {other:?}"),
        };
        let mut letters = Samples {
            text: &text,
            clause: &clause,
            facts: &facts,
            samples: vec![(false, false), (false, true)],
        };
        let mut meter = crate::ctx();
        evaluate_timed_at(
            &clause,
            &TimedTrace::new(stamps, &crate::ctx()).unwrap(),
            TemporalPosition::new(0),
            &mut letters,
            &mut meter,
        )
        .expect("the trace is readable")
    };
    let named = "eventually[0 ms, 200 ms] holds(r.ack)";
    let bare = "eventually[0, 200] holds(r.ack)";
    for body in [named, bare] {
        // Bounds `0` and `200` in `ms`: a stamp 150 answers and 250 does not.
        assert_temporal_outcome(
            &outcome(body, vec![ms(0), ms(150)]),
            &TemporalOutcome::Holds,
        );
        assert!(matches!(
            outcome(body, vec![ms(0), ms(250)]),
            TemporalOutcome::Violated { .. }
        ));
    }
    // No configuration: refused, never a unit taken from the bounds.
    for body in [named, bare, "eventually[0 ms, 500 us] holds(r.ack)"] {
        let mut checked = check(&text(body), None);
        let refusal = match checked.pop() {
            Some(Err(refusal)) if checked.is_empty() => refusal,
            other => panic!("{body}: one refused clause, not {other:?}"),
        };
        assert!(
            refusal.contains("MissingClockSelection") && refusal.contains("plant"),
            "{body}: missing-clock-selection naming plant, got {refusal}"
        );
    }
}

/// [`Samples`] whose `holds(r.ack = c)` compares with a capture fixed at the
/// activation, and whose `ack` is undefined at one position.
struct Varied<'a> {
    base: Samples<'a>,
    captured: bool,
    undefined_at: Option<u64>,
}

impl TemporalLetters for Varied<'_> {
    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        false
    }

    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let span = self
            .base
            .facts
            .atom_span(atom.index())
            .expect("a holds atom has its source span");
        let text = &self.base.text[span.start..span.end];
        let at = usize::try_from(position.index()).expect("a small position");
        if text == "holds(r.ack = c)" {
            return Ok(if self.base.samples[at].1 == self.captured {
                AtomReading::True
            } else {
                AtomReading::False
            });
        }
        if text == "holds(r.ack)" && self.undefined_at == Some(position.index()) {
            return Ok(AtomReading::Undefined(
                fsl_eval::temporal::UndefinedCause::InsufficientData(
                    fsl_eval::temporal::InsufficientData {
                        count: 0,
                        min_count: 1,
                    },
                ),
            ));
        }
        self.base.atom(atom, position, meter)
    }

    fn activation(
        &mut self,
        position: TemporalPosition,
        meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        self.base.activation(position, meter)
    }
}

/// FR-820-AC-5: a timed evaluation that carries the values it settled equals
/// the full evaluation at every prefix of a growing trace, at every
/// activation of an `on origin` and an `on each` clause, with and without a
/// `through` boundary, over until, since, release and nested unbounded
/// operators, over a clause whose atoms read a capture, over an undefined
/// atom, and after a step is taken back.
#[test]
#[trace("FR-820-AC-5")]
fn a_carried_timed_evaluation_equals_the_full_one_at_every_prefix() {
    use fsl_eval::temporal::{evaluate_timed_at_carried, TimedCarry};

    // (activation, body, an atom reads a capture, one position is undefined)
    let cases = [
        ("on origin", ACK, false, false),
        (
            "on origin",
            "always (holds(r.req) implies eventually holds(r.ack))",
            false,
            false,
        ),
        ("on origin", "always holds(r.req)", false, false),
        ("on origin", "eventually holds(r.ack)", false, false),
        (
            "on origin",
            "always[0 ms, 300 ms] (holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack))",
            false,
            false,
        ),
        (
            "on origin",
            "always (holds(r.ack) implies once[0 ms, 150 ms] holds(r.req))",
            false,
            false,
        ),
        (
            "on origin",
            "always (holds(r.req) implies (holds(r.ack) or eventually holds(r.ack)))",
            false,
            false,
        ),
        (
            "on origin",
            "holds(r.req) until[0 ms, 300 ms] holds(r.ack)",
            false,
            false,
        ),
        (
            "on origin",
            "always (holds(r.ack) implies (holds(r.req) since[0 ms, 300 ms] holds(r.ack)))",
            false,
            false,
        ),
        (
            "on origin",
            "holds(r.ack) release[0 ms, 300 ms] holds(r.req)",
            false,
            false,
        ),
        ("on origin", "always eventually holds(r.ack)", false, false),
        ("on origin", "eventually always holds(r.req)", false, false),
        ("on each (q: Reading)", ACK, false, false),
        (
            "on each (q: Reading)",
            "eventually[0 ms, 200 ms] holds(r.ack)",
            false,
            false,
        ),
        (
            "on each (q: Reading)",
            "holds(r.req) until[0 ms, 300 ms] holds(r.ack)",
            false,
            false,
        ),
        (
            "on each (q: Reading)",
            "capture c: Boolean = q.req; eventually[0 ms, 200 ms] holds(r.ack = c)",
            true,
            false,
        ),
        (
            "on origin",
            "capture c: Boolean = r.req; always (holds(r.ack = c) implies eventually holds(r.ack))",
            true,
            false,
        ),
        ("on origin", ACK, false, true),
        (
            "on each (q: Reading)",
            "eventually[0 ms, 200 ms] holds(r.ack)",
            false,
            true,
        ),
    ];
    for (activation, body, captures, undefined) in cases {
        let text = unit_on("plant", activation, body);
        let mut checked = check(&text, Some("ms"));
        let (clause, facts) = match checked.pop() {
            Some(Ok((clause, facts))) if checked.is_empty() => (clause, facts),
            other => panic!("{activation} {body}: one admitted clause, not {other:?}"),
        };
        let each = activation.starts_with("on each");
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = move |modulus: u64| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % modulus
        };
        for case in 0..12 {
            let len = 10;
            let mut samples = Vec::new();
            let mut stamps = Vec::new();
            let mut throughs: Vec<Option<u64>> = Vec::new();
            let mut stamp = 0_u64;
            let mut floor = 0_u64;
            for _ in 0..len {
                stamp = stamp.max(floor) + next(260);
                samples.push((next(2) == 0, next(3) == 0));
                stamps.push(stamp);
                let through = (next(4) == 0).then(|| stamp + next(400));
                // The next observation is stamped above a boundary asserted
                // before it.
                floor = through.map_or(0, |through| through + 1);
                throughs.push(through);
            }
            let undefined_at = undefined.then(|| next(len as u64));
            let run = |trace: &TimedTrace,
                       samples: &[(bool, bool)],
                       at: usize,
                       carry: Option<&mut TimedCarry>| {
                let mut letters = Varied {
                    base: Samples {
                        text: &text,
                        clause: &clause,
                        facts: &facts,
                        samples: samples.to_vec(),
                    },
                    captured: captures && samples[at].0,
                    undefined_at,
                };
                let mut meter = crate::ctx();
                let position = TemporalPosition::new(at as u64);
                match carry {
                    Some(carry) => evaluate_timed_at_carried(
                        &clause,
                        trace,
                        position,
                        &mut letters,
                        &mut meter,
                        carry,
                    ),
                    None => evaluate_timed_at(&clause, trace, position, &mut letters, &mut meter),
                }
                .expect("the trace is readable")
            };
            let full = |prefix: usize, at: usize| {
                let listed: Vec<Rational> = stamps[..prefix].iter().map(|s| ms(*s)).collect();
                let trace = match throughs[prefix - 1] {
                    Some(through) => TimedTrace::through(listed, ms(through), &crate::ctx()),
                    None => TimedTrace::new(listed, &crate::ctx()),
                }
                .unwrap();
                run(&trace, &samples[..prefix], at, None)
            };
            let mut carry = TimedCarry::default();
            let mut carried = |carry: &mut TimedCarry, prefix: usize, at: usize| {
                let held = carry.stamp_count().min(prefix);
                let listed: Vec<Rational> = stamps[held..prefix].iter().map(|s| ms(*s)).collect();
                let trace = match throughs[prefix - 1] {
                    Some(through) => {
                        TimedTrace::through_carried(listed, ms(through), carry, &crate::ctx())
                    }
                    None => TimedTrace::new_carried(listed, carry, &crate::ctx()),
                }
                .unwrap();
                let outcome = run(&trace, &samples[..prefix], at, Some(&mut *carry));
                carry.take_back(trace);
                outcome
            };
            for prefix in 1..=len {
                let activations = if each { 0..prefix } else { 0..1 };
                if prefix < len && case % 2 == 1 {
                    // A step taken and taken back leaves the carry as it was.
                    let mark = carry.mark();
                    for at in activations.clone() {
                        let _ = carried(&mut carry, prefix + 1, at);
                    }
                    carry.restore(mark);
                }
                for at in activations {
                    let expected = full(prefix, at);
                    let actual = carried(&mut carry, prefix, at);
                    assert_eq!(
                        format!("{actual:?}"),
                        format!("{expected:?}"),
                        "{activation} {body}: case {case}, prefix {prefix}, at {at}, stamps {stamps:?}, samples {samples:?}, throughs {throughs:?}, undefined {undefined_at:?}"
                    );
                }
            }
        }
    }
}
