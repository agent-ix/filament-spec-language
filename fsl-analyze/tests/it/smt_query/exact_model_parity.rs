// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent EN-1 and solver observations over the same bounded model.

use std::io::Write;
use std::process::{Command, Stdio};

use filament_exact::{Cancel, CancelCause, Integer, Refusal, Stop, Value as ExactValue};
use fsl_analyze::model_check::{check_model, ModelCheckRefusal, ModelCheckRequest};
use fsl_analyze::provider::{ExactTemporalModelFailure, ExactTemporalModelInvocation};
use fsl_eval::model_subject::AtomStop;
use fsl_eval::simulation::model::{ClauseOutcome, ModelSystem};
use fsl_eval::smt::{encode_exact_model_candidate, ExactModelFailure, ExactModelFamily};
use fsl_replay::{
    CounterexampleKind, ModelCheckLimits, ModelCheckOutcome, ModelTraceObservation,
    ModelTraceSubject, ModelTraceValue,
};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::counter::CounterStarts as _;

use super::{subject, ModelCheckItem, ModelDocuments, SmtEncodingLimits, CONTRACT};

const RATIONAL_THRESHOLD: &str = "always[0,2] holds(c.value = 0 or c.rate <= rational(1,2))";

const CASES: [(&str, &str); 9] = [
    ("holds", concat!(
        "always[0,2] holds((let d: Decimal[-30, 30; 0, 2; exact] = decimal(5, 1) in ",
        "d + d = decimal(1, 0) and d - d = decimal(0, 0) and d * d = decimal(25, 2) ",
        "and d / decimal(2, 0) = decimal(25, 2) and -d < d) ",
        "and (let q: Rational[-4, 4; 1, 4] = 1 / (c.value + 1) in q > rational(0, 1)))",
    )),
    ("false", "always[0,2] holds(let q: Rational[-4, 4; 1, 4] = 1 / (c.value + 1) in q >= rational(1, 2))"),
    ("refused", "always[0,2] holds(if c.value = 0 then true else (let d: Decimal[0, 20; 0, 2; exact] = decimal(1,0) in d / decimal(3,0) = d))"),
    ("rational-holds", concat!(
        "always[0,2] holds((let a: Rational[-24,24;1,16] = c.rate + c.rate in a >= rational(1,1) and a <= rational(3,1)) ",
        "and (let b: Rational[-24,24;1,16] = c.rate - c.rate in b = rational(0,1)) ",
        "and (let p: Rational[-10,9;1,16] = c.rate * c.rate in p >= rational(1,4) and p <= rational(9,4)) ",
        "and (let q: Rational[-13,12;1,13] = c.rate / c.rate in q = rational(1,1)) ",
        "and (let n: Rational[-3,2;1,4] = -c.rate in n < rational(0,1)))",
    )),
    ("rational-false", RATIONAL_THRESHOLD),
    ("rational-repeated-denominator", RATIONAL_THRESHOLD),
    ("rational-quotient", concat!(
        "always[0,2] holds(let q: Rational[-12,12;1,12] = c.rate / rational(3,4) in ",
        "(c.rate = rational(1,2) implies q = rational(2,3)) and ",
        "(c.rate = rational(3,2) implies q = rational(2,1)))",
    )),
    ("decimal-field", "always[0,2] holds(c.value = 0 or c.rate + c.rate <= decimal(200,2))"),
    ("decimal-coefficient-refused", "always[0,2] holds(c.value = 0 or c.rate * decimal(702,2) >= decimal(0,2))"),
];

fn exact_refusal(case: &str, outcome: &ClauseOutcome) -> bool {
    matches!(
        (case, outcome),
        (
            "refused",
            ClauseOutcome::KernelRefused(Refusal::InexactDecimal { .. })
        ) | (
            "decimal-coefficient-refused",
            ClauseOutcome::KernelRefused(Refusal::DecimalOutOfDomain { .. })
        )
    )
}

const STRUCTURED_CASES: &[(&str, &str)] = &[
    (
        "record-holds",
        "always[0,2] holds(let r: Rec = Rec { n: c.value } in r.n >= 0)",
    ),
    (
        "record-false",
        "always[0,2] holds(let r: Rec = Rec { n: c.value } in r.n = 1)",
    ),
    (
        "tuple-holds",
        "always[0,2] holds(let p: Pair = Pair(c.value, 1) in p[0] = c.value)",
    ),
    (
        "tuple-false",
        "always[0,2] holds(let p: Pair = Pair(c.value, 1) in p[1] = 0)",
    ),
    (
        "union-holds",
        "always[0,2] holds(let u: Choice = Choice::Item(c.value) in u = Choice::Item(c.value))",
    ),
    (
        "union-false",
        "always[0,2] holds(let u: Choice = Choice::Item(c.value) in u = Choice::Empty)",
    ),
    (
        "text-holds",
        "always[0,2] holds(let t: Text[0, 2; nfc] = Text(\"é\") in t = Text(\"é\"))",
    ),
    (
        "text-false",
        "always[0,2] holds(let t: Text[0, 2; nfc] = Text(\"é\") in t = Text(\"a\"))",
    ),
    (
        "sequence-holds",
        "always[0,2] holds(let s: Sequence<Int[0, 1]>[0, 2] = sequence[c.value, 1] in s = sequence[c.value, 1])",
    ),
    (
        "sequence-false",
        "always[0,2] holds(let s: Sequence<Int[0, 1]>[0, 2] = sequence[c.value, 1] in s = sequence[1, c.value])",
    ),
    (
        "map-holds",
        "always[0,2] holds(let m: Map<Int[0, 1], Int[0, 1]>[0, 2] = map[0 -> c.value, 1 -> 1] in m = map[1 -> 1, 0 -> c.value])",
    ),
    (
        "map-false",
        "always[0,2] holds(let m: Map<Int[0, 1], Int[0, 1]>[0, 2] = map[0 -> c.value, 1 -> 1] in m = map[0 -> c.value, 1 -> 0])",
    ),
    (
        "set-false",
        "always[0,2] holds(let s: Set<Int[0, 1]>[0, 2] = set[0, 1] in s = set[0])",
    ),
    (
        "ordered-set-false",
        "always[0,2] holds(let s: OrderedSet<Int[0, 1]>[0, 2] = orderedSet[0, 1] in s = orderedSet[1, 0])",
    ),
    (
        "bag-false",
        "always[0,2] holds(let b: Bag<Int[0, 1]>[0, 2] = bag[0, 1, 1] in b = bag[0, 1])",
    ),
    (
        "nested-map-false",
        "always[0,2] holds(let m: Map<Int[0, 1], Set<Int[0, 1]>[0, 2]>[0, 2] = map[0 -> set[0], 1 -> set[1]] in m = map[0 -> set[0], 1 -> set[0]])",
    ),
    (
        "record-rational-false",
        "always[0,2] holds(let r: ExactRec = ExactRec { q: rational(1, 2) } in r = ExactRec { q: rational(1, 3) })",
    ),
    (
        "record-decimal-false",
        "always[0,2] holds(let r: DecimalRec = DecimalRec { d: decimal(15, 1) } in r = DecimalRec { d: decimal(14, 1) })",
    ),
];

#[trace(
    "FR-315-AC-68",
    "FSpec-FR-322-AC-385",
    "FSpec-FR-837-AC-1",
    "FSpec-FR-837-AC-2"
)]
#[test]
fn exact_model_live_solver_agrees_with_independent_native_bounded_analysis() {
    let executable = std::env::var_os("FILAMENT_CVC5_BIN");
    if executable.is_none() {
        eprintln!(
            "FILAMENT_CVC5_BIN is unset; running only the independent EN-1 and encoding checks"
        );
    }
    for (case, formula) in CASES.into_iter().chain(STRUCTURED_CASES.iter().copied()) {
        let repeated_denominator = case == "rational-repeated-denominator";
        let rational_state = case.starts_with("rational-");
        let decimal_state = case.starts_with("decimal-");
        let holds = matches!(
            case,
            "holds"
                | "rational-holds"
                | "rational-quotient"
                | "record-holds"
                | "tuple-holds"
                | "union-holds"
                | "text-holds"
                | "sequence-holds"
                | "map-holds"
        );
        let (documents, starts) = if rational_state {
            rational_state_inputs(if repeated_denominator { 2 } else { 4 })
        } else if decimal_state {
            decimal_state_inputs()
        } else {
            let mut documents = ModelDocuments::new(crate::counter::document(false));
            let mut starts = vec![documents.start("s0", &[("c", 0)])];
            if holds {
                starts.push(documents.start("s1", &[("c", 1)]));
            }
            (documents, starts)
        };
        let mut unit = crate::counter::unit_text(CONTRACT).replace(
            "filament.temporal.infinite-trace/v1",
            "filament.temporal.event-position.false-extension/v1",
        );
        match case {
            "record-holds" | "record-false" => {
                unit.push_str("record Rec { n: Int[0, 1]; }\n");
            }
            "tuple-holds" | "tuple-false" => {
                unit.push_str("tuple Pair(Int[0, 1], Int[0, 1]);\n");
            }
            "union-holds" | "union-false" => {
                unit.push_str("union Choice { Empty, Item(Int[0, 1]) }\n");
            }
            "record-rational-false" => {
                unit.push_str("record ExactRec { q: Rational[0, 1; 1, 3]; }\n");
            }
            "record-decimal-false" => {
                unit.push_str("record DecimalRec { d: Decimal[0, 20; 1, 1; exact]; }\n");
            }
            _ => {}
        }
        unit.push_str(&crate::counter::clause_text("ExactCase", "", formula));
        let package = crate::counter::package_from_text(&documents.document, &unit);
        let clocks = crate::fill::tcb_01_event_position_selection(&package);
        let node = &package.checked().temporal_clauses()[0];
        let original = || subject(&package, &documents, starts.clone(), &["c"]);
        let root = crate::route::TestRoot::new();
        let mut ctx = root.exec();
        let system =
            ModelSystem::new(original().simulation, &mut ctx).expect("original native model");
        if decimal_state {
            let states = system
                .initial_states(&ctx)
                .expect("original Decimal states");
            assert_eq!(states.len(), 2);
            for (state, (coefficient, scale)) in states.iter().zip([(5_i64, 1), (150, 2)]) {
                let rate = &state.state().populations[&crate::counter::key("counters")]["c"].fields
                    [&crate::counter::key("Counter/rate")];
                let ExactValue::Decimal(rate) = &**rate else {
                    panic!("the original Counter rate must be Decimal");
                };
                assert_eq!(
                    rate.representation().coefficient(),
                    &Integer::from(coefficient)
                );
                assert_eq!(rate.representation().scale(), scale);
            }
        }
        let letters = system
            .clause_letters_with_context(node, &mut ctx)
            .expect("production source letters");
        let encoding = SmtEncodingLimits::default();
        let request = |limits| ModelCheckRequest {
            subject: original(),
            workers: 1,
            temporal_clock_selections: &clocks,
            item: ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            reductions: Default::default(),
            smt_encoding: encoding,
            smt_run: Default::default(),
        };
        let native = check_model(request(ModelCheckLimits::default()), &mut ctx);
        if case == "holds" {
            let mut quota = ModelCheckLimits::default();
            quota.limits.max_states = 1;
            let stopped = check_model(request(quota), &mut crate::route::TestRoot::new().exec());
            assert!(
                matches!(
                    stopped,
                    Ok(ModelCheckOutcome::Stopped { .. } | ModelCheckOutcome::StoppedShared { .. })
                ),
                "the same native model under a state quota: {stopped:?}"
            );
        }

        let root = crate::route::TestRoot::new();
        let mut ctx = root.exec();
        let query =
            encode_exact_model_candidate(&original(), node.clause(), 2, &encoding, &mut ctx)
                .unwrap_or_else(|error| panic!("{case}: exact query refused: {error:?}"));
        let legacy = super::bytes(
            &original(),
            node.clause(),
            fsl_replay::SmtQueryKind::Unrolling { depth: 2 },
        );
        if rational_state {
            assert_eq!(
                query.first_exact_field(ExactModelFamily::Rational),
                Some(("c", "rate"))
            );
            assert!(
                matches!(legacy, Err(fsl_eval::smt::SmtEncodingRefusal::Refused(
                fsl_eval::smt::Refusal::FieldSort { field, sort: "a Rational", .. }
            )) if field == "rate")
            );
            let script = std::str::from_utf8(query.bytes()).expect("canonical SMT-LIB");
            assert!(script.contains("(declare-const s0.c.rate Real)"));
            assert!(script.contains("(= s1.c.rate s0.c.rate)"));
            if case == "rational-quotient" {
                assert!(script.contains("(/ s1.c.rate "));
            }
        } else if decimal_state {
            assert_eq!(
                query.first_exact_field(ExactModelFamily::Decimal),
                Some(("c", "rate"))
            );
            assert!(
                matches!(legacy, Err(fsl_eval::smt::SmtEncodingRefusal::Refused(
                    fsl_eval::smt::Refusal::FieldSort { field, .. }
                )) if field == "rate")
            );
            let script = std::str::from_utf8(query.bytes()).expect("canonical SMT-LIB");
            if case == "decimal-field" {
                assert!(script.contains("(+ s1.c.rate s1.c.rate)"));
            } else {
                assert!(script.contains("(* s1.c.rate "));
            }
            assert!(script.contains("(= s1.c.rate s0.c.rate)"));
        } else {
            use fsl_eval::smt::{Refusal, SmtEncodingRefusal};
            let expected = match &legacy {
                Err(SmtEncodingRefusal::Refused(Refusal::ExactScalar { family, .. })) => {
                    matches!(
                        (case, family),
                        ("holds" | "false", ExactModelFamily::Rational)
                            | ("holds" | "refused", ExactModelFamily::Decimal)
                    )
                }
                Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment { form, .. })) => {
                    matches!(
                        (case, *form),
                        ("holds" | "false", "division")
                            | ("holds" | "refused", "decimal arithmetic")
                    )
                }
                _ => false,
            };
            assert!(
                expected,
                "{case}: unexpected legacy exact-predicate refusal: {legacy:?}"
            );
        }
        let native_kind = check_native(case, &native);
        if case == "decimal-field" {
            let Ok(ModelCheckOutcome::Violated { counterexample, .. }) = &native else {
                panic!("the original Decimal field must violate the formula");
            };
            assert_eq!(counterexample.initial_state, 1, "only 1.50 doubles above 2");
            assert!(!counterexample.prefix.is_empty(), "the initial guard holds");
        }
        if case == "holds" {
            assert!(std::str::from_utf8(query.bytes())
                .expect("canonical SMT-LIB")
                .contains("(to_real (+ s0.c.value 1))"));
            let duplicate = b"sat\n((define-fun h0 () Bool false)(define-fun |h0| () Bool false))";
            assert!(matches!(
                ExactTemporalModelInvocation::decode_qualification_model(
                    &query, duplicate, &mut ctx
                ),
                Err(ExactTemporalModelFailure::MalformedModel)
            ));
            let cancel = Cancel::new();
            cancel.cancel(CancelCause::Requested);
            let stopped_root = crate::route::TestRoot::with_cancel(&cancel);
            assert!(matches!(
                ExactTemporalModelInvocation::decode_qualification_model(
                    &query,
                    duplicate,
                    &mut stopped_root.exec()
                ),
                Err(ExactTemporalModelFailure::DecodeStopped(Stop::Cancelled {
                    cause: CancelCause::Requested
                }))
            ));
        }
        let Some(executable) = &executable else {
            continue;
        };
        let output = execute(executable, query.bytes());
        let status = if holds {
            b"unsat".as_slice()
        } else {
            b"sat".as_slice()
        };
        assert_eq!(
            output.split(|byte| *byte == b'\n').next(),
            Some(status),
            "{case}: native {native:?}, solver {}",
            String::from_utf8_lossy(&output)
        );
        if holds {
            continue;
        }
        let candidate =
            ExactTemporalModelInvocation::decode_qualification_model(&query, &output, &mut ctx);
        if matches!(case, "refused" | "decimal-coefficient-refused") {
            let Err(ExactTemporalModelFailure::Recovery(error)) = candidate else {
                panic!("expected the original semantic refusal: {candidate:?}");
            };
            assert!(
                matches!(*error, ExactModelFailure::Atom { position: 1, cause: AtomStop::Refused(outcome) } if exact_refusal(case, &outcome))
            );
            continue;
        }
        let candidate = candidate
            .expect("solver model agrees with native expansion")
            .expect("a replayable candidate");
        if rational_state {
            assert_eq!(candidate.initial_state, 1, "{case}: only 3/2 refutes");
            assert_eq!(
                candidate.prefix.len(),
                2,
                "{case}: the prefix covers the horizon"
            );
        }
        if decimal_state {
            assert_eq!(
                candidate.initial_state, 1,
                "only the original 1.50 snapshot refutes"
            );
            assert!(
                !candidate.prefix.is_empty(),
                "the initial state satisfies the guard"
            );
        }
        assert_eq!(
            Some(&candidate.kind),
            native_kind,
            "{case}: decisive native locus and cause"
        );
        let claim = fsl_replay::node_occurrence(node);
        let witness =
            crate::model_settle_support::envelope_at(*candidate, node.identity().clone(), claim);
        let simulation = original().simulation;
        let subject = ModelTraceSubject {
            timed: None,
            initial: simulation.initial,
            universes: simulation.universes,
            expansion: simulation.limits.expansion,
            stutter_closure: false,
        };
        let wire = crate::model_settle_support::request(
            &package,
            &clocks,
            &documents.document,
            documents.snapshot_bytes(),
            unit.as_bytes(),
        );
        let replay = fsl_replay::replay_model_trace_with_temporal_selections(
            wire,
            &documents.packages,
            fsl_replay::ModelTraceEvidence {
                subject: &subject,
                envelope: &witness,
            },
            None,
            &clocks,
            Default::default(),
            &Cancel::new(),
        )
        .expect("independent FR-128 replay");
        assert!(
            matches!(
                replay.settlement(),
                ModelTraceObservation::Reproduced {
                    value: ModelTraceValue::Truth(false),
                    ..
                }
            ),
            "{case}: {replay:?}"
        );
        if case == "decimal-field" {
            let original_script = std::str::from_utf8(query.bytes()).expect("canonical SMT-LIB");
            let check = "(check-sat)\n";
            let keep_half = "(assert (= s0.c.rate (/ 1.0 2.0)))\n";
            assert_eq!(original_script.matches(check).count(), 1);
            assert!(!original_script.contains(keep_half));
            let prefix = original_script
                .strip_suffix(check)
                .expect("closing check-sat");
            let mutant = format!("{prefix}{keep_half}{check}");
            assert_eq!(mutant.matches(keep_half).count(), 1);
            assert_ne!(mutant.as_bytes(), query.bytes());

            let mutant_output = execute(executable, mutant.as_bytes());
            assert_eq!(
                mutant_output,
                b"unsat\n",
                "{case}: expected an UNSAT mutant against original native {native:?}; solver {}",
                String::from_utf8_lossy(&mutant_output)
            );
            assert_eq!(native_kind, Some(&CounterexampleKind::Formula));
            eprintln!("{case}: dropping the original 1.50 row changed cvc5 SAT to UNSAT despite the unchanged native refutation");
        }
    }
}

fn check_native<'a>(
    case: &str,
    native: &'a Result<ModelCheckOutcome, ModelCheckRefusal>,
) -> Option<&'a CounterexampleKind> {
    match (native, case) {
        (
            Ok(ModelCheckOutcome::Holds { .. }),
            "holds" | "rational-holds" | "rational-quotient" | "record-holds" | "tuple-holds"
            | "union-holds" | "text-holds" | "sequence-holds" | "map-holds",
        ) => None,
        (
            Ok(ModelCheckOutcome::Violated { counterexample, .. }),
            "false"
            | "rational-false"
            | "rational-repeated-denominator"
            | "decimal-field"
            | "record-false"
            | "tuple-false"
            | "union-false"
            | "text-false"
            | "sequence-false"
            | "map-false"
            | "set-false"
            | "ordered-set-false"
            | "bag-false"
            | "nested-map-false"
            | "record-rational-false"
            | "record-decimal-false",
        ) if counterexample.kind == CounterexampleKind::Formula => Some(&counterexample.kind),
        (Err(ModelCheckRefusal::AtomRefused(outcome)), _) if exact_refusal(case, outcome) => None,
        _ => panic!("{case}: unexpected independent native result {native:?}"),
    }
}

fn decimal_state_inputs() -> (ModelDocuments, Vec<DocumentRef>) {
    let mut document: Value =
        serde_json::from_slice(&crate::counter::document(false)).expect("Counter document");
    let mut rate = document["types"][1]["fields"][0].clone();
    let identity = "ix://test/counter/Counter/rate";
    rate["identity"] = json!(identity);
    rate["name"] = json!("rate");
    rate["typeRef"] = json!("ix://filament/native/Decimal");
    rate["decimal"] = json!({"precision": 3, "scale": 2});
    rate["origin"]["generated"]["generatorIdentity"] = json!(identity);
    rate["origin"]["generated"]["inputIdentities"] = json!([identity]);
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Counter fields")
        .push(rate);
    let mut documents =
        ModelDocuments::new(serde_json::to_vec(&document).expect("Decimal field document"));
    let starts = [("one-half", "5", "1"), ("three-halves", "150", "2")]
        .into_iter()
        .map(|(name, coefficient, scale)| {
            documents.write(name, crate::counter::PACKAGE, vec![json!({
                "population": "ix://test/counter/counters", "complete": true,
                "objects": [{"key": "c", "type": "ix://test/counter/Counter", "fields": {
                    "value": {"integer": "0"}, "rate": {"kind": "decimal", "coefficient": coefficient, "scale": scale}
                }}],
            })])
        })
        .collect();
    (documents, starts)
}

pub(super) fn rational_state_inputs(max_denominator: u8) -> (ModelDocuments, Vec<DocumentRef>) {
    let mut document: Value =
        serde_json::from_slice(&crate::counter::document(false)).expect("Counter document");
    let identity = "ix://test/counter/Ratio";
    let origin = |identity| {
        json!({"generated": {
            "generatorIdentity": identity, "generatorVersion": "1.0.0", "inputIdentities": [identity],
        }})
    };
    let constraint = |keyword, value: u8| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": identity,
            "diagnosticCode": format!("rational.{keyword}"), "origin": origin(identity),
        })
    };
    let field = "ix://test/counter/Counter/rate";
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Counter fields")
        .push(json!({
            "identity": field, "name": "rate", "typeRef": identity,
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin(field),
        }));
    document["types"].as_array_mut().expect("Counter types").push(json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": crate::counter::PACKAGE, "name": "value_type"}, "roles": [],
        "origin": origin(identity), "extensions": [], "unknownPolicy": "reject", "scalar": "rational",
        "constraints": [constraint("minNumerator", 1), constraint("maxNumerator", 3), constraint("minDenominator", 2), constraint("maxDenominator", max_denominator)],
    }));
    let mut documents =
        ModelDocuments::new(serde_json::to_vec(&document).expect("Rational field document"));
    let starts = [("one-half", "1"), ("three-halves", "3")].into_iter().map(|(name, numerator)| {
        documents.write(name, crate::counter::PACKAGE, vec![json!({
            "population": "ix://test/counter/counters", "complete": true,
            "objects": [{"key": "c", "type": "ix://test/counter/Counter", "fields": {
                "value": {"integer": "0"}, "rate": {"kind":"rational", "numerator":numerator, "denominator":"2"},
            }}],
        })])
    }).collect();
    (documents, starts)
}

pub(super) fn execute(executable: &std::ffi::OsStr, bytes: &[u8]) -> Vec<u8> {
    let mut process = Command::new(executable)
        .args(["--lang=smt2", "--produce-models", "--dump-models"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("configured cvc5 starts");
    process
        .stdin
        .take()
        .expect("solver stdin")
        .write_all(bytes)
        .expect("solver receives the submitted bytes");
    let output = process.wait_with_output().expect("solver completes");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}
