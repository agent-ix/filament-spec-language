// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent EN-1 and solver observations over the same bounded model.

use std::io::Write;
use std::process::{Command, Stdio};

use filament_exact::{Cancel, CancelCause, Refusal, Stop};
use fsl_analyze::model_check::{check_model, ModelCheckRefusal, ModelCheckRequest};
use fsl_analyze::provider::{ExactTemporalModelFailure, ExactTemporalModelInvocation};
use fsl_eval::model_subject::AtomStop;
use fsl_eval::simulation::model::{ClauseOutcome, ModelSystem};
use fsl_eval::smt::{encode_exact_model_candidate, ExactModelFailure};
use fsl_replay::{
    ClauseRootRefusal, CounterexampleKind, ItemRefusal, ModelCheckLimits, ModelCheckOutcome,
    ModelTraceObservation, ModelTraceSubject, ModelTraceValue,
};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::counter::CounterStarts as _;

use super::{subject, ModelCheckItem, ModelDocuments, SmtEncodingLimits, CONTRACT};

const CASES: [(&str, &str); 6] = [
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
    ("rational-false", "always[0,2] holds(c.value = 0 or c.rate <= rational(1,2))"),
    ("rational-repeated-denominator", "always[0,2] holds(c.rate = c.rate)"),
];

#[trace("FR-315-AC-68", "FSpec-FR-837-AC-2")]
#[test]
fn exact_model_live_solver_agrees_with_independent_native_bounded_analysis() {
    let executable = std::env::var_os("FILAMENT_CVC5_BIN");
    if executable.is_none() {
        eprintln!(
            "FILAMENT_CVC5_BIN is unset; running only the independent EN-1 and encoding checks"
        );
    }
    for (case, formula) in CASES {
        let repeated_denominator = case == "rational-repeated-denominator";
        let rational_state = case.starts_with("rational-");
        let holds = matches!(case, "holds" | "rational-holds");
        let (documents, starts) = if rational_state {
            rational_state_inputs(if repeated_denominator { 2 } else { 4 })
        } else {
            let mut documents = ModelDocuments::new(crate::counter::document(false));
            let mut starts = vec![documents.start("s0", &[("c", 0)])];
            if holds {
                starts.push(documents.start("s1", &[("c", 1)]));
            }
            (documents, starts)
        };
        let unit = crate::counter::unit_text(CONTRACT).replace(
            "filament.temporal.infinite-trace/v1",
            "filament.temporal.event-position.false-extension/v1",
        ) + &crate::counter::clause_text("ExactCase", "", formula);
        let package = crate::counter::package_from_text(&documents.document, &unit);
        let clocks = crate::fill::tcb_01_event_position_selection(&package);
        let node = &package.checked().temporal_clauses()[0];
        let original = || subject(&package, &documents, starts.clone(), &["c"]);
        let root = crate::route::TestRoot::new();
        let mut ctx = root.exec();
        let system =
            ModelSystem::new(original().simulation, &mut ctx).expect("original native model");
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
        if repeated_denominator {
            // The emitted Rational type key coalesces identical endpoints.
            // I2 independently derives the field type key with both endpoints.
            assert!(
                matches!(&native,
                    Err(ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(ClauseRootRefusal::Package(detail))))
                    if detail.contains("code: IllTyped")
                        && detail.contains("Some(OperatorIneligible)")
                        && detail.contains("/body/result_type")
                        && detail.contains("filament.op.record.project")
                        && detail.contains("Name(\"rate\")")
                ),
                "the original repeated-endpoint field projection is refused by I2: {native:?}"
            );
            continue;
        }
        let native_kind = check_native(case, &native);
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
            assert!(
                matches!(legacy, Err(fsl_eval::smt::SmtEncodingRefusal::Refused(
                fsl_eval::smt::Refusal::FieldSort { field, sort: "a Rational", .. }
            )) if field == "rate")
            );
            let script = std::str::from_utf8(query.bytes()).expect("canonical SMT-LIB");
            assert!(script.contains("(declare-const s0.c.rate Real)"));
            assert!(script.contains("(= s1.c.rate s0.c.rate)"));
        } else {
            assert!(
                matches!(
                    legacy,
                    Err(fsl_eval::smt::SmtEncodingRefusal::Refused(
                        fsl_eval::smt::Refusal::OutOfFragment { .. }
                    ))
                ),
                "the legacy proof route stays fenced for the exact predicate"
            );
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
        if case == "refused" {
            let Err(ExactTemporalModelFailure::Recovery(error)) = candidate else {
                panic!("expected the original semantic refusal: {candidate:?}");
            };
            assert!(
                matches!(*error, ExactModelFailure::Atom { position: 1, cause: AtomStop::Refused(outcome) } if matches!(*outcome, ClauseOutcome::KernelRefused(Refusal::InexactDecimal { .. })))
            );
            continue;
        }
        let candidate = candidate
            .expect("solver model agrees with native expansion")
            .expect("a replayable candidate");
        if rational_state {
            assert_eq!(
                candidate.initial_state, 1,
                "only the original 3/2 row refutes"
            );
            assert_eq!(
                candidate.prefix.len(),
                2,
                "the Rational-state trace covers its horizon"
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
    }
}

fn check_native<'a>(
    case: &str,
    native: &'a Result<ModelCheckOutcome, ModelCheckRefusal>,
) -> Option<&'a CounterexampleKind> {
    match (native, case) {
        (Ok(ModelCheckOutcome::Holds { .. }), "holds" | "rational-holds") => None,
        (Ok(ModelCheckOutcome::Violated { counterexample, .. }), "false" | "rational-false")
            if counterexample.kind == CounterexampleKind::Formula =>
        {
            Some(&counterexample.kind)
        }
        (
            Err(ModelCheckRefusal::AtomRefused(ClauseOutcome::KernelRefused(
                Refusal::InexactDecimal { .. },
            ))),
            "refused",
        ) => None,
        _ => panic!("{case}: unexpected independent native result {native:?}"),
    }
}

fn rational_state_inputs(max_denominator: u8) -> (ModelDocuments, Vec<DocumentRef>) {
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
