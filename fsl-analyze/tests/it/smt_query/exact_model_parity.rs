// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent EN-1 and solver observations over the same bounded model.

use std::io::Write;
use std::process::{Command, Stdio};

use filament_exact::{Cancel, CancelCause, Refusal, Stop, Undefined};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::model_check::{check_model, ModelCheckRefusal, ModelCheckRequest};
use fsl_analyze::provider::{ExactTemporalModelFailure, ExactTemporalModelInvocation};
use fsl_eval::model_subject::AtomStop;
use fsl_eval::simulation::model::{ClauseOutcome, ModelSystem};
use fsl_eval::smt::{encode_exact_model_candidate, ExactModelFailure};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::{
    CounterexampleKind, ModelCheckLimits, ModelCheckOutcome, ModelTraceObservation, ModelTraceValue,
};
use ix_trace_rs::trace;

use crate::counter::CounterStarts as _;

use super::{subject, ModelCheckItem, ModelDocuments, SmtEncodingLimits, CONTRACT};

const CASES: [(&str, &str); 4] = [
    ("holds", "always[0,2] holds((let d: Decimal[-30, 30; 0, 2; exact] = decimal(5, 1) in d * d = decimal(25, 2)) and (let q: Rational[-4, 4; 1, 4] = 1 / (c.value + 1) in q > rational(0, 1)))"),
    ("false", "always[0,2] holds(let q: Rational[-4, 4; 1, 4] = 1 / (c.value + 1) in q >= rational(1, 2))"),
    ("undefined", "always[0,2] holds(if c.value = 0 then true else (let q: Rational[-4, 4; 1, 4] = 1 / (c.value - 1) in q = rational(1, 1)))"),
    ("refused", "always[0,2] holds(let q: Rational[1, 2; 2, 2] = (1 + c.value) / (1 + c.value) in q = rational(1, 2))"),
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
        let mut documents = ModelDocuments::new(crate::counter::document(false));
        let mut starts = vec![documents.start("s0", &[("c", 0)])];
        if case == "holds" {
            starts.push(documents.start("s1", &[("c", 1)]));
        }
        let unit = crate::counter::unit_text(CONTRACT).replace(
            "filament.temporal.infinite-trace/v1",
            "filament.temporal.event-position.false-extension/v1",
        ) + &crate::counter::clause_text("ExactCase", "", formula);
        let mode = match case {
            "undefined" | "refused" => CheckMode::Kernel,
            _ => CheckMode::Linked,
        };
        let package = crate::counter::package_from_text_with_mode(&documents.document, &unit, mode);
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
            temporal_clock_selections: &[],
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
        assert!(
            matches!(
                super::bytes(
                    &original(),
                    node.clause(),
                    fsl_replay::SmtQueryKind::Unrolling { depth: 2 }
                ),
                Err(fsl_eval::smt::SmtEncodingRefusal::Refused(
                    fsl_eval::smt::Refusal::OutOfFragment { .. }
                )),
            ),
            "the legacy proof route stays fenced for the exact predicate"
        );
        if case == "holds" {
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
        let status = if case == "holds" {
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
        if case == "holds" {
            continue;
        }
        let candidate =
            ExactTemporalModelInvocation::decode_qualification_model(&query, &output, &mut ctx);
        if case == "refused" {
            let Err(ExactTemporalModelFailure::Recovery(error)) = candidate else {
                panic!("expected the original semantic refusal: {candidate:?}");
            };
            assert!(
                matches!(*error, ExactModelFailure::Atom { cause: AtomStop::Refused(outcome), .. } if matches!(*outcome, ClauseOutcome::KernelRefused(Refusal::RationalOutOfDomain { .. })))
            );
            continue;
        }
        let candidate = candidate
            .expect("solver model agrees with native expansion")
            .expect("a replayable candidate");
        assert_eq!(
            Some(&candidate.kind),
            native_kind,
            "{case}: decisive native locus and cause"
        );
        let claim = fsl_replay::node_occurrence(node);
        let witness =
            crate::model_settle_support::envelope_at(*candidate, node.identity().clone(), claim);
        let checked = fsl_analyze::analyze::checked_model_subject(&original(), &ctx)
            .expect("checked native request")
            .expect("source model");
        let replay = fsl_replay::replay_checked_source_model_trace(
            &checked,
            &witness,
            false,
            Default::default(),
            &mut ctx,
        )
        .expect("independent FR-128 replay");
        assert!(
            match (case, replay.settlement()) {
                (
                    "false",
                    ModelTraceObservation::Reproduced {
                        value: ModelTraceValue::Truth(false),
                        ..
                    },
                ) => true,
                (
                    "undefined",
                    ModelTraceObservation::Reproduced {
                        value: ModelTraceValue::Undefined(undefined),
                        ..
                    },
                ) =>
                    undefined.site.position == 1
                        && undefined.cause == UndefinedCause::Kernel(Undefined::DivisionByZero),
                _ => false,
            },
            "{case}: {replay:?}"
        );
    }
}

fn check_native<'a>(
    case: &str,
    native: &'a Result<ModelCheckOutcome, ModelCheckRefusal>,
) -> Option<&'a CounterexampleKind> {
    match (native, case) {
        (Ok(ModelCheckOutcome::Holds { .. }), "holds") => None,
        (Ok(ModelCheckOutcome::Violated { counterexample, .. }), "false")
            if counterexample.kind == CounterexampleKind::Formula =>
        {
            Some(&counterexample.kind)
        }
        (Ok(ModelCheckOutcome::Violated { counterexample, .. }), "undefined") => {
            let CounterexampleKind::UndefinedEvaluation(undefined) = &counterexample.kind else {
                panic!("expected actual native undefinedness: {native:?}");
            };
            assert_eq!(undefined.site.position, 1);
            assert_eq!(
                undefined.cause,
                UndefinedCause::Kernel(Undefined::DivisionByZero)
            );
            Some(&counterexample.kind)
        }
        (
            Err(ModelCheckRefusal::AtomRefused(ClauseOutcome::KernelRefused(
                Refusal::RationalOutOfDomain { .. },
            ))),
            "refused",
        ) => None,
        _ => panic!("{case}: unexpected independent native result {native:?}"),
    }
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
