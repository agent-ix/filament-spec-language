// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct infinite-trace proof documents cross a fresh core-only process.
use super::bounded::{alter_keys, document, key, mutate, proof, request, run};
use fsl_analyze::analyze::claim_identity;
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const SOURCE: &str = include_str!("../fixtures/link.native");
const SNAPSHOT: &[u8] = include_bytes!("../fixtures/link.snapshot.json");

fn source(event: &str, scheduler: &str, operator: &str, threshold: &str) -> String {
    let model = SOURCE
        .replace("true: 1, false: 9", "true: 3, false: 1")
        .replace("true: 1, false: 4", "true: 1, false: 3");
    format!("{model}probabilistic Likely using inf on M over (m: M::Msg) under {scheduler} on origin {{ probability {operator} {threshold} [ {event} ] }}\n")
}

use super::bounded::replace_source;

#[trace("TC-636", "FR-201-AC-15", "FR-201-AC-16", "FR-282-AC-14")]
#[test]
fn until_and_always_check_exact_direct_minimum_maximum_and_workload_values() {
    for event in [
        "holds(m.attempts = 0) until holds(m.delivered)",
        "always holds(m.attempts = 0 or m.delivered or m.attempts = 2)",
    ] {
        for (scheduler, operator, threshold, n, d) in [
            ("every scheduler", ">=", "0.25", "1", "4"),
            ("every scheduler", "<=", "0.75", "3", "4"),
            ("Even", ">=", "0.5", "1", "2"),
            ("Even", "<=", "0.5", "1", "2"),
        ] {
            let text = source(event, scheduler, operator, threshold);
            let request = proof(&text, SNAPSHOT);
            let (code, output) = run(&request);
            assert_eq!(code, 0, "{event} {scheduler}: {output}");
            assert_eq!(output["value"], json!({"numerator": n,"denominator": d}));
            let mut stronger = request.clone();
            let beyond = match (scheduler, operator) {
                ("every scheduler", ">=") => "rational(1,3)",
                ("every scheduler", "<=") => "rational(2,3)",
                (_, ">=") => "rational(3,5)",
                _ => "rational(2,5)",
            };
            replace_source(&mut stronger, &text.replace(threshold, beyond));
            let (code, rejected) = run(&stronger);
            assert_eq!(code, 1, "{rejected}");
            assert_eq!(rejected["rule"], "threshold-missed");
            let doc = document(&request);
            assert_eq!(doc["values"].as_array().unwrap().len(), 3);
            assert_eq!(doc["objective"]["targets"].as_array().unwrap().len(), 1);
            assert_eq!(doc["objective"]["failures"].as_array().unwrap().len(), 1);
            let bytes = request["certificate"].as_str().unwrap().as_bytes();
            let limits = fsl_replay::ProbabilityDocumentLimits {
                bytes: 1_000_000,
                storage_bytes: 8_000_000,
                states: 100,
                edges: 1000,
                scalar_bits: 128,
                accounting: fsl_replay::AccountingLimits::default().0,
            };
            let cancel = filament_exact::Cancel::new();
            let decoded = fsl_replay::read_probability_certificate(bytes, limits, &cancel).unwrap();
            assert_eq!(
                fsl_replay::write_probability_certificate(&decoded, limits, &cancel).unwrap(),
                bytes
            );
            assert_eq!(
                doc["objective"]["profile"],
                "filament.probability-objective/state-predicate/v1"
            );
            for row in doc["values"].as_array().unwrap() {
                let full = key(&row["state"]);
                assert!(!full[1].is_null(), "actual S3 binding is retained");
                assert_eq!(
                    &full.as_array().unwrap()[5..],
                    &[Value::Null, Value::Null, Value::Null]
                );
            }
        }
    }
}

#[trace("TC-636", "FR-201-AC-15", "FR-201-AC-16", "FR-282-AC-15")]
#[test]
fn until_precedence_and_infinite_terminal_stutter_stop_at_real_boundaries() {
    for (event, operator, threshold, expected, targets, failures, rows) in [
        (
            "holds(false) until holds(m.attempts = 0)",
            ">=",
            "0.5",
            "1",
            1,
            0,
            1,
        ),
        (
            "holds(false) until holds(m.delivered)",
            "<=",
            "0.5",
            "0",
            0,
            1,
            1,
        ),
        ("holds(true) until holds(false)", "<=", "0.5", "0", 0, 0, 5),
        ("always holds(true)", ">=", "0.5", "1", 3, 0, 5),
        ("always holds(m.attempts > 0)", "<=", "0.5", "0", 0, 1, 1),
        (
            "always holds(m.attempts = 0 or m.attempts = 2)",
            "<=",
            "0.5",
            "0",
            0,
            2,
            3,
        ),
    ] {
        let request = proof(
            &source(event, "every scheduler", operator, threshold),
            SNAPSHOT,
        );
        let (code, output) = run(&request);
        assert_eq!(code, 0, "{event}: {output}");
        assert_eq!(
            output["value"],
            json!({"numerator":expected,"denominator":"1"})
        );
        let doc = document(&request);
        assert_eq!(
            doc["objective"]["targets"].as_array().unwrap().len(),
            targets,
            "{event}"
        );
        assert_eq!(
            doc["objective"]["failures"].as_array().unwrap().len(),
            failures,
            "{event}"
        );
        assert_eq!(doc["values"].as_array().unwrap().len(), rows, "{event}");
    }
}

#[trace("TC-636", "FR-201-AC-17", "FR-282-AC-15")]
#[test]
fn altered_objective_binding_keys_values_ranks_and_threshold_do_not_prove() {
    let text = source(
        "holds(m.attempts = 0) until holds(m.delivered)",
        "every scheduler",
        ">=",
        "0.25",
    );
    let request = proof(&text, SNAPSHOT);
    for changed in [
        mutate(&request, |doc| doc["objective"]["event"] = json!("always")),
        mutate(&request, |doc| doc["objective"]["targets"] = json!([])),
        mutate(&request, |doc| doc["objective"]["failures"] = json!([])),
        mutate(&request, |doc| {
            doc["values"].as_array_mut().unwrap().pop();
        }),
        mutate(&request, |doc| {
            alter_keys(doc, |key| key[5] = json!(["foreign-monitor"]))
        }),
        mutate(&request, |doc| {
            doc["objective"]["failures"] = doc["objective"]["targets"].clone()
        }),
        mutate(&request, |doc| {
            doc["objective"]["optimization"] = json!("maximum")
        }),
        mutate(&request, |doc| {
            doc["objective"]["profile"] = json!("filament.probability-objective/reachability/v1")
        }),
        mutate(&request, |doc| {
            doc["objective"]["fairness"] = json!(["foreign"])
        }),
        mutate(&request, |doc| alter_keys(doc, |key| key[1] = Value::Null)),
        mutate(&request, |doc| {
            alter_keys(doc, |key| key[1]["identity"] = json!("foreign"))
        }),
        mutate(&request, |doc| {
            alter_keys(doc, |key| key[4] = json!(["foreign"]))
        }),
        mutate(&request, |doc| {
            doc["values"][0]["value"] = json!({"numerator":"1","denominator":"1"})
        }),
        mutate(&request, |doc| {
            for row in doc["ranking"].as_array_mut().unwrap() {
                row["rank"] = json!(0);
            }
        }),
    ] {
        let (code, output) = run(&changed);
        assert_ne!(code, 0, "altered document accepted: {output}");
    }
    let mut stronger = request.clone();
    replace_source(&mut stronger, &text.replace("0.25", "0.333333333333333333"));
    assert_ne!(run(&stronger).0, 0);
    let mut other = request;
    replace_source(&mut other, &text.replace("m.attempts = 0", "false"));
    assert_ne!(run(&other).0, 0);
}

#[trace(
    "TC-636",
    "TC-637",
    "FR-201-AC-17",
    "FR-282-AC-14",
    "FR-202-AC-17",
    "FR-202-AC-18"
)]
#[test]
fn missed_state_predicate_bounds_retain_independently_replayed_native_refutations() {
    for event in [
        "holds(m.attempts = 0) until holds(m.delivered)",
        "always holds(m.attempts = 0 or m.delivered or m.attempts = 2)",
    ] {
        let (document, settlement) = request(
            &source(event, "every scheduler", ">=", "0.9"),
            SNAPSHOT,
            ExactProbLimits::default(),
        );
        assert!(document.is_none());
        // `request` requires the retained native token and independently
        // replays its complete claim, binding and semantic paths.
        let fsl_analyze::analyze::AnalysisSettlement::Terminal(terminal) = settlement else {
            panic!("native state-event refutation must settle a terminal record");
        };
        assert!(matches!(
            terminal.value().native_value(),
            fsl_replay::TerminalValue::Refuted
        ));
        assert!(terminal.exact_certificate_document().is_none());
    }
}

#[trace("TC-636", "FR-201-AC-18", "FR-282-AC-15")]
#[test]
fn original_cycles_remain_unsupported_even_behind_initial_success_or_failure() {
    for event in [
        "holds(false) until holds(m.attempts = 0)",
        "always holds(false)",
    ] {
        let text = source(
            event,
            "every scheduler",
            if event.starts_with("always") {
                "<="
            } else {
                ">="
            },
            "0.5",
        );
        let mut request = proof(&text, SNAPSHOT);
        let cyclic = text
            .replace("self.attempts < 2", "true")
            .replace(
                "self.attempts - pre(self.attempts) = 1",
                "self.attempts = pre(self.attempts)",
            )
            .replace(
                "terminal Stop using v on M when { self.delivered or self.attempts = 2 };",
                "",
            );
        replace_source(&mut request, &cyclic);
        let (code, output) = run(&request);
        assert_ne!(code, 0);
        assert_eq!(output["status"], "unsupported", "{output}");
    }
}

#[trace("TC-636", "FR-201-AC-18", "FR-282-AC-15")]
#[test]
fn caller_limits_and_cancellation_never_return_truth_or_evidence() {
    let original = proof(
        &source(
            "holds(false) until holds(m.attempts = 0)",
            "every scheduler",
            ">=",
            "0.5",
        ),
        SNAPSHOT,
    );
    for name in [
        "bytes",
        "storage_bytes",
        "states",
        "edges",
        "scalar_bits",
        "expansion",
    ] {
        let mut limited = original.clone();
        limited["limits"][name] = json!(0);
        let (code, output) = run(&limited);
        assert_ne!(code, 0, "{name}: {output}");
        assert!(output.get("value").is_none(), "{name}: {output}");
        assert!(output.get("certificate").is_none());
    }
    let mut original_graph = original.clone();
    original_graph["limits"]["states"] = json!(1);
    assert_ne!(
        run(&original_graph).0,
        0,
        "initial absorption cannot bypass original graph limits"
    );
    let mut arithmetic = original.clone();
    arithmetic["limits"]["stages"]["accounting.work_units"] = json!(0);
    assert_ne!(run(&arithmetic).0, 0);
    let (code, output) = super::bounded::run_with(&original, &["--cancel"]);
    assert_ne!(code, 0);
    assert!(output.get("value").is_none());
}

#[trace("TC-636", "FR-201-AC-15", "FR-201-AC-16")]
#[test]
fn initial_terminal_predicates_use_infinite_stutter() {
    let mut snapshot: Value = serde_json::from_slice(SNAPSHOT).unwrap();
    snapshot["populations"][0]["objects"][0]["fields"]["attempts"]["integer"] = json!("2");
    let snapshot = serde_json::to_vec(&snapshot).unwrap();
    for (event, operator, threshold, expected) in [
        ("always holds(not m.delivered)", ">=", "0.5", "1"),
        (
            "holds(not m.delivered) until holds(m.delivered)",
            "<=",
            "0.5",
            "0",
        ),
    ] {
        let request = proof(
            &source(event, "every scheduler", operator, threshold),
            &snapshot,
        );
        let (code, output) = run(&request);
        assert_eq!(code, 0, "{output}");
        assert_eq!(
            output["value"],
            json!({"numerator":expected,"denominator":"1"})
        );
        assert_eq!(document(&request)["values"].as_array().unwrap().len(), 1);
    }
}

#[trace("TC-636", "FR-201-AC-18", "FR-282-AC-15")]
#[test]
fn every_independent_checker_poll_preserves_cancellation_including_graph_expansion() {
    use filament_checked::key::DeclarationKey;
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::model::{ExpansionLimits, PopulationUniverse};
    use fsl_replay::{
        ProbabilityCheckSubject, ProbabilityDocumentError, ProbabilityDocumentLimits,
        ProbabilitySubjectInput,
    };
    use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, OnceLock};
    let text = source(
        "holds(m.attempts = 0) until holds(m.delivered)",
        "every scheduler",
        ">=",
        "0.25",
    );
    let proof = proof(&text, SNAPSHOT);
    let bytes = proof["certificate"].as_str().unwrap().as_bytes();
    let (checked, packages) = super::bounded::compile_source(&text);
    let stages = fsl_replay::spine::SpineLimits::default();
    let document = DocumentRef {
        authority: "test".to_owned(),
        identity: "s0".to_owned(),
    };
    let snapshots = [(document.clone(), SNAPSHOT.to_vec())]
        .into_iter()
        .collect();
    let subject = ProbabilityCheckSubject::from_checked(
        checked.package(),
        ProbabilitySubjectInput {
            packages: &packages,
            snapshots: &snapshots,
            initial: vec![document],
            universes: vec![PopulationUniverse {
                population: DeclarationKey {
                    package: "test/link".to_owned(),
                    node: "ix://test/link/msgs".to_owned(),
                },
                keys: vec!["m".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: stages.model,
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 100_000,
                },
                evaluation_live_occurrences: 1_048_576,
                accounting_work_units: 1_000_000,
                meter: fsl_replay::AccountingLimits::default().0,
                emit: stages.package.emit(),
            },
        },
        &Cancel::new(),
    )
    .unwrap();
    let graph = checked.package().checker_record();
    let claims = graph.checked().probabilistic_model().claims();
    let item = claim_identity(fsl_replay::ClaimRef::new(
        &claims[0],
        &graph.probabilistic_facts().claims()[0],
    ))
    .unwrap();
    let limits = ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 8_000_000,
        states: 100,
        edges: 1000,
        scalar_bits: 128,
        accounting: fsl_replay::AccountingLimits::default().0,
    };
    let run = |cancel: &Cancel| subject.check_document(claims, &item, bytes, limits, cancel);
    let live = Cancel::new();
    let _count = live.count_charges();
    assert!(matches!(
        run(&live),
        Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(_))
    ));
    let total = live.charges();
    assert!(total > 0);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        for at in 1..=total {
            let slot = Arc::new(OnceLock::<Cancel>::new());
            let weak = Arc::downgrade(&slot);
            let seen = Arc::new(AtomicU32::new(0));
            let count = Arc::clone(&seen);
            let cancel = Cancel::observing(move || {
                if count.fetch_add(1, Ordering::Relaxed) + 1 == at {
                    weak.upgrade().unwrap().get().unwrap().cancel(cause);
                }
            });
            slot.set(cancel.clone()).unwrap();
            let result = run(&cancel);
            assert!(
                matches!(result, Err(ProbabilityDocumentError::Cancelled(actual)) if actual == cause),
                "poll {at}/{total}: {result:?}"
            );
            assert_eq!(seen.load(Ordering::Relaxed), at);
        }
    }
}

fn leaking_source(event: &str, scheduler: &str, operator: &str, threshold: &str) -> String {
    source(event, scheduler, operator, threshold)
        .replace(
            "self.attempts - pre(self.attempts) = 1 and self.delivered = (not lost) }\npre Ready_send_b",
            "self.attempts = pre(self.attempts) and self.delivered = (not lost) }\npre Ready_send_b",
        )
        .replace(
            "post Sent_send_b using v on M::Msg::send_b { self.attempts - pre(self.attempts) = 1",
            "post Sent_send_b using v on M::Msg::send_b { self.attempts - (if lost then 2 else 1) = 0",
        )
}

#[trace("TC-3184", "TC-3186", "FR-201-AC-62", "FR-201-AC-64")]
#[test]
fn cyclic_until_and_always_documents_are_checked_by_a_core_only_process() {
    // `send_a` loops while the message is lost, `send_b` gives up when it is.
    for (event, scheduler, operator, threshold, numerator, denominator, profile) in [
        (
            "holds(m.attempts <= 2) until holds(m.delivered)",
            "Even",
            ">=",
            "0.8",
            "4",
            "5",
            "cyclic-dtmc-state-predicate",
        ),
        (
            "holds(m.attempts <= 2) until holds(m.delivered)",
            "Even",
            "<=",
            "0.8",
            "4",
            "5",
            "cyclic-dtmc-state-predicate",
        ),
        (
            "always holds(not m.delivered)",
            "Even",
            ">=",
            "0.2",
            "1",
            "5",
            "cyclic-dtmc-state-predicate",
        ),
        (
            "always holds(not m.delivered)",
            "Even",
            "<=",
            "0.2",
            "1",
            "5",
            "cyclic-dtmc-state-predicate",
        ),
        (
            "holds(m.attempts <= 2) until holds(m.delivered)",
            "every scheduler",
            ">=",
            "0.75",
            "3",
            "4",
            "cyclic-mdp-state-predicate",
        ),
        (
            "always holds(not m.delivered)",
            "every scheduler",
            "<=",
            "0.25",
            "1",
            "4",
            "cyclic-mdp-state-predicate",
        ),
    ] {
        let text = leaking_source(event, scheduler, operator, threshold);
        let request = proof(&text, SNAPSHOT);
        let (code, output) = run(&request);
        assert_eq!(code, 0, "{event} {scheduler} {operator}: {output}");
        assert_eq!(
            output["value"],
            json!({"numerator": numerator, "denominator": denominator})
        );
        let doc = document(&request);
        assert_eq!(
            doc["objective"]["profile"],
            format!("filament.probability-objective/{profile}/v1")
        );
        assert_eq!(
            doc["objective"]["event"],
            if event.starts_with("always") {
                "always"
            } else {
                "until"
            }
        );
        assert_eq!(
            doc["objective"]["optimization"],
            if scheduler == "Even" {
                "workload"
            } else {
                "maximum"
            }
        );
        assert!(doc["objective"].get("failures").is_none());
        // Each altered document is stopped by the existing rule and locus.
        for (label, changed, code, status, rule, at) in [
            (
                "event",
                mutate(&request, |doc| {
                    doc["objective"]["event"] = json!(if event.starts_with("always") {
                        "until"
                    } else {
                        "always"
                    })
                }),
                2,
                "refused",
                None,
                None,
            ),
            (
                "targets",
                mutate(&request, |doc| doc["objective"]["targets"] = json!([])),
                2,
                "refused",
                None,
                None,
            ),
            (
                "profile",
                mutate(&request, |doc| {
                    doc["objective"]["profile"] =
                        json!("filament.probability-objective/state-predicate/v1");
                    doc["objective"]["failures"] = json!([]);
                }),
                2,
                "unsupported",
                None,
                None,
            ),
            (
                "fairness",
                mutate(&request, |doc| {
                    doc["objective"]["fairness"] = json!(["foreign"])
                }),
                2,
                "unsupported",
                None,
                None,
            ),
            (
                "dropped row",
                mutate(&request, |doc| {
                    doc["values"].as_array_mut().unwrap().pop();
                }),
                1,
                "rejected",
                Some("malformed"),
                Some("member"),
            ),
            (
                "ranks",
                mutate(&request, |doc| {
                    for row in doc["ranking"].as_array_mut().unwrap() {
                        row["rank"] = json!(0);
                    }
                }),
                1,
                "rejected",
                Some("rank-broken"),
                Some("product_key"),
            ),
            (
                "initial value",
                mutate(&request, |doc| {
                    doc["values"][0]["value"] = json!({"numerator":"1","denominator":"1"})
                }),
                1,
                "rejected",
                Some("inequality-fails"),
                Some("product_key"),
            ),
        ] {
            let (actual, output) = run(&changed);
            assert_eq!(actual, code, "{label}: {output}");
            assert_eq!(output["status"], status, "{label}: {output}");
            if let Some(rule) = rule {
                assert_eq!(output["rule"], rule, "{label}: {output}");
            }
            if let Some(at) = at {
                assert!(output["at"].get(at).is_some(), "{label}: {output}");
            }
        }
        for (label, changed, status, reason) in [
            (
                "nonreduced",
                mutate(&request, |doc| {
                    doc["values"][0]["value"] = json!({"numerator":"2","denominator":"4"})
                }),
                "refused",
                "invalid_runtime_input: malformed probability certificate",
            ),
            (
                "lower",
                mutate(&request, |doc| doc["kind"] = json!("lower")),
                "unsupported",
                "unsupported probability certificate profile",
            ),
            (
                "upper",
                mutate(&request, |doc| doc["kind"] = json!("upper")),
                "unsupported",
                "unsupported probability certificate profile",
            ),
            (
                "interval",
                mutate(&request, |doc| doc["kind"] = json!("interval")),
                "unsupported",
                "unsupported probability certificate profile",
            ),
        ] {
            let (actual, output) = run(&changed);
            assert_eq!(actual, 2, "{label}: {output}");
            assert_eq!(output["status"], status, "{label}: {output}");
            assert_eq!(output["reason"], reason, "{label}: {output}");
        }
        let stricter = if operator == ">=" { "0.95" } else { "0.05" };
        let mut stronger = request.clone();
        replace_source(&mut stronger, &text.replace(threshold, stricter));
        let (code, rejected) = run(&stronger);
        assert_eq!(code, 1, "{rejected}");
        assert_eq!(rejected["rule"], "threshold-missed");
    }
}
