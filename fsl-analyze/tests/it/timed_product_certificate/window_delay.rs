// SPDX-License-Identifier: AGPL-3.0-or-later
//! Physical-time weights in a finite Given window, independently rebuilt.

use super::*;

fn original_limits(world: &World, claim: &str) -> fsl_replay::ProbabilityDocumentLimits {
    let original = request(world, claim);
    fsl_replay::ProbabilityDocumentLimits::for_exact(
        &original.limits,
        original.subject.simulation.meter,
    )
}

/// The check with its own work scope: the result and the work it consumed.
fn check_measured(
    world: &World,
    claim: &str,
    document: &Value,
    limits: fsl_replay::ProbabilityDocumentLimits,
) -> (
    Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
    u64,
) {
    let claims = world.package.graph().probabilistic_model().claims();
    let identity = claim_identity(
        world
            .package
            .graph()
            .probabilistic_model()
            .claim(claim)
            .expect("original claim"),
    )
    .expect("original identity");
    let scope = filament_exact::WorkScope::new(limits.accounting);
    let result = world.checker().check_document_as_with_work_scope(
        claims,
        &identity,
        &serde_json::to_vec(document).expect("certificate JSON"),
        fsl_replay::CertificateRole::Claim,
        limits,
        &Cancel::new(),
        &scope,
    );
    (result, scope.consumed_work())
}

fn check_with_limits(
    world: &World,
    claim: &str,
    document: &Value,
    limits: fsl_replay::ProbabilityDocumentLimits,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let claims = world.package.graph().probabilistic_model().claims();
    let identity = claim_identity(
        world
            .package
            .graph()
            .probabilistic_model()
            .claim(claim)
            .expect("original claim"),
    )
    .expect("original identity");
    world.checker().check_document(
        claims,
        &identity,
        &serde_json::to_vec(document).expect("certificate JSON"),
        limits,
        &Cancel::new(),
    )
}

fn check(
    world: &World,
    claim: &str,
    document: &Value,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_with_limits(world, claim, document, original_limits(world, claim))
}

fn assert_accepted(world: &World, claim: &str, document: &Value) {
    let checked = check(world, claim, document);
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "original source checker: {checked:?}"
    );
}

fn source(send: &str, reply: &str, horizon: &str, predicate: &str, bound: &str) -> World {
    source_at(
        send,
        reply,
        horizon,
        predicate,
        &format!("<= {bound}"),
        "on origin",
    )
}

fn source_at(
    send: &str,
    reply: &str,
    horizon: &str,
    predicate: &str,
    bound: &str,
    activation: &str,
) -> World {
    timed_world::world(
        &timed_world::document(&["x"], &[("send", &["phase"]), ("reply", &["phase"])]),
        PROFILES,
        &source_body(send, reply, horizon, predicate, bound, activation),
    )
}

fn source_body(
    send: &str,
    reply: &str,
    horizon: &str,
    predicate: &str,
    bound: &str,
    activation: &str,
) -> String {
    format!(
            "{}\
             pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
             post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
             delay M::Call::send ~ discrete {{ {send}: 1 }};\n\
             delay M::Call::reply ~ discrete {{ {reply}: 1 }};\n\
             workload All on M {{ weight Call::send = 1; weight Call::reply = 1; }}\n\
             probabilistic Claim using ev on M over (c: M::Call) under All {activation} \
             {{ mean of (fraction holds({predicate}) over [0, {horizon}] weighted by delay) {bound} }}\n",
            timed_world::DENSE,
    )
}

#[trace("FR-254-AC-13", "FSpec-FR-420-AC-22")]
#[test]
fn delay_window_clock_guard_keeps_its_existing_source_check_refusal() {
    let body = source_body(
        "2 ms",
        "10 ms",
        "5 ms",
        "c.phase = 1",
        ">= 0.99",
        "on each (q: M::Call) when (q.x >= 2 ms)",
    );
    let refusals = timed_world::try_refusals(
        &timed_world::document(&["x"], &[("send", &["phase"]), ("reply", &["phase"])]),
        PROFILES,
        &body,
    )
    .expect_err("the existing clock-reading guard boundary emits no package");
    let [refusal] = refusals.as_slice() else {
        panic!("one clock guard refusal: {refusals:?}");
    };
    assert_eq!(
        (refusal.cause.code(), refusal.cause.cause()),
        (
            fsl_foundation::diagnostic::Code::UnsupportedConstruct,
            Some("not-yet-implemented")
        )
    );
    let fsl_semantics::check::CheckCause::TimedNotChecked {
        construct: fsl_semantics::check::TimedConstruct::ClockReadingPredicate,
        span,
    } = refusal.cause.as_ref()
    else {
        panic!("original clock guard cause: {refusal:?}");
    };
    let text = timed_world::unit_text(timed_world::PACKAGE, PROFILES, &body);
    assert_eq!(&text[span.start..span.end], "q.x");
}

#[trace("FR-204-AC-57", "FR-204-AC-59", "FR-921-AC-38", "FR-875-AC-11")]
#[test]
fn delay_window_later_activation_has_its_own_hand_value_and_authenticated_root() {
    // Origin includes two false milliseconds (3/5). Activation at Send
    // starts a fresh five-millisecond window, all spent in phase1 (1).
    let origin = source("2 ms", "10 ms", "5 ms", "c.phase = 1", "0.6");
    assert_eq!(proved_value(&settle(&origin, "Claim")), ratio(3, 5));
    let later = later_source();
    let record = settle(&later, "Claim");
    assert_eq!(proved_value(&record), ratio(1, 1));
    let proof: Value = serde_json::from_slice(
        record
            .terminal()
            .expect("proved")
            .exact_certificate_document()
            .expect("conditional certificate"),
    )
    .expect("JSON");
    assert_accepted(&later, "Claim", &proof);
    let root = &proof["roots"][0];
    assert_ne!(
        root["activations"][0]["key"], root["initial"],
        "Send is not the initial activation"
    );
    let mut altered = proof.clone();
    altered["roots"][0]["activations"][0]["key"] = root["initial"].clone();
    assert!(
        !matches!(
            check(&later, "Claim", &altered),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ),
        "the original guard does not activate at phase0"
    );
}

fn later_source() -> World {
    // FR-875's existing window profile uses its on-each binder, with no
    // separate over binder. The two-binder profile remains unfinished.
    let body = source_body(
        "2 ms",
        "10 ms",
        "5 ms",
        "c.phase = 1",
        ">= 0.99",
        "on each (c: M::Call) when (c.phase = 1)",
    )
    .replace("over (c: M::Call) ", "");
    timed_world::world(
        &timed_world::document(&["x"], &[("send", &["phase"]), ("reply", &["phase"])]),
        PROFILES,
        &body,
    )
}

#[trace("FR-204-AC-59")]
#[test]
fn delay_window_on_each_preserves_original_work_storage_and_cancel() {
    let world = later_source();
    let engines = Engines::fsl().expect("engines");
    let run = |request, cancel: &Cancel| {
        let analysis_request = request;
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                analysis_request,
            )],
            cancel,
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0)
    };
    for bound in [0_u64, 1_u64] {
        let mut limited = request(&world, "Claim");
        limited.subject.simulation.meter.work_units = bound;
        let record = run(limited, &Cancel::new());
        assert!(
            matches!(record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::EvaluationMeter { counter: filament_exact::LimitKind::WorkUnits }, value, ..
            })) if *value == bound),
            "original on-each work {bound}: {record:#?}"
        );
        assert!(
            record.exact_probabilistic.is_none() && record.probabilistic_counterexample.is_none()
        );
    }
    let mut limited = request(&world, "Claim");
    limited.limits.document.storage_bytes = 1;
    let record = run(limited, &Cancel::new());
    assert!(
        matches!(record.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes, value: 1, required: Some(required),
        })) if required > &Integer::from(1_u64)),
        "original on-each storage: {record:#?}"
    );
    assert!(record.exact_probabilistic.is_none() && record.probabilistic_counterexample.is_none());
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Deadline);
    let record = run(request(&world, "Claim"), &cancel);
    assert!(matches!(
        record.terminal().expect("cancelled").value(),
        TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: filament_exact::CancelCause::Deadline
        })
    ));
    assert!(record.exact_probabilistic.is_none() && record.probabilistic_counterexample.is_none());
}

#[trace("FR-204-AC-59")]
#[test]
fn delay_window_source_retains_actual_storage_denial_and_cancellation() {
    let world = source("2 ms", "10 ms", "5 ms", "c.phase = 1", "0.6");
    let engines = Engines::fsl().expect("engines");
    let mut limited = request(&world, "Claim");
    limited.limits.document.storage_bytes = 1;
    let analysis_request = limited;
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &engines,
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
        )],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert!(
        matches!(record.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes, value: 1, required: Some(required),
        })) if required > &Integer::from(1_u64)),
        "{record:#?}"
    );
    assert!(record.exact_probabilistic.is_none() && record.probabilistic_counterexample.is_none());
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Deadline);
    let analysis_request = request(&world, "Claim");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &engines,
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
        )],
        &cancel,
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert!(matches!(
        record.terminal().expect("a cancellation record").value(),
        TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: filament_exact::CancelCause::Deadline
        })
    ));
    assert!(record.exact_probabilistic.is_none() && record.probabilistic_counterexample.is_none());
}

#[trace(
    "FR-196-AC-32",
    "FR-204-AC-59",
    "FR-920-AC-15",
    "FR-921-AC-38",
    "FSpec-FR-725-AC-24"
)]
#[test]
fn scaled_delay_window_retains_original_unit_sums_and_idle_tail() {
    let world = source("0.5 ms", "1.5 ms", "2.5 ms", "c.phase = 1", "0.6");
    let record = settle(&world, "Claim");
    assert_eq!(proved_value(&record), ratio(3, 5));
    let proof = document(&record);
    assert_accepted(&world, "Claim", &proof);
    // FR-921-AC-38: exhausting the work limit stops the reconstruction before
    // acceptance. Measure the work W the accepted check consumes: limit W
    // accepts and limit W - 1 stops on WorkUnits. (The streamed certificate
    // writer of #5026 charges less than the old buffered one, so the default
    // 1,000,000 limit no longer exhausts on this certificate.)
    let (accepted, work) =
        check_measured(&world, "Claim", &proof, original_limits(&world, "Claim"));
    assert!(accepted.is_ok(), "{accepted:?}");
    assert!(work > 0, "the check consumes work");
    let mut exact = original_limits(&world, "Claim");
    exact.accounting.work_units = work;
    let (at_limit, _) = check_measured(&world, "Claim", &proof, exact);
    assert!(at_limit.is_ok(), "limit W accepts: {at_limit:?}");
    let mut short = original_limits(&world, "Claim");
    short.accounting.work_units = work - 1;
    let (bounded, _) = check_measured(&world, "Claim", &proof, short);
    assert!(
        matches!(bounded, Err(ProbabilityDocumentError::Accounting(ref cause))
        if cause.limit_kind == filament_exact::LimitKind::WorkUnits && cause.limit == work - 1),
        "limit W - 1 retains the actual work stop: {bounded:?}"
    );
    let keys = document_keys(&proof);
    let complete: Vec<_> = keys.iter().filter(|key| key[5][2] == "complete").collect();
    assert!(
        !complete.is_empty(),
        "the exact value has a complete window row"
    );
    assert!(
        complete.iter().all(|key| {
            key[6][0] == "weighted-fraction"
                && key[6][1] == "delay"
                && key[6][2][0] == "declared"
                && key[6][3] == json!(["3", "2"])
                && key[6][4] == json!(["5", "2"])
        }),
        "terminal sums must be physical 3/2 and 5/2 ms, not scale-2 ticks: {complete:?}"
    );
}

#[trace(
    "FR-204-AC-59",
    "FR-921-AC-38",
    "FSpec-FR-725-AC-23",
    "FSpec-FR-725-AC-24"
)]
#[test]
fn delay_window_endpoint_has_zero_duration_and_clock_free_truth_uses_actual_data() {
    // The operation at exactly H changes P but contributes no time to it.
    let at_end = source("5 ms", "10 ms", "5 ms", "c.phase = 1", "0.1");
    assert_eq!(proved_value(&settle(&at_end, "Claim")), ratio(0, 1));
    // Zero-time send sets the keyed discrete phase before the positive wait.
    // No private delay changes that phase or P; the idle tail preserves it.
    let at_zero = source("0 ms", "2 ms", "5 ms", "c.phase = 1", "0.4");
    let record = settle(&at_zero, "Claim");
    assert_eq!(proved_value(&record), ratio(2, 5));
    assert_accepted(&at_zero, "Claim", &document(&record));
}

#[trace("FR-196-AC-32", "FR-204-AC-59", "FR-921-AC-38")]
#[test]
fn a_compared_delay_fraction_pays_the_hand_indicator() {
    let original = source_body(
        "2 ms",
        "10 ms",
        "5 ms",
        "c.phase = 1",
        "<= 0.6",
        "on origin",
    );
    let mean = "mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by delay) <= 0.6";
    assert!(original.contains(mean));
    for (bound, expected) in [("rational(3, 5)", true), ("rational(1, 2)", false)] {
        let body = original.replace(mean, &format!(
            "probability >= 0.5 [fraction holds(c.phase = 1) over [0, 5 ms] weighted by delay <= {bound}]"));
        let world = timed_world::world(
            &timed_world::document(&["x"], &[("send", &["phase"]), ("reply", &["phase"])]),
            PROFILES,
            &body,
        );
        let record = if expected {
            settle(&world, "Claim")
        } else {
            settle_witness_tampered(&world, "Claim", |witness| {
                let [path] = witness.paths.as_slice() else {
                    panic!("the deterministic source has one failing path");
                };
                let terminal = path.steps.last().expect("the Reply completes the window");
                assert_eq!(terminal.elapsed, ratio(10, 1), "preserve the actual draw");
                let key: Value = serde_json::from_slice(terminal.post_key.as_bytes())
                    .expect("the producer's native key");
                assert_eq!(key[4][1][5], json!(["window", "5", "5"]));
                assert_eq!(key[5][2], "complete");
                assert_eq!(key[6][3], json!(["3", "1"]));
                assert_eq!(key[6][4], json!(["5", "1"]));
            })
        };
        if expected {
            assert_eq!(proved_value(&record), ratio(1, 1));
            assert_accepted(&world, "Claim", &document(&record));
        } else {
            assert!(
                is_refuted(&record),
                "the exact fraction3/5 exceeds1/2: {record:#?}"
            );
            assert_eq!(
                record
                    .probabilistic_counterexample
                    .as_ref()
                    .expect("replayed indicator refutation")
                    .mass(),
                Some(&ratio(1, 1))
            );
        }
    }
}

#[trace("FSpec-FR-407-AC-22", "FR-204-AC-30", "FR-204-AC-38")]
#[test]
fn a_compared_reward_fraction_preserves_its_legacy_crossing_clock() {
    let original = source_body(
        "2 ms",
        "10 ms",
        "5 ms",
        "c.phase = 1",
        "<= 0.6",
        "on origin",
    );
    let body = original
        .replace(
            "workload All on M",
            "reward cost on M::Call::send = 1;\n\
             reward cost on M::Call::reply = 3;\n\
             workload All on M",
        )
        .replace(
            "mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by delay) <= 0.6",
            "probability >= 0.5 [fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost <= rational(1, 2)]",
        );
    let world = timed_world::world(
        &timed_world::document(&["x"], &[("send", &["phase"]), ("reply", &["phase"])]),
        PROFILES,
        &body,
    );
    // Outgoing costs are1 at phase0 and3 at phase1: the hand fraction3/4
    // exceeds1/2. Unlike a Delay sum, the legacy window clock passes H.
    let record = settle_witness_tampered(&world, "Claim", |witness| {
        let [path] = witness.paths.as_slice() else {
            panic!("the deterministic source has one failing path");
        };
        let terminal = path.steps.last().expect("the Reply crosses the horizon");
        assert_eq!(terminal.elapsed, ratio(10, 1));
        let key: Value =
            serde_json::from_slice(terminal.post_key.as_bytes()).expect("the legacy native key");
        assert_eq!(key[4][1][5], json!(["window", "5", "6"]));
    });
    assert!(
        is_refuted(&record),
        "the hand fraction3/4 exceeds1/2: {record:#?}"
    );
    assert_eq!(
        record
            .probabilistic_counterexample
            .as_ref()
            .expect("replayed legacy reward refutation")
            .mass(),
        Some(&ratio(1, 1))
    );
}

#[trace("FR-204-AC-59", "FR-921-AC-38", "FSpec-FR-725-AC-25")]
#[test]
fn duration_certificate_rejects_changed_sum_unit_phase_and_clock_reading_claim() {
    let world = source("2 ms", "10 ms", "5 ms", "c.phase = 1", "0.6");
    let proof = document(&settle(&world, "Claim"));
    for member in ["sum", "unit", "phase", "noncanonical"] {
        let mut changed = proof.clone();
        for row in changed["values"].as_array_mut().expect("rows") {
            let bytes = URL_SAFE_NO_PAD
                .decode(row["state"].as_str().expect("key"))
                .expect("base64");
            let mut key: Value = serde_json::from_slice(&bytes).expect("native key");
            if key[5][2] == "complete" {
                match member {
                    "sum" => key[6][3] = json!(["4", "1"]),
                    "unit" => key[6][2] = Value::Null,
                    "phase" => key[5][2] = json!("collecting"),
                    "noncanonical" => key[6][3] = json!(["03", "01"]),
                    _ => unreachable!(),
                }
                row["state"] = json!(URL_SAFE_NO_PAD
                    .encode(fsl_foundation::canonical_json::encode(&key).expect("canonical JSON")));
                break;
            }
        }
        let checked = check(&world, "Claim", &changed);
        assert!(
            matches!(
                checked,
                Err(ProbabilityDocumentError::Malformed)
                    | Ok(ExactProbabilityCertificateCheck::Rejected(
                        fsl_replay::ProbabilityCertificateRejection {
                            rule: ProbabilityCertificateRule::Malformed,
                            ..
                        }
                    ))
            ),
            "{member}: malformed duration key, got {checked:?}"
        );
    }
    // The delivered monitor retains the clock-free profile. A clock P can
    // change during a delay while its held observation stays unchanged.
    let clock = source("2 ms", "10 ms", "5 ms", "c.x >= 3 ms", "0.6");
    assert!(clock
        .package
        .graph()
        .probabilistic_model()
        .claim("Claim")
        .expect("claim")
        .reads_clock());
    let stopped = settle(&clock, "Claim");
    assert!(stopped.terminal().is_none_or(|terminal| !matches!(
        terminal.value(),
        TerminalValue::Proved { .. } | TerminalValue::Refuted
    )));
    assert!(!matches!(
        check(&clock, "Claim", &proof),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
}

/// An `on origin` window certificate keeps the origin key layout: a key
/// rewritten to carry an instance and `"active"` is malformed at `values`.
#[trace("FR-204-AC-57")]
#[test]
fn origin_window_certificate_rejects_a_key_rewritten_with_an_instance() {
    let world = source("2 ms", "10 ms", "5 ms", "c.phase = 1", "0.6");
    let mut proof = document(&settle(&world, "Claim"));
    let row = &mut proof["values"].as_array_mut().expect("rows")[0];
    let bytes = URL_SAFE_NO_PAD
        .decode(row["state"].as_str().expect("key"))
        .expect("base64");
    let mut key: Value = serde_json::from_slice(&bytes).expect("native key");
    key[2] = key[1].clone();
    key[1] = Value::Null;
    key[3] = json!("active");
    row["state"] = json!(URL_SAFE_NO_PAD
        .encode(fsl_foundation::canonical_json::encode(&key).expect("canonical JSON")));
    let checked = check(&world, "Claim", &proof);
    assert!(
        matches!(
            checked,
            Err(ProbabilityDocumentError::Malformed
                | ProbabilityDocumentError::MalformedMember("values"))
                | Ok(ExactProbabilityCertificateCheck::Rejected(
                    fsl_replay::ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::Malformed,
                        ..
                    }
                ))
        ),
        "an origin key with an instance is malformed: {checked:?}"
    );
}
