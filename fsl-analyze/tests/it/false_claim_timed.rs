// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 AC-16/AC-17 seeds on the timed routes. Each seed is a forged,
//! structurally self-consistent certificate for a false claim that the
//! checker must reject by a semantic rule. The truth of each claim is
//! computed by the definitional reference from the checked package, never by
//! the analyzer.

use std::cell::{Cell, RefCell};

use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::{
    analyze_items, exact_probabilistic_item, exact_probabilistic_item_tampered,
    exact_probabilistic_item_witness_tampered, AnalyzeRecord, Engines,
};
use fsl_analyze::exact_probabilistic::{ExactProbLimits, ProductRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_foundation::RequestIndex;
use fsl_replay::{
    CertificateLocus, CertificateRule, ExactProbabilityCertificate,
    ExactProbabilityCertificateCheck, InconclusiveCause, ProbabilityCertificateRule,
    ProbabilityDocumentError, ProbabilityProductKey, TerminalValue,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::timed_world::{self, World};

const PROFILES: &str = "profile ev = \"filament.temporal.timed/v1\";\n";

pub(crate) fn rational(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn product_request<'a>(world: &'a World, claim: &str) -> ProductRequest<'a> {
    ProductRequest {
        subject: ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim: crate::claims::claim_ref(world.package.checker_record(), claim),
        limits: ExactProbLimits::default(),
    }
}

/// What analysis settles for `claim`.
pub(crate) fn settle(world: &World, claim: &str) -> AnalyzeRecord {
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item(
        RequestIndex::new(0),
        product_request(world, claim),
        crate::route::value_limits(),
    );
    {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0)
}

pub(crate) fn is_proved(record: &AnalyzeRecord) -> bool {
    matches!(
        record.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Proved { .. })
    )
}

/// QSL-3444's model: `first` is guarded by `x in (0, 1) ms` and resets `x`;
/// `third` sets `late` when `x < 1 ms and y > third_floor`; `y <= 3 ms` is
/// an invariant. The claim is `probability <= 1/2` of `late` within 4 ms over
/// every scheduler.
fn two_clock_world(third_floor: &str) -> World {
    let body = format!(
        "{}pre First using v on M::Call::first {{ self.x > 0 ms and self.x < 1 ms }}\n\
         post FirstDone using v on M::Call::first {{ self.x = 0 ms }}\n\
         pre Third using v on M::Call::third {{ self.x < 1 ms and self.y > {third_floor} }}\n\
         post ThirdDone using v on M::Call::third {{ self.late = true }}\n\
         time invariant Cap when {{ true }} {{ self.y <= 3 ms }}\n\
         probabilistic Max using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability <= 0.5 [ eventually[0 ms, 4 ms] holds(c.late) ] }}\n",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(&["x", "y"], &[("first", &["x"]), ("third", &["late"])]),
        PROFILES,
        &body,
    )
}

/// FR-1051-AC-17, seed QSL-3444 (R-18, region): the claim
/// `probability <= 1/2` of `eventually[0 ms, 4 ms] holds(c.late)` over every
/// scheduler is false, because `first` at 1/2 ms and `third` at 6/5 ms meet
/// both strict guards, which gives value 1. The reference fires that witness
/// here, and analysis refutes the claim. The checker half of the seed is the
/// test below; each test carries the FR-1051-AC-17 tag for its part.
#[trace("FR-1051-AC-17")]
#[test]
fn seed_qsl_3444_the_reference_fires_the_strict_witness_and_analysis_refutes_the_claim() {
    let falsity = two_clock_world("1 ms");
    let timed = &falsity.package.checked().timed_models()[0];
    let start = fsl_definitional_reference::ReferenceClockState::new(
        timed,
        vec![rational(0, 1), rational(0, 1)],
    )
    .expect("both clocks start at zero");
    let after_first = start
        .fire(timed, &rational(1, 2), "first")
        .expect("the reference fires first")
        .expect("first is enabled at 1/2 ms");
    // Hand derivation: x was reset at t = 1/2, so at t = 6/5 x = 7/10 < 1 and
    // y = 6/5 > 1, and 6/5 <= 3 meets the invariant: third is enabled.
    let after_third = after_first
        .fire(timed, &rational(7, 10), "third")
        .expect("the reference fires third")
        .expect("third is enabled 7/10 ms later");
    assert_eq!(after_third.values(), &[rational(7, 10), rational(6, 5)]);
    let record = settle(&falsity, "Max");
    assert!(!is_proved(&record));
    let terminal = record.terminal().expect("the claim settles");
    assert!(
        matches!(terminal.value(), TerminalValue::Refuted),
        "value 1 exceeds 1/2, so the claim is refuted: {:?}",
        terminal.value()
    );
}

/// Inspect the typed witness analysis refutes `claim` with.
fn inspect_refuting_witness(
    world: &World,
    claim: &str,
    inspect: impl Fn(&fsl_replay::ProbabilisticCounterexample),
) {
    let inspected = Cell::new(false);
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item_witness_tampered(
        RequestIndex::new(0),
        product_request(world, claim),
        |witness| {
            inspect(witness);
            inspected.set(true);
        },
        crate::route::value_limits(),
    );
    let record = {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    let terminal = record.terminal().expect("the claim settles");
    assert!(
        matches!(terminal.value(), TerminalValue::Refuted),
        "{claim} is refuted: {:?}",
        terminal.value()
    );
    assert!(inspected.get(), "a refutation has a witness");
}

/// On the digital route (no strict constraint) an operation that only resets a
/// clock leaves the discrete state unchanged and is still run. `first` is
/// enabled at `x = 1 ms` and resets `x`; `third` needs `x <= 0 ms` and
/// `y >= 1 ms`, so it fires only right after that reset (at the start
/// `x = y`). The scheduler takes both, the value is 1, and
/// `probability <= 1/2` is refuted.
#[trace("FR-204-AC-21")]
#[test]
fn a_digital_clock_only_operation_is_recorded_and_resets_its_clock() {
    let body = format!(
        "{}pre First using v on M::Call::first {{ self.x >= 1 ms and self.x <= 1 ms }}\n\
         post FirstDone using v on M::Call::first {{ self.x = 0 ms }}\n\
         pre Third using v on M::Call::third {{ self.x <= 0 ms and self.y >= 1 ms }}\n\
         post ThirdDone using v on M::Call::third {{ self.late = true }}\n\
         time invariant Cap when {{ true }} {{ self.y <= 3 ms }}\n\
         probabilistic Max using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability <= 0.5 [ eventually[0 ms, 4 ms] holds(c.late) ] }}\n",
        timed_world::DENSE,
    );
    let world = timed_world::world(
        &timed_world::document(&["x", "y"], &[("first", &["x"]), ("third", &["late"])]),
        PROFILES,
        &body,
    );
    inspect_refuting_witness(&world, "Max", |witness| {
        assert!(!witness.paths.is_empty());
        for path in &witness.paths {
            let operations: Vec<&str> = path
                .steps
                .iter()
                .filter_map(|step| {
                    let action = step.action.as_ref()?;
                    assert!(step.transition.is_some(), "{action:?}");
                    Some(action.operation.as_str())
                })
                .collect();
            let [.., reset, third] = operations.as_slice() else {
                panic!("a reset then third: {operations:?}");
            };
            assert!(reset.contains("Call/first"), "{operations:?}");
            assert!(third.contains("Call/third"), "{operations:?}");
        }
    });
}

/// The refuting witness's stated delays meet every guard: each operation step
/// names its transition, `first` fires with `x` strictly inside (0, 1) ms and
/// resets it, `third` fires with `x < 1 ms`, `y` past the floor and `y` within
/// the 3 ms invariant, inside the 4 ms window. `first` only resets `x`, so it
/// leaves the discrete state unchanged. The floor of 3/2 ms keys the clocks in
/// half-milliseconds, so the delays are also read back from a scale of two
/// ticks. Both claims are false with value one, attained: `first` at t1 in
/// (0, 1) and `third` at t with floor < t < t1 + 1.
#[trace("FR-204-AC-21")]
#[test]
fn a_strict_two_clock_refutation_carries_delays_that_meet_every_guard() {
    let zero = rational(0, 1);
    let one = rational(1, 1);
    for (third_floor, floor) in [("1 ms", rational(1, 1)), ("1.5 ms", rational(3, 2))] {
        let world = two_clock_world(third_floor);
        inspect_refuting_witness(&world, "Max", |witness| {
            assert!(!witness.paths.is_empty());
            for path in &witness.paths {
                // y is the time since the start; x since the last `first`.
                let mut y = zero.fixture_copy();
                let mut x = zero.fixture_copy();
                let mut thirds = 0;
                for step in &path.steps {
                    y = fixture_add(&y, &step.elapsed);
                    x = fixture_add(&x, &step.elapsed);
                    assert!(
                        !fixture_less(&rational(3, 1), &y),
                        "{third_floor}: invariant, y = {y:?}"
                    );
                    let Some(action) = &step.action else {
                        continue;
                    };
                    assert!(step.transition.is_some(), "{third_floor}: {action:?}");
                    if action.operation.contains("Call/first") {
                        assert!(
                            fixture_less(&zero, &x) && fixture_less(&x, &one),
                            "{third_floor}: first at x = {x:?}"
                        );
                        x = zero.fixture_copy();
                    } else {
                        assert!(
                            fixture_less(&x, &one) && fixture_less(&floor, &y),
                            "{third_floor}: third at {x:?}, {y:?}"
                        );
                        thirds += 1;
                    }
                }
                assert_eq!(thirds, 1, "{third_floor}: third sets `late`");
            }
        });
    }
}

/// The settlement of `claim` where the certificate of the claim's own graph
/// is built even though the bound fails and `tamper` alters it.
fn settle_tampered(
    world: &World,
    claim: &str,
    tamper: impl Fn(&mut ExactProbabilityCertificate),
) -> AnalyzeRecord {
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let item = exact_probabilistic_item_tampered(
        RequestIndex::new(0),
        product_request(world, claim),
        tamper,
        crate::route::value_limits(),
    );
    {
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![item],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0)
}

/// FR-1051-AC-17, seed QSL-3444, the checker half. The falsity world's claim
/// is false (value 1, above). The certificate of that world's own graph, with
/// every value set to 0 as the wrong maximum the bug produced, is
/// structurally self-consistent: the same states, targets and objective. The
/// checker rejects it by `InequalityFails`, a one-step equation that does not
/// hold: a target state must be worth 1, and the claim does not settle
/// `proved`.
#[trace("FR-1051-AC-17")]
#[test]
fn seed_qsl_3444_a_certificate_of_maximum_zero_is_rejected_for_the_strict_two_clock_claim() {
    let falsity = two_clock_world("1 ms");
    let record = settle_tampered(&falsity, "Max", |certificate| {
        for entry in &mut certificate.values {
            entry.value = rational(0, 1);
        }
    });
    let terminal = record.terminal().expect("the claim settles");
    assert!(
        matches!(
            terminal.value(),
            TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                rule: CertificateRule::InequalityFails,
                ..
            })
        ),
        "the value-0 certificate of the falsity world is rejected by a semantic rule: {:?}",
        terminal.value()
    );
}

/// FR-204's `Step`, closed: `step` runs at exactly 3 ms (guard `x >= 3 ms`,
/// invariant `x <= 3 ms` until then) and sets `late`. The seed claim
/// `always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(not c.late)` is under
/// every scheduler with the bound `bound`.
///
/// Its truth, by hand: the only behaviour has position 0 at 0 ms, the `step`
/// at 3 ms and stutters after 3 ms. Position 0 is the only position at 0 ms
/// and none is at 2 ms, so the value is 0 (the reference half is
/// `false_claim_corpus`'s QSL-3324 test over the same positions).
fn closed_step(name: &str, bound: &str) -> World {
    let body = format!(
        "{}\
         pre Step using v on M::Call::step {{ self.phase = 0 and self.x >= 3 ms }}\n\
         post Stepped using v on M::Call::step {{ self.phase = 1 and self.late = true }}\n\
         time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
         probabilistic {name} using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability {bound} [ always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(not c.late) ] }}\n",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("step", &["phase", "late", "x"])]),
        PROFILES,
        &body,
    )
}

/// Analysis of `claim` where the one certificate row of the initial key states
/// `value`: it is rejected `InequalityFails` at that key.
fn assert_initial_value_rejected(world: &World, claim: &str, value: Rational) {
    let forged = RefCell::new(Vec::new());
    let record = settle_tampered(world, claim, |certificate| {
        for entry in &mut certificate.values {
            if timed_world::is_window_origin(entry.state.as_bytes()) {
                assert_eq!(entry.value, rational(0, 1), "the true value is 0");
                entry.value = value.fixture_copy();
                forged.borrow_mut().push(entry.state.clone());
            }
        }
    });
    let forged = forged.into_inner();
    let [initial] = forged.as_slice() else {
        panic!("one initial row: {forged:?}");
    };
    assert!(!is_proved(&record));
    let terminal = record.terminal().expect("the claim settles");
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
        terminal.value()
    else {
        panic!("the certificate is rejected: {:?}", terminal.value());
    };
    assert_eq!(*rule, CertificateRule::InequalityFails);
    let CertificateLocus::ProbabilityProductState(actual) = at.as_locus() else {
        panic!("the rejection names the forged product state");
    };
    assert_eq!(actual, initial);
}

/// Seed QSL-3324 (FR-1051 seed table, R-18 timed product, region): the claim
/// `probability >= 0.99` of [`closed_step`] is false, its value being 0. A
/// certificate whose initial row states the value 1, that of a monitor which
/// reads a position at the 2 ms instant inside the delay, is rejected by the
/// checker's own window monitor, and the claim does not settle `proved`.
#[trace("FR-204-AC-21")]
#[trace("FR-1051-AC-17")]
#[test]
fn seed_qsl_3324_a_value_one_at_the_initial_key_is_rejected_for_the_closed_step() {
    let world = closed_step("NoTarget", ">= 0.99");
    assert_initial_value_rejected(&world, "NoTarget", rational(1, 1));
}

/// The rows a monitor reading positions inside a delay would write for the
/// closed `Step`: it reads `not late` at the 2 ms instant, so every state the
/// true monitor keys `reject` is keyed `accept`, and every state is worth 1.
/// The checker's own product does not reach those keys: `Malformed`.
#[trace("FR-204-AC-21", "FR-921-AC-3")]
#[test]
fn rows_of_a_monitor_reading_inside_a_delay_name_keys_the_checker_does_not_reach() {
    let world = closed_step("NoTarget", ">= 0.99");
    let renamed = RefCell::new(0);
    let record = settle_tampered(&world, "NoTarget", |certificate| {
        for entry in &mut certificate.values {
            let mut key: Value =
                serde_json::from_slice(entry.state.as_bytes()).expect("a canonical key");
            assert_ne!(key[5], json!(["window", ["accept"]]), "never accepted");
            if key[5] == json!(["window", ["reject"]]) {
                key[5] = json!(["window", ["accept"]]);
                entry.state = ProbabilityProductKey::from_canonical_bytes(
                    serde_json::to_vec(&key).expect("a key"),
                );
                *renamed.borrow_mut() += 1;
            }
            entry.value = rational(1, 1);
        }
        certificate
            .values
            .sort_by(|left, right| left.state.as_bytes().cmp(right.state.as_bytes()));
    });
    assert!(*renamed.borrow() > 0, "the true monitor rejects past 2 ms");
    assert!(!is_proved(&record));
    let terminal = record.terminal().expect("the claim settles");
    assert!(
        matches!(
            terminal.value(),
            TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                rule: CertificateRule::Malformed,
                at,
            }) if matches!(at.as_locus(), CertificateLocus::CertificateMember(fsl_replay::CertificateMember::Values))

        ),
        "the delay-reading rows are rejected: {:?}",
        terminal.value()
    );
}

/// The check entry's result for `document` as `claim`'s certificate.
fn check(
    world: &World,
    claim: &str,
    document: &Value,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let claim = crate::claims::claim_ref(world.package.checker_record(), claim);
    world.checker().check_document(
        world.package.checked().probabilistic_model().claims(),
        &fsl_analyze::analyze::claim_identity(claim).expect("an identity"),
        &serde_json::to_vec(document).expect("serializes"),
        fsl_replay::ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 16_000_000,
            states: 128,
            edges: 1024,
            scalar_bits: 128,
            state_edge_visits: ExactProbLimits::default().max_state_edge_visits,
        },
        &Cancel::new(),
    )
}

/// `document` with the residual of its initial key written as `residual`,
/// every other member unchanged and the rows kept in key order.
fn with_origin_residual(document: &Value, residual: &Value) -> Value {
    use base64::engine::general_purpose::URL_SAFE_NO_PAD;
    use base64::Engine as _;
    let bytes_of = |row: &Value| {
        URL_SAFE_NO_PAD
            .decode(row["state"].as_str().expect("an encoded key"))
            .expect("a base64 key")
    };
    let mut forged = document.clone();
    let rows = forged["values"].as_array_mut().expect("value rows");
    let mut changed = 0;
    for row in rows.iter_mut() {
        let bytes = bytes_of(row);
        if timed_world::is_window_origin(&bytes) {
            let mut key: Value = serde_json::from_slice(&bytes).expect("a canonical key");
            assert_eq!(serde_json::to_vec(&key).expect("a key"), bytes);
            key[5][1] = residual.clone();
            row["state"] = json!(URL_SAFE_NO_PAD.encode(serde_json::to_vec(&key).expect("a key")));
            changed += 1;
        }
    }
    assert_eq!(changed, 1, "one initial row");
    rows.sort_by_key(bytes_of);
    forged
}

/// FR-196 "Timed window monitor key" with FR-921 item 7: the checker reads a
/// document's window keys with its own reader, which repairs no spelling. The
/// accepted certificate of the closed `Step`'s `<= 0.01` claim, with its
/// initial residual's operands out of order or repeated and every value
/// unchanged, is refused `Malformed` when the key is read. A residual in
/// normal form that the product does not reach is instead rejected after the
/// rebuild, so the refusal is the reader's.
#[trace("FR-196-AC-9", "FR-921-AC-3")]
#[test]
fn a_non_normal_window_residual_is_refused_by_the_checkers_own_key_reader() {
    let world = closed_step("NoTarget", "<= 0.01");
    let record = settle(&world, "NoTarget");
    assert!(is_proved(&record), "{record:#?}");
    let bytes = record
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .expect("the proof retains its certificate document");
    let accepted: Value = serde_json::from_slice(bytes).expect("a JSON document");
    assert!(matches!(
        check(
            &world,
            "NoTarget",
            &with_origin_residual(&accepted, &timed_world::residual_at_origin())
        ),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
    let always = json!(["always", "0", "0", "0"]);
    let eventually = json!(["eventually", "1", "0", "0"]);
    for residual in [
        json!(["and", eventually, always]),
        json!(["and", always, eventually, eventually]),
    ] {
        let checked = check(
            &world,
            "NoTarget",
            &with_origin_residual(&accepted, &residual),
        );
        assert!(
            matches!(checked, Err(ProbabilityDocumentError::Malformed)),
            "{residual}: {checked:?}"
        );
    }
    let checked = check(
        &world,
        "NoTarget",
        &with_origin_residual(&accepted, &eventually),
    );
    assert!(
        matches!(
            &checked,
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                if rejection.rule == ProbabilityCertificateRule::Malformed
                    && rejection.at == fsl_replay::ProbabilityCertificateLocus::Member("values")
        ),
        "a normal residual the product does not reach: {checked:?}"
    );
}

/// A missing row rejects at `values` on both the digital deadline and region
/// window routes; the untouched certificates remain independently accepted.
#[trace("FR-921-AC-3")]
#[test]
fn missing_timed_value_rows_are_rejected_at_values() {
    for (world, claim) in [
        (retx_world("0.99"), "Delivery"),
        (closed_step("NoTarget", "<= 0.01"), "NoTarget"),
    ] {
        let record = settle(&world, claim);
        assert!(is_proved(&record), "{claim}: {record:#?}");
        let bytes = record
            .terminal()
            .and_then(|terminal| terminal.exact_certificate_document())
            .expect("the proof retains its certificate document");
        let mut document: Value = serde_json::from_slice(bytes).expect("a JSON document");
        assert!(matches!(
            check(&world, claim, &document),
            Ok(ExactProbabilityCertificateCheck::Accepted(_))
        ));
        assert!(document["values"]
            .as_array_mut()
            .expect("value rows")
            .pop()
            .is_some());
        let checked = check(&world, claim, &document);
        assert!(
            matches!(
                &checked,
                Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                    if rejection.rule == ProbabilityCertificateRule::Malformed
                        && rejection.at == fsl_replay::ProbabilityCertificateLocus::Member("values")
            ),
            "{claim}: {checked:?}"
        );
    }
}

/// The refuting witness of a single window above 0 over a free delay: the
/// concrete run is read against the window key, whose model clocks only the
/// run carries (its obligation clocks are the checker graph's), so the
/// reproduced witness is retained.
///
/// `step` fires from 0 to 3 ms (free delay, invariant `x <= 3 ms`) and sets
/// `late`; `eventually[1 ms, 4 ms] holds(c.late)` is 1, so `<= 0.01` is false.
#[trace("FR-204-AC-38")]
#[test]
fn the_concrete_witness_run_of_a_window_key_is_read_on_the_model_clocks_only() {
    let body = format!(
        "{}\
         pre Step using v on M::Call::step {{ self.phase = 0 }}\n\
         post Stepped using v on M::Call::step {{ self.phase = 1 and self.late = true }}\n\
         time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
         probabilistic Win using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability <= 0.01 [ eventually[1 ms, 4 ms] holds(c.late) ] }}\n",
        timed_world::DENSE,
    );
    let world = timed_world::world(
        &timed_world::document(&["x"], &[("step", &["phase", "late", "x"])]),
        PROFILES,
        &body,
    );
    inspect_refuting_witness(&world, "Win", |witness| {
        assert!(!witness.paths.is_empty(), "the reproduced witness is kept");
    });
}

/// QSL-3445's world: the elapsed quantile `0.4 ... <= 1 ms` of
/// `elapsed from holds(c.inflight) until holds(c.late) within 4 ms` over
/// every scheduler, on the `Skew` subject (a 1:1 draw at `first`).
pub(crate) fn seed_3445_world() -> World {
    use crate::timed_oracle::models;
    let measure = "elapsed from holds(c.inflight) until holds(c.late) within 4 ms";
    let text = models::every("Quantile", &format!("quantile 0.4 of ({measure}) <= 1 ms"))
        + &models::formula("Flying", "holds(c.inflight)")
        + &models::formula("Late", "holds(c.late)");
    models::skew(&text)
}

/// Seed QSL-3445 (FR-1051 seed table, R-18 region route), the analysis leg of
/// FR-1051-AC-17: the claim's value is 0, below the 0.4 quantile, so it is
/// false (hand derivation in `false_claim_corpus`). Analysis refutes it, never
/// settles it `proved`, and its refutation carries no proving certificate:
/// a `proved` result or a proving certificate fails the criterion.
#[trace("FR-1051-AC-17")]
#[test]
fn seed_qsl_3445_the_elapsed_quantile_is_refuted_and_never_proved() {
    let world = seed_3445_world();
    let record = settle(&world, "Quantile");
    assert!(!is_proved(&record));
    assert!(matches!(
        record.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Refuted)
    ));
    assert!(
        record
            .terminal()
            .and_then(|terminal| terminal.exact_certificate_document())
            .is_none(),
        "a refutation carries no certificate"
    );
}

/// Seed QSL-3445, the decline leg of FR-1051-AC-17: the route of the seed is
/// the region route (R-18), and the digital route declines. The conditions are
/// read from THIS claim by EN-5's own reader (`route_conditions`, a
/// test-support visibility change, no behaviour change): a free subject, an
/// elapsed quantile of the form `M <= c`, read from a later position
/// (`elapsed from holds(c.inflight)` starts after position 0). ADR-038's
/// route admission table takes those conditions off the digital route with
/// the typed reason `RegionCause::LaterPosition` (`later-position`), and the
/// region route is the one built: the analysis reports no unbuilt-route
/// cause and the checker's route for the claim is `Region`.
#[trace("FR-1051-AC-17")]
#[test]
fn seed_qsl_3445_the_digital_route_declines_with_the_adr_038_reason() {
    use fsl_analyze::exact_probabilistic::{route_conditions, ItemExec};
    use fsl_eval::simulation::model::{
        en5_admission, en5_route, Admission, ClaimForm, DelayClass, ReadFrom, RegionCause,
        RouteChoice, TimedSystem,
    };
    let world = seed_3445_world();
    let system = world.system();
    let root = crate::route::TestRoot::new();
    let item = ItemExec::new(
        root.exec(),
        ExactProbLimits::default().max_state_edge_visits,
    );
    let timed = TimedSystem::new(&system, "M", &root.exec()).expect("a timed subject");
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Quantile");
    let conditions = route_conditions(&system, &timed, claim, &item)
        .expect("the route conditions read without a native expansion stop")
        .expect("the claim's delays are not continuous");
    assert_eq!(conditions.delays, DelayClass::Free);
    assert_eq!(conditions.form, ClaimForm::ElapsedAtMost);
    assert_eq!(conditions.read_from, ReadFrom::Later);
    assert!(conditions.elapsed_quantile && !conditions.fairness);
    assert_eq!(
        en5_admission(conditions),
        Admission::Region(RegionCause::LaterPosition)
    );
    assert_eq!(RegionCause::LaterPosition.as_str(), "later-position");
    assert_eq!(
        en5_route(conditions, || Ok::<_, ()>(false)),
        Ok(RouteChoice::Region)
    );
    let record = settle(&world, "Quantile");
    assert_eq!(
        record.region_cause, None,
        "no unbuilt-route cause: the region route built the claim"
    );
    let route = world.checker().timed_certificate_route(
        claim.claim(),
        fsl_replay::ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 16_000_000,
            states: 4096,
            edges: 65_536,
            scalar_bits: 128,
            state_edge_visits: ExactProbLimits::default().max_state_edge_visits,
        },
        &Cancel::new(),
    );
    assert!(
        matches!(route, Ok(fsl_replay::TimedProbabilityRoute::Region)),
        "{route:?}"
    );
}

/// Seed QSL-3445, the witness part of FR-1051-AC-17: the region route's
/// refutation keeps a witness its checker reproduced, and it is the seed's
/// hand witness, `first` at 1/2 ms.
///
/// Hand derivation: `first` at `t` in (0, 1) draws lost or kept with 1/2.
/// Lost: `inflight` holds from `t` and `late` from 2 ms (`left` needs
/// `y >= 2`, the invariant `y <= 2`), so the measure is `2 - t`. Kept:
/// `inflight` holds from 1 ms (`start` needs `y >= 1`, the invariant `y <=
/// 1`) and `late` from `t + 2` ms (`right` needs `x >= 2` after the reset at
/// `t`), so the measure is `1 + t`. At `t = 1/2` both are 3/2 ms, above 1 ms,
/// so the mass at or below 1 ms is 0, below the 0.4 quantile bound: the value
/// is 0. The witness paths are checked against that: each takes `first` at
/// 1/2 ms and measures 3/2 ms from `inflight` to `late`.
#[trace("FR-1051-AC-17")]
#[test]
fn seed_qsl_3445_the_region_witness_takes_first_at_a_half_and_measures_three_halves() {
    let world = seed_3445_world();
    inspect_refuting_witness(&world, "Quantile", |witness| {
        assert_eq!(witness.paths.len(), 2, "the lost and the kept draw");
        let half = rational(1, 2);
        for path in &witness.paths {
            let mut now = rational(0, 1);
            let (mut first_at, mut start_at, mut late_at) = (None, None, None);
            for step in &path.steps {
                now = fixture_add(&now, &step.elapsed);
                let Some(action) = &step.action else {
                    continue;
                };
                let slot = if action.operation.contains("Call/first") {
                    &mut first_at
                } else if action.operation.contains("Call/start") {
                    &mut start_at
                } else {
                    &mut late_at
                };
                assert!(slot.is_none(), "{:?}", action.operation);
                *slot = Some(now.fixture_copy());
            }
            assert_eq!(first_at, Some(half.fixture_copy()), "first at 1/2 ms");
            let inflight = start_at.unwrap_or_else(|| half.fixture_copy());
            let late = late_at.expect("the path reaches late");
            assert_eq!(
                fixture_sub(&late, &inflight),
                rational(3, 2),
                "the measure is 3/2 ms"
            );
        }
    });
}

/// FR-204's `Retx` on the digital route: `send(lost)` needs `x >= 1 ms`,
/// resets `x` and loses with 1/10; the invariant `x <= 2 ms` holds until
/// delivery. The claim is `probability >= bound` of `eventually[0 ms, 4 ms]
/// holds(c.late)` (`late` is delivered) over every scheduler.
fn retx_world(bound: &str) -> World {
    let mut document: Value =
        serde_json::from_slice(&timed_world::document(&["x"], &[("send", &["late", "x"])]))
            .expect("the timed fixture is JSON");
    document["types"][1]["operations"][0]["params"] = json!([{
        "identity": timed_world::ident("Call/send/lost"),
        "name": "lost",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ not self.late and self.x >= 1 ms }}\n\
         post Sent using v on M::Call::send {{ self.late = not lost and self.x = 0 ms }}\n\
         random M::Call::send(lost) ~ {{ true: 1, false: 9 }};\n\
         time invariant Deadline when {{ not self.late }} {{ self.x <= 2 ms }}\n\
         probabilistic Delivery using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability >= {bound} [ eventually[0 ms, 4 ms] holds(c.late) ] }}\n",
        timed_world::DENSE,
    );
    timed_world::world(
        &serde_json::to_vec(&document).expect("serializes"),
        PROFILES,
        &body,
    )
}

/// R-17, the digital route: over every scheduler the least delivery mass
/// within 4 ms is `99/100`.
///
/// Hand derivation: each send is lost with 1/10; `send` needs `x >= 1` and
/// the invariant forces it by `x = 2`, and it resets `x`, so the first send
/// is at a time in [1, 2] and the second at least 1 ms and at most 2 ms
/// later. The slowest schedule sends at 2 ms and 4 ms, so a third send would be
/// at 6 ms, outside the window; faster schedules (sends at 1, 2, 3 ms) make
/// more sends and deliver with greater mass. The least mass over schedulers
/// is `1 - (1/10)^2 = 99/100`: at least 0.99 holds and at least 0.995 is
/// false. The certificate built for the false claim holds the model's own
/// values (self-consistent: every row meets its equation), whose initial
/// value `99/100` misses 0.995; the check rejects it `ThresholdMissed`, and
/// the claim does not settle `proved`.
#[trace("FR-1051-AC-16")]
#[test]
fn r17_a_digital_certificate_for_a_delivery_bound_above_its_hand_value_is_rejected() {
    let world = retx_world("0.995");
    let record = settle_tampered(&world, "Delivery", |certificate| {
        assert!(!certificate.values.is_empty());
        for entry in &certificate.values {
            let key: Value =
                serde_json::from_slice(entry.state.as_bytes()).expect("a canonical key");
            assert_eq!(key[4][1][0], "digital", "the digital route's key");
        }
    });
    assert!(!is_proved(&record));
    let terminal = record.terminal().expect("the claim settles");
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, .. }) =
        terminal.value()
    else {
        panic!("the certificate is rejected: {:?}", terminal.value());
    };
    assert_eq!(format!("{rule:?}"), "ThresholdMissed");
    let holds = retx_world("0.99");
    assert!(is_proved(&settle(&holds, "Delivery")));
}

/// FR-1051-AC-17, seed QSL-3445, the checker leg on the region route (R-18).
/// The claim `quantile 0.4 ... <= 1 ms` is false (reference value 0, below).
/// The region certificate of the claim's own graph is built even though the
/// bound fails (the test-support tamper hook of the elapsed route), and every
/// row is rewritten to the margin 1/10, a lie that makes the minimum
/// non-negative and so the claim `proved` if the checker took it. The
/// checker rejects the self-consistent forgery by `InequalityFails` at one
/// product state of the document, the first equation of its own product that
/// fails, and the claim does not settle `proved`. The rule and the position
/// are the same for the lies 0 and 1: the position does not follow the value.
#[trace("FR-1051-AC-17")]
#[test]
fn seed_qsl_3445_a_forged_region_certificate_of_margin_one_tenth_is_rejected() {
    let world = seed_3445_world();
    let mut positions = Vec::new();
    for lie in [rational(1, 10), rational(0, 1), rational(1, 1)] {
        let rows = RefCell::new(Vec::new());
        let record = settle_tampered(&world, "Quantile", |certificate| {
            for entry in &mut certificate.values {
                entry.value = lie.fixture_copy();
                rows.borrow_mut().push(entry.state.clone());
            }
        });
        assert!(
            !is_proved(&record),
            "a forged region certificate must not prove the false claim: {record:#?}"
        );
        let terminal = record.terminal().expect("the claim settles");
        let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
            terminal.value()
        else {
            panic!("the forged certificate is rejected: {:?}", terminal.value());
        };
        assert_eq!(*rule, CertificateRule::InequalityFails, "lie {lie:?}");
        let CertificateLocus::ProbabilityProductState(key) = at.as_locus() else {
            panic!("the rejection names a product state: {at:?}");
        };
        assert!(
            rows.into_inner().contains(key),
            "the rejected state is a row of the forged document"
        );
        positions.push(key.clone());
    }
    assert!(
        positions.windows(2).all(|pair| pair[0] == pair[1]),
        "the same state fails for every lie"
    );
}
