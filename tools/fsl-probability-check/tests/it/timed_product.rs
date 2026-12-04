// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-2495 (FR-921-AC-4), FSpec TC-1768 (FSpec FR-751-AC-4):
//! `fsl-probability-check`, a separate process with no `fsl-analyze`
//! linkage, accepts EN-5's `timed-product/v1` documents for the strict-clock,
//! every-scheduler delay, zero-time cycle and elapsed-quantile cases, and
//! rejects each with one value altered. The timed subject is ADR-028 §15.5's
//! `Retx` over the `link` package: `Msg` gains the clock `x` and the Boolean
//! `spun`, `send_a` is `Retx`'s `send` and `send_b` a zero-time toggle.

use super::bounded::{document, mutate, request_with, run};
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

mod partial;

pub(crate) mod mutation;

const SNAPSHOT: &[u8] = include_bytes!("../fixtures/link.snapshot.json");

/// The `link` snapshot with the added Boolean `spun` set false (clocks carry no snapshot value).
pub(super) fn snapshot() -> Vec<u8> {
    let mut snapshot: Value = serde_json::from_slice(SNAPSHOT).unwrap();
    snapshot["populations"][0]["objects"][0]["fields"]["spun"] = json!({"boolean": false});
    serde_json::to_vec(&snapshot).unwrap()
}

/// The `link` domain with `Msg.x: Clock` and `Msg.spun: Boolean`; `send_a`
/// modifies `delivered` and `x`, `send_b` modifies `spun`.
pub(super) fn domain() -> Vec<u8> {
    let mut domain: Value =
        serde_json::from_str(include_str!("../fixtures/link.semantic-ir.json")).unwrap();
    let message = &mut domain["types"][1];
    let template = message["fields"][0].clone();
    for (name, type_ref) in [
        ("x", "ix://filament/native/Clock"),
        ("spun", "ix://filament/native/Boolean"),
    ] {
        let mut field = template.clone();
        field["identity"] = json!(format!("ix://test/link/Msg/{name}"));
        field["name"] = json!(name);
        field["typeRef"] = json!(type_ref);
        message["fields"].as_array_mut().unwrap().push(field);
    }
    message["operations"][0]["frame"]["modifies"] =
        json!(["ix://test/link/Msg/delivered", "ix://test/link/Msg/x"]);
    message["operations"][1]["frame"]["modifies"] = json!(["ix://test/link/Msg/spun"]);
    for operation in 0..2 {
        message["operations"][operation]["frame"]["modifies_receiver"] = json!([]);
    }
    serde_json::to_vec(&domain).unwrap()
}

/// `Retx` with `send_a` guarded by `guard`, `declarations` and the claim
/// `Likely` under every scheduler with `form`.
fn retx(guard: &str, declarations: &str, form: &str) -> String {
    let language = include_str!("../fixtures/link.native")
        .lines()
        .next()
        .unwrap();
    format!(
        "{language}\n\
        profile v = \"filament.temporal.complete/v1\";\n\
        profile ev = \"filament.temporal.timed/v1\";\n\
        model M = \"test/link\";\n\
        dimension Time;\nunit s : Time = rational(1, 1);\nunit ms : Time = rational(1, 1000) * s;\n\
        time M dense unit ms;\n\
        pre A using v on M::Msg::send_a {{ not self.delivered and self.x {guard} }}\n\
        post A_done using v on M::Msg::send_a {{ self.delivered = not lost and self.x = 0 ms }}\n\
        random M::Msg::send_a(lost) ~ {{ true: 1, false: 9 }};\n\
        time invariant Deadline when {{ not self.delivered }} {{ self.x <= 2 ms }}\n\
        {declarations}\
        probabilistic Likely using ev on M over (m: M::Msg) under every scheduler on origin {{ {form} }}\n"
    )
}

const DEADLINE: &str = "probability >= 0.99 [ eventually[0 ms, 4 ms] holds(m.delivered) ]";
const NO_TOGGLE: &str = "pre B using v on M::Msg::send_b { false }\n\
     post B_done using v on M::Msg::send_b { self.spun = self.spun }\n";
const TOGGLE: &str = "pre B using v on M::Msg::send_b { true }\n\
     post B_done using v on M::Msg::send_b { self.spun = not self.spun }\n";

fn certified(source: &str) -> Value {
    let (request, settlement) =
        request_with(source, &snapshot(), ExactProbLimits::default(), &domain());
    request.unwrap_or_else(|| {
        panic!("every timed proof retains an accepted certificate: {settlement:?}\n{source}")
    })
}

#[trace("TC-2495", "FR-921-AC-4")]
#[trace("FSpec-TC-1768", "FSpec-FR-751-AC-4")]
#[test]
fn timed_product_certificates_pass_the_separate_checker() {
    let cases = [
        (
            "region",
            retx(">= 1 ms", NO_TOGGLE, DEADLINE).replace(">= 1 ms }", "> 1 ms }"),
        ),
        // `send_b` is never enabled; its delay keeps every delay given, which
        // digital clocks need (a mixed subject reads clock regions).
        (
            "digital",
            retx(
                ">= 1 ms",
                &format!(
                    "{NO_TOGGLE}delay M::Msg::send_a ~ discrete {{ 1 ms: 1, 2 ms: 1 }};\n\
                     delay M::Msg::send_b ~ discrete {{ 1 ms: 1 }};\n"
                ),
                DEADLINE,
            ),
        ),
        ("digital", retx(">= 1 ms", TOGGLE, DEADLINE)),
    ];
    for (route, source) in cases {
        assert_separate_checker(route, &source);
    }
}

/// With one given 1 ms delay and a 1 ms horizon, exactly one send is
/// observed. Its success probability is 9/10; the failed sibling draw must
/// not inherit the successful draw's observation or trace-hop prefix.
#[trace("FR-204-AC-20", "FR-204-AC-21", "FR-921-AC-4")]
#[test]
fn sibling_race_draws_keep_independent_observation_prefixes() {
    let source = retx(
        ">= 1 ms",
        &format!(
            "{NO_TOGGLE}delay M::Msg::send_a ~ discrete {{ 1 ms: 1 }};\n\
             delay M::Msg::send_b ~ discrete {{ 1 ms: 1 }};\n"
        ),
        "probability >= rational(9, 10) [ eventually[0 ms, 1 ms] holds(m.delivered) ]",
    );
    let request = certified(&source);
    let (code, output) = run(&request);
    assert_eq!(code, 0, "{output}");
    assert_eq!(
        output["value"],
        json!({"numerator":"9", "denominator":"10"})
    );
    let mut changed = 0;
    let inherited_success = mutate(&request, |doc| {
        for row in doc["values"].as_array_mut().unwrap() {
            if row["value"] == json!({"numerator":"9", "denominator":"10"}) {
                row["value"] = json!({"numerator":"1", "denominator":"1"});
                changed += 1;
            }
        }
    });
    assert!(
        changed > 0,
        "the one-send probability occurs in the proof rows"
    );
    let (code, output) = run(&inherited_success);
    assert_eq!(
        code, 1,
        "copying success into the failed draw is rejected: {output}"
    );
    assert_eq!(output["rule"], "inequality-fails", "{output}");
}

/// FR-921-AC-4, the elapsed-quantile document (FR-877).
#[trace("TC-2495", "FR-921-AC-4")]
#[trace("FSpec-TC-1768", "FSpec-FR-751-AC-4")]
#[test]
fn elapsed_quantile_certificate_passes_the_separate_checker() {
    assert_separate_checker(
        "digital",
        &retx(
            ">= 1 ms",
            NO_TOGGLE,
            "quantile 0.5 of (elapsed from holds(not m.delivered) until holds(m.delivered) \
             within 4 ms) <= 2 ms",
        ),
    );
}

/// FR-877-AC-6 and FR-921-AC-16/20: the separate checker accepts the producer's
/// value-free certificate when activation is unreachable in a cyclic product.
#[trace("FR-877-AC-6", "FR-921-AC-16", "FR-921-AC-20")]
#[test]
fn unreachable_elapsed_quantile_vacuity_passes_the_separate_checker() {
    for comparison in [">= 2 ms", "<= 2 ms"] {
        let source = retx(
            ">= 3 ms",
            TOGGLE,
            &format!(
                "quantile 0.5 of (elapsed from holds(m.delivered) until \
                 holds(m.delivered) within 4 ms) {comparison}"
            ),
        );
        let request = certified(&source);
        let certificate = document(&request);
        assert_eq!(certificate["kind"], "conditional");
        assert_eq!(certificate["conditional"], json!({"mode": "vacuous"}));
        assert_eq!(certificate["objective"]["timed"]["route"], "region");
        assert_eq!(certificate["objective"]["targets"], json!([]));
        assert_eq!(certificate["values"], json!([]));
        assert_eq!(certificate["ranking"], json!([]));

        let (code, output) = run(&request);
        assert_eq!(code, 0, "the separate checker accepts vacuity: {output}");
    }
}

/// FR-198-AC-6: fair timed expected-elapsed extrema are accepted by fresh
/// `fsl-probability-check` processes, one process for each emitted document.
#[trace("TC-633", "FR-198-AC-6")]
#[trace("TC-633", "FR-921-AC-36")]
#[test]
fn fair_expected_elapsed_documents_pass_the_separate_checker() {
    // By hand: a send in [1,2] ms is lost with probability 1/10 and resets x, so a
    // constant delay d has value d + V/10 = 10d/9: 10/9 at d = 1, 20/9 at d = 2.
    for (form, optimization, numerator) in [
        (
            "expected elapsed until holds(m.delivered) >= 1 ms",
            "minimum",
            "10",
        ),
        (
            "expected elapsed until holds(m.delivered) <= 3 ms",
            "maximum",
            "20",
        ),
    ] {
        let source = retx(">= 1 ms", NO_TOGGLE, form)
            .replace(
                "profile ev = \"filament.temporal.timed/v1\";",
                "profile ev = \"filament.temporal.timed/v1\";\n\
                 profile inf = \"filament.temporal.infinite-trace/v1\";",
            )
            .replace("using ev on M", "using inf on M")
            .replace(
                "under every scheduler on origin",
                "under every scheduler fair strong Msg::send_a on origin",
            );
        let request = certified(&source);
        let doc = document(&request);
        assert_eq!(doc["objective"]["optimization"], optimization);
        assert_eq!(
            doc["objective"]["profile"],
            "filament.probability-objective/timed-product/v1"
        );
        assert_eq!(doc["objective"]["timed"]["form"], "expected-elapsed");
        assert_eq!(doc["objective"]["fairness"].as_array().unwrap().len(), 1);
        assert_eq!(doc["objective"]["fairness"][0]["fairness_kind"], "strong");
        assert_eq!(doc["objective"]["fairness"][0]["granularity"], "whole");
        assert_eq!(doc["objective"]["fairness"][0]["target"]["name"], "send_a");

        let (status, checked) = run(&request);
        assert_eq!(
            status, 0,
            "the separate checker accepts {optimization}: {checked}"
        );
        assert_eq!(
            checked["value"],
            json!({"numerator": numerator, "denominator": "9"}),
            "the accepted {optimization} is the hand value"
        );
        // FR-921-AC-36: a removed fairness record is not the claim's objective.
        let without = mutate(&request, |doc| doc["objective"]["fairness"] = json!([]));
        let (status, rejected) = run(&without);
        assert_ne!(
            status, 0,
            "a document without its fairness record is rejected: {rejected}"
        );
        // A record of another kind or granularity is not the claim's either.
        for (field, value) in [("fairness_kind", "weak"), ("granularity", "each")] {
            let changed = mutate(&request, |doc| {
                doc["objective"]["fairness"][0][field] = json!(value);
            });
            let (status, rejected) = run(&changed);
            assert_ne!(status, 0, "a changed {field} is rejected: {rejected}");
        }
        // A record for another operation is not the claim's objective either.
        let other = mutate(&request, |doc| {
            doc["objective"]["fairness"][0]["target"]["name"] = json!("send_b");
        });
        let (status, rejected) = run(&other);
        assert_ne!(
            status, 0,
            "a different fairness target is rejected: {rejected}"
        );
    }
}

/// FR-1042: a timed deadline's wrong-kind bound is still rejected as the
/// claim side at `kind`, while the timed profile keeps its existing shape.
#[trace("TC-3212", "FR-1042-AC-16")]
#[test]
fn timed_deadline_wrong_kind_claim_side_is_malformed_at_kind() {
    let request = timed_request();
    let wrong_kind = mutate(&request, |doc| doc["kind"] = json!("upper"));
    let (code, output) = run(&wrong_kind);
    assert_eq!(code, 1, "{output}");
    assert_eq!(output["rule"], "malformed", "{output}");
    assert_eq!(output["at"], json!({"member": "kind"}), "{output}");
}

fn assert_separate_checker(route: &str, source: &str) {
    let request = certified(source);
    let (code, output) = run(&request);
    assert_eq!(code, 0, "{output}\n{source}");
    let doc = document(&request);
    assert_eq!(
        doc["objective"]["profile"],
        "filament.probability-objective/timed-product/v1"
    );
    assert_eq!(doc["objective"]["timed"]["route"], route);
    let altered = mutate(&request, |doc| {
        doc["values"][0]["value"] = json!({"numerator": "1", "denominator": "7"});
    });
    let (code, output) = run(&altered);
    assert_ne!(code, 0, "an altered certificate is rejected: {output}");
}

/// A timed `on each` claim over `Retx`, for FR-201-AC-80's timed clause.
pub(super) fn on_each_timed_source() -> String {
    retx(">= 1 ms", NO_TOGGLE, DEADLINE).replace(
        "over (m: M::Msg) under every scheduler on origin { probability >= 0.99 [ eventually[0 ms, 4 ms] holds(m.delivered) ] }",
        "under every scheduler on each (k: M::Msg) when (not k.delivered) { probability >= 0.99 [ eventually[0 ms, 4 ms] holds(k.delivered) ] }",
    )
}

/// A request holding a timed proof, whose certificate a test may swap.
pub(super) fn timed_request() -> Value {
    certified(&retx(">= 1 ms", NO_TOGGLE, DEADLINE))
}
