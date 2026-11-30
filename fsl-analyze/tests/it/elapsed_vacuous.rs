// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-877: elapsed quantiles with an unreachable activation use certified
//! value-free vacuity evidence.

use filament_exact::{Integer, Rational};
use fsl_analyze::analyze::{claim_identity, AnalyzeRecord};
use fsl_replay::{
    ExactProbabilityCertificateCheck, ProbabilityCertificateLocus, ProbabilityCertificateRule,
    ProbabilityDocumentError, ProofBasis, TerminalValue,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::timed_product_certificate::settle;
use crate::timed_world::{self, World};

const PROFILES: &str = "profile ev = \"filament.temporal.timed/v1\";\n";

fn quantile_world(send_at: &str, comparison: &str, from: &str) -> World {
    let document = timed_world::document(&["x"], &[("send", &["late", "x"])]);
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ not self.late and self.x >= {send_at} }}\n\
         post Sent using v on M::Call::send {{ self.late = true }}\n\
         time invariant Deadline when {{ not self.late }} {{ self.x <= 2 ms }}\n\
         probabilistic NoActivation using ev on M over (c: M::Call) under every scheduler on origin {{ \
           quantile 0.5 of (elapsed from holds({from}) until holds(c.late) within 4 ms) {comparison} }}\n",
        timed_world::DENSE,
    );
    timed_world::world(&document, PROFILES, &body)
}

fn unreachable_activation() -> World {
    quantile_world("3 ms", ">= 2 ms", "c.late")
}

fn reachable_activation() -> World {
    quantile_world("1 ms", "<= 2 ms", "c.late")
}

fn unreachable_at_most() -> World {
    quantile_world("3 ms", "<= 2 ms", "c.late")
}

fn reachable_source() -> World {
    quantile_world("1 ms", "<= 2 ms", "not c.late")
}

fn reachable_source_at_least() -> World {
    quantile_world("2 ms", ">= 2 ms", "not c.late")
}

fn document_limits() -> fsl_replay::ProbabilityDocumentLimits {
    fsl_replay::ProbabilityDocumentLimits {
        bytes: 1 << 20,
        storage_bytes: 1 << 20,
        states: 4096,
        edges: 65_536,
        scalar_bits: 1 << 20,
        accounting: timed_world::METER,
    }
}

fn certificate(record: &AnalyzeRecord) -> Value {
    let bytes = record
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .expect("a proved timed item carries its accepted certificate");
    serde_json::from_slice(bytes).expect("a JSON document")
}

fn assert_vacuous(record: &AnalyzeRecord) -> Value {
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: fsl_replay::Certification::Certified,
            })
        ),
        "{record:#?}"
    );
    let document = certificate(record);
    assert_eq!(document["kind"], "conditional");
    assert_eq!(document["conditional"], json!({"mode": "vacuous"}));
    assert_eq!(document["objective"]["targets"], json!([]));
    assert_eq!(document["values"], json!([]));
    assert_eq!(document["ranking"], json!([]));
    document
}

fn vacuous_document(world: &World) -> Value {
    let emitted_vacuous = certificate(&settle(world, "NoActivation"));
    let emitted_vacuous = serde_json::to_vec(&emitted_vacuous).expect("vacuous JSON bytes");
    let vacuous_proof = fsl_replay::read_probability_proof_document(
        &emitted_vacuous,
        document_limits(),
        &filament_exact::Cancel::new(),
    )
    .expect("reads the emitted vacuous certificate");
    let vacuous = fsl_replay::write_probability_proof_document(
        &vacuous_proof,
        document_limits(),
        &filament_exact::Cancel::new(),
    )
    .expect("writes the value-free vacuous form");
    let vacuous: Value = serde_json::from_slice(&vacuous).expect("vacuous JSON");
    assert_eq!(vacuous["kind"], "conditional");
    assert_eq!(vacuous["conditional"], json!({"mode": "vacuous"}));
    vacuous
}

fn forged_numeric_document(source_world: &World, target_world: &World) -> Value {
    let source = settle(source_world, "NoActivation");
    assert!(matches!(
        source.terminal().map(|terminal| terminal.value()),
        Some(TerminalValue::Proved { .. })
    ));
    let bytes = source
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .expect("the reachable source has a numeric certificate");
    let mut proof = fsl_replay::read_probability_proof_document(
        bytes,
        document_limits(),
        &filament_exact::Cancel::new(),
    )
    .expect("reads the numeric certificate");
    let target_claim = target_world
        .package
        .graph()
        .probabilistic_model()
        .claim("NoActivation")
        .expect("the >= target claim checks");
    proof.document_mut().identity = claim_identity(target_claim).expect("identity");
    for row in &mut proof.document_mut().values {
        row.value = Rational::from_integer(Integer::from(0_i64));
    }
    let numeric = fsl_replay::write_probability_proof_document(
        &proof,
        document_limits(),
        &filament_exact::Cancel::new(),
    )
    .expect("writes forged numeric certificate");
    serde_json::from_slice(&numeric).expect("numeric JSON")
}

/// FR-921-AC-16: independent enumeration accepts the value-free form only
/// when no activation is reachable.
#[trace("FR-921-AC-16")]
#[test]
fn elapsed_vacuous_checker_accepts_after_independent_enumeration() {
    let unreachable = unreachable_activation();
    let vacuous = vacuous_document(&unreachable);
    let checked = crate::timed_product_certificate::check(&unreachable, "NoActivation", &vacuous);
    assert!(
        matches!(
            &checked,
            Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(_))
        ),
        "{checked:#?}"
    );
}

/// FR-921-AC-17: numeric values cannot stand in for an unreachable activation.
#[trace("FR-921-AC-17")]
#[test]
fn elapsed_vacuous_checker_rejects_numeric_certificate_when_unreachable() {
    let lower = unreachable_at_most();
    let lower_numeric = forged_numeric_document(&reachable_source(), &lower);
    let checked = crate::timed_product_certificate::check(&lower, "NoActivation", &lower_numeric);
    assert!(
        !matches!(
            &checked,
            Ok(ExactProbabilityCertificateCheck::Accepted(_)
                | ExactProbabilityCertificateCheck::AcceptedVacuous(_)
                | ExactProbabilityCertificateCheck::AcceptedInfinite(_))
        ),
        "numeric evidence cannot establish an unreachable activation: {checked:#?}"
    );

    let upper = unreachable_activation();
    let upper_numeric = forged_numeric_document(&reachable_source_at_least(), &upper);
    let checked = crate::timed_product_certificate::check(&upper, "NoActivation", &upper_numeric);
    assert!(
        matches!(
            &checked,
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                if rejection.rule == ProbabilityCertificateRule::InequalityFails
                    && matches!(rejection.at, ProbabilityCertificateLocus::ProductState(_))
        ),
        "{checked:#?}"
    );
}

/// FR-921-AC-18: vacuity is rejected when the checked product has activation.
#[trace("FR-921-AC-18")]
#[test]
fn elapsed_vacuous_checker_rejects_when_activation_is_reachable() {
    let unreachable = unreachable_at_most();
    let vacuous = vacuous_document(&unreachable);
    let reachable = reachable_activation();
    let checked = crate::timed_product_certificate::check(&reachable, "NoActivation", &vacuous);
    assert!(
        matches!(
            &checked,
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                if rejection.rule == ProbabilityCertificateRule::InequalityFails
                    && matches!(rejection.at, ProbabilityCertificateLocus::ProductState(_))
        ),
        "{checked:#?}"
    );
}

/// FR-877-AC-6: no reachable activation is an exhaustive conditional proof,
/// and it carries no fabricated numeric transform value.
#[trace("FR-877-AC-6")]
#[test]
fn unreachable_elapsed_quantile_settles_with_value_free_vacuous_certificate() {
    let record = settle(&unreachable_activation(), "NoActivation");
    assert_vacuous(&record);
}

/// FR-877-AC-6: unreachable activation is value-free for the `<=` transform too.
#[trace("FR-877-AC-6")]
#[test]
fn unreachable_elapsed_at_most_quantile_settles_with_value_free_vacuous_certificate() {
    let record = settle(&unreachable_at_most(), "NoActivation");
    let document = assert_vacuous(&record);
    assert_eq!(document["objective"]["timed"]["route"], "region");
}

/// FR-921-AC-19: a state-limited enumeration cannot certify unreachable activation.
#[trace("FR-921-AC-19")]
#[test]
fn elapsed_vacuous_incomplete_product_enumeration_does_not_accept() {
    let world = unreachable_at_most();
    let claim = world
        .package
        .graph()
        .probabilistic_model()
        .claim("NoActivation")
        .expect("the target claim checks");
    let identity = claim_identity(claim).expect("identity");
    let vacuous = vacuous_document(&world);
    let bytes = serde_json::to_vec(&vacuous).expect("vacuous JSON");
    let limited = world.checker().check_document(
        world.package.graph().probabilistic_model().claims(),
        &identity,
        &bytes,
        fsl_replay::ProbabilityDocumentLimits {
            states: 1,
            ..document_limits()
        },
        &filament_exact::Cancel::new(),
    );
    assert!(
        !matches!(
            &limited,
            Ok(ExactProbabilityCertificateCheck::Accepted(_)
                | ExactProbabilityCertificateCheck::AcceptedVacuous(_))
        ),
        "a state-limited checker must not accept vacuity: {limited:#?}"
    );
    assert!(
        !matches!(&limited, Err(ProbabilityDocumentError::Malformed)),
        "the test should reach an enumeration limit, not a malformed document"
    );
}

/// FR-921-AC-20: the checker uses the region product for the admitted
/// value-free `<=` fallback.
#[trace("FR-921-AC-20")]
#[test]
fn elapsed_vacuous_checker_rebuilds_region_product_for_at_most() {
    let world = unreachable_at_most();
    let vacuous = vacuous_document(&world);
    assert_eq!(vacuous["objective"]["timed"]["route"], "region");
    let checked = crate::timed_product_certificate::check(&world, "NoActivation", &vacuous);
    assert!(
        matches!(
            checked,
            Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(_))
        ),
        "{checked:#?}"
    );
}

/// FR-921-AC-21: nonempty targets keep an empty elapsed document out of the
/// value-free conditional wire form.
#[trace("FR-921-AC-21")]
#[test]
fn elapsed_vacuous_writer_requires_empty_targets() {
    let source = settle(&reachable_source(), "NoActivation");
    let bytes = source
        .terminal()
        .and_then(|terminal| terminal.exact_certificate_document())
        .expect("a reachable source has a numeric certificate");
    let mut proof = fsl_replay::read_probability_proof_document(
        bytes,
        document_limits(),
        &filament_exact::Cancel::new(),
    )
    .expect("reads the numeric certificate");
    assert!(!proof.document().targets.is_empty());
    proof.document_mut().values.clear();
    proof.document_mut().ranking.clear();
    let written = fsl_replay::write_probability_proof_document(
        &proof,
        document_limits(),
        &filament_exact::Cancel::new(),
    );
    assert!(matches!(
        written,
        Err(ProbabilityDocumentError::MalformedMember("kind"))
    ));
}
