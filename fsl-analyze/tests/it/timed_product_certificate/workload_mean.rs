// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent checks of value-free workload MeanTime documents.

use super::window_delay::original_limits;
use super::*;
use fsl_analyze::exact_probabilistic::{build_product, ProbBuild};
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay::{
    ProbabilityCertificateDocument, ProbabilityDocumentLimit, ProbabilityObjective,
    TimedProbabilityForm, TimedProbabilityObjective, TimedProbabilityRoute,
};

const CLAIM: &str = "MeanTime";

/// Take only the canonical send target key from the unsolved product. The
/// offered infinity is the same even when send wins with certainty.
fn offer_infinity(world: &World) -> Value {
    let cancel = Cancel::new();
    let input = request(world, CLAIM);
    let root = crate::route::TestRoot::new();
    let item = super::bounded_monitor_profile::fixture_item(&root, &input.limits);
    let ProbBuild::Built(product) = build_product(
        input,
        &item,
        &cancel,
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("digital race builds") else {
        panic!("expected a complete race");
    };
    // Only send changes late from false to true. The flag stays true during
    // subsequent idle steps, whose keys do not belong to the first-hit set.
    let mut targets = product
        .edges
        .iter()
        .filter(|edge| !product.labels[edge.from.index()][0] && product.labels[edge.to.index()][0])
        .map(|edge| {
            product.states[edge.to.index()]
                .certificate_state
                .clone()
                .expect("timed key")
        })
        .collect::<Vec<_>>();
    targets.sort();
    targets.dedup();
    assert_eq!(targets.len(), 1);
    value_free(world, targets)
}

fn value_free(world: &World, targets: Vec<fsl_replay::ProbabilityProductKey>) -> Value {
    let cancel = Cancel::new();
    let identity = claim_identity(request(world, CLAIM).claim).expect("original claim");
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &crate::route::TestRoot::new().exec())
        .unwrap_or_else(|error| std::panic::panic_any(error));
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity,
        targets,
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: ProbabilityObjective::Workload,
        timed: Some(TimedProbabilityObjective {
            route: TimedProbabilityRoute::Digital,
            unit: timed.source().unit_node().clone(),
            scale: 1,
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: None,
        }),
        values: Vec::new(),
        ranking: Vec::new(),
        policy: None,
    };
    let bytes = fsl_replay::write_probability_certificate(
        &document,
        original_limits(world, CLAIM),
        &cancel,
    )
    .expect("canonical offer");
    serde_json::from_slice(&bytes).expect("certificate JSON")
}

/// Toggle wins half the ties, preventing delivery forever. With toggle
/// delayed to 2 ms, send always wins at 1 ms. Each offer has its own identity.
#[trace("TC-2490", "FR-204-AC-24", "FR-921-AC-7")]
#[test]
fn the_checker_distinguishes_a_tie_from_certain_delivery() {
    let tie = race(1);
    let mut offer = offer_infinity(&tie);
    let result = check(&tie, CLAIM, &offer);
    assert!(
        matches!(
            result,
            Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(_))
        ),
        "{result:?}"
    );
    let sure = race(2);
    assert_eq!(
        rejected_rule(&sure, CLAIM, &offer_infinity(&sure)),
        ProbabilityCertificateRule::Malformed
    );
    let foreign = sure.package.checked().probabilistic_model().claims();
    assert!(matches!(
        check_over(&tie, foreign, CLAIM, &offer),
        Err(ProbabilityDocumentError::IdentityMismatch)
    ));
    offer["objective"]["targets"] = json!([]);
    assert!(matches!(
        check(&tie, CLAIM, &offer),
        Err(ProbabilityDocumentError::ObjectiveMismatch)
    ));
}

#[trace("TC-2490", "FR-204-AC-24", "FR-921-AC-7")]
#[test]
fn the_tie_certifies_only_a_value_free_lower_bound() {
    let tie = race(1);
    let offer = offer_infinity(&tie);
    let key = &offer["objective"]["targets"][0];
    let mut ranked = offer.clone();
    ranked["ranking"] = json!([{"state": key, "rank": 0}]);
    assert_eq!(
        rejected_rule(&tie, CLAIM, &ranked),
        ProbabilityCertificateRule::Malformed
    );
    let mut valued = offer.clone();
    valued["values"] = json!([{"state": key, "value": {"numerator": "1", "denominator": "2"}}]);
    assert_eq!(
        rejected_rule(&tie, CLAIM, &valued),
        ProbabilityCertificateRule::Malformed
    );
    // This tests the codec alone. The value-free control below checks the race.
    let mut limited = original_limits(&tie, CLAIM);
    limited.scalar_bits = 1;
    assert!(matches!(
        check_limited(&tie, CLAIM, &valued, limited),
        Err(ProbabilityDocumentError::Stopped(ref stop))
            if stop.cause == fsl_foundation::stop_record::StopCause::ValueLimit
                && stop.setting == Some("exact_prob.max_rational_bits")
                && stop.bound == Some(1)
                && stop.needed.as_ref().is_some_and(|needed|
                    needed.unit == fsl_foundation::stop_record::StopUnit::Bits
                        && needed.amount == filament_exact::Needed::Exact(2))
    ));

    let upper = free_delay_mean_world(
        "",
        "",
        "delay M::Call::send ~ discrete { 1 ms: 1 };\n\
            delay M::Call::toggle ~ discrete { 1 ms: 1 };\n",
        "under One",
        "holds(c.late)",
        "<= 3 ms",
    );
    assert_eq!(
        rejected_rule(&upper, CLAIM, &offer_infinity(&upper)),
        ProbabilityCertificateRule::ThresholdMissed
    );
}

/// Neither operation disables the other, so both flags are set by the end
/// of the ordered step. Only the order send, toggle visits late alone.
fn independent_tie(target: &str) -> World {
    let declarations = format!(
        "pre Send using v on M::Call::send {{ not self.late }}\n\
         post Sent using v on M::Call::send {{ self.late }}\n\
         pre Give using v on M::Call::toggle {{ not self.retried }}\n\
         post Gave using v on M::Call::toggle {{ self.retried }}\n\
         delay M::Call::send ~ discrete {{ 1 ms: 1 }};\n\
         delay M::Call::toggle ~ discrete {{ 1 ms: 1 }};\n\
         workload One on M {{ weight Call::send = 1; weight Call::toggle = 1; }}\n\
         time invariant Deadline when {{ not self.late or not self.retried }} {{ self.x <= 2 ms }}\n\
         probabilistic MeanTime using inf on M over (c: M::Call) under One on origin \
         {{ expected elapsed until holds({target}) >= 3 ms }}\n"
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("send", &["late"]), ("toggle", &["retried"])]),
        PROFILES,
        &format!("{}{declarations}", timed_world::DENSE),
    )
}

#[trace("FR-921-AC-7")]
#[test]
fn a_target_passed_inside_a_tie_is_unsupported_but_a_persistent_hit_is_checked() {
    let transient = independent_tie("c.late and not c.retried");
    let empty = value_free(&transient, Vec::new());
    let result = check(&transient, CLAIM, &empty);
    assert!(
        matches!(result, Err(ProbabilityDocumentError::Unsupported)),
        "{result:?}"
    );

    // Both orders reach late by the end of the step, so infinity is false.
    let persistent = independent_tie("c.late");
    assert_eq!(
        rejected_rule(&persistent, CLAIM, &offer_infinity(&persistent)),
        ProbabilityCertificateRule::Malformed
    );
}

/// No rational appears in the offer. One bit stops while constructing the
/// timed subject. Two bits admit the subject and both rebuilt tie shares of 1/2.
#[trace("FR-921-AC-7", "FR-921-AC-29")]
#[test]
fn the_rebuilt_tie_probabilities_require_two_bits() {
    let tie = race(1);
    let offer = offer_infinity(&tie);
    let mut limits = original_limits(&tie, CLAIM);
    limits.scalar_bits = 1;
    let short = check_limited(&tie, CLAIM, &offer, limits);
    assert!(
        matches!(
            short,
            Err(ProbabilityDocumentError::Stopped(ref stop))
                if stop.cause == fsl_foundation::stop_record::StopCause::ValueLimit
                    && stop.setting == Some("exact_prob.max_rational_bits")
                    && stop.bound == Some(1)
                    && stop.needed.as_ref().is_some_and(|needed|
                        needed.unit == fsl_foundation::stop_record::StopUnit::Bits
                            && needed.amount == filament_exact::Needed::Exact(2))
        ),
        "{short:?}"
    );
    limits.scalar_bits = 2;
    let exact = check_limited(&tie, CLAIM, &offer, limits);
    assert!(
        matches!(
            exact,
            Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(_))
        ),
        "{exact:?}"
    );
}

#[trace("FR-921-AC-7", "FR-921-AC-29")]
#[test]
fn cancellation_of_a_tie_check_keeps_the_callers_cause() {
    let tie = race(1);
    let offer = offer_infinity(&tie);
    let limits = original_limits(&tie, CLAIM);
    for cause in [
        filament_exact::CancelCause::Requested,
        filament_exact::CancelCause::Deadline,
    ] {
        let fixture = if cause == CancelCause::Deadline {
            FixtureContext::new().with_deadline()
        } else {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            FixtureContext::new().with_cancel(cancel)
        };
        let cancel = fixture.bounds().cancel();
        let result = tie.checker().check_document(
            tie.package.checked().probabilistic_model().claims(),
            &claim_identity(request(&tie, CLAIM).claim).expect("claim"),
            &serde_json::to_vec(&offer).expect("certificate JSON"),
            limits,
            cancel,
        );
        assert_eq!(cancel.cause(), Some(cause));
        assert!(
            matches!(result, Err(ProbabilityDocumentError::Cancelled(actual)) if actual == cause),
            "{result:?}"
        );
    }
}

#[trace("FR-204-AC-24", "FR-921-AC-7")]
#[test]
fn a_tie_requires_the_complete_check() {
    let tie = race(1);
    let offer = offer_infinity(&tie);
    let limits = original_limits(&tie, CLAIM);
    let run = |budget| check_limited(&tie, CLAIM, &offer, budget);
    let accepted = run(limits);
    assert!(
        matches!(
            accepted,
            Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(_))
        ),
        "{accepted:?}"
    );

    let mut states = limits;
    states.states = 2;
    let mut edges = limits;
    edges.edges = 1;
    let mut storage = limits;
    storage.storage_bytes = 1;
    for (budget, expected, amount) in [
        (states, ProbabilityDocumentLimit::States, 2),
        (edges, ProbabilityDocumentLimit::Edges, 1),
        (storage, ProbabilityDocumentLimit::StorageBytes, 1),
    ] {
        let result = run(budget);
        let (cause, unit) = if expected == ProbabilityDocumentLimit::StorageBytes {
            (
                fsl_foundation::stop_record::StopCause::StorageLimit,
                fsl_foundation::stop_record::StopUnit::Bytes,
            )
        } else {
            (
                fsl_foundation::stop_record::StopCause::SearchLimit,
                fsl_foundation::stop_record::StopUnit::Count,
            )
        };
        assert!(
            matches!(
                result,
                Err(ProbabilityDocumentError::Stopped(ref stop))
                    if stop.cause == cause
                        && stop.setting == Some(expected.setting())
                        && stop.bound == Some(amount)
                        && stop.needed.as_ref().is_some_and(|needed|
                            needed.unit == unit
                                && matches!(
                                    needed.amount,
                                    filament_exact::Needed::Exact(n)
                                        | filament_exact::Needed::AtLeast(n) if n > amount
                                ))
            ),
            "{expected:?}: {result:?}"
        );
    }
    let fixture = FixtureContext::new().with_deadline();
    let result = tie.checker().check_document(
        tie.package.checked().probabilistic_model().claims(),
        &claim_identity(request(&tie, CLAIM).claim).expect("claim"),
        &serde_json::to_vec(&offer).expect("certificate JSON"),
        limits,
        fixture.bounds().cancel(),
    );
    assert!(
        matches!(
            result,
            Err(ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        ),
        "{result:?}"
    );
}

/// The checker's reading of `document` under explicit document `limits`.
fn check_limited(
    world: &World,
    claim: &str,
    document: &Value,
    limits: fsl_replay::ProbabilityDocumentLimits,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    world.checker().check_document(
        world.package.checked().probabilistic_model().claims(),
        &claim_identity(request(world, claim).claim).expect("claim"),
        &serde_json::to_vec(document).expect("certificate JSON"),
        limits,
        &Cancel::new(),
    )
}
