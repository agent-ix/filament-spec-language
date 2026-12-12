// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original private solver assertions with caller-owned native scenarios.

use super::*;
#[cfg(feature = "test-support")]
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::ProbBuild;
#[cfg(test)]
use crate::{timed_hand_models, timed_world::World};
use filament_exact::CancelCause;
#[cfg(feature = "test-support")]
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::model::TimedSystem;
use ix_trace_rs::trace;

#[cfg(feature = "test-support")]
pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "producer_skew_derives_all_six_raw_cdf_extrema" => {
            producer_skew_derives_all_six_raw_cdf_extrema(scenario)
        }
        "finite_paths_reserves_working_storage_before_materializing_a_tree" => {
            finite_paths_reserves_working_storage_before_materializing_a_tree(scenario)
        }
        "finite_paths_preserves_cancellation_and_work_limits" => {
            finite_paths_preserves_cancellation_and_work_limits(scenario)
        }
        _ => return false,
    }
    true
}

fn ratio(n: i64, d: i64) -> Rational {
    Rational::new(n.into(), d.into()).expect("positive denominator")
}

#[cfg(test)]
fn fixture(form: &str) -> World {
    timed_hand_models::skew(&timed_hand_models::every(
        "Probe",
        &format!(
            "quantile 0.5 of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) {form}"
        ),
    ))
}

#[cfg(feature = "test-support")]
fn built<'model, S: Scenario<'model>>(
    scenario: &mut S,
    index: usize,
    cancel: &Cancel,
) -> (ProbProduct, Option<Analysis>, ExactProbLimits, WorkScope) {
    let (request, claim, _) = scenario.fixture(index);
    let system = ModelSystem::new(request).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).expect("named dense time");
    let mut limits = scenario.exact_limits();
    limits.model.limits.max_states = 16_384;
    limits.model.limits.max_transitions = 131_072;
    limits.document.storage_bytes = 256 << 20;
    let work = WorkScope::new(system.meter_limits());
    let (built, analysis) = super::super::build(
        &system,
        timed,
        claim,
        &limits,
        cancel,
        true,
        scenario.operations(),
    )
    .expect("the actual producer regions close");
    let ProbBuild::Built(product) = built else {
        panic!("complete product")
    };
    (product, analysis, limits, work)
}

#[trace("FR-877-AC-14")]
#[test]
#[cfg(test)]
fn signed_transient_pair_preserves_both_exact_values() {
    let world = fixture("<= 1 ms");
    let cancel = Cancel::new();
    let work = WorkScope::new(world.system().meter_limits());
    let limits = ExactProbLimits::default();
    let mut budget = Budget {
        meter: work.meter(),
        cancel: &cancel,
        bits: limits.max_rational_bits,
        bytes: limits.document.storage_bytes,
    };
    // A exits to reward +1/2 or visits B, each with probability 1/2.
    // B exits to reward -1/2 or visits A, each with probability 1/2.
    // Thus A - B/2 = 1/4 and B - A/2 = -1/4.
    let rows = vec![
        vec![one(), ratio(-1, 2), ratio(1, 4)],
        vec![ratio(-1, 2), one(), ratio(-1, 4)],
    ];
    assert_eq!(
        matrix_solve(rows, &mut budget).expect("the transient chain has unique values"),
        vec![ratio(1, 6), ratio(-1, 6)]
    );
}

#[trace("FR-877-AC-7")]
#[cfg(feature = "test-support")]
fn producer_skew_derives_all_six_raw_cdf_extrema<'model, S: Scenario<'model>>(scenario: &mut S) {
    let half = ratio(1, 2);
    for (index, (form, lower, upper)) in [
        ("<= 1 ms", zero(), half.clone()),
        ("<= 1.5 ms", half.clone(), one()),
        (">= 1.5 ms", zero(), half.clone()),
    ]
    .into_iter()
    .enumerate()
    {
        let cancel = Cancel::new();
        let (product, analysis, limits, work) = built(scenario, index, &cancel);
        assert!(
            product.decided.iter().all(|(at, _)| matches!(
                product.states[at.index()].monitor,
                Some(MonitorState::Measure {
                    phase: MeasurePhase::Complete,
                    ..
                })
            )),
            "every terminal in this hand subject activates and completes"
        );
        let start = product.initial[0].2.index();
        for (maximum, expected) in [(false, lower), (true, upper)] {
            let solution = solve(
                &product,
                &half,
                maximum,
                analysis.as_ref(),
                &limits,
                &cancel,
                &work,
            )
            .expect("the exact producer solver prices either objective");
            // Every proper policy has activation mass 1 on this acyclic
            // subject, so undoing the legitimate q=.5 shift gives its CDF.
            assert_eq!(
                solution.values[start].add(&half),
                expected,
                "{form}, maximum={maximum}"
            );
        }
    }
}

#[trace("FR-877-AC-9", "FR-877-AC-10")]
#[cfg(feature = "test-support")]
fn finite_paths_reserves_working_storage_before_materializing_a_tree<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let cancel = Cancel::new();
    let (product, analysis, mut limits, work) = built(scenario, 0, &cancel);
    let solution = solve(
        &product,
        &ratio(1, 2),
        false,
        analysis.as_ref(),
        &limits,
        &cancel,
        &work,
    )
    .expect("the hand minimum refutes");
    let honest = solution
        .finite_paths(&product, &limits, &cancel, &work)
        .expect("the full tree fits")
        .expect("acyclic selected policy");
    assert_eq!(honest.paths.len(), 2);
    assert_eq!(
        honest
            .paths
            .iter()
            .fold(zero(), |mass, path| mass.add(&path.probability)),
        one()
    );
    limits.document.storage_bytes = 1;
    assert!(matches!(
        solution.finite_paths(&product, &limits, &cancel, &work),
        Err(ProductRefusal::Stopped(ProductStop::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: 1
        }))
    ));
    // The graph/solution were constructed before this deliberately smaller
    // evidence allowance, so the failure belongs to finite extraction.
}

#[trace("FR-877-AC-10")]
#[cfg(feature = "test-support")]
fn finite_paths_preserves_cancellation_and_work_limits<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let cancel = Cancel::new();
    let (product, analysis, limits, work) = built(scenario, 0, &cancel);
    let solution = solve(
        &product,
        &ratio(1, 2),
        false,
        analysis.as_ref(),
        &limits,
        &cancel,
        &work,
    )
    .expect("the hand minimum refutes");
    cancel.cancel(CancelCause::Requested);
    assert!(matches!(
        solution.finite_paths(&product, &limits, &cancel, &work),
        Err(ProductRefusal::Stopped(ProductStop::Cancelled(
            CancelCause::Requested
        )))
    ));
    let (request, _, _) = scenario.fixture(0);
    let mut meter_limits = ModelSystem::new(request)
        .expect("the system admits")
        .meter_limits();
    meter_limits.work_units = 1;
    let work = WorkScope::new(meter_limits);
    assert!(matches!(
        solution.finite_paths(&product, &limits, &Cancel::new(), &work),
        Err(ProductRefusal::PredicateRefused(outcome))
            if matches!(outcome.as_ref(), ClauseOutcome::Incomplete(_))
    ));
}
