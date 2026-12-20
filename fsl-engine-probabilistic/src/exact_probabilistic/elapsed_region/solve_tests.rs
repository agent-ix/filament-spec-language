// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original private solver assertions with caller-owned native scenarios.

use super::*;
use crate::exact_probabilistic::item::{fixture, ItemExec};
#[cfg(feature = "test-support")]
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::ProbBuild;
#[cfg(test)]
use crate::{timed_hand_models, timed_world::World};
use filament_exact::{Cancel, CancelCause};
use fsl_eval::simulation::model::TimedSystem;
use fsl_foundation::stop_record::StopCause;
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

/// The exact ratio `n/d`, held under `item`.
fn ratio(item: &ItemExec<'_>, n: i64, d: i64) -> Q {
    item.small(n, d).expect("positive denominator")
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
fn built<'i, 'model, S: Scenario<'model>>(
    scenario: &mut S,
    index: usize,
    item: &'i ItemExec<'i>,
) -> (ProbProduct, Option<Analysis>, ExactProbLimits) {
    let (request, claim, _) = scenario.fixture(index);
    let system = crate::exact_probabilistic::admit_in_scope(request, item, item.cancel())
        .expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx())
        .expect("named dense time");
    let mut limits = scenario.exact_limits();
    limits.model.limits.max_states = 16_384;
    limits.model.limits.max_transitions = 131_072;
    limits.document.storage_bytes = 256 << 20;
    let (built, analysis) = super::super::build(
        &system,
        timed,
        claim,
        &limits,
        true,
        scenario.operations(),
        item,
    )
    .expect("the actual producer regions close");
    let ProbBuild::Built(product) = built else {
        panic!("complete product")
    };
    (product, analysis, limits)
}

#[trace("FR-877-AC-14")]
#[test]
#[cfg(test)]
fn signed_transient_pair_preserves_both_exact_values() {
    let world = fixture("<= 1 ms");
    let item = fixture::item();
    let limits = ExactProbLimits::default();
    let mut budget = Budget {
        item: &item,
        bits: limits.max_rational_bits,
        bytes: limits.document.storage_bytes,
    };
    // A exits to reward +1/2 or visits B, each with probability 1/2.
    // B exits to reward -1/2 or visits A, each with probability 1/2.
    // Thus A - B/2 = 1/4 and B - A/2 = -1/4.
    let r = |n, d| ratio(&item, n, d);
    let rows = vec![
        vec![r(1, 1), r(-1, 2), r(1, 4)],
        vec![r(-1, 2), r(1, 1), r(-1, 4)],
    ];
    assert_eq!(
        matrix_solve(rows, &mut budget).expect("the transient chain has unique values"),
        vec![r(1, 6), r(-1, 6)]
    );
}

#[trace("FR-877-AC-7")]
#[cfg(feature = "test-support")]
fn producer_skew_derives_all_six_raw_cdf_extrema<'model, S: Scenario<'model>>(scenario: &mut S) {
    for (index, (form, lower, upper)) in [
        ("<= 1 ms", (0, 1), (1, 2)),
        ("<= 1.5 ms", (1, 2), (1, 1)),
        (">= 1.5 ms", (0, 1), (1, 2)),
    ]
    .into_iter()
    .enumerate()
    {
        let item = fixture::shared(Cancel::new());
        let half = ratio(item, 1, 2);
        let (lower, upper) = (ratio(item, lower.0, lower.1), ratio(item, upper.0, upper.1));
        let (product, analysis, limits) = built(scenario, index, item);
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
            let solution = solve(&product, &half, maximum, analysis.as_ref(), &limits, item)
                .expect("the exact producer solver prices either objective");
            // Every proper policy has activation mass 1 on this acyclic
            // subject, so undoing the legitimate q=.5 shift gives its CDF.
            assert_eq!(
                item.add(&solution.values[start], &half).unwrap(),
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
    let item = fixture::shared(Cancel::new());
    let (product, analysis, mut limits) = built(scenario, 0, item);
    let solution = solve(
        &product,
        &ratio(item, 1, 2),
        false,
        analysis.as_ref(),
        &limits,
        item,
    )
    .expect("the hand minimum refutes");
    let honest = solution
        .finite_paths(&product, &limits, item)
        .expect("the full tree fits")
        .expect("acyclic selected policy");
    assert_eq!(honest.paths.len(), 2);
    let mut mass = item.zero().unwrap();
    for path in &honest.paths {
        mass = item.add(&mass, &path.probability).unwrap();
    }
    assert_eq!(mass, item.one().unwrap());
    limits.document.storage_bytes = 1;
    assert!(matches!(
        solution.finite_paths(&product, &limits, item),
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
    let item = fixture::shared(Cancel::new());
    let (product, analysis, limits) = built(scenario, 0, item);
    let solution = solve(
        &product,
        &ratio(item, 1, 2),
        false,
        analysis.as_ref(),
        &limits,
        item,
    )
    .expect("the hand minimum refutes");
    item.cancel().cancel(CancelCause::Requested);
    assert!(matches!(
        solution.finite_paths(&product, &limits, item),
        Err(ProductRefusal::Stopped(ProductStop::Record(record)))
            if record.cause == StopCause::from(CancelCause::Requested)
    ));
    let limited = fixture::item_with(Cancel::new(), 1);
    assert!(matches!(
        solution.finite_paths(&product, &limits, &limited),
        Err(ProductRefusal::Stopped(ProductStop::Record(record)))
            if record.cause == StopCause::SearchLimit
    ));
}
