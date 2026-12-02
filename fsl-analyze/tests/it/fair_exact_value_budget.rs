// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fair reachability keeps exact evidence when its values fit the rational
//! budget; only values past it take FR-1042's interval route.

use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, AnalyzeRecord, Engines};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{ModelCheckLimits, ProofBasis, TerminalValue};
use ix_trace_rs::trace;

use crate::prob_world::{self, World};

fn ratio(numerator: i64, denominator: i64) -> Rational {
    Rational::new(
        filament_exact::Integer::from(numerator),
        filament_exact::Integer::from(denominator),
    )
    .expect("a nonzero denominator")
}

/// Settle `claim` with `max_precision_bits` 16 and a `max_rational_bits`
/// budget below 8 × 16 bits, the working budget of the fair solve.
fn settle_with_budget(world: &World, claim: &str, max_rational_bits: u64) -> AnalyzeRecord {
    let mut request = world.request(claim, ModelCheckLimits::default());
    request.limits.max_rational_bits = max_rational_bits;
    request.limits.max_precision_bits = 16;
    analyze_items(
        &Engines::fsl().expect("the linked engines are admitted"),
        vec![exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(0),
            request,
        )],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
    )
    .remove(0)
}

/// FR-1041-AC-1: the fair minimum 1/2 (one-bit numerator, two-bit
/// denominator) fits a two-bit budget, so it settles `ExactValue`.
#[trace("TC-3150", "FR-1041-AC-1")]
#[test]
fn fair_reachability_keeps_an_exact_value_with_a_small_rational_budget() {
    let world = World::new(&prob_world::fair_bounds_w(
        "probabilistic FairMin using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,2) [ eventually holds(w.g) ] }",
    ));
    let record = settle_with_budget(&world, "FairMin", 2);
    let terminal = record.terminal().expect("the fair claim settles");
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        ..
    } = terminal.value()
    else {
        panic!("the exact value 1/2 fits the two-bit budget: {terminal:?}");
    };
    assert_eq!(value.value(), &ratio(1, 2));
}

/// FR-1041-AC-3: the drift model's fair values (0 and 1) and its fair
/// witness's exact chain fit a 32-bit budget, below the fair solve's 128-bit
/// working budget, so `>= 1/4` is refuted by FR-202's fair evidence rather than
/// stopping at `max_rational_bits`.
#[trace("TC-3150", "FR-1041-AC-3")]
#[test]
fn fair_reachability_refutes_with_fair_evidence_under_a_small_fitting_budget() {
    let world = World::new(&prob_world::fair_drift(
        "probabilistic DriftRefuted using inf on M over (w: M::W) \
             under every scheduler fair strong W::go on origin \
             { probability >= rational(1,4) [ eventually holds(w.g) ] }",
    ));
    let record = settle_with_budget(&world, "DriftRefuted", 32);
    assert_eq!(
        record.terminal().expect("the fair claim settles").value(),
        &TerminalValue::Refuted,
        "{record:#?}"
    );
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("strict replay accepted the fair counterexample")
        .evidence();
    let system = fsl_eval::simulation::model::ModelSystem::new(world.subject().simulation)
        .expect("checked W model");
    let initial = &system.initial()[0];
    let actions = system
        .actions(initial)
        .expect("initial actions")
        .expect("resolved initial actions");
    let drift = actions
        .iter()
        .find(|action| action.identity.operation.contains("drift"))
        .expect("drift is enabled at s");
    let drift = fsl_replay::Schedule::of(&system, &drift.identity).expect("canonical schedule");
    assert!(
        witness.scheduler.iter().any(|(key, choice)| {
            key == &witness.initial_key
                && matches!(
                    choice,
                    fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action)
                        if action == &fsl_replay::ProductAction::Identity(drift.clone())
                )
        }),
        "FR-202 fair evidence: the replayed scheduler takes drift from s into u: {witness:#?}"
    );
}
