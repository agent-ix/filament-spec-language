// SPDX-License-Identifier: AGPL-3.0-or-later
//! UE-6, statistical route: `inc`'s precondition has no value at the
//! reachable state `v = 1`. ADR-018 UE-6: no claim over the subject is
//! proved or accepted, even one decided before that state.

use filament_exact::Undefined;
use filament_semantic_value::catalog::{UndefinedReason, UndefinedRecord};
use filament_semantic_value::checking::CheckMode;
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::statistical::{
    Decision, SampledParity, SampledWitnessReplay, StatisticalMethod, UndecidedCause, WitnessValue,
};
use fsl_replay::UndefinedLocus;
use fsl_replay_base::test_support::{FixtureCheckedCopy, FixtureContext};
use ix_trace_rs::trace;

use crate::prob_world::{self, World};

fn world(claim: &str) -> World {
    let mut model = prob_world::undetermined(claim);
    model.body = format!(
        "function undefined_remainder using vc(x: Integer): Integer pure {{ 6 mod x }}\n\
         pre CanInc using vc on M::Cell::inc {{ undefined_remainder(1 - self.v) >= 0 }}\n\
         post Inc using vc on M::Cell::inc {{ self.v - pre(self.v) = 1 }}\n\
         workload Even on M {{ weight Cell::inc = 1; }}\n{claim}"
    );
    World::new_with_mode(&model, CheckMode::Kernel)
}

/// FR-189-AC-21: the walk reaches the state whose `inc` guard `CanInc` has no
/// value and the test is Rejected with that contract.
#[trace("FR-189-AC-21")]
#[test]
fn ue6_statistical_walk_through_the_state() {
    let claim = "probabilistic Safe using ev on M over (c: M::Cell) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,2] holds(c.v >= 0) ] }";
    let verdict =
        crate::statistical_model::decided(&world(claim), "Safe", StatisticalMethod::Okamoto);
    assert_eq!(verdict.decision, Decision::Rejected);
    let [test] = &verdict.tests[..] else {
        panic!("one test: {:?}", verdict.tests);
    };
    let undefined = test.undefined.as_ref().expect("the undefined contract");
    let site = &undefined.evaluation.site;
    assert!(
        matches!(&site.locus, UndefinedLocus::Contract(clause) if clause == "CanInc"),
        "{:?}",
        site.locus
    );
    assert!(site.transition.is_some(), "the guard names its transition");
}

/// The atom `undefined_remainder(c.v) >= 0` has no value at position 0
/// (`v = 0`), which the walk reads whatever the horizon (ADR-018 UE-1). No
/// criterion states UE-1 alone, so the test carries no criterion tag.
#[test]
fn ue6_statistical_atom_undefined_at_position_zero() {
    let claim = "probabilistic Safe using ev on M over (c: M::Cell) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,0] holds(undefined_remainder(c.v) >= 0) ] }";
    let verdict =
        crate::statistical_model::decided(&world(claim), "Safe", StatisticalMethod::Okamoto);
    assert_eq!(verdict.decision, Decision::Rejected);
}

/// The Cell model whose `inc` precondition is refused, not undefined, at the
/// reachable state `v = 1`: the kernel refuses `convert<Int[0,9]>(10)`.
fn refused_world(claim: &str) -> World {
    let mut model = prob_world::undetermined(claim);
    model.body = format!(
        "function refused_pick using vc(x: Integer): Int[0,9] pure {{ convert<Int[0,9]>(x) }}\n\
         pre CanInc using vc on M::Cell::inc {{ refused_pick(9 + self.v) >= 0 }}\n\
         post Inc using vc on M::Cell::inc {{ self.v - pre(self.v) = 1 }}\n\
         workload Even on M {{ weight Cell::inc = 1; }}\n{claim}"
    );
    World::new_with_mode(&model, CheckMode::Kernel)
}

/// FR-189-AC-5: over the AC-21 Cell model, a walk that reaches the state
/// whose `inc` guard is refused (`convert<Int[0,9]>(10)`), not undefined,
/// settles Undecided, `UndecidedSuccessor`, with no undefined contract.
#[trace("FR-189-AC-5")]
#[test]
fn ue6_statistical_refused_guard_stays_an_undecided_successor() {
    let claim = "probabilistic Safe using ev on M over (c: M::Cell) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,2] holds(c.v >= 0) ] }";
    let verdict = crate::statistical_model::decided(
        &refused_world(claim),
        "Safe",
        StatisticalMethod::Okamoto,
    );
    assert_eq!(
        verdict.decision,
        Decision::Undecided(UndecidedCause::UndecidedSuccessor)
    );
    let [test] = &verdict.tests[..] else {
        panic!("one test: {:?}", verdict.tests);
    };
    assert!(test.undefined.is_none(), "{:?}", test.undefined);
}

/// FR-193-AC-4: the model-origin witness of FR-189-AC-21 is kept with the
/// undefined contract `CanInc` and replays `Reproduced` with the same locus;
/// with its cause changed to `precondition-false` it settles
/// `Inconclusive(ReplayParity)`.
#[trace("TC-640", "FR-193-AC-4")]
#[test]
fn ue6_statistical_model_origin_witness_replays() {
    let claim = "probabilistic Safe using ev on M over (c: M::Cell) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,2] holds(c.v >= 0) ] }";
    let world = world(claim);
    let verdict = crate::statistical_model::decided(&world, "Safe", StatisticalMethod::Okamoto);
    let [witness] = &verdict.witnesses[..] else {
        panic!("one kept witness: {:?}", verdict.witnesses);
    };
    let WitnessValue::Undefined(evaluation) = &witness.value else {
        panic!("an undefined witness: {:?}", witness.value);
    };
    assert!(
        matches!(&evaluation.site.locus, UndefinedLocus::Contract(clause) if clause == "CanInc"),
        "{:?}",
        evaluation.site.locus
    );
    let replayed =
        crate::statistical_witness_support::replay(&world, "Safe", &verdict.provenance, witness);
    assert!(matches!(replayed, Ok(SampledWitnessReplay::Reproduced)));

    // By hand: the walk's first `inc` reaches `v = 1` at position 1, where the
    // guard computes `6 mod (1 - 1)`.
    assert_eq!(evaluation.site.position, 1);
    assert_eq!(
        evaluation.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );

    let fixture = FixtureContext::new();
    let mut evaluation = evaluation.copy_within(fixture.bounds(), fixture.storage())
        .expect("the undefined evaluation copies within fixture limits");
    evaluation.cause = UndefinedCause::Family(UndefinedRecord {
        reason: UndefinedReason::PreconditionFalse,
        fields: std::collections::BTreeMap::new(),
    });
    let changed = fsl_replay::statistical::SampledWitness {
        test: witness.test,
        trace: witness.trace,
        steps: witness.steps.clone(),
        end: witness.end.clone(),
        path_probability: witness.path_probability.fixture_copy(),
        value: WitnessValue::Undefined(evaluation),
        wire: witness.wire.clone(),
    };
    let replayed =
        crate::statistical_witness_support::replay(&world, "Safe", &verdict.provenance, &changed);
    // The replay reads the original value, so the changed cause alone
    // disagrees.
    assert!(matches!(
        replayed,
        Ok(SampledWitnessReplay::Inconclusive(SampledParity::Value { recorded, replayed: Some(replayed) }))
            if *recorded == changed.value && *replayed == witness.value
    ));
}

/// FR-189-AC-21, regenerative method: a long-run walk whose step reaches the
/// state with no `inc` guard value is Rejected with that contract, as the
/// bounded walk is. The regeneration walk's `Ended::Contract` arms are
/// expected unreachable (the expansion error is matched first); this test
/// stays either way.
#[trace("FR-189-AC-21")]
#[test]
fn ue6_statistical_regeneration_walk_through_the_state() {
    let claim = "probabilistic Safe using ev on M over (c: M::Cell) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { long_run_fraction holds(c.v >= 0) >= 0.5 }";
    let verdict = crate::statistical_model::decided(
        &world(claim),
        "Safe",
        StatisticalMethod::Regenerative { min_cycles: 10 },
    );
    assert_eq!(verdict.decision, Decision::Rejected);
    let [test] = &verdict.tests[..] else {
        panic!("one test: {:?}", verdict.tests);
    };
    let undefined = test.undefined.as_ref().expect("the undefined contract");
    assert!(
        matches!(&undefined.evaluation.site.locus, UndefinedLocus::Contract(clause) if clause == "CanInc"),
        "{:?}",
        undefined.evaluation.site.locus
    );
}
