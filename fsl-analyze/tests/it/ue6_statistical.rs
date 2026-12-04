// SPDX-License-Identifier: AGPL-3.0-or-later
//! UE-6, statistical route: `inc`'s precondition has no value at the
//! reachable state `v = 1`. ADR-018 UE-6: no claim over the subject is
//! proved or accepted, even one decided before that state.

use filament_exact::Cancel;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::statistical::{check_statistical, StatisticalRequest, DEFAULT_MAX_WITNESSES};
use fsl_foundation::selection::DefinitionRef;
use fsl_replay::statistical::{Decision, StatisticalLimits, StatisticalMethod, StatisticalOutcome};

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

fn statistical_contract_undefined_is_a_sampled_refutation() {
    let claim = "probabilistic Safe using ev on M over (c: M::Cell) under Even on origin \
         with alpha 0.01, beta 0.01, indifference 0.1 \
         { probability >= 0.5 [ always[0,2] holds(c.v >= 0) ] }";
    let world = world(claim);
    let StatisticalOutcome::Completed(verdict) = check_statistical(
        StatisticalRequest {
            subject: world.subject(),
            claim: world.claim("Safe"),
            method: StatisticalMethod::Okamoto,
            seed: 7,
            workers: 1,
            sampler: DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
                .expect("sampler identity"),
            limits: StatisticalLimits::default(),
            max_witnesses: DEFAULT_MAX_WITNESSES,
            symmetry: Vec::new(),
            timed_sampling: fsl_replay::statistical::TimedSampling::default(),
        },
        &Cancel::new(),
    )
    .expect("statistical run completes") else {
        panic!("expected a completed statistical verdict")
    };
    assert_eq!(verdict.decision, Decision::Rejected);
    assert_eq!(verdict.tests.len(), 1);
    assert_eq!(verdict.tests[0].samples, 0);
    let undefined = verdict.tests[0]
        .undefined
        .as_ref()
        .expect("the sampled test retains the undefined guard");
    assert_eq!(undefined.evaluation.site.position, 1);
    assert_eq!(
        undefined.evaluation.site.locus,
        fsl_replay::UndefinedLocus::Contract("CanInc".to_owned())
    );
    assert!(format!("{:?}", undefined.evaluation.cause).contains("DivisionByZero"));
}

#[ix_trace_rs::trace("FR-189-AC-21")]
#[test]
fn ue6_statistical_walk_through_the_state() {
    statistical_contract_undefined_is_a_sampled_refutation();
}

