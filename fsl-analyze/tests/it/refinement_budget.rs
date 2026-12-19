// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126-AC-26, FR-126-AC-34 (TC-521, TC-3245): refinement keys its initial
//! states one at a time under the explored-state budget.

use filament_exact::Cancel;
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_analyze::test_context::TestRoot;
use fsl_eval::model_subject::ModelSubject;
use fsl_replay::{IncompleteCause, ModelCheckLimit, ModelCheckLimits, ReachedLimit, SafetyOutcome};
use ix_trace_rs::trace;

use crate::ring_world::{RingWorld, Variant};

fn heavy() -> RingWorld {
    RingWorld::variant(Variant {
        heavy: 150,
        ..Variant::default()
    })
}

/// FR-126-AC-26 (TC-521): `check_refinement` keys its initial set one state at
/// a time and refuses at `max_states` before keying the rest. Three equal
/// initial states are all keyed under the default budget, but none
/// under `max_states` 0, which refuses with `MaxStates` naming 0.
#[trace("TC-521", "TC-3245", "FR-126-AC-26", "FR-126-AC-34")]
#[test]
fn refinement_refuses_at_max_states_before_keying_the_later_initial_states() {
    let world = RingWorld::with(
        Variant::default(),
        &crate::ring_world::ring_is_queue("items = sequence[];"),
    );
    let check = |max_states: usize, spill_memory_ceiling_bytes| {
        let mut simulation = world.concrete_request();
        let first = simulation.initial[0].clone();
        simulation.initial = vec![first.clone(), first.clone(), first];
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = max_states;
        let before = fsl_analyze::model_check::keyed_initial_states();
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let outcome = check_refinement(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                abstract_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation,
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: vec![world.abstract_initial()].into(),
                max_depth: Some(0),
                limits,
                retained: None,
            },
            &cancel,
            &root.exec(),
        )
        .expect("the refinement is checked")
        .safety;
        (
            outcome,
            fsl_analyze::model_check::keyed_initial_states() - before,
        )
    };
    for ceiling in [None, Some(1024)] {
        let (outcome, keyed) = check(ModelCheckLimits::default().limits.max_states, ceiling);
        assert!(
            matches!(outcome, SafetyOutcome::BoundReached { depth: 0, .. }),
            "{outcome:?}"
        );
        assert_eq!(keyed, 3, "every initial state is keyed within the budget");
        let (outcome, keyed) = check(0, ceiling);
        assert!(
            matches!(
                outcome,
                SafetyOutcome::Stopped {
                    cause: IncompleteCause::ResourceExhausted,
                    limit: Some(ReachedLimit {
                        limit: ModelCheckLimit::MaxStates,
                        value: 0,
                    }),
                    ..
                }
            ),
            "{outcome:?}"
        );
        assert_eq!(
            keyed, 0,
            "the zero-budget crossing root is not constructed or keyed"
        );
    }
}

#[test]
#[trace("TC-3245", "FR-126-AC-34", "FR-126-AC-26")]
fn spilled_refinement_maps_duplicate_roots_to_one_certificate_position() {
    let world = heavy();
    let run = |spill_memory_ceiling_bytes| {
        let mut simulation = world.concrete_request();
        simulation.initial = vec![simulation.initial[0].clone(); 3];
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let result = check_refinement(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                abstract_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation,
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: fsl_replay::AbstractInitial::Mapped,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                retained: None,
            },
            &cancel,
            &root.exec(),
        )
        .expect("mapped refinement");
        let SafetyOutcome::Holds { certificate, stats } = result.safety else {
            panic!("the ring refines the mapped queue: {result:?}")
        };
        assert_eq!(certificate.initial, [0, 0, 0]);
        (certificate, stats)
    };
    assert_eq!(run(Some(1024)), run(None));
}
