// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-61 (protocol assumption witness): the assumption
//! lasso of a strengthened implementation, offered for the refinement whose
//! assumption is established, is not reproduced.

use filament_exact::Cancel;
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_replay::{
    open_protocol_systems, replay_protocol_assumption_witness, ModelCheckLimits,
    ProtocolAssumptionReplaySettlement, SafetyOutcome,
};
use ix_trace_rs::trace;

use super::{cas_twice, protocol_binding, Variant, World, UNLIMITED};

fn world(strengthened: bool) -> World {
    let mut source = cas_twice(true, false).replace(
        "protocol Twice",
        "pre PeekPre using v on Impl::Counter::peek { self.value = 2 }\nprotocol Twice",
    );
    if strengthened {
        source = source.replace(
            "step Impl::Counter::peek -> stutter;",
            "step Impl::Counter::peek -> stutter;\nassume fair weak whole Impl::Counter::beginA;",
        );
    }
    World::with_internals(
        Variant {
            peek: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    )
}

fn safety(world: &World) -> SafetyOutcome {
    check_refinement(
        RefinementCheckRequest {
            refinement: world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding()),
            max_depth: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted")
    .safety
}

/// R-61: `CasTwice` with an implementation assumption `fair weak whole
/// beginA` added to the paired `peek` row is strengthened: the protocol's
/// adversarial scheduling cannot establish it, and the checker returns the
/// assumption lasso. Without that added assumption the refinement is the
/// established neighbour.
///
/// Hand derivation: the lasso loops on `peek`, which the added assumption
/// does not exclude while `beginA` stays enabled; it is a witness for the
/// strengthened refinement only. The established neighbour has the same
/// concrete and abstract systems without the added `assume` row, so the
/// weak-whole assumption on `beginA` is not required of the protocol. Offered
/// for the established neighbour the lasso does not reproduce: the replay
/// settles `Inconclusive` with the disagreement `Verdicts` (the proved
/// verdict a violation, the replayed one a success). Analysis of the
/// neighbour holds (uncertified) and returns no assumption witness.
#[trace("FR-1051-AC-16")]
#[test]
fn r61_an_assumption_lasso_offered_for_the_established_refinement_is_not_reproduced() {
    let strengthened = world(true);
    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
        ..
    } = safety(&strengthened)
    else {
        panic!("the strengthened assumption is not established");
    };
    let established = world(false);
    let neighbour = safety(&established);
    assert!(
        matches!(neighbour, SafetyOutcome::HoldsUncertified { .. }),
        "the neighbour holds: {neighbour:?}"
    );
    let systems = open_protocol_systems(
        established.refinement(),
        &established.concrete_request(UNLIMITED),
        established.package(),
        vec![established.abstract_initial()],
        protocol_binding().over,
        &[],
    )
    .expect("the established refinement opens its systems");
    let settled = replay_protocol_assumption_witness(established.refinement(), &systems, &witness)
        .expect("the replay settles");
    assert!(
        matches!(
            settled,
            ProtocolAssumptionReplaySettlement::Inconclusive(
                fsl_replay::DisagreementCause::Verdicts { .. }
            )
        ),
        "{settled:?}"
    );
}
