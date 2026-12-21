// SPDX-License-Identifier: AGPL-3.0-or-later
//! The refinement-liveness drivers that `refinement_liveness` and the isolated
//! `refinement_liveness_cx1` binary share.

use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::ModelSimulationRequest;
use fsl_package::CheckedPackage;
use fsl_replay::{
    replay_refinement_trace, LivenessHalf, ModelCheckLimits, ModelCheckOutcome, RefinementOutcome,
    RefinementTraceSettlement, SafetyOutcome, TemporalCounterexample,
};
use fsl_semantics::model::observation::DocumentRef;

use crate::refinement_aux::World as AuxWorld;

pub(crate) fn check_aux(world: &AuxWorld<'_>) -> RefinementOutcome {
    run(
        &world.refinement(),
        world.concrete_request(),
        world.package(),
        world.abstract_initials(),
    )
}

pub(crate) fn hidden_tick_refinement(rows: &str) -> String {
    format!(
        "refinement HiddenTick using inf abstract Spec concrete Impl {{\n\
         population Spec::ms from Impl::ms;\n\
         object Spec::M from Impl::M {{ v = self.v; }}\n\
         step Impl::M::tick -> any;\n\
         {rows}}}"
    )
}

pub(crate) fn run(
    refinement: &dyn fsl_replay::RefinementRead,
    concrete: ModelSimulationRequest<'_>,
    package: &CheckedPackage,
    abstract_initials: Vec<DocumentRef>,
) -> RefinementOutcome {
    run_with_spill(refinement, concrete, package, abstract_initials, None, None)
}

pub(crate) fn run_with_spill(
    refinement: &dyn fsl_replay::RefinementRead,
    concrete: ModelSimulationRequest<'_>,
    package: &CheckedPackage,
    abstract_initials: Vec<DocumentRef>,
    spill_memory_ceiling_bytes: Option<u64>,
    fingerprint: Option<fsl_analyze::model_check::FingerprintOptions>,
) -> RefinementOutcome {
    let root = crate::route::TestRoot::new();
    let mut ctx = root.exec();
    check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            fingerprint,
            spill_memory_ceiling_bytes,
            refinement,
            concrete: ModelSubject {
                simulation: concrete,
                proof_bounds: Vec::new(),
            },
            abstract_package: package,
            abstract_initial: abstract_initials.into(),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut ctx,
    )
    .unwrap_or_else(|refusal| std::panic::panic_any(refusal))
}

pub(crate) fn holds(outcome: &RefinementOutcome) {
    assert!(matches!(outcome.safety, SafetyOutcome::Holds { .. }));
    let Some(LivenessHalf::Checked(ModelCheckOutcome::HoldsReduced { reductions, .. })) =
        &outcome.liveness
    else {
        panic!("the liveness half holds: {:?}", outcome.liveness);
    };
    assert!(reductions.is_empty());
}

/// The lasso `outcome`'s liveness half refutes with.
pub(crate) fn lasso(
    outcome: RefinementOutcome,
) -> TemporalCounterexample<fsl_replay::ConcreteTransition> {
    assert!(matches!(outcome.safety, SafetyOutcome::Holds { .. }));
    let Some(LivenessHalf::Checked(ModelCheckOutcome::Violated { counterexample, .. })) =
        outcome.liveness
    else {
        panic!("the liveness half is violated: {:?}", outcome.liveness);
    };
    *counterexample
}

/// The settlement FR-145 replay gives `payload` over `world`.
pub(crate) fn replayed(
    world: &AuxWorld<'_>,
    payload: &TemporalCounterexample<fsl_replay::ConcreteTransition>,
) -> RefinementTraceSettlement {
    let root = crate::route::TestRoot::new();
    let mut ctx = root.exec();
    replay_refinement_trace(
        &fsl_replay::RefinementReplayRequest {
            subject: fsl_replay::SimulationCertificateRequest {
                concrete_protocol_binding: None,
                abstract_protocol_binding: None,
                concrete: fsl_analyze::analyze::checked_subject(
                    &world.concrete_request(),
                    Vec::new(),
                )
                .unwrap_or_else(|| panic!("the concrete subject is checked")),
                refinement: fsl_replay::RefinementRead::name(&world.refinement()).to_owned(),
                abstract_initial: world.abstract_initials().into(),
            },
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        payload,
        &mut ctx,
    )
    .unwrap_or_else(|refusal| std::panic::panic_any(refusal))
}

/// Replay reproduces exactly the failure `payload` records.
pub(crate) fn assert_reproduced(
    world: &AuxWorld<'_>,
    payload: &TemporalCounterexample<fsl_replay::ConcreteTransition>,
) {
    match replayed(world, payload) {
        RefinementTraceSettlement::Reproduced { failure, .. } => {
            assert_eq!(Some(failure), payload.refinement);
        }
        other => panic!("the failure reproduces: {other:?}"),
    }
}
