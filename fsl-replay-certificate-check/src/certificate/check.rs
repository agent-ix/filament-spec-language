// SPDX-License-Identifier: AGPL-3.0-or-later
//! The plumbing the model-state certificate checkers share: FR-338's
//! [`check_closure`](super::closure::check_closure), FR-169's
//! [`check_state_graph`](super::state_graph::check_state_graph) and FR-149's
//! [`check_simulation_certificate`](super::simulation::check_simulation_certificate)
//! (which shares the bound pre-check and the fault vocabulary). Each
//! re-admits the subject the same way, stops at the same budgets with the
//! same causes and polls cancellation the same way, so the checkers cannot
//! drift from each other.

use crate::certificate::exact_ops::Settle;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    check_model_bounds, ExpansionReader, ModelSimulationRequest, ModelSystem,
};
use fsl_eval::simulation::{ExpansionFailure, ExpansionLimit, BOUND_POSITIONS};
use fsl_foundation::bound::ProofBound;
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::stop_record::StopRecord;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use crate::certificate::closure::{ClosureRefusal, TemporalCertificateCheck};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

/// The fault component of the checker that broke an invariant.
#[derive(Clone, Copy)]
pub(super) enum Checker {
    /// FR-338's closure checker.
    Closure,
    /// FR-169's state-graph checker.
    StateGraph,
    /// FR-149's simulation checker.
    Simulation,
}

impl Checker {
    const fn component(self) -> &'static str {
        match self {
            Self::Closure => "closure-check",
            Self::StateGraph => "state-graph-check",
            Self::Simulation => "simulation-check",
        }
    }

    /// The fault of this checker's broken `invariant`.
    pub(super) fn fault(self, invariant: &'static str) -> ClosureRefusal {
        ClosureRefusal::Fault(InternalFault::new(self.component(), invariant))
    }
}

/// The budgets a check's expansion and predicate stops name.
#[derive(Clone, Copy)]
pub(super) struct Budgets {
    /// The expansion's candidate bound.
    pub(super) max_candidates: u64,
}

impl Budgets {
    /// The budgets of `simulation`.
    pub(super) fn of(simulation: &ModelSimulationRequest<'_>) -> Self {
        Self {
            max_candidates: simulation.limits.expansion.max_candidates,
        }
    }
}

/// FR-120's admission of `simulation`'s `ModelSystem`, with EN-1's
/// requires-bound pre-check.
#[implements("FR-281-AC-22", "FR-169-AC-20")]
pub(super) fn admit<'a>(
    simulation: ModelSimulationRequest<'a>,
    proof_bounds: &[ProofBound],
    ctx: &mut EvalContext<'_>,
) -> Result<ModelSystem<'a>, ClosureRefusal> {
    let system = ModelSystem::new(simulation, ctx);
    let system = bounded(system, proof_bounds, ctx)?;
    Ok(system.sharing_expansions(ExpansionReader::CertificateChecker, ctx))
}

/// [`admit`] for the derived deadlock-freedom item, which reads the
/// identities its subject's universes cover alone (FR-124-AC-12).
pub(super) fn admit_read_identities<'a>(
    simulation: ModelSimulationRequest<'a>,
    proof_bounds: &[ProofBound],
    ctx: &mut EvalContext<'_>,
) -> Result<ModelSystem<'a>, ClosureRefusal> {
    let system = ModelSystem::new_over_read_identities(simulation, ctx);
    bounded(system, proof_bounds, ctx)
}

fn bounded<'a>(
    system: Result<ModelSystem<'a>, fsl_semantics::model::observation::AdmissionFailure>,
    proof_bounds: &[ProofBound],
    ctx: &EvalContext<'_>,
) -> Result<ModelSystem<'a>, ClosureRefusal> {
    let system = system
        .map_err(|failure| ClosureRefusal::Admission(Box::new(failure)))?
        .with_proof_bounds(proof_bounds, ctx.bounds(), ctx.builder())
        .map_err(|stop| {
            let refusal = match ctx.portable_stop(stop, None) {
                Ok(record) => fsl_eval::simulation::NotSimulated::Stopped(*record),
                Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                    fsl_eval::simulation::NotSimulated::KernelFailure(ExpansionFailure::from(stop))
                }
            };
            ClosureRefusal::from_not_simulated(refusal)
        })?;
    check_model_bounds(&system, BOUND_POSITIONS, ctx)
        .map_err(ClosureRefusal::from_not_simulated)?;
    Ok(system)
}
/// A finished check: a rejection or a stop, or a refusal.
pub(super) enum Halt {
    /// A rejection or a stop.
    Check(Box<TemporalCertificateCheck>),
    /// The request, not the certificate, is at fault.
    Refusal(Box<ClosureRefusal>),
    /// A kernel stop the route settles at the end: its record stops the
    /// check, a stop with no record refuses it as not simulated.
    Kernel(filament_exact::Stop),
}

impl From<filament_exact::Stop> for Halt {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Kernel(stop)
    }
}

impl From<ClosureRefusal> for Halt {
    fn from(refusal: ClosureRefusal) -> Self {
        Self::Refusal(Box::new(refusal))
    }
}

impl From<EncodingRefusal> for Halt {
    fn from(refusal: EncodingRefusal) -> Self {
        Self::Refusal(Box::new(refusal.into()))
    }
}

/// One step of a check.
pub(super) type Step<T> = Result<T, Halt>;

/// The checker's result from a finished run; a kernel stop is settled by
/// the route `exec` the run was under.
pub(super) fn finish(
    run: Step<()>,
    exec: &(impl Settle + ?Sized),
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    match run {
        Ok(()) => Ok(TemporalCertificateCheck::Accepted),
        Err(Halt::Check(result)) => Ok(*result),
        Err(Halt::Refusal(refusal)) => Err(*refusal),
        Err(Halt::Kernel(stop)) => match exec.record(stop) {
            Ok(record) => Ok(TemporalCertificateCheck::Stopped(
                crate::certificate::exact_ops::stopped_cause(record),
            )),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                Err(ClosureRefusal::from_not_simulated(
                    fsl_eval::simulation::NotSimulated::KernelFailure(ExpansionFailure::from(stop)),
                ))
            }
        },
    }
}

/// The halt of an admission `refusal`: a caller's bound, storage or
/// cancellation that stopped the admission ends the check stopped (FR-339-AC-6),
/// any other refusal is the request's fault.
#[implements("FR-339-AC-6")]
pub(super) fn admission_halt(refusal: ClosureRefusal) -> Halt {
    match refusal {
        ClosureRefusal::Admission(failure) => match *failure {
            AdmissionFailure::Stopped(stop) => Halt::Kernel(stop),
            AdmissionFailure::Recorded(record) => {
                Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
                    crate::certificate::exact_ops::stopped_cause(Box::new(record)),
                )))
            }
            other @ (AdmissionFailure::Refused(_)
            | AdmissionFailure::Incomplete(_)
            | AdmissionFailure::Fault(_)) => {
                Halt::Refusal(Box::new(ClosureRefusal::Admission(Box::new(other))))
            }
        },
        other => Halt::Refusal(Box::new(other)),
    }
}

/// The stop at `limit`, set to `value`.
pub(super) fn stopped(limit: ModelCheckLimit, value: u64) -> Halt {
    Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
        IncompleteCause::Stopped {
            stop: Box::new(limit.stop_record(value, None)),
        },
    )))
}

/// Preserve a semantic incomplete result as a product result, not a budget
/// stop or checker refusal (FR-090-AC-27).
#[implements("FR-090-AC-27")]
pub(super) fn family_incomplete(
    cause: fsl_foundation::semantic_incomplete::SemanticIncomplete,
) -> Halt {
    Halt::Check(Box::new(TemporalCertificateCheck::FamilyIncomplete(
        Box::new(cause),
    )))
}

/// The stop `record` an execution context observed: the check ends stopped,
/// never with a verdict.
pub(super) fn stopped_record(record: Box<StopRecord>) -> Halt {
    Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
        crate::certificate::exact_ops::stopped_cause(record),
    )))
}

impl From<Box<StopRecord>> for Halt {
    fn from(record: Box<StopRecord>) -> Self {
        stopped_record(record)
    }
}

/// Stop when the route is cancelled or past its deadline.
pub(super) fn poll(exec: &EvalContext<'_>) -> Step<()> {
    exec.poll()?;
    Ok(())
}

/// The halt of an expansion or predicate stop: a named budget stops the
/// check naming the budget's value, any other stop stops it with no named
/// limit, and a broken invariant is `checker`'s fault.
pub(super) fn expansion_halt(stop: &ExpansionFailure, budgets: Budgets, checker: Checker) -> Halt {
    if stop.allocation_requested().is_some() {
        return Halt::Refusal(Box::new(ClosureRefusal::from_not_simulated(
            fsl_eval::simulation::NotSimulated::native_construction(stop.clone()),
        )));
    }
    if let Some(record) = stop.stop_record() {
        return Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
            IncompleteCause::Stopped {
                stop: Box::new(record.clone()),
            },
        )));
    }
    match stop.limit() {
        Some(ExpansionLimit::MaxCandidates) => {
            stopped(ModelCheckLimit::MaxCandidates, budgets.max_candidates)
        }
        // A value or storage limit with no kernel stop beside it names no
        // budget of this check.
        Some(ExpansionLimit::ValueLimit(_) | ExpansionLimit::Storage(_)) => Halt::Check(Box::new(
            TemporalCertificateCheck::Stopped(IncompleteCause::ResourceExhausted),
        )),
        None if stop.is_internal_failure() => {
            Halt::Refusal(Box::new(checker.fault("model-expansion-invariant")))
        }
        None => Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
            IncompleteCause::ResourceExhausted,
        ))),
    }
}

/// `value` as a `u64`, saturating.
pub(super) fn widen(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}
