// SPDX-License-Identifier: AGPL-3.0-or-later
//! The plumbing the model-state certificate checkers share: FR-338's
//! [`check_closure`](super::closure::check_closure), FR-169's
//! [`check_state_graph`](super::state_graph::check_state_graph) and FR-149's
//! [`check_simulation_certificate`](super::simulation::check_simulation_certificate)
//! (which shares the bound pre-check and the fault vocabulary). Each
//! re-admits the subject the same way, stops at the same budgets with the
//! same causes and polls cancellation the same way, so the checkers cannot
//! drift from each other.

use filament_exact::Cancel;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::simulation::model::{check_model_bounds, ModelSimulationRequest, ModelSystem};
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop, BOUND_POSITIONS};
use fsl_foundation::bound::ProofBound;
use fsl_foundation::diagnostic::EncodingRefusal;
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
    /// The evaluation meter's configured counters.
    pub(super) meter: filament_exact::ScalarLimits,
    /// The expansion's candidate bound.
    pub(super) max_candidates: u64,
}

impl Budgets {
    /// The budgets of `simulation`.
    pub(super) fn of(simulation: &ModelSimulationRequest<'_>) -> Self {
        Self {
            meter: simulation.limits.meter,
            max_candidates: simulation.limits.expansion.max_candidates,
        }
    }
}

/// FR-120's admission of `simulation`'s `ModelSystem`, with EN-1's
/// requires-bound pre-check.
#[implements("FR-281-AC-22")]
pub(super) fn admit<'a>(
    simulation: ModelSimulationRequest<'a>,
    proof_bounds: &[ProofBound],
) -> Result<ModelSystem<'a>, ClosureRefusal> {
    bounded(ModelSystem::new(simulation).map(|system| system.with_proof_bounds(proof_bounds)))
}

/// [`admit`] for the derived deadlock-freedom item, which reads the
/// identities its subject's universes cover alone (FR-124-AC-12).
pub(super) fn admit_read_identities<'a>(
    simulation: ModelSimulationRequest<'a>,
    proof_bounds: &[ProofBound],
) -> Result<ModelSystem<'a>, ClosureRefusal> {
    bounded(
        ModelSystem::new_over_read_identities(simulation)
            .map(|system| system.with_proof_bounds(proof_bounds)),
    )
}

fn bounded(
    system: Result<ModelSystem<'_>, fsl_semantics::model::observation::AdmissionFailure>,
) -> Result<ModelSystem<'_>, ClosureRefusal> {
    let system = system.map_err(|failure| ClosureRefusal::Admission(Box::new(failure)))?;
    check_model_bounds(&system, BOUND_POSITIONS).map_err(ClosureRefusal::from_not_simulated)?;
    Ok(system)
}
/// A finished check: a rejection or a stop, or a refusal.
pub(super) enum Halt {
    /// A rejection or a stop.
    Check(Box<TemporalCertificateCheck>),
    /// The request, not the certificate, is at fault.
    Refusal(Box<ClosureRefusal>),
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

/// The checker's result from a finished run.
pub(super) fn finish(run: Step<()>) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    match run {
        Ok(()) => Ok(TemporalCertificateCheck::Accepted),
        Err(Halt::Check(result)) => Ok(*result),
        Err(Halt::Refusal(refusal)) => Err(*refusal),
    }
}

/// The stop at `limit`, set to `value`.
pub(super) fn stopped(limit: ModelCheckLimit, value: u64) -> Halt {
    Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
        IncompleteCause::LimitReached {
            limit,
            value,
            required: None,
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

/// Stop `Cancelled` when `cancel` is cancelled.
pub(super) fn poll(cancel: &Cancel) -> Step<()> {
    if cancel.poll() {
        if let Some(source) = cancel.cause() {
            return Err(Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
                IncompleteCause::Cancelled { source },
            ))));
        }
    }
    Ok(())
}

/// The halt of an expansion or predicate stop: a named budget stops the
/// check naming the budget's value, any other stop stops it with no named
/// limit, and a broken invariant is `checker`'s fault.
pub(super) fn expansion_halt(stop: &ExpansionStop, budgets: Budgets, checker: Checker) -> Halt {
    if stop.allocation_requested.is_some() {
        return Halt::Refusal(Box::new(ClosureRefusal::from_not_simulated(
            fsl_eval::simulation::NotSimulated::native_construction(*stop),
        )));
    }
    match stop.limit {
        Some(ExpansionLimit::EvaluationMeter(counter)) => stopped(
            ModelCheckLimit::EvaluationMeter { counter },
            fsl_replay_base::model_check::limits::meter_bound(&budgets.meter, counter),
        ),
        Some(ExpansionLimit::MaxCandidates) => {
            stopped(ModelCheckLimit::MaxCandidates, budgets.max_candidates)
        }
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
