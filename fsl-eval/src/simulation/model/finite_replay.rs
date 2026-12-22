// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite protocol replay admits borrowed bindings under the analyzer item's
//! execution context.

use super::{
    fault, InitialSet, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
    ProbabilityAdmissionFailure, SubjectRunLimits,
};
use super::{refused, Code};
use crate::automaton::PolicyStateError;
use crate::context::EvalContext;
use filament_checked::key::DeclarationKey;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{AdmissionFailure, DocumentProvision, DocumentRef};
use fsl_semantics::model::state::StatePopulation;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

pub(super) type SetupBudget<'a> = fsl_eval_kernel::policy_budget::Budget<'a, PolicyStateError>;

impl ModelSystem<'_> {
    /// Route-local stop, recorded before the simulation lowers a kernel
    /// denial to an expansion stop or a protocol finding.
    #[implements("FR-941-AC-16")]
    pub fn finite_replay_stop(&self) -> Option<&fsl_foundation::stop_record::StopRecord> {
        self.replay_denial.as_ref()?.get()
    }

    /// Ordinary simulation may record an undecided observation. A finite
    /// replay cannot run the next expression after an item denial.
    #[implements("FR-941-AC-16")]
    pub(crate) fn check_replay_evaluation(
        &self,
        outcome: &filament_eval::FamilyOutcome<filament_exact::Value>,
    ) -> Result<(), crate::simulation::ExpansionFailure> {
        let Some(first) = &self.replay_denial else {
            return Ok(());
        };
        if let filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Stopped(stop)) =
            outcome
        {
            if !matches!(stop, filament_exact::Stop::Semantic(_)) {
                let failure = crate::simulation::ExpansionFailure::from_stop(stop.clone());
                if let crate::simulation::ExpansionFailure::Stopped(record) = failure {
                    let original = first.get_or_init(|| record);
                    return Err(crate::simulation::ExpansionFailure::Stopped(
                        original.clone(),
                    ));
                }
                return Err(failure);
            }
        }
        Ok(())
    }

    /// An undecided guard, contract or invariant may carry an original
    /// scalar denial even when the expansion itself completed.
    #[implements("FR-941-AC-16")]
    pub fn finite_replay_denial(
        findings: &[super::ModelFinding],
    ) -> Option<fsl_foundation::stop_record::StopRecord> {
        findings.iter().find_map(|finding| {
            let evaluation = match finding {
                super::ModelFinding::InvariantUndetermined { evaluation, .. } => {
                    evaluation.as_ref()
                }
                _ => finding.refused_evaluation()?,
            };
            match evaluation {
                super::ClauseOutcome::KernelStopped(stop) => Some(stop.clone()),
                _ => None,
            }
        })
    }

    /// Check the supplied binding under the item's context, including
    /// comparisons of keys with long common prefixes.
    ///
    /// # Errors
    /// Retains instancing failures and original kernel stops.
    #[implements("FR-941-AC-16", "FR-255-AC-69")]
    pub fn finite_replay_contains(
        &self,
        over: &filament_exact::ValueType,
        binding: &crate::model_subject::ModelInstance,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, PolicyStateError> {
        let instances = self.instances_with_context(over, ctx)?;
        if !self.has_initial_state() {
            return Ok(false);
        }
        let budget = SetupBudget::new(ctx.bounds(), ctx.builder());
        for candidate in instances {
            if budget
                .compare_declarations(&candidate.population, &binding.population)?
                .is_eq()
                && budget
                    .compare_bytes(candidate.key.as_bytes(), binding.key.as_bytes())?
                    .is_eq()
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// A model admission failure or the original caller's kernel stop.
#[derive(Debug, thiserror::Error)]
pub enum FiniteReplayAdmissionError {
    /// The original structural or reward-sign failure.
    #[error(transparent)]
    Admission(#[from] AdmissionFailure),
    /// Setup stopped before producing a complete system.
    #[error(transparent)]
    Setup(#[from] PolicyStateError),
}

/// Pay for a complete copy before allocating even its outer vectors. The
/// worker request and each protocol subject retain separate owned copies.
#[implements("FR-255-AC-70")]
pub(super) fn admit_copy(
    budget: &SetupBudget<'_>,
    universes: &[PopulationUniverse],
    initial: &[DocumentRef],
) -> Result<(), PolicyStateError> {
    budget.work(0)?;
    for universe in universes {
        budget.work(1)?;
        budget.reserve(std::mem::size_of::<PopulationUniverse>())?;
        budget.reserve(universe.population.package.len())?;
        budget.reserve(universe.population.node.len())?;
        for key in &universe.keys {
            budget.work(1)?;
            budget.reserve(std::mem::size_of::<String>())?;
            budget.reserve(key.len())?;
        }
    }
    for reference in initial {
        budget.work(1)?;
        budget.reserve(std::mem::size_of::<DocumentRef>())?;
        budget.reserve(reference.authority.len())?;
        budget.reserve(reference.identity.len())?;
    }
    Ok(())
}

/// Check the population and key order once on every construction path.
/// Only finite replay supplies a paid visitor.
#[implements("FR-120-AC-7", "FR-255-AC-70")]
pub(super) fn admit_universes(
    supplied: Vec<PopulationUniverse>,
    populations: &[StatePopulation],
    other_populations: &[StatePopulation],
    visit: impl Fn() -> Result<(), PolicyStateError>,
) -> Result<BTreeMap<DeclarationKey, Vec<String>>, FiniteReplayAdmissionError> {
    let mut universes = BTreeMap::new();
    for universe in supplied {
        let mut selected = false;
        for population in populations {
            visit()?;
            if population.key == universe.population {
                selected = true;
                break;
            }
        }
        if !selected {
            if other_populations
                .iter()
                .any(|population| population.key == universe.population)
            {
                continue;
            }
            return Err(refused(
                Code::InvalidRuntimeInput,
                "wrong-role-mapping",
                &[("population", universe.population.node.clone())],
            )
            .into());
        }
        let mut seen = BTreeSet::new();
        for key in &universe.keys {
            visit()?;
            // A key is an object identity (FR-035): the empty key names
            // no object, so it is refused here, not where a key context
            // binds it.
            if key.is_empty() {
                return Err(refused(
                    Code::InvalidRuntimeInput,
                    "invalid-value",
                    &[
                        ("population", universe.population.node.clone()),
                        ("key", key.clone()),
                    ],
                )
                .into());
            }
            if !seen.insert(key) {
                return Err(refused(
                    Code::InvalidRuntimeInput,
                    "conflicting-identity",
                    &[
                        ("population", universe.population.node.clone()),
                        ("key", key.clone()),
                    ],
                )
                .into());
            }
        }
        if universes
            .insert(universe.population.clone(), universe.keys)
            .is_some()
        {
            return Err(refused(
                Code::InvalidRuntimeInput,
                "conflicting-identity",
                &[("population", universe.population.node)],
            )
            .into());
        }
    }
    Ok(universes)
}

impl<'a> ModelSystem<'a> {
    /// Admit the original bindings without an uncharged request clone, under
    /// the item's context: its bounds carry the cancellation and its builder
    /// owner holds the copies.
    ///
    /// # Errors
    /// The first structural failure, kernel stop or cancellation.
    #[implements("FR-255-AC-70")]
    pub fn for_finite_replay(
        input: ModelCheckInput<'a>,
        packages: &'a ModelPackageInput,
        snapshots: &'a DocumentProvision,
        initial: &[DocumentRef],
        universes: &[PopulationUniverse],
        limits: SubjectRunLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, FiniteReplayAdmissionError> {
        admit_copy(
            &SetupBudget::new(ctx.bounds(), ctx.builder()),
            universes,
            initial,
        )?;
        let selections = input.model_inputs();
        let request = ModelSimulationRequest {
            input,
            packages,
            snapshots,
            initial: initial.to_vec(),
            universes: universes.to_vec(),
            limits,
        };
        let mut system =
            Self::over_without_replay(request, selections, None, InitialSet::Snapshots, ctx)?;
        system.replay_denial = Some(std::sync::OnceLock::new());
        let rewards = system.check_rewards_stopping(ctx);
        if let Some(cause) = ctx.bounds().cancel().cause() {
            let record = fsl_foundation::stop_record::StopRecord::interruption(
                filament_exact::StopCause::from(cause),
                None,
            );
            return Err(PolicyStateError::Stopped(record).into());
        }
        rewards.map_err(|failure| match failure {
            ProbabilityAdmissionFailure::Admission(original) => original.into(),
            ProbabilityAdmissionFailure::Evaluation(stop) => {
                FiniteReplayAdmissionError::Setup(PolicyStateError::Stopped(stop))
            }
            ProbabilityAdmissionFailure::NativeConstruction(stop) => {
                match stop.allocation_record() {
                    Some(record) => AdmissionFailure::Incomplete(Box::new(record)).into(),
                    None => fault("ordinary-native-construction-fault").into(),
                }
            }
        })?;
        Ok(system)
    }

    /// Copy the admitted inputs for the protocol subject under this item's
    /// context.
    ///
    /// # Errors
    /// The original kernel stop or cancellation before the copy.
    #[implements("FR-255-AC-70")]
    pub fn finite_replay_simulation(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelSimulationRequest<'a>, PolicyStateError> {
        let request = &self.worker_request;
        admit_copy(
            &SetupBudget::new(ctx.bounds(), ctx.builder()),
            &request.universes,
            &request.initial,
        )?;
        Ok(request.clone())
    }
}
