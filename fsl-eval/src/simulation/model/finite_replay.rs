// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite protocol replay admits borrowed bindings on the analyzer item's meter.

use super::plan_ledger::PlanLedger;
use super::{
    fault, InitialSet, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
    ProbabilityAdmissionFailure, SubjectRunLimits,
};
use super::{refused, Code};
use crate::automaton::PolicyStateError;
use filament_checked::key::DeclarationKey;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{AdmissionFailure, DocumentProvision, DocumentRef};
use fsl_semantics::model::state::StatePopulation;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

pub(super) type SetupBudget<'a> = fsl_eval_kernel::policy_budget::Budget<'a, PolicyStateError>;

impl PlanLedger {
    /// Fund finite replay work and retained bytes before the operation.
    /// The meter is released before returning to the producer.
    ///
    /// # Errors
    /// Propagates the original cancellation or accounting stop.
    #[implements("FR-941-AC-15", "FR-941-AC-16", "FR-255-AC-70")]
    pub fn finite_replay_charge(&self, work: usize, bytes: usize) -> Result<(), PolicyStateError> {
        let mut meter = self.meter();
        let budget = SetupBudget::new(&mut meter);
        budget.work(work)?;
        if bytes != 0 {
            budget.reserve(bytes)?;
        }
        Ok(())
    }
}

impl ModelSystem<'_> {
    /// Route-local stop, recorded before the simulation lowers a kernel
    /// denial to an expansion counter or a protocol finding.
    #[implements("FR-941-AC-16")]
    pub fn finite_replay_stop(&self) -> Option<&filament_exact::Incomplete> {
        self.replay_denial.as_ref()?.get()
    }

    /// Ordinary simulation may record an undecided observation. A finite
    /// replay cannot run the next expression after an item denial.
    #[implements("FR-941-AC-16")]
    pub(crate) fn check_replay_evaluation(
        &self,
        outcome: &filament_eval::FamilyOutcome<filament_exact::Value>,
    ) -> Result<(), crate::simulation::ExpansionStop> {
        let Some(first) = &self.replay_denial else {
            return Ok(());
        };
        if let filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Incomplete(stop)) =
            outcome
        {
            let original = first.get_or_init(|| {
                #[cfg(feature = "test-support")]
                super::finite_replay_probe::visit(
                    self,
                    super::finite_replay_probe::ReplayWorkEvent::Denied,
                );
                stop.clone()
            });
            return Err(super::walk::exhausted(
                crate::simulation::ExpansionLimit::EvaluationMeter(original.limit_kind),
            ));
        }
        Ok(())
    }

    /// An undecided guard, contract or invariant may carry an original
    /// scalar denial even when the expansion itself completed.
    #[implements("FR-941-AC-16")]
    pub fn finite_replay_denial(
        findings: &[super::ModelFinding],
    ) -> Option<filament_exact::Incomplete> {
        findings.iter().find_map(|finding| {
            let evaluation = match finding {
                super::ModelFinding::InvariantUndetermined { evaluation, .. } => {
                    evaluation.as_ref()
                }
                _ => finding.refused_evaluation()?,
            };
            match evaluation {
                super::ClauseOutcome::Incomplete(stop) => Some(stop.clone()),
                _ => None,
            }
        })
    }

    /// Check the supplied binding on the item ledger, including comparisons
    /// of keys with long common prefixes.
    ///
    /// # Errors
    /// Retains instancing failures and original scalar stops.
    #[implements("FR-941-AC-16", "FR-255-AC-69")]
    pub fn finite_replay_contains(
        &self,
        over: &filament_exact::ValueType,
        binding: &crate::model_subject::ModelInstance,
        ledger: &PlanLedger,
    ) -> Result<bool, PolicyStateError> {
        let mut meter = ledger.meter();
        let instances = self.instances_with_meter(over, &mut meter)?;
        if !self.has_initial_state() {
            return Ok(false);
        }
        let budget = SetupBudget::new(&mut meter);
        for candidate in instances {
            if budget
                .compare_declarations(&candidate.population, &binding.population)?
                .is_eq()
                && budget
                    .compare_bytes(candidate.key.as_bytes(), binding.key.as_bytes())?
                    .is_eq()
            {
                #[cfg(feature = "test-support")]
                {
                    use super::finite_replay_probe::{record, ReplayWorkEvent};
                    record(ReplayWorkEvent::SettledResultUnits(
                        meter.consumed(filament_exact::LimitKind::ResultUnits),
                    ));
                }
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// A model admission failure or the original caller's scalar stop.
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
            if filament_exact::ObjectId::new(key.as_str()).is_err() {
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
    /// Admit the original bindings without an uncharged request clone.
    /// Shared evaluations and independent protocol expressions draw on the
    /// same work scope. The item meter already carries its cancellation.
    ///
    /// # Errors
    /// The first structural failure, accounting denial or cancellation.
    #[implements("FR-255-AC-70")]
    pub fn for_finite_replay(
        input: ModelCheckInput<'a>,
        packages: &'a ModelPackageInput,
        snapshots: &'a DocumentProvision,
        initial: &[DocumentRef],
        universes: &[PopulationUniverse],
        mut limits: SubjectRunLimits,
        ledger: &PlanLedger,
    ) -> Result<Self, FiniteReplayAdmissionError> {
        let work = ledger
            .replay_work
            .clone()
            .ok_or(PolicyStateError::Invalid)?;
        let cancel = {
            let mut meter = ledger.meter();
            admit_copy(&SetupBudget::new(&mut meter), universes, initial)?;
            meter.cancel().cloned().ok_or(PolicyStateError::Invalid)?
        };
        limits.meter = ledger.limits();
        let selections = input.model_inputs();
        let request = ModelSimulationRequest {
            input,
            packages,
            snapshots,
            initial: initial.to_vec(),
            universes: universes.to_vec(),
            limits,
        };
        let system = Self::over_scoped(
            request,
            selections,
            Some(&cancel),
            None,
            Some(work),
            InitialSet::Snapshots,
            Some(ledger),
        )?;
        // Release the setup loan before evaluation borrows the same meter.
        let rewards = system.check_rewards_metered(None);
        if let Some(cause) = cancel.cause() {
            return Err(PolicyStateError::Cancelled(cause).into());
        }
        rewards.map_err(|failure| match failure {
            ProbabilityAdmissionFailure::Admission(original) => original.into(),
            ProbabilityAdmissionFailure::Evaluation(stop) => {
                FiniteReplayAdmissionError::Setup(PolicyStateError::Accounting(stop))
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

    /// Copy the admitted inputs for the protocol subject on this item's meter.
    ///
    /// # Errors
    /// The original accounting stop or cancellation before the copy.
    #[implements("FR-255-AC-70")]
    pub fn finite_replay_simulation(&self) -> Result<ModelSimulationRequest<'a>, PolicyStateError> {
        let request = &self.worker_request;
        admit_copy(
            &SetupBudget::new(&mut self.evaluation_meter()),
            &request.universes,
            &request.initial,
        )?;
        Ok(request.clone())
    }
}
