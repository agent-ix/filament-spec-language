// SPDX-License-Identifier: AGPL-3.0-or-later
//! Route-neutral checked data used by native state-graph execution.

use crate::certificate::subject::vocabulary::{CheckedSubject, SubjectBinding, SubjectPackage};
use crate::model_check::graph_settle::vocabulary::StateGraphMethod;
use filament_checked::model::state_graph::CheckedStateGraphClaim;
use fsl_eval::simulation::model::{ModelCheckInput, ModelSimulationRequest};

/// Original borrowed graph execution data. The native owner rebuilds its model
/// input; no prepared system or supplied verdict is accepted.
#[derive(Clone, Copy)]
pub struct GraphRunRequest<'r, 'p> {
    /// Original graph method and ceilings.
    pub method: &'r StateGraphMethod,
    /// Original per-initial witness count recorded by the item.
    pub witness_samples: u64,
    /// Original checked package and retained strict source read.
    pub package: SubjectPackage<'p>,
    /// Original ordered snapshots and universes, borrowed without copying.
    pub binding: &'r SubjectBinding<'p>,
    /// Original subject limits.
    pub limits: fsl_eval::simulation::model::SubjectRunLimits,
    /// Original proof qualification.
    pub proof_bounds: &'r [fsl_foundation::bound::ProofBound],
    /// Original cumulative ledger and identity ceiling.
    pub reference_budget: Option<&'r fsl_eval::simulation::model::ReferenceBudget>,
    /// Original checked claim.
    pub claim: &'r CheckedStateGraphClaim,
}

impl<'r, 'p> GraphRunRequest<'r, 'p> {
    /// Rebuild the original simulation request from checked subject data.
    pub fn simulation(&self) -> ModelSimulationRequest<'p> {
        let mut input = match self.package {
            SubjectPackage::Source { package, read } => {
                let mut input = ModelCheckInput::source(package);
                input.source_read = read;
                input
            }
            SubjectPackage::Package(input) => input.input(),
        };
        if let Some((ledger, identity)) = self.reference_budget {
            input = input.with_reference_budget(std::sync::Arc::clone(ledger), *identity);
        }
        ModelSimulationRequest {
            input,
            packages: self.binding.packages,
            snapshots: self.binding.snapshots,
            initial: self.binding.initial.clone(),
            universes: self.binding.universes.clone(),
            limits: self.limits,
        }
    }

    /// Rebuild the same checked subject for independent replay; the proof
    /// bounds are copied under the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop copying a proof bound.
    pub fn replay_subject(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<CheckedSubject<'p>, filament_exact::Stop> {
        let mut proof_bounds = Vec::with_capacity(self.proof_bounds.len());
        for bound in self.proof_bounds {
            proof_bounds.push(bound.checked_copy(bounds, storage)?);
        }
        Ok(CheckedSubject {
            package: self.package,
            binding: SubjectBinding {
                packages: self.binding.packages,
                snapshots: self.binding.snapshots,
                initial: self.binding.initial.clone(),
                universes: self.binding.universes.clone(),
                universe_selectors: Vec::new(),
            },
            limits: self.limits,
            proof_bounds,
            reference_budget: self.reference_budget.cloned(),
            expansions: Default::default(),
        })
    }
}
