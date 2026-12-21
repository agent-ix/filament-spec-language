// SPDX-License-Identifier: AGPL-3.0-or-later
//! The single caller-owned handle of one consuming-use emission.

use filament_contract_model::{CheckedNativeTraversalBudget, CheckedTraversalBudget};
use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass};
use fsl_semantics::check::{SourceUseBudget, SourceUseLocus, SourceUseRefusal};
use ix_trace_rs::implements;
use std::sync::{Arc, Mutex};

use super::{EmitLimits, EmitRefusal};

/// The caller-owned use-location handle retained by the package writer.
///
/// The caller's value bounds, cancellation and live storage owner can be
/// borrowed without taking the retained state lock.
pub struct UseEmissionBudget {
    state: Arc<Mutex<fsl_package_base::UseEmissionBudgetState>>,
    bounds: Bounds,
    storage: StorageBudget,
    use_location_storage: u64,
}

impl UseEmissionBudget {
    #[implements("FR-531-AC-68")]
    /// Create the caller's original handle and share its cancellation identity.
    pub fn new(limits: EmitLimits, cancel: &Cancel) -> Self {
        let graph_limits = filament_contract_model::CheckedPackageReadLimits::bounded();
        let graph_bytes = usize::try_from(graph_limits.bytes).unwrap_or(usize::MAX);
        let values = fsl_package_base::V2ReadLimits::bounded(0)
            .with_artifact_bytes(graph_bytes)
            .value_limits();
        let bounds = Bounds::new(values, cancel.clone());
        let storage = StorageBudget::new(StorageClass::Workspace, limits.use_location_storage);
        Self::for_execution(limits, &bounds, &storage)
    }

    /// Retain the live caller's execution through source checking and emission.
    pub fn for_execution(limits: EmitLimits, bounds: &Bounds, storage: &StorageBudget) -> Self {
        Self::from_shared(Arc::new(Mutex::new(
            fsl_package_base::UseEmissionBudgetState {
                bounds: bounds.clone(),
                storage: storage.clone(),
                use_location_storage: limits.use_location_storage,
                prepared_graph: None,
                retention_grant: None,
            },
        )))
    }
}

impl UseEmissionBudget {
    pub(crate) fn from_shared(
        state: Arc<Mutex<fsl_package_base::UseEmissionBudgetState>>,
    ) -> Self {
        let held = state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let budget = Self::from_held(Arc::clone(&state), &held);
        drop(held);
        budget
    }

    /// A handle over `state` for a caller that already holds its lock as
    /// `held`: the handles are read from `held`, so the lock is never taken
    /// a second time on this thread.
    pub(crate) fn from_held(
        state: Arc<Mutex<fsl_package_base::UseEmissionBudgetState>>,
        held: &fsl_package_base::UseEmissionBudgetState,
    ) -> Self {
        Self {
            bounds: held.bounds.clone(),
            storage: held.storage.clone(),
            use_location_storage: held.use_location_storage,
            state,
        }
    }

    pub(crate) fn shared_state(
        &self,
    ) -> Arc<Mutex<fsl_package_base::UseEmissionBudgetState>> {
        Arc::clone(&self.state)
    }

    /// The original source operation for an ownership check at link.
    #[doc(hidden)]
    pub fn owner_identity(&self) -> fsl_package_base::SourceUseOwnerIdentity {
        fsl_package_base::SourceUseOwnerIdentity::of(&self.state)
    }

    fn with_state<R>(
        &self,
        f: impl FnOnce(&fsl_package_base::UseEmissionBudgetState) -> R,
    ) -> R {
        let state = self.state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        f(&state)
    }

    fn with_state_mut<R>(
        &mut self,
        f: impl FnOnce(&mut fsl_package_base::UseEmissionBudgetState) -> R,
    ) -> R {
        let mut state = self.state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        f(&mut state)
    }
}

impl UseEmissionBudget {
    pub(crate) fn cancel(&self) -> Cancel {
        self.bounds.cancel().clone()
    }

    pub(crate) fn matches_context(&self, limits: EmitLimits, cancel: &Cancel) -> bool {
        self.bounds.cancel() == cancel
            && self.use_location_storage == limits.use_location_storage
    }
    /// Preserve a prepared capture's original denial in the emitter envelope.
    pub fn source_refusal(error: SourceUseRefusal<EmitRefusal>) -> EmitRefusal {
        source_use_refusal(error)
    }

    /// Check original forms and admit their sparse authored interval captures.
    /// The returned graph and this owner must be linked together for emission.
    ///
    /// # Errors
    /// Preserves the original semantic refusal or the caller's stop.
    #[implements("FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
    pub fn check_source(
        &mut self,
        declarations: fsl_semantics::check::PackageDeclarations,
        mode: filament_semantic_value::checking::CheckMode,
        limits: filament_semantic_value::checking::CheckingLimits,
        evaluator: &dyn fsl_semantics::model::reward::RewardEvaluator,
        continue_protocols: bool,
    ) -> Result<
        fsl_semantics::check::SourceCheckedGraph,
        fsl_semantics::check::SourcePreparedCheckRefusal<EmitRefusal>,
    > {
        let mut checked = None;
        self.prepare_source(fsl_semantics::check::SourcePreparation::new(
            declarations,
            mode,
            limits,
            evaluator,
            &self.cancel(),
            continue_protocols,
            &mut checked,
        ))?;
        checked.ok_or(fsl_semantics::check::SourcePreparedCheckRefusal::Source(
            SourceUseRefusal::Budget(EmitRefusal::SourceUseOwnerRequired),
        ))
    }

    /// Check source under the caller's live route bounds and storage.
    pub fn check_source_with_execution(
        &mut self,
        declarations: fsl_semantics::check::PackageDeclarations,
        mode: filament_semantic_value::checking::CheckMode,
        limits: filament_semantic_value::checking::CheckingLimits,
        evaluator: &dyn fsl_semantics::model::reward::RewardEvaluator,
        bounds: &Bounds,
        storage: &StorageBudget,
        continue_protocols: bool,
    ) -> Result<
        fsl_semantics::check::SourceCheckedGraph,
        fsl_semantics::check::ContextSourcePreparedCheckRefusal<EmitRefusal>,
    > {
        let mut checked = None;
        self.prepare_source_in_context(fsl_semantics::check::SourcePreparation::new_with_execution(
            declarations,
            mode,
            limits,
            evaluator,
            bounds,
            storage,
            continue_protocols,
            &mut checked,
        ))?;
        checked.ok_or(fsl_semantics::check::ContextSourcePreparedCheckRefusal::Source(
            SourceUseRefusal::Budget(EmitRefusal::SourceUseOwnerRequired),
        ))
    }

    /// Admit source captures under the route resources in the preparation.
    pub fn prepare_source_in_context(
        &mut self,
        request: fsl_semantics::check::SourcePreparation<'_>,
    ) -> Result<(), fsl_semantics::check::ContextSourcePreparedCheckRefusal<EmitRefusal>> {
        if self
            .with_state(|state| {
                state.prepared_graph.is_some() || state.bounds.cancel() != request.cancel()
            })
        {
            return Err(fsl_semantics::check::ContextSourcePreparedCheckRefusal::Source(
                SourceUseRefusal::Budget(EmitRefusal::SourceUseContextChanged),
            ));
        }
        let identity = request.check_in_context(self)?;
        self.with_state_mut(|state| state.prepared_graph = Some(identity));
        Ok(())
    }

    #[implements("FSpec-FR-322-AC-666")]
    pub(super) fn prepare_source(
        &mut self,
        request: fsl_semantics::check::SourcePreparation<'_>,
    ) -> Result<(), fsl_semantics::check::SourcePreparedCheckRefusal<EmitRefusal>> {
        if self
            .with_state(|state| {
                state.prepared_graph.is_some() || state.bounds.cancel() != request.cancel()
            })
        {
            return Err(fsl_semantics::check::SourcePreparedCheckRefusal::Source(
                SourceUseRefusal::Budget(EmitRefusal::SourceUseContextChanged),
            ));
        }
        let identity = request.check(self)?;
        self.with_state_mut(|state| state.prepared_graph = Some(identity));
        Ok(())
    }

    pub(crate) fn prepared_for(&self, graph: &fsl_semantics::check::SourceCheckedGraph) -> bool {
        self.with_state(|state| state.prepared_graph
            .as_ref()
            .is_some_and(|identity| identity.matches(graph)))
    }

    pub(crate) fn reserve_source_grant(&mut self) -> Result<(), EmitRefusal> {
        self.visit(1, SourceUseLocus::Root(0))
    }

    #[cfg(test)]
    pub(crate) fn retention_grant(
        &self,
    ) -> Option<Arc<Mutex<fsl_package_base::UseEmissionBudgetState>>> {
        self.with_state(|state| state.retention_grant.clone())
    }

    pub(crate) fn retain_source_captures(
        &mut self,
        graph: &fsl_semantics::check::SourceCheckedGraph,
        grant: std::sync::Arc<std::sync::Mutex<fsl_package_base::UseEmissionBudgetState>>,
    ) -> Result<(), EmitRefusal> {
        self.with_state_mut(|state| {
            if let Some(identity) = &state.prepared_graph {
                if !identity.matches(graph) {
                    return Err(fsl_package_base::EmitRefusal::SourceUseOwnerRequired);
                }
            } else {
                state.prepared_graph = Some(graph.source_use_identity());
                state.retention_grant = Some(grant);
            }
            Ok(())
        })
    }

    /// Run `read` over this emission's own bounds and storage owner, so a
    /// traversal of the base package continues the one use-location handle.
    pub(super) fn traversal<R>(
        &mut self,
        read: impl FnOnce(&mut CheckedNativeTraversalBudget<'_>) -> R,
    ) -> R {
        read(&mut CheckedNativeTraversalBudget::new(
            &self.bounds,
            &self.storage,
        ))
    }

    /// Visit retained output rows before ordinal mutation.
    #[implements("FR-531-AC-68")]
    pub(super) fn inspect_use_rows(
        &mut self,
        data: &filament_contract_model::CheckedTermDataV2,
    ) -> Result<(), EmitRefusal> {
        for index in 0..data.use_locations.as_ref().map_or(0, Vec::len) {
            self.visit(1, SourceUseLocus::OutputRow(index))?;
        }
        Ok(())
    }

    #[implements("FR-531-AC-68")]
    pub(super) fn copy_term_data(
        &mut self,
        data: &filament_contract_model::CheckedTermDataV2,
    ) -> Result<filament_contract_model::CheckedTermDataV2, EmitRefusal> {
        let use_locations = data
            .use_locations
            .as_deref()
            .map(|rows| self.copy_use_rows(rows))
            .transpose()?;
        Ok(filament_contract_model::CheckedTermDataV2 {
            equality_decisions: data.equality_decisions.clone(),
            protocol_locations: data.protocol_locations.clone(),
            dispatch_tables: data.dispatch_tables.clone(),
            probabilistic_claims: data.probabilistic_claims.clone(),
            body_locations: data.body_locations.clone(),
            clause_population_bounds: data.clause_population_bounds.clone(),
            clause_population_domains: data.clause_population_domains.clone(),
            selected_function_names: data.selected_function_names.clone(),
            use_locations,
        })
    }

    #[implements("FR-531-AC-68")]
    pub(super) fn copy_use_rows(
        &mut self,
        rows: &[filament_contract_model::CheckedUseSemanticLocation],
    ) -> Result<Vec<filament_contract_model::CheckedUseSemanticLocation>, EmitRefusal> {
        let locus = SourceUseLocus::Root(0);
        self.visit(1, locus)?;
        let mut copied = Vec::new();
        let requested = (rows.len() as u128)
            .checked_mul(
                std::mem::size_of::<filament_contract_model::CheckedUseSemanticLocation>() as u128,
            )
            .ok_or(fsl_package_base::EmitRefusal::UseLocationSizeOverflow { locus })?;
        copied.try_reserve_exact(rows.len()).map_err(|_| {
            fsl_package_base::EmitRefusal::UseLocationAllocation { requested, locus }
        })?;
        for (index, row) in rows.iter().enumerate() {
            let locus = SourceUseLocus::OutputRow(index);
            self.visit(1, locus)?;
            let mut down = Vec::new();
            let requested = (row.location.down.len() as u128)
                .checked_mul(
                    std::mem::size_of::<filament_contract_model::CheckedKeyOrdinal>() as u128,
                )
                .ok_or(fsl_package_base::EmitRefusal::UseLocationSizeOverflow { locus })?;
            down.try_reserve_exact(row.location.down.len())
                .map_err(|_| fsl_package_base::EmitRefusal::UseLocationAllocation {
                    requested,
                    locus,
                })?;
            for step in &row.location.down {
                self.visit(1, locus)?;
                down.push(step.clone());
            }
            copied.push(filament_contract_model::CheckedUseSemanticLocation {
                root: row.root.clone(),
                visit: row.visit,
                application: row.application.clone(),
                occurrence: row.occurrence.clone(),
                term_ordinal: row.term_ordinal,
                region: row.region.clone(),
                location: filament_contract_model::CheckedUseLocation {
                    up: row.location.up,
                    down,
                },
            });
        }
        self.visit(1, locus)?;
        Ok(copied)
    }
}

impl SourceUseBudget for UseEmissionBudget {
    type Error = EmitRefusal;

    /// A visit observes the caller's cancellation; its stop is carried whole.
    #[implements("FR-531-AC-68")]
    fn visit(&mut self, _amount: u128, _locus: SourceUseLocus) -> Result<(), Self::Error> {
        self.bounds.poll().map_err(EmitRefusal::from)
    }
}

impl CheckedTraversalBudget for UseEmissionBudget {
    type Error = EmitRefusal;

    fn bounds(&self) -> &Bounds {
        &self.bounds
    }

    fn storage(&self) -> &StorageBudget {
        &self.storage
    }
}

#[implements("FR-531-AC-68")]
pub(super) fn source_use_refusal(error: SourceUseRefusal<EmitRefusal>) -> EmitRefusal {
    match error {
        SourceUseRefusal::Budget(error) => error,
        SourceUseRefusal::MissingRoot => {
            fsl_package_base::EmitRefusal::UseLocationInvariant { locus: None }
        }
        SourceUseRefusal::Inconsistent(locus) => {
            fsl_package_base::EmitRefusal::UseLocationInvariant { locus: Some(locus) }
        }
        SourceUseRefusal::Allocation { requested, locus } => {
            fsl_package_base::EmitRefusal::UseLocationAllocation { requested, locus }
        }
        SourceUseRefusal::EntryAllocation {
            additional,
            source,
            locus,
        } => fsl_package_base::EmitRefusal::UseLocationEntryAllocation {
            additional,
            source,
            locus,
        },
        SourceUseRefusal::SizeOverflow(locus) => {
            fsl_package_base::EmitRefusal::UseLocationSizeOverflow { locus }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn stopped_by(refusal: EmitRefusal, cause: filament_exact::CancelCause) -> bool {
        matches!(
            refusal,
            EmitRefusal::Stopped(stop)
                if *stop == filament_exact::Stop::Cancelled { cause }
        )
    }

    #[trace("FR-531-AC-68")]
    #[test]
    fn consuming_producer_carries_the_original_cancellation_stop() {
        let cancel = Cancel::new();
        let mut budget = UseEmissionBudget::new(EmitLimits::fixture(), &cancel);
        let locus = SourceUseLocus::Edge(3);
        budget.visit(3, locus).unwrap();
        assert!(budget.matches_context(EmitLimits::fixture(), &cancel));
        cancel.cancel(filament_exact::CancelCause::Deadline);
        assert!(stopped_by(
            budget.visit(1, locus).unwrap_err(),
            filament_exact::CancelCause::Deadline
        ));
        let mut fresh = UseEmissionBudget::new(EmitLimits::fixture(), &cancel);
        assert!(stopped_by(
            fresh.visit(1, locus).unwrap_err(),
            filament_exact::CancelCause::Deadline
        ));
        assert!(!fresh.matches_context(EmitLimits::fixture(), &Cancel::new()));
    }
}
