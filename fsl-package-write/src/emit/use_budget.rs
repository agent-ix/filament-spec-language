// SPDX-License-Identifier: AGPL-3.0-or-later
//! The single caller-owned allowance of one consuming-use emission.

use filament_contract_model::{
    CheckedNodeId, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::Cancel;
use fsl_semantics::check::{SourceUseBudget, SourceUseLocus, SourceUseRefusal};
use ix_trace_rs::implements;
use std::sync::{Arc, Mutex};

use super::use_locations::UseProducerBudget;
use super::{EmitLimits, EmitRefusal};

/// The caller-owned use-location budget retained by the package writer.
pub struct UseEmissionBudget {
    state: Arc<Mutex<fsl_package_base::UseEmissionBudgetState>>,
}

impl UseEmissionBudget {
    #[implements("FR-531-AC-68")]
    /// Create the caller's original allowance and share its cancellation identity.
    pub fn new(limits: EmitLimits, cancel: &Cancel) -> Self {
        Self {
            state: Arc::new(Mutex::new(fsl_package_base::UseEmissionBudgetState {
                ledger: filament_contract_model::NativeJoinBudget::new(
                    fsl_package_base::internal::emit_limit_values(&limits).1,
                    fsl_package_base::internal::emit_limit_values(&limits).2,
                ),
                cancel: cancel.clone(),
                first_denial: None,
                prepared_graph: None,
                retention_grant: None,
            })),
        }
    }
}

impl UseEmissionBudget {
    pub(crate) fn from_shared(
        state: Arc<Mutex<fsl_package_base::UseEmissionBudgetState>>,
    ) -> Self {
        Self { state }
    }

    pub(crate) fn shared_state(
        &self,
    ) -> Arc<Mutex<fsl_package_base::UseEmissionBudgetState>> {
        Arc::clone(&self.state)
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
        self.with_state(|state| state.cancel.clone())
    }

    pub(crate) fn matches_context(&self, limits: EmitLimits, cancel: &Cancel) -> bool {
        self.with_state(|state| {
            state.cancel == *cancel
                && state.ledger.work_limit()
                    == fsl_package_base::internal::emit_limit_values(&limits).1
                && state.ledger.storage_limit()
                    == fsl_package_base::internal::emit_limit_values(&limits).2
        })
    }
    /// Preserve a prepared capture's original denial in the emitter envelope.
    pub fn source_refusal(error: SourceUseRefusal<EmitRefusal>) -> EmitRefusal {
        source_use_refusal(error)
    }
    /// Admit the original known-size metadata container and slots before allocation.
    #[implements("FR-531-AC-68")]
    pub(super) fn metadata_items(
        &mut self,
        count: usize,
        locus: SourceUseLocus,
    ) -> Result<(), EmitRefusal> {
        self.poll()?;
        let result = self.with_state_mut(|state| {
            crate::native_row::items(&mut state.ledger, native_locus(locus), count)
        });
        result.map_err(|error| self.denied(error, locus))?;
        self.poll()
    }

    /// Check original forms and admit their sparse authored interval captures.
    /// The returned graph and this owner must be linked together for emission.
    ///
    /// # Errors
    /// Preserves the original semantic refusal or unpaid capture charge.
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

    #[implements("FSpec-FR-322-AC-666")]
    pub(super) fn prepare_source(
        &mut self,
        request: fsl_semantics::check::SourcePreparation<'_>,
    ) -> Result<(), fsl_semantics::check::SourcePreparedCheckRefusal<EmitRefusal>> {
        if self
            .with_state(|state| state.prepared_graph.is_some() || state.cancel != *request.cancel())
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
        self.charge(NativeJoinChargeKind::Work, 1, SourceUseLocus::Root(0))?;
        self.metadata_items(1, SourceUseLocus::Root(0))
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

    /// Run `read` over this emission's own ledger and Cancel, so a traversal
    /// of the base package continues the one use-location allowance.
    pub(super) fn traversal<R>(
        &mut self,
        read: impl FnOnce(&mut filament_contract_model::CheckedNativeTraversalBudget<'_>) -> R,
    ) -> R {
        self.with_state_mut(|state| {
            let mut budget = filament_contract_model::CheckedNativeTraversalBudget::new(
                &mut state.ledger,
                &state.cancel,
            );
            read(&mut budget)
        })
    }

    pub(super) fn traversal_refusal(
        &mut self,
        stop: filament_contract_model::CheckedTraversalBudgetError,
        locus: SourceUseLocus,
    ) -> EmitRefusal {
        use filament_contract_model::CheckedTraversalBudgetError;
        match stop {
            CheckedTraversalBudgetError::Cancelled { cause, .. } => EmitRefusal::Cancelled { cause },
            CheckedTraversalBudgetError::Exhausted { .. }
            | CheckedTraversalBudgetError::ReadStorageExhausted { .. } => {
                match self.with_state(|state| crate::NativeRowError::from_budget(&state.ledger)) {
                    Some(error) => self.denied(error, locus),
                    None => EmitRefusal::UseLocationInvariant { locus: Some(locus) },
                }
            }
        }
    }

    #[implements("FR-531-AC-68")]

    pub(super) fn consumed(&self) -> (u64, u64) {
        let consumed = self.with_state(|state| state.ledger.consumed());
        (consumed.work, consumed.storage)
    }

    /// Prepay inspection of retained output rows before ordinal mutation.
    #[implements("FR-531-AC-68")]
    pub(super) fn inspect_use_rows(
        &mut self,
        data: &filament_contract_model::CheckedTermDataV2,
    ) -> Result<(), EmitRefusal> {
        for index in 0..data.use_locations.as_ref().map_or(0, Vec::len) {
            self.charge(
                NativeJoinChargeKind::Work,
                1,
                SourceUseLocus::OutputRow(index),
            )?;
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
        let result = self.with_state_mut(|state| {
            crate::native_row::items(&mut state.ledger, native_locus(locus), rows.len())
        });
        result.map_err(|error| self.denied(error, locus))?;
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
            self.charge(NativeJoinChargeKind::Work, 1, locus)?;
            self.node_copy(&row.root.declaration, locus)?;
            self.node_copy(&row.application, locus)?;
            self.text_copy(&row.region.source.authority, locus)?;
            self.text_copy(&row.region.source.identity, locus)?;
            let result = self.with_state_mut(|state| {
                crate::native_row::items(
                    &mut state.ledger,
                    native_locus(locus),
                    row.location.down.len(),
                )
            });
            result.map_err(|error| self.denied(error, locus))?;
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
                self.charge(NativeJoinChargeKind::Work, 1, locus)?;
                if let filament_contract_model::CheckedKeyOrdinal::BeyondSafe(text) = step {
                    self.text_copy(text, locus)?;
                }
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
        self.poll()?;
        Ok(copied)
    }

    #[implements("FR-531-AC-68")]

    fn poll(&self) -> Result<(), EmitRefusal> {
        let cancel = self.cancel();
        cancel.poll();
        match cancel.tripped() {
            Some(cause) => Err(fsl_package_base::EmitRefusal::Cancelled { cause }),
            None => Ok(()),
        }
    }

    #[implements("FR-531-AC-68")]

    fn denied(&mut self, native: crate::NativeRowError, locus: SourceUseLocus) -> EmitRefusal {
        self.with_state_mut(|state| Self::denied_state(state, native, locus))
    }

    fn denied_state(
        state: &mut fsl_package_base::UseEmissionBudgetState,
        native: crate::NativeRowError,
        locus: SourceUseLocus,
    ) -> EmitRefusal {
        let Some(denied) = native.denied() else {
            return fsl_package_base::EmitRefusal::UseLocationInvariant { locus: Some(locus) };
        };
        let Some(original_locus) = native.locus() else {
            return fsl_package_base::EmitRefusal::UseLocationInvariant { locus: Some(locus) };
        };
        if original_locus.source != NativeJoinLocusSource::AuthorityRow {
            return fsl_package_base::EmitRefusal::UseLocationInvariant { locus: Some(locus) };
        }
        let locus = *state.first_denial.get_or_insert(locus);
        let consumed = state.ledger.consumed();
        let (setting, bound, before) = match denied.kind {
            NativeJoinChargeKind::Work => (
                fsl_foundation::Setting::EmitUseLocationWorkUnits,
                state.ledger.work_limit(),
                consumed.work,
            ),
            NativeJoinChargeKind::Storage => (
                fsl_foundation::Setting::EmitUseLocationStorage,
                state.ledger.storage_limit(),
                consumed.storage,
            ),
        };
        let Some(actual) = u128::from(before).checked_add(denied.amount) else {
            return fsl_package_base::EmitRefusal::UseLocationSizeOverflow { locus };
        };
        fsl_package_base::EmitRefusal::UseLocationLimit {
            limit: fsl_foundation::diagnostic::LimitExceeded::new(setting, bound, actual),
            locus,
            native_amount: denied.amount,
            native_form: original_locus.form,
        }
    }
}

#[implements("FR-531-AC-68")]

fn native_locus(locus: SourceUseLocus) -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::AuthorityRow,
        form: match locus {
            SourceUseLocus::Root(_) => "use_locations.root",
            SourceUseLocus::Edge(_) => "use_locations.edge",
            SourceUseLocus::Record(_) => "use_locations.record",
            SourceUseLocus::SourceMap(_) => "use_locations.source_map",
            SourceUseLocus::OutputRow(_) => "use_locations.output_row",
            SourceUseLocus::ModelAlias(_) => "identities.model_aliases",
            SourceUseLocus::CanonicalNode(_) => "use_locations.canonical_node",
        },
    }
}

impl SourceUseBudget for UseEmissionBudget {
    type Error = EmitRefusal;

    #[implements("FR-531-AC-68")]

    fn charge(
        &mut self,
        kind: NativeJoinChargeKind,
        amount: u128,
        locus: SourceUseLocus,
    ) -> Result<(), Self::Error> {
        self.poll()?;
        if let Err(denied) = self.with_state_mut(|state| {
            state.ledger.accounted_charge(kind, amount, native_locus(locus))
        }) {
            let native = self.with_state(|state| {
                crate::NativeRowError::exhausted(denied, &state.ledger)
            });
            return Err(self.denied(native, locus));
        }
        self.poll()
    }
}

impl UseProducerBudget for UseEmissionBudget {
    #[implements("FR-531-AC-68")]

    fn node_copy(
        &mut self,
        node: &CheckedNodeId,
        locus: SourceUseLocus,
    ) -> Result<(), EmitRefusal> {
        self.poll()?;
        let result = self.with_state_mut(|state| {
            crate::native_row::node(&mut state.ledger, native_locus(locus), node)
        });
        result.map_err(|error| self.denied(error, locus))?;
        self.poll()
    }

    #[implements("FR-531-AC-68")]

    fn text_copy(&mut self, text: &str, locus: SourceUseLocus) -> Result<(), EmitRefusal> {
        self.poll()?;
        let result = self.with_state_mut(|state| {
            crate::native_row::text(&mut state.ledger, native_locus(locus), text)
        });
        result.map_err(|error| self.denied(error, locus))?;
        self.poll()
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

    #[trace("FR-531-AC-68")]
    #[test]
    fn consuming_producer_preserves_original_cancellation_and_cumulative_spend() {
        let cancel = Cancel::new();
        let mut budget = UseEmissionBudget::new(
            EmitLimits::fixture().with_use_location_limits(5, 5),
            &cancel,
        );
        let locus = SourceUseLocus::Edge(3);
        budget.charge(NativeJoinChargeKind::Work, 3, locus).unwrap();
        let refusal = budget
            .charge(NativeJoinChargeKind::Work, 3, locus)
            .unwrap_err();
        let (native, native_locus) = refusal.native_use_charge().unwrap();
        let fsl_package_base::EmitRefusal::UseLocationLimit {
            limit,
            locus: actual,
            ..
        } = refusal
        else {
            panic!("original typed limit");
        };
        assert_eq!(actual, locus);
        assert_eq!(limit.configured_bound(), 5);
        assert_eq!(limit.actual(), 6);
        assert_eq!(native.amount, 3);
        assert_eq!(native_locus, super::native_locus(locus));
        assert_eq!(budget.consumed(), (3, 0));
        let repeated = budget
            .charge(NativeJoinChargeKind::Storage, 1, SourceUseLocus::Root(9))
            .unwrap_err();
        assert_eq!(repeated.native_use_charge(), Some((native, native_locus)));
        assert!(
            matches!(&repeated, fsl_package_base::EmitRefusal::UseLocationLimit { locus: actual, .. } if *actual == locus)
        );
        let repeated_limit = repeated.limit().unwrap();
        assert_eq!(repeated_limit.setting(), limit.setting());
        assert_eq!(repeated_limit.configured_bound(), limit.configured_bound());
        assert_eq!(repeated_limit.actual(), limit.actual());
        assert_eq!(budget.consumed(), (3, 0));
        cancel.cancel(filament_exact::CancelCause::Deadline);
        assert!(matches!(
            budget.charge(NativeJoinChargeKind::Storage, 1, locus),
            Err(fsl_package_base::EmitRefusal::Cancelled {
                cause: filament_exact::CancelCause::Deadline
            })
        ));
        assert_eq!(budget.consumed(), (3, 0));
        let mut fresh = UseEmissionBudget::new(EmitLimits::fixture(), &cancel);
        assert!(matches!(
            fresh.charge(NativeJoinChargeKind::Work, 1, locus),
            Err(fsl_package_base::EmitRefusal::Cancelled {
                cause: filament_exact::CancelCause::Deadline
            })
        ));
        assert_eq!(fresh.consumed(), (0, 0));
    }
}
