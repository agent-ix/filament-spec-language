// SPDX-License-Identifier: AGPL-3.0-or-later
//! The scoped, one-shot admitted analyze execution boundary (FR-620).

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use fsl_foundation::{BackendId, RequestIndex};
use fsl_route::{BackendDescriptor, Registry};
use serde_json::Value;

use super::SettledRun;

/// A contextual composition's original admission or settlement refusal.
#[derive(Debug, thiserror::Error)]
pub enum CompositionSettlementRefusal {
    /// The selected index is absent or is not a composition operation item.
    #[error("the selected request is not an admitted composition")]
    Selection,
    /// Contextual work has no authentic original native accounting handle.
    #[error("the admitted operation has no native accounting authority")]
    BudgetUnavailable,
    /// A poisoned accounting owner cannot admit more work.
    #[error("the original native accounting owner is poisoned")]
    BudgetPoisoned,
    /// The checked source declaration refused.
    #[error(transparent)]
    Declaration(#[from] fsl_replay::planner::DeclarationRefusal),
    /// The checked package declaration refused.
    #[error(transparent)]
    AdmittedDeclaration(#[from] fsl_replay::planner::AdmittedDeclarationRefusal),
    /// The full settlement request refused under the original bound declaration.
    #[error(transparent)]
    Request(#[from] fsl_replay::planner::RequestRefusal),
    /// The admitted planner request refused settlement.
    #[error(transparent)]
    Settle(#[from] fsl_replay::planner::SettleRefusal),
    /// Original native denial with its cumulative stage diagnostic retained.
    #[error("{refusal}")]
    NativeLimit {
        /// The unchanged declaration or request refusal.
        refusal: Box<Self>,
        /// Configured bound and attempted total from the original locked ledger.
        limit: fsl_foundation::diagnostic::LimitExceeded,
    },
}

impl CompositionSettlementRefusal {
    #[implements("FSpec-FR-492-AC-19")]
    fn with_original_budget(self, budget: &filament_contract_model::NativeJoinBudget) -> Self {
        use filament_contract_model::NativeJoinChargeKind;
        use fsl_replay::planner::{
            AdmittedDeclarationRefusal, PackageCompositionRefusal, RequestRefusal,
        };
        let denied = match &self {
            Self::Request(RequestRefusal::Native { denied, .. })
            | Self::AdmittedDeclaration(AdmittedDeclarationRefusal::Composition(
                PackageCompositionRefusal::Native { denied, .. },
            )) => *denied,
            _ => return self,
        };
        let (setting, bound, consumed) = match denied.kind {
            NativeJoinChargeKind::Work => (
                fsl_foundation::Setting::I2WorkUnits,
                budget.work_limit(),
                budget.consumed().work,
            ),
            NativeJoinChargeKind::Storage => (
                fsl_foundation::Setting::I2NativeJoinStorage,
                budget.storage_limit(),
                budget.consumed().storage,
            ),
        };
        Self::NativeLimit {
            refusal: Box::new(self),
            limit: fsl_foundation::diagnostic::LimitExceeded::new(
                setting,
                bound,
                u128::from(consumed).saturating_add(denied.amount),
            ),
        }
    }

    /// The original native limit diagnostic, when native admission refused.
    #[implements("FSpec-FR-492-AC-19")]
    pub fn native_limit(&self) -> Option<&fsl_foundation::diagnostic::LimitExceeded> {
        match self {
            Self::NativeLimit { limit, .. } => Some(limit),
            _ => None,
        }
    }
}

#[cfg(test)]
mod native_limit_tests {
    use super::CompositionSettlementRefusal;
    use filament_contract_model::{
        NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
    };
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-492-AC-19")]
    fn composition_native_denial_retains_original_spent_work_and_storage() {
        for (kind, setting) in [
            (
                NativeJoinChargeKind::Work,
                fsl_foundation::Setting::I2WorkUnits,
            ),
            (
                NativeJoinChargeKind::Storage,
                fsl_foundation::Setting::I2NativeJoinStorage,
            ),
        ] {
            let mut original = NativeJoinBudget::new(10, 10);
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "original_composition",
            };
            original.accounted_charge(kind, 7, locus).unwrap();
            let denied = original
                .accounted_charge(kind, 4, locus)
                .expect_err("original spent allowance refuses");
            let request = CompositionSettlementRefusal::Request(
                fsl_replay::planner::RequestRefusal::Native {
                    denied,
                    locus: original.first_unpaid_locus(),
                    configured_bound: 10,
                },
            );
            let declaration = CompositionSettlementRefusal::AdmittedDeclaration(
                fsl_replay::planner::AdmittedDeclarationRefusal::Composition(
                    fsl_replay::planner::PackageCompositionRefusal::Native {
                        denied,
                        locus: original.first_unpaid_locus(),
                        configured_bound: 10,
                    },
                ),
            );
            for refusal in [request, declaration] {
                let preserved = refusal.with_original_budget(&original);
                let limit = preserved
                    .native_limit()
                    .expect("actual native denial retains stage diagnostic");
                assert_eq!(limit.setting(), setting);
                assert_eq!(limit.configured_bound(), 10);
                assert_eq!(limit.actual(), 11);
                assert!(matches!(
                    preserved,
                    CompositionSettlementRefusal::NativeLimit { .. }
                ));
            }
            assert!(matches!(
                CompositionSettlementRefusal::BudgetUnavailable.with_original_budget(&original),
                CompositionSettlementRefusal::BudgetUnavailable,
            ));
            assert_eq!(original.first_unpaid(), Some(denied));
        }
    }
}

/// The original admitted registry and the request items selected for execution.
pub struct AnalyzeSelection<'a> {
    registry: &'a Registry,
    emission: Option<&'a fsl_package::Emission>,
    selected: Vec<(RequestIndex, BackendId)>,
    requests: Vec<Value>,
    claim_names: Vec<String>,
    routes: BTreeMap<RequestIndex, super::super::ItemRoute>,
    required: BTreeMap<RequestIndex, bool>,
}

impl<'a> AnalyzeSelection<'a> {
    /// The same registry that resolved the operation's items.
    #[implements("FR-620-AC-19")]
    pub fn registry(&self) -> &'a Registry {
        self.registry
    }

    /// The original source emission admitted by native preparation, when available.
    #[implements("FR-620-AC-19")]
    pub fn source_emission(&self) -> Option<&fsl_package::Emission> {
        self.emission
    }

    /// The selected descriptors, in negotiated item order, preserving origins.
    #[implements("FR-620-AC-19")]
    pub fn providers(&self) -> impl Iterator<Item = &BackendDescriptor> {
        self.selected.iter().filter_map(|(_, id)| {
            self.registry
                .descriptors()
                .find(|descriptor| descriptor.id() == id)
        })
    }

    /// Selected providers paired with their original request indices, in item order.
    #[implements("FR-620-AC-19")]
    pub fn indexed_providers(&self) -> impl Iterator<Item = (RequestIndex, &BackendDescriptor)> {
        self.selected.iter().filter_map(|(index, id)| {
            self.registry
                .descriptors()
                .find(|descriptor| descriptor.id() == id)
                .map(|descriptor| (*index, descriptor))
        })
    }

    /// The owner's effective FR-331 request items in request-index order.
    #[implements("FR-620-AC-19")]
    pub fn requests(&self) -> &[Value] {
        &self.requests
    }

    /// The actual negotiated route of one requested item.
    #[implements("FR-620-AC-19")]
    pub fn route(&self, index: RequestIndex) -> Option<super::super::ItemRoute> {
        self.routes.get(&index).copied()
    }

    /// The required status retained from the actual resolver, including derived items.
    #[implements("FR-620-AC-19")]
    pub fn required(&self, index: RequestIndex) -> Option<bool> {
        self.required.get(&index).copied()
    }

    /// The resolved names paired with the effective request items.
    #[implements("FR-620-AC-19")]
    pub fn claim_names(&self) -> &[String] {
        &self.claim_names
    }
}

/// An admitted operation with its original one-shot execution continuation.
///
/// The continuation retains the original native owners and spent allowances.
/// A caller's callback can return any type, including its own operational error.
pub struct AdmittedAnalyze<'a, E> {
    selection: AnalyzeSelection<'a>,
    reference_budget: Option<fsl_eval::simulation::model::ReferenceBudget>,
    source_owner: Option<&'a fsl_package::CheckedPackage>,
    admitted_owner: Option<&'a fsl_package::BarePackage<'a>>,
    certification: fsl_replay::CertificationPolicy,
    execute: Box<dyn FnOnce() -> Result<SettledRun, E> + 'a>,
}

impl<'a, E> AdmittedAnalyze<'a, E> {
    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    fn composition_node(
        &self,
        request_index: u64,
    ) -> Result<filament_exact::NodeKey, CompositionSettlementRefusal> {
        let mut requests = self
            .selection
            .requests
            .iter()
            .filter(|request| request["request_index"].as_u64() == Some(request_index));
        let request = requests
            .next()
            .ok_or(CompositionSettlementRefusal::Selection)?;
        if requests.next().is_some() || request["kind"] != "composition" {
            return Err(CompositionSettlementRefusal::Selection);
        }
        let premise = fsl_replay::planner::read_premise_item(request)
            .map_err(|_| CompositionSettlementRefusal::Selection)?;
        Ok(premise.key.claim.node().clone())
    }

    /// Settle a selected composition against its original checked source owner.
    ///
    /// # Errors
    /// Preserves declaration, cumulative native-accounting, full-pair admission
    /// and planner settlement refusals. It never replenishes the original ledger.
    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    pub fn settle_composition_bound(
        &self,
        request_index: u64,
        package: &fsl_package::CheckedPackage,
        dependencies: &fsl_replay::planner::DependencyGraphs,
        bytes: &[u8],
        limits: &fsl_replay::planner::ReadLimits,
        budget: fsl_replay::planner::Budget,
    ) -> Result<fsl_replay::planner::PlannerResult, CompositionSettlementRefusal> {
        let declaration = self.bound_source_declaration(request_index, package, dependencies)?;
        let request = fsl_replay::planner::SettlementRequest::read_bound_source(
            package,
            dependencies,
            declaration,
            bytes,
            limits,
            budget,
        )?;
        Ok(request.settle_bound(budget, self.certification)?)
    }

    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    fn bound_source_declaration(
        &self,
        request_index: u64,
        package: &fsl_package::CheckedPackage,
        dependencies: &fsl_replay::planner::DependencyGraphs,
    ) -> Result<fsl_replay::planner::PlannerDeclaration, CompositionSettlementRefusal> {
        if !self
            .source_owner
            .is_some_and(|original| std::ptr::eq(original, package))
        {
            return Err(CompositionSettlementRefusal::Selection);
        }
        let node = self.composition_node(request_index)?;
        let (original, identity_limits) = self
            .reference_budget
            .as_ref()
            .ok_or(CompositionSettlementRefusal::BudgetUnavailable)?;
        let declaration = {
            let mut native = original
                .lock()
                .map_err(|_| CompositionSettlementRefusal::BudgetPoisoned)?;
            let mut declaration =
                fsl_replay::planner::PlannerDeclaration::from_package(package, &node)?;
            declaration
                .bind_original_requests(
                    self.selection.requests(),
                    dependencies,
                    &mut native,
                    *identity_limits,
                )
                .map_err(|refusal| {
                    CompositionSettlementRefusal::Request(refusal).with_original_budget(&native)
                })?;
            declaration
        };
        Ok(declaration)
    }

    /// Settle a selected composition against its original admitted package owner.
    ///
    /// # Errors
    /// Preserves original package declaration, accounting, request and settlement
    /// refusals with the same policy and independent planner budget.
    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    pub fn settle_composition_bound_admitted(
        &self,
        request_index: u64,
        package: &fsl_package::BarePackage<'_>,
        dependencies: &fsl_replay::planner::DependencyGraphs,
        bytes: &[u8],
        limits: &fsl_replay::planner::ReadLimits,
        budget: fsl_replay::planner::Budget,
    ) -> Result<fsl_replay::planner::PlannerResult, CompositionSettlementRefusal> {
        let declaration = self.bound_admitted_declaration(request_index, package, dependencies)?;
        let request = fsl_replay::planner::SettlementRequest::read_bound_admitted(
            package,
            dependencies,
            declaration,
            bytes,
            limits,
            budget,
        )?;
        Ok(request.settle_bound(budget, self.certification)?)
    }

    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    fn bound_admitted_declaration(
        &self,
        request_index: u64,
        package: &fsl_package::BarePackage<'_>,
        dependencies: &fsl_replay::planner::DependencyGraphs,
    ) -> Result<fsl_replay::planner::PlannerDeclaration, CompositionSettlementRefusal> {
        if !self
            .admitted_owner
            .is_some_and(|original| std::ptr::eq(original, package))
        {
            return Err(CompositionSettlementRefusal::Selection);
        }
        let node = self.composition_node(request_index)?;
        let (original, identity_limits) = self
            .reference_budget
            .as_ref()
            .ok_or(CompositionSettlementRefusal::BudgetUnavailable)?;
        let declaration = {
            let mut native = original
                .lock()
                .map_err(|_| CompositionSettlementRefusal::BudgetPoisoned)?;
            let mut declaration = fsl_replay::planner::PlannerDeclaration::from_admitted_node(
                package,
                &node,
                &mut native,
            )
            .map_err(|refusal| {
                CompositionSettlementRefusal::AdmittedDeclaration(refusal)
                    .with_original_budget(&native)
            })?;
            declaration
                .bind_original_requests(
                    self.selection.requests(),
                    dependencies,
                    &mut native,
                    *identity_limits,
                )
                .map_err(|refusal| {
                    CompositionSettlementRefusal::Request(refusal).with_original_budget(&native)
                })?;
            declaration
        };
        Ok(declaration)
    }

    /// Author structural keys from the same original source-bound factory as settlement.
    /// No supplied pair or settlement result enters this test-only path.
    ///
    /// # Errors
    /// Preserves original owner, declaration and cumulative budget refusals.
    #[cfg(feature = "test-support")]
    pub fn source_composition_for_authoring(
        &self,
        request_index: u64,
        package: &fsl_package::CheckedPackage,
        dependencies: &fsl_replay::planner::DependencyGraphs,
    ) -> Result<fsl_replay::planner::PlannerDeclaration, CompositionSettlementRefusal> {
        self.bound_source_declaration(request_index, package, dependencies)
    }

    /// Author structural keys from the same authenticated package factory as settlement.
    ///
    /// # Errors
    /// Preserves original owner, declaration and cumulative budget refusals.
    #[cfg(feature = "test-support")]
    pub fn admitted_composition_for_authoring(
        &self,
        request_index: u64,
        package: &fsl_package::BarePackage<'_>,
        dependencies: &fsl_replay::planner::DependencyGraphs,
    ) -> Result<fsl_replay::planner::PlannerDeclaration, CompositionSettlementRefusal> {
        self.bound_admitted_declaration(request_index, package, dependencies)
    }

    #[implements("FR-620-AC-18")]
    pub(super) fn new(
        registry: &'a Registry,
        emission: Option<&'a fsl_package::Emission>,
        selected: Vec<(RequestIndex, BackendId)>,
        requests: Vec<Value>,
        claim_names: Vec<String>,
        routes: BTreeMap<RequestIndex, super::super::ItemRoute>,
        required: BTreeMap<RequestIndex, bool>,
        reference_budget: Option<fsl_eval::simulation::model::ReferenceBudget>,
        source_owner: Option<&'a fsl_package::CheckedPackage>,
        admitted_owner: Option<&'a fsl_package::BarePackage<'a>>,
        certification: fsl_replay::CertificationPolicy,
        execute: Box<dyn FnOnce() -> Result<SettledRun, E> + 'a>,
    ) -> Self {
        Self {
            reference_budget,
            source_owner,
            admitted_owner,
            certification,
            selection: AnalyzeSelection {
                registry,
                emission,
                selected,
                requests,
                claim_names,
                routes,
                required,
            },
            execute,
        }
    }

    /// Borrow admission facts before deciding whether to execute.
    #[implements("FR-620-AC-19")]
    pub fn selection(&self) -> &AnalyzeSelection<'a> {
        &self.selection
    }

    /// Execute exactly once and retain admission facts for subsequent recording.
    ///
    /// # Errors
    /// Returns the existing settlement error unchanged.
    #[implements("FR-620-AC-18")]
    pub fn execute(self) -> Result<(AnalyzeSelection<'a>, SettledRun), E> {
        let result = (self.execute)()?;
        Ok((self.selection, result))
    }

    /// Retain a settlement that an existing non-analyze command already completed.
    /// No engine is invoked by the returned continuation.
    #[implements("FSpec-FR-833-AC-2")]
    pub fn completed(registry: &'a Registry, result: SettledRun) -> Self {
        Self::new(
            registry,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            BTreeMap::new(),
            BTreeMap::new(),
            None,
            None,
            None,
            fsl_replay::CertificationPolicy::AdmitAny,
            Box::new(move || Ok(result)),
        )
    }

    /// Separate the retained admission facts from the original one-shot work.
    #[implements("FR-620-AC-18")]
    pub fn into_parts(
        self,
    ) -> (
        AnalyzeSelection<'a>,
        Box<dyn FnOnce() -> Result<SettledRun, E> + 'a>,
    ) {
        (self.selection, self.execute)
    }

    /// Adapt the settlement at a downstream ownership boundary.
    ///
    /// This leaves admission and one-shot execution unchanged; the adapter may
    /// preserve its native error and finish the original owner's result.
    #[implements("FR-620-AC-18")]
    pub fn map_settlement<F>(
        self,
        finish: impl FnOnce(Result<SettledRun, E>) -> Result<SettledRun, F> + 'a,
    ) -> AdmittedAnalyze<'a, F>
    where
        E: 'a,
        F: 'a,
    {
        AdmittedAnalyze {
            selection: self.selection,
            reference_budget: self.reference_budget,
            source_owner: self.source_owner,
            admitted_owner: self.admitted_owner,
            certification: self.certification,
            execute: Box::new(move || finish((self.execute)())),
        }
    }
}
