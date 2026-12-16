// SPDX-License-Identifier: AGPL-3.0-or-later
//! The scoped, one-shot admitted analyze execution boundary (FR-620).

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use fsl_foundation::{BackendId, RequestIndex};
use fsl_route::{BackendDescriptor, Registry};
use serde_json::Value;

use super::SettledRun;

/// Preserve the negotiated route alongside its original request echo.
pub(super) struct SelectionFacts {
    pub(super) selected: Vec<(RequestIndex, BackendId, bool)>,
    pub(super) requests: Vec<Value>,
    pub(super) claim_names: Vec<String>,
    pub(super) required: BTreeMap<RequestIndex, bool>,
}

#[implements("FR-621-AC-34", "FSpec-FR-331-AC-75")]
pub(super) fn selection_facts(
    negotiated: &[super::NegotiatedItem],
    echoes: &BTreeMap<RequestIndex, super::Echo>,
    invariant: impl Fn(&filament_semantic_value::provenance::OccurrenceKey) -> bool,
) -> SelectionFacts {
    let selected = negotiated
        .iter()
        .filter_map(|item| {
            let target = item.disposition.target()?;
            let search = super::super::EngineBounds::state_search(&item.item, target, &invariant);
            Some((item.item.request_index, target.id().clone(), search))
        })
        .collect();
    SelectionFacts {
        selected,
        requests: echoes.values().map(|echo| echo.request.clone()).collect(),
        claim_names: echoes
            .values()
            .map(|echo| echo.claim_name.clone())
            .collect(),
        required: echoes
            .iter()
            .map(|(index, echo)| (*index, echo.required))
            .collect(),
    }
}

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
    Request(Box<fsl_replay::planner::RequestRefusal>),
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

impl From<fsl_replay::planner::RequestRefusal> for CompositionSettlementRefusal {
    fn from(refusal: fsl_replay::planner::RequestRefusal) -> Self {
        Self::Request(Box::new(refusal))
    }
}

impl CompositionSettlementRefusal {
    #[implements("FSpec-FR-492-AC-19")]
    fn with_original_budget(self, budget: &filament_contract_model::NativeJoinBudget) -> Self {
        use filament_contract_model::NativeJoinChargeKind;
        use fsl_replay::planner::{
            AdmittedDeclarationRefusal, PackageCompositionRefusal, RequestRefusal,
        };
        let attempted = match &self {
            Self::Request(refusal) => match refusal.as_ref() {
                RequestRefusal::Native {
                    attempted_total, ..
                } => Some(*attempted_total),
                _ => None,
            },
            _ => None,
        };
        let denied = match &self {
            Self::Request(refusal) => match refusal.as_ref() {
                RequestRefusal::Native { denied, .. } => *denied,
                _ => return self,
            },
            Self::AdmittedDeclaration(AdmittedDeclarationRefusal::Composition(refusal)) => {
                match refusal.as_ref() {
                    PackageCompositionRefusal::Native { denied, .. } => *denied,
                    _ => return self,
                }
            }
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
                attempted.unwrap_or_else(|| u128::from(consumed).saturating_add(denied.amount)),
            ),
        }
    }

    /// The unchanged original cancellation or deadline cause.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn cancelled(&self) -> Option<filament_exact::CancelCause> {
        match self {
            Self::Request(refusal) => match refusal.as_ref() {
                fsl_replay::planner::RequestRefusal::Cancelled(cause) => Some(*cause),
                _ => None,
            },
            _ => None,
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
            let request = CompositionSettlementRefusal::Request(Box::new(
                fsl_replay::planner::RequestRefusal::Native {
                    denied,
                    attempted_total: u128::from(match kind {
                        NativeJoinChargeKind::Work => original.consumed().work,
                        NativeJoinChargeKind::Storage => original.consumed().storage,
                    })
                    .saturating_add(denied.amount),
                    locus: original.first_unpaid_locus(),
                    configured_bound: 10,
                },
            ));
            let declaration = CompositionSettlementRefusal::AdmittedDeclaration(
                fsl_replay::planner::AdmittedDeclarationRefusal::Composition(Box::new(
                    fsl_replay::planner::PackageCompositionRefusal::Native {
                        denied,
                        locus: original.first_unpaid_locus(),
                        configured_bound: 10,
                    },
                )),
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

#[cfg(test)]
mod retained_authority_tests {
    use super::{AdmittedAnalyze, AnalyzeSelection};
    use filament_contract_model::{
        NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
    };
    use filament_exact::{Cancel, CancelCause};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_replay::CertificationPolicy;
    use fsl_route::Registry;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;
    use std::sync::{Arc, Mutex};

    #[test]
    #[trace("FR-620-AC-18", "FR-620-AC-21", "FSpec-FR-492-AC-19")]
    fn decomposition_keeps_original_spent_unpaid_ledger_and_identity_limits() {
        for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
            let registry = Registry::new();
            let mut budget = NativeJoinBudget::new(10, 10);
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "retained_original_operation",
            };
            budget.accounted_charge(kind, 7, locus).unwrap();
            let denied = budget.accounted_charge(kind, 4, locus).unwrap_err();
            let original = Arc::new(Mutex::new(budget));
            let identity_limits = IdentityLimits { input_bytes: 237 };
            let admitted = AdmittedAnalyze::<()>::new(
                AnalyzeSelection {
                    registry: &registry,
                    emission: None,
                    selected: Vec::new(),
                    requests: Vec::new(),
                    claim_names: Vec::new(),
                    routes: BTreeMap::new(),
                    required: BTreeMap::new(),
                    reference_budget: Some((original.clone(), identity_limits)),
                    cancel: Some(Cancel::new()),
                    source_owner: None,
                    admitted_owner: None,
                    certification: CertificationPolicy::AdmitAny,
                },
                Box::new(|| Err(())),
            );
            let (selection, _) = admitted.map_settlement(|result| result).into_parts();
            let (retained, limits) = selection.reference_budget.as_ref().unwrap();
            assert!(Arc::ptr_eq(retained, &original));
            assert_eq!(*limits, identity_limits);
            let ledger = retained.lock().unwrap();
            assert_eq!(ledger.work_limit(), 10);
            assert_eq!(ledger.storage_limit(), 10);
            assert_eq!(ledger.first_unpaid(), Some(denied));
            assert_eq!(ledger.first_unpaid_locus(), Some(locus));
            let spent = match kind {
                NativeJoinChargeKind::Work => ledger.consumed().work,
                NativeJoinChargeKind::Storage => ledger.consumed().storage,
            };
            assert_eq!(spent, 7);
        }
    }

    #[test]
    #[trace("FR-620-AC-18", "FR-620-AC-21", "FSpec-FR-492-AC-19")]
    fn decomposition_retains_original_cancel_and_one_shot_continuation() {
        let registry = Registry::new();
        let cancel = Cancel::new();
        let calls = std::cell::Cell::new(0);
        let admitted = AdmittedAnalyze::<()>::new(
            AnalyzeSelection {
                registry: &registry,
                emission: None,
                selected: Vec::new(),
                requests: Vec::new(),
                claim_names: Vec::new(),
                routes: BTreeMap::new(),
                required: BTreeMap::new(),
                reference_budget: None,
                cancel: Some(cancel.clone()),
                source_owner: None,
                admitted_owner: None,
                certification: CertificationPolicy::RequireCertified,
            },
            Box::new(|| {
                calls.set(calls.get() + 1);
                Err(())
            }),
        );
        let (selection, execute) = admitted.map_settlement(|result| result).into_parts();
        assert_eq!(calls.get(), 0);
        cancel.cancel(CancelCause::Requested);
        let retained = selection.cancel.as_ref().unwrap();
        assert!(retained.poll());
        assert_eq!(retained.cause(), Some(CancelCause::Requested));
        assert!(matches!(
            selection.certification,
            CertificationPolicy::RequireCertified
        ));
        assert!(execute().is_err());
        assert_eq!(calls.get(), 1);
    }
}

/// The original admitted registry and the request items selected for execution.
pub struct AnalyzeSelection<'a> {
    pub(super) registry: &'a Registry,
    pub(super) emission: Option<&'a fsl_package_base::Emission>,
    pub(super) selected: Vec<(RequestIndex, BackendId, bool)>,
    pub(super) requests: Vec<Value>,
    pub(super) claim_names: Vec<String>,
    pub(super) routes: BTreeMap<RequestIndex, super::super::ItemRoute>,
    pub(super) required: BTreeMap<RequestIndex, bool>,
    pub(super) reference_budget: Option<fsl_eval::simulation::model::ReferenceBudget>,
    pub(super) cancel: Option<filament_exact::Cancel>,
    pub(super) source_owner: Option<&'a fsl_package::CheckedPackage>,
    pub(super) admitted_owner: Option<&'a fsl_package::BarePackage<'a>>,
    pub(super) certification: fsl_replay::CertificationPolicy,
}

impl<'a> AnalyzeSelection<'a> {
    /// Admit recording read resources on the original privately retained controls.
    /// This grants no native evidence or result provenance.
    #[implements("FR-621-AC-42", "FR-895-AC-57")]
    pub fn admit_recording_read(
        &self,
        kind: filament_contract_model::NativeJoinChargeKind,
        amount: u128,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<(), fsl_replay::NativeProtocolPrefixRefusal> {
        let original = self
            .reference_budget
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingBudget)?;
        let cancel = self
            .cancel
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingCancellation)?;
        fsl_replay::protocol_analysis::admit_recording_read_charge(
            original, cancel, kind, amount, locus,
        )
    }

    /// Materialize an already-owned immutable result view under the SAME controls.
    /// Result provenance remains with the private command completion, not JSON.
    #[implements("FR-621-AC-42", "FR-895-AC-58")]
    pub fn clone_recording_read_json(
        &self,
        value: &serde_json::Value,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<serde_json::Value, fsl_replay::NativeProtocolPrefixRefusal> {
        let original = self
            .reference_budget
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingBudget)?;
        let cancel = self
            .cancel
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingCancellation)?;
        fsl_replay::clone_recording_read_json(original, cancel, value, locus)
    }

    /// Materialize candidate bytes once using only this original resource owner.
    /// The supplied original JSON is privately bound by command, never evidence.
    #[implements("FR-621-AC-34", "FR-621-AC-35")]
    pub fn materialize_recording_read_json(
        &self,
        bytes: &[u8],
        max_bytes: u64,
        original_json: &serde_json::Value,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<serde_json::Value, fsl_replay::NativeProtocolPrefixRefusal> {
        let original = self
            .reference_budget
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingBudget)?;
        let cancel = self
            .cancel
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingCancellation)?;
        let ordinary_item = |position: usize| {
            let request_position = original_json
                .get("items")
                .and_then(serde_json::Value::as_array)
                .and_then(|items| items.get(position))
                .and_then(|item| item.get("request_index"))
                .and_then(serde_json::Value::as_u64)
                .and_then(|index| usize::try_from(index).ok());
            request_position
                .and_then(|index| self.requests.get(index))
                .is_some_and(|request| request.get("recording").is_none())
        };
        fsl_replay::materialize_recording_read_json_with_ordinary_items(
            original,
            cancel,
            bytes,
            max_bytes,
            original_json,
            &ordinary_item,
            locus,
        )
    }

    /// Reserve failure representation through this session's privately retained
    /// original controls. The request indices and backends are actual selections;
    /// this helper grants no evidence or result authority.
    #[implements("FR-621-AC-42")]
    pub fn prepare_recording_failure_storage(
        &self,
        indices: &[RequestIndex],
        pointer_capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<fsl_replay::outcome::RecordingFailureStorage, fsl_replay::NativeProtocolPrefixRefusal>
    {
        let original = self
            .reference_budget
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingBudget)?;
        let cancel = self
            .cancel
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingCancellation)?;
        fsl_replay::outcome::RecordingFailureStorage::prepare_read(
            original,
            cancel,
            indices,
            pointer_capacity,
            locus,
            |index| {
                self.selected
                    .iter()
                    .find(|(selected, _, _)| *selected == index)
                    .map(|(_, backend, _)| backend.as_str())
            },
        )
    }

    /// Extend the original pre-funded failure owner before candidate admission.
    #[implements("FR-621-AC-42")]
    pub fn prepare_recording_failure_detail(
        &self,
        storage: &mut fsl_replay::outcome::RecordingFailureStorage,
        capacity: usize,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<(), fsl_replay::NativeProtocolPrefixRefusal> {
        let original = self
            .reference_budget
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingBudget)?;
        let cancel = self
            .cancel
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingCancellation)?;
        storage.prepare_entry_detail(original, cancel, capacity, locus)
    }

    /// Copy only the existing native terminal's funded observation form.
    #[implements("FR-621-AC-36", "FR-621-AC-42")]
    #[implements("FR-289-AC-3")]
    pub fn clone_recording_terminal_observation(
        &self,
        record: &mut fsl_replay::TerminalRecord,
        prepared: fsl_replay::outcome::RecordingObservationStorage,
    ) -> Result<
        fsl_replay_base::proof_result::TerminalRecord,
        fsl_replay::NativeProtocolPrefixRefusal,
    > {
        record.clone_recording_observation(prepared)
    }

    /// Prepare the selected native terminal's actual observation storage before execution.
    #[implements("FR-621-AC-36", "FR-621-AC-42", "FR-895-AC-58")]
    pub fn prepare_recording_terminal_observation(
        &self,
        index: RequestIndex,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<
        fsl_replay::outcome::RecordingObservationStorage,
        fsl_replay::NativeProtocolPrefixRefusal,
    > {
        let original = self
            .reference_budget
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingBudget)?;
        let cancel = self
            .cancel
            .as_ref()
            .ok_or(fsl_replay::NativeProtocolPrefixRefusal::MissingCancellation)?;
        let backend = self
            .selected
            .iter()
            .find(|(selected, _, _)| *selected == index)
            .map(|(_, backend, _)| backend.as_str());
        fsl_replay::outcome::RecordingObservationStorage::prepare(original, cancel, backend, locus)
    }

    /// Original immutable text ceiling, never a replacement or mutable ledger.
    pub fn recording_read_byte_ceiling(&self) -> Option<u64> {
        self.reference_budget
            .as_ref()
            .map(|(_, limits)| limits.input_bytes)
    }

    /// The same registry that resolved the operation's items.
    #[implements("FR-620-AC-19")]
    pub fn registry(&self) -> &'a Registry {
        self.registry
    }

    /// The original source emission admitted by native preparation, when available.
    #[implements("FR-620-AC-19")]
    pub fn source_emission(&self) -> Option<&fsl_package_base::Emission> {
        self.emission
    }

    /// The selected descriptors, in negotiated item order, preserving origins.
    #[implements("FR-620-AC-19")]
    pub fn providers(&self) -> impl Iterator<Item = &BackendDescriptor> {
        self.selected.iter().filter_map(|(_, id, _)| {
            self.registry
                .descriptors()
                .find(|descriptor| descriptor.id() == id)
        })
    }

    /// Selected providers paired with their original request indices, in item order.
    #[implements("FR-620-AC-19")]
    pub fn indexed_providers(&self) -> impl Iterator<Item = (RequestIndex, &BackendDescriptor)> {
        self.selected.iter().filter_map(|(index, id, _)| {
            self.registry
                .descriptors()
                .find(|descriptor| descriptor.id() == id)
                .map(|descriptor| (*index, descriptor))
        })
    }

    /// Whether the original declaration and negotiated route select an FR-126
    /// state search. Persisted outcome fields cannot confer this authority.
    #[must_use]
    #[implements("FR-621-AC-34", "FSpec-FR-331-AC-75")]
    pub fn is_state_search(&self, index: RequestIndex) -> bool {
        self.selected
            .iter()
            .any(|(selected, _, search)| *selected == index && *search)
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
    execute: Box<dyn FnOnce() -> Result<SettledRun, E> + 'a>,
}

impl<'a, E> AdmittedAnalyze<'a, E> {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn context_refusal(
        &self,
        error: fsl_replay::planner::RequestRefusal,
    ) -> CompositionSettlementRefusal {
        let refusal = CompositionSettlementRefusal::Request(Box::new(error));
        match self
            .selection
            .reference_budget
            .as_ref()
            .and_then(|(budget, _)| budget.lock().ok())
        {
            Some(native) => refusal.with_original_budget(&native),
            None => refusal,
        }
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn original_context(
        &self,
    ) -> Result<
        (
            &fsl_eval::simulation::model::ReferenceBudget,
            &filament_exact::Cancel,
        ),
        CompositionSettlementRefusal,
    > {
        let original = self
            .selection
            .reference_budget
            .as_ref()
            .ok_or(CompositionSettlementRefusal::BudgetUnavailable)?;
        let cancel = self
            .selection
            .cancel
            .as_ref()
            .ok_or(CompositionSettlementRefusal::BudgetUnavailable)?;
        if cancel.poll() {
            return Err(fsl_replay::planner::RequestRefusal::Cancelled(
                cancel
                    .cause()
                    .unwrap_or(filament_exact::CancelCause::Requested),
            )
            .into());
        }
        Ok((original, cancel))
    }

    /// Original source dependency graphs, bounded before rebuilding identities.
    ///
    /// # Errors
    /// Refuses foreign owners and preserves native accounting and stop causes.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn source_composition_dependency_graphs(
        &self,
        request_index: u64,
        package: &fsl_package::CheckedPackage,
    ) -> Result<fsl_replay::planner::DependencyGraphs, CompositionSettlementRefusal> {
        if !self
            .selection
            .source_owner
            .is_some_and(|owner| std::ptr::eq(owner, package))
        {
            return Err(CompositionSettlementRefusal::Selection);
        }
        let (original, cancel) = self.original_context()?;
        self.composition_node(request_index)?;
        let mut graphs = fsl_replay::planner::DependencyGraphs::new();
        for identity in package.dependencies().keys() {
            let emission = fsl_package::dependency_emission(package, identity)
                .ok_or(CompositionSettlementRefusal::Selection)?;
            let graph = fsl_replay::planner::read_context_dependency_graph(
                emission.package().bytes(),
                original,
                cancel,
            )
            .map_err(|error| self.context_refusal(error))?;
            graphs.insert(identity.as_str().to_owned(), graph);
        }
        Ok(graphs)
    }

    /// Original admitted dependency bytes, read under the same original allowance.
    ///
    /// # Errors
    /// Refuses foreign owners and preserves native accounting and stop causes.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn admitted_composition_dependency_graphs(
        &self,
        request_index: u64,
        package: &fsl_package::BarePackage<'_>,
        bytes: &[u8],
        artifacts: &[fsl_package::DependencyArtifact],
    ) -> Result<fsl_replay::planner::DependencyGraphs, CompositionSettlementRefusal> {
        if !self
            .selection
            .admitted_owner
            .is_some_and(|owner| std::ptr::eq(owner, package))
        {
            return Err(CompositionSettlementRefusal::Selection);
        }
        let (original, cancel) = self.original_context()?;
        self.composition_node(request_index)?;
        let mut graphs = fsl_replay::planner::DependencyGraphs::new();
        graphs.insert(
            package.package().name().to_owned(),
            fsl_replay::planner::read_context_dependency_graph(bytes, original, cancel)
                .map_err(|error| self.context_refusal(error))?,
        );
        for artifact in artifacts {
            graphs.insert(
                artifact.identity.clone(),
                fsl_replay::planner::read_context_dependency_graph(
                    &artifact.bytes,
                    original,
                    cancel,
                )
                .map_err(|error| self.context_refusal(error))?,
            );
        }
        Ok(graphs)
    }

    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn composition_node(
        &self,
        request_index: u64,
    ) -> Result<filament_exact::NodeKey, CompositionSettlementRefusal> {
        let (original, cancel) = self.original_context()?;
        for request in self.selection.requests() {
            let mut native = original
                .0
                .lock()
                .map_err(|_| CompositionSettlementRefusal::BudgetPoisoned)?;
            if cancel.poll() {
                return Err(fsl_replay::planner::RequestRefusal::Cancelled(
                    cancel
                        .cause()
                        .unwrap_or(filament_exact::CancelCause::Requested),
                )
                .into());
            }
            fsl_replay::planner::charge_original_json(request, &mut native, None, cancel).map_err(
                |error| {
                    CompositionSettlementRefusal::Request(Box::new(error))
                        .with_original_budget(&native)
                },
            )?;
        }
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
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn settle_composition_bound(
        &self,
        request_index: u64,
        package: &fsl_package::CheckedPackage,
        dependencies: &fsl_replay::planner::DependencyGraphs,
        bytes: &[u8],
        limits: &fsl_replay::planner::ReadLimits,
        budget: fsl_replay::planner::Budget,
    ) -> Result<fsl_replay::planner::PlannerResult, CompositionSettlementRefusal> {
        let request = self.read_source_composition_bound(
            request_index,
            package,
            dependencies,
            bytes,
            limits,
            budget,
        )?;
        request
            .settle_bound(budget, self.selection.certification)
            .map_err(|error| match error {
                fsl_replay::planner::SettleRefusal::Contextual(error) => {
                    self.context_refusal(*error)
                }
                other => other.into(),
            })
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn read_source_composition_bound(
        &self,
        request_index: u64,
        package: &fsl_package::CheckedPackage,
        dependencies: &fsl_replay::planner::DependencyGraphs,
        bytes: &[u8],
        limits: &fsl_replay::planner::ReadLimits,
        budget: fsl_replay::planner::Budget,
    ) -> Result<fsl_replay::planner::SettlementRequest, CompositionSettlementRefusal> {
        let declaration = self.bound_source_declaration(request_index, package, dependencies)?;
        let (original, cancel) = self.original_context()?;
        fsl_replay::planner::SettlementRequest::read_bound_source(
            package,
            dependencies,
            declaration,
            bytes,
            limits,
            budget,
            fsl_replay::planner::AccountingContext::new(original, cancel),
        )
        .map_err(|error| self.context_refusal(error))
    }

    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn bound_source_declaration(
        &self,
        request_index: u64,
        package: &fsl_package::CheckedPackage,
        dependencies: &fsl_replay::planner::DependencyGraphs,
    ) -> Result<fsl_replay::planner::PlannerDeclaration, CompositionSettlementRefusal> {
        if !self
            .selection
            .source_owner
            .is_some_and(|original| std::ptr::eq(original, package))
        {
            return Err(CompositionSettlementRefusal::Selection);
        }
        let node = self.composition_node(request_index)?;
        let (original, identity_limits) = self
            .selection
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
                    self.selection
                        .cancel
                        .as_ref()
                        .ok_or(CompositionSettlementRefusal::BudgetUnavailable)?,
                )
                .map_err(|refusal| {
                    CompositionSettlementRefusal::Request(Box::new(refusal))
                        .with_original_budget(&native)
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
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn settle_composition_bound_admitted(
        &self,
        request_index: u64,
        package: &fsl_package::BarePackage<'_>,
        dependencies: &fsl_replay::planner::DependencyGraphs,
        bytes: &[u8],
        limits: &fsl_replay::planner::ReadLimits,
        budget: fsl_replay::planner::Budget,
    ) -> Result<fsl_replay::planner::PlannerResult, CompositionSettlementRefusal> {
        let request = self.read_admitted_composition_bound(
            request_index,
            package,
            dependencies,
            bytes,
            limits,
            budget,
        )?;
        request
            .settle_bound(budget, self.selection.certification)
            .map_err(|error| match error {
                fsl_replay::planner::SettleRefusal::Contextual(error) => {
                    self.context_refusal(*error)
                }
                other => other.into(),
            })
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn read_admitted_composition_bound(
        &self,
        request_index: u64,
        package: &fsl_package::BarePackage<'_>,
        dependencies: &fsl_replay::planner::DependencyGraphs,
        bytes: &[u8],
        limits: &fsl_replay::planner::ReadLimits,
        budget: fsl_replay::planner::Budget,
    ) -> Result<fsl_replay::planner::SettlementRequest, CompositionSettlementRefusal> {
        let declaration = self.bound_admitted_declaration(request_index, package, dependencies)?;
        let (original, cancel) = self.original_context()?;
        fsl_replay::planner::SettlementRequest::read_bound_admitted(
            package,
            dependencies,
            declaration,
            bytes,
            limits,
            budget,
            fsl_replay::planner::AccountingContext::new(original, cancel),
        )
        .map_err(|error| self.context_refusal(error))
    }

    #[implements("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19")]
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn bound_admitted_declaration(
        &self,
        request_index: u64,
        package: &fsl_package::BarePackage<'_>,
        dependencies: &fsl_replay::planner::DependencyGraphs,
    ) -> Result<fsl_replay::planner::PlannerDeclaration, CompositionSettlementRefusal> {
        if !self
            .selection
            .admitted_owner
            .is_some_and(|original| std::ptr::eq(original, package))
        {
            return Err(CompositionSettlementRefusal::Selection);
        }
        let node = self.composition_node(request_index)?;
        let (original, identity_limits) = self
            .selection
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
                    self.selection
                        .cancel
                        .as_ref()
                        .ok_or(CompositionSettlementRefusal::BudgetUnavailable)?,
                )
                .map_err(|refusal| {
                    CompositionSettlementRefusal::Request(Box::new(refusal))
                        .with_original_budget(&native)
                })?;
            declaration
        };
        Ok(declaration)
    }

    /// Snapshot cumulative counters without exposing mutable authority.
    #[cfg(feature = "test-support")]
    pub fn composition_consumed_for_authoring(
        &self,
    ) -> Result<filament_contract_model::NativeJoinCharge, CompositionSettlementRefusal> {
        let original = self
            .selection
            .reference_budget
            .as_ref()
            .ok_or(CompositionSettlementRefusal::BudgetUnavailable)?;
        Ok(original
            .0
            .lock()
            .map_err(|_| CompositionSettlementRefusal::BudgetPoisoned)?
            .consumed())
    }

    /// Admit through the original source factory without executing settlement.
    #[cfg(feature = "test-support")]
    pub fn read_source_composition_for_authoring(
        &self,
        request_index: u64,
        package: &fsl_package::CheckedPackage,
        dependencies: &fsl_replay::planner::DependencyGraphs,
        bytes: &[u8],
        limits: &fsl_replay::planner::ReadLimits,
        budget: fsl_replay::planner::Budget,
    ) -> Result<fsl_replay::planner::SettlementRequest, CompositionSettlementRefusal> {
        self.read_source_composition_bound(
            request_index,
            package,
            dependencies,
            bytes,
            limits,
            budget,
        )
    }

    /// Admit through the original admitted factory without executing settlement.
    #[cfg(feature = "test-support")]
    pub fn read_admitted_composition_for_authoring(
        &self,
        request_index: u64,
        package: &fsl_package::BarePackage<'_>,
        dependencies: &fsl_replay::planner::DependencyGraphs,
        bytes: &[u8],
        limits: &fsl_replay::planner::ReadLimits,
        budget: fsl_replay::planner::Budget,
    ) -> Result<fsl_replay::planner::SettlementRequest, CompositionSettlementRefusal> {
        self.read_admitted_composition_bound(
            request_index,
            package,
            dependencies,
            bytes,
            limits,
            budget,
        )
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
        selection: AnalyzeSelection<'a>,
        execute: Box<dyn FnOnce() -> Result<SettledRun, E> + 'a>,
    ) -> Self {
        Self { selection, execute }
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
            AnalyzeSelection {
                registry,
                emission: None,
                selected: Vec::new(),
                requests: Vec::new(),
                claim_names: Vec::new(),
                routes: BTreeMap::new(),
                required: BTreeMap::new(),
                reference_budget: None,
                cancel: None,
                source_owner: None,
                admitted_owner: None,
                certification: fsl_replay::CertificationPolicy::AdmitAny,
            },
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
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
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
            execute: Box::new(move || finish((self.execute)())),
        }
    }
}
