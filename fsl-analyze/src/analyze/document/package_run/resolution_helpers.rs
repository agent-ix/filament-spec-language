// SPDX-License-Identifier: AGPL-3.0-or-later

use ix_trace_rs::implements;

use super::{
    AnalysisView, BTreeMap, Capability, CheckedNodeId, ExtentClassification, ItemSelection,
    OccurrenceKey, PackageRunError, PackageValue, PendingFamily, PendingPackageFamily, Registry,
    RequestIndex, Resolution, ResolvedItem, Route, SubjectSelection,
};

/// The selected item whose projection stopped package admission. Capture
/// its name at selection, since one request can expand to several items.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PendingPackageItem {
    /// The original index of the selected occurrence.
    pub(super) index: RequestIndex,
    claim_name: Option<String>,
    scoped: bool,
}

impl PendingPackageItem {
    pub(super) fn temporal(index: RequestIndex, selection: &ItemSelection) -> Self {
        Self::from_selection(index, selection, Some(Capability::TemporalSatisfaction))
    }

    pub(super) fn contract(index: RequestIndex, selection: &ItemSelection) -> Self {
        Self::from_selection(index, selection, Some(Capability::OperationContract))
    }

    #[implements("FR-940-AC-83")]
    pub(super) fn new(index: RequestIndex, name: &str, kind: Capability) -> Self {
        Self {
            index,
            claim_name: Some(name.to_owned()),
            scoped: super::super::has_activation_scope(kind),
        }
    }

    pub(super) fn selected(
        index: RequestIndex,
        selection: &ItemSelection,
        family: PendingFamily,
    ) -> Self {
        let inferred = match family {
            PendingFamily::Derived => Some(Capability::TemporalSatisfaction),
            PendingFamily::CompositionOwningWorkPermission => Some(Capability::Composition),
            _ => None,
        };
        Self::from_selection(index, selection, inferred)
    }

    #[implements("FSpec-FR-521-AC-2", "FR-622-AC-3")]
    fn from_selection(
        index: RequestIndex,
        selection: &ItemSelection,
        inferred: Option<Capability>,
    ) -> Self {
        Self {
            index,
            claim_name: selection.claim.clone(),
            scoped: selection
                .settlement_kind(inferred)
                .is_some_and(super::super::has_activation_scope),
        }
    }

    /// Project the unsupported disposition without inventing an execution.
    #[implements("FR-940-AC-83")]
    pub fn outcome(&self) -> fsl_replay::OutcomeItem {
        fsl_replay::OutcomeItem::unsupported_package_item(
            self.index,
            self.claim_name.as_deref(),
            self.scoped,
        )
    }
}

pub(super) fn pending_refinement(
    index: RequestIndex,
    selection: &ItemSelection,
    declaration: &CheckedNodeId,
    fact: &'static str,
) -> PackageRunError {
    PackageRunError::Pending(Box::new(PendingPackageFamily {
        item: Some(PendingPackageItem::temporal(index, selection)),
        family: PendingFamily::RefinementFact(fact),
        node: Some(declaration.clone()),
        note: None,
    }))
}

/// Like source resolution, use the admitted declaration only, without
/// preparing a model or converting a lookup failure into another refusal.
#[implements("FSpec-FR-521-AC-2")]
pub(super) fn temporal_declaration(view: &dyn AnalysisView, name: &str) -> bool {
    use filament_contract_model::{CapabilityKind, CheckedNodeKind, ClaimForm};
    let Some(claim) = view.claim_name(name) else {
        return false;
    };
    let mut kinds = view
        .requirement_items()
        .iter()
        .filter(|row| row.claim == claim.declaration)
        .map(|row| &row.kind);
    match kinds.next() {
        Some(kind) => {
            *kind == CapabilityKind::TemporalSatisfaction && kinds.all(|other| other == kind)
        }
        None => {
            view.clause_names()
                .iter()
                .any(|row| row.name.as_ref() == name)
                || matches!(
                    view.package().node_kind(&claim.declaration),
                    Some(CheckedNodeKind::Claim(
                        ClaimForm::StateGraph | ClaimForm::Hyperproperty
                    ))
                )
        }
    }
}

/// A default derived item is named by no claim (FR-620), as the source
/// route writes it; an authored one is named by its model's identity.
#[implements("FR-620-AC-5")]
pub(super) fn default_derived_items(
    items: &[ItemSelection],
    resolved: &mut [ResolvedItem],
    subject: &SubjectSelection,
) {
    for (selection, item) in items.iter().zip(resolved) {
        let derived = selection
            .temporal
            .as_ref()
            .is_some_and(|temporal| temporal.item_kind.is_some());
        if let (true, ResolvedItem::Claim(claim)) = (derived, item) {
            if let Some(protocol) = subject.protocol.as_ref() {
                claim.claim_name.clone_from(&protocol.protocol);
                claim.item.extent = ExtentClassification::Unbounded {
                    finite_bound_available: false,
                };
            } else {
                claim.claim_name.clear();
            }
        }
    }
}

/// Retain the exact value target whose admitted declaration determined eligibility.
#[implements("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
pub(super) fn value_item<'a>(
    resolution: Resolution<Option<PackageValue<'a>>>,
    registry: &Registry,
    claims: &mut Vec<OccurrenceKey>,
    routes: &mut BTreeMap<RequestIndex, Route<'a>>,
) -> ResolvedItem {
    let (claim, value) = match resolution {
        Resolution::Settled(item) => return item,
        Resolution::Claim(claim, None) => return ResolvedItem::Claim(claim),
        Resolution::Claim(claim, Some(value)) => (claim, value),
    };
    let induction = value.target.induction().is_some();
    claims.push(claim.item.claim.clone());
    routes.insert(claim.item.request_index, Route::Value(Box::new(value)));
    if induction {
        super::super::induction::negotiate(registry, claim)
    } else {
        ResolvedItem::Claim(claim)
    }
}

/// Refine only the pending diagnostic of an already resolved declaration.
pub(super) fn declaration_pending_family(
    view: &dyn AnalysisView,
    node: &CheckedNodeId,
) -> PendingFamily {
    if matches!(
        view.package().node_kind(node),
        Some(filament_contract_model::CheckedNodeKind::Correspondence(
            filament_contract_model::CorrespondenceForm::ComponentComposition
        ))
    ) {
        PendingFamily::CompositionOwningWorkPermission
    } else {
        PendingFamily::Declaration
    }
}

/// The protocol name of `name` when it names one of the package protocol's
/// memory-governed parallel controls (`Protocol::path`).
pub(super) fn protocol_parallel_name(view: &dyn AnalysisView, name: &str) -> Option<String> {
    let (protocol, path) = name.split_once("::")?;
    let form = view.protocol_execution_named(protocol).ok().flatten()?;
    form.controls
        .iter()
        .any(|control| {
            control.operation == fsl_package::protocol_view::ControlOperation::Parallel
                && control.path.join("::") == path
        })
        .then(|| protocol.to_owned())
}
