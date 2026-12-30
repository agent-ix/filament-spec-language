// SPDX-License-Identifier: AGPL-3.0-or-later
//! One independently admitted induction obligation per routed property occurrence.

use super::{
    ProviderAnswer, ProviderRequest, ProviderTarget, ProviderVerdict, ScalarQuerySelection,
    ScalarQuerySelectionRefusal, WorkPackage,
};
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget, Value};
use fsl_foundation::RequestIndex;
use fsl_replay::outcome::accounting::AccountingError;
use fsl_replay::value_check::{InductionObligation, ValueTarget};
use fsl_route::request::RequirementItem;
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::sync::Arc;

mod smt;
pub(crate) use smt::RetainedAuthoredInduction;
pub use smt::{
    induction_check_limits, AuthoredInductionDocument, AuthoredInductionScope,
    InductionEncodingRefusal, InductionEvidenceRefusal, InductionInvocation,
    InductionInvocationEvidence, InductionQueries, InductionQueryPart,
};

/// Fresh per routed item, including distinct selections of the same property.
/// Only this request and answers constructed through its selection hold it.
#[derive(Debug)]
pub(super) struct Binding {
    original: RequestIndex,
}

pub(super) type Bindings = BTreeMap<RequestIndex, Arc<Binding>>;

#[implements("FSpec-FR-347-AC-2")]
pub(super) fn bindings(
    targets: &[ProviderTarget<'_>],
    indices: &[RequestIndex],
    package: &WorkPackage<'_>,
    source: Option<&fsl_package::BarePackage<'_>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Bindings, fsl_eval::simulation::ExpansionFailure> {
    let mut bindings = Bindings::new();
    for (position, (target, &original)) in targets.iter().zip(indices).enumerate() {
        let ProviderTarget::Value(target) = target else {
            continue;
        };
        let Some(obligation) = target.induction() else {
            continue;
        };
        let admitted = match (package, source) {
            (WorkPackage::Checked(checked), Some(view)) => {
                let graph = checked.checker_record();
                let Some(declaration) = graph
                    .inductions()
                    .iter()
                    .find(|i| i.property() == obligation.property())
                else {
                    continue;
                };
                let Some(property) = graph
                    .checked()
                    .functions()
                    .function_by_identity(declaration.property())
                else {
                    continue;
                };
                let [(_, domain)] = property.parameters() else {
                    continue;
                };
                domain == obligation.domain()
                    && graph
                        .induction_identity(declaration, bounds, storage)?
                        .eq(obligation.identity())
                    && declaration.base() == obligation.base()
                    && declaration.step() == obligation.step()
                    && declaration.order() == obligation.order()
                    && target.matches_admitted_induction(view, bounds, storage)?
            }
            (WorkPackage::Admitted(_), None) => {
                target.matches_package_induction(bounds, storage)?
            }
            _ => false,
        };
        if admitted {
            bindings.insert(RequestIndex::new(position), Arc::new(Binding { original }));
        }
    }
    Ok(bindings)
}

/// Why a routed value cannot supply an induction query.
#[derive(Clone, Copy, Debug, thiserror::Error)]
pub enum InductionSelectionRefusal {
    /// No uniquely associated value target exists at this local index.
    #[error(transparent)]
    Selection(#[from] ScalarQuerySelectionRefusal),
    /// This value has no authored induction.
    #[error("the selected value has no induction")]
    NoInduction,
    /// This provider has no induction capability.
    #[error("the selected provider does not support induction")]
    Unsupported,
    /// The package does not establish this exact obligation at this occurrence.
    #[error("the admitted package does not match the selected induction")]
    PackageMismatch,
}

/// An exact property occurrence with its declaration and both request indices.
pub struct InductionSelection<'s, 'r> {
    value: ScalarQuerySelection<'s, 'r>,
    obligation: &'s InductionObligation,
    binding: &'s Arc<Binding>,
}

impl<'r> ProviderRequest<'r> {
    /// Select the induction at a provider-local request index.
    ///
    /// # Errors
    /// Refuses missing, ambiguous, unrelated or unadmitted selections.
    #[implements("FSpec-FR-347-AC-2")]
    pub fn induction_selection(
        &self,
        index: RequestIndex,
    ) -> Result<InductionSelection<'_, 'r>, InductionSelectionRefusal> {
        let value = self.scalar_query_selection(index)?;
        let obligation = value
            .target()
            .induction()
            .ok_or(InductionSelectionRefusal::NoInduction)?;
        if !self.descriptor.supports_induction() {
            return Err(InductionSelectionRefusal::Unsupported);
        }
        let binding = self
            .induction
            .get(&index)
            .ok_or(InductionSelectionRefusal::PackageMismatch)?;
        Ok(InductionSelection {
            value,
            obligation,
            binding,
        })
    }

    #[implements("FSpec-FR-347-AC-2")]
    pub(super) fn accepts_evidence(
        &self,
        local: RequestIndex,
        original: RequestIndex,
        answer: &ProviderAnswer,
    ) -> bool {
        answer.induction.as_ref().is_none_or(|evidence| {
            self.induction.get(&local).is_some_and(|binding| {
                binding.original == original && Arc::ptr_eq(binding, &evidence.binding)
            })
        })
    }
}

#[derive(Debug)]
pub(super) struct Evidence {
    binding: Arc<Binding>,
    pub(super) candidate: Candidate,
}

#[derive(Debug)]
pub(super) enum Candidate {
    Proof,
    Validated,
    Certified(Box<RetainedAuthoredInduction>),
    Unsupported {
        reason: &'static str,
        role: Option<&'static str>,
    },
    ProofRefused,
    Stopped(Stop),
    Refutation(Vec<(NodeKey, Value)>),
}

impl<'s, 'r> InductionSelection<'s, 'r> {
    /// The selected provider-local request item.
    pub fn item(&self) -> &'s RequirementItem {
        self.value.item()
    }

    /// The exact property target retained by the request.
    pub fn target(&self) -> &'s ValueTarget<'r> {
        self.value.target()
    }

    /// The checked declaration, domain, property, base, step and rank.
    pub fn obligation(&self) -> &'s InductionObligation {
        self.obligation
    }

    /// The provider-local request index.
    pub fn request_index(&self) -> RequestIndex {
        self.value.request_index()
    }

    /// The original caller's index before provider grouping.
    pub fn original_index(&self) -> RequestIndex {
        self.binding.original
    }

    /// Submit a proof candidate for independent checking on this selection.
    ///
    /// # Errors
    /// Returns the accounting error if the local index is outside the wire range.
    pub fn proof_answer(&self) -> Result<ProviderAnswer, AccountingError> {
        self.answer(Candidate::Proof)
    }

    /// Submit a base or step witness keyed by the declared parameter nodes.
    /// Only native replay can promote the candidate to a refutation.
    ///
    /// # Errors
    /// Returns the accounting error if the local index is outside the wire range.
    pub fn refutation_answer(
        &self,
        assignments: Vec<(NodeKey, Value)>,
    ) -> Result<ProviderAnswer, AccountingError> {
        self.answer(Candidate::Refutation(assignments))
    }

    fn answer(&self, candidate: Candidate) -> Result<ProviderAnswer, AccountingError> {
        let mut answer = ProviderAnswer::new(
            self.request_index(),
            self.item().kind(),
            ProviderVerdict::Unknown,
        )?;
        answer.induction = Some(Evidence {
            binding: Arc::clone(self.binding),
            candidate,
        });
        Ok(answer)
    }
}
