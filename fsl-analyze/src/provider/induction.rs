// SPDX-License-Identifier: AGPL-3.0-or-later
//! One independently admitted induction obligation per routed property occurrence.

use super::{
    ProviderAnswer, ProviderRequest, ProviderTarget, ProviderVerdict, ScalarQuerySelection,
    ScalarQuerySelectionRefusal, WorkPackage,
};
use filament_exact::{NodeKey, Value};
use fsl_foundation::RequestIndex;
use fsl_replay::outcome::accounting::AccountingError;
use fsl_replay::value_check::{InductionObligation, ValueTarget};
use fsl_route::request::RequirementItem;
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::sync::Arc;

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
) -> Bindings {
    targets
        .iter()
        .zip(indices)
        .enumerate()
        .filter_map(|(position, (target, &original))| {
            let ProviderTarget::Value(target) = target else {
                return None;
            };
            let obligation = target.induction()?;
            let admitted = match (package, source) {
                (WorkPackage::Checked(checked), Some(view)) => {
                    let graph = checked.checker_record();
                    let declaration = graph
                        .inductions()
                        .iter()
                        .find(|i| i.property() == obligation.property())?;
                    let property = graph
                        .checked()
                        .functions()
                        .function_by_identity(declaration.property())?;
                    let [(_, domain)] = property.parameters() else {
                        return None;
                    };
                    domain == obligation.domain()
                        && graph
                            .induction_identity(declaration)
                            .ok()?
                            .eq(obligation.identity())
                        && declaration.base() == obligation.base()
                        && declaration.step() == obligation.step()
                        && declaration.order() == obligation.order()
                        && target.matches_admitted_induction(view)
                }
                (WorkPackage::Admitted(_), None) => target.matches_package_induction(),
                _ => false,
            };
            admitted.then(|| (RequestIndex::new(position), Arc::new(Binding { original })))
        })
        .collect()
}

/// Why a routed value cannot supply an induction query.
#[derive(Debug, thiserror::Error)]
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
