// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-366, FR-940, FSpec FR-832: the package form of a model type's
//! invariants, read from the admitted package's shared invariant table and
//! the nodes it names, never from source.
//!
//! The provider's strict admission has already checked each row's declaring
//! type, original clause, level-zero receiver, Boolean body and complete
//! effective applicability. This reader borrows those original rows through
//! the provider's funded accessor under the caller's original native ledger
//! and cancellation, and projects each admitted body for the evaluator.

use std::collections::BTreeMap;

use filament_canonical::Node;
use filament_checked::key::DeclarationKey;
use filament_checked::model::type_invariant::TypeSlot;
use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedNodeOwner, CheckedReferenceTraversalError, ModelForm,
    NativeJoinBudget, SelectedExactIdentity,
};
use filament_exact::Stop;
use filament_semantic_value::location::ExpressionOwner;
use ix_trace_rs::implements;

use crate::bare::BarePackage;
use crate::bare_slot::BareSelectionFailure;
use crate::bare_term::{fault, walk_failure};
use crate::protocol_selection::SlotSelectionFailure;
use crate::read::wire_graph;
use crate::reader_protocol_projection::{BareWalker, ReaderProtocolProjection, UnsupportedView};

/// The provider's typed failure of a funded table read: the original denial or
/// cancellation of the caller's ledger, or the allocation it could not make.
pub type BareFundingFailure = CheckedReferenceTraversalError<Stop>;

/// Why a package's invariants were not read.
#[derive(Debug, thiserror::Error)]
pub enum BareTypeInvariantFailure {
    /// The package carries no invariant table: its invariants are unavailable,
    /// which is neither an empty table nor a passing result.
    #[error("the package carries no type-invariant table")]
    Unavailable,
    /// A row's body, receiver or applicable type did not read.
    #[error("a type invariant did not read: {0:?}")]
    Selection(BareSelectionFailure),
    /// The caller's original native allowance or cancellation stopped the
    /// funded read.
    #[error("{0}")]
    Funding(BareFundingFailure),
}

impl From<BareSelectionFailure> for BareTypeInvariantFailure {
    fn from(failure: BareSelectionFailure) -> Self {
        Self::Selection(failure)
    }
}

/// One admitted type invariant, read for evaluation.
pub struct BareTypeInvariant {
    clause: DeclarationKey,
    applies_to: Vec<TypeSlot>,
    reads_self: bool,
    projection: ReaderProtocolProjection,
}

impl BareTypeInvariant {
    /// The clause's original declaration key.
    pub fn clause(&self) -> &DeclarationKey {
        &self.clause
    }

    /// Whether the clause is an effective invariant of the type `slot`.
    pub fn applies_to(&self, slot: &TypeSlot) -> bool {
        self.applies_to.contains(slot)
    }

    /// Whether the body reads its receiver, which is then bound at slot 0.
    pub fn reads_self(&self) -> bool {
        self.reads_self
    }

    /// The body's evaluator nodes.
    pub fn projection(&self) -> &ReaderProtocolProjection {
        &self.projection
    }
}

impl BarePackage<'_> {
    /// The package's type invariants in the table's order, each body projected
    /// over its original receiver. `Err(Unavailable)` when the package carries
    /// no table; a complete empty table reads as no invariants.
    ///
    /// The provider's funded accessor charges `budget` and polls `cancel`;
    /// neither is reset or replaced.
    ///
    /// # Errors
    ///
    /// [`BareTypeInvariantFailure`]: the table is absent, its funding was
    /// denied or cancelled, or a row's body or applicable type did not read.
    #[implements("FR-366-AC-4")]
    pub fn type_invariants(
        &self,
        budget: &mut NativeJoinBudget,
    ) -> Result<Vec<BareTypeInvariant>, BareTypeInvariantFailure> {
        let package = self.package();
        let bounds = &filament_contract_model::CheckedTraversalBudget::bounds(budget).clone();
        let storage = &filament_contract_model::CheckedTraversalBudget::storage(budget).clone();
        let forms = package
            .type_invariant_forms_with_budget(budget)
            .map_err(BareTypeInvariantFailure::Funding)?
            .ok_or(BareTypeInvariantFailure::Unavailable)?;
        if forms.is_empty() {
            return Ok(Vec::new());
        }
        let (_supply, identities) = self.witness()?;
        let graph = wire_graph(package, bounds, storage).map_err(
            crate::BareSelectionFailure::wire("bare-package-has-structural-keys"),
        )?;
        let key = |id: &CheckedNodeId| {
            graph
                .key(id, bounds, storage)
                .map_err(crate::BareSelectionFailure::wire(
                    "bare-package-has-structural-keys",
                ))
        };
        let walker = BareWalker::new(
            package,
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(crate::BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))
        .map_err(BareSelectionFailure::from)?
        .with_populations(self);
        let world = self.world(bounds, storage)?;
        let owners: BTreeMap<&CheckedNodeId, &CheckedNodeOwner> = package
            .resolved_graph()
            .nodes
            .iter()
            .filter_map(|node| Some((&node.node_id, node.owner.as_ref()?)))
            .collect();
        let objects: BTreeMap<&CheckedNodeId, &filament_exact::EffectiveId> = identities
            .declaration_rows()
            .filter_map(|row| match &row.exact_identity {
                SelectedExactIdentity::Object(identity) => Some((&row.structural_node, identity)),
                SelectedExactIdentity::Record(_)
                | SelectedExactIdentity::Union(_)
                | SelectedExactIdentity::DeclaredUnit(_) => None,
            })
            .collect();
        let mut invariants = Vec::with_capacity(forms.len());
        for form in forms.iter() {
            let row = form.row;
            let Some(CheckedNodeOwner::Model { identity, .. }) = owners.get(&row.owner).copied()
            else {
                return Err(fault("type-invariant-owner-is-a-model-node").into());
            };
            let clause_identity = match form.clause.get("identity").map(|node| node.node()) {
                Some(Node::String(text)) => text,
                _ => return Err(fault("type-invariant-clause-has-an-identity").into()),
            };
            let mut applies_to = Vec::with_capacity(row.applies_to.len());
            for id in &row.applies_to {
                applies_to.push(match package.node_kind(id) {
                    Some(CheckedNodeKind::Model(
                        ModelForm::RecordValueType | ModelForm::EventType,
                    )) => TypeSlot::Composite(key(id)?),
                    Some(CheckedNodeKind::Model(
                        ModelForm::ObjectType | ModelForm::Process | ModelForm::StateMachine,
                    )) => TypeSlot::Object(
                        (*objects
                            .get(id)
                            .ok_or_else(|| fault("type-invariant-object-has-an-identity"))?)
                        .clone(),
                    ),
                    _ => return Err(fault("type-invariant-applies-to-a-model-type").into()),
                });
            }
            let clause = DeclarationKey {
                package: identity.to_string(),
                node: clause_identity.to_owned(),
            };
            let body = key(&row.body)?;
            let receiver = key(&row.self_parameter)?;
            let projection = walker
                .project_term(
                    &body,
                    std::slice::from_ref(&receiver),
                    ExpressionOwner::TypeDeclaration {
                        name: fsl_semantics::check::type_invariant_site(&clause),
                    },
                )
                .map_err(walk_failure)?;
            if projection
                .has_unrepresented_types(world.types(), bounds, storage)
                .map_err(crate::BareSelectionFailure::stopped(
                    "bare-type-representation",
                ))?
            {
                return Err(BareSelectionFailure::Unsupported(Box::new(
                    UnsupportedView::missing_type(package.name(), body),
                ))
                .into());
            }
            invariants.push(BareTypeInvariant {
                clause,
                applies_to,
                reads_self: projection.local_slot(&receiver) == Some(0),
                projection,
            });
        }
        Ok(invariants)
    }
}
