// SPDX-License-Identifier: AGPL-3.0-or-later
//! The ownerless model declaration denoted by authenticated context candidates.

use crate::wire_id::{StructuralKeyMaterializationError, StructuralKeys, WireIdError};
use filament_contract_model::{
    NativeJoinBudget, NativeJoinLocus, SelectedExactDeclarationRow, SelectedExactIdentity,
};
use filament_exact::{EffectiveId, NodeKey};
use ix_trace_rs::implements;

use crate::native_row::{self, NativeLedger, NativeRowError};
use crate::{BarePackage, BareSelectionFailure, OwnedNodeRef};

/// Equal model declaration facts may be retained by several component
/// libraries. This projection assigns no library owner to their common value.
#[derive(Debug, Eq, PartialEq)]
pub struct CompositionModelContext<'a> {
    document: &'a str,
    identity: &'a EffectiveId,
    node: NodeKey,
}

/// Joined model facts and their key resolved under the caller's execution bounds.
pub struct BoundedCompositionModelContext<'a> {
    document: &'a str,
    identity: &'a EffectiveId,
    node: NodeKey,
}

impl BoundedCompositionModelContext<'_> {
    /// The selected domain document from the authenticated joining row.
    pub fn selected_document(&self) -> &str {
        self.document
    }

    /// The selected effective object identity.
    pub fn identity(&self) -> &EffectiveId {
        self.identity
    }

    /// The structural declaration identity materialized under the caller's bounds.
    pub fn node(&self) -> &NodeKey {
        &self.node
    }
}
impl CompositionModelContext<'_> {
    /// The actual selected domain document from the authenticated joining row.
    pub fn selected_document(&self) -> &str {
        self.document
    }
    /// The actual selected effective object identity.
    pub fn identity(&self) -> &EffectiveId {
        self.identity
    }
    /// The document-independent structural declaration identity.
    pub fn node(&self) -> &NodeKey {
        &self.node
    }
}

/// A model context is absent or conflicting; no library is chosen as fallback.
#[derive(Debug, thiserror::Error)]
pub enum CompositionModelContextRefusal {
    /// No retained authenticated view matches a candidate's admission owner.
    #[error("the context's admitted owner is not retained")]
    MissingOwner,
    /// Several retained views match the same admission owner.
    #[error("the context's admission owner has duplicate retained views")]
    DuplicateOwner,
    /// The actual owning view's identity witness is unavailable or refused.
    #[error("the context identity witness refused: {0:?}")]
    Selection(BareSelectionFailure),
    /// No authenticated object declaration row matches the target.
    #[error("the context has no joined object declaration")]
    MissingObject,
    /// A supposedly keyed declaration witness holds several matching rows.
    #[error("the context has duplicate joined declaration rows")]
    DuplicateDeclaration,
    /// Candidate domain, effective or structural identities disagree.
    #[error("authenticated context candidates denote different model declarations")]
    ConflictingContexts,
    /// The original native allowance refused a read or copy.
    #[error(transparent)]
    Native(#[from] NativeRowError),
    /// A structural identity violates the existing key policy.
    #[error(transparent)]
    Structural(#[from] WireIdError),
    /// A prepaid container could not reserve its storage.
    #[error(transparent)]
    Allocation(#[from] std::collections::TryReserveError),
}

impl<'p> BarePackage<'p> {
    /// Resolve authenticated model targets as one semantic context.
    /// Each owner and declaration row is visited under `bounds`; the result
    /// borrows its witness rows and owns the bounded structural key.
    #[implements("FR-940-AC-65", "FR-1051-AC-43")]
    pub fn model_context_bounded<'a>(
        &'a self,
        candidates: &[OwnedNodeRef<'p>],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BoundedCompositionModelContext<'a>, CompositionModelContextRefusal> {
        let locus = NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "composition_model_context",
        };
        let stopped = |stop| CompositionModelContextRefusal::Native(NativeRowError::stopped(stop, locus));
        bounds.poll().map_err(stopped)?;
        let mut keys = StructuralKeys::default();
        let mut common: Option<BoundedCompositionModelContext<'a>> = None;
        for candidate in candidates {
            bounds.poll().map_err(stopped)?;
            let mut selected_owner = None;
            for view in std::iter::once(self).chain(self.dependency_views()) {
                bounds.poll().map_err(stopped)?;
                if view.package().admission_binding() == candidate.owner().admission_binding() {
                    if selected_owner.is_some() {
                        return Err(CompositionModelContextRefusal::DuplicateOwner);
                    }
                    selected_owner = Some(view);
                }
            }
            let owner = selected_owner.ok_or(CompositionModelContextRefusal::MissingOwner)?;
            let (_, identities) = owner
                .witness()
                .map_err(CompositionModelContextRefusal::Selection)?;
            bounds.poll().map_err(stopped)?;
            let structural = owner
                .package()
                .structural_key(candidate.node())
                .ok_or(CompositionModelContextRefusal::MissingObject)?;
            let mut found = None;
            for row in identities.declaration_rows() {
                bounds.poll().map_err(stopped)?;
                if row.structural_node == *structural {
                    if found.is_some() {
                        return Err(CompositionModelContextRefusal::DuplicateDeclaration);
                    }
                    found = Some(row);
                }
            }
            let row = found.ok_or(CompositionModelContextRefusal::MissingObject)?;
            let SelectedExactIdentity::Object(identity) = &row.exact_identity else {
                return Err(CompositionModelContextRefusal::MissingObject);
            };
            let selected = BoundedCompositionModelContext {
                document: &row.selected_document,
                identity,
                node: keys.key(&row.structural_node, bounds, storage).map_err(|error| match error {
                    WireIdError::Stopped(stop) => stopped(stop),
                    error => error.into(),
                })?,
            };
            if let Some(previous) = &common {
                if !bounded_equal_text(previous.document, selected.document, bounds)
                    .map_err(stopped)?
                    || !bounded_equal_effective(previous.identity, selected.identity, bounds)
                        .map_err(stopped)?
                    || previous.node != selected.node
                {
                    return Err(CompositionModelContextRefusal::ConflictingContexts);
                }
            } else {
                common = Some(selected);
            }
        }
        common.ok_or(CompositionModelContextRefusal::MissingObject)
    }

    /// Project authenticated owner-bound model targets to one common semantic
    /// context. Every actual candidate is inspected. Equal facts collapse
    /// regardless of candidate order; missing or differing facts refuse.
    ///
    /// This also binds a component's single subject to its actual selected
    /// document, without deriving a model name from a node's package spelling.
    ///
    /// # Errors
    /// Preserves identity-witness refusal and the caller's original native
    /// first-unpaid kind, attempted amount, configured bound and locus.
    pub fn model_context_with_budget<'a>(
        &'a self,
        candidates: &[OwnedNodeRef<'p>],
        native: &mut NativeJoinBudget,
    ) -> Result<CompositionModelContext<'a>, CompositionModelContextRefusal> {
        let mut ledger = NativeLedger::of(&*native)
            .map_err(crate::row_ledger::stopped("composition_model_context"))?;
        let budget = &mut ledger;
        let locus = native_row::start(budget, "composition_model_context")?;
        native_row::work(budget, locus, 1)?;
        native_row::items(budget, locus, candidates.len())?;
        let mut rows = Vec::new();
        rows.try_reserve_exact(candidates.len())?;
        for candidate in candidates {
            let mut owner = None;
            for view in std::iter::once(self).chain(self.dependency_views()) {
                native_row::work(budget, locus, 1)?;
                if view.package().admission_binding() == candidate.owner().admission_binding() {
                    if owner.is_some() {
                        return Err(CompositionModelContextRefusal::DuplicateOwner);
                    }
                    owner = Some(view);
                }
            }
            let owner = owner.ok_or(CompositionModelContextRefusal::MissingOwner)?;
            let (_, identities) = owner
                .witness()
                .map_err(CompositionModelContextRefusal::Selection)?;
            native_row::work(budget, locus, 1)?;
            let structural = owner
                .package()
                .structural_key(candidate.node())
                .ok_or(CompositionModelContextRefusal::MissingObject)?;
            let mut found = None;
            // declaration_rows is keyed uniquely by structural node identity in
            // the admitted witness. Keep the duplicate guard for this boundary.
            for row in identities.declaration_rows() {
                native_row::work(budget, locus, 1)?;
                if row.structural_node == *structural {
                    if found.is_some() {
                        return Err(CompositionModelContextRefusal::DuplicateDeclaration);
                    }
                    found = Some(row);
                }
            }
            rows.push(found.ok_or(CompositionModelContextRefusal::MissingObject)?);
        }
        drop(ledger);
        common_rows(&rows, native, locus)
    }
}

fn bounded_equal_text(
    left: &str,
    right: &str,
    bounds: &filament_exact::Bounds,
) -> Result<bool, filament_exact::Stop> {
    let (mut left, mut right) = (left.bytes(), right.bytes());
    loop {
        bounds.poll()?;
        match (left.next(), right.next()) {
            (Some(a), Some(b)) if a == b => {}
            (None, None) => return Ok(true),
            _ => return Ok(false),
        }
    }
}

fn bounded_equal_effective(
    left: &EffectiveId,
    right: &EffectiveId,
    bounds: &filament_exact::Bounds,
) -> Result<bool, filament_exact::Stop> {
    let (mut left, mut right) = (left.owner_chain().iter(), right.owner_chain().iter());
    loop {
        bounds.poll()?;
        match (left.next(), right.next()) {
            (Some(a), Some(b)) => {
                if !bounded_equal_text(a.package(), b.package(), bounds)?
                    || !bounded_equal_text(a.node(), b.node(), bounds)?
                {
                    return Ok(false);
                }
            }
            (None, None) => return Ok(true),
            _ => return Ok(false),
        }
    }
}

fn equal_text(
    left: &str,
    right: &str,
    budget: &mut NativeLedger<'_>,
    locus: NativeJoinLocus,
) -> Result<bool, NativeRowError> {
    let (mut left, mut right) = (left.bytes(), right.bytes());
    loop {
        native_row::work(budget, locus, 1)?;
        match (left.next(), right.next()) {
            (Some(a), Some(b)) if a == b => {}
            (None, None) => return Ok(true),
            _ => return Ok(false),
        }
    }
}
fn equal_effective(
    left: &EffectiveId,
    right: &EffectiveId,
    budget: &mut NativeLedger<'_>,
    locus: NativeJoinLocus,
) -> Result<bool, NativeRowError> {
    let (mut left, mut right) = (left.owner_chain().iter(), right.owner_chain().iter());
    loop {
        native_row::work(budget, locus, 1)?;
        match (left.next(), right.next()) {
            (Some(a), Some(b)) => {
                if !equal_text(a.package(), b.package(), budget, locus)?
                    || !equal_text(a.node(), b.node(), budget, locus)?
                {
                    return Ok(false);
                }
            }
            (None, None) => return Ok(true),
            _ => return Ok(false),
        }
    }
}
fn common_rows_impl<'a>(
    rows: &[&'a SelectedExactDeclarationRow],
    owner: &NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<CompositionModelContext<'a>, CompositionModelContextRefusal> {
    let mut ledger =
        NativeLedger::of(owner).map_err(|stop| NativeRowError::stopped(stop, locus))?;
    let budget = &mut ledger;
    let mut keys = StructuralKeys::default();
    let mut common: Option<CompositionModelContext<'a>> = None;
    for row in rows {
        native_row::work(budget, locus, 1)?;
        let SelectedExactIdentity::Object(identity) = &row.exact_identity else {
            return Err(CompositionModelContextRefusal::MissingObject);
        };
        let node = match keys.try_key(&row.structural_node, owner, locus) {
            Ok(node) => node,
            Err(StructuralKeyMaterializationError::Wire(error)) => return Err(error.into()),
            Err(StructuralKeyMaterializationError::Stopped { stop, locus }) => {
                return Err(NativeRowError::stopped(stop, locus).into());
            }
            Err(StructuralKeyMaterializationError::Allocation(error)) => return Err(error.into()),
        };
        if let Some(common) = &common {
            if !equal_text(common.document, &row.selected_document, budget, locus)?
                || !equal_effective(common.identity, identity, budget, locus)?
            {
                return Err(CompositionModelContextRefusal::ConflictingContexts);
            }
            native_row::work(budget, locus, 1)?;
            if common.node != node {
                return Err(CompositionModelContextRefusal::ConflictingContexts);
            }
        } else {
            common = Some(CompositionModelContext {
                document: &row.selected_document,
                identity,
                node,
            });
        }
    }
    common.ok_or(CompositionModelContextRefusal::MissingObject)
}

#[cfg(not(feature = "test-support"))]
pub(crate) fn common_rows<'a>(
    rows: &[&'a SelectedExactDeclarationRow],
    owner: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<CompositionModelContext<'a>, CompositionModelContextRefusal> {
    common_rows_impl(rows, owner, locus)
}

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn common_rows<'a>(
    rows: &[&'a SelectedExactDeclarationRow],
    owner: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<CompositionModelContext<'a>, CompositionModelContextRefusal> {
    common_rows_impl(rows, owner, locus)
}
