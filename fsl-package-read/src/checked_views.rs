// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-515 (TC-1310): the checked predicate and the temporal subject, read as
//! views over an admitted [`filament_contract_model::CheckedPackageV2`].
//!
//! Each view borrows the package it was read from, has no public
//! constructor and no method that evaluates a term. It is a function of the
//! package alone: the clause's identity triple, `over` node, profile, clock,
//! activation, captures, operators and `holds` operands are read from the
//! nodes FR-337 emits through the package's public surface, with no document,
//! digest or schema bytes in between. A caller resolves any returned node id
//! with [`filament_contract_model::CheckedPackageV2::term`].

mod graph;
mod hyper;
mod mapping;
#[cfg(not(feature = "test-support"))]
pub(crate) mod predicate;
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub mod predicate;
mod subject;

pub use hyper::BareHyperTerm;
pub(crate) use subject::formula_graph_with_predicates;
#[cfg(not(feature = "test-support"))]
pub(crate) use subject::{ClauseBodies, ClauseBodyRefusal};
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use subject::{ClauseBodies, ClauseBody, ClauseBodyRefusal};

pub use crate::protocol_occurrence::SubjectKind;
pub use mapping::{
    mapping_support, support_of, AuthenticatedSelection, Classification, Closure,
    DirectionPresence, IntervalExtent, MappingRefusal, Retained, Support, Target, Unmatched,
    OUTSTANDING_PREMISES,
};
pub use predicate::{
    checked_predicate, instance_bound_atoms, CheckedPredicateView, PredicateKind,
    PredicateSelection,
};
#[cfg(all(test, not(feature = "test-support")))]
pub(crate) use subject::temporal_subject_within;
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub use subject::temporal_subject_within;
pub use subject::{
    activation_relation, temporal_subject, ActivationArgument, ArenaHandle, ClauseOccurrence,
    FormulaNodeUse, FormulaOperation, OperatorDirection, OperatorUse, TemporalSubjectView,
    FORMULA_VISITS,
};

use crate::{OccurrenceRefusal, RuntimeBindingRequirement};

/// The runtime subject kinds and their protocol declarations in `package`.
///
/// This is a projection of the checked package's protocol occurrence
/// schemas. It returns each requirement with its subject kind, subject node,
/// and protocol scope; it does not create runtime identities or observations.
pub fn subject_kinds(
    package: &filament_contract_model::CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<RuntimeBindingRequirement>, OccurrenceRefusal> {
    Ok(crate::protocol_occurrence_schemas_from_read(package, bounds, storage)?
        .into_iter()
        .flat_map(|protocol| protocol.requirements)
        .collect())
}

/// Why a view was not read: a closed set, so a caller branches on the
/// variant. No refusal returns a partial view.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ViewRefusal {
    /// The clause node is absent, is not a `temporal`/`temporal_clause` node
    /// that is a clause root, or does not carry the node facts FR-337 states
    /// (FR-337's `clause-root-unresolved`).
    #[error("the node names no temporal clause of the package")]
    UnresolvedClause,
    /// The selected leaf is reachable from neither the clause's formula root
    /// nor its activation guard.
    #[error("the leaf is not a term of the clause")]
    LeafNotInClause,
    /// The leaf is a term of the clause and the package source map holds no
    /// entry for it.
    #[error("the leaf has no source map entry")]
    LeafHasNoSource,
    /// The clause's formula, read once per use of each shared node, exceeds
    /// the separate `FORMULA_VISITS` bound, independent of caller settings.
    #[error("the clause formula expands past the work budget")]
    FormulaTooLarge,
    /// The selected leaf's semantic type is not the `boolean` node.
    #[error("the leaf is not a Boolean term")]
    LeafNotBoolean,
    /// The occurrence key names no occurrence the view's declaration holds
    /// (FR-515-AC-30).
    #[error("the occurrence is not declared by the view")]
    OccurrenceNotDeclared,
    /// The arena handle is no handle the view's relation declares
    /// (FR-515-AC-30).
    #[error("the arena handle is not declared by the view")]
    ArenaHandleNotDeclared,
}
