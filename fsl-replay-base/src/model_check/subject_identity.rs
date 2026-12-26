// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-336 Outputs (ADR-013 O-09): the identity projection of a model
//! subject.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::key::DeclarationKey;
use filament_exact::Integer;
use filament_semantic_value::bound::DomainKey;
use fsl_eval::model_subject::ModelSubject;
use fsl_foundation::bound::{DomainKind, FiniteBound, ProofBound};
use ix_trace_rs::implements;

mod settlement_scope;
pub use settlement_scope::{project_settlement_scope, ScopeProjectionError};

/// An initial state's document, as the identity reads it: the four source
/// labels.
type InitialState = (String, String);

/// The identity projection of a [`ModelSubject`] (ADR-013 O-09, FR-336): what
/// a verdict over the subject holds for.
///
/// It is the initial states, each population's universe, the identities of
/// the domain packages the package's model selections name, and the proof
/// bounds. A universe's key order is part of the identity (FSpec FR-475); the
/// order of the initial states and of the proof bounds is immaterial. The
/// expansion limits, the evaluation meter,
/// the observation and normalization limits and the snapshot provision decide
/// whether a run finishes or reads, not what a finished run holds, so they
/// are no part of it.
#[derive(Debug, Default, Eq, Hash, PartialEq)]
pub struct SubjectIdentity {
    initial: BTreeSet<InitialState>,
    universes: BTreeMap<DeclarationKey, Vec<String>>,
    packages: BTreeSet<String>,
    // Sorted and deduplicated: a set of proof bounds in canonical order.
    proof_bounds: Vec<BoundKey>,
}

/// A finite bound in an orderable form, so the identity's set of proof
/// bounds is ordered and hashes without depending on listing order.
#[derive(Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Bound {
    Cardinality(u64),
    IntegerRange(Integer, Integer),
    Depth(u64),
    Variants(Vec<String>),
}

/// One proof bound: its domain, its kind and its finite bound.
type BoundKey = (DomainKey, Option<DomainKind>, Bound);

fn bound_key(
    bound: &ProofBound,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<BoundKey, filament_exact::Stop> {
    let finite = match bound.bound() {
        FiniteBound::Cardinality { maximum } => Bound::Cardinality(*maximum),
        FiniteBound::IntegerRange(range) => {
            Bound::IntegerRange(
                range.lower().checked_copy(bounds, storage)?,
                range.upper().checked_copy(bounds, storage)?,
            )
        }
        FiniteBound::Depth { maximum } => Bound::Depth(maximum.get()),
        FiniteBound::Variants { members } => Bound::Variants(members.clone()),
    };
    Ok((bound.domain().clone(), bound.kind(), finite))
}

impl SubjectIdentity {
    /// The identity of `subject`, its proof bounds copied under the caller's
    /// bounds.
    ///
    /// # Errors
    /// The kernel stop copying a proof bound.
    #[implements("FR-336-AC-6")]
    pub fn of(
        subject: &ModelSubject<'_>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let mut proof_bounds = Vec::with_capacity(subject.proof_bounds.len());
        for bound in &subject.proof_bounds {
            proof_bounds.push(bound_key(bound, bounds, storage)?);
        }
        proof_bounds.sort();
        proof_bounds.dedup();
        let mut universes: BTreeMap<DeclarationKey, Vec<String>> = BTreeMap::new();
        for universe in &subject.simulation.universes {
            universes
                .entry(universe.population.clone())
                .or_default()
                .extend(universe.keys.iter().cloned());
        }
        Ok(Self {
            initial: subject
                .simulation
                .initial
                .iter()
                .map(|document| (document.authority.clone(), document.identity.clone()))
                .collect(),
            universes,
            packages: subject
                .simulation
                .input
                .model_selections
                .iter()
                .map(|selection| selection.identity.clone())
                .collect(),
            proof_bounds,
        })
    }
    /// The keys of `population`'s universe, in their listed order; `None`
    /// when the subject supplies none.
    pub fn universe(&self, population: &DeclarationKey) -> Option<&[String]> {
        self.universes.get(population).map(Vec::as_slice)
    }
}

use super::identity::SubjectIdentityExt;

impl SubjectIdentityExt for SubjectIdentity {
    fn initial_labels(&self) -> &BTreeSet<InitialState> {
        &self.initial
    }
    fn universes(&self) -> &BTreeMap<DeclarationKey, Vec<String>> {
        &self.universes
    }
    fn packages(&self) -> &BTreeSet<String> {
        &self.packages
    }
}
