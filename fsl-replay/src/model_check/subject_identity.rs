// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-336 Outputs (ADR-013 O-09): the identity projection of a model
//! subject.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::key::DeclarationKey;
use filament_exact::Integer;
use filament_semantic_value::bound::DomainKey;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::ModelSimulationRequest;
use fsl_foundation::bound::{DomainKind, FiniteBound, ProofBound};
use ix_trace_rs::implements;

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
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct SubjectIdentity {
    initial: BTreeSet<InitialState>,
    universes: BTreeMap<DeclarationKey, Vec<String>>,
    packages: BTreeSet<String>,
    proof_bounds: BTreeSet<BoundKey>,
}

/// A finite bound in an orderable form, so the identity's set of proof
/// bounds is ordered and hashes without depending on listing order.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Bound {
    Cardinality(u64),
    IntegerRange(Integer, Integer),
    Depth(u64),
    Variants(Vec<String>),
}

/// One proof bound: its domain, its kind and its finite bound.
type BoundKey = (DomainKey, Option<DomainKind>, Bound);

fn bound_key(bound: &ProofBound) -> BoundKey {
    let finite = match bound.bound() {
        FiniteBound::Cardinality { maximum } => Bound::Cardinality(*maximum),
        FiniteBound::IntegerRange(range) => {
            Bound::IntegerRange(range.lower().clone(), range.upper().clone())
        }
        FiniteBound::Depth { maximum } => Bound::Depth(maximum.get()),
        FiniteBound::Variants { members } => Bound::Variants(members.clone()),
    };
    (bound.domain().clone(), bound.kind(), finite)
}

impl SubjectIdentity {
    /// The identity of `subject`.
    #[implements("FR-336-AC-6")]
    pub fn of(subject: &ModelSubject<'_>) -> Self {
        Self::of_parts(&subject.simulation, &subject.proof_bounds)
    }

    /// Whether `simulation` replays this subject: the same initial states,
    /// universes and domain packages. Proof bounds are no replay input.
    pub(crate) fn is_replayed_by(&self, simulation: &ModelSimulationRequest<'_>) -> bool {
        let replayed = Self::of_parts(simulation, &[]);
        self.initial == replayed.initial
            && self.universes == replayed.universes
            && self.packages == replayed.packages
    }

    fn of_parts(simulation: &ModelSimulationRequest<'_>, proof_bounds: &[ProofBound]) -> Self {
        let mut universes: BTreeMap<DeclarationKey, Vec<String>> = BTreeMap::new();
        for universe in &simulation.universes {
            universes
                .entry(universe.population.clone())
                .or_default()
                .extend(universe.keys.iter().cloned());
        }
        Self {
            initial: simulation
                .initial
                .iter()
                .map(|document| (document.authority.clone(), document.identity.clone()))
                .collect(),
            universes,
            packages: simulation
                .input
                .model_selections
                .iter()
                .map(|selection| selection.identity.clone())
                .collect(),
            proof_bounds: proof_bounds.iter().map(bound_key).collect(),
        }
    }

    /// The keys of `population`'s universe, in their listed order; `None`
    /// when the subject supplies none.
    pub fn universe(&self, population: &DeclarationKey) -> Option<&[String]> {
        self.universes.get(population).map(Vec::as_slice)
    }
}
