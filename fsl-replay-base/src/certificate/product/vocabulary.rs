// SPDX-License-Identifier: AGPL-3.0-or-later
//! The evidence a hyper product certificate is checked against (ADR-039
//! rank 0). The product graph and its checks stay in the parent module.

use filament_checked::model::hyper::{CheckedHyperClause, CopyGroup};
use filament_exact::Cancel;
use fsl_eval::automaton::PropertyAutomaton;
use fsl_eval::hyper::{HyperFinding, HyperTransition, ParameterBinding, Property};
use fsl_eval::simulation::model::ModelSystem;

use crate::model_check::outcome::ProductStateKey;

/// One retained product member, its canonical key, property summary and findings.
pub type HyperProductMember = (ProductStateKey, Property, Vec<HyperFinding>);

/// The retained graph and checked inputs from which the engine writes evidence.
pub struct ProductEvidence<'a, 's> {
    /// The hyper clause whose product was explored.
    pub clause: &'a CheckedHyperClause,
    /// One admitted model system for each trace variable.
    pub systems: &'a [&'a ModelSystem<'s>],
    /// The object parameter binding of this product.
    pub instance: &'a [ParameterBinding],
    /// Product states and findings, in canonical discovery order.
    pub members: &'a [HyperProductMember],
    /// Retained edges by source and target discovery index.
    pub edges: &'a [(usize, usize, HyperTransition)],
    /// The product's already translated property automaton.
    pub automaton: &'a PropertyAutomaton,
    /// The applied copy group, if any.
    pub reduction: Option<CopyGroup>,
    /// Cancellation of certificate production.
    pub cancel: &'a Cancel,
}
