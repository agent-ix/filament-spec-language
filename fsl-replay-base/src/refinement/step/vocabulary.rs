// SPDX-License-Identifier: AGPL-3.0-or-later
//! The position and step values of a refinement check (FR-141, FR-148). The
//! checks that read and build them stay at the certificate rank.

use filament_semantic_value::catalog::InternalFault;
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::simulation::ExpansionFailure;
use fsl_semantics::model::state::ModelState;

use crate::certificate::simulation::vocabulary::{ConcreteTransition, ProtocolCandidate};
use crate::model_check::counterexample::RefinementFailure;
use crate::refinement::history::vocabulary::HistoryValues;

/// A concrete state with its history values and the abstract states it
/// stands for (FR-141 `RefinementPosition`). Without hidden fields the
/// abstract side is the one state the mapping gives; with them it is the
/// AX-2 candidate set.
#[derive(Debug)]
pub struct RefinementPosition {
    /// The concrete state.
    pub concrete: ModelState,
    /// Full protocol configuration, when the concrete model is a protocol projection.
    pub concrete_protocol: Option<ProtocolCandidate>,
    /// The refinement's history values at it (FR-138).
    pub history: HistoryValues,
    /// The abstract states, sorted by state key.
    pub abstract_states: Vec<ModelState>,
    /// Physical abstract clock block for each candidate ordinal. Several
    /// ordinals may share a block only when their clock valuations are equal
    /// throughout the current zone.
    pub candidate_clock_blocks: Vec<usize>,
    /// The protocol control states of an abstract protocol subject (FR-148).
    /// Empty for a model subject.
    pub abstract_protocol_states: Vec<ProtocolCandidate>,
}

impl RefinementPosition {
    /// A bounded copy of the position: its history values are copied
    /// under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The kernel stop of a history value copy.
    pub fn copy_within(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            concrete: self.concrete.clone(),
            concrete_protocol: self.concrete_protocol.clone(),
            history: self.history.copy_within(bounds, storage)?,
            abstract_states: self.abstract_states.clone(),
            candidate_clock_blocks: self.candidate_clock_blocks.clone(),
            abstract_protocol_states: self.abstract_protocol_states.clone(),
        })
    }

    /// The number of physically distinct abstract clock blocks.
    pub fn candidate_clock_block_count(&self) -> usize {
        self.candidate_clock_blocks
            .iter()
            .copied()
            .max()
            .map_or(0, |last| last + 1)
    }

    /// The physical block for one candidate ordinal.
    pub fn candidate_clock_block(&self, ordinal: usize) -> Option<usize> {
        self.candidate_clock_blocks.get(ordinal).copied()
    }

    /// Canonical physical-block layout after retaining candidate ordinals.
    pub fn candidate_clock_blocks_for(&self, ordinals: &[usize]) -> Vec<usize> {
        let mut remap = std::collections::BTreeMap::new();
        ordinals
            .iter()
            .map(|&ordinal| {
                let block = self.candidate_clock_blocks[ordinal];
                let next = remap.len();
                *remap.entry(block).or_insert(next)
            })
            .collect()
    }

    /// Existing physical blocks referenced by retained candidate ordinals,
    /// unique in candidate order.
    pub fn candidate_clock_source_blocks_for(&self, ordinals: &[usize]) -> Vec<usize> {
        let mut selected = Vec::new();
        for &ordinal in ordinals {
            let block = self.candidate_clock_blocks[ordinal];
            if !selected.contains(&block) {
                selected.push(block);
            }
        }
        selected
    }
}

/// One concrete step to decide: where it ends and what it did.
#[derive(Clone, Copy, Debug)]
pub struct ConcreteStep<'s> {
    /// The index of the step's post-state in the behaviour.
    pub position: u64,
    /// The transition identity; `None` is the concrete terminal stutter step
    /// (ADR-018 SM-4), which is a `stutter` step whatever rows the
    /// refinement has (RS-6).
    pub transition: Option<&'s ConcreteTransition>,
    /// The post-state, with the effect of the step that reached it.
    pub post: &'s ModelSimState,
}

/// FR-148/FR-379's refusal-set and terminal-success checks at one reachable
/// product state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProtocolStateRelation {
    /// Both relation checks were decided; `failure` is the first failure in
    /// FR-379 precedence order, if any.
    Decided {
        /// The first failure in FR-379 precedence order, if any.
        failure: Option<RefinementFailure>,
        /// Abstract successors expanded while checking the relation.
        expanded: u64,
    },
    /// An admitted subject reported `ContractUndetermined` while the checks
    /// were deriving enabledness or terminal success.
    Undetermined {
        /// Abstract successors expanded before the undecided finding.
        expanded: u64,
    },
}

/// A product relation check stopped on an evaluator stop or an established
/// invariant failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProtocolRelationError {
    /// A checked predicate or bounded protocol expansion stopped.
    Expansion(ExpansionFailure),
    /// An admitted identity or encoding invariant failed.
    Fault(InternalFault),
}
