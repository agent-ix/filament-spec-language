// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-149's stored simulation certificate, which an engine writes and the
//! checker reads. Nothing here checks a certificate.

use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::StateKey;

use crate::refinement::failure::vocabulary::Taken;

/// One position of a simulation certificate: a product state EN-1 stored.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertifiedPosition {
    /// The concrete state's canonical key.
    pub concrete: StateKey,
    /// The refinement's history values at it, as their typed canonical key
    /// (FSpec FR-378's encoding): two positions with one concrete state and
    /// different history are different positions.
    pub history: Vec<u8>,
    /// The abstract states it stands for, as canonical keys, in the order
    /// `check_step` gives them.
    pub abstract_states: Vec<StateKey>,
    /// The timed abstract clock-block keys, one per candidate and in the
    /// same order; absent for an untimed abstract model.
    pub candidate_blocks: Option<Vec<StateKey>>,
    /// Physical clock block ordinal for each abstract candidate ordinal.
    /// Multiple candidates may alias only when the checked zone proves the
    /// corresponding clock valuations equal.
    pub candidate_clock_blocks: Option<Vec<usize>>,
}

impl CertifiedPosition {
    /// Number of distinct physical clock blocks in this position.
    pub fn candidate_clock_block_count(&self) -> usize {
        self.candidate_clock_blocks
            .as_ref()
            .and_then(|blocks| blocks.iter().copied().max())
            .map_or(0, |last| last + 1)
    }
}

/// One edge a simulation certificate retains.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertifiedEdge {
    /// The concrete transition; `None` is the terminal stutter step of a
    /// state with no successor (ADR-018 SM-4).
    pub transition: Option<ModelTransition>,
    /// The index of the post position in `positions`.
    pub post: u64,
    /// What `check_step` returned for the edge.
    pub taken: Taken,
}

/// FR-149's simulation certificate of one refinement item.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SimulationCertificate {
    /// The refinement's declared name.
    pub refinement: String,
    /// Every stored product position, in the order EN-1 stored them.
    pub positions: Vec<CertifiedPosition>,
    /// The position of each concrete initial state, in the order of the
    /// subject's initial states.
    pub initial: Vec<u64>,
    /// The edges out of each position, in FR-120's canonical order.
    pub successors: Vec<Vec<CertifiedEdge>>,
}
