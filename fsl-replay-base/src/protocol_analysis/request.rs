// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared typed protocol-analysis requests retained across producer and settlement.

use std::collections::BTreeSet;

use filament_contract_model::CheckedNodeId;
use fsl_eval::model_subject::ProtocolSubject;

use crate::proof_result::protocol_key::{BoundsDraft, ProjectionBoundsDraft};
use crate::protocol_analysis::artifact::vocabulary::AssessedRootDraft;
use crate::protocol_analysis::structure::vocabulary::RunBudget;

/// A projection request (PA-5). Key members are optional so that the key
/// builder names the first absent one (PA-13); premises (a) and (b) are
/// read from the package (PA-6).
#[derive(Clone, Debug)]
pub struct ProjectionRequest {
    /// The `protocol_clause` node.
    pub protocol: CheckedNodeId,
    /// The FR-288 qualified definition key.
    pub definition_key: Option<String>,
    /// The role node to project onto.
    pub role: CheckedNodeId,
    /// The profile word.
    pub profile: Option<String>,
    /// The bounds.
    pub bounds: Option<ProjectionBoundsDraft>,
    /// The claim's assessed-subject root (FR-574); not a key member.
    pub assessed_root: Option<AssessedRootDraft>,
    /// The run limits (PA-14); not key members.
    pub budget: RunBudget,
}

/// A realizability request (PA-5). Key members are optional so that the key
/// builder names the first absent one (PA-13).
pub struct RealizabilityRequest<'a> {
    /// The `protocol_clause` node.
    pub protocol: CheckedNodeId,
    /// The protocol subject whose `fsl-eval` system is the arena.
    pub subject: ProtocolSubject<'a>,
    /// The FR-288 qualified definition key.
    pub definition_key: Option<String>,
    /// The strategy profile.
    pub strategy_profile: Option<String>,
    /// Premise group (c): the member, then the value (`None` is "not
    /// stated").
    pub role_knowledge: Option<Option<BTreeSet<String>>>,
    /// Premise group (d), as `role_knowledge`.
    pub environment: Option<Option<BTreeSet<String>>>,
    /// The bounds.
    pub bounds: Option<BoundsDraft>,
    /// The claim's assessed-subject root (FR-574); not a key member.
    pub assessed_root: Option<AssessedRootDraft>,
    /// The run limits (PA-14); not key members.
    pub budget: RunBudget,
}
