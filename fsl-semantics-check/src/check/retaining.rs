// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the stages of `PackageDeclarations::check_retaining_protocols`
//! share. Each stage has a module, and takes the earlier stages' outputs as
//! values.

use super::*;

pub(super) mod admission;
pub(super) mod assembly;
pub(super) mod claim_drafts;
pub(super) mod clauses;
pub(super) mod environment;
pub(super) mod functions;
mod graph_parts;
pub(super) mod lowering;
pub(super) mod protocols;
pub(super) mod records;
use super::stage_exec::StageExec;

/// What the pass does once a protocol declaration's own checks refuse.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ProtocolRefusals {
    /// End the check after the refinements and report the refusals found so
    /// far, since the later stages would only add consequences of the
    /// refusal (an unkeyed reference to the protocol, a work budget it
    /// already spent).
    StopAfterRefinements,
    /// Run the later stages past the refused protocol, so the other
    /// protocols keep their results (FR-383).
    KeepIndependent(StateClauseRefusals),
}

/// What the pass does when the only refusals ahead of the protocol clauses
/// are refused state clauses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StateClauseRefusals {
    /// End the check with them.
    Refuse,
    /// Keep them on the unit and check the protocol clauses anyway.
    KeepOnUnit,
}

/// What a check was asked to do. Every stage reads it; none changes it.
pub(super) struct CheckRun<'a> {
    pub(super) mode: CheckMode,
    pub(super) limits: CheckingLimits,
    pub(super) cancel: Cancel,
    pub(super) reward_evaluator: &'a dyn RewardEvaluator,
    pub(super) policy: ProtocolRefusals,
    pub(super) execution: Option<(
        &'a filament_exact::Bounds,
        &'a filament_exact::StorageBudget,
    )>,
}

impl CheckRun<'_> {
    /// The context of the checking stage: its value limits, cancellation and
    /// discrete work count.
    pub(super) fn stage_exec(&self) -> StageExec {
        match self.execution {
            Some((bounds, storage)) => {
                StageExec::checking_in_context(&self.limits, bounds, storage)
            }
            None => StageExec::checking(&self.limits, self.cancel.clone()),
        }
    }
}

/// The work, node and diagnostic accounting the typing stages draw on. The
/// Functions stage opens it; later stages charge the same one.
pub(super) struct Budget {
    /// The checking stage's context.
    pub(super) contract_exec: StageExec,
    pub(super) contract_limits: crate::family::FamilyContractStageLimits,
    pub(super) contract_diagnostics: crate::family::DiagnosticSink,
    pub(super) contract_scopes: crate::family::ScopeStack,
    /// The package-wide `s3.nodes` running total.
    pub(super) nodes_used: u64,
}

/// The position of the protocol declaration that became the checked protocol
/// at `checked_index`, for the protocols whose own checks refused something
/// leave a gap in the checked list.
pub(super) fn original_protocol_index(
    protocol_places: &[Option<usize>],
    checked_index: usize,
) -> usize {
    protocol_places
        .iter()
        .position(|place| *place == Some(checked_index))
        .unwrap_or(checked_index)
}

/// The refusal of a clause or attempt that lowering left without a node, an
/// internal fault rather than a silent omission.
pub(super) fn unlowered() -> Vec<SemanticCheckRefusal> {
    vec![SemanticCheckRefusal {
        location: root(Origin::Expression),
        cause: Box::new(CheckCause::InternalFault(Box::new(
            KeyFault::UnkeyableRequirements,
        ))),
    }]
}
