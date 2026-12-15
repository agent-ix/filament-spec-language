// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rebuild the authored and environmental fairness of the admitted protocol.
use super::protocol_fairness::{fairness_set, FairnessInputs};
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_eval::simulation::protocol::{ProtocolFairness, ProtocolFairnessError};
use fsl_replay_base::refinement::protocol_system::vocabulary::{
    AbstractProtocolSystem, ProtocolSystemKind,
};
use fsl_replay_base::refinement::vocabulary::ProtocolAssumptionFairness;
use ix_trace_rs::implements;

/// The fairness set of the protocol with the authored operation rows
/// `authored`, rebuilt from the checker's own subject (FSpec FR-430).
fn protocol_inputs(owner: &AbstractProtocolSystem<'_>) -> FairnessInputs {
    FairnessInputs::new(owner.protocol.clone(), owner.memory.clone())
}

#[implements("FR-148-AC-6", "FR-148-AC-7", "FR-148-AC-10")]
pub(crate) fn protocol_authored_fairness_set(
    owner: &AbstractProtocolSystem<'_>,
    authored: &[FairnessConstraint],
) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
    match &owner.inner {
        ProtocolSystemKind::Sc(system) => {
            fairness_set(system, &protocol_inputs(owner), authored, &[])
        }
        ProtocolSystemKind::Tso(system) => {
            fairness_set(system, &protocol_inputs(owner), authored, &[])
        }
        ProtocolSystemKind::Ra(system) => {
            fairness_set(system, &protocol_inputs(owner), authored, &[])
        }
    }
}

/// FR-148's specification environment assumptions: the protocol's
/// derived scheduler and memory fairness members. Authored protocol
/// constraints are supplied by the checked request when present.
#[implements("FR-148-AC-6", "FR-148-AC-7", "FR-148-AC-10")]
pub fn protocol_environment_fairness(
    owner: &AbstractProtocolSystem<'_>,
) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
    protocol_authored_fairness_set(owner, &[])
}

/// FR-148's specification assumptions, including only operation-class
/// fairness rows on clauses directly required by the selected protocol.
#[implements("FR-148-AC-6", "FR-148-AC-8")]
pub fn protocol_assumption_fairness(
    owner: &AbstractProtocolSystem<'_>,
) -> Result<Vec<ProtocolAssumptionFairness>, ProtocolFairnessError> {
    let mut members: Vec<_> = protocol_environment_fairness(owner)?
        .into_iter()
        .map(|fairness| ProtocolAssumptionFairness {
            fairness,
            required_temporal: None,
        })
        .collect();
    for source in &owner.required_temporal_fairness {
        let authored =
            protocol_authored_fairness_set(owner, std::slice::from_ref(&source.constraint))?;
        let Some(fairness) = authored.into_iter().find(|fairness| {
            fairness.origin() == fsl_eval::simulation::protocol::FairnessOrigin::Authored
        }) else {
            return Err(ProtocolFairnessError::UnknownOperation {
                name: source.constraint.operation().name().to_owned(),
            });
        };
        members.push(ProtocolAssumptionFairness {
            fairness,
            required_temporal: Some(source.clone()),
        });
    }
    Ok(members)
}
