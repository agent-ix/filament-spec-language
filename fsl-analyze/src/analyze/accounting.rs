// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capture native item accounting from original reports before output projection.

use fsl_foundation::budget::OutputAdmission;
use fsl_replay::outcome::accounting::{AccountingError, AccountingMethod, ItemAccounting};
use ix_trace_rs::implements;

pub(crate) fn update(
    accounting: &mut Result<ItemAccounting, AccountingError>,
    apply: impl FnOnce(&mut ItemAccounting) -> Result<(), AccountingError>,
) {
    if let Ok(record) = accounting {
        if let Err(error) = apply(record) {
            *accounting = Err(error);
        }
    }
}

#[implements("FR-621-AC-37")]
pub(crate) fn model_metadata<T: fsl_eval::simulation::SubjectTransition, D>(
    accounting: &mut ItemAccounting,
    model: &fsl_replay::ModelCheckRecord<T, D>,
    method: AccountingMethod,
    output_owner: &mut OutputAdmission,
) -> Result<(), AccountingError> {
    accounting.set_method(method, model.depth)?;
    if let Some(reached) = model.limit_reached {
        if !matches!(
            reached.limit,
            fsl_replay::ModelCheckLimit::EvaluationMeter { .. }
        ) {
            accounting.mark_reached(reached.limit.as_str())?;
        }
    }
    if let Some(memory) = model.memory_bound {
        accounting.set_limit(memory.bound.member.as_str(), memory.bound.value)?;
        if memory.reached {
            accounting.mark_reached(memory.bound.member.as_str())?;
        }
    }
    if let Some(instances) = model.instance_bound {
        accounting.set_limit(fsl_replay::InstanceBound::MEMBER, instances.bound.value)?;
        if instances.reached {
            accounting.mark_reached(fsl_replay::InstanceBound::MEMBER)?;
        }
    }
    for hint in &model.hints {
        accounting.push_warning_once(
            fsl_replay::RecordedWarning::StrongFairnessWouldExclude(hint.clone()),
            output_owner,
        )?;
    }
    Ok(())
}

#[implements("FR-621-AC-37")]
pub(crate) fn reached(
    accounting: &mut ItemAccounting,
    reached: Option<fsl_replay::ReachedLimit>,
) -> Result<(), AccountingError> {
    if let Some(reached) = reached {
        if matches!(
            reached.limit,
            fsl_replay::ModelCheckLimit::EvaluationMeter { .. }
        ) {
            // ScalarLimitsV1 has its own native stop and integer encoding.
            return Ok(());
        }
        accounting.set_limit(reached.limit.as_str(), reached.value)?;
        accounting.mark_reached(reached.limit.as_str())?;
    }
    Ok(())
}

#[implements("FR-621-AC-37")]
pub(super) fn zone_limits(
    accounting: &mut ItemAccounting,
    limits: crate::zone_check::ZoneCheckLimits,
) -> Result<(), AccountingError> {
    for (name, value) in [
        ("max_symbolic_states", limits.max_symbolic_states),
        ("max_symbolic_transitions", limits.max_symbolic_transitions),
        ("max_automaton_states", limits.max_automaton_states),
        ("max_zone_bytes", limits.max_zone_bytes),
    ] {
        accounting.set_limit(name, value)?;
    }
    Ok(())
}

#[implements("FR-621-AC-37")]
pub(super) fn zone_checker(
    accounting: &mut ItemAccounting,
    limits: fsl_replay::CertificateCheckLimits,
) -> Result<(), AccountingError> {
    for (name, value) in [
        ("max_certificate_edges", limits.max_certificate_edges),
        ("max_certificate_bytes", limits.max_certificate_bytes),
        ("max_check_work", limits.max_check_work),
    ] {
        accounting.set_limit(name, value)?;
    }
    Ok(())
}

#[implements("FR-621-AC-37")]
pub(crate) fn incomplete_stop(
    accounting: &mut ItemAccounting,
    cause: &fsl_replay::IncompleteCause,
) -> Result<(), AccountingError> {
    if let fsl_replay::IncompleteCause::LimitReached { limit, value, .. } = cause {
        reached(
            accounting,
            Some(fsl_replay::ReachedLimit {
                limit: *limit,
                value: *value,
            }),
        )?;
    }
    Ok(())
}
