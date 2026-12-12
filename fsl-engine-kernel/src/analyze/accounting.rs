// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capture native item accounting from original reports before output projection.

use fsl_foundation::budget::OutputAdmission;
use fsl_replay_base::outcome::accounting::{AccountingError, AccountingMethod, ItemAccounting};
use ix_trace_rs::implements;

/// Apply a fallible change to an accounting record while preserving its first error.
pub fn update(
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
/// Copy a model-check record's depth, limits, warnings, and selected method.
pub fn model_metadata<T: fsl_eval::simulation::SubjectTransition, D>(
    accounting: &mut ItemAccounting,
    model: &fsl_replay_base::model_check::settle::record::ModelCheckRecord<T, D>,
    method: AccountingMethod,
    output_owner: &mut OutputAdmission,
) -> Result<(), AccountingError> {
    accounting.set_method(method, model.depth)?;
    if let Some(reached) = model.limit_reached {
        if !matches!(
            reached.limit,
            fsl_replay_base::model_check::limits::ModelCheckLimit::EvaluationMeter { .. }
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
        accounting.set_limit(
            fsl_replay_base::proof_result::InstanceBound::MEMBER,
            instances.bound.value,
        )?;
        if instances.reached {
            accounting.mark_reached(fsl_replay_base::proof_result::InstanceBound::MEMBER)?;
        }
    }
    for hint in &model.hints {
        accounting.push_warning_once(
            fsl_replay_base::proof_result::RecordedWarning::StrongFairnessWouldExclude(
                hint.clone(),
            ),
            output_owner,
        )?;
    }
    Ok(())
}

#[implements("FR-621-AC-37")]
/// Record a non-meter limit and mark it as reached when one was reported.
pub fn reached(
    accounting: &mut ItemAccounting,
    reached: Option<fsl_replay_base::model_check::limits::ReachedLimit>,
) -> Result<(), AccountingError> {
    if let Some(reached) = reached {
        if matches!(
            reached.limit,
            fsl_replay_base::model_check::limits::ModelCheckLimit::EvaluationMeter { .. }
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
/// Record the three certificate-check limits used by the zone checker.
pub fn zone_checker(
    accounting: &mut ItemAccounting,
    limits: fsl_replay_base::limits::CertificateCheckLimits,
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
/// Record a limit reached by an incomplete stop, if the cause names one.
pub fn incomplete_stop(
    accounting: &mut ItemAccounting,
    cause: &fsl_replay_base::proof_result::IncompleteCause,
) -> Result<(), AccountingError> {
    if let fsl_replay_base::proof_result::IncompleteCause::LimitReached { limit, value, .. } = cause
    {
        reached(
            accounting,
            Some(fsl_replay_base::model_check::limits::ReachedLimit {
                limit: *limit,
                value: *value,
            }),
        )?;
    }
    Ok(())
}
