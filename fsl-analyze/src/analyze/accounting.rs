// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capture native item accounting from original reports before output projection.

use fsl_foundation::budget::OutputAdmission;
use fsl_replay::outcome::accounting::{
    AccountingError, AccountingMethod, AccountingSettlement, ItemAccounting,
};
use fsl_replay::{ProofBasis, TerminalValue};
use ix_trace_rs::implements;

use super::{AnalysisSettlement, AnalyzeRecord, Engine};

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

/// Complete accounting after the real route has settled, using its retained owners.
#[implements("FR-621-AC-37")]
pub(super) fn finish(
    record: &mut AnalyzeRecord,
    engine: &Engine,
    output_owner: &mut OutputAdmission,
) {
    let previous = std::mem::replace(&mut *record.accounting, Err(AccountingError::Identity));
    *record.accounting = capture(record, engine, previous, output_owner);
}

#[implements("FR-621-AC-37")]
fn capture(
    record: &AnalyzeRecord,
    engine: &Engine,
    previous: Result<ItemAccounting, AccountingError>,
    output_owner: &mut OutputAdmission,
) -> Result<ItemAccounting, AccountingError> {
    let terminal = match &record.settlement {
        AnalysisSettlement::Disposed(_) => None,
        AnalysisSettlement::Terminal(terminal) => Some(terminal.as_ref()),
    };
    if terminal.is_none_or(fsl_replay::TerminalRecord::settled_by_disposition) {
        return ItemAccounting::new(record.request_index, AccountingSettlement::Disposition);
    }
    let mut accounting = previous?;
    accounting.validate_identity(record.request_index, AccountingSettlement::Result)?;
    if let Some(model) = record.model_check.as_deref() {
        model_parameters(&mut accounting, model, output_owner)?;
    }
    if let Some(protocol) = record.protocol_check.as_deref() {
        model_parameters(&mut accounting, protocol, output_owner)?;
    }
    if let Some(zone) = record.zone_check.as_deref() {
        reached(&mut accounting, zone.limit_reached)?;
    }
    if let Some(terminal) = terminal {
        if let TerminalValue::Inconclusive(
            fsl_replay::InconclusiveCause::FingerprintCollisionBound {
                fingerprint_bits,
                fingerprint_seed,
                fingerprint_key_inputs,
            },
        ) = terminal.value()
        {
            if accounting.fingerprint().is_none() {
                accounting.set_fingerprint(
                    *fingerprint_bits,
                    fingerprint_seed,
                    *fingerprint_key_inputs,
                )?;
            }
        }
        let warning_bytes = terminal.warning_copy_bytes();
        if warning_bytes != 0 {
            let work = u64::try_from(warning_bytes)
                .map_err(|_| AccountingError::WarningStorageOverflow)?;
            let bytes = usize::try_from(warning_bytes)
                .map_err(|_| AccountingError::WarningStorageOverflow)?;
            output_owner
                .admit_work(work)
                .map_err(AccountingError::OutputAdmission)?;
            output_owner
                .admit_output_materialization(bytes)
                .map_err(AccountingError::OutputAdmission)?;
        }
        for warning in terminal.warnings() {
            accounting.push_warning_once(warning, output_owner)?;
        }
    }
    if engine.provider.is_none() && accounting.tool().is_none() {
        accounting.set_tool(engine.tool.clone())?;
    }
    accounting.validate_native()?;
    Ok(accounting)
}

#[implements("FR-621-AC-37")]
pub(crate) fn hyper_parameters(
    accounting: &mut ItemAccounting,
    hyper: &fsl_replay::HyperRecord,
    form: Option<&filament_checked::model::hyper::HyperForm>,
    used_reductions: bool,
) -> Result<(), AccountingError> {
    let method = if hyper.method == fsl_replay::K_INDUCTION {
        AccountingMethod::Induction
    } else if used_reductions {
        AccountingMethod::ReducedExploration
    } else {
        exploration_method(&hyper.value)
    };
    accounting.set_method(method, hyper.depth)?;
    if let TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::FingerprintCollisionBound {
        fingerprint_bits,
        fingerprint_seed,
        fingerprint_key_inputs,
    }) = hyper.value.native_value()
    {
        accounting.set_fingerprint(*fingerprint_bits, fingerprint_seed, *fingerprint_key_inputs)?;
    }
    for used in &hyper.limits {
        match used.limit {
            fsl_replay::ModelCheckLimit::MaxWitnessSet
                if !matches!(
                    form,
                    Some(filament_checked::model::hyper::HyperForm::ForallExistsSafety)
                ) =>
            {
                continue;
            }
            fsl_replay::ModelCheckLimit::MaxRelationTuples => continue,
            _ => {}
        }
        accounting.set_limit(used.limit.as_str(), used.value)?;
    }
    reached(accounting, hyper.limit_reached)
}

#[implements("FR-621-AC-37")]
pub(crate) fn graph_parameters(
    accounting: &mut ItemAccounting,
    graph: &fsl_replay::StateGraphRecord,
) -> Result<(), AccountingError> {
    accounting.set_method(exploration_method(&graph.value), graph.max_depth)?;
    for (limit, value) in &graph.limits {
        accounting.set_limit(limit.as_str(), *value)?;
    }
    reached(accounting, graph.limit_reached)
}

#[implements("FR-621-AC-37")]
pub(crate) fn model_parameters<T: fsl_eval::simulation::SubjectTransition, D>(
    accounting: &mut ItemAccounting,
    model: &fsl_replay::ModelCheckRecord<T, D>,
    output_owner: &mut OutputAdmission,
) -> Result<(), AccountingError> {
    for (limit, value) in &model.limits {
        accounting.set_limit(limit.as_str(), *value)?;
    }
    model_metadata(accounting, model, output_owner)
}

#[implements("FR-621-AC-37")]
pub(crate) fn model_metadata<T: fsl_eval::simulation::SubjectTransition, D>(
    accounting: &mut ItemAccounting,
    model: &fsl_replay::ModelCheckRecord<T, D>,
    output_owner: &mut OutputAdmission,
) -> Result<(), AccountingError> {
    let method = if model.method == fsl_replay::K_INDUCTION {
        AccountingMethod::Induction
    } else {
        exploration_method(&model.value)
    };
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
pub(crate) fn exploration_method(value: &TerminalValue) -> AccountingMethod {
    match value.proof_view() {
        Some((ProofBasis::Reduced { reductions }, _)) if !reductions.is_empty() => {
            AccountingMethod::ReducedExploration
        }
        _ => AccountingMethod::Exploration,
    }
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
pub(crate) fn value_stop(
    accounting: &mut ItemAccounting,
    value: &TerminalValue,
) -> Result<(), AccountingError> {
    if let Some(cause) = value.incomplete_cause() {
        incomplete_stop(accounting, cause)?;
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

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use fsl_replay::{AppliedReduction, Certification, Proviso};
    use ix_trace_rs::trace;

    use super::{exploration_method, AccountingMethod, ProofBasis, TerminalValue};

    #[test]
    #[trace("FR-621-AC-37")]
    fn reduced_method_preserves_native_basis_through_shared_certification_views() {
        for nonempty in [false, true] {
            let reductions = || {
                if nonempty {
                    vec![AppliedReduction::PartialOrder {
                        proviso: Proviso::BreadthFirstRevisit,
                    }]
                } else {
                    Vec::new()
                }
            };
            let expected = if nonempty {
                AccountingMethod::ReducedExploration
            } else {
                AccountingMethod::Exploration
            };
            let native = TerminalValue::Proved {
                basis: ProofBasis::Reduced {
                    reductions: reductions(),
                },
                certification: Certification::Uncertified,
            };
            assert_eq!(exploration_method(&native), expected);
            assert_eq!(native.certification(), Some(Certification::Uncertified));

            // Authored storage-observer input, not a checker-produced reduced proof.
            // The source certification tests the view's effective ceiling separately
            // from the actual producer's Uncertified case above.
            let original = Arc::new(TerminalValue::Proved {
                basis: ProofBasis::Reduced {
                    reductions: reductions(),
                },
                certification: Certification::Certified,
            });
            assert_eq!(exploration_method(original.as_ref()), expected);
            let original_basis = original.proof_view().expect("authored proof source").0;
            let ProofBasis::Reduced { reductions } = original_basis else {
                panic!("the fixture retains its original reduction metadata");
            };
            let original_storage = reductions.as_ptr();
            let shared = TerminalValue::Shared(Arc::clone(&original));
            assert_eq!(exploration_method(&shared), expected);
            let capped = shared.cap_certification_from_bytes();
            assert_eq!(exploration_method(&capped), expected);
            let (basis, certification) = capped.proof_view().expect("capped original proof");
            assert!(std::ptr::eq(basis, original_basis));
            assert_eq!(certification, Certification::Uncertified);
            assert_eq!(original.certification(), Some(Certification::Certified));
            let ProofBasis::Reduced { reductions } = basis else {
                panic!("the accounting observer must preserve the native basis");
            };
            assert_eq!(reductions.as_ptr(), original_storage);
            assert_eq!(reductions.len(), usize::from(nonempty));
            if nonempty {
                assert!(matches!(
                    reductions.as_slice(),
                    [AppliedReduction::PartialOrder {
                        proviso: Proviso::BreadthFirstRevisit,
                    }]
                ));
            }
        }
        assert_eq!(
            exploration_method(&TerminalValue::Failed),
            AccountingMethod::Exploration
        );
    }
}
