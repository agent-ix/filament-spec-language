// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read terminal outcomes for accounting in the analyzer adapter.

use fsl_eval::context::EvalContext;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay::outcome::accounting::{
    AccountingError, AccountingMethod, AccountingSettlement, ItemAccounting,
};
use fsl_replay::{ProofBasis, TerminalValue};
use ix_trace_rs::implements;

use super::super::{
    AnalysisSettlement, AnalyzeRecord, Engine, ModelSettlementOrigin,
};

/// Complete accounting after the analyzer route has settled.
#[implements("FR-621-AC-37")]
pub(crate) fn finish(
    record: &mut AnalyzeRecord,
    engine: &Engine,
    output_owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
) {
    finish_with_model_origin(record, engine, output_owner, ctx, None);
}

/// Complete accounting while retaining the typed source of a model result.
#[implements("FR-621-AC-37")]
pub(crate) fn finish_with_model_origin(
    record: &mut AnalyzeRecord,
    engine: &Engine,
    output_owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
    model_origin: Option<ModelSettlementOrigin>,
) {
    let previous = std::mem::replace(&mut *record.accounting, Err(AccountingError::Identity));
    *record.accounting = capture(record, engine, previous, output_owner, ctx, model_origin);
}

#[implements("FR-621-AC-37")]
fn capture(
    record: &AnalyzeRecord,
    engine: &Engine,
    previous: Result<ItemAccounting, AccountingError>,
    output_owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
    model_origin: Option<ModelSettlementOrigin>,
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
        if model_origin == Some(ModelSettlementOrigin::SuppliedClosure) {
            model_parameters_without_method(&mut accounting, model, output_owner, ctx)?;
        } else {
            model_parameters(&mut accounting, model, output_owner, ctx)?;
        }
    }
    if let Some(refinement) = record.refinement_check.as_deref() {
        model_parameters(&mut accounting, refinement, output_owner, ctx)?;
    }
    if let Some(protocol) = record.protocol_check.as_deref() {
        model_parameters(&mut accounting, protocol, output_owner, ctx)?;
    }
    if let Some(zone) = record.zone_check.as_deref() {
        super::super::accounting::reached(&mut accounting, zone.stop().cloned())?;
    }
    if let Some(terminal) = terminal {
        record_fingerprint_collision(&mut accounting, terminal)?;
        let bytes = u64::try_from(terminal.warning_copy_bytes())
            .map_err(|_| AccountingError::WarningStorageOverflow)?;
        let _copied = ctx
            .builder()
            .reserve(bytes)
            .map_err(AccountingError::Stopped)?;
        for warning in terminal.warnings() {
            accounting.push_warning_once(warning, output_owner, ctx.bounds(), ctx.builder())?;
        }
    }
    if engine.provider.is_none() && accounting.tool().is_none() {
        accounting.set_tool(engine.tool.clone())?;
    }
    accounting.validate_native()?;
    Ok(accounting)
}

/// Account for the native stop recorded by a terminal value.
#[implements("FR-621-AC-37")]
pub(crate) fn value_stop(
    accounting: &mut ItemAccounting,
    value: &TerminalValue,
) -> Result<(), AccountingError> {
    if let Some(
        fsl_replay_base::result::terminal_data::IncompleteCause::Stopped { stop }
        | fsl_replay_base::result::terminal_data::IncompleteCause::StoppedAtProducer { stop, .. },
    ) = value.incomplete_cause()
    {
        super::super::accounting::incomplete_stop(accounting, stop)?;
    }
    Ok(())
}

/// Select the accounting method from the terminal proof's actual basis.
#[implements("FR-621-AC-37")]
pub(crate) fn exploration_method(value: &TerminalValue) -> AccountingMethod {
    match value.proof_view() {
        Some((ProofBasis::Reduced { reductions }, _)) if !reductions.is_empty() => {
            AccountingMethod::ReducedExploration
        }
        _ => AccountingMethod::Exploration,
    }
}

/// Record the fingerprint-collision accounting carried by a terminal value.
#[implements("FR-621-AC-37")]
pub(crate) fn record_fingerprint_collision(
    accounting: &mut ItemAccounting,
    terminal: &fsl_replay::TerminalRecord,
) -> Result<(), AccountingError> {
    if let TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::FingerprintCollisionBound {
        fingerprint_bits,
        fingerprint_seed,
        fingerprint_key_inputs,
    }) = terminal.value()
    {
        if accounting.fingerprint().is_none() {
            accounting.set_fingerprint(
                *fingerprint_bits,
                fingerprint_seed,
                *fingerprint_key_inputs,
            )?;
        }
    }
    Ok(())
}

/// Replace fingerprint accounting with the hyper-result's retained value.
#[implements("FR-621-AC-37")]
pub(crate) fn set_fingerprint_collision(
    accounting: &mut ItemAccounting,
    hyper: &fsl_replay::HyperRecord,
) -> Result<(), AccountingError> {
    if let TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::FingerprintCollisionBound {
        fingerprint_bits,
        fingerprint_seed,
        fingerprint_key_inputs,
    }) = hyper.value().native_value()
    {
        accounting.set_fingerprint(*fingerprint_bits, fingerprint_seed, *fingerprint_key_inputs)?;
    }
    Ok(())
}

/// Account for a hyper-result after reading its terminal proof metadata.
#[implements("FR-621-AC-37")]
pub(crate) fn hyper_parameters(
    accounting: &mut ItemAccounting,
    hyper: &fsl_replay::HyperRecord,
    form: Option<&filament_checked::model::hyper::HyperForm>,
    used_reductions: bool,
) -> Result<(), AccountingError> {
    let method = if hyper.method() == fsl_replay::K_INDUCTION {
        AccountingMethod::Induction
    } else if used_reductions {
        AccountingMethod::ReducedExploration
    } else {
        exploration_method(hyper.value())
    };
    accounting.set_method(method, hyper.depth())?;
    set_fingerprint_collision(accounting, hyper)?;
    for used in hyper.limits() {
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
    super::super::accounting::reached(accounting, hyper.stop().cloned())
}

/// Apply model-result metadata after the engine returns its terminal value.
#[implements("FR-621-AC-37")]
pub(crate) fn model_parameters<T: fsl_eval::simulation::SubjectTransition, D>(
    accounting: &mut ItemAccounting,
    model: &fsl_replay::ModelCheckRecord<T, D>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ctx: &EvalContext<'_>,
) -> Result<(), AccountingError> {
    for (limit, value) in &model.limits() {
        accounting.set_limit(limit.as_str(), *value)?;
    }
    let method = if model.method() == fsl_replay::K_INDUCTION {
        AccountingMethod::Induction
    } else {
        exploration_method(model.value())
    };
    model_metadata(accounting, model, Some(method), output_owner, ctx)
}

/// Account a supplied-closure result's real limits, reached bounds and
/// warnings without claiming that EN-1 exploration produced it.
#[implements("FR-621-AC-37")]
pub(crate) fn model_parameters_without_method<T: fsl_eval::simulation::SubjectTransition, D>(
    accounting: &mut ItemAccounting,
    model: &fsl_replay::ModelCheckRecord<T, D>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ctx: &EvalContext<'_>,
) -> Result<(), AccountingError> {
    for (limit, value) in &model.limits() {
        accounting.set_limit(limit.as_str(), *value)?;
    }
    model_metadata(accounting, model, None, output_owner, ctx)
}

/// Account for a graph result with its adapter-side terminal-value reading.
#[implements("FR-621-AC-37")]
pub(crate) fn graph_parameters(
    accounting: &mut ItemAccounting,
    graph: &fsl_replay::StateGraphRecord,
) -> Result<(), AccountingError> {
    accounting.set_method(exploration_method(graph.value()), graph.max_depth())?;
    for (limit, value) in graph.limits() {
        accounting.set_limit(limit.as_str(), *value)?;
    }
    super::super::accounting::reached(accounting, graph.stop().cloned())
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use crate::test_context::TestRoot;
    use fsl_replay::outcome::accounting::AccountingMethod;
    use fsl_replay::{AppliedReduction, Certification, ProofBasis, Proviso, TerminalValue};
    use ix_trace_rs::trace;

    use super::exploration_method;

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
            let root = TestRoot::new();
            let exec = root.exec();
            let native = TerminalValue::Proved {
                basis: ProofBasis::Reduced {
                    reductions: reductions(),
                },
                certification: Certification::Uncertified,
            };
            assert_eq!(exploration_method(&native), expected);
            assert_eq!(native.certification(), Some(Certification::Uncertified));

            let original = match fsl_replay_base::proof_result::RetainedOutput::admit(
                TerminalValue::Proved {
                    basis: ProofBasis::Reduced {
                        reductions: reductions(),
                    },
                    certification: Certification::Certified,
                },
                exec.bounds(),
                exec.builder(),
            ) {
                Ok(original) => original,
                Err((_, stop)) => std::panic::panic_any(stop),
            };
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

#[implements("FR-621-AC-37")]
pub(crate) fn zone_limits(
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
    if let Some(work) = limits.max_check_work {
        accounting.set_limit("max_check_work", work)?;
    }
    Ok(())
}

#[implements("FR-621-AC-37")]
/// Copy a model-check record's depth, limits, warnings, and selected method.
pub(crate) fn model_metadata<T: fsl_eval::simulation::SubjectTransition, D>(
    accounting: &mut ItemAccounting,
    model: &fsl_replay::ModelCheckRecord<T, D>,
    method: Option<AccountingMethod>,
    output_owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
) -> Result<(), AccountingError> {
    if let Some(method) = method {
        accounting.set_method(method, model.depth())?;
    }
    if let Some(
        fsl_replay_base::result::terminal_data::IncompleteCause::Stopped { stop: reached }
        | fsl_replay_base::result::terminal_data::IncompleteCause::StoppedAtProducer {
            stop: reached,
            ..
        },
    ) = model.value().incomplete_cause()
    {
        if let Some(limit) = reached
            .setting
            .and_then(fsl_replay::ModelCheckLimit::from_setting_name)
        {
            accounting.mark_reached(limit.as_str())?;
        }
    }
    if let Some(memory) = model.memory_bound() {
        accounting.set_limit(memory.bound.member.as_str(), memory.bound.value)?;
        if memory.reached {
            accounting.mark_reached(memory.bound.member.as_str())?;
        }
    }
    if let Some(instances) = model.instance_bound() {
        accounting.set_limit(fsl_replay::InstanceBound::MEMBER, instances.bound.value)?;
        if instances.reached {
            accounting.mark_reached(fsl_replay::InstanceBound::MEMBER)?;
        }
    }
    for hint in model.hints() {
        accounting.push_warning_once(
            fsl_replay::RecordedWarning::StrongFairnessWouldExclude(hint.clone()),
            output_owner,
            ctx.bounds(),
            ctx.builder(),
        )?;
    }
    Ok(())
}
