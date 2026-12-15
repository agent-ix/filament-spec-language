// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared setup for the source and package finite replay producers.
use super::{
    FiniteReplayLimits, ModelInstance, ModelSystem, PlanLedger, PolicyStateError, ReplayFault,
    SubjectBinding,
};
use fsl_eval::simulation::model::{FiniteReplayAdmissionError, ModelCheckInput};
use ix_trace_rs::implements;

impl<S> ReplayFault<S> {
    /// An expansion can expose just the exhausted counter. Recover its
    /// configured bound without inventing an attempted charge.
    #[implements("FR-941-AC-16")]
    pub(super) fn expansion(
        stop: fsl_eval::simulation::ExpansionStop,
        formula: &super::Formula<'_, '_>,
    ) -> Self {
        use filament_exact::LimitKind;
        use fsl_eval::simulation::ExpansionLimit;
        let Some(limit) = stop.limit else {
            return Self::Stopped(stop);
        };
        let limits = formula.ledger.limits();
        let bound = match limit {
            ExpansionLimit::MaxCandidates => formula.max_candidates,
            ExpansionLimit::EvaluationMeter(kind) => match kind {
                LimitKind::IntegerBits => limits.integer_bits,
                LimitKind::DecimalDigits => limits.decimal_digits,
                LimitKind::ScaleExpansion => limits.scale_expansion,
                LimitKind::TextInputBytes => limits.text_input_bytes,
                LimitKind::TextScalars => limits.text_scalars,
                LimitKind::NormalizedScalars => limits.normalized_scalars,
                LimitKind::UnitEdges => limits.unit_edges,
                LimitKind::ValueOccurrences => limits.value_occurrences,
                LimitKind::WorkUnits => limits.work_units,
                LimitKind::ResultUnits => limits.result_units,
                LimitKind::ProjectionBytes => limits.projection_bytes,
                // A session high-water cap has no item setting.
                LimitKind::LiveOccurrences => return Self::Stopped(stop),
            },
        };
        Self::ExpansionLimit { limit, bound }
    }

    #[implements("FR-255-AC-70", "FR-941-AC-16")]
    pub(super) fn policy(error: PolicyStateError) -> Self {
        match error {
            PolicyStateError::Accounting(stop) => Self::Accounting(stop),
            PolicyStateError::Cancelled(cause) => Self::Cancelled(cause),
            PolicyStateError::Instances(error) => Self::instancing(error),
            PolicyStateError::Encoding(filament_canonical::Error::Allocation { requested }) => {
                Self::Identity(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested,
                })
            }
            _ => Self::Broken,
        }
    }
}

#[implements("FR-255-AC-70", "FR-941-AC-16")]
pub(super) fn pay<S>(ledger: &PlanLedger, work: usize, bytes: usize) -> Result<(), ReplayFault<S>> {
    fsl_eval::simulation::model::plan_ledger::PlanLedger::finite_replay_charge(ledger, work, bytes)
        .map_err(ReplayFault::policy)
}

/// Poll without attempting another charge, in particular after an evaluation
/// that may already have been denied.
#[implements("FR-941-AC-16", "FR-1051-AC-43")]
pub(super) fn poll<S>(ledger: &PlanLedger) -> Result<(), ReplayFault<S>> {
    let cancel = ledger.meter().cancel().cloned();
    if let Some(cancel) = cancel {
        if cancel.poll() {
            return Err(cancel
                .cause()
                .map_or(ReplayFault::Broken, ReplayFault::Cancelled));
        }
    }
    Ok(())
}

#[implements("FR-255-AC-69")]
pub(super) fn copy_instance<S>(
    ledger: &PlanLedger,
    instance: &ModelInstance,
) -> Result<ModelInstance, ReplayFault<S>> {
    for name in [
        &instance.population.package,
        &instance.population.node,
        &instance.key,
    ] {
        pay(ledger, name.len(), name.len())?;
    }
    Ok(instance.clone())
}

#[implements("FR-255-AC-69", "FR-255-AC-70", "FR-1051-AC-43")]
pub(super) fn admit<'a, S>(
    input: ModelCheckInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: &FiniteReplayLimits,
    ledger: &PlanLedger,
) -> Result<ModelSystem<'a>, ReplayFault<S>> {
    let system = fsl_eval::simulation::model::ModelSystem::for_finite_replay(
        input,
        binding.packages,
        binding.snapshots,
        &binding.initial,
        &binding.universes,
        limits.subject,
        ledger,
    )
    .map_err(|error| match error {
        FiniteReplayAdmissionError::Admission(failure) => ReplayFault::Admission(Box::new(failure)),
        FiniteReplayAdmissionError::Setup(error) => ReplayFault::policy(error),
    })?
    .with_identity_limits(limits.model_check.identity);
    #[cfg(feature = "test-support")]
    super::visit(super::Event::Admitted);
    Ok(system)
}

#[implements("FR-125-AC-13", "FR-255-AC-69")]
pub(super) fn instances<S>(
    model: &ModelSystem<'_>,
    over: &filament_exact::ValueType,
    ledger: &PlanLedger,
) -> Result<Vec<ModelInstance>, ReplayFault<S>> {
    // Instancing can refuse even for an empty initial set.
    let mut result = model
        .instances_with_meter(over, &mut ledger.meter())
        .map_err(ReplayFault::policy)?;
    if !model.has_initial_state() {
        result.clear();
    }
    Ok(result)
}
