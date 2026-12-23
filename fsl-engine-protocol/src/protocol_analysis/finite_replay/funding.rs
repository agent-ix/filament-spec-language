// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared setup for the source and package finite replay producers.
use super::{
    FiniteReplayLimits, ModelInstance, ModelSystem, PolicyStateError, ReplayFault, SubjectBinding,
};
use filament_exact::{Stop, StorageLease};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{FiniteReplayAdmissionError, ModelCheckInput};
use ix_trace_rs::implements;

impl<S> ReplayFault<S> {
    /// An expansion that names an exhausted limit: the candidate ceiling
    /// is the subject's own setting, and a value limit carries its bound in
    /// the kernel stop. Any other stop is carried as the expansion's stop.
    #[implements("FR-941-AC-16")]
    pub(super) fn expansion(
        stop: fsl_eval::simulation::ExpansionFailure,
        formula: &super::Formula<'_, '_>,
    ) -> Self {
        use fsl_eval::simulation::{ExpansionFailure, ExpansionLimit};
        let (limit, bound) = match (&stop, stop.limit()) {
            (_, Some(limit @ ExpansionLimit::MaxCandidates)) => (limit, formula.max_candidates),
            (ExpansionFailure::Stopped(record), Some(limit @ ExpansionLimit::ValueLimit(_))) => {
                match record.bound {
                    Some(bound) => (limit, bound),
                    None => return Self::Stopped(stop),
                }
            }
            _ => return Self::Stopped(stop),
        };
        Self::ExpansionLimit { limit, bound }
    }

    #[implements("FR-255-AC-70", "FR-941-AC-16")]
    pub(super) fn policy(error: PolicyStateError) -> Self {
        match error {
            PolicyStateError::Stopped(record) => Self::Incomplete(Box::new(record)),
            PolicyStateError::Instances(error) => Self::instancing(error),
            PolicyStateError::Encoding(filament_canonical::Error::Allocation { requested }) => {
                Self::Identity(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested,
                })
            }
            _ => Self::Broken,
        }
    }

    /// A kernel stop of the route: a cancellation keeps its own cause.
    #[implements("FR-941-AC-16")]
    pub(super) fn kernel(stop: Stop) -> Self {
        match fsl_eval::simulation::ExpansionFailure::from_stop(stop) {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                Self::Incomplete(Box::new(record))
            }
            other => Self::Stopped(other),
        }
    }
}

/// Poll the route's cancellation before more work.
#[implements("FR-941-AC-16", "FR-1051-AC-43")]
pub(super) fn poll<S>(ctx: &EvalContext<'_>) -> Result<(), ReplayFault<S>> {
    ctx.bounds().poll().map_err(ReplayFault::kernel)
}

/// Grow `lease` by `bytes` before the caller allocates them.
#[implements("FR-255-AC-70", "FR-941-AC-16")]
pub(super) fn reserve<S>(lease: &mut StorageLease, bytes: usize) -> Result<(), ReplayFault<S>> {
    let bytes = u64::try_from(bytes).map_err(|_| ReplayFault::Broken)?;
    let total = lease
        .bytes()
        .checked_add(bytes)
        .ok_or(ReplayFault::Broken)?;
    lease.resize(total).map_err(ReplayFault::kernel)
}

/// An empty lease on the route's builder storage, grown by [`reserve`].
#[implements("FR-255-AC-70")]
pub(super) fn lease<S>(ctx: &EvalContext<'_>) -> Result<StorageLease, ReplayFault<S>> {
    ctx.builder().reserve(0).map_err(ReplayFault::kernel)
}

/// Copy `instance` after reserving its names' bytes in `lease`, which the
/// copy's owner holds as long as the copy.
#[implements("FR-255-AC-69")]
pub(super) fn copy_instance<S>(
    instance: &ModelInstance,
    lease: &mut StorageLease,
    ctx: &EvalContext<'_>,
) -> Result<ModelInstance, ReplayFault<S>> {
    poll(ctx)?;
    let bytes = [
        &instance.population.package,
        &instance.population.node,
        &instance.key,
    ]
    .iter()
    .try_fold(0usize, |total, name| total.checked_add(name.len()))
    .ok_or(ReplayFault::Broken)?;
    reserve(lease, bytes)?;
    Ok(instance.clone())
}

#[implements("FR-255-AC-69", "FR-255-AC-70", "FR-1051-AC-43")]
pub(super) fn admit<'a, S>(
    input: ModelCheckInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: &FiniteReplayLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelSystem<'a>, ReplayFault<S>> {
    let system = fsl_eval::simulation::model::ModelSystem::for_finite_replay(
        input,
        binding.packages,
        binding.snapshots,
        &binding.initial,
        &binding.universes,
        limits.subject,
        ctx,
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
    ctx: &EvalContext<'_>,
) -> Result<Vec<ModelInstance>, ReplayFault<S>> {
    // Instancing can refuse even for an empty initial set.
    let mut result = model
        .instances_with_context(over, ctx)
        .map_err(ReplayFault::policy)?;
    if !model.has_initial_state() {
        result.clear();
    }
    Ok(result)
}
