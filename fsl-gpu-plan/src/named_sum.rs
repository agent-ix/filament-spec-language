// SPDX-License-Identifier: AGPL-3.0-or-later
//! Opt-in observation of a named sum using the verified CUDA word reducer.

use std::cell::{Cell, RefCell};

use filament_eval::CallFailure;
use filament_exact::{
    Bounds, Cancel, CancelCause, Integer, StorageBudget, StorageClass, ValueLimits, ValueType,
};
use fsl_eval::context::EvalContext;
use fsl_eval::execution::PrepareSteps;
use fsl_eval::value::{
    evaluate_clause_observing_named_sum, ClauseEvaluation, IntegerColumn, NamedSumObserver,
    NamedSumSite,
};
use fsl_foundation::QualifiedName;
use fsl_gpu::{DeviceUnavailable, GpuDevice, GpuError, PreparedU32Kernel};
use fsl_package_base::CheckedPackage;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::observation::AdmittedObservations;
use ix_trace_rs::implements;

use crate::integer_sum::{self, SumPtx};
use crate::IntegerSumError;

/// Independent ceilings for a prepared observation session.
#[derive(Clone, Copy)]
pub struct NamedSumLimits {
    /// Number of targeted invocations that may attempt a projection.
    pub invocations: u32,
    /// Maximum rows per projection.
    pub rows: usize,
    /// Combined host input, downloaded output and range proof storage.
    pub host_bytes: u64,
    /// Combined resident device input and output storage.
    pub device_bytes: usize,
}

/// Outcome of observing the named sum, separate from native evaluation.
#[derive(Debug)]
pub enum NamedSumStatus {
    /// The exact checked occurrence was never reached.
    NotReached,
    /// Its view or projected values do not admit an exact reduction.
    Ineligible,
    /// The supplied token also belongs to the native evaluation.
    SharedCancellation,
    /// The prepared session has spent its invocation allowance.
    InvocationLimit,
    /// The row count exceeds the independent probe bound.
    RowLimit,
    /// The host staging allocation exceeds the independent byte bound.
    HostLimit,
    /// The device is unavailable to the observer.
    Unavailable(DeviceUnavailable),
    /// The observer was cancelled independently of native evaluation.
    Cancelled(CancelCause),
    /// Packing, launch, driver or verification failure.
    Failed(IntegerSumError),
    /// The device matched the host projection. Native agreement is unconfirmed.
    ProjectedMatch(i64),
    /// The device, host projection and same native sum agreed, and the clause completed.
    NativeSumMatched(i64),
    /// The same occurrence's native sum disagreed with its verified projection.
    NativeSumMismatch(i64),
}

/// An observation and the original native clause result.
#[derive(Debug)]
pub struct NamedSumReport {
    /// Native result with its original evidence, location and stops.
    pub native: Result<ClauseEvaluation, CallFailure>,
    /// The one bounded GPU observation.
    pub probe: NamedSumStatus,
}

/// The emitted sum tied to one checked clause occurrence.
pub struct NamedSumKernel<'g> {
    site: NamedSumSite<'g>,
    ptx: SumPtx,
}

impl<'g> NamedSumKernel<'g> {
    /// Lower a projected named sum through the shared Plan selector.
    ///
    /// # Errors
    /// The checked operation or preparation could not be admitted.
    #[implements("FR-1077-AC-1", "FR-1077-AC-2")]
    pub fn lower(
        graph: &'g SourceCheckedGraph,
        clause: &str,
        path: &[usize],
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Self, IntegerSumError> {
        let site = fsl_plan::lower_named_integer_sum(graph, clause, path, meter)?
            .ok_or(IntegerSumError::Plan)?;
        Ok(Self {
            site,
            ptx: integer_sum::emit(meter)?,
        })
    }

    /// Load the shared device kernel under the probe's cancellation handle.
    ///
    /// # Errors
    /// Device preparation failure or probe cancellation.
    pub fn prepare(
        &self,
        device: &GpuDevice,
        limits: NamedSumLimits,
        cancel: Cancel,
    ) -> Result<PreparedNamedSum<'g>, IntegerSumError> {
        let kernel = integer_sum::prepare(&self.ptx, device, &cancel)?;
        Ok(PreparedNamedSum {
            site: self.site,
            kernel,
            limits,
            cancel,
            remaining: Cell::new(limits.invocations),
            storage: StorageBudget::new(StorageClass::Workspace, limits.host_bytes),
        })
    }
}

/// A prepared bounded observer. Device state stays on its preparing thread.
pub struct PreparedNamedSum<'g> {
    site: NamedSumSite<'g>,
    kernel: PreparedU32Kernel,
    limits: NamedSumLimits,
    cancel: Cancel,
    remaining: Cell<u32>,
    storage: StorageBudget,
}

impl PreparedNamedSum<'_> {
    /// Run the native clause and observe only the selected sum occurrence.
    #[implements("FR-1077-AC-1", "FR-1077-AC-2")]
    pub fn observe(
        &mut self,
        package: &CheckedPackage,
        clause: &QualifiedName,
        observations: &AdmittedObservations,
        ctx: &mut EvalContext<'_>,
    ) -> NamedSumReport {
        if &self.cancel == ctx.bounds().cancel() {
            use fsl_eval::value::CheckedPackageEvaluation;
            return NamedSumReport {
                native: package.evaluate_clause(clause, observations, ctx),
                probe: NamedSumStatus::SharedCancellation,
            };
        }
        let probe = Run {
            kernel: RefCell::new(&mut self.kernel),
            cancel: &self.cancel,
            remaining: &self.remaining,
            limits: self.limits,
            storage: &self.storage,
            status: RefCell::new(NamedSumStatus::NotReached),
            same_sum: Cell::new(None),
        };
        let native = evaluate_clause_observing_named_sum(
            package,
            clause,
            observations,
            ctx,
            self.site,
            &probe,
        );
        let complete = native
            .as_ref()
            .ok()
            .and_then(ClauseEvaluation::completed_boolean)
            .is_some();
        let probe = probe.finish(complete);
        NamedSumReport { native, probe }
    }
}

struct Run<'a> {
    kernel: RefCell<&'a mut PreparedU32Kernel>,
    cancel: &'a Cancel,
    remaining: &'a Cell<u32>,
    limits: NamedSumLimits,
    storage: &'a StorageBudget,
    status: RefCell<NamedSumStatus>,
    same_sum: Cell<Option<bool>>,
}

impl Run<'_> {
    fn attempt(&self, run: impl FnOnce() -> NamedSumStatus) {
        let left = self.remaining.get();
        self.status.replace(if left == 0 {
            NamedSumStatus::InvocationLimit
        } else {
            self.remaining.set(left - 1);
            self.cancel
                .cause()
                .map_or_else(run, NamedSumStatus::Cancelled)
        });
    }

    fn finish(self, complete: bool) -> NamedSumStatus {
        let status = self.status.into_inner();
        let NamedSumStatus::ProjectedMatch(value) = status else {
            return status;
        };
        if let Some(cause) = self.cancel.cause() {
            return NamedSumStatus::Cancelled(cause);
        }
        match (complete, self.same_sum.get()) {
            (true, Some(true)) => NamedSumStatus::NativeSumMatched(value),
            (true, Some(false)) => NamedSumStatus::NativeSumMismatch(value),
            _ => NamedSumStatus::ProjectedMatch(value),
        }
    }
}

impl NamedSumObserver for Run<'_> {
    fn ineligible(&self) {
        self.attempt(|| NamedSumStatus::Ineligible);
    }

    fn projected(
        &self,
        column: IntegerColumn<'_>,
        domain: &ValueType,
        native_limits: &ValueLimits,
    ) {
        self.attempt(|| {
            if column.len() > self.limits.rows {
                return NamedSumStatus::RowLimit;
            }
            let bytes = integer_sum::host_staging_bytes(column.len())
                .and_then(|bytes| u64::try_from(bytes).ok());
            let Some(lease) = bytes.and_then(|bytes| self.storage.reserve(bytes).ok()) else {
                return NamedSumStatus::HostLimit;
            };
            let _lease = lease;
            let bounds = Bounds::new(*native_limits, self.cancel.clone());
            match integer_sum::dispatch_column(
                &mut self.kernel.borrow_mut(),
                column,
                domain,
                &bounds,
                self.limits.device_bytes,
            ) {
                Ok(value) => NamedSumStatus::ProjectedMatch(value),
                Err(IntegerSumError::BatchLength | IntegerSumError::Exactness) => {
                    NamedSumStatus::Ineligible
                }
                Err(IntegerSumError::Device(GpuError::Cancelled(cause))) => {
                    NamedSumStatus::Cancelled(cause)
                }
                Err(IntegerSumError::Device(GpuError::Unavailable(cause))) => {
                    NamedSumStatus::Unavailable(cause)
                }
                Err(error) => NamedSumStatus::Failed(error),
            }
        });
    }

    fn settled(&self, value: &Integer) {
        if let NamedSumStatus::ProjectedMatch(projected) = *self.status.borrow() {
            self.same_sum.set(Some(Integer::from(projected) == *value));
        }
    }
}
