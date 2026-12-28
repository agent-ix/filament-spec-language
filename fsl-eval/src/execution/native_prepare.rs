// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent native-kernel preparation limits and charges.

use filament_exact::{Cancel, Needed};
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use ix_trace_rs::implements;

/// Caller bounds for compiling the admitted native transition kernel.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativePreparationLimits {
    /// Checked-model nodes visited while deriving the layout and kernel.
    pub compile_work_units: u64,
    /// Generated executable and immutable-table bytes retained.
    pub code_bytes: u64,
}

impl Default for NativePreparationLimits {
    fn default() -> Self {
        Self {
            compile_work_units: 16_777_216,
            code_bytes: 67_108_864,
        }
    }
}

/// Which independent native preparation bound stopped compilation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativePreparationLimit {
    /// Checked-model node visits.
    CompileWorkUnits,
    /// Executable and immutable-table output bytes.
    CodeBytes,
}

impl NativePreparationLimit {
    /// The FR-255 setting that raises this bound.
    #[must_use]
    pub const fn setting(self) -> &'static str {
        match self {
            Self::CompileWorkUnits => "model_check.native_prepare_work_units",
            Self::CodeBytes => "model_check.native_prepare_code_bytes",
        }
    }

    const fn unit(self) -> StopUnit {
        match self {
            Self::CompileWorkUnits => StopUnit::Count,
            Self::CodeBytes => StopUnit::Bytes,
        }
    }

    const fn cause(self) -> StopCause {
        match self {
            Self::CompileWorkUnits => StopCause::SearchLimit,
            Self::CodeBytes => StopCause::StorageLimit,
        }
    }
}

/// What the preparation budget knows about the denied charge.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativePreparationNeeded {
    /// The complete required count is known.
    Exact(u64),
    /// At least this amount is required; later output was not derived.
    AtLeast(u64),
    /// Checked arithmetic could not represent the required amount.
    Unrepresentable,
}

impl NativePreparationNeeded {
    const fn to_kernel(self) -> Needed {
        match self {
            Self::Exact(amount) => Needed::Exact(amount),
            Self::AtLeast(amount) => Needed::AtLeast(amount),
            Self::Unrepresentable => Needed::Unrepresentable,
        }
    }
}

/// Typed result of stopping before native search begins.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativePreparationFailure {
    /// A named caller bound denied the next visit or output chunk.
    Limit {
        /// The exhausted native preparation bound.
        limit: NativePreparationLimit,
        /// The configured limit.
        bound: u64,
        /// The measured required amount.
        needed: NativePreparationNeeded,
    },
    /// Caller cancellation interrupted preparation.
    Cancelled(filament_exact::CancelCause),
}

impl NativePreparationFailure {
    /// Convert the typed failure to FR-286's common stop record.
    #[implements("FR-1070-AC-6", "FR-1070-AC-7", "FR-1070-AC-8")]
    #[must_use]
    pub fn stop_record(self) -> StopRecord {
        match self {
            Self::Limit {
                limit,
                bound,
                needed,
            } => StopRecord::limit(
                limit.cause(),
                limit.setting(),
                bound,
                StopNeeded {
                    amount: needed.to_kernel(),
                    unit: limit.unit(),
                },
            )
            .expect("native preparation limits use registered FR-255 settings"),
            Self::Cancelled(cause) => {
                StopRecord::from_kernel(filament_exact::Stop::Cancelled { cause }, "model.check")
                    .expect("cancellation is a registered common stop")
            }
        }
    }
}

/// Meter used only while deriving and emitting a native transition kernel.
pub struct NativePreparationBudget<'a> {
    limits: NativePreparationLimits,
    poll: NativePreparationPoll<'a>,
    caller: Option<&'a Cancel>,
    work_units: u64,
    code_bytes: u64,
    last_failure: Option<NativePreparationFailure>,
}

#[derive(Clone, Copy)]
enum NativePreparationPoll<'a> {
    Cancel(&'a Cancel),
    Bounds(&'a filament_exact::Bounds),
}

impl<'a> NativePreparationBudget<'a> {
    /// Create an empty meter for one request's preparation phase.
    #[must_use]
    pub const fn new(limits: NativePreparationLimits, cancel: &'a Cancel) -> Self {
        Self {
            limits,
            poll: NativePreparationPoll::Cancel(cancel),
            caller: None,
            work_units: 0,
            code_bytes: 0,
            last_failure: None,
        }
    }

    /// Create a meter over the cancellation handle already owned by EN-1's
    /// route context.
    #[must_use]
    pub const fn with_bounds(
        limits: NativePreparationLimits,
        bounds: &'a filament_exact::Bounds,
    ) -> Self {
        Self {
            limits,
            poll: NativePreparationPoll::Bounds(bounds),
            caller: None,
            work_units: 0,
            code_bytes: 0,
            last_failure: None,
        }
    }

    pub(super) fn with_caller(
        limits: NativePreparationLimits,
        bounds: &'a filament_exact::Bounds,
        cancel: &'a Cancel,
    ) -> Self {
        let mut meter = Self::with_bounds(limits, bounds);
        meter.caller = Some(cancel);
        meter
    }

    pub(super) fn check_cancel(&self) -> Result<(), NativePreparationFailure> {
        self.poll()
    }

    /// Charge one checked-node visit before reading that node.
    #[implements("FR-1070-AC-6")]
    pub fn visit(&mut self) -> Result<(), NativePreparationFailure> {
        self.poll()?;
        let Some(needed) = self.work_units.checked_add(1) else {
            return Err(NativePreparationFailure::Limit {
                limit: NativePreparationLimit::CompileWorkUnits,
                bound: self.limits.compile_work_units,
                needed: NativePreparationNeeded::Unrepresentable,
            });
        };
        if needed > self.limits.compile_work_units {
            return Err(NativePreparationFailure::Limit {
                limit: NativePreparationLimit::CompileWorkUnits,
                bound: self.limits.compile_work_units,
                needed: NativePreparationNeeded::AtLeast(needed),
            });
        }
        self.work_units = needed;
        Ok(())
    }

    /// Charge output bytes before retaining the generated chunk.
    #[implements("FR-1070-AC-7")]
    pub fn retain_code(&mut self, bytes: u64) -> Result<(), NativePreparationFailure> {
        self.poll()?;
        let Some(needed) = self.code_bytes.checked_add(bytes) else {
            return Err(NativePreparationFailure::Limit {
                limit: NativePreparationLimit::CodeBytes,
                bound: self.limits.code_bytes,
                needed: NativePreparationNeeded::Unrepresentable,
            });
        };
        if needed > self.limits.code_bytes {
            return Err(NativePreparationFailure::Limit {
                limit: NativePreparationLimit::CodeBytes,
                bound: self.limits.code_bytes,
                needed: NativePreparationNeeded::AtLeast(needed),
            });
        }
        self.code_bytes = needed;
        Ok(())
    }

    /// The charged model-node visits so far.
    #[must_use]
    pub const fn work_units(&self) -> u64 {
        self.work_units
    }

    /// The retained generated code and table bytes so far.
    #[must_use]
    pub const fn code_bytes(&self) -> u64 {
        self.code_bytes
    }

    /// The typed request stop stored by the neutral compiler meter, if any.
    #[must_use]
    pub const fn last_failure(&self) -> Option<NativePreparationFailure> {
        self.last_failure
    }

    fn poll(&self) -> Result<(), NativePreparationFailure> {
        if let Some(cause) = self.caller.and_then(Cancel::cause) {
            return Err(NativePreparationFailure::Cancelled(cause));
        }
        match self.poll {
            NativePreparationPoll::Cancel(cancel) => match cancel.cause() {
                Some(cause) => Err(NativePreparationFailure::Cancelled(cause)),
                None => Ok(()),
            },
            NativePreparationPoll::Bounds(bounds) => bounds.poll().map_err(|stop| match stop {
                filament_exact::Stop::Cancelled { cause } => {
                    NativePreparationFailure::Cancelled(cause)
                }
                _ => NativePreparationFailure::Cancelled(filament_exact::CancelCause::Requested),
            }),
        }
    }
}

impl crate::simulation::NativeKernelPreparationMeter for NativePreparationBudget<'_> {
    fn visit(&mut self) -> Result<(), crate::simulation::NativeKernelPreparationStopped> {
        NativePreparationBudget::visit(self).map_err(|failure| {
            self.last_failure = Some(failure);
            crate::simulation::NativeKernelPreparationStopped
        })
    }

    fn retain_code(
        &mut self,
        bytes: u64,
    ) -> Result<(), crate::simulation::NativeKernelPreparationStopped> {
        NativePreparationBudget::retain_code(self, bytes).map_err(|failure| {
            self.last_failure = Some(failure);
            crate::simulation::NativeKernelPreparationStopped
        })
    }
}
