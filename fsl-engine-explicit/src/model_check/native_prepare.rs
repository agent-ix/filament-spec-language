// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1070: independent native-kernel preparation budgets.

use filament_checked::key::DeclarationKey;
use filament_exact::NodeKey;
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

/// Stable code for a native-profile admission refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeRefusalCode {
    /// A finite domain needs an explicit finite caller or model bound.
    RequiresExplicitBound,
    /// A construct has no implementation in native profile v1.
    Unsupported,
}

impl NativeRefusalCode {
    /// Stable wire/report spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RequiresExplicitBound => "requires-explicit-bound",
            Self::Unsupported => "unsupported",
        }
    }
}

/// Construct category named by a native admission refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeUnsupportedConstruct {
    /// A binary32 field or parameter.
    Binary32,
    /// Rational values.
    Rational,
    /// An integer without a proven finite interval.
    UnboundedInteger,
    /// Text values.
    Text,
    /// Composite, record, or union values.
    CompositeValue,
    /// Sequence values.
    Sequence,
    /// Set values.
    Set,
    /// Map values.
    Map,
    /// Dynamic relationship extent.
    RelationshipExtent,
    /// Dynamic operation/function call.
    DynamicCall,
    /// An operation with a result value.
    OperationResult,
    /// Random or probabilistic effects.
    ProbabilisticEffect,
    /// Expression outside the profile grammar.
    Expression,
    /// Operation frame outside the profile.
    Frame,
    /// Temporal or liveness request feature outside the profile.
    TemporalRequest,
    /// Reduction outside the profile.
    ReductionRequest,
    /// Fingerprint request member.
    FingerprintRequest,
    /// Spill request member.
    SpillRequest,
}

impl NativeUnsupportedConstruct {
    /// Stable profile spelling for diagnostics and tests.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Binary32 => "binary32",
            Self::Rational => "rational",
            Self::UnboundedInteger => "unbounded-integer",
            Self::Text => "text",
            Self::CompositeValue => "composite-record-union",
            Self::Sequence => "sequence",
            Self::Set => "set",
            Self::Map => "map",
            Self::RelationshipExtent => "relationship-extent",
            Self::DynamicCall => "dynamic-call",
            Self::OperationResult => "operation-result",
            Self::ProbabilisticEffect => "random-probabilistic-effect",
            Self::Expression => "expression-outside-grammar",
            Self::Frame => "frame-outside-profile",
            Self::TemporalRequest => "temporal-request",
            Self::ReductionRequest => "reduction-request",
            Self::FingerprintRequest => "fingerprint-request",
            Self::SpillRequest => "spill-request",
        }
    }
}

/// Source location for a stable native refusal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeRefusalLocus {
    /// Checked declaration and smallest inadmissible child occurrence.
    Checked {
        /// The owning checked declaration occurrence.
        declaration: DeclarationKey,
        /// The checked child node that causes refusal.
        node: NodeKey,
        /// Source artifact id, when supplied by the checked input.
        artifact_id: Option<String>,
        /// Original source coordinates, when supplied by the checked input.
        coordinates: Option<fsl_foundation::SourceCoordinates>,
    },
    /// Request-only feature that has no authored source node.
    RequestMember {
        /// Stable request path such as `request.fingerprint`.
        path: String,
    },
}

/// Stable, source-located refusal from direct native preparation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativePreparationRefusal {
    /// Typed refusal code.
    pub code: NativeRefusalCode,
    /// The exact unsupported construct category.
    pub construct: NativeUnsupportedConstruct,
    /// The checked occurrence or request-member path that caused refusal.
    pub locus: NativeRefusalLocus,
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
            work_units: 0,
            code_bytes: 0,
            last_failure: None,
        }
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

impl fsl_eval::simulation::NativeKernelPreparationMeter for NativePreparationBudget<'_> {
    fn visit(&mut self) -> Result<(), fsl_eval::simulation::NativeKernelPreparationStopped> {
        NativePreparationBudget::visit(self).map_err(|failure| {
            self.last_failure = Some(failure);
            fsl_eval::simulation::NativeKernelPreparationStopped
        })
    }

    fn retain_code(
        &mut self,
        bytes: u64,
    ) -> Result<(), fsl_eval::simulation::NativeKernelPreparationStopped> {
        NativePreparationBudget::retain_code(self, bytes).map_err(|failure| {
            self.last_failure = Some(failure);
            fsl_eval::simulation::NativeKernelPreparationStopped
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Cancel, CancelCause};
    use fsl_foundation::stop_record::{StopCause, StopUnit};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1070-AC-6")]
    fn work_visits_charge_before_the_denied_node() {
        let cancel = Cancel::new();
        let mut budget = NativePreparationBudget::new(
            NativePreparationLimits {
                compile_work_units: 1,
                code_bytes: 8,
            },
            &cancel,
        );
        assert_eq!(budget.visit(), Ok(()));
        assert_eq!(budget.work_units(), 1);
        let stop = budget.visit().unwrap_err().stop_record();
        assert_eq!(stop.cause, StopCause::SearchLimit);
        assert_eq!(stop.setting, Some("model_check.native_prepare_work_units"));
        assert_eq!(stop.bound, Some(1));
        assert_eq!(
            stop.needed.map(|needed| (needed.amount, needed.unit)),
            Some((Needed::AtLeast(2), StopUnit::Count))
        );
        assert_eq!(budget.work_units(), 1);
    }

    #[test]
    #[trace("FR-1070-AC-7")]
    fn code_bytes_are_reserved_before_the_generated_chunk() {
        let cancel = Cancel::new();
        let mut budget = NativePreparationBudget::new(
            NativePreparationLimits {
                compile_work_units: 8,
                code_bytes: 4,
            },
            &cancel,
        );
        assert_eq!(budget.retain_code(4), Ok(()));
        let stop = budget.retain_code(1).unwrap_err().stop_record();
        assert_eq!(stop.cause, StopCause::StorageLimit);
        assert_eq!(stop.setting, Some("model_check.native_prepare_code_bytes"));
        assert_eq!(stop.bound, Some(4));
        assert_eq!(
            stop.needed.map(|needed| (needed.amount, needed.unit)),
            Some((Needed::AtLeast(5), StopUnit::Bytes))
        );
        assert_eq!(budget.code_bytes(), 4);
    }

    #[test]
    #[trace("FR-1070-AC-8")]
    fn cancellation_stops_preparation_before_a_charge() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let mut budget = NativePreparationBudget::new(NativePreparationLimits::default(), &cancel);
        assert_eq!(
            budget.visit(),
            Err(NativePreparationFailure::Cancelled(CancelCause::Requested))
        );
        assert_eq!(budget.work_units(), 0);
        let stop = NativePreparationFailure::Cancelled(CancelCause::Requested).stop_record();
        assert_eq!(stop.cause, StopCause::Cancelled);
        assert_eq!(stop.setting, None);
    }

    #[test]
    #[trace("FR-1070-AC-6")]
    fn neutral_compiler_meter_preserves_the_typed_native_limit() {
        let cancel = Cancel::new();
        let mut budget = NativePreparationBudget::new(
            NativePreparationLimits {
                compile_work_units: 0,
                code_bytes: 0,
            },
            &cancel,
        );
        assert_eq!(
            fsl_eval::simulation::NativeKernelPreparationMeter::visit(&mut budget),
            Err(fsl_eval::simulation::NativeKernelPreparationStopped)
        );
        assert_eq!(
            budget.last_failure(),
            Some(NativePreparationFailure::Limit {
                limit: NativePreparationLimit::CompileWorkUnits,
                bound: 0,
                needed: NativePreparationNeeded::AtLeast(1),
            })
        );
    }
}
