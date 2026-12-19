// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed native admission for preparing the invocation's existing inputs.

use filament_contract_model::{
    CheckedNodeComparisonError, CheckedTraversalBudget, NativeJoinBudget, NativeJoinLocus,
};
use filament_exact::{Bounds, CancelCause, Needed, PhysicalStop, Stop, StorageBudget, StorageLease};
use ix_trace_rs::implements;

/// The unchanged first stop of the original input-preparation context: the
/// caller's cancellation, value limit or live-storage refusal.
pub type InputPreparationStop = Stop;

/// The original caller stop or the canonical codec's own preparation failure.
#[derive(Debug, thiserror::Error)]
pub enum InputPreparationFailure {
    /// The original caller's bounds, cancellation or storage owner stopped preparation.
    #[error("input preparation stopped: {0:?}")]
    Stop(InputPreparationStop),
    /// The original structural graph/key codec refused.
    #[error(transparent)]
    Graph(#[from] fsl_package_base::wire_id::NativeWireGraphError<InputPreparationStop>),
    /// The original canonical copy or literal codec refused.
    #[error(transparent)]
    Codec(#[from] fsl_package_base::wire_id::WireGraphPreparationError),
}

impl From<Stop> for InputPreparationFailure {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

impl From<CheckedNodeComparisonError<InputPreparationStop>> for InputPreparationFailure {
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn from(error: CheckedNodeComparisonError<InputPreparationStop>) -> Self {
        match error {
            CheckedNodeComparisonError::Budget(original) => Self::Stop(original),
            CheckedNodeComparisonError::Allocation { requested, source } => Self::Graph(
                fsl_package_base::wire_id::NativeWireGraphError::NativeAllocation {
                    requested,
                    source,
                },
            ),
        }
    }
}

/// The FR-255 setting a live-storage refusal names; other stops name none.
fn stop_setting(stop: &Stop) -> Option<fsl_foundation::Setting> {
    match stop {
        Stop::Physical(PhysicalStop::WorkspaceLimit { .. }) => {
            Some(fsl_foundation::Setting::I2NativeJoinStorage)
        }
        _ => None,
    }
}

/// The amount a refused request needed, saturating when unrepresentable.
fn needed_amount(needed: Needed) -> u128 {
    match needed {
        Needed::Exact(amount) | Needed::AtLeast(amount) => u128::from(amount),
        Needed::Unrepresentable => u128::MAX,
    }
}

impl InputPreparationFailure {
    /// The existing catalog classification of this original preparation failure.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn catalog(&self) -> (fsl_foundation::Code, Option<&'static str>) {
        use fsl_foundation::Code;
        use fsl_package_base::wire_id::{
            NativeWireGraphError as Graph, WireGraphPreparationError as Codec,
        };
        match self.stop() {
            Some(Stop::Cancelled { cause }) => (
                Code::Cancelled,
                Some(match cause {
                    CancelCause::Requested => "requested",
                    CancelCause::Deadline => "deadline",
                }),
            ),
            Some(Stop::ValueLimit { .. } | Stop::Physical(PhysicalStop::WorkspaceLimit { .. })) => {
                (Code::StageLimitExceeded, None)
            }
            Some(Stop::Physical(_)) => (Code::ResourceExhausted, None),
            Some(Stop::Semantic(_)) => {
                (Code::RuntimeInvariant, Some("established-invariant-broken"))
            }
            None => match self {
                Self::Graph(Graph::Wire(_) | Graph::Preparation(Codec::Wire(_)))
                | Self::Codec(Codec::Wire(_)) => {
                    (Code::RuntimeInvariant, Some("established-invariant-broken"))
                }
                Self::Graph(
                    Graph::Allocation(_)
                    | Graph::NativeAllocation { .. }
                    | Graph::SizeOverflow
                    | Graph::Preparation(_),
                )
                | Self::Codec(
                    Codec::Allocation(_)
                    | Codec::NativeAllocation { .. }
                    | Codec::SizeOverflow
                    | Codec::References(_)
                    | Codec::Body(_)
                    | Codec::Integer(_)
                    | Codec::TextPayload(_)
                    | Codec::TextStorage(_)
                    | Codec::Fields(_),
                ) => (Code::ResourceExhausted, None),
                Self::Stop(_) | Self::Graph(Graph::Funding(_)) | Self::Codec(Codec::Stopped(_)) => {
                    unreachable!("stop-bearing failures were classified above")
                }
            },
        }
    }

    /// The original stop retained through either canonical preparation entry.
    pub fn stop(&self) -> Option<&InputPreparationStop> {
        match self {
            Self::Stop(stop)
            | Self::Graph(fsl_package_base::wire_id::NativeWireGraphError::Funding(stop))
            | Self::Codec(fsl_package_base::wire_id::WireGraphPreparationError::Stopped(stop))
            | Self::Graph(fsl_package_base::wire_id::NativeWireGraphError::Preparation(
                fsl_package_base::wire_id::WireGraphPreparationError::Stopped(stop),
            )) => Some(stop),
            Self::Graph(_) | Self::Codec(_) => None,
        }
    }

    /// The original resource setting, bound and attempted total of a live
    /// storage refusal.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn limit(&self) -> Option<fsl_foundation::diagnostic::LimitExceeded> {
        let stop = self.stop()?;
        let setting = stop_setting(stop)?;
        let Stop::Physical(PhysicalStop::WorkspaceLimit {
            bound, requested, ..
        }) = stop
        else {
            return None;
        };
        Some(fsl_foundation::diagnostic::LimitExceeded::new(
            setting,
            *bound,
            needed_amount(*requested),
        ))
    }
}

/// A short loan of the caller's original value bounds, cancellation handle and
/// live storage owner. Bytes it reserves return to the owner when it drops.
pub struct InputPreparation<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    held: Option<StorageLease>,
    locus: NativeJoinLocus,
    stopped: Option<InputPreparationStop>,
}

impl<'a> InputPreparation<'a> {
    /// Borrow the caller's original context at this input coordinate.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn new(bounds: &'a Bounds, storage: &'a StorageBudget, locus: NativeJoinLocus) -> Self {
        Self {
            bounds,
            storage,
            held: None,
            locus,
            stopped: None,
        }
    }

    /// The caller's value bounds and cancellation handle.
    pub(crate) fn bounds(&self) -> &'a Bounds {
        self.bounds
    }

    /// The caller's live storage owner.
    pub(crate) fn storage_owner(&self) -> &'a StorageBudget {
        self.storage
    }

    /// Borrow a native join budget's bounds and storage owner at this coordinate.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn of(budget: &'a NativeJoinBudget, locus: NativeJoinLocus) -> Self {
        Self::new(budget.bounds(), budget.storage(), locus)
    }

    /// Observe cancellation before the next traversal or comparison step.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn work(&mut self, _units: u128) -> Result<(), InputPreparationStop> {
        self.admit(|this| this.bounds.poll())
    }

    /// Reserve the bytes the caller will own from the live storage owner.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn storage(
        &mut self,
        _logical_units: u128,
        owned_bytes: u128,
    ) -> Result<(), InputPreparationStop> {
        self.reserve_bytes(owned_bytes)
    }

    /// Reserve `bytes` more for this phase.
    pub(crate) fn reserve_bytes(&mut self, bytes: u128) -> Result<(), InputPreparationStop> {
        self.admit(|this| {
            this.bounds.poll()?;
            let held = match this.held.take() {
                Some(held) => held,
                None => this.storage.reserve(0)?,
            };
            let mut held = held;
            let total = u128::from(held.bytes()).saturating_add(bytes);
            let total = u64::try_from(total).map_err(|_| {
                Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                })
            })?;
            let result = held.resize(total);
            this.held = Some(held);
            result
        })
    }

    fn admit(
        &mut self,
        step: impl FnOnce(&mut Self) -> Result<(), Stop>,
    ) -> Result<(), InputPreparationStop> {
        if let Some(original) = &self.stopped {
            return Err(original.clone());
        }
        match step(self) {
            Ok(()) => Ok(()),
            Err(stop) => {
                self.stopped = Some(stop.clone());
                Err(stop)
            }
        }
    }

    /// End the loan, keeping the bytes it reserved for the value it built.
    pub(crate) fn into_held(self) -> Option<StorageLease> {
        self.held
    }

    /// The first original stop this loan recorded.
    pub(crate) fn first_stop(&self) -> Option<InputPreparationStop> {
        self.stopped.clone()
    }

    /// Select a coordinate within the same invocation and return its previous coordinate.
    pub(crate) fn replace_locus(&mut self, locus: NativeJoinLocus) -> NativeJoinLocus {
        std::mem::replace(&mut self.locus, locus)
    }

    /// The coordinate this loan currently charges.
    pub(crate) fn locus(&self) -> NativeJoinLocus {
        self.locus
    }

    /// Run one input read at its own coordinate on this same owner.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn at_locus<T>(&mut self, locus: NativeJoinLocus, read: impl FnOnce(&mut Self) -> T) -> T {
        let previous = self.replace_locus(locus);
        let result = read(self);
        self.replace_locus(previous);
        result
    }

    /// Copy an effective identity after observing cancellation.
    ///
    /// # Errors
    /// The original caller stop.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn copy_effective(
        &mut self,
        identity: &filament_exact::EffectiveId,
    ) -> Result<filament_exact::EffectiveId, InputPreparationFailure> {
        self.work(0)?;
        Ok(identity.clone())
    }
}

impl CheckedTraversalBudget for InputPreparation<'_> {
    type Error = InputPreparationStop;

    fn bounds(&self) -> &Bounds {
        self.bounds
    }

    fn storage(&self) -> &StorageBudget {
        self.storage
    }
}

impl crate::native_row::NativeRowFunding for InputPreparation<'_> {
    type Error = InputPreparationStop;

    #[implements("FR-940-AC-67", "FR-940-AC-76", "FR-940-AC-77")]
    fn row_charge(
        &mut self,
        _locus: NativeJoinLocus,
        kind: crate::native_row::NativeChargeKind,
        amount: u128,
    ) -> Result<(), Self::Error> {
        match kind {
            crate::native_row::NativeChargeKind::Work => self.work(amount),
            crate::native_row::NativeChargeKind::Storage => self.reserve_bytes(amount),
        }
    }
}
