// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed native admission for preparing the invocation's existing inputs.

use filament_contract_model::{
    CheckedNativeTraversalBudget, CheckedTraversalBudget, CheckedTraversalBudgetError,
    CheckedTraversalCharge, CheckedTraversalFootprint, NativeJoinBudget, NativeJoinLocus,
};
use filament_exact::{Cancel, CancelCause, IntegerDecimalBudget, Reservation, ReservationDenied};
use ix_trace_rs::implements;

/// The unchanged first stop of the original input-preparation context.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum InputPreparationStop {
    /// The original native owner's denial or cancellation, including its paid prefix.
    #[error(transparent)]
    Native(#[from] CheckedTraversalBudgetError),
    /// Cancellation when the direct caller supplied no native ledger.
    #[error("input preparation cancelled: {0:?}")]
    Cancelled(CancelCause),
}

/// The original caller stop or the canonical codec's own preparation failure.
#[derive(Debug, thiserror::Error)]
pub enum InputPreparationFailure {
    /// The original native allowance or cancellation stopped preparation.
    #[error(transparent)]
    Stop(#[from] InputPreparationStop),
    /// The original structural graph/key codec refused.
    #[error(transparent)]
    Graph(#[from] fsl_package_base::wire_id::NativeWireGraphError<InputPreparationStop>),
    /// The original canonical copy or literal codec refused.
    #[error(transparent)]
    Codec(#[from] fsl_package_base::wire_id::WireGraphPreparationError),
}

impl From<filament_contract_model::CheckedNodeComparisonError<InputPreparationStop>>
    for InputPreparationFailure
{
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn from(
        error: filament_contract_model::CheckedNodeComparisonError<InputPreparationStop>,
    ) -> Self {
        match error {
            filament_contract_model::CheckedNodeComparisonError::Budget(original) => {
                Self::Stop(original)
            }
            filament_contract_model::CheckedNodeComparisonError::Allocation {
                requested,
                source,
            } => Self::Graph(
                fsl_package_base::wire_id::NativeWireGraphError::NativeAllocation {
                    requested,
                    source,
                },
            ),
        }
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
            Some(InputPreparationStop::Cancelled(cause))
            | Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
                cause,
                ..
            })) => (
                Code::Cancelled,
                Some(match cause {
                    CancelCause::Requested => "requested",
                    CancelCause::Deadline => "deadline",
                }),
            ),
            Some(InputPreparationStop::Native(
                CheckedTraversalBudgetError::Exhausted { .. }
                | CheckedTraversalBudgetError::ReadStorageExhausted { .. },
            )) => (
                Code::StageLimitExceeded,
                self.limit().map(|limit| limit.kind().catalog_cause()),
            ),
            None => match self {
                Self::Graph(
                    Graph::Wire(_) | Graph::Preparation(Codec::Wire(_) | Codec::Denied),
                )
                | Self::Codec(Codec::Wire(_) | Codec::Denied) => {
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
                    | Codec::Literal(_)
                    | Codec::IdentityCopy(_)
                    | Codec::Integer(_)
                    | Codec::TextPayload(_)
                    | Codec::TextStorage(_)
                    | Codec::Fields(_),
                ) => (Code::ResourceExhausted, None),
                Self::Stop(_) | Self::Graph(Graph::Funding(_)) => {
                    unreachable!("stop-bearing failures were classified above")
                }
            },
        }
    }
    /// The original stop retained through either canonical preparation entry.
    pub fn stop(&self) -> Option<InputPreparationStop> {
        match self {
            Self::Stop(stop)
            | Self::Graph(fsl_package_base::wire_id::NativeWireGraphError::Funding(stop)) => {
                Some(*stop)
            }
            Self::Graph(_) | Self::Codec(_) => None,
        }
    }

    /// The original resource setting, bound and first unpaid attempted total.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn limit(&self) -> Option<fsl_foundation::diagnostic::LimitExceeded> {
        use filament_contract_model::{
            CheckedTraversalBudgetError as Native, NativeJoinChargeKind,
        };
        match self.stop()? {
            InputPreparationStop::Native(Native::Exhausted {
                denied,
                bound,
                paid,
                ..
            }) => {
                let (setting, consumed) = match denied.kind {
                    NativeJoinChargeKind::Work => (fsl_foundation::Setting::I2WorkUnits, paid.work),
                    NativeJoinChargeKind::Storage => {
                        (fsl_foundation::Setting::I2NativeJoinStorage, paid.storage)
                    }
                };
                Some(fsl_foundation::diagnostic::LimitExceeded::new(
                    setting,
                    bound,
                    u128::from(consumed).saturating_add(denied.amount),
                ))
            }
            InputPreparationStop::Native(Native::ReadStorageExhausted {
                requested, bound, ..
            }) => Some(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::I2ReadStorageBytes,
                bound,
                requested,
            )),
            InputPreparationStop::Cancelled(_)
            | InputPreparationStop::Native(Native::Cancelled { .. }) => None,
        }
    }
}

/// A short loan of the original allowance and observing cancellation handle.
/// This adapter creates neither an allowance nor a retained-backing registry.
pub struct InputPreparation<'a> {
    budget: Option<&'a mut NativeJoinBudget>,
    cancel: &'a Cancel,
    locus: NativeJoinLocus,
    stopped: Option<InputPreparationStop>,
}

impl<'a> InputPreparation<'a> {
    /// Borrow the caller's original context at this input coordinate.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn new(
        budget: Option<&'a mut NativeJoinBudget>,
        cancel: &'a Cancel,
        locus: NativeJoinLocus,
    ) -> Self {
        Self {
            budget,
            cancel,
            locus,
            stopped: None,
        }
    }

    /// Admit the actual next traversal or comparison before performing it.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn work(&mut self, units: u128) -> Result<(), InputPreparationStop> {
        self.charge(CheckedTraversalCharge::Work {
            units,
            locus: self.locus,
        })
    }

    /// Admit native logical ownership and its separately reported owned length.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn storage(
        &mut self,
        logical_units: u128,
        owned_bytes: u128,
    ) -> Result<(), InputPreparationStop> {
        self.charge(CheckedTraversalCharge::Storage {
            footprint: CheckedTraversalFootprint {
                logical_units,
                owned_bytes,
            },
            locus: self.locus,
        })
    }

    /// Run an Exact value owner against this same native loan and first stop.
    #[implements("FR-226-AC-13", "FR-752-AC-26", "FR-753-AC-11")]
    pub(crate) fn value_with_funding<T>(
        &mut self,
        run: impl FnOnce(
            &mut dyn FnMut(
                filament_exact::ValueFundingRequest,
            ) -> Result<(), InputPreparationFailure>,
        )
            -> Result<T, filament_exact::ValueFundingError<InputPreparationFailure>>,
    ) -> Result<T, InputPreparationFailure> {
        use filament_exact::{ValueFundingError as Failure, ValueFundingRequest as Request};
        use fsl_package_base::wire_id::WireGraphPreparationError as Codec;
        self.work(0)?;
        let result = run(&mut |event| {
            match event {
                Request::Work { units } => self.work(u128::from(units))?,
                Request::InitializePayload {
                    retention,
                    initialized_bytes,
                } => match retention {
                    filament_exact::ValueRetention::Temporary => {
                        self.work(
                            u128::try_from(initialized_bytes).map_err(|_| Codec::SizeOverflow)?,
                        )?;
                    }
                    filament_exact::ValueRetention::Kept => {
                        self.storage(initialized_bytes as u128, initialized_bytes as u128)?;
                    }
                },
                Request::Reserve { bytes } => {
                    self.charge(CheckedTraversalCharge::AllocationReservation {
                        bytes,
                        locus: self.locus,
                    })?;
                }
                Request::InitializeInteger {
                    previous_limbs32,
                    initialized_limbs32,
                } => {
                    let after = previous_limbs32
                        .checked_add(initialized_limbs32)
                        .ok_or(Codec::SizeOverflow)?;
                    let bytes = after
                        .div_ceil(2)
                        .checked_sub(previous_limbs32.div_ceil(2))
                        .and_then(|limbs| limbs.checked_mul(8))
                        .ok_or(Codec::SizeOverflow)?;
                    self.storage(bytes as u128, bytes as u128)?;
                }
            }
            Ok(())
        });
        if let Some(original) = self.first_stop() {
            return Err(original.into());
        }
        result.map_err(|original| match original {
            Failure::Policy(original) => original,
            Failure::Allocation { requested } => InputPreparationFailure::Codec(
                Codec::IdentityCopy(filament_exact::IdentityCopyError::Allocation { requested }),
            ),
            Failure::Capacity { requested } => InputPreparationFailure::Codec(Codec::IdentityCopy(
                filament_exact::IdentityCopyError::Capacity { requested },
            )),
        })
    }

    /// The first original stop, including one retained behind a native marker.
    pub(crate) fn first_stop(&self) -> Option<InputPreparationStop> {
        self.stopped
    }

    /// Select a coordinate within the same invocation and return its previous coordinate.
    pub(crate) fn replace_locus(&mut self, locus: NativeJoinLocus) -> NativeJoinLocus {
        std::mem::replace(&mut self.locus, locus)
    }

    /// Run one input read at its own coordinate on this same ledger and Cancel.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn at_locus<T>(&mut self, locus: NativeJoinLocus, read: impl FnOnce(&mut Self) -> T) -> T {
        let previous = self.replace_locus(locus);
        let result = read(self);
        self.replace_locus(previous);
        result
    }

    /// Copy an effective identity through this caller's native reservation owner.
    ///
    /// # Errors
    /// The original caller stop or the Exact copy's allocation refusal.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn copy_effective(
        &mut self,
        identity: &filament_exact::EffectiveId,
    ) -> Result<filament_exact::EffectiveId, InputPreparationFailure> {
        self.value_with_funding(|before| {
            identity.try_clone_with_funding(&mut |request| before(request))
        })
    }
}

impl CheckedTraversalBudget for InputPreparation<'_> {
    type Error = InputPreparationStop;

    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn charge(&mut self, event: CheckedTraversalCharge) -> Result<(), Self::Error> {
        if let Some(original) = self.stopped {
            return Err(original);
        }
        let result = match self.budget.as_deref_mut() {
            Some(budget) => CheckedNativeTraversalBudget::new(budget, self.cancel)
                .charge(event)
                .map_err(InputPreparationStop::Native),
            None if self.cancel.poll() => Err(InputPreparationStop::Cancelled(
                self.cancel
                    .cause()
                    .expect("poll retains the original cancellation cause"),
            )),
            None => Ok(()),
        };
        if let Err(original) = result {
            self.stopped = Some(original);
        }
        result
    }
}

impl Reservation for InputPreparation<'_> {
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.charge(CheckedTraversalCharge::AllocationReservation {
            bytes,
            locus: self.locus,
        })
        .map_err(|_| ReservationDenied)
    }
}

impl IntegerDecimalBudget for InputPreparation<'_> {
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        InputPreparation::work(self, units.into()).map_err(|_| ReservationDenied)
    }
}

impl fsl_package_base::internal::native_row::NativeRowFunding for InputPreparation<'_> {
    type Error = InputPreparationStop;

    #[implements("FR-940-AC-67", "FR-940-AC-76", "FR-940-AC-77")]
    fn row_charge(
        &mut self,
        locus: NativeJoinLocus,
        kind: filament_contract_model::NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), Self::Error> {
        let event = match kind {
            filament_contract_model::NativeJoinChargeKind::Work => CheckedTraversalCharge::Work {
                units: amount,
                locus,
            },
            filament_contract_model::NativeJoinChargeKind::Storage => {
                CheckedTraversalCharge::Storage {
                    footprint: CheckedTraversalFootprint {
                        logical_units: amount,
                        owned_bytes: 0,
                    },
                    locus,
                }
            }
        };
        self.charge(event)
    }
}
