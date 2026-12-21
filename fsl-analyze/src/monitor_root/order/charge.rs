// SPDX-License-Identifier: AGPL-3.0-or-later
//! Charge the canonical writer and its separate output before either grows.

use std::cell::RefCell;

use filament_canonical::{Encode, Error, Limits, Reservation, ReservationDenied, Sink};

use crate::monitor_root::progress::charge::Charge;
use crate::monitor_root::PlanAuthorityRefusal;

use super::{ModelStepOrder, ModelStepOrderRefusal, ModelStepOrderRefusalCode};

struct Accounting<'call, 'budget> {
    charge: RefCell<&'call mut Charge<'budget>>,
    refusal: RefCell<Option<PlanAuthorityRefusal>>,
}

impl Accounting<'_, '_> {
    fn reserve(&self, bytes: usize) -> Result<(), ReservationDenied> {
        let result = self.charge.borrow_mut().storage(bytes);
        match result {
            Ok(()) => Ok(()),
            Err(error) => {
                // The writer stops at its first denied growth. Retain the
                // route's stop, not an encoder surrogate.
                if self.refusal.borrow().is_none() {
                    *self.refusal.borrow_mut() = Some(error);
                }
                Err(ReservationDenied)
            }
        }
    }
}

struct WriterBudget<'account, 'call, 'budget>(&'account Accounting<'call, 'budget>);

impl Reservation for WriterBudget<'_, '_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0.reserve(bytes)
    }
}

struct Output<'account, 'call, 'budget> {
    accounting: &'account Accounting<'call, 'budget>,
    bytes: Vec<u8>,
}

impl Sink for Output<'_, '_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        // A metered writer retains its complete output and calls the sink
        // only after finishing it. The sink is outside the writer's own
        // reservation contract, so its owned copy needs separate permission.
        self.accounting
            .reserve(bytes.len())
            .map_err(|ReservationDenied| Error::ReservationDenied {
                requested: bytes.len(),
            })?;
        self.bytes
            .try_reserve_exact(bytes.len())
            .map_err(|_| Error::Allocation {
                requested: bytes.len(),
            })?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

pub(super) fn encode(
    value: &impl Encode,
    limits: Limits,
    charge: &mut Charge<'_>,
) -> Result<ModelStepOrder, PlanAuthorityRefusal> {
    // The output container itself is retained by ModelStepOrder. The two
    // callbacks borrow this one charge and run sequentially; RefCell holds
    // only their shared mutable borrow.
    charge.storage(std::mem::size_of::<Vec<u8>>())?;
    let accounting = Accounting {
        charge: RefCell::new(charge),
        refusal: RefCell::new(None),
    };
    let mut reservation = WriterBudget(&accounting);
    let mut output = Output {
        accounting: &accounting,
        bytes: Vec::new(),
    };
    let result =
        filament_canonical::encode_with_reservation(&mut output, value, limits, &mut reservation);
    if let Some(error) = accounting.refusal.borrow_mut().take() {
        return Err(error);
    }
    result.map_err(|encoding| ModelStepOrderRefusal {
        code: ModelStepOrderRefusalCode::Encoding,
        encoding: Some(encoding),
        stop: None,
    })?;
    Ok(ModelStepOrder {
        bytes: output.bytes,
    })
}

#[cfg(test)]
mod tests {
    use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
    use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass};
    use ix_trace_rs::trace;

    use super::*;

    struct Value;

    impl Encode for Value {
        fn encode_into<S: Sink + ?Sized>(
            &self,
            writer: &mut filament_canonical::Writer<'_, S>,
        ) -> Result<(), Error> {
            writer.begin_object()?;
            writer.name("source")?;
            writer.string("dense")?;
            writer.name("kind")?;
            writer.string("model-step")?;
            writer.end_object()
        }
    }

    fn locus() -> NativeJoinLocus {
        NativeJoinLocus {
            source: NativeJoinLocusSource::ReachedRow(37),
            form: "fsl_authority_selection",
        }
    }

    /// Encode the value under a budget bound to a route observing `cancel`
    /// and a workspace owner of `storage` bytes; the owner is returned so a
    /// test can read what stays reserved.
    fn materialize(
        storage: u64,
        cancel: &Cancel,
    ) -> (Result<ModelStepOrder, PlanAuthorityRefusal>, StorageBudget) {
        let root = crate::test_context::TestRoot::with_cancel(cancel);
        let exec = root.exec();
        let owner = StorageBudget::new(StorageClass::Workspace, storage);
        let mut budget =
            NativeJoinBudget::new(u64::MAX, storage).with_execution(exec.bounds(), &owner);
        let result = encode(
            &Value,
            Limits::new(1 << 16),
            &mut Charge::new(&mut budget, locus()),
        );
        (result, owner)
    }

    #[test]
    #[trace("TC-1081", "FR-251-AC-49")]
    fn writer_reservations_and_output_copy_share_one_storage_owner() {
        let (result, owner) = materialize(1 << 20, &Cancel::new());
        let result = result.unwrap();
        assert_eq!(result.bytes(), br#"{"kind":"model-step","source":"dense"}"#);
        // Every lease is released once the selection ends.
        assert_eq!(owner.live(), 0);
    }

    #[test]
    #[trace("TC-1081", "FR-251-AC-49")]
    fn a_short_owner_or_a_cancelled_route_retains_the_stop() {
        let (short, _) = materialize(8, &Cancel::new());
        let Err(PlanAuthorityRefusal::Stopped { stop, locus: at }) = short else {
            panic!("writer returned an encoder surrogate instead of the owner's stop");
        };
        assert!(matches!(
            stop,
            Stop::Physical(PhysicalStop::WorkspaceLimit { .. })
        ));
        assert_eq!(at, locus());
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let (cancelled, _) = materialize(1 << 20, &cancel);
        assert!(matches!(
            cancelled,
            Err(PlanAuthorityRefusal::Stopped {
                stop: Stop::Cancelled {
                    cause: CancelCause::Requested
                },
                ..
            })
        ));
    }
}
