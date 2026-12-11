// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original scalar ledger for policy representation and instance storage.
use filament_canonical::{Error, Reservation, ReservationDenied, Sink};
use filament_exact::{CancelCause, Charge, ChargePoint, Incomplete, Integer, Meter};
use std::cell::RefCell;
use std::mem::size_of;

/// The FSL-owned error conversion needed by the source-free policy ledger.
pub trait PolicyBudgetFailure: Sized {
    /// Invalid size or UTF-8 state.
    fn invalid() -> Self;
    /// The original caller cancellation.
    fn cancelled(cause: CancelCause) -> Self;
    /// The original scalar accounting failure.
    fn accounting(incomplete: Incomplete) -> Self;
    /// The original encoding or allocation failure.
    fn encoding(error: Error) -> Self;
}

/// The policy ledger over the caller's meter and error type.
pub struct Budget<'a, E> {
    meter: RefCell<&'a mut Meter>,
    stopped: RefCell<Option<E>>,
}
impl<E: PolicyBudgetFailure> Budget<'_, E> {
    /// Create a policy budget over the caller's existing meter.
    pub fn new(meter: &mut Meter) -> Budget<'_, E> {
        Budget {
            meter: RefCell::new(meter),
            stopped: RefCell::new(None),
        }
    }

    /// Admit one charge against the caller's existing meter.
    pub fn pay(&self, charge: Charge) -> Result<(), E> {
        let mut meter = self.meter.borrow_mut();
        if let Some(cause) = meter.cancel().and_then(filament_exact::Cancel::cause) {
            return Err(E::cancelled(cause));
        }
        match meter.charge(charge) {
            Ok(()) => Ok(()),
            Err(incomplete) => Err(
                match meter.cancel().and_then(filament_exact::Cancel::cause) {
                    Some(cause) => E::cancelled(cause),
                    None => E::accounting(incomplete),
                },
            ),
        }
    }
    /// Admit model work units.
    pub fn work(&self, units: usize) -> Result<(), E> {
        self.pay(Charge::new(ChargePoint::ModelCandidate).work(Integer::from(units)))
    }
    /// Reserve retained bytes.
    pub fn reserve(&self, bytes: usize) -> Result<(), E> {
        self.pay(
            Charge::new(ChargePoint::ModelCandidate)
                .work(Integer::zero())
                .results(u64::try_from(bytes).map_err(|_| E::invalid())?),
        )
    }
    /// Admit and perform vector growth before inserting `extra` values.
    pub fn growth<T>(&self, values: &mut Vec<T>, extra: usize) -> Result<(), E> {
        let needed = values.len().checked_add(extra).ok_or_else(E::invalid)?;
        if needed > values.capacity() {
            self.reserve(needed.checked_mul(size_of::<T>()).ok_or_else(E::invalid)?)?;
            values
                .try_reserve_exact(needed - values.len())
                .map_err(|_| {
                    E::encoding(Error::Allocation {
                        requested: needed.saturating_mul(size_of::<T>()),
                    })
                })?;
        }
        Ok(())
    }
    /// Account for and append a byte slice.
    pub fn copy(&self, output: &mut Vec<u8>, bytes: &[u8]) -> Result<(), E> {
        self.work(bytes.len())?;
        self.growth(output, bytes.len())?;
        output.extend_from_slice(bytes);
        Ok(())
    }
    /// Compare byte slices while charging each compared byte.
    pub fn compare_bytes(&self, left: &[u8], right: &[u8]) -> Result<std::cmp::Ordering, E> {
        for (left, right) in left.iter().zip(right) {
            self.work(1)?;
            let order = left.cmp(right);
            if order != std::cmp::Ordering::Equal {
                return Ok(order);
            }
        }
        self.work(1)?;
        Ok(left.len().cmp(&right.len()))
    }
    /// Compare declaration identities in their established order.
    pub fn compare_declarations(
        &self,
        left: &filament_checked::key::DeclarationKey,
        right: &filament_checked::key::DeclarationKey,
    ) -> Result<std::cmp::Ordering, E> {
        self.work(1)?;
        let order = self.compare_bytes(left.package.as_bytes(), right.package.as_bytes())?;
        if order != std::cmp::Ordering::Equal {
            return Ok(order);
        }
        self.compare_bytes(left.node.as_bytes(), right.node.as_bytes())
    }
    /// Copy text into caller-budgeted owned storage.
    pub fn text(&self, text: &str) -> Result<String, E> {
        let mut bytes = Vec::new();
        self.copy(&mut bytes, text.as_bytes())?;
        self.work(bytes.len())?;
        String::from_utf8(bytes).map_err(|_| E::invalid())
    }
    /// Compare effective identities in their established order.
    pub fn compare_effectives(
        &self,
        left: &filament_exact::EffectiveId,
        right: &filament_exact::EffectiveId,
    ) -> Result<std::cmp::Ordering, E> {
        self.work(1)?;
        let order = left.owner_chain().len().cmp(&right.owner_chain().len());
        if order != std::cmp::Ordering::Equal {
            return Ok(order);
        }
        for (left, right) in left.owner_chain().iter().zip(right.owner_chain()) {
            self.work(1)?;
            let order =
                self.compare_bytes(left.package().as_bytes(), right.package().as_bytes())?;
            if order != std::cmp::Ordering::Equal {
                return Ok(order);
            }
            let order = self.compare_bytes(left.node().as_bytes(), right.node().as_bytes())?;
            if order != std::cmp::Ordering::Equal {
                return Ok(order);
            }
        }
        Ok(std::cmp::Ordering::Equal)
    }
    /// Test effective identity equality while charging traversal.
    pub fn equal_effectives(
        &self,
        left: &filament_exact::EffectiveId,
        right: &filament_exact::EffectiveId,
    ) -> Result<bool, E> {
        self.work(1)?;
        if left.owner_chain().len() != right.owner_chain().len() {
            return Ok(false);
        }
        for (left, right) in left.owner_chain().iter().zip(right.owner_chain()) {
            self.work(1)?;
            if self.compare_bytes(left.package().as_bytes(), right.package().as_bytes())?
                != std::cmp::Ordering::Equal
                || self.compare_bytes(left.node().as_bytes(), right.node().as_bytes())?
                    != std::cmp::Ordering::Equal
            {
                return Ok(false);
            }
        }
        Ok(true)
    }
    /// Clone an effective identity under the existing caller's budget.
    pub fn effective(
        &self,
        effective: &filament_exact::EffectiveId,
    ) -> Result<filament_exact::EffectiveId, E> {
        for original in effective.owner_chain() {
            self.work(1)?;
            self.work(original.package().len())?;
            self.work(original.node().len())?;
        }
        effective
            .try_clone_with(&mut |bytes| self.reserve(bytes))
            .map_err(|error| match error {
                filament_exact::IdentityCopyError::Policy(error) => error,
                filament_exact::IdentityCopyError::Allocation { requested }
                | filament_exact::IdentityCopyError::Capacity { requested } => {
                    E::encoding(Error::Allocation { requested })
                }
            })
    }
    /// Preserve the first policy failure while unwinding through a writer.
    pub fn bridge(&self, error: E) -> Error {
        if self.stopped.borrow().is_none() {
            *self.stopped.borrow_mut() = Some(error);
        }
        Error::ReservationDenied { requested: 0 }
    }
    /// Admit an event and map refusal to the canonical writer error.
    pub fn event(&self, units: usize) -> Result<(), Error> {
        self.work(units).map_err(|error| self.bridge(error))
    }

    /// Take the first policy error retained while a writer unwound.
    pub fn take_stopped(&self) -> Option<E> {
        self.stopped.borrow_mut().take()
    }
}
/// Reservation adapter that charges the policy budget.
pub struct Provision<'a, 'm, E>(
    /// The shared policy budget.
    pub &'a Budget<'m, E>,
);
impl<E: PolicyBudgetFailure> Reservation for Provision<'_, '_, E> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0.reserve(bytes).map_err(|error| {
            self.0.bridge(error);
            ReservationDenied
        })
    }
}
/// Canonical byte sink backed by policy-budgeted storage.
pub struct Output<'a, 'm, E> {
    /// The shared policy budget used by this output.
    pub budget: &'a Budget<'m, E>,
    /// Bytes accepted by the output sink.
    pub bytes: Vec<u8>,
}
impl<E: PolicyBudgetFailure> Sink for Output<'_, '_, E> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.budget
            .copy(&mut self.bytes, bytes)
            .map_err(|error| self.budget.bridge(error))
    }
}

/// Borrow the existing FR-181 declaration projection for ordering instances.
pub fn declaration_bytes<E: PolicyBudgetFailure>(
    key: &filament_checked::key::DeclarationKey,
    budget: &Budget<'_, E>,
) -> Result<Vec<u8>, E> {
    let mut output = Output {
        budget,
        bytes: Vec::new(),
    };
    let mut reservation = Provision(budget);
    let mut writer = filament_canonical::Writer::with_reservation(
        &mut output,
        filament_canonical::Limits::new(u64::MAX),
        &mut reservation,
    );
    let result = (|| {
        budget.event(1)?;
        writer.begin_object()?;
        budget.event(4 + key.node.len())?;
        writer.name("node")?;
        writer.string(&key.node)?;
        budget.event(7 + key.package.len())?;
        writer.name("package")?;
        writer.string(&key.package)?;
        writer.end_object()?;
        writer.finish().map(|_| ())
    })();
    if let Some(error) = budget.stopped.borrow_mut().take() {
        return Err(error);
    }
    result.map_err(E::encoding)?;
    Ok(output.bytes)
}
