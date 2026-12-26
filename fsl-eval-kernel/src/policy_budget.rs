// SPDX-License-Identifier: AGPL-3.0-or-later
//! The bounded ledger for policy representation and instance storage.
use filament_canonical::{Error, Reservation, ReservationDenied, Sink};
use filament_exact::{
    Bounds, CancelCause, OriginalDeclarationKey, Stop, StorageBudget, StorageLease,
};
use std::cell::RefCell;
use std::mem::size_of;

/// The FSL-owned error conversion needed by the source-free policy ledger.
pub trait PolicyBudgetFailure: Sized {
    /// Invalid size or UTF-8 state.
    fn invalid() -> Self;
    /// The original caller cancellation.
    fn cancelled(cause: CancelCause) -> Self;
    /// A kernel bound or storage stop other than cancellation.
    fn stopped(stop: Stop) -> Self;
    /// The original encoding or allocation failure.
    fn encoding(error: Error) -> Self;
}

/// The policy ledger over the caller's bounds, storage owner and error type.
/// Reserved bytes stay leased until the ledger drops.
pub struct Budget<'a, E> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    leases: RefCell<Vec<StorageLease>>,
    retained: RefCell<Vec<StorageLease>>,
    stopped: RefCell<Option<E>>,
}
impl<'a, E: PolicyBudgetFailure> Budget<'a, E> {
    /// Create a policy budget over the caller's bounds and storage owner.
    pub fn new(bounds: &'a Bounds, storage: &'a StorageBudget) -> Self {
        Budget {
            bounds,
            storage,
            leases: RefCell::new(Vec::new()),
            retained: RefCell::new(Vec::new()),
            stopped: RefCell::new(None),
        }
    }

    /// The caller's value bounds.
    pub fn bounds(&self) -> &'a Bounds {
        self.bounds
    }

    /// The caller's storage owner.
    pub fn storage(&self) -> &'a StorageBudget {
        self.storage
    }

    /// Convert a kernel stop to the caller's error: cancellation keeps its
    /// own cause and is never a bound.
    pub fn stop(stop: Stop) -> E {
        match stop {
            Stop::Cancelled { cause } => E::cancelled(cause),
            other => E::stopped(other),
        }
    }

    /// Poll the caller's cancellation before work.
    pub fn poll(&self) -> Result<(), E> {
        self.bounds.poll().map_err(Self::stop)
    }

    /// Admit model work: poll cancellation. Work is not a counted limit.
    pub fn work(&self, _units: usize) -> Result<(), E> {
        self.poll()
    }
    /// Reserve retained bytes against the storage owner, held until the
    /// ledger drops.
    pub fn reserve(&self, bytes: usize) -> Result<(), E> {
        let lease = self.lease(bytes)?;
        self.leases.borrow_mut().push(lease);
        Ok(())
    }
    /// Reserve bytes the caller keeps past this ledger: the lease moves to
    /// [`Budget::take_retained`] instead of dropping with the ledger.
    pub fn reserve_retained(&self, bytes: usize) -> Result<(), E> {
        let lease = self.lease(bytes)?;
        self.retained.borrow_mut().push(lease);
        Ok(())
    }
    /// Move every lease out of the ledger, retained or not, to the caller.
    pub fn take_all(&self) -> Vec<StorageLease> {
        let mut all = std::mem::take(&mut *self.leases.borrow_mut());
        all.append(&mut self.retained.borrow_mut());
        all
    }
    /// Move the leases reserved with [`Budget::reserve_retained`] to the
    /// caller.
    pub fn take_retained(&self) -> Vec<StorageLease> {
        std::mem::take(&mut *self.retained.borrow_mut())
    }
    fn lease(&self, bytes: usize) -> Result<StorageLease, E> {
        self.poll()?;
        let bytes = u64::try_from(bytes).map_err(|_| E::invalid())?;
        self.storage.reserve(bytes).map_err(Self::stop)
    }
    /// Admit and perform vector growth before inserting `extra` values.
    pub fn growth<T>(&self, values: &mut Vec<T>, extra: usize) -> Result<(), E> {
        self.grow(values, extra, Self::reserve)
    }
    /// As [`Budget::growth`], for a vector the caller keeps past this ledger.
    pub fn growth_retained<T>(&self, values: &mut Vec<T>, extra: usize) -> Result<(), E> {
        self.grow(values, extra, Self::reserve_retained)
    }
    fn grow<T>(
        &self,
        values: &mut Vec<T>,
        extra: usize,
        reserve: fn(&Self, usize) -> Result<(), E>,
    ) -> Result<(), E> {
        let needed = values.len().checked_add(extra).ok_or_else(E::invalid)?;
        let capacity = values.capacity();
        if needed > capacity {
            let target = needed.max(capacity.saturating_mul(2));
            let delta = (target - capacity)
                .checked_mul(size_of::<T>())
                .ok_or_else(E::invalid)?;
            reserve(self, delta)?;
            values
                .try_reserve_exact(target - values.len())
                .map_err(|_| {
                    E::encoding(Error::Allocation {
                        requested: target.saturating_mul(size_of::<T>()),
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
    #[ix_trace_rs::implements("NFR-011-AC-4")]
    pub fn effective(
        &self,
        effective: &filament_exact::EffectiveId,
    ) -> Result<filament_exact::EffectiveId, E> {
        for original in effective.owner_chain() {
            self.work(1)?;
            self.work(original.package().len())?;
            self.work(original.node().len())?;
        }
        let links = effective.owner_chain().iter().map(|original| {
            OriginalDeclarationKey::construct(
                original.package().to_owned(),
                original.node().to_owned(),
                self.bounds,
                self.storage,
            )
        });
        filament_exact::EffectiveId::from_chain(links, self.bounds, self.storage)
            .map_err(Self::stop)?
            .ok_or_else(E::invalid)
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::automaton::TimedClaimError;
    use filament_exact::{Cancel, EffectiveId, StorageClass, ValueLimits};
    use ix_trace_rs::trace;

    /// The bytes allocated to clone a held identity of `links` declarations.
    fn bytes_to_clone(links: usize) -> u64 {
        let limits = ValueLimits {
            integer_bits: 1 << 10,
            decimal_digits: 1 << 10,
            scale_expansion: 1 << 10,
            text_input_bytes: 1 << 20,
            text_scalars: 1 << 20,
            normalized_scalars: 1 << 20,
            unit_edges: 1 << 10,
            value_occurrences: 1 << 20,
        };
        let bounds = Bounds::new(limits, Cancel::new());
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 30);
        let keys = (0..links).map(|level| {
            let node = format!("n{level:06}");
            OriginalDeclarationKey::construct("p".to_owned(), node, &bounds, &storage)
        });
        let held = EffectiveId::from_chain(keys, &bounds, &storage);
        let held = held.ok().flatten().expect("the chain builds");
        let budget = Budget::<TimedClaimError>::new(&bounds, &storage);
        let mut cloned = None;
        let measured = allocation_counter::measure(|| cloned = budget.effective(&held).ok());
        assert_eq!(cloned, Some(held));
        measured.bytes_total
    }

    #[trace("NFR-011-AC-4")]
    #[test]
    fn cloning_a_held_owner_chain_allocates_in_proportion_to_its_length() {
        let _ = allocation_counter::measure(|| {});
        let (short, long) = (bytes_to_clone(256), bytes_to_clone(1024));
        assert!(long < 6 * short, "{short} bytes became {long}");
    }
}
