// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-76 and FR-255-AC-77: the evaluator's two live storage owners.
//!
//! The session owner (`storage.session_bytes`) bounds suspended tasks and
//! pending operands; the builder owner (`storage.builder_bytes`) bounds a
//! collection being built, its element payloads and the keys the kernel forms
//! it with. Each growth reserves on its owner before the allocation, a denied
//! reservation leaves the structure unchanged, and every reserved byte returns
//! to the owner when the structure is dropped. A reservation that does not fit
//! is a `storage-limit` stop naming the owner's setting, never an allocation
//! failure.

use alloc::{boxed::Box, vec::Vec};

use filament_exact::{
    form, form_grouped, length_amount, Bounds, CollectionType, Needed, Outcome, PhysicalStop, Stop,
    StorageBudget, StorageClass, StorageLease, Value,
};
use ix_trace_rs::implements;

use crate::exec::{Exec, StorageOwner};
use crate::setting::Setting;
use crate::stop_record::{NotAStop, StopRecord};

/// The setting that bounds suspended tasks and pending operands.
pub const SESSION_BYTES_SETTING: &str = "storage.session_bytes";
/// The setting that bounds collection builders and their key bytes.
pub const BUILDER_BYTES_SETTING: &str = "storage.builder_bytes";

/// The session and builder owners of one evaluation. Clones share the
/// owners, so nested evaluation reserves against the same live totals.
#[derive(Clone, Debug)]
pub struct EvalStorage {
    session: StorageOwner,
    builder: StorageOwner,
}

impl EvalStorage {
    /// Owners with `session_bytes` and `builder_bytes` live bytes.
    #[must_use]
    pub fn new(session_bytes: u64, builder_bytes: u64) -> Self {
        Self {
            session: StorageOwner::new(
                StorageBudget::new(StorageClass::Pending, session_bytes),
                SESSION_BYTES_SETTING,
            ),
            builder: StorageOwner::new(
                StorageBudget::new(StorageClass::Builder, builder_bytes),
                BUILDER_BYTES_SETTING,
            ),
        }
    }

    /// Owners at the published `storage.session_bytes` and
    /// `storage.builder_bytes` defaults.
    #[must_use]
    pub fn defaults() -> Self {
        Self::new(
            Setting::StorageSessionBytes.default_bound().unwrap_or(0),
            Setting::StorageBuilderBytes.default_bound().unwrap_or(0),
        )
    }

    /// The owner of suspended tasks and pending operands.
    #[must_use]
    pub const fn session(&self) -> &StorageOwner {
        &self.session
    }

    /// The owner of collection builders and their keys.
    #[must_use]
    pub const fn builder(&self) -> &StorageOwner {
        &self.builder
    }

    /// The common record for a kernel stop reached in this evaluation. A
    /// storage stop names the setting of the owner whose class it carries.
    ///
    /// # Errors
    ///
    /// Returns [`NotAStop`] for a semantic refusal or a physical allocation or
    /// capacity failure, which have their own outcomes.
    #[implements("FR-255-AC-76", "FR-255-AC-77")]
    pub fn stop_record(&self, exec: &Exec<'_>, stop: Stop) -> Result<Box<StopRecord>, NotAStop> {
        let setting = match &stop {
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Pending,
                ..
            }) => Some(self.session.setting()),
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Builder,
                ..
            }) => Some(self.builder.setting()),
            _ => None,
        };
        let mut record = exec.stop_record(stop)?;
        if setting.is_some() {
            record.setting = setting;
        }
        Ok(record)
    }
}

/// A stack or list whose slots are reserved on a storage owner before each
/// growth and released when it is dropped.
#[derive(Debug)]
pub struct LeasedVec<T> {
    items: Vec<T>,
    owner: StorageBudget,
    lease: StorageLease,
}

impl<T> LeasedVec<T> {
    /// An empty list reserving against `owner`.
    ///
    /// # Errors
    ///
    /// Never for an empty list; the signature carries the owner's stop.
    pub fn new(owner: &StorageOwner) -> Result<Self, Stop> {
        Self::on_budget(owner.budget())
    }

    /// An empty list reserving against the caller's existing byte budget.
    pub fn on_budget(budget: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            items: Vec::new(),
            owner: budget.clone(),
            lease: budget.reserve(0)?,
        })
    }

    /// Remove every item without releasing the list's backing storage.
    pub fn drain(&mut self) -> impl Iterator<Item = T> + '_ {
        self.items.drain(..)
    }

    /// Bytes this list holds on its owner.
    #[must_use]
    pub fn reserved_bytes(&self) -> u64 {
        self.lease.bytes()
    }

    /// Number of items.
    #[must_use]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    /// Whether the list is empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// The items in order.
    #[must_use]
    pub fn as_slice(&self) -> &[T] {
        &self.items
    }

    /// The items in order, mutably.
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.items
    }

    /// The last item.
    #[must_use]
    pub fn last(&self) -> Option<&T> {
        self.items.last()
    }

    /// The last item, mutably.
    pub fn last_mut(&mut self) -> Option<&mut T> {
        self.items.last_mut()
    }

    /// Remove and return the last item. Its slot stays reserved for reuse.
    pub fn pop(&mut self) -> Option<T> {
        self.items.pop()
    }

    /// Drop the items after the first `len`. Their slots stay reserved.
    pub fn truncate(&mut self, len: usize) {
        self.items.truncate(len);
    }

    /// Append `item`, reserving its slot on the owner before the list grows.
    ///
    /// # Errors
    ///
    /// The owner's `WorkspaceLimit` when one more slot does not fit, or an
    /// allocation failure after a fitting reservation; either leaves the list
    /// and the owner's live total unchanged.
    #[implements("FR-255-AC-76", "FR-255-AC-77")]
    pub fn push(&mut self, item: T) -> Result<(), Stop> {
        if self.items.len() == self.items.capacity() {
            self.grow()?;
        }
        self.items.push(item);
        Ok(())
    }

    /// Take the items, releasing their reservation.
    #[must_use]
    pub fn into_vec(self) -> Vec<T> {
        self.items
    }

    fn grow(&mut self) -> Result<(), Stop> {
        let size = core::mem::size_of::<T>();
        let len = self.items.len();
        let needed = len.checked_add(1).ok_or(capacity())?;
        let doubled = len.saturating_mul(2).max(4);
        let target = if size == 0 {
            doubled
        } else {
            let free = self.owner.bound().saturating_sub(self.owner.live());
            let fitting = usize::try_from(free / length_amount(size)).unwrap_or(usize::MAX);
            doubled.min(len.saturating_add(fitting)).max(needed)
        };
        let previous = self.lease.bytes();
        let bytes = |count: usize| count.checked_mul(size).map(length_amount).ok_or(capacity());
        if let Err(stop) = self.lease.resize(bytes(target)?) {
            if target == needed {
                return Err(stop);
            }
            self.lease.resize(bytes(needed)?)?;
            return self.allocate(needed, previous);
        }
        self.allocate(target, previous)
    }

    fn allocate(&mut self, slots: usize, previous: u64) -> Result<(), Stop> {
        let additional = slots - self.items.len();
        if self.items.try_reserve_exact(additional).is_err() {
            // Shrinking a lease releases bytes and cannot be denied.
            let _released = self.lease.resize(previous);
            return Err(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: additional.saturating_mul(core::mem::size_of::<T>()),
            }));
        }
        Ok(())
    }
}

/// A collection under construction: its occurrence slots and the retained
/// payload of every occurrence, duplicates included, are reserved on the
/// builder owner before the builder grows. Formation hands the occurrences to
/// the kernel, which reserves its source, key and retained bytes on the same
/// owner, so the formed collection keeps its retained bytes there until it is
/// dropped.
#[derive(Debug)]
pub struct CollectionBuilder {
    occurrences: LeasedVec<Value>,
    payload: StorageLease,
}

impl CollectionBuilder {
    /// An empty builder reserving against the builder owner.
    ///
    /// # Errors
    ///
    /// Never for an empty builder; the signature carries the owner's stop.
    pub fn new(owner: &StorageOwner) -> Result<Self, Stop> {
        Ok(Self {
            occurrences: LeasedVec::new(owner)?,
            payload: owner.budget().reserve(0)?,
        })
    }

    /// The occurrences in arrival order.
    #[must_use]
    pub fn occurrences(&self) -> &[Value] {
        self.occurrences.as_slice()
    }

    /// Number of occurrences, duplicates included.
    #[must_use]
    pub fn len(&self) -> usize {
        self.occurrences.len()
    }

    /// Whether no occurrence was added.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.occurrences.is_empty()
    }

    /// Bytes this builder holds on its owner.
    #[must_use]
    pub fn reserved_bytes(&self) -> u64 {
        self.occurrences
            .reserved_bytes()
            .saturating_add(self.payload.bytes())
    }

    /// Append one occurrence. Its payload beyond the slot is measured within
    /// `bounds` and reserved, then its slot, before the builder grows.
    ///
    /// # Errors
    ///
    /// The builder owner's `WorkspaceLimit` when the occurrence does not fit,
    /// a value-limit or cancellation stop from measuring it, or an allocation
    /// failure; each leaves the builder and the owner's live total unchanged.
    #[implements("FR-255-AC-77")]
    pub fn push(&mut self, value: Value, bounds: &Bounds) -> Result<(), Stop> {
        let retained = value.checked_retained_bytes(bounds)?;
        let extra = length_amount(retained.saturating_sub(core::mem::size_of::<Value>()));
        let previous = self.payload.bytes();
        let total = previous.checked_add(extra).ok_or(capacity())?;
        self.payload.resize(total)?;
        if let Err(stop) = self.occurrences.push(value) {
            // Shrinking a lease releases bytes and cannot be denied.
            let _released = self.payload.resize(previous);
            return Err(stop);
        }
        Ok(())
    }

    /// Form the collection of `collection_type`, coalescing duplicates as its
    /// kind requires.
    pub fn form(self, collection_type: &CollectionType, bounds: &Bounds) -> Outcome<Value> {
        let (occurrences, owner) = self.release();
        form(collection_type, occurrences, bounds, &owner)
    }

    /// Form the collection of `collection_type` from caller-grouped
    /// occurrences.
    pub fn form_grouped(self, collection_type: &CollectionType, bounds: &Bounds) -> Outcome<Value> {
        let (occurrences, owner) = self.release();
        form_grouped(collection_type, occurrences, bounds, &owner)
    }

    /// Hand the occurrences over: the kernel reserves their slots again on
    /// the same owner, so this builder's leases end first and the spare
    /// capacity is returned rather than reserved twice.
    fn release(self) -> (Vec<Value>, StorageBudget) {
        let owner = self.occurrences.owner.clone();
        drop(self.payload);
        let mut occurrences = self.occurrences.into_vec();
        occurrences.shrink_to_fit();
        (occurrences, owner)
    }
}

fn capacity() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stop_record::{StopCause, StopNeeded, StopUnit};

    use filament_exact::{Cancel, CollectionKind, Integer, ValueLimits, ValueType};
    use ix_trace_rs::trace;

    fn bounds() -> Bounds {
        Bounds::new(
            ValueLimits {
                integer_bits: 1 << 16,
                decimal_digits: 1 << 16,
                scale_expansion: 1 << 16,
                text_input_bytes: 1 << 20,
                text_scalars: 1 << 20,
                normalized_scalars: 1 << 20,
                unit_edges: 1 << 10,
                value_occurrences: 1 << 20,
            },
            Cancel::new(),
        )
    }

    /// A leaf built outside the builder owner, as an admitted input is.
    fn leaf(bytes: &[u8]) -> Value {
        let input = StorageBudget::new(StorageClass::Retained, u64::MAX);
        Value::bytes(bytes, &bounds(), &input).expect("an admitted leaf")
    }

    fn storage_record(storage: &EvalStorage, bounds: &Bounds, stop: Stop) -> Box<StopRecord> {
        let exec = Exec::route_root(bounds, storage.session().clone());
        storage.stop_record(&exec, stop).expect("a storage stop")
    }

    /// The smallest builder bound in `1..=high` at which `build` completes,
    /// given that it stops at `1` and completes at `high`.
    fn least_fitting_bound(high: u64, build: impl Fn(u64) -> Result<Value, Stop>) -> u64 {
        assert!(build(1).is_err());
        assert!(build(high).is_ok());
        let (mut low, mut high) = (1, high);
        while high - low > 1 {
            let middle = low + (high - low) / 2;
            if build(middle).is_ok() {
                high = middle;
            } else {
                low = middle;
            }
        }
        high
    }

    fn build(
        kind: CollectionKind,
        element: ValueType,
        occurrences: impl Fn() -> Vec<Value>,
        bound: u64,
    ) -> (EvalStorage, Result<Value, Stop>) {
        let bounds = bounds();
        let storage = EvalStorage::new(0, bound);
        let result = (|| {
            let mut builder = CollectionBuilder::new(storage.builder())?;
            for value in occurrences() {
                builder.push(value, &bounds)?;
            }
            match builder.form(&CollectionType::new(kind, element, None), &bounds) {
                Outcome::Completed(value) => Ok(value),
                Outcome::Stopped(stop) => Err(stop),
            }
        })();
        (storage, result)
    }

    fn elements(value: &Value) -> usize {
        match value {
            Value::Collection(collection) => collection.elements().len(),
            other => panic!("expected a collection, got {other:?}"),
        }
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-76")]
    fn a_deep_pending_list_stops_at_session_bytes_before_it_grows() {
        type Pending = [u64; 8];
        let slot = length_amount(core::mem::size_of::<Pending>());
        let depth = 1000_u64;
        let need = depth * slot;
        let bounds = bounds();

        let storage = EvalStorage::new(need, 0);
        let mut pending = LeasedVec::new(storage.session()).unwrap();
        for index in 0..depth {
            pending.push([index; 8]).unwrap();
        }
        assert_eq!(storage.session().budget().live(), need);
        let stop = pending.push([0; 8]).expect_err("one past the need");
        assert_eq!(pending.len(), 1000);
        assert_eq!(storage.session().budget().live(), need);
        let record = storage_record(&storage, &bounds, stop);
        assert_eq!(record.cause, StopCause::StorageLimit);
        assert_eq!(record.setting, Some(SESSION_BYTES_SETTING));
        assert_eq!(record.bound, Some(need));
        assert_eq!(
            record.needed,
            Some(StopNeeded {
                amount: Needed::Exact(need + slot),
                unit: StopUnit::Bytes,
            })
        );
        assert_eq!(pending.pop(), Some([depth - 1; 8]));
        drop(pending);
        assert_eq!(storage.session().budget().live(), 0);

        let storage = EvalStorage::new(need - 1, 0);
        let mut pending = LeasedVec::new(storage.session()).unwrap();
        let mut stopped = None;
        for index in 0..depth {
            if let Err(stop) = pending.push([index; 8]) {
                stopped = Some((index, stop));
                break;
            }
        }
        let (index, stop) = stopped.expect("one byte below the need stops");
        assert_eq!(index, depth - 1);
        assert!(!matches!(
            stop,
            Stop::Physical(PhysicalStop::Allocation { .. })
        ));
        let record = storage_record(&storage, &bounds, stop);
        assert_eq!(record.setting, Some(SESSION_BYTES_SETTING));
        assert_eq!(record.bound, Some(need - 1));
        assert_eq!(record.needed.map(|n| n.amount), Some(Needed::Exact(need)));
        drop(pending);
        assert_eq!(storage.session().budget().live(), 0);
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-77")]
    fn high_duplicate_rates_reserve_every_occurrence_and_keep_the_distinct_result() {
        let occurrences = || (0..4096).map(|_| Value::Integer(Integer::one())).collect();
        let run = |bound| build(CollectionKind::Set, ValueType::Integer, occurrences, bound);
        let need = least_fitting_bound(1 << 24, |bound| run(bound).1);
        let duplicates = length_amount(4096 * core::mem::size_of::<Value>());
        assert!(
            need >= duplicates,
            "need {need} below the {duplicates} duplicate slots"
        );

        let (storage, result) = run(need);
        let set = result.expect("completes at the need");
        assert_eq!(elements(&set), 1);
        assert!(storage.builder().budget().live() > 0);
        drop(set);
        assert_eq!(storage.builder().budget().live(), 0);

        let (storage, result) = run(need - 1);
        let stop = result.expect_err("one byte below the need");
        let record = storage_record(&storage, &bounds(), stop);
        assert_eq!(record.cause, StopCause::StorageLimit);
        assert_eq!(record.setting, Some(BUILDER_BYTES_SETTING));
        assert_eq!(record.bound, Some(need - 1));
        assert_eq!(record.needed.map(|n| n.unit), Some(StopUnit::Bytes));
        assert_eq!(storage.builder().budget().live(), 0);
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-77")]
    fn large_leaves_count_their_payload_against_builder_bytes() {
        const LEAF: usize = 1 << 16;
        let occurrences = || (0..16_u8).map(|byte| leaf(&[byte; LEAF])).collect();
        let run = |bound| {
            build(
                CollectionKind::Sequence,
                ValueType::Bytes,
                occurrences,
                bound,
            )
        };
        let need = least_fitting_bound(1 << 24, |bound| run(bound).1);
        let payload = length_amount(16 * LEAF);
        assert!(
            need >= payload,
            "need {need} below the {payload} leaf bytes"
        );

        let (storage, result) = run(need);
        assert_eq!(elements(&result.expect("completes at the need")), 16);
        assert_eq!(storage.builder().budget().live(), 0);

        let (storage, result) = run(need - 1);
        let stop = result.expect_err("one byte below the need");
        assert!(matches!(
            stop,
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Builder,
                ..
            })
        ));
        let record = storage_record(&storage, &bounds(), stop);
        assert_eq!(record.cause, StopCause::StorageLimit);
        assert_eq!(record.setting, Some(BUILDER_BYTES_SETTING));
        assert_eq!(record.bound, Some(need - 1));
        assert_eq!(storage.builder().budget().live(), 0);
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-76", "FR-255-AC-77")]
    fn a_denied_builder_push_leaves_the_builder_and_owner_unchanged() {
        let bounds = bounds();
        let storage = EvalStorage::new(0, 1 << 12);
        let mut builder = CollectionBuilder::new(storage.builder()).unwrap();
        builder.push(leaf(&[1; 64]), &bounds).unwrap();
        let held = builder.reserved_bytes();
        assert_eq!(storage.builder().budget().live(), held);
        let stop = builder
            .push(leaf(&[2; 1 << 13]), &bounds)
            .expect_err("larger than the bound");
        assert!(matches!(
            stop,
            Stop::Physical(PhysicalStop::WorkspaceLimit { .. })
        ));
        assert_eq!(builder.len(), 1);
        assert_eq!(builder.reserved_bytes(), held);
        assert_eq!(storage.builder().budget().live(), held);
        drop(builder);
        assert_eq!(storage.builder().budget().live(), 0);
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-73")]
    fn the_owners_start_at_the_published_defaults() {
        let storage = EvalStorage::defaults();
        assert_eq!(storage.session().budget().bound(), 268_435_456);
        assert_eq!(storage.builder().budget().bound(), 1_073_741_824);
        assert_eq!(storage.session().setting(), SESSION_BYTES_SETTING);
        assert_eq!(storage.builder().setting(), BUILDER_BYTES_SETTING);
        let shared = storage.clone();
        let lease = shared.session().budget().reserve(8).unwrap();
        assert_eq!(storage.session().budget().live(), 8);
        drop(lease);
        assert_eq!(storage.session().budget().live(), 0);
    }

    /// The over-bound record of each scenario while an evaluator cache
    /// memoizes every value the scenario grows by.
    fn over_bound_records(cache_bound: u64) -> Vec<StopRecord> {
        use crate::cache::{cache_owner, BoundedCache};

        let bounds = bounds();
        let mut cache = BoundedCache::<usize, u64>::new(cache_owner(cache_bound));
        let mut records = Vec::new();

        let storage = EvalStorage::new(1 << 12, 1 << 12);
        let mut pending = LeasedVec::new(storage.session()).unwrap();
        let stop = (0..usize::MAX)
            .find_map(|depth| {
                cache.insert(depth, 0, 0);
                pending.push([depth; 8]).err()
            })
            .expect("a deep pending list stops");
        records.push(*storage_record(&storage, &bounds, stop));

        let leaves = (0..16_u8).map(|byte| leaf(&[byte; 1 << 10]));
        let duplicates = (0..4096).map(|_| Value::Integer(Integer::one()));
        let inputs: [Box<dyn Iterator<Item = Value>>; 2] = [Box::new(leaves), Box::new(duplicates)];
        for input in inputs {
            let storage = EvalStorage::new(0, 1 << 12);
            let mut builder = CollectionBuilder::new(storage.builder()).unwrap();
            let stop = input
                .enumerate()
                .find_map(|(index, value)| {
                    cache.insert(index, 0, 1 << 10);
                    builder.push(value, &bounds).err()
                })
                .expect("the builder stops");
            records.push(*storage_record(&storage, &bounds, stop));
        }
        records
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-78")]
    fn over_bound_runs_stop_at_their_owner_with_the_cache_on_and_off() {
        let off = over_bound_records(0);
        let on = over_bound_records(Setting::StorageCacheBytes.default_bound().unwrap_or(0));
        let settings: Vec<_> = off.iter().map(|record| record.setting).collect();
        assert_eq!(
            settings,
            [
                Some(SESSION_BYTES_SETTING),
                Some(BUILDER_BYTES_SETTING),
                Some(BUILDER_BYTES_SETTING)
            ]
        );
        for record in off.iter().chain(&on) {
            assert_eq!(record.cause, StopCause::StorageLimit);
            assert_eq!(record.bound, Some(1 << 12));
            assert_eq!(
                record.needed.map(|needed| needed.unit),
                Some(StopUnit::Bytes)
            );
        }
        let facts = |records: &[StopRecord]| -> Vec<_> {
            records
                .iter()
                .map(|record| (record.cause, record.setting, record.bound, record.needed))
                .collect()
        };
        assert_eq!(
            facts(&off),
            facts(&on),
            "the cache bound does not change any owner's stop"
        );
    }
}
