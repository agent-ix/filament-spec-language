// SPDX-License-Identifier: AGPL-3.0-or-later
//! The source's original collection storage: legacy trees or admitted sorted
//! vectors. Admission is always borrowed from the caller, never stored here.

use super::*;
use ix_trace_rs::implements;
use std::cmp::Ordering;

pub(in crate::exact_probabilistic) enum SourceMap<K, V> {
    Legacy(BTreeMap<K, V>),
    Admitted(Vec<(K, V)>),
}
pub(in crate::exact_probabilistic) type SourceSet<K> = SourceMap<K, ()>;

/// The common distinct-key admission result used by both EN-5 builders.
pub(in crate::exact_probabilistic) enum StateAdmission {
    Existing,
    Pending,
    New,
    AtLimit,
}

/// Decide whether a product key is already known, reserved, new, or over the
/// distinct-state limit. Callers retain their own key comparison and storage
/// accounting policies.
#[implements("FR-877-AC-10", "FR-1042-AC-11")]
pub(in crate::exact_probabilistic) fn state_admission(
    known: bool,
    pending: bool,
    states: usize,
    pending_count: usize,
    max_states: usize,
) -> StateAdmission {
    if known {
        StateAdmission::Existing
    } else if pending {
        StateAdmission::Pending
    } else if states.saturating_add(pending_count) >= max_states {
        StateAdmission::AtLimit
    } else {
        StateAdmission::New
    }
}

impl<K: Ord, V> SourceMap<K, V> {
    pub(in crate::exact_probabilistic) fn new(admitted: bool) -> Self {
        if admitted {
            Self::Admitted(Vec::new())
        } else {
            Self::Legacy(BTreeMap::new())
        }
    }

    pub(in crate::exact_probabilistic) fn len(&self) -> usize {
        match self {
            Self::Legacy(values) => values.len(),
            Self::Admitted(values) => values.len(),
        }
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(super) fn keys(&self) -> SourceKeys<'_, K, V> {
        match self {
            Self::Legacy(values) => SourceKeys::Legacy(values.keys()),
            Self::Admitted(values) => SourceKeys::Admitted(values.iter()),
        }
    }

    /// Query through the actual caller comparator, without introducing an
    /// allocation or retaining an admission in the finished source graph.
    #[implements("FR-204-AC-45")]
    pub(super) fn get_by<E>(
        &self,
        key: &K,
        compare: &mut impl FnMut(&K, &K) -> Result<Ordering, E>,
    ) -> Result<Option<&V>, E> {
        self.get_borrowed_by(key, compare)
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn get_borrowed_by<Q: Ord + ?Sized, E>(
        &self,
        key: &Q,
        compare: &mut impl FnMut(&K, &Q) -> Result<Ordering, E>,
    ) -> Result<Option<&V>, E>
    where
        K: std::borrow::Borrow<Q>,
    {
        match self {
            Self::Legacy(values) => Ok(values.get(key)),
            Self::Admitted(values) => Ok(Self::locate(values, key, compare)?
                .ok()
                .map(|at| &values[at].1)),
        }
    }

    #[implements("FR-204-AC-45")]
    fn locate<Q: ?Sized, E>(
        values: &[(K, V)],
        key: &Q,
        compare: &mut impl FnMut(&K, &Q) -> Result<Ordering, E>,
    ) -> Result<Result<usize, usize>, E> {
        let (mut lower, mut upper) = (0, values.len());
        while lower < upper {
            let at = lower + (upper - lower) / 2;
            match compare(&values[at].0, key)? {
                Ordering::Less => lower = at + 1,
                Ordering::Greater => upper = at,
                Ordering::Equal => return Ok(Ok(at)),
            }
        }
        Ok(Err(lower))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn insert_by(
        &mut self,
        key: K,
        value: V,
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        compare: &mut impl FnMut(&K, &K) -> Step<Ordering>,
    ) -> Step<Option<V>> {
        self.insert_by_with(
            key,
            value,
            &mut (),
            |_, units| Builder::source_collection_work(admission, units),
            |_, values, additional| Builder::reserve_source_capacity(admission, values, additional),
            |_, left, right| compare(left, right),
        )
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn insert_by_with<C, E>(
        &mut self,
        key: K,
        value: V,
        context: &mut C,
        mut work: impl FnMut(&mut C, Option<usize>) -> Result<(), E>,
        mut reserve: impl FnMut(&mut C, &mut Vec<(K, V)>, usize) -> Result<(), E>,
        mut compare: impl FnMut(&mut C, &K, &K) -> Result<Ordering, E>,
    ) -> Result<Option<V>, E> {
        match self {
            Self::Legacy(values) => Ok(values.insert(key, value)),
            Self::Admitted(values) => match Self::locate(values, &key, &mut |left, right| {
                compare(context, left, right)
            })? {
                Ok(at) => {
                    work(context, Some(1))?;
                    Ok(Some(std::mem::replace(&mut values[at].1, value)))
                }
                Err(at) => {
                    reserve(context, values, 1)?;
                    work(
                        context,
                        (values.len() - at).checked_mul(std::mem::size_of::<(K, V)>()),
                    )?;
                    values.insert(at, (key, value));
                    Ok(None)
                }
            },
        }
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn remove_by(
        &mut self,
        key: &K,
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        compare: &mut impl FnMut(&K, &K) -> Step<Ordering>,
    ) -> Step<Option<V>> {
        self.remove_by_with(
            key,
            &mut (),
            |_, units| Builder::source_collection_work(admission, units),
            |_, left, right| compare(left, right),
        )
    }

    /// Remove through the caller's comparator and original shift/work stages.
    #[implements("FR-204-AC-45")]
    pub(super) fn remove_by_with<C, E>(
        &mut self,
        key: &K,
        context: &mut C,
        mut work: impl FnMut(&mut C, Option<usize>) -> Result<(), E>,
        mut compare: impl FnMut(&mut C, &K, &K) -> Result<Ordering, E>,
    ) -> Result<Option<V>, E> {
        match self {
            Self::Legacy(values) => Ok(values.remove(key)),
            Self::Admitted(values) => match Self::locate(values, key, &mut |left, right| {
                compare(context, left, right)
            })? {
                Ok(at) => {
                    work(
                        context,
                        (values.len() - at - 1).checked_mul(std::mem::size_of::<(K, V)>()),
                    )?;
                    work(context, Some(1))?;
                    Ok(Some(values.remove(at).1))
                }
                Err(_) => Ok(None),
            },
        }
    }

    /// Visit moved entries in their native owned iterator order.
    #[implements("FR-204-AC-45")]
    pub(super) fn try_for_each_entry_with<C, E>(
        self,
        context: &mut C,
        mut consume: impl FnMut(&mut C, K, V) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::Legacy(values) => {
                for (key, value) in values {
                    consume(context, key, value)?;
                }
            }
            Self::Admitted(values) => {
                for (key, value) in values {
                    consume(context, key, value)?;
                }
            }
        }
        Ok(())
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn clear(
        &mut self,
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
    ) -> Step<()> {
        match self {
            Self::Legacy(values) => values.clear(),
            Self::Admitted(values) => {
                Builder::source_collection_work(admission, Some(values.len()))?;
                values.clear();
            }
        }
        Ok(())
    }

    /// Legacy queries outside the caller-admitted constructor path.
    pub(in crate::exact_probabilistic) fn get(&self, key: &K) -> Option<&V> {
        match self {
            Self::Legacy(values) => values.get(key),
            Self::Admitted(values) => values
                .binary_search_by(|(held, _)| held.cmp(key))
                .ok()
                .map(|at| &values[at].1),
        }
    }
    pub(in crate::exact_probabilistic) fn contains(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    /// Insert with the type's ordinary ordering and no caller admission.
    /// Used by the unbudgeted probability builder; admitted source paths use
    /// `insert_by` so their comparator and storage work remain charged.
    pub(in crate::exact_probabilistic) fn insert_plain(&mut self, key: K, value: V) -> Option<V> {
        match self {
            Self::Legacy(values) => values.insert(key, value),
            Self::Admitted(values) => match values.binary_search_by(|(held, _)| held.cmp(&key)) {
                Ok(at) => Some(std::mem::replace(&mut values[at].1, value)),
                Err(at) => {
                    values.insert(at, (key, value));
                    None
                }
            },
        }
    }

    /// Remove with the type's ordinary ordering and no caller admission.
    pub(in crate::exact_probabilistic) fn remove_plain(&mut self, key: &K) -> Option<V> {
        match self {
            Self::Legacy(values) => values.remove(key),
            Self::Admitted(values) => values
                .binary_search_by(|(held, _)| held.cmp(key))
                .ok()
                .map(|at| values.remove(at).1),
        }
    }

    pub(in crate::exact_probabilistic) fn clear_plain(&mut self) {
        match self {
            Self::Legacy(values) => values.clear(),
            Self::Admitted(values) => values.clear(),
        }
    }
}

pub(super) enum SourceKeys<'a, K, V> {
    Legacy(std::collections::btree_map::Keys<'a, K, V>),
    Admitted(std::slice::Iter<'a, (K, V)>),
}
impl<'a, K, V> Iterator for SourceKeys<'a, K, V> {
    type Item = &'a K;
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Legacy(values) => values.next(),
            Self::Admitted(values) => values.next().map(|(key, _)| key),
        }
    }
}
impl<K: Ord, V: PartialEq> PartialEq for SourceMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.keys().all(|key| self.get(key) == other.get(key))
    }
}
impl<K: Ord + std::fmt::Debug, V: std::fmt::Debug> std::fmt::Debug for SourceMap<K, V> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut map = formatter.debug_map();
        for key in self.keys() {
            if let Some(value) = self.get(key) {
                map.entry(key, value);
            }
        }
        map.finish()
    }
}

impl Builder<'_, '_, '_> {
    #[implements("FR-204-AC-45")]
    pub(super) fn source_collection_work(
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        units: Option<usize>,
    ) -> Step<()> {
        let Some(admission) = admission else {
            return Ok(());
        };
        let mut admission = admission.borrow_mut();
        let units = units
            .and_then(|units| u64::try_from(units).ok())
            .ok_or_else(|| Self::admission_error(admission.refusal(ModelKeyError::SizeOverflow)))?;
        admission
            .work(units)
            .map_err(|_| Self::admission_denied(&mut admission))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn source_bytes_compare(
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        left: &[u8],
        right: &[u8],
    ) -> Step<Ordering> {
        Self::source_collection_work(admission, left.len().min(right.len()).checked_add(1))?;
        Ok(left.cmp(right))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn source_keys_compare(
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        left: &ProbKey,
        right: &ProbKey,
    ) -> Step<Ordering> {
        if admission.is_some() {
            // SourceGraph::source fixes Labels and one unbound binding;
            // certificate_key forbids Pending. These are checks on our own
            // emitted keys, never an external query's eligibility test.
            for key in [left, right] {
                Self::source_collection_work(admission, Some(1))?;
                if key.binding.is_some() {
                    return Err(fault("admitted-source-keys-have-no-claim-controls").into());
                }
                Self::source_collection_work(admission, Some(1))?;
                if key.activation_binding.is_some() {
                    return Err(fault("admitted-source-keys-have-no-claim-controls").into());
                }
                Self::source_collection_work(admission, Some(1))?;
                if key.monitor.is_some() {
                    return Err(fault("admitted-source-keys-have-no-claim-controls").into());
                }
                Self::source_collection_work(admission, Some(1))?;
                if key.accumulator.is_some() {
                    return Err(fault("admitted-source-keys-have-no-claim-controls").into());
                }
                Self::source_collection_work(admission, Some(1))?;
                if key.pending.is_some() {
                    return Err(fault("admitted-source-keys-have-no-claim-controls").into());
                }
            }
            // The compared variable payload is the model byte slice. Fixed
            // absent controls require one key-comparator visit, as in the
            // existing byte owner (prefix bytes plus its terminating visit).
            Self::source_collection_work(
                admission,
                left.model.len().min(right.model.len()).checked_add(1),
            )?;
        }
        // Keep the declared comparator, including all of its fields. The
        // certificate member is intentionally absent from ProbKey::Ord.
        Ok(left.cmp(right))
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn reserve_source_queue_capacity<T>(
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        values: &mut VecDeque<T>,
        additional: usize,
    ) -> Step<()> {
        let Some(admission) = admission else {
            return Ok(());
        };
        {
            let mut admission = admission.borrow_mut();
            admission
                .work(1)
                .map_err(|_| Self::admission_denied(&mut admission))?;
        }
        let mut reserve = |bytes: Option<usize>| -> Step<()> {
            let mut admission = admission.borrow_mut();
            let bytes = bytes
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or_else(|| {
                    Self::admission_error(admission.refusal(ModelKeyError::SizeOverflow))
                })?;
            admission
                .work(bytes)
                .map_err(|_| Self::admission_denied(&mut admission))?;
            admission
                .reserve_storage(bytes)
                .map_err(|_| Self::admission_denied(&mut admission))
        };
        Self::reserve_source_queue_capacity_with(
            values,
            additional,
            &mut Some((&mut reserve, &mut |error| {
                Self::admission_error(admission.borrow_mut().refusal(error))
            })),
        )
    }

    /// The same queue growth operation with borrowed original admission.
    #[implements("FR-204-AC-45")]
    pub(super) fn reserve_source_queue_capacity_with<T, E>(
        values: &mut VecDeque<T>,
        additional: usize,
        capacity: &mut SourceCapacity<'_, E>,
    ) -> Result<(), E> {
        let Some((reserve, failure)) = capacity.as_mut() else {
            return Ok(());
        };
        let Some(needed) = values.len().checked_add(additional) else {
            reserve(None)?;
            return Err(failure(ModelKeyError::SizeOverflow));
        };
        if needed > values.capacity() {
            let target = values
                .capacity()
                .checked_mul(2)
                .map_or(needed, |n| n.max(needed));
            let bytes = target.checked_mul(std::mem::size_of::<T>());
            reserve(bytes)?;
            let bytes = bytes.ok_or_else(|| failure(ModelKeyError::SizeOverflow))?;
            values
                .try_reserve_exact(target - values.len())
                .map_err(|_| {
                    failure(ModelKeyError::Encoding(
                        fsl_eval::simulation::EncodingRefusal::Allocation { requested: bytes },
                    ))
                })?;
        }
        Ok(())
    }

    #[implements("FR-204-AC-45")]
    pub(super) fn source_sort_usizes(
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        values: &mut [usize],
    ) -> Step<()> {
        if admission.is_none() {
            values.sort_unstable();
            return Ok(());
        }
        #[implements("FR-204-AC-45")]
        fn sift(
            admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
            values: &mut [usize],
            mut root: usize,
            end: usize,
        ) -> Step<()> {
            loop {
                Builder::source_collection_work(admission, Some(1))?;
                let Some(child) = root.checked_mul(2).and_then(|at| at.checked_add(1)) else {
                    break;
                };
                if child >= end {
                    break;
                }
                let mut largest = root;
                Builder::source_collection_work(admission, Some(1))?;
                if values[largest] < values[child] {
                    largest = child;
                }
                if child + 1 < end {
                    Builder::source_collection_work(admission, Some(1))?;
                    if values[largest] < values[child + 1] {
                        largest = child + 1;
                    }
                }
                if largest == root {
                    break;
                }
                Builder::source_collection_work(admission, Some(1))?;
                values.swap(root, largest);
                root = largest;
            }
            Ok(())
        }
        let length = values.len();
        for root in (0..length / 2).rev() {
            sift(admission, values, root, length)?;
        }
        for end in (1..length).rev() {
            Self::source_collection_work(admission, Some(1))?;
            values.swap(0, end);
            sift(admission, values, 0, end)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
    use ix_trace_rs::trace;

    fn unexpected<T>(halt: Halt) -> T {
        match halt {
            Halt::Refusal(error) => panic!("unexpected collection refusal: {error:?}"),
            Halt::Undefined(_) => panic!("a collection operation evaluated no predicate"),
        }
    }

    fn numeric_compare(
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        left: &usize,
        right: &usize,
    ) -> Step<Ordering> {
        Builder::source_collection_work(admission, Some(1))?;
        Ok(left.cmp(right))
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn admitted_map_preserves_legacy_order_replacement_and_removal() {
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 19;
        let admission = Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            1 << 20,
            &cancel,
        )));
        let mut paid = SourceMap::new(true);
        let mut legacy = SourceMap::new(false);
        for (value, key) in [7, 2, 8, 2, 1].into_iter().enumerate() {
            let found = paid
                .insert_by(key, value, Some(&admission), &mut |left, right| {
                    numeric_compare(Some(&admission), left, right)
                })
                .unwrap_or_else(unexpected);
            let expected = legacy
                .insert_by(key, value, None, &mut |left, right| {
                    numeric_compare(None, left, right)
                })
                .unwrap_or_else(unexpected);
            assert_eq!(found, expected);
        }
        assert_eq!(paid.keys().copied().collect::<Vec<_>>(), vec![1, 2, 7, 8]);
        assert_eq!(paid, legacy);
        assert_eq!(
            paid.get_by(&2, &mut |left, right| {
                numeric_compare(Some(&admission), left, right)
            })
            .unwrap_or_else(unexpected),
            Some(&3)
        );
        assert_eq!(
            paid.remove_by(&7, Some(&admission), &mut |left, right| {
                numeric_compare(Some(&admission), left, right)
            })
            .unwrap_or_else(unexpected),
            Some(0)
        );
        legacy
            .remove_by(&7, None, &mut |left, right| {
                numeric_compare(None, left, right)
            })
            .unwrap_or_else(unexpected);
        assert_eq!(paid, legacy);
        let mut comparisons = 0;
        let first = paid.get_by(&2, &mut |_, _| {
            comparisons += 1;
            Err::<Ordering, _>(71_u8)
        });
        assert_eq!(
            first,
            Err(71),
            "the original generic comparator error is retained"
        );
        assert_eq!(comparisons, 1, "no comparison follows the first refusal");
        drop(admission);
        assert!(storage > 19 && work.consumed_work() > 0);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn map_and_queue_deny_original_spent_prefix_before_growth() {
        for case in 0..3 {
            let mut scalar = crate::timed_world::METER;
            if case == 1 {
                scalar.work_units = 3;
            }
            let work = WorkScope::new(scalar);
            let cancel = Cancel::new();
            if case == 1 {
                work.meter()
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(3_u64)))
                    .unwrap();
            }
            if case == 2 {
                cancel.cancel(CancelCause::Deadline);
            }
            let mut meter = work.meter();
            let mut storage = 23;
            let bound = if case == 0 { 23 } else { 1 << 20 };
            let admission = Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
                &mut meter,
                &mut storage,
                bound,
                &cancel,
            )));
            let mut map = SourceMap::new(true);
            let error = map
                .insert_by(2, 7, Some(&admission), &mut |left, right| {
                    numeric_compare(Some(&admission), left, right)
                })
                .unwrap_err();
            let mut queue: VecDeque<usize> = VecDeque::new();
            let queue_error =
                Builder::reserve_source_queue_capacity(Some(&admission), &mut queue, 1)
                    .unwrap_err();
            for error in [error, queue_error] {
                match (case, error) {
                    (
                        0,
                        Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
                            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                            value: 23,
                        })),
                    ) => (),
                    (1, Halt::Refusal(ProductRefusal::PredicateRefused(outcome))) => {
                        let fsl_eval::simulation::model::ClauseOutcome::Incomplete(record) =
                            *outcome
                        else {
                            panic!("the original work limit outcome is retained")
                        };
                        assert_eq!(record.limit_kind, LimitKind::WorkUnits)
                    }
                    (
                        2,
                        Halt::Refusal(ProductRefusal::Stopped(ProductStop::Cancelled(
                            CancelCause::Deadline,
                        ))),
                    ) => (),
                    _ => panic!("the original caller's refusal survives the collection owner"),
                }
            }
            assert!(map.is_empty() && queue.is_empty());
            let SourceMap::Admitted(entries) = &map else {
                panic!("the actual admitted store");
            };
            assert_eq!(entries.capacity(), 0);
            assert_eq!(queue.capacity(), 0);
            drop(admission);
            assert_eq!(storage, 23);
            if case == 1 {
                assert_eq!(work.consumed_work(), 3);
            }
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn matched_map_cancellation_precedes_replacement_or_removal() {
        for remove in [false, true] {
            let work = WorkScope::new(crate::timed_world::METER);
            let cancel = Cancel::new();
            let mut meter = work.meter();
            let mut storage = 0;
            let admission = Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
                &mut meter,
                &mut storage,
                1 << 20,
                &cancel,
            )));
            let mut map = SourceMap::new(true);
            for key in 1..8 {
                map.insert_by(key, key, Some(&admission), &mut |left, right| {
                    numeric_compare(Some(&admission), left, right)
                })
                .unwrap_or_else(unexpected);
            }
            let before = map.keys().copied().collect::<Vec<_>>();
            let mut compare = |left: &usize, right: &usize| {
                let order = numeric_compare(Some(&admission), left, right)?;
                if order.is_eq() {
                    cancel.cancel(CancelCause::Deadline);
                }
                Ok(order)
            };
            let error = if remove {
                map.remove_by(&4, Some(&admission), &mut compare)
            } else {
                map.insert_by(4, 99, Some(&admission), &mut compare)
            }
            .unwrap_err();
            assert!(matches!(
                error,
                Halt::Refusal(ProductRefusal::Stopped(ProductStop::Cancelled(
                    CancelCause::Deadline
                )))
            ));
            assert_eq!(
                map.keys().copied().collect::<Vec<_>>(),
                before,
                "the located key and shifted entries are untouched after cancellation"
            );
            assert_eq!(map.get(&4), Some(&4), "the original matched value survives");
        }
    }

    use super::super::elapsed_region::long_run::{reserve_source_capacity, source_collection_work};
    use fsl_replay::{ProbabilityDocumentError, ProbabilityDocumentLimit};

    fn direct_compare(
        admission: &mut ProbabilityKeyAdmission<'_>,
        left: &u64,
        right: &u64,
    ) -> Result<Ordering, ProbabilityDocumentError> {
        source_collection_work(admission, Some(1))?;
        Ok(left.cmp(right))
    }

    fn direct_insert<V>(
        map: &mut SourceMap<u64, V>,
        key: u64,
        value: V,
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<Option<V>, ProbabilityDocumentError> {
        map.insert_by_with(
            key,
            value,
            admission,
            source_collection_work,
            reserve_source_capacity,
            direct_compare,
        )
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn direct_context_map_keeps_sorted_replacement_removal_and_payload_moves() {
        let work = WorkScope::new(crate::timed_world::METER);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 23;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
        let mut paid = SourceMap::new(true);
        let mut legacy = SourceMap::new(false);
        let mut pointers = BTreeMap::new();
        for key in [3_u64, 1, 2] {
            let value = vec![u8::try_from(key).unwrap(); 7];
            pointers.insert(key, value.as_ptr());
            assert_eq!(
                direct_insert(&mut paid, key, value, &mut admission).unwrap(),
                None
            );
            let before = work.consumed_work();
            direct_insert(
                &mut legacy,
                key,
                vec![u8::try_from(key).unwrap(); 7],
                &mut admission,
            )
            .unwrap();
            assert_eq!(
                work.consumed_work(),
                before,
                "legacy insertion stays unadmitted"
            );
        }
        assert_eq!(paid.keys().copied().collect::<Vec<_>>(), vec![1, 2, 3]);
        assert_eq!(paid, legacy);
        let replacement = vec![9_u8; 11];
        let replacement_ptr = replacement.as_ptr();
        let old = direct_insert(&mut paid, 2, replacement, &mut admission)
            .unwrap()
            .unwrap();
        assert_eq!(old.as_ptr(), pointers[&2]);
        assert_eq!(old, vec![2_u8; 7]);
        direct_insert(&mut legacy, 2, vec![9_u8; 11], &mut admission).unwrap();
        pointers.insert(2, replacement_ptr);
        assert_eq!(
            paid.get_by(&2, &mut |left, right| direct_compare(
                &mut admission,
                left,
                right
            ))
            .unwrap()
            .unwrap()
            .as_ptr(),
            replacement_ptr
        );
        for key in [2_u64, 1, 3] {
            let removed = paid
                .remove_by_with(&key, &mut admission, source_collection_work, direct_compare)
                .unwrap()
                .unwrap();
            assert_eq!(removed.as_ptr(), pointers[&key]);
            let before = work.consumed_work();
            let expected = legacy
                .remove_by_with(&key, &mut admission, source_collection_work, direct_compare)
                .unwrap()
                .unwrap();
            assert_eq!(removed, expected);
            assert_eq!(
                work.consumed_work(),
                before,
                "legacy removal ignores admitted callbacks"
            );
            assert_eq!(paid, legacy);
        }
        assert_eq!(
            paid.remove_by_with(&99, &mut admission, source_collection_work, direct_compare)
                .unwrap(),
            None
        );
        assert!(paid.is_empty());
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn direct_context_map_exact_short_growth_and_storage_exhausted_removal_use_original_prefix() {
        let slot = u64::try_from(std::mem::size_of::<(u64, Rational)>()).unwrap();
        for short in [false, true] {
            let work = WorkScope::new(crate::timed_world::METER);
            let cancel = Cancel::new();
            let mut meter = work.meter();
            let mut storage = 23;
            let bound = 23 + slot - u64::from(short);
            let mut map = SourceMap::new(true);
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
            let value = Rational::from_integer(Integer::from(3_u64));
            match (short, direct_insert(&mut map, 3, value, &mut admission)) {
                (false, Ok(None)) => {}
                (
                    true,
                    Err(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::StorageBytes,
                        bound: actual_bound,
                        actual,
                    }),
                ) => {
                    assert_eq!(actual_bound, bound);
                    assert_eq!(actual, 23 + slot);
                }
                (_, other) => panic!("actual slot request changed: {other:?}"),
            }
            if !short {
                let SourceMap::Admitted(values) = &map else {
                    unreachable!()
                };
                let capacity = values.capacity();
                assert_eq!(
                    map.remove_by_with(&3, &mut admission, source_collection_work, direct_compare)
                        .unwrap(),
                    Some(Rational::from_integer(Integer::from(3_u64)))
                );
                let SourceMap::Admitted(values) = &map else {
                    unreachable!()
                };
                assert_eq!(
                    values.capacity(),
                    capacity,
                    "removal never shrinks or requests storage"
                );
            }
            drop(admission);
            assert!(map.is_empty());
            assert_eq!(storage, if short { 23 } else { 23 + slot });
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn direct_context_remove_retains_first_work_shift_and_zero_shift_deadline_stops() {
        for case in 0..3 {
            let work = WorkScope::new(crate::timed_world::METER);
            let cancel = Cancel::new();
            let mut meter = work.meter();
            let mut storage = 23;
            let mut map = SourceMap::new(true);
            {
                let mut admission =
                    ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
                for key in [1_u64, 2, 3] {
                    direct_insert(&mut map, key, key, &mut admission).unwrap();
                }
            }
            let before = map.keys().copied().collect::<Vec<_>>();
            let SourceMap::Admitted(values) = &map else {
                unreachable!()
            };
            let backing = (values.as_ptr(), values.capacity());
            let spent = storage;
            if case < 2 {
                let remaining = crate::timed_world::METER.work_units - work.consumed_work();
                work.meter()
                    .charge(
                        Charge::new(ChargePoint::GraphEdge)
                            .work(Integer::from(remaining - u64::from(case == 1))),
                    )
                    .unwrap();
            }
            let mut admission =
                ProbabilityKeyAdmission::new(&mut meter, &mut storage, spent, &cancel);
            let key = if case == 2 { 3 } else { 2 };
            let result = map.remove_by_with(
                &key,
                &mut admission,
                source_collection_work,
                |admission, left, right| {
                    let order = direct_compare(admission, left, right)?;
                    if case == 2 && order.is_eq() {
                        cancel.cancel(CancelCause::Deadline);
                        cancel.cancel(CancelCause::Requested);
                    }
                    Ok(order)
                },
            );
            match (case, result) {
                (0 | 1, Err(ProbabilityDocumentError::Accounting(error))) => {
                    assert_eq!(error.limit_kind, LimitKind::WorkUnits);
                }
                (2, Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))) => {}
                (_, other) => panic!("original removal first stop changed: {other:?}"),
            }
            drop(admission);
            assert_eq!(map.keys().copied().collect::<Vec<_>>(), before);
            assert_eq!(map.get(&2), Some(&2));
            let SourceMap::Admitted(values) = &map else {
                unreachable!()
            };
            assert_eq!((values.as_ptr(), values.capacity()), backing);
            assert_eq!(storage, spent);
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn owned_map_consumption_moves_sorted_payloads_and_stops_at_original_callback_error() {
        for admitted in [false, true] {
            for stop in [false, true] {
                let work = WorkScope::new(crate::timed_world::METER);
                let cancel = Cancel::new();
                let mut meter = work.meter();
                let mut storage = 23;
                let mut admission =
                    ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
                let mut map = SourceMap::new(admitted);
                let mut pointers = BTreeMap::new();
                for key in [3_u64, 1, 2] {
                    let value = vec![u8::try_from(key).unwrap(); 7];
                    pointers.insert(key, value.as_ptr());
                    direct_insert(&mut map, key, value, &mut admission).unwrap();
                }
                let before = work.consumed_work();
                let mut visited = Vec::new();
                let result = map.try_for_each_entry_with(
                    &mut admission,
                    |admission, key, value| -> Result<(), ProbabilityDocumentError> {
                        assert_eq!(value.as_ptr(), pointers[&key]);
                        visited.push(key);
                        if stop {
                            cancel.cancel(CancelCause::Deadline);
                            cancel.cancel(CancelCause::Requested);
                        }
                        source_collection_work(admission, Some(1))?;
                        assert_eq!(value, vec![u8::try_from(key).unwrap(); 7]);
                        Ok(())
                    },
                );
                if stop {
                    assert!(matches!(
                        result,
                        Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
                    ));
                    assert_eq!(
                        visited,
                        vec![1],
                        "no callback follows its original first error"
                    );
                    assert_eq!(work.consumed_work(), before);
                } else {
                    result.unwrap();
                    assert_eq!(visited, vec![1, 2, 3]);
                    assert_eq!(
                        work.consumed_work(),
                        before + 3,
                        "only the actual caller callback charges visits"
                    );
                }
            }
        }
    }
}
