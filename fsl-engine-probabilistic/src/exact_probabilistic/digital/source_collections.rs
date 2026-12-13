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

    #[cfg(any(test, feature = "test-support"))]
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
    pub(super) fn insert_by<'fund>(
        &mut self,
        key: K,
        value: V,
        admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
        compare: &mut impl FnMut(&K, &K) -> Step<Ordering>,
    ) -> Step<Option<V>> {
        self.insert_by_with(
            key,
            value,
            &mut (),
            |_, units| source_collection_work(admission, units),
            |_, values, additional| reserve_source_capacity(admission, values, additional),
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
    pub(super) fn remove_by<'fund>(
        &mut self,
        key: &K,
        admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
        compare: &mut impl FnMut(&K, &K) -> Step<Ordering>,
    ) -> Step<Option<V>> {
        self.remove_by_with(
            key,
            &mut (),
            |_, units| source_collection_work(admission, units),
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
    pub(super) fn clear<'fund>(
        &mut self,
        admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
    ) -> Step<()> {
        match self {
            Self::Legacy(values) => values.clear(),
            Self::Admitted(values) => {
                source_collection_work(admission, Some(values.len()))?;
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

#[implements("FR-204-AC-45")]
pub(super) fn source_collection_work<'fund>(
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
    units: Option<usize>,
) -> Step<()> {
    let Some(admission) = admission else {
        return Ok(());
    };
    let mut admission = admission.borrow_mut();
    let units = units
        .and_then(|units| u64::try_from(units).ok())
        .ok_or_else(|| admission_error(admission.refusal(ModelKeyError::SizeOverflow)))?;
    admission
        .work(units)
        .map_err(|_| admission_denied(&mut *admission))
}

#[implements("FR-204-AC-45")]
pub(super) fn source_bytes_compare<'fund>(
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
    left: &[u8],
    right: &[u8],
) -> Step<Ordering> {
    source_collection_work(admission, left.len().min(right.len()).checked_add(1))?;
    Ok(left.cmp(right))
}

#[implements("FR-204-AC-45")]
pub(super) fn source_keys_compare<'fund>(
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
    left: &ProbKey,
    right: &ProbKey,
) -> Step<Ordering> {
    if admission.is_some() {
        // SourceGraph::source fixes Labels and one unbound binding;
        // certificate_key forbids Pending. These are checks on our own
        // emitted keys, never an external query's eligibility test.
        for key in [left, right] {
            source_collection_work(admission, Some(1))?;
            if key.binding.is_some() {
                return Err(fault("admitted-source-keys-have-no-claim-controls").into());
            }
            source_collection_work(admission, Some(1))?;
            if key.activation_binding.is_some() {
                return Err(fault("admitted-source-keys-have-no-claim-controls").into());
            }
            source_collection_work(admission, Some(1))?;
            if key.monitor.is_some() {
                return Err(fault("admitted-source-keys-have-no-claim-controls").into());
            }
            source_collection_work(admission, Some(1))?;
            if key.accumulator.is_some() {
                return Err(fault("admitted-source-keys-have-no-claim-controls").into());
            }
            source_collection_work(admission, Some(1))?;
            if key.pending.is_some() {
                return Err(fault("admitted-source-keys-have-no-claim-controls").into());
            }
        }
        // The compared variable payload is the model byte slice. Fixed
        // absent controls require one key-comparator visit, as in the
        // existing byte owner (prefix bytes plus its terminating visit).
        source_collection_work(
            admission,
            left.model.len().min(right.model.len()).checked_add(1),
        )?;
    }
    // Keep the declared comparator, including all of its fields. The
    // certificate member is intentionally absent from ProbKey::Ord.
    Ok(left.cmp(right))
}

#[implements("FR-204-AC-45")]
pub(super) fn reserve_source_queue_capacity<'fund, T>(
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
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
            .map_err(|_| admission_denied(&mut *admission))?;
    }
    let mut reserve = |bytes: Option<usize>| -> Step<()> {
        let mut admission = admission.borrow_mut();
        let bytes = bytes
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or_else(|| admission_error(admission.refusal(ModelKeyError::SizeOverflow)))?;
        admission
            .work(bytes)
            .map_err(|_| admission_denied(&mut *admission))?;
        admission
            .reserve_storage(bytes)
            .map_err(|_| admission_denied(&mut *admission))
    };
    reserve_source_queue_capacity_with(
        values,
        additional,
        &mut Some((&mut reserve, &mut |error| {
            admission_error(admission.borrow_mut().refusal(error))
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
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
                ))
            })?;
    }
    Ok(())
}

#[implements("FR-204-AC-45")]
pub(super) fn source_sort_usizes<'fund>(
    admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
    values: &mut [usize],
) -> Step<()> {
    if admission.is_none() {
        values.sort_unstable();
        return Ok(());
    }
    #[implements("FR-204-AC-45")]
    fn sift<'fund>(
        admission: Option<&Rc<RefCell<impl ProbabilityFunding<'fund> + ?Sized>>>,
        values: &mut [usize],
        mut root: usize,
        end: usize,
    ) -> Step<()> {
        loop {
            source_collection_work(admission, Some(1))?;
            let Some(child) = root.checked_mul(2).and_then(|at| at.checked_add(1)) else {
                break;
            };
            if child >= end {
                break;
            }
            let mut largest = root;
            source_collection_work(admission, Some(1))?;
            if values[largest] < values[child] {
                largest = child;
            }
            if child + 1 < end {
                source_collection_work(admission, Some(1))?;
                if values[largest] < values[child + 1] {
                    largest = child + 1;
                }
            }
            if largest == root {
                break;
            }
            source_collection_work(admission, Some(1))?;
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
        source_collection_work(admission, Some(1))?;
        values.swap(0, end);
        sift(admission, values, 0, end)?;
    }
    Ok(())
}

#[cfg(feature = "test-support")]
pub(super) fn run_scenario<
    'model,
    S: crate::exact_probabilistic::private_scenarios::Scenario<'model>,
>(
    name: &str,
    scenario: &mut S,
) -> bool {
    tests::run_scenario(name, scenario)
}

#[cfg(feature = "test-support")]
#[path = "source_collections_tests.rs"]
mod tests;
