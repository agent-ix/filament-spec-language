// SPDX-License-Identifier: AGPL-3.0-or-later
//! NFR-011-AC-1: keyed views of the lists a check or lowering loop reads once
//! per item, built once beside the list, and the test-only count of the items
//! they read.

use std::collections::HashMap;
use std::hash::Hash;

use fsl_forms::{BinderForm, BinderKind, ProtocolDeclarationForm};
use ix_trace_rs::implements;

/// Values by key, the first value of each key winning, as `Iterator::find`
/// over the values would choose it. It is read by key only.
pub(crate) struct FirstBy<K, V> {
    values: HashMap<K, V>,
}

impl<K: Eq + Hash, V: Copy> FirstBy<K, V> {
    #[implements("NFR-011-AC-1")]
    pub(crate) fn new(values: impl IntoIterator<Item = V>, key: impl Fn(V) -> K) -> Self {
        let mut index = HashMap::new();
        for value in values {
            step();
            index.entry(key(value)).or_insert(value);
        }
        Self { values: index }
    }

    #[implements("NFR-011-AC-1")]
    pub(crate) fn get<Q>(&self, key: &Q) -> Option<V>
    where
        K: std::borrow::Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        step();
        self.values.get(key).copied()
    }
}

/// A protocol's record binders in source order, to find the one a declaration
/// introduces without reading every binder.
pub(crate) struct RecordBinders<'a> {
    by_start: Vec<&'a BinderForm>,
}

impl<'a> RecordBinders<'a> {
    pub(crate) fn new(protocol: &'a ProtocolDeclarationForm) -> Self {
        let mut by_start: Vec<&BinderForm> = protocol
            .binders
            .iter()
            .inspect(|_| step())
            .filter(|binder| binder.kind == BinderKind::RecordBinder)
            .collect();
        // Stable, so equal starts keep their source order.
        by_start.sort_by_key(|binder| binder.name.span.start);
        Self { by_start }
    }

    /// The `as (x: T)` record binder of the node `declaration` declares: the
    /// first record binder written after the node's name. Every node that has
    /// one writes it before any other binder.
    #[implements("NFR-011-AC-1")]
    pub(crate) fn of(
        &self,
        protocol: &ProtocolDeclarationForm,
        declaration: usize,
    ) -> Option<&'a BinderForm> {
        let end = protocol.declarations.get(declaration)?.name.span.end;
        let at = self
            .by_start
            .partition_point(|binder| binder.name.span.start < end);
        step();
        self.by_start.get(at).copied()
    }
}

/// Count one item read, in test builds only.
#[inline]
pub(crate) fn step() {
    steps_of(1);
}

/// Count `amount` items read, in test builds only.
#[inline]
pub(crate) fn steps_of(amount: u128) {
    #[cfg(test)]
    steps::add(u64::try_from(amount).unwrap_or(u64::MAX));
    #[cfg(not(test))]
    let _ = amount;
}

/// The items read on this thread.
#[cfg(test)]
pub(crate) mod steps {
    use std::cell::Cell;

    thread_local! {
        static STEPS: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn add(count: u64) {
        STEPS.with(|steps| steps.set(steps.get().saturating_add(count)));
    }

    /// The items `run` reads.
    pub(crate) fn taken_by(run: impl FnOnce()) -> u64 {
        STEPS.with(|steps| steps.set(0));
        run();
        STEPS.with(Cell::get)
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::{steps, FirstBy};

    /// The first value of a key is kept, as a front-to-back search finds it,
    /// and indexing and finding read each value once.
    #[trace("NFR-011-AC-1")]
    #[test]
    fn an_index_keeps_the_first_value_and_reads_each_once() {
        let run = |count: usize| {
            let values: Vec<(usize, usize)> = (0..count).map(|at| (at / 2, at)).collect();
            steps::taken_by(|| {
                let index = FirstBy::new(&values, |value| value.0);
                for key in 0..count / 2 {
                    assert_eq!(index.get(&key), Some(&(key, 2 * key)));
                }
                assert_eq!(index.get(&count), None);
            })
        };
        assert_eq!(run(64), 64 + 32 + 1);
        assert_eq!(run(128), 128 + 64 + 1);
    }
}
