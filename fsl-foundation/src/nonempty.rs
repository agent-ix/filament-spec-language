// SPDX-License-Identifier: AGPL-3.0-or-later
//! Collections and records whose shape rules out empty or unpaired values.

use alloc::vec::Vec;
use core::fmt;
use serde::{Deserialize, Deserializer, Serialize};

/// A vector that always contains at least one item.
#[derive(Clone, Eq, PartialEq, Serialize)]
#[serde(transparent)]
pub struct NonEmptyVec<T>(Vec<T>);

impl<T: fmt::Debug> fmt::Debug for NonEmptyVec<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// Error returned when a vector contains no items.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EmptyCollection;

impl<T> NonEmptyVec<T> {
    /// Builds a collection from its first item and any remaining items.
    pub fn new(first: T, rest: impl IntoIterator<Item = T>) -> Self {
        let mut items = Vec::new();
        items.push(first);
        items.extend(rest);
        Self(items)
    }

    /// Converts a vector, rejecting an empty vector.
    pub fn try_from_vec(items: Vec<T>) -> Result<Self, EmptyCollection> {
        if items.is_empty() {
            Err(EmptyCollection)
        } else {
            Ok(Self(items))
        }
    }

    /// Returns the items as a slice.
    pub fn as_slice(&self) -> &[T] {
        &self.0
    }

    /// Returns the items as a mutable slice.
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.0
    }

    /// Returns the number of items.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Reports whether the collection is empty. Always `false`.
    pub const fn is_empty(&self) -> bool {
        false
    }

    /// Returns the first item.
    pub fn first(&self) -> &T {
        &self.0[0]
    }

    /// Returns the last item.
    pub fn last(&self) -> &T {
        self.0.last().expect("non-empty collection invariant")
    }

    /// Iterates over the items.
    pub(crate) fn iter(&self) -> core::slice::Iter<'_, T> {
        self.0.iter()
    }

    /// Consumes the collection and returns its items.
    pub fn into_vec(self) -> Vec<T> {
        self.0
    }

    /// Maps every item while preserving the non-empty collection invariant.
    pub fn map<U>(self, map: impl FnMut(T) -> U) -> NonEmptyVec<U> {
        NonEmptyVec(self.0.into_iter().map(map).collect())
    }
}

impl<T> TryFrom<Vec<T>> for NonEmptyVec<T> {
    type Error = EmptyCollection;
    fn try_from(value: Vec<T>) -> Result<Self, Self::Error> {
        Self::try_from_vec(value)
    }
}

impl<T> IntoIterator for NonEmptyVec<T> {
    type Item = T;
    type IntoIter = alloc::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, T> IntoIterator for &'a NonEmptyVec<T> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T> core::ops::Deref for NonEmptyVec<T> {
    type Target = [T];
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl<'de, T: Deserialize<'de>> Deserialize<'de> for NonEmptyVec<T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let items = Vec::<T>::deserialize(deserializer)?;
        Self::try_from_vec(items)
            .map_err(|_| serde::de::Error::custom("expected at least one item"))
    }
}

/// One value and its associated value, kept together as a single item.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct PairedItem<A, B> {
    first: A,
    second: B,
}

impl<A, B> PairedItem<A, B> {
    /// Creates a pair.
    pub fn new(first: A, second: B) -> Self {
        Self { first, second }
    }
    /// Returns the first value.
    pub fn first(&self) -> &A {
        &self.first
    }
    /// Returns the second value.
    pub fn second(&self) -> &B {
        &self.second
    }
    /// Consumes the pair and returns its values.
    pub fn into_parts(self) -> (A, B) {
        (self.first, self.second)
    }
}

impl fmt::Display for EmptyCollection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("collection must not be empty")
    }
}

#[cfg(test)]
mod tests {
    use super::NonEmptyVec;
    use ix_trace_rs::trace;

    /// FR-091-AC-14: empty refusals cannot enter through a wire decoder, and
    /// the nonempty wrapper preserves the established array representation.
    #[trace("FR-091-AC-14")]
    #[test]
    fn nonempty_wire_rejects_empty_and_keeps_array_shape() {
        assert!(serde_json::from_str::<NonEmptyVec<u8>>("[]").is_err());

        let items = NonEmptyVec::new(1, [2]);
        assert_eq!(serde_json::to_string(&items).expect("serialize"), "[1,2]");
    }
}
