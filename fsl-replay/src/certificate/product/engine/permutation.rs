// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned composition of native permutation storage.

use filament_checked::key::DeclarationKey;
use fsl_eval::simulation::Permutation;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn identity() -> Permutation {
    Permutation {
        maps: BTreeMap::new(),
    }
}

pub(super) fn of(
    population: &DeclarationKey,
    pairs: impl IntoIterator<Item = (String, String)>,
) -> Permutation {
    let moved: BTreeMap<_, _> = pairs.into_iter().filter(|(from, to)| from != to).collect();
    let maps = if moved.is_empty() {
        BTreeMap::new()
    } else {
        BTreeMap::from([(population.clone(), moved)])
    };
    Permutation { maps }
}

fn image<'a>(permutation: &'a Permutation, population: &DeclarationKey, key: &'a str) -> &'a str {
    permutation
        .maps
        .get(population)
        .and_then(|map| map.get(key))
        .map_or(key, String::as_str)
}

/// Apply right first, then left, retaining only actually moved keys.
pub(super) fn compose(left: &Permutation, right: &Permutation) -> Permutation {
    let populations: BTreeSet<_> = left.maps.keys().chain(right.maps.keys()).collect();
    let mut maps = BTreeMap::new();
    for population in populations {
        let keys: BTreeSet<_> = left
            .maps
            .get(population)
            .into_iter()
            .chain(right.maps.get(population))
            .flat_map(BTreeMap::keys)
            .collect();
        let moved: BTreeMap<_, _> = keys
            .into_iter()
            .filter_map(|key| {
                let to = image(left, population, image(right, population, key));
                (to != key).then(|| (key.clone(), to.to_owned()))
            })
            .collect();
        if !moved.is_empty() {
            maps.insert(population.clone(), moved);
        }
    }
    Permutation { maps }
}

pub(super) fn copy_population() -> DeclarationKey {
    DeclarationKey {
        package: "fsl/copy-swap".to_owned(),
        node: "ix://fsl/copy-swap/trace-variables".to_owned(),
    }
}
