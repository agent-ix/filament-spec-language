// SPDX-License-Identifier: AGPL-3.0-or-later
//! Population coverage and overlap across selected declaration tables.

use super::ModelDeclarationTable;
use filament_checked::key::DeclarationKey;
use filament_checked::node::AuthoredBound;
use filament_exact::{Bounds, EffectiveId, Stop, StorageBudget};
use filament_semantic_value::declaration::TypeEnvironment;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

/// A population covers the target when a member is the target or one of its
/// supertypes. Each caller supplies the identity and conformance operations
/// of its own admitted type environment.
///
/// # Errors
/// Propagates the first declined comparison from a metered caller.
#[implements("FR-104-AC-5")]
pub fn population_covers<'a, E>(
    members: impl IntoIterator<Item = &'a EffectiveId>,
    mut same: impl FnMut(&EffectiveId) -> Result<bool, E>,
    mut supertype: impl FnMut(&EffectiveId) -> Result<bool, E>,
) -> Result<bool, E> {
    for member in members {
        if same(member)? || supertype(member)? {
            return Ok(true);
        }
    }
    Ok(false)
}

type PopulationCandidate = (EffectiveId, usize, Option<u64>);
type KeyedPopulationCandidate<'a> = (&'a DeclarationKey, PopulationCandidate);

/// Resolve the covering population across selected declaration tables.
#[implements("FR-104-AC-5")]
pub fn population_candidates(
    models: &[(
        &ModelDeclarationTable,
        &BTreeMap<DeclarationKey, AuthoredBound>,
    )],
    object: EffectiveId,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Option<PopulationCandidate>, Vec<DeclarationKey>>, Stop> {
    let mut package_roots = BTreeSet::new();
    let mut found = Vec::new();
    for (model, authored) in models {
        if package_roots.insert(model.selection.identity.as_str()) {
            found.extend(model.populations_of(&object, authored, |sub, sup| {
                types.conforms(sub, sup, bounds, storage)
            })?);
        }
    }
    Ok(match found.as_slice() {
        [] => Ok(None),
        [(ordinal, _, member, bound)] => Ok(Some((
            member.clone(),
            *ordinal,
            bound.map(|bound| bound.maximum),
        ))),
        many => {
            let mut keys: Vec<DeclarationKey> =
                many.iter().map(|(_, key, _, _)| (*key).clone()).collect();
            keys.sort();
            Err(keys)
        }
    })
}

/// Resolve all populations whose member types overlap `object`.
#[implements("FR-336-AC-7")]
pub fn overlapping_population_candidates(
    models: &[(
        &ModelDeclarationTable,
        &BTreeMap<DeclarationKey, AuthoredBound>,
    )],
    object: EffectiveId,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<PopulationCandidate>, Stop> {
    let mut package_roots = BTreeSet::new();
    let mut found: Vec<KeyedPopulationCandidate<'_>> = Vec::new();
    for (model, authored) in models {
        if package_roots.insert(model.selection.identity.as_str()) {
            let overlapping = model.populations_overlapping(&object, authored, |sub, sup| {
                types.conforms(sub, sup, bounds, storage)
            })?;
            found.extend(
                overlapping
                    .into_iter()
                    .map(|(ordinal, key, member, bound)| {
                        (key, (member, ordinal, bound.map(|bound| bound.maximum)))
                    }),
            );
        }
    }
    found.sort_by_key(|(key, _)| *key);
    Ok(found.into_iter().map(|(_, candidate)| candidate).collect())
}
