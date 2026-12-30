// SPDX-License-Identifier: AGPL-3.0-or-later
//! Invariant binding is independent of current membership and row order.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use filament_exact::{Bounds, EffectiveId, ObjectId, ObjectReference, StorageBudget, UniverseId};
use ix_trace_rs::implements;

use super::{walk::stop, AdmissionFailure, ClauseInfo, ExpansionFailure, TypeEnvironment, BROKEN};

/// All possible receiver types, including types first seen after creation.
/// Clauses with the same context share a single conformance computation.
#[derive(Default)]
pub(super) struct InvariantReceivers(BTreeMap<EffectiveId, BTreeSet<EffectiveId>>);

impl InvariantReceivers {
    #[implements("FR-120-AC-2", "FR-1097-AC-10")]
    pub(super) fn prepare(
        clauses: &[ClauseInfo],
        types: &TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AdmissionFailure> {
        let mut prepared = Self::default();
        for clause in clauses {
            if prepared.0.contains_key(&clause.context) {
                continue;
            }
            let mut applicable = BTreeSet::new();
            for declaration in types.object_types() {
                let receiver = declaration.key();
                if types.conforms(&receiver, &clause.context, bounds, storage)? {
                    applicable.insert(receiver);
                }
            }
            prepared.0.insert(clause.context.clone(), applicable);
        }
        Ok(prepared)
    }

    pub(super) fn for_clause(
        &self,
        clause: &ClauseInfo,
    ) -> Result<&BTreeSet<EffectiveId>, ExpansionFailure> {
        self.0.get(&clause.context).ok_or_else(|| stop(BROKEN))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::model::{contracts, walk::walk_of, ModelFinding};
    use crate::simulation::sampled::world::{initial, Model, World};
    use crate::simulation::test_route::with_ctx;
    use ix_trace_rs::trace;
    use serde_json::json;
    use std::sync::Arc;

    #[test]
    #[trace("FR-1097-AC-10", "FR-120-AC-2")]
    fn invariant_bindings_follow_membership_and_preserve_clause_order() {
        let world = World::new(&Model {
            package: "test/row-predicates",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Level", 0, 1)],
            fields: vec![("value", "ix://test/row-predicates/Level".to_owned())],
            operations: vec![],
            body: "invariant Z using v on M::Cell at current { self.value > 0 }\n\
                   invariant A using v on M::Cell at current { false }"
                .to_owned(),
            initial: json!({"value": {"integer": "0"}}),
        })
        .with_universe_keys(&["a", "b"]);
        let system = world.system();
        let mut state = initial(&system);
        let objects = state.state_mut().populations.values_mut().next().unwrap();
        let template = objects.get("a").unwrap().clone();
        Arc::make_mut(objects).insert(Arc::<str>::from("b"), template);
        let departed = with_ctx(|ctx| {
            let walk = walk_of(&system, &state, None, ctx).unwrap();
            let findings = contracts::invariants(&walk).unwrap();
            let clauses = findings
                .iter()
                .map(|finding| match finding {
                    ModelFinding::InvariantViolated {
                        clause,
                        self_object,
                        ..
                    } => (clause.as_str(), self_object),
                    _ => panic!("expected invariant violation"),
                })
                .collect::<Vec<_>>();
            let first = &walk.rows[0].reference;
            let second = &walk.rows[1].reference;
            assert_eq!(
                clauses,
                [("A", first), ("A", second), ("Z", first), ("Z", second)]
            );
            let receivers =
                Receivers::bind(&walk.rows, [second, first, second].into_iter(), None).unwrap();
            assert_eq!(receivers.resolve(second, None).unwrap(), Some(second));
            second.clone()
        });
        let objects = state.state_mut().populations.values_mut().next().unwrap();
        Arc::make_mut(objects).remove("b");
        with_ctx(|ctx| {
            let walk = walk_of(&system, &state, None, ctx).unwrap();
            let receivers = Receivers::bind(&walk.rows, [&departed].into_iter(), None).unwrap();
            assert!(receivers.resolve(&departed, None).unwrap().is_none());
            assert_eq!(contracts::invariants(&walk).unwrap().len(), 2);
        });
    }
}

/// Resolve an over binding against a single observation. The checked type of
/// the binding may be more general than the live object's effective type.
/// Preserve the first canonical row when populations share an identity.
pub(super) enum Receivers<'a> {
    Single(&'a [super::walk::Row]),
    Indexed(HashMap<(&'a UniverseId, &'a ObjectId), Option<&'a ObjectReference>>),
}

impl<'a> Receivers<'a> {
    pub(super) fn bind(
        rows: &'a [super::walk::Row],
        bindings: impl Iterator<Item = &'a ObjectReference> + Clone,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
    ) -> Result<Self, ExpansionFailure> {
        // One lookup needs no index. Retain the caller's fallible search
        // policy on the timed route, which controls temporary storage.
        if policy.is_some() || rows.len() < 2 || bindings.clone().take(2).count() < 2 {
            return Ok(Self::Single(rows));
        }
        // Index the requested identities, not the population. Repeated
        // occurrences share a slot and an absent receiver stays absent.
        let mut index = HashMap::new();
        for binding in bindings {
            index.try_reserve(1).map_err(|_| {
                ExpansionFailure::allocation((index.len() + 1).saturating_mul(
                    std::mem::size_of::<(&UniverseId, &ObjectId, Option<&ObjectReference>)>(),
                ))
            })?;
            index.insert((binding.universe(), binding.object()), None);
        }
        let mut remaining = index.len();
        for row in rows {
            let reference = &row.reference;
            if let Some(slot @ None) = index.get_mut(&(reference.universe(), reference.object())) {
                *slot = Some(reference);
                remaining -= 1;
                if remaining == 0 {
                    break;
                }
            }
        }
        Ok(Self::Indexed(index))
    }

    pub(super) fn resolve(
        &self,
        binding: &ObjectReference,
        policy: Option<&dyn super::key_budget::KeyPolicy>,
    ) -> Result<Option<&'a ObjectReference>, ExpansionFailure> {
        let key = (binding.universe(), binding.object());
        match self {
            Self::Indexed(index) => Ok(index.get(&key).copied().flatten()),
            Self::Single(rows) => {
                for row in *rows {
                    if let Some(policy) = policy {
                        policy.poll()?;
                    }
                    if (row.reference.universe(), row.reference.object()) == key {
                        return Ok(Some(&row.reference));
                    }
                }
                Ok(None)
            }
        }
    }
}
