// SPDX-License-Identifier: AGPL-3.0-or-later
//! Invariant binding is independent of current membership and row order.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use filament_checked::node::NodeKind;
use filament_exact::{
    Bounds, EffectiveId, ObjectId, ObjectReference, StorageBudget, UniverseId, ValueType,
};
use filament_semantic_value::declaration::FieldRef;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval_kernel::row_view::{FieldId, ValueRef};
use ix_trace_rs::implements;

use super::{
    walk::stop, AdmissionFailure, ClauseInfo, ExpansionFailure, PredicateReading, TypeEnvironment,
    BROKEN,
};
use crate::context::EvalContext;
use crate::simulation::runtime_contract::{
    Observation, ObservationContext, ObservationPhase, RowLayout, RowLayoutError, RowPredicate,
};

mod boolean;

/// Checked Boolean decisions and optional-field presence tests bound to
/// one concrete live receiver. The layout owns all decoding, including
/// optional payloads whose representation spans more than one word.
pub struct DirectRowPredicate<'a, L> {
    owner: std::sync::Arc<()>,
    layout: &'a L,
    occurrence: &'a OccurrenceKey,
    receiver: &'a ObjectReference,
    phase: ObservationPhase,
    reads: boolean::BooleanReads,
}

impl<'a, L: RowLayout> DirectRowPredicate<'a, L> {
    /// Bind a checked expression whose receiver occupies local slot zero.
    /// The caller resolves the field in this receiver's effective view.
    /// Other expressions remain with the general evaluator.
    ///
    /// # Errors
    /// A checked field could not be resolved in the supplied layout.
    #[implements("FR-1097-AC-10")]
    fn prepare(
        system: &super::ModelSystem<'_>,
        layout: &'a L,
        occurrence: &'a OccurrenceKey,
        receiver: &'a ObjectReference,
        phase: ObservationPhase,
        mut resolve: impl FnMut(&ObjectReference, &FieldRef) -> Result<FieldId, RowLayoutError>,
    ) -> Result<Option<Self>, RowLayoutError> {
        use filament_checked::model::observation::Observation as Site;
        let Some(entry) = system.input().state_clauses.iter().find(|entry| {
            &entry.identity == occurrence.node() && &entry.claim == occurrence.origin()
        }) else {
            return Ok(None);
        };
        let receiver_type = receiver.object_type();
        let same = |candidate: &super::StateClauseEntry| std::ptr::eq(entry, candidate);
        let applies = match (entry.observation, phase) {
            (Site::Current, _) => system.bound_invariants(receiver_type).any(same),
            (Site::Pre, ObservationPhase::Parent) => system
                .bound_actions(receiver_type)
                .is_some_and(|mut actions| actions.any(|action| action.preconditions().any(same))),
            (Site::Post, ObservationPhase::Successor) => system
                .bound_actions(receiver_type)
                .is_some_and(|mut actions| actions.any(|action| action.postconditions().any(same))),
            _ => false,
        };
        if !applies {
            return Ok(None);
        }
        let Some(clause) = system
            .input()
            .evaluator
            .state_clause(&entry.name)
            .filter(|clause| clause.identity() == occurrence.node())
        else {
            return Ok(None);
        };
        let Some(reads) = boolean::BooleanReads::bind(clause.body().root(), |field| {
            let id = resolve(receiver, field)?;
            layout.field(id)?;
            Ok(id)
        })?
        else {
            return Ok(None);
        };
        Ok(Some(Self {
            owner: system.observation_owner.clone(),
            layout,
            occurrence,
            receiver,
            phase,
            reads,
        }))
    }
}

impl<L: RowLayout> RowPredicate for DirectRowPredicate<'_, L> {
    #[implements("FR-1097-AC-10")]
    fn evaluate(
        &self,
        observation: Observation<'_>,
        eval: &mut EvalContext<'_>,
        context: &ObservationContext<'_>,
    ) -> Result<PredicateReading, ExpansionFailure> {
        eval.poll()
            .map_err(|record| ExpansionFailure::Stopped(*record))?;
        if !std::sync::Arc::ptr_eq(&self.owner, observation.owner)
            || !std::sync::Arc::ptr_eq(&self.owner, context.owner)
            || observation.occurrence != self.occurrence
            || observation.receiver != Some(self.receiver)
            || observation.phase != self.phase
            || observation.row.schema() != self.layout.schema()
        {
            return Err(stop(BROKEN));
        }
        self.reads.evaluate(self.layout, observation, eval)
    }
}

/// All possible receiver types, including types first seen after creation.
/// Clauses with the same context share a single conformance computation.
#[derive(Default)]
pub(super) struct InvariantReceivers(BTreeMap<EffectiveId, BTreeSet<EffectiveId>>);

impl super::ModelSystem<'_> {
    /// Lend the original current-state clauses for one live effective type.
    /// The input entry distinguishes ordinary constraints from invariants.
    #[implements("FR-1097-AC-10")]
    pub fn bound_invariants<'model>(
        &'model self,
        receiver: &'model EffectiveId,
    ) -> impl Iterator<Item = &'model super::StateClauseEntry> {
        let entries = self.input.state_clauses.as_slice();
        let contexts = &self.clauses.invariant_receivers.0;
        self.clauses.invariants.iter().filter_map(move |clause| {
            contexts
                .get(&clause.context)?
                .contains(receiver)
                .then(|| &entries[clause.source_index])
        })
    }
}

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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::model::{contracts, walk::walk_of, ModelFinding};
    use crate::simulation::sampled::world::{initial, Model, World};
    use crate::simulation::test_route::with_ctx;
    use ix_trace_rs::trace;
    use serde_json::json;
    use std::sync::Arc;

    mod direct;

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
                system
                    .bound_invariants(first.object_type())
                    .map(|entry| entry.name.as_str())
                    .collect::<Vec<_>>(),
                ["A", "Z"]
            );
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
