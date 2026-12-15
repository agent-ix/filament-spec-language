// SPDX-License-Identifier: AGPL-3.0-or-later
//! Project admitted collection applications under the caller's existing walk.

use super::operation::Collection;
use super::{
    fault, BuildError, CheckedLiteral, CheckedNodeId, CheckedTerm, Context, NodeKind, NodeMap,
    ReaderBuilder, ReaderProjectedNode, ValueType, Visit,
};
use filament_exact::{CardinalityBound, CollectionType};
use ix_trace_rs::implements;

mod slots;

type Projected = (NodeKind<usize, CheckedLiteral>, Vec<usize>);

impl ReaderBuilder<'_, '_> {
    #[implements("FR-390-AC-41", "FR-226-AC-13", "FR-940-AC-86")]
    pub(super) fn collection_operation(
        &mut self,
        id: &CheckedNodeId,
        kind: Collection,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &NodeMap<usize>,
    ) -> Result<Projected, BuildError> {
        let visit = match kind {
            Collection::Sequence | Collection::Set | Collection::Bag | Collection::OrderedSet => {
                let ValueType::Collection(collection) = &self.value_type(id)? else {
                    return Err(fault("reader-collection-has-collection-type").into());
                };
                let elements = self.project_arguments(id, Some(arguments), context, locals)?;
                let children = self.copy_indices(&elements)?;
                return Ok((
                    NodeKind::Collection {
                        collection_type: self.collection_copy(collection)?,
                        elements,
                    },
                    children,
                ));
            }
            Collection::Fold | Collection::Reduce => {
                return self.fold_operation(id, kind, arguments, context, locals);
            }
            Collection::Slots => return self.place_reference(id, arguments, context, locals),
            Collection::Map | Collection::FlatMap => Visit::Map,
            Collection::Filter => Visit::Filter,
            Collection::Forall => Visit::Forall,
            Collection::Exists => Visit::Exists,
            Collection::Count => Visit::Count,
            Collection::Sum => Visit::Sum,
            Collection::Only => Visit::Only,
        };
        let [source_term, CheckedTerm::Binding { name, value, .. }] = arguments else {
            return Err(fault("reader-collection-query-has-source-and-binder").into());
        };
        let filament_contract_model::CheckedBindingNameKind::Other(_) = name.kind() else {
            return Err(fault("reader-collection-query-binder-has-name").into());
        };
        let slot = self.next_slot(context, locals)?;
        let binder = self.binder_of(id, name.as_ref(), value, slot, context)?;
        let source = self.project_argument(id, source_term, context, locals)?;
        let mut body_locals = locals
            .copy(self.preparation)
            .map_err(|_| BuildError::Preparation)?;
        if let Some(binder) = binder {
            body_locals
                .insert(0, binder, slot, self.preparation)
                .map_err(|_| BuildError::Preparation)?;
        }
        let body = self.project_argument(id, value, context, &body_locals)?;
        let children = self.copy_indices(&[source, body])?;
        if matches!(visit, Visit::Forall | Visit::Exists) {
            if let Some(presence) =
                self.slot_presence(source, body, slot, matches!(visit, Visit::Forall))?
            {
                // The wire keeps the selector binding and its visits. SlotPresence
                // reads the receiver's presence bits without an evaluator local.
                return Ok((presence, children));
            }
        }
        self.grow_frame(
            context,
            slot.checked_add(1)
                .ok_or_else(|| fault("reader-query-slot-fits"))?,
        );
        let query = NodeKind::Query {
            visit,
            slot,
            name: self.copy_text(name.as_ref())?,
            source,
            body,
        };
        if matches!(kind, Collection::FlatMap) {
            return self.flat_map(query, source, body, children);
        }
        Ok((query, children))
    }

    /// FR-093 fuses the map and flatten. Only the outer term has a wire visit.
    #[implements("FR-390-AC-41", "FR-226-AC-13", "FR-940-AC-86")]
    fn flat_map(
        &mut self,
        query: NodeKind<usize, CheckedLiteral>,
        source: usize,
        body: usize,
        children: Vec<usize>,
    ) -> Result<Projected, BuildError> {
        let ValueType::Collection(collection) = &self.nodes[source].value_type else {
            return Err(fault("reader-flat-map-source-is-collection").into());
        };
        let kind = collection.kind();
        // A unique collection can collapse equal mapped values to one element.
        let bound = collection
            .bound()
            .map(|bound| {
                let minimum = if kind.is_unique() {
                    bound.minimum().min(1)
                } else {
                    bound.minimum()
                };
                CardinalityBound::new(minimum, bound.maximum())
                    .map_err(|_| fault("reader-map-bound-is-representable"))
            })
            .transpose()?;
        let element = self.copy_type(&self.nodes[body].value_type)?;
        self.storage(256 + 8)?;
        let mapped = self
            .types()
            .construct_type(|| ValueType::collection(CollectionType::new(kind, element, bound)))
            .map_err(|_| BuildError::Preparation)?;
        let mut map = ReaderProjectedNode::leaf(query, mapped);
        map.children = children;
        map.body_walk_node = true;
        let map = self.push(map)?;
        Ok((NodeKind::Flatten(map), self.copy_indices(&[map])?))
    }

    #[implements("FR-390-AC-41", "FR-226-AC-13", "FR-940-AC-86")]
    fn fold_operation(
        &mut self,
        id: &CheckedNodeId,
        kind: Collection,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &NodeMap<usize>,
    ) -> Result<Projected, BuildError> {
        let [source, CheckedTerm::Binding {
            name: outer, value, ..
        }, rest @ ..] = arguments
        else {
            return Err(fault("reader-fold-has-source-and-accumulator").into());
        };
        let Some(CheckedTerm::Binding {
            name: inner,
            value: step,
            ..
        }) = crate::introduced_binders::fold_binding(value)
        else {
            return Err(fault("reader-fold-has-element-binding").into());
        };
        let seed = match (kind, rest) {
            (Collection::Fold, [seed]) => Some(seed),
            (Collection::Reduce, []) => None,
            _ => return Err(fault("reader-fold-has-one-identity-and-reduce-none").into()),
        };
        let source = self.project_argument(id, source, context, locals)?;
        let accumulator = self.next_slot(context, locals)?;
        let binder = accumulator
            .checked_add(1)
            .ok_or_else(|| fault("reader-fold-binder-fits"))?;
        let mut scope = locals
            .copy(self.preparation)
            .map_err(|_| BuildError::Preparation)?;
        // The single-binder cache is keyed by application, so look up each name separately.
        for (name, slot) in [(outer, accumulator), (inner, binder)] {
            let filament_contract_model::CheckedBindingNameKind::Other(_) = name.kind() else {
                return Err(fault("reader-fold-uses-named-bindings").into());
            };
            if let Some(node) = self.binder_node(name.as_ref(), step, slot, context)? {
                scope
                    .insert(0, node, slot, self.preparation)
                    .map_err(|_| BuildError::Preparation)?;
            }
        }
        self.grow_frame(
            context,
            binder
                .checked_add(1)
                .ok_or_else(|| fault("reader-fold-frame-fits"))?,
        );
        let step = self.project_argument(id, step, context, &scope)?;
        // The identity is outside both bindings and last in the wire's visit order.
        let identity = seed
            .map(|seed| self.project_argument(id, seed, context, locals))
            .transpose()?;
        let mut children = self.copy_indices(&[source, step])?;
        if let Some(seed) = identity {
            self.room(&mut children)?;
            children.push(seed);
        }
        Ok((
            NodeKind::Fold {
                accumulator,
                binder,
                source,
                step,
                identity,
                accumulator_name: self.copy_text(outer.as_ref())?,
                binder_name: self.copy_text(inner.as_ref())?,
            },
            children,
        ))
    }
}
