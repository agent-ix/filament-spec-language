// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: an admitted hyper atom projected over its ordered atom slots.

use filament_checked::node::NodeKind;
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use ix_trace_rs::implements;

use super::{group_member, integer, malformed, reference, text, BTreeMap, BTreeSet};
use crate::bare_term::walk_failure;
use crate::reader_protocol_projection::{BareWalker, ReaderProtocolProjection};
use crate::{BareClauseRefusal, BarePackage};
use filament_semantic_value::provenance::OccurrenceKey;

/// A package atom's evaluator nodes and the trace component of every model
/// read, derived from the admitted slot nodes at their declared levels.
pub struct BareHyperTerm {
    projection: ReaderProtocolProjection,
    components: BTreeMap<ExpressionLocation, usize>,
}

impl BareHyperTerm {
    /// The atom's projection through the shared reader expression walker.
    pub fn projection(&self) -> &ReaderProtocolProjection {
        &self.projection
    }

    /// The owning trace component of each projected model read.
    pub fn component_reads(&self) -> &BTreeMap<ExpressionLocation, usize> {
        &self.components
    }
}

impl BarePackage<'_> {
    /// Run the same selection, slot validation and normal-form walk as
    /// admission. A projection consumes graph nodes and ordered keys only.
    #[implements("FR-940-AC-84")]
    fn projection_inputs(
        &self,
        claim: &OccurrenceKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<super::ProjectionInputs, BareClauseRefusal> {
        match self.read_hyper(
            claim,
            bounds,
            storage,
            super::Mode::<BareClauseRefusal>::Projection,
            |_, _, _| Ok(()),
        )? {
            super::View::Projection(selection) => Ok(selection),
            super::View::Form(_) => Err(malformed(claim)),
        }
    }

    /// Project the `match` conjunct whose condition node is `condition`
    /// over its ordered step-label slots, with no source expression and no
    /// re-lowering. Charges no evaluation work.
    ///
    /// # Errors
    /// Preserves the hyper form's typed refusal. A foreign condition, or a
    /// slot the walker does not bind at its level, refuses `MalformedNode`
    /// at the selected hyperproperty node.
    #[ix_trace_rs::string_edge]
    #[implements("FR-940-AC-16", "FR-940-AC-84")]
    pub fn project_hyper_match(
        &self,
        claim: &OccurrenceKey,
        condition: &filament_exact::NodeKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ReaderProtocolProjection, BareClauseRefusal> {
        let form = self.projection_inputs(claim, bounds, storage)?;
        let conjunct = form
            .match_conjuncts
            .iter()
            .find(|conjunct| conjunct.condition == *condition)
            .ok_or_else(|| malformed(claim))?;
        let (_, identities) = self.witness()?;
        let walker = BareWalker::new(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(crate::BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))
        .map_err(crate::BareSelectionFailure::from)?
        .with_populations(self);
        let projection = walker
            .project_term(
                condition,
                &conjunct.binders,
                ExpressionOwner::TypeDeclaration {
                    name: "hyper package match".to_owned(),
                },
            )
            .map_err(walk_failure)?;
        for (level, binder) in conjunct.binders.iter().enumerate() {
            if projection.local_slot(binder) != Some(level) {
                return Err(malformed(claim));
            }
        }
        Ok(projection)
    }

    /// Project `atom` of the selected claim's package formula, binding all
    /// admitted atom slots in level order. Charges no evaluation work.
    ///
    /// # Errors
    /// Preserves the hyper form's typed refusal. A foreign atom, unknown
    /// slot, or model read rooted in zero or multiple components refuses
    /// `MalformedNode` at the selected hyperproperty node.
    #[ix_trace_rs::string_edge]
    #[implements("FR-940-AC-84")]
    pub fn project_hyper_holds(
        &self,
        claim: &OccurrenceKey,
        atom: usize,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareHyperTerm, BareClauseRefusal> {
        let form = self.projection_inputs(claim, bounds, storage)?;
        let (_, root, _) = form
            .atoms
            .iter()
            .find(|(index, _, _)| *index == atom)
            .ok_or_else(|| malformed(claim))?;
        let node = self
            .node_by_key(claim.node(), bounds, storage)?
            .ok_or_else(|| malformed(claim))?;
        let hyper = crate::resolve_hyper_root(self.package(), claim, bounds, storage)?
            .map_err(|_| malformed(claim))?;
        let wrapper = self
            .node_by_key(hyper.body().ok_or_else(|| malformed(claim))?, bounds, storage)?
            .ok_or_else(|| malformed(claim))?;
        let filament_contract_model::CheckedTerm::Application { arguments, .. } = &wrapper.body
        else {
            return Err(malformed(claim));
        };
        let graph = crate::read::wire_graph(self.package(), bounds, storage)
            .map_err(super::hyper_key(claim))?;
        let nodes: BTreeMap<_, _> = self
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let mut pending: Vec<_> = form
            .atoms
            .iter()
            .map(|(_, key, _)| {
                self.node_by_key(key, bounds, storage)
                    .map_err(BareClauseRefusal::from)?
                    .map(|node| &node.node_id)
                    .ok_or_else(|| malformed(claim))
            })
            .collect::<Result<_, _>>()?;
        pending.push(
            arguments
                .first()
                .and_then(reference)
                .ok_or_else(|| malformed(claim))?,
        );
        let mut seen = BTreeSet::new();
        let mut keys = BTreeMap::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            if u64::try_from(seen.len()).map_or(true, |n| n > super::FORMULA_VISITS) {
                return Err(super::pending(&node.node_id, "hyper-formula-work"));
            }
            let found = nodes.get(id).ok_or_else(|| malformed(claim))?;
            if self.package().node_kind(&found.node_id)
                == Some(filament_contract_model::CheckedNodeKind::Value(
                    filament_contract_model::ValueForm::Parameter,
                ))
                && group_member(&found.body, "name")
                    .and_then(text)
                    .is_some_and(|name| name.starts_with("slot_"))
            {
                let level = integer(group_member(&found.body, "level"), bounds, storage)?
                    .ok_or_else(|| malformed(claim))?;
                keys.insert(
                    level,
                    graph
                        .key(id, bounds, storage)
                        .map_err(super::hyper_key(claim))?,
                );
            } else {
                pending.extend(found.body.reference_targets());
            }
        }
        if keys.len() != form.atom_slots.len() || keys.keys().copied().ne(0..form.atom_slots.len())
        {
            return Err(malformed(claim));
        }
        let binders: Vec<_> = keys.into_values().collect();
        let (_, identities) = self.witness()?;
        let walker = BareWalker::new(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(crate::BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))
        .map_err(crate::BareSelectionFailure::from)?
        .with_populations(self);
        let projection = walker
            .project_term(
                root,
                &binders,
                ExpressionOwner::TypeDeclaration {
                    name: format!("hyper package holds {atom}"),
                },
            )
            .map_err(walk_failure)?;
        for (level, binder) in binders.iter().enumerate() {
            if projection.local_slot(binder) != Some(level) {
                return Err(malformed(claim));
            }
        }
        let components =
            components(&projection, &form.atom_slots).ok_or_else(|| malformed(claim))?;
        Ok(BareHyperTerm {
            projection,
            components,
        })
    }
}

/// Propagate slot ownership through the expression DAG, keeping independent
/// reads in a Boolean composition independent. A model read needs exactly
/// one owning trace; an unbound local never receives a default component.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Ownership {
    None,
    Trace(usize),
    Mixed,
}

impl Ownership {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, other) | (other, Self::None) => other,
            (Self::Trace(first), Self::Trace(second)) if first == second => self,
            (Self::Trace(_), Self::Trace(_)) | (Self::Mixed, _) | (_, Self::Mixed) => Self::Mixed,
        }
    }
}

enum OwnershipStep<'a> {
    Visit(usize),
    Finish(usize),
    Bind {
        slots: &'a [usize],
        initializer: Option<usize>,
        body: usize,
    },
    Restore(usize, Option<Ownership>),
}

fn components(
    projection: &ReaderProtocolProjection,
    slots: &[filament_checked::model::hyper::AtomSlot],
) -> Option<BTreeMap<ExpressionLocation, usize>> {
    let mut owners: BTreeMap<usize, Ownership> = BTreeMap::new();
    let mut bindings = BTreeMap::new();
    let mut reads = BTreeMap::new();
    let mut pending = vec![OwnershipStep::Visit(projection.root())];
    while let Some(step) = pending.pop() {
        let index = match step {
            OwnershipStep::Bind {
                slots,
                initializer,
                body,
            } => {
                let ownership = match initializer {
                    Some(initializer) => *owners.get(&initializer)?,
                    None => Ownership::None,
                };
                for slot in slots {
                    let previous = bindings.insert(*slot, ownership);
                    pending.push(OwnershipStep::Restore(*slot, previous));
                }
                pending.push(OwnershipStep::Visit(body));
                continue;
            }
            OwnershipStep::Restore(slot, previous) => {
                match previous {
                    Some(previous) => {
                        bindings.insert(slot, previous);
                    }
                    None => {
                        bindings.remove(&slot);
                    }
                }
                continue;
            }
            OwnershipStep::Visit(index) => {
                if owners.contains_key(&index) {
                    continue;
                }
                pending.push(OwnershipStep::Finish(index));
                match projection.kind(index)? {
                    NodeKind::Let {
                        slot, value, body, ..
                    }
                    | NodeKind::Query {
                        slot,
                        source: value,
                        body,
                        ..
                    } => {
                        pending.push(OwnershipStep::Bind {
                            slots: std::slice::from_ref(slot),
                            initializer: Some(*value),
                            body: *body,
                        });
                        pending.push(OwnershipStep::Visit(*value));
                    }
                    NodeKind::Case {
                        scrutinee, arms, ..
                    } => {
                        for arm in arms.iter().rev() {
                            pending.push(OwnershipStep::Bind {
                                slots: &arm.binders,
                                initializer: Some(*scrutinee),
                                body: arm.body,
                            });
                        }
                        pending.push(OwnershipStep::Visit(*scrutinee));
                    }
                    NodeKind::Seq {
                        slot,
                        low,
                        high,
                        body,
                        ..
                    } => {
                        pending.push(OwnershipStep::Bind {
                            slots: std::slice::from_ref(slot),
                            initializer: None,
                            body: *body,
                        });
                        pending.push(OwnershipStep::Visit(*high));
                        pending.push(OwnershipStep::Visit(*low));
                    }
                    _ => pending.extend(
                        projection
                            .children(index)?
                            .iter()
                            .rev()
                            .map(|child| OwnershipStep::Visit(*child)),
                    ),
                }
                continue;
            }
            OwnershipStep::Finish(index) => index,
        };
        let kind = projection.kind(index)?;
        let ownership = match kind {
            NodeKind::Local(level) => match slots.get(*level) {
                Some(slot) => Ownership::Trace(slot.trace()),
                None => *bindings.get(level)?,
            },
            NodeKind::Let { body, .. } | NodeKind::Seq { body, .. } => *owners.get(body)?,
            NodeKind::If {
                then, otherwise, ..
            } => owners.get(then)?.join(*owners.get(otherwise)?),
            NodeKind::Case { arms, .. } => {
                let mut ownership = Ownership::None;
                for arm in arms {
                    ownership = ownership.join(*owners.get(&arm.body)?);
                }
                ownership
            }
            NodeKind::Query {
                visit,
                source,
                body,
                ..
            } => match visit {
                filament_checked::node::Visit::Filter => *owners.get(source)?,
                filament_checked::node::Visit::Map | filament_checked::node::Visit::Only => {
                    *owners.get(body)?
                }
                filament_checked::node::Visit::Forall
                | filament_checked::node::Visit::Exists
                | filament_checked::node::Visit::Count
                | filament_checked::node::Visit::Sum => Ownership::None,
            },
            _ => {
                let mut ownership = Ownership::None;
                for child in projection.children(index)? {
                    ownership = ownership.join(*owners.get(child)?);
                }
                ownership
            }
        };
        if model_read(kind) {
            let Ownership::Trace(component) = ownership else {
                return None;
            };
            reads.insert(projection.location(index)?.clone(), component);
        }
        owners.insert(index, ownership);
    }
    // Function bodies are separate projection contexts. A read in one has
    // no atom-slot owner, so it must never select the first component by
    // falling through the root context's component map.
    let mut index = 0;
    while let Some(kind) = projection.kind(index) {
        if model_read(kind) && !owners.contains_key(&index) {
            return None;
        }
        index += 1;
    }
    Some(reads)
}

fn model_read(kind: &NodeKind<usize, filament_checked::node::CheckedLiteral>) -> bool {
    matches!(
        kind,
        NodeKind::Attribute { .. }
            | NodeKind::History { .. }
            | NodeKind::Navigate { .. }
            | NodeKind::Reaches { .. }
            | NodeKind::ReachesEnd { .. }
            | NodeKind::AllInstances { .. }
            | NodeKind::Lookup { .. }
    )
}
