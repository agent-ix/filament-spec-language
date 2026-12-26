// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts about the nodes of provider-owned checked bodies (FR-400),
//! and the fact types a checked graph carries.
//!
//! A checked body is the provider's `filament_checked::CheckedBody`. The
//! facts the typer and the state-clause checker attach to its nodes, and the
//! per-node integer-lowering flag, are not part of that body. They live in
//! one [`SourceFacts`] accumulator per checking unit, keyed by the body's
//! [`BodyIdentity`] token and written when a body is published.
//!
//! Rules this module keeps:
//! * A key is a token, never a node location, so a body that is cloned or
//!   relocated keeps its facts.
//! * The map is ordered by an address that differs between runs: nothing
//!   iterates it, and no output follows its order.
//! * `lowered_integer` is computed once per body, when the body is published.

mod hyper;
mod plan;
mod probabilistic;
mod protocol;
mod refinement;
mod state_graph;
mod task_set;
mod temporal;
mod timed;
pub use hyper::{HyperClauseFacts, MatchConjunctFacts, RelationFacts};
pub use plan::PlanFacts;
pub(crate) use probabilistic::form_predicates;
pub use probabilistic::{
    claim_predicates, ClaimFacts, ClaimPredicateFacts, ClockPartFacts, ProbabilisticModelFacts,
};
pub use protocol::ProtocolFacts;
pub(crate) use protocol::RequirementSite;
pub(crate) use refinement::StepFacts;
pub use refinement::{
    admit_universes, admitted_population_type, history_row_order_key, is_step_for_step,
    refinement_rows, RefinementFacts, RowFacts,
};
pub use state_graph::StateGraphClaimFacts;
pub use task_set::TaskSetFacts;
pub use temporal::TemporalClauseFacts;
pub use timed::{
    guard_constraints, invariant_bounds, part_constraints, ClockFieldFacts, GuardFacts,
    InvariantFacts, PartFacts, PredicateFacts, ResetFacts, ResetsFacts, SelectionFacts,
    TimedModelFacts, TimedSite, UrgencyFacts,
};

use std::collections::BTreeMap;

use filament_checked::construct;
use filament_checked::node::{AuthoredBound, BodyIdentity, BodyLookupKey, CheckedLiteral, NodeId};
use filament_checked::{CheckedBody, Node, NodeKind};
use filament_exact::{Stop, StorageBox, ValueType};
use filament_semantic_value::location::ExpressionLocation as Location;

use crate::check::exact_ops::Exact;
use crate::check::ir::{EqualityProducerData, EqualityRangeContext};
use crate::value::member::TypeArgumentAlias;

/// The FSL facts of one node, each absent unless the checker set it.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct NodeFacts {
    /// Pre-wire equality facts retained from typing through lowering.
    pub(crate) equality_producer: Option<StorageBox<EqualityProducerData>>,
    /// The authored bound of the population a field-edge `Reaches` walks.
    pub(crate) field_population: Option<Box<AuthoredBound>>,
    /// The peer that supplied a bounded integer type to an equality operand.
    pub(crate) equality_range_context: Option<EqualityRangeContext>,
    /// The alias the source wrote as an aggregate's type argument.
    pub(crate) type_argument: Option<TypeArgumentAlias>,
    /// The type an annotated `let` declares for its binder.
    pub(crate) binder_annotation: Option<StorageBox<ValueType>>,
}

impl NodeFacts {
    fn is_empty(&self) -> bool {
        self.equality_producer.is_none()
            && self.field_population.is_none()
            && self.equality_range_context.is_none()
            && self.type_argument.is_none()
            && self.binder_annotation.is_none()
    }
}

/// The FSL facts of one checked state clause, keyed by its [`StateClauseKey`]
/// (FR-104-AC-6: equal clauses share an identity, never an
/// occurrence).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct StateClauseFacts {
    /// The spans of the declaration's parts.
    pub(crate) spans: fsl_forms::DeclarationSpans,
    /// Whether the postcondition stays its presence-read expression and has
    /// no package clause node (CW-05).
    pub(crate) presence_only: bool,
}

/// The key of a checked state clause: its node identity and claim occurrence.
pub(crate) type StateClauseKey = (filament_exact::NodeKey, filament_exact::Origin);

/// The key of a kept operation clause: its operation, whether it is a
/// `requires`, and its position among the operation's clauses of that kind.
pub(crate) type OperationClauseKey = (filament_checked::key::DeclarationKey, bool, usize);

/// The FSL facts of one kept operation clause.
#[derive(Debug, PartialEq)]
pub(crate) struct OperationClauseFacts {
    /// The source unit identity retained by intake.
    pub(crate) artifact: Option<String>,
    /// Original authored line/column, with no asserted artifact bytes.
    pub(crate) span: Option<fsl_foundation::SourceCoordinates>,
    /// Original clause-text authority and unit, never original-artifact bytes.
    pub(crate) source: Option<fsl_foundation::source::provenance::RawSourceRef>,
    /// Original parser spans in the shared clause wrapper.
    pub(crate) spans: Option<fsl_forms::ExpressionSpans>,
    /// Exact decoded clause text used by the parser.
    pub(crate) text: std::sync::Arc<str>,
    /// Checked operation and source slot names needed by the shared lowerer.
    pub(crate) operation: filament_checked::model::operation::ClauseOperation,
    pub(crate) slot_names: Vec<String>,
    pub(crate) population_types: Vec<filament_exact::EffectiveId>,
    pub(crate) formed_units: filament_semantic_value::quantity::UnitTable,
}

/// What the accumulator holds for one published body. The entry keeps a
/// clone of the body's token so its key stays valid, and a hit is confirmed
/// with `ptr_eq`.
#[derive(Clone, Debug)]
struct BodyEntry {
    identity: BodyIdentity,
    facts: BTreeMap<usize, NodeFacts>,
    lowered_integer: Vec<bool>,
}

/// The per-unit accumulator of node facts, keyed by body identity.
#[derive(Clone, Debug, Default)]
pub(crate) struct SourceFacts {
    bodies: BTreeMap<BodyLookupKey, BodyEntry>,
}

impl SourceFacts {
    fn entry(&self, body: &CheckedBody) -> Option<&BodyEntry> {
        let entry = self.bodies.get(&body.identity().lookup_key())?;
        entry.identity.ptr_eq(body.identity()).then_some(entry)
    }

    /// The facts the checker set on node `id` of `body`, when it set any.
    pub(crate) fn node_facts(&self, body: &CheckedBody, id: NodeId) -> Option<&NodeFacts> {
        self.entry(body)?.facts.get(&id.index())
    }

    /// Whether node `id` of `body` lowers at type `Integer` (FR-093). Read
    /// from the table computed when the body was published; `false` for a
    /// body this accumulator never published.
    pub(crate) fn lowered_integer(&self, body: &CheckedBody, id: NodeId) -> bool {
        self.entry(body)
            .and_then(|entry| entry.lowered_integer.get(id.index()))
            .copied()
            .unwrap_or(false)
    }

    /// Set the facts of node `id` of `body`, replacing what it had.
    pub(crate) fn set_node_facts(&mut self, body: &CheckedBody, id: NodeId, facts: NodeFacts) {
        let Some(entry) = self.bodies.get_mut(&body.identity().lookup_key()) else {
            return;
        };
        if !entry.identity.ptr_eq(body.identity()) {
            return;
        }
        if facts.is_empty() {
            entry.facts.remove(&id.index());
        } else {
            entry.facts.insert(id.index(), facts);
        }
    }

    /// Publish `nodes` as a body owned by `identity`, writing `facts` and the
    /// body's lowering table. Reusing the identity of an earlier body is how
    /// a rebuild (population linking, relocation) keeps that body's facts.
    fn publish(
        &mut self,
        identity: BodyIdentity,
        nodes: Vec<Node>,
        facts: BTreeMap<usize, NodeFacts>,
    ) -> Option<CheckedBody> {
        let body = construct::checked_body(identity.clone(), nodes)?;
        let lowered_integer = lowered_integer_types(&body);
        self.bodies.insert(
            identity.lookup_key(),
            BodyEntry {
                identity,
                facts,
                lowered_integer,
            },
        );
        Some(body)
    }

    /// Rebuild `body` from `nodes` under the same identity, keeping its node
    /// facts and recomputing its lowering table. `None` for no nodes.
    pub(crate) fn rebuild(&mut self, body: &CheckedBody, nodes: Vec<Node>) -> Option<CheckedBody> {
        let facts = self
            .entry(body)
            .map(|entry| entry.facts.clone())
            .unwrap_or_default();
        self.publish(body.identity().clone(), nodes, facts)
    }
}

/// One typed node while its body is still being built: what it computes, its
/// checked type and location, and the FSL facts typing attached. Publishing
/// the body splits the facts into the accumulator and hands the rest to the
/// provider as a checked node.
///
/// Only `check` builds or edits a draft, and a draft is never public.
#[derive(Debug)]
pub(in crate::check) struct NodeDraft {
    pub(in crate::check) kind: NodeKind<NodeId>,
    pub(in crate::check) value_type: ValueType,
    pub(in crate::check) location: Location,
    pub(in crate::check) equality_producer: Option<StorageBox<EqualityProducerData>>,
    pub(in crate::check) field_population: Option<Box<AuthoredBound>>,
    pub(in crate::check) equality_range_context: Option<EqualityRangeContext>,
    pub(in crate::check) type_argument: Option<TypeArgumentAlias>,
    pub(in crate::check) binder_annotation: Option<StorageBox<ValueType>>,
}

impl NodeDraft {
    pub(in crate::check) fn with_binder_annotation(
        mut self,
        annotation: Option<StorageBox<ValueType>>,
    ) -> Self {
        self.binder_annotation = annotation;
        self
    }

    /// A copy of this draft: its operation and type copied under `exact`,
    /// its facts shared or cloned.
    pub(in crate::check) fn checked_copy(&self, exact: Exact<'_>) -> Result<Self, Stop> {
        Ok(Self {
            kind: copy_kind(&self.kind, exact)?,
            value_type: self
                .value_type
                .checked_copy(exact.bounds(), exact.storage())?,
            location: self.location.clone(),
            equality_producer: self.equality_producer.clone(),
            field_population: self.field_population.clone(),
            equality_range_context: self.equality_range_context.clone(),
            type_argument: self.type_argument.clone(),
            binder_annotation: self.binder_annotation.clone(),
        })
    }

    pub(in crate::check) fn with_type_argument(mut self, alias: Option<TypeArgumentAlias>) -> Self {
        self.type_argument = alias;
        self
    }

    fn into_parts(self) -> (Node, NodeFacts) {
        (
            construct::node(self.kind, self.value_type, self.location),
            NodeFacts {
                equality_producer: self.equality_producer,
                field_population: self.field_population,
                equality_range_context: self.equality_range_context,
                type_argument: self.type_argument,
                binder_annotation: self.binder_annotation,
            },
        )
    }
}

/// The nodes one typing pass builds, each pushed once a node naming it as an
/// operand is built, so each is stored after its operands. Publishing mints
/// the body's identity and writes the facts to the unit's accumulator.
#[derive(Debug, Default)]
pub(in crate::check) struct BodyBuilder {
    nodes: Vec<NodeDraft>,
}

impl BodyBuilder {
    /// Store `node` after every node pushed so far, and return its id.
    pub(in crate::check) fn push(&mut self, node: NodeDraft) -> NodeId {
        self.nodes.push(node);
        construct::node_id(self.nodes.len() - 1)
    }

    /// The pushed node `id` names, when it names one.
    pub(in crate::check) fn get(&self, id: NodeId) -> Option<&NodeDraft> {
        self.nodes.get(id.index())
    }

    /// The body whose root is the node last pushed.
    ///
    /// # Panics
    /// When nothing was pushed: a body holds its root.
    pub(in crate::check) fn finish_pushed(self, facts: &SourceFactsCell) -> CheckedBody {
        let mut nodes = Vec::with_capacity(self.nodes.len());
        let mut node_facts = BTreeMap::new();
        for (index, draft) in self.nodes.into_iter().enumerate() {
            let (node, facts) = draft.into_parts();
            nodes.push(node);
            if !facts.is_empty() {
                node_facts.insert(index, facts);
            }
        }
        facts
            .with(|accumulator| accumulator.publish(construct::body_identity(), nodes, node_facts))
            .expect("a body holds its root node")
    }

    /// The body whose root is `root`, stored after every pushed node.
    pub(in crate::check) fn finish(
        mut self,
        root: NodeDraft,
        facts: &SourceFactsCell,
    ) -> CheckedBody {
        self.nodes.push(root);
        self.finish_pushed(facts)
    }
}

/// The per-unit accumulator behind a shared reference, so every typing pass
/// and the lowering of one unit read and write the same facts.
/// A clone of a scope shares its unit's accumulator.
///
/// This is the one channel the checking stages share besides their typed
/// outputs. Every body published in any stage writes to it, and a read is
/// keyed by a [`CheckedBody`] the reader holds, which only publishing
/// builds, so no read can precede its write.
#[derive(Clone, Debug, Default)]
pub struct SourceFactsCell(std::sync::Arc<std::sync::Mutex<SourceFacts>>);

impl SourceFactsCell {
    fn with<R>(&self, read: impl FnOnce(&mut SourceFacts) -> R) -> R {
        let mut guard = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        read(&mut guard)
    }

    /// The facts the checker set on `node`, when it set any.
    pub(crate) fn node_facts(&self, node: filament_checked::CheckedNode<'_>) -> Option<NodeFacts> {
        self.with(|facts| facts.node_facts(node.body(), node.id()).cloned())
    }

    /// The pre-wire equality facts typing selected for `node`, if any.
    pub(crate) fn equality_producer(
        &self,
        node: filament_checked::CheckedNode<'_>,
    ) -> Option<StorageBox<EqualityProducerData>> {
        self.node_facts(node)?.equality_producer
    }

    /// The authored bound a field-edge `Reaches` is linked to (FR-380).
    pub(crate) fn field_population(
        &self,
        node: filament_checked::CheckedNode<'_>,
    ) -> Option<AuthoredBound> {
        self.node_facts(node)?.field_population.map(|bound| *bound)
    }

    /// The peer that supplied a bounded integer type to an equality operand.
    pub(crate) fn equality_range_context(
        &self,
        node: filament_checked::CheckedNode<'_>,
    ) -> Option<EqualityRangeContext> {
        self.node_facts(node)?.equality_range_context
    }

    /// The alias the source wrote as an aggregate's type argument.
    pub fn type_argument(
        &self,
        node: filament_checked::CheckedNode<'_>,
    ) -> Option<TypeArgumentAlias> {
        self.node_facts(node)?.type_argument
    }

    /// The type an annotated `let` declares for its binder.
    pub(crate) fn binder_annotation(
        &self,
        node: filament_checked::CheckedNode<'_>,
    ) -> Option<StorageBox<ValueType>> {
        self.node_facts(node)?.binder_annotation
    }

    /// FR-495's lowered integer type of `node`: `Integer` for division-bound
    /// locals and the hull of a control node's yielded leaves, else its
    /// checked type.
    pub(crate) fn lowered_value_type<'a>(
        &self,
        node: filament_checked::CheckedNode<'a>,
    ) -> &'a ValueType {
        static INTEGER: ValueType = ValueType::Integer;
        if self.with(|facts| facts.lowered_integer(node.body(), node.id())) {
            &INTEGER
        } else {
            node.value_type()
        }
    }

    /// Link the reachability nodes of `body` to the authored bounds of the
    /// populations they walk (FR-380). A node that is no such reachability is
    /// left as it is.
    pub(in crate::check) fn link_populations(
        &self,
        body: &CheckedBody,
        linked: impl IntoIterator<Item = (NodeId, AuthoredBound)>,
        exact: Exact<'_>,
    ) -> Result<CheckedBody, Stop> {
        let mut kinds: Vec<Option<NodeKind<NodeId>>> =
            std::iter::repeat_with(|| None).take(body.len()).collect();
        let mut populated = Vec::new();
        for (id, bound) in linked {
            let Some(slot) = kinds.get_mut(id.index()) else {
                continue;
            };
            match body.node(id).kind() {
                NodeKind::ReachesEnd { .. } => {
                    let mut kind = copy_kind(body.node(id).kind(), exact)?;
                    if let NodeKind::ReachesEnd { population, .. } = &mut kind {
                        *population = Some(bound);
                    }
                    *slot = Some(kind);
                }
                NodeKind::Reaches { .. } => populated.push((id, bound)),
                _ => {}
            }
        }
        let rebuilt = self.rebuild_with(
            body,
            |index| kinds.get_mut(index).and_then(Option::take),
            Location::clone,
            exact,
        )?;
        for (id, bound) in populated {
            self.with(|facts| {
                let mut current = facts.node_facts(&rebuilt, id).cloned().unwrap_or_default();
                current.field_population = Some(Box::new(bound));
                facts.set_node_facts(&rebuilt, id, current);
            });
        }
        Ok(rebuilt)
    }

    /// Replace the location of every node of `body` for which `relocate`
    /// returns a new one. The result shares the body's identity, so its facts
    /// stay.
    pub(in crate::check) fn relocate(
        &self,
        body: &CheckedBody,
        relocate: impl Fn(&Location) -> Option<Location>,
        exact: Exact<'_>,
    ) -> Result<CheckedBody, Stop> {
        self.rebuild_with(
            body,
            |_| None,
            |location| relocate(location).unwrap_or_else(|| location.clone()),
            exact,
        )
    }

    /// Cut `body` back to the node `root` and the nodes stored before it,
    /// making `root` the root: a test's hand-built body, without the context
    /// around `root` that discharged its obligations. Never shipped.
    #[cfg(any(test, feature = "test-support"))]
    pub(in crate::check) fn cut_back_to(
        &self,
        body: &CheckedBody,
        root: NodeId,
        exact: Exact<'_>,
    ) -> Result<CheckedBody, Stop> {
        let mut nodes = Vec::with_capacity(root.index() + 1);
        for index in 0..=root.index() {
            let node = body.node(construct::node_id(index));
            nodes.push(construct::node(
                copy_kind(node.kind(), exact)?,
                node.value_type()
                    .checked_copy(exact.bounds(), exact.storage())?,
                node.location().clone(),
            ));
        }
        Ok(self
            .with(|facts| facts.rebuild(body, nodes))
            .expect("a body holds its root node"))
    }

    /// `body` rebuilt under its identity: each node's operation is `edit`'s
    /// replacement or a copy, its type a copy, and its location `locate`'s.
    fn rebuild_with(
        &self,
        body: &CheckedBody,
        mut edit: impl FnMut(usize) -> Option<NodeKind<NodeId>>,
        locate: impl Fn(&Location) -> Location,
        exact: Exact<'_>,
    ) -> Result<CheckedBody, Stop> {
        let mut nodes = Vec::with_capacity(body.len());
        for index in 0..body.len() {
            let node = body.node(construct::node_id(index));
            let kind = match edit(index) {
                Some(kind) => kind,
                None => copy_kind(node.kind(), exact)?,
            };
            nodes.push(construct::node(
                kind,
                node.value_type()
                    .checked_copy(exact.bounds(), exact.storage())?,
                locate(node.location()),
            ));
        }
        // `None` is for no nodes only, and `body` has at least its root.
        Ok(self
            .with(|facts| facts.rebuild(body, nodes))
            .expect("a body holds its root node"))
    }
}

/// A bounded copy of `body` under its own identity, so the facts kept for
/// the body stay its copy's.
pub(crate) fn copy_body(body: &CheckedBody, exact: Exact<'_>) -> Result<CheckedBody, Stop> {
    let mut nodes = Vec::with_capacity(body.len());
    for index in 0..body.len() {
        let node = body.node(construct::node_id(index));
        nodes.push(construct::node(
            copy_kind(node.kind(), exact)?,
            node.value_type()
                .checked_copy(exact.bounds(), exact.storage())?,
            node.location().clone(),
        ));
    }
    // `None` is for no nodes only, and `body` has at least its root.
    Ok(
        construct::checked_body(body.identity().clone(), nodes)
            .expect("a body holds its root node"),
    )
}

/// A copy of a checked node's operation.
fn copy_kind(kind: &NodeKind<NodeId>, exact: Exact<'_>) -> Result<NodeKind<NodeId>, Stop> {
    Ok(match kind {
        NodeKind::Literal(CheckedLiteral(value)) => NodeKind::Literal(CheckedLiteral(
            value.checked_copy(exact.bounds(), exact.storage())?,
        )),
        other => other.map_ref(
            |child| *child,
            |_| unreachable!("only a literal operation holds a literal"),
            exact.bounds(),
            exact.storage(),
        )?,
    })
}

/// Compute integer lowering types once per body. Local reads may precede the
/// stored root of their bound value, so follow those dependencies with an
/// explicit stack rather than relying on arena order or host recursion.
fn lowered_integer_types(body: &CheckedBody) -> Vec<bool> {
    let len = body.len();
    let node = |index: usize| body.node(construct::node_id(index));
    let bindings: std::collections::HashMap<_, _> = (0..len)
        .filter_map(|index| match node(index).kind() {
            NodeKind::Let { slot, value, .. } => Some((*slot, *value)),
            _ => None,
        })
        .collect();
    let dependencies = |index: usize| -> Vec<NodeId> {
        let node = node(index);
        if !matches!(node.value_type(), ValueType::Int(_) | ValueType::Integer) {
            return Vec::new();
        }
        match node.kind() {
            NodeKind::Local(slot) => bindings.get(slot).copied().into_iter().collect(),
            NodeKind::If {
                then, otherwise, ..
            } => vec![*then, *otherwise],
            NodeKind::Let { body, .. } => vec![*body],
            NodeKind::Case { arms, .. } => arms.iter().map(|arm| arm.body).collect(),
            _ => Vec::new(),
        }
    };
    let mut found = vec![None; len];
    for start in 0..len {
        let mut pending = vec![(start, false)];
        while let Some((index, exit)) = pending.pop() {
            if found[index].is_some() {
                continue;
            }
            let children = dependencies(index);
            if exit {
                let node = node(index);
                found[index] = Some(
                    matches!(node.value_type(), ValueType::Integer)
                        || matches!(node.kind(), NodeKind::IntegerDivision { .. })
                        || children.iter().any(|id| found[id.index()] == Some(true)),
                );
            } else {
                pending.push((index, true));
                pending.extend(children.into_iter().map(|id| (id.index(), false)));
            }
        }
    }
    found
        .into_iter()
        .map(|value| value.unwrap_or(false))
        .collect()
}

#[cfg(test)]
mod tests {
    use filament_exact::Value;
    use filament_semantic_value::location::ExpressionOwner;
    use ix_trace_rs::trace;

    use super::*;

    fn root() -> Location {
        Location::root(ExpressionOwner::Expression)
    }

    fn draft(kind: NodeKind<NodeId>, value_type: ValueType) -> NodeDraft {
        NodeDraft {
            kind,
            value_type,
            location: root(),
            equality_producer: None,
            field_population: None,
            equality_range_context: None,
            type_argument: None,
            binder_annotation: None,
        }
    }

    fn literal(value_type: ValueType) -> NodeDraft {
        draft(
            NodeKind::Literal(CheckedLiteral(Value::Boolean(true))),
            value_type,
        )
    }

    fn annotation(exact: Exact<'_>) -> StorageBox<ValueType> {
        exact
            .retain(ValueType::Integer)
            .expect("within the fixture limits")
    }

    fn two_node_body(cell: &SourceFactsCell, exact: Exact<'_>) -> (CheckedBody, NodeId) {
        let mut builder = BodyBuilder::default();
        let first = builder.push(literal(ValueType::Boolean));
        let body = builder.finish(
            literal(ValueType::Boolean).with_binder_annotation(Some(annotation(exact))),
            cell,
        );
        (body, first)
    }

    fn annotated(facts: Option<NodeFacts>) -> bool {
        facts
            .and_then(|facts| facts.binder_annotation)
            .is_some_and(|annotation| *annotation == ValueType::Integer)
    }

    /// The accumulator finds a node's facts through a relocation under the
    /// same identity, and answers nothing for a body it did not publish.
    #[trace("FR-400-AC-58")]
    #[test]
    fn facts_follow_the_body_identity_through_relocation() {
        let exec = crate::check::stage_exec::StageExec::roomy();
        let exact = Exact::new(exec.bounds(), exec.storage());
        let cell = SourceFactsCell::default();
        let (body, first) = two_node_body(&cell, exact);
        let last = construct::node_id(1);

        assert!(cell.node_facts(body.node(first)).is_none());
        assert!(annotated(cell.node_facts(body.node(last))));

        let relocated = cell
            .relocate(
                &body,
                |_| {
                    Some(Location::root(ExpressionOwner::Measure {
                        function: "f".to_owned(),
                        index: 0,
                    }))
                },
                exact,
            )
            .expect("within the fixture limits");
        assert!(relocated.identity().ptr_eq(body.identity()));
        assert!(annotated(cell.node_facts(relocated.node(last))));
        assert_ne!(relocated.node(last).location(), body.node(last).location());

        let other = SourceFactsCell::default();
        let (stranger, _) = two_node_body(&other, exact);
        assert!(cell.node_facts(stranger.node(last)).is_none());
    }

    /// An integer-typed `let` whose bound value is `Integer` lowers at
    /// `Integer`, and the table is read, not recomputed, per node.
    #[trace("FR-400-AC-58")]
    #[test]
    fn the_lowering_table_is_written_once_when_the_body_is_published() {
        let cell = SourceFactsCell::default();
        let mut builder = BodyBuilder::default();
        let wide = builder.push(literal(ValueType::Integer));
        let narrow = builder.push(literal(ValueType::Boolean));
        let body = builder.finish(
            draft(
                NodeKind::Let {
                    slot: 0,
                    name: "x".to_owned(),
                    value: wide,
                    body: wide,
                },
                ValueType::Integer,
            ),
            &cell,
        );
        let lowered = |id| cell.lowered_value_type(body.node(id));
        assert_eq!(lowered(wide), &ValueType::Integer);
        assert_eq!(lowered(narrow), &ValueType::Boolean);
        assert_eq!(lowered(construct::node_id(2)), &ValueType::Integer);
    }
}
