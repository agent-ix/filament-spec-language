// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-105 "Boolean model-field transitions": the derived
//! `state`/`transition` node (FSpec FR-341 "State transition body") of an
//! operation and a Boolean model field, and the derived `state_clause` nodes
//! that bind several authored preconditions or postconditions by conjunction.
//!
//! A transition is not a source construct. Every authored clause keeps its
//! own node and occurrences; this pass reads the lowered clauses and adds
//! nodes only, for exactly the (operation, field) pairs FR-105 names as
//! eligible. An ineligible pair gets nothing and is not refused.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;

use filament_exact::{EffectiveId, Identifier, NodeKey, ValueType};
use fsl_foundation::walk::{fold, Entered, Flow, Fold, Kids};

use super::state::OperationBinding;
use super::NodeRef;
use super::SemanticGraph;
use super::{fault, refuse, LoweredClause, Lowering};
use crate::check::family::OccurrenceRole;
use crate::check::node_key::{
    BindingValue, BodyTerm, GroupTerm, LawRole, LeafTerm, MemberTerm, NodeTag, Operation,
};
use crate::check::refusal::{CheckCause, KeyFault, SemanticCheckRefusal};
use crate::model::domain_package::{DomainPackageRecord, NativeValueType, ValueTypeRef};
use crate::value::member::Member;
use filament_checked::key::DeclarationKey;
use filament_checked::model::operation::OperationDeclaration;
use filament_checked::model::semantic_graph::Operator;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::temporal::StateClauseKind;

/// One lowered `pre` or `post` clause, as the transition pass reads it.
pub(crate) struct TransitionClause<'a> {
    /// `Precondition` or `Postcondition`; any other kind is never passed.
    pub(crate) kind: StateClauseKind,
    /// The authored clause name: the conjunction order (FR-105 "`post`").
    pub(crate) name: &'a str,
    /// The byte offset of the declaration: source order.
    pub(crate) source_order: usize,
    /// The clause's root location, where its `claim` occurrence is recorded.
    pub(crate) location: &'a Location,
    /// The context type `T` of `on M::T`.
    pub(crate) context: EffectiveId,
    /// The type declaring the operation the clause names.
    pub(crate) declaring: EffectiveId,
    /// The operation the clause names.
    pub(crate) operation: &'a OperationDeclaration,
    /// Whether the clause carries an accepted execution point.
    pub(crate) has_execution_point: bool,
    /// The clause's lowered keys.
    pub(crate) lowered: &'a LoweredClause,
}

/// The distinct nodes of one clause set, each with the declarations that
/// check to it (FR-105: counted by node id, not by declaration).
struct ClauseSet<'a> {
    /// Ascending by (least clause name, node).
    nodes: Vec<(NodeRef, Vec<&'a TransitionClause<'a>>)>,
}

impl<'a> ClauseSet<'a> {
    fn new<'c>(clauses: impl IntoIterator<Item = &'c &'a TransitionClause<'a>>) -> Self
    where
        'a: 'c,
    {
        let mut by_node: BTreeMap<NodeRef, Vec<&'a TransitionClause<'a>>> = BTreeMap::new();
        for clause in clauses {
            by_node
                .entry(clause.lowered.key.clone())
                .or_default()
                .push(clause);
        }
        let mut nodes: Vec<_> = by_node.into_iter().collect();
        nodes.sort_by(|(left_key, left), (right_key, right)| {
            let least = |clauses: &[&TransitionClause<'_>]| {
                clauses
                    .iter()
                    .map(|clause| clause.name)
                    .min()
                    .map(str::to_owned)
            };
            least(left)
                .cmp(&least(right))
                .then_with(|| left_key.cmp(right_key))
        });
        Self { nodes }
    }

    fn keys(&self) -> Vec<NodeRef> {
        self.nodes.iter().map(|(key, _)| key.clone()).collect()
    }

    /// Every contributing declaration, in source order.
    fn declarations(&self) -> Vec<&'a TransitionClause<'a>> {
        let mut all: Vec<_> = self
            .nodes
            .iter()
            .flat_map(|(_, clauses)| clauses.iter().copied())
            .collect();
        all.sort_by_key(|clause| clause.source_order);
        all
    }
}

/// The derived nodes built so far. Derived nodes are content-keyed: two
/// subjects with the same clause set share one node, and its occurrences are
/// recorded once.
#[derive(Default)]
struct Built {
    /// Each derived `state_clause`, by its kind and contributing nodes.
    clauses: BTreeMap<(StateClauseKind, Vec<NodeRef>), NodeKey>,
    /// Each `and` of two conditions.
    conjunctions: BTreeMap<(NodeKey, NodeKey), NodeKey>,
}

/// What `field_transition` reads of one operation.
struct OperationClauses<'a, 'c> {
    object: NodeKey,
    binding: &'a OperationBinding,
    operation: &'a OperationDeclaration,
    posts: &'a [&'a &'c TransitionClause<'c>],
    pres: &'a [&'a &'c TransitionClause<'c>],
}

impl Lowering<'_> {
    /// Emit the `state`/`transition` node of every eligible (operation,
    /// Boolean model field) pair of `clauses`, and the derived `state_clause`
    /// nodes each needs (FR-105 "Boolean model-field transitions").
    pub(crate) fn state_transitions(
        &mut self,
        clauses: &[TransitionClause<'_>],
    ) -> Result<(), SemanticCheckRefusal> {
        // The lock must select the protocol profile (FSpec FR-341 `laws`).
        if self.protocol_profile.is_none() {
            return Ok(());
        }
        let mut operations: BTreeMap<(EffectiveId, &str), Vec<&TransitionClause<'_>>> =
            BTreeMap::new();
        for clause in clauses {
            operations
                .entry((clause.declaring.clone(), clause.operation.name()))
                .or_default()
                .push(clause);
        }
        let mut built = Built::default();
        for (_, group) in operations {
            self.operation_transitions(&group, &mut built)?;
        }
        Ok(())
    }

    fn operation_transitions<'c>(
        &mut self,
        group: &[&'c TransitionClause<'c>],
        built: &mut Built,
    ) -> Result<(), SemanticCheckRefusal> {
        let Some(first) = group.first() else {
            return Ok(());
        };
        let declaring = first.declaring.clone();
        let operation = first.operation;
        // No clause of the operation carries an execution point, and none
        // names the operation through a proper subtype of its declaring type.
        if group
            .iter()
            .any(|clause| clause.has_execution_point || clause.context != declaring)
        {
            return Ok(());
        }
        // FSpec FR-341 `inputs`: every parameter is Boolean.
        if operation
            .parameters()
            .iter()
            .any(|(_, value_type)| *value_type != ValueType::Boolean)
        {
            return Ok(());
        }
        let posts: Vec<&&TransitionClause<'_>> = group
            .iter()
            .filter(|clause| clause.kind == StateClauseKind::Postcondition)
            .collect();
        let pres: Vec<&&TransitionClause<'_>> = group
            .iter()
            .filter(|clause| clause.kind == StateClauseKind::Precondition)
            .collect();
        if posts.is_empty() {
            return Ok(());
        }
        let Some(binding) = first.lowered.binding.as_ref() else {
            return Ok(());
        };
        let location = first.location;
        let object = self.object_node(declaring, location)?;

        let effect = operation.effect();
        let mut modifies: Vec<&DeclarationKey> = effect
            .modifies
            .iter()
            .chain(&effect.receiver_modifies)
            .collect();
        modifies.sort();
        modifies.dedup();
        let mut fields: BTreeMap<String, ()> = BTreeMap::new();
        for entry in modifies {
            if !self.boolean_required_field(entry, location)? {
                continue;
            }
            let (owner, name) = self.frame_field(entry, location)?;
            // The subject projects the field of the anchor's context itself.
            if owner == object {
                fields.insert(name, ());
            }
        }
        for name in fields.into_keys() {
            let clauses = OperationClauses {
                object: object.clone(),
                binding,
                operation,
                posts: &posts,
                pres: &pres,
            };
            self.field_transition(&name, &clauses, built)?;
        }
        Ok(())
    }

    /// Whether `entry` names a required, single-valued `Boolean` field.
    fn boolean_required_field(
        &self,
        entry: &DeclarationKey,
        location: &Location,
    ) -> Result<bool, SemanticCheckRefusal> {
        let (_, model) = self.model_owner(entry, location)?;
        Ok(matches!(
            model.record(entry),
            Some(DomainPackageRecord::FieldMember(field))
                if matches!(field.value_type, ValueTypeRef::Native(NativeValueType::Boolean))
                    && field.presence == filament_exact::Presence::Required
                    && field.multiplicity.lower == 1
                    && field.multiplicity.upper == Some(1)
        ))
    }

    fn field_transition(
        &mut self,
        field: &str,
        clauses: &OperationClauses<'_, '_>,
        built: &mut Built,
    ) -> Result<(), SemanticCheckRefusal> {
        let OperationClauses {
            object,
            binding,
            operation,
            posts,
            pres,
        } = clauses;
        // Q: the postconditions whose condition holds the subject node.
        let mut subject = None;
        let mut constraining = Vec::new();
        for clause in *posts {
            let Some(self_parameter) = clause.lowered.parameters.first() else {
                continue;
            };
            let mut visited = BTreeSet::new();
            if let Some(found) = self.subject_read(
                clause
                    .lowered
                    .condition
                    .admitted()
                    .cloned()
                    .ok_or_else(|| fault(clause.location, KeyFault::UnresolvedDraft))?,
                self_parameter.clone(),
                object.clone(),
                field,
                &mut visited,
            ) {
                subject.get_or_insert(found);
                constraining.push(*clause);
            }
        }
        let Some(subject) = subject else {
            return Ok(());
        };
        let post_set = ClauseSet::new(constraining.iter().copied());
        let pre_set = ClauseSet::new(pres.iter().copied());
        let location = post_set
            .declarations()
            .first()
            .map(|clause| clause.location)
            .ok_or_else(|| {
                fault(
                    posts[0].location,
                    KeyFault::StageFault(filament_semantic_value::catalog::InternalFault::new(
                        "S4",
                        "transition-has-a-postcondition",
                    )),
                )
            })?;
        let boolean = self.type_node(&ValueType::Boolean, location)?;

        let post = self.clause_for_set(
            &post_set,
            StateClauseKind::Postcondition,
            binding,
            boolean.clone(),
            location,
            built,
        )?;
        let pre = if pre_set.nodes.is_empty() {
            Vec::new()
        } else {
            vec![self.clause_for_set(
                &pre_set,
                StateClauseKind::Precondition,
                binding,
                boolean.clone(),
                location,
                built,
            )?]
        };
        // The operation's parameters, in declared order: the last entries of
        // every clause's parameter aggregate.
        let parameters = &posts[0].lowered.parameters;
        let inputs: Vec<NodeKey> = parameters
            .iter()
            .skip(
                parameters
                    .len()
                    .saturating_sub(operation.parameters().len()),
            )
            .cloned()
            .collect();

        let law = self.law(LawRole::ProtocolProfile, location)?;
        let operator = Identifier::new("transition".to_owned()).map_err(|_| {
            refuse(
                location,
                CheckCause::NodePreimage(
                    crate::check::node_key::NodeKeyRefusal::EmptyQualifiedName,
                ),
            )
        })?;
        let key = self.insert(
            location,
            NodeTag::State,
            "transition",
            Some(boolean.clone()),
            None,
            BodyTerm::application(
                Operator::StateTransition,
                Operation {
                    laws: vec![law],
                    member: Some(Member::ProfileOperator { operator }),
                    ..Operation::plain("filament.op.state.transition")
                },
                boolean,
                vec![
                    MemberTerm::bound("anchor", LeafTerm::reference(binding.anchor.clone())),
                    MemberTerm::bound("subject", LeafTerm::reference(subject)),
                    MemberTerm::binding(
                        "inputs",
                        BindingValue::Group(GroupTerm::references(inputs)),
                    ),
                    MemberTerm::binding("pre", BindingValue::Group(GroupTerm::references(pre))),
                    MemberTerm::bound("post", LeafTerm::reference(post)),
                ],
            ),
        )?;
        for clause in post_set.declarations() {
            self.record(key.clone(), OccurrenceRole::Claim, clause.location.clone());
        }
        Ok(())
    }

    /// The node `set` is bound to: its one clause node, or a derived
    /// `state_clause` whose condition is the left fold of
    /// `filament.op.boolean.and` over the clauses' conditions in ascending
    /// clause-name order.
    fn clause_for_set(
        &mut self,
        set: &ClauseSet<'_>,
        kind: StateClauseKind,
        binding: &OperationBinding,
        boolean: NodeKey,
        location: &Location,
        built: &mut Built,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let keys = set.keys();
        if let [only] = keys.as_slice() {
            return only
                .admitted()
                .cloned()
                .ok_or_else(|| fault(location, KeyFault::UnresolvedDraft));
        }
        if let Some(existing) = built.clauses.get(&(kind, keys.clone())) {
            return Ok(existing.clone());
        }
        let mut members = set.nodes.iter();
        let Some((_, first)) = members.next() else {
            return Err(fault(
                location,
                KeyFault::StageFault(filament_semantic_value::catalog::InternalFault::new(
                    "S4",
                    "derived-clause-set-is-not-empty",
                )),
            ));
        };
        let lead = first[0];
        let mut condition = lead
            .lowered
            .condition
            .admitted()
            .cloned()
            .ok_or_else(|| fault(lead.location, KeyFault::UnresolvedDraft))?;
        for (_, clauses) in members {
            let next = clauses[0];
            let right = next
                .lowered
                .condition
                .admitted()
                .cloned()
                .ok_or_else(|| fault(next.location, KeyFault::UnresolvedDraft))?;
            condition = match built.conjunctions.get(&(condition.clone(), right.clone())) {
                Some(existing) => existing.clone(),
                None => {
                    let leaf = self.typed_application(
                        next.location,
                        boolean.clone(),
                        Operator::Binary,
                        Operation::plain("filament.op.boolean.and"),
                        vec![
                            MemberTerm::reference(condition.clone()),
                            MemberTerm::reference(right.clone()),
                        ],
                    )?;
                    let LeafTerm::Reference { target } = leaf else {
                        return Err(fault(
                            next.location,
                            KeyFault::StageFault(
                                filament_semantic_value::catalog::InternalFault::new(
                                    "S4",
                                    "conjunction-is-a-node",
                                ),
                            ),
                        ));
                    };
                    let target = target
                        .admitted()
                        .cloned()
                        .ok_or_else(|| fault(next.location, KeyFault::UnresolvedDraft))?;
                    built
                        .conjunctions
                        .insert((condition, right), target.clone());
                    target
                }
            };
        }
        let location = lead.location;
        let key = self.insert(
            location,
            NodeTag::State,
            "state_clause",
            Some(boolean.clone()),
            None,
            BodyTerm::application(
                Operator::StateClause,
                Operation {
                    member: Some(Member::StateClause {
                        clause: kind,
                        execution_point: None,
                    }),
                    ..Operation::plain("filament.op.state.clause")
                },
                boolean,
                vec![
                    MemberTerm::Group(GroupTerm::references(
                        lead.lowered.parameters.iter().cloned(),
                    )),
                    MemberTerm::reference(binding.anchor.clone()),
                    MemberTerm::Leaf(LeafTerm::reference(condition)),
                ],
            ),
        )?;
        for clause in set.declarations() {
            self.record(key.clone(), OccurrenceRole::Claim, clause.location.clone());
        }
        built.clauses.insert((kind, keys), key.clone());
        Ok(key)
    }

    // The only string compare is the field's name against the member's wire
    // spelling; the operator and operation are matched by their typed enum.
    #[ix_trace_rs::string_edge]
    /// The subject node `deref(self).field` when the expression rooted at
    /// `node` holds it outside every `filament.op.state.pre` application.
    fn subject_read(
        &self,
        node: NodeKey,
        self_parameter: NodeKey,
        object: NodeKey,
        field: &str,
        visited: &mut BTreeSet<NodeKey>,
    ) -> Option<NodeKey> {
        let Ok(found) = fold(
            &mut SubjectRead {
                graph: &self.graph,
                self_parameter: &self_parameter,
                object: &object,
                field,
                visited,
            },
            node,
        );
        found
    }
}

/// The walk of [`Lowering::subject_read`] on the heap stack of [`fold`]: the
/// references of a node's arguments are entered in argument order, each
/// first marked in `visited`, and the first node that holds the subject
/// ends the walk.
struct SubjectRead<'a> {
    graph: &'a SemanticGraph,
    self_parameter: &'a NodeKey,
    object: &'a NodeKey,
    field: &'a str,
    visited: &'a mut BTreeSet<NodeKey>,
}

impl SubjectRead<'_> {
    /// Whether `argument` is the reference to `filament.op.model.deref` of
    /// the `self` parameter node.
    fn is_deref_of(&self, argument: Option<&MemberTerm>) -> bool {
        let Some(MemberTerm::Leaf(LeafTerm::Reference { target })) = argument else {
            return false;
        };
        let Some(application) = target
            .admitted()
            .and_then(|target| self.graph.node(target.clone()))
            .and_then(|node| node.content.body.application_term())
        else {
            return false;
        };
        application.operator == Operator::Deref
            && matches!(
                application.arguments.first(),
                Some(MemberTerm::Leaf(LeafTerm::Reference { target })) if target.admitted() == Some(self.self_parameter)
            )
    }
}

impl Fold for SubjectRead<'_> {
    type Node = NodeKey;
    type Frame = ();
    type Out = Option<NodeKey>;
    type Err = Infallible;

    fn enter(
        &mut self,
        node: NodeKey,
        kids: &mut Kids<'_, '_, NodeKey>,
    ) -> Result<Entered<(), Option<NodeKey>>, Infallible> {
        if !self.visited.insert(node.clone()) {
            return Ok(Entered::Done(None));
        }
        let Some(application) = self
            .graph
            .node(node.clone())
            .filter(|semantic| semantic.content.node_tag == NodeTag::Expression)
            .and_then(|semantic| semantic.content.body.application_term())
        else {
            return Ok(Entered::Done(None));
        };
        if application.operator == Operator::Pre {
            return Ok(Entered::Done(None));
        }
        if application.operator == Operator::Query
            && matches!(
                &application.operation.member,
                Some(Member::Field { declaration, name, .. })
                    if declaration == self.object && name.as_str() == self.field
            )
            && self.is_deref_of(application.arguments.first())
        {
            return Ok(Entered::Done(Some(node)));
        }
        for leaf in application.arguments.iter().flat_map(MemberTerm::leaves) {
            if let LeafTerm::Reference { target } = leaf {
                if let Some(target) = target.admitted() {
                    kids.push(target.clone());
                }
            }
        }
        Ok(Entered::Open(()))
    }

    fn after_child(&mut self, (): &mut (), found: &Option<NodeKey>) -> Result<Flow, Infallible> {
        Ok(if found.is_some() {
            Flow::Skip
        } else {
            Flow::Continue
        })
    }

    fn exit(
        &mut self,
        (): (),
        kids: &mut [Option<NodeKey>],
    ) -> Result<Option<NodeKey>, Infallible> {
        Ok(kids.iter_mut().find_map(Option::take))
    }
}

#[cfg(test)]
mod stack_safe_tests {
    use super::super::NodeContent;
    use super::*;
    use crate::small_stack::on_small_stack;
    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

    fn key(label: &str) -> NodeKey {
        NodeKey::new(
            "fixture".to_owned(),
            vec![PathSegment::Text(label.to_owned())],
            0,
        )
        .expect("a fixture key is a valid structural identity")
    }

    fn named(index: usize) -> NodeKey {
        key(&format!("n{index}"))
    }

    #[derive(Clone, Copy, Debug)]
    enum Kind {
        /// An application that only holds its references.
        Plain,
        /// A `pre` application: the walk does not read below it.
        Pre,
        /// `deref(self).field`: the subject.
        Hit,
        /// A read of the field of another object: not the subject.
        Decoy,
        /// A node that is not an expression.
        Value,
    }

    fn insert(graph: &mut SemanticGraph, at: &NodeKey, kind: Kind, children: &[NodeKey]) {
        let reference = |key: &NodeKey| MemberTerm::reference(key.clone());
        let mut arguments: Vec<MemberTerm> = Vec::new();
        let (operator, member) = match kind {
            Kind::Plain | Kind::Value => (Operator::Binary, None),
            Kind::Pre => (Operator::Pre, None),
            Kind::Hit | Kind::Decoy => {
                arguments.push(reference(&key("deref")));
                let object = if matches!(kind, Kind::Hit) {
                    "object"
                } else {
                    "other"
                };
                (
                    Operator::Query,
                    Some(Member::Field {
                        declaration: key(object),
                        name: Identifier::new("f").expect("a name"),
                        explicit_deref: None,
                        population: None,
                    }),
                )
            }
        };
        arguments.extend(children.iter().map(reference));
        if matches!(kind, Kind::Decoy) {
            arguments.push(reference(&key("missing")));
        }
        graph.replace_declared_node(
            at.clone(),
            NodeContent {
                node_tag: if matches!(kind, Kind::Value) {
                    NodeTag::Value
                } else {
                    NodeTag::Expression
                },
                semantic_form: "test",
                semantic_type: None,
                declaration: None,
                owner: None,
                owner_model: None,
                body: BodyTerm::application(
                    operator,
                    Operation {
                        member,
                        ..Operation::plain("filament.op.test")
                    },
                    key("type"),
                    arguments,
                ),
            },
        );
    }

    /// A graph with the `deref(self)` node and the expression nodes `kinds`
    /// name, whose children are `edges`.
    fn graph_of(kinds: &[Kind], edges: &[Vec<usize>]) -> SemanticGraph {
        let mut graph = SemanticGraph::default();
        graph.replace_declared_node(
            key("deref"),
            NodeContent {
                node_tag: NodeTag::Expression,
                semantic_form: "test",
                semantic_type: None,
                declaration: None,
                owner: None,
                owner_model: None,
                body: BodyTerm::application(
                    Operator::Deref,
                    Operation::plain("filament.op.model.deref"),
                    key("type"),
                    vec![MemberTerm::reference(key("self"))],
                ),
            },
        );
        for (index, kind) in kinds.iter().enumerate() {
            let children: Vec<NodeKey> = edges[index].iter().map(|child| named(*child)).collect();
            insert(&mut graph, &named(index), *kind, &children);
        }
        graph
    }

    /// The old recursive body of [`Lowering::subject_read`].
    fn subject_read_recursive(walk: &mut SubjectRead<'_>, node: NodeKey) -> Option<NodeKey> {
        if !walk.visited.insert(node.clone()) {
            return None;
        }
        let semantic = walk.graph.node(node.clone())?;
        let application = semantic.content.body.application_term()?;
        if semantic.content.node_tag != NodeTag::Expression {
            return None;
        }
        if application.operator == Operator::Pre {
            return None;
        }
        if application.operator == Operator::Query
            && matches!(
                &application.operation.member,
                Some(Member::Field { declaration, name, .. })
                    if declaration == walk.object && name.as_str() == walk.field
            )
            && walk.is_deref_of(application.arguments.first())
        {
            return Some(node);
        }
        application
            .arguments
            .iter()
            .flat_map(MemberTerm::leaves)
            .find_map(|leaf| match leaf {
                LeafTerm::Reference { target } => target
                    .admitted()
                    .and_then(|target| subject_read_recursive(walk, target.clone())),
                LeafTerm::Literal { .. } | LeafTerm::DependencyReference { .. } => None,
            })
    }

    /// Every operand list of node `index` over the later nodes of `size`:
    /// none, one or two (repeats allowed).
    fn choices(index: usize, size: usize) -> Vec<Vec<usize>> {
        let mut found = vec![vec![]];
        for first in index + 1..size {
            found.push(vec![first]);
            for second in index + 1..size {
                found.push(vec![first, second]);
            }
        }
        found
    }

    /// FR-356-AC-11: the walk of `subject_read` returns the first subject
    /// the recursive body found, and marks the same nodes visited, on every
    /// acyclic graph of four nodes (up to two references each, repeats
    /// included) over each assignment of the five node kinds.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_subject_read_matches_recursive() {
        const SIZE: usize = 4;
        let kinds = [Kind::Plain, Kind::Pre, Kind::Hit, Kind::Decoy, Kind::Value];
        let mut edge_sets: Vec<Vec<Vec<usize>>> = vec![vec![]];
        for index in 0..SIZE {
            let mut next = Vec::new();
            for set in &edge_sets {
                for operands in choices(index, SIZE) {
                    let mut grown = set.clone();
                    grown.push(operands);
                    next.push(grown);
                }
            }
            edge_sets = next;
        }
        let (mut found, mut missed, mut later_hits) = (0_usize, 0_usize, 0_usize);
        for edges in &edge_sets {
            for code in 0..kinds.len().pow(SIZE as u32) {
                let assigned: Vec<Kind> = (0..SIZE)
                    .map(|index| kinds[(code / kinds.len().pow(index as u32)) % kinds.len()])
                    .collect();
                let graph = graph_of(&assigned, edges);
                let (self_parameter, object) = (key("self"), key("object"));
                let (mut walked, mut recursed) = (BTreeSet::new(), BTreeSet::new());
                let run = |visited: &mut BTreeSet<NodeKey>, recursive: bool| {
                    let mut walk = SubjectRead {
                        graph: &graph,
                        self_parameter: &self_parameter,
                        object: &object,
                        field: "f",
                        visited,
                    };
                    if recursive {
                        subject_read_recursive(&mut walk, named(0))
                    } else {
                        let Ok(found) = fold(&mut walk, named(0));
                        found
                    }
                };
                let (left, right) = (run(&mut walked, false), run(&mut recursed, true));
                assert_eq!(
                    (&left, &walked),
                    (&right, &recursed),
                    "{assigned:?} {edges:?}"
                );
                if left.is_some() {
                    found += 1;
                    later_hits += usize::from(
                        assigned
                            .iter()
                            .filter(|kind| matches!(kind, Kind::Hit))
                            .count()
                            > 1,
                    );
                } else {
                    missed += 1;
                }
            }
        }
        assert!(
            found > 10_000 && missed > 0 && later_hits > 0,
            "{found} {missed} {later_hits}"
        );
    }

    /// FR-356-AC-11: the subject at the end of a chain of 100,000
    /// references is found on a 512 KiB stack.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_subject_read_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let mut graph = graph_of(&[], &[]);
            for index in 0..DEPTH {
                insert(&mut graph, &named(index), Kind::Plain, &[named(index + 1)]);
            }
            insert(&mut graph, &named(DEPTH), Kind::Hit, &[]);
            let mut visited = BTreeSet::new();
            let found = fold(
                &mut SubjectRead {
                    graph: &graph,
                    self_parameter: &key("self"),
                    object: &key("object"),
                    field: "f",
                    visited: &mut visited,
                },
                named(0),
            );
            assert_eq!(found, Ok(Some(named(DEPTH))));
            assert_eq!(visited.len(), DEPTH + 1);
        });
    }
}
