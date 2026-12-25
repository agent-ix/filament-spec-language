// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-218: a protocol's checked control tree and its compiled causal edge
//! relation, with the two structural rules read off them: the relation
//! without the `repeat` back edges is acyclic, and every `repeat` body
//! necessarily takes a step (FSpec FR-464 "Derived causal relation" and
//! "Progress", FSpec FR-052).
//!
//! The tree is read from the S2 forms alone: each control declares its
//! children in the scope its own name opens, and the parts of a `repeat`
//! and an `await` are told apart by the spans S2 records for them. Every
//! walk keeps its own explicit stack, so a control tree of any depth is
//! compiled without recursion.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use filament_semantic_value::protocol::ProtocolNodeKind;
use fsl_forms::{
    AnchorSite, AwaitForm, JoinPolicy, ParallelForm, ProtocolDeclarationForm, RepeatForm,
};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::refusal;
use crate::check::lookup::{step, FirstBy};
use crate::check::refusal::{internal::semantic_key, KeyFault};
use crate::check::refusal::{ProtocolAnchorCause, SemanticCheckRefusal};
use filament_checked::construct;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::protocol::{
    CausalEdge, CheckedControl, CheckedControlTree, EdgeKind, Port, PortRef,
};

/// A protocol form the structural edges need and S2 did not supply.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.invariant())]
enum ProtocolShape {
    /// `protocol-case-body`.
    CaseBody,
    /// `protocol-parallel-form`.
    ParallelForm,
    /// `protocol-branch-body`.
    BranchBody,
    /// `protocol-repeat-form`.
    RepeatForm,
    /// `protocol-repeat-body`.
    RepeatBody,
    /// `protocol-repeat-exhausted`.
    RepeatExhausted,
    /// `protocol-await-form`.
    AwaitForm,
    /// `protocol-await-event`.
    AwaitEvent,
    /// `protocol-await-then`.
    AwaitThen,
    /// `protocol-await-timeout`.
    AwaitTimeout,
}

impl ProtocolShape {
    /// The broken invariant's name.
    const fn invariant(self) -> &'static str {
        match self {
            Self::CaseBody => "protocol-case-body",
            Self::ParallelForm => "protocol-parallel-form",
            Self::BranchBody => "protocol-branch-body",
            Self::RepeatForm => "protocol-repeat-form",
            Self::RepeatBody => "protocol-repeat-body",
            Self::RepeatExhausted => "protocol-repeat-exhausted",
            Self::AwaitForm => "protocol-await-form",
            Self::AwaitEvent => "protocol-await-event",
            Self::AwaitThen => "protocol-await-then",
            Self::AwaitTimeout => "protocol-await-timeout",
        }
    }
}

/// What [`compile`] builds: the control tree and its edge relation.
pub(super) struct Compiled {
    pub(super) tree: CheckedControlTree,
    pub(super) edges: Vec<CausalEdge>,
}

/// Whether a node of `kind` is a leaf control: entered before it exits,
/// with no child control.
fn is_leaf(kind: ProtocolNodeKind) -> bool {
    use ProtocolNodeKind as K;
    match kind {
        K::Send
        | K::Receive
        | K::Attempt
        | K::Effect
        | K::Event
        | K::Commit
        | K::Check
        | K::Fence => true,
        K::Sequence
        | K::Choice
        | K::Parallel
        | K::Repeat
        | K::Branch
        | K::Case
        | K::Await
        | K::Finish
        | K::CompensateTemplate => false,
    }
}

/// The child of the `repeat` control `control` (declared by `form`) that is
/// its body, not its `exhausted` control.
pub(crate) fn repeat_body(
    protocol: &ProtocolDeclarationForm,
    control: &CheckedControl,
    form: &RepeatForm,
) -> Option<ProtocolNodeId> {
    control
        .children()
        .iter()
        .copied()
        .find(|child| contains(form.body, protocol.declarations[child.index()].name.span))
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

fn enter(node: usize) -> PortRef {
    construct::protocol_port(ProtocolNodeId::new(node), Port::Enter)
}

fn exit(node: usize) -> PortRef {
    construct::protocol_port(ProtocolNodeId::new(node), Port::Exit)
}

/// The direct children of every declaration, in authored order, read from
/// the scope each control's own name opens.
fn children_of(protocol: &ProtocolDeclarationForm) -> BTreeMap<usize, Vec<usize>> {
    let mut opened: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    for (index, declaration) in protocol.declarations.iter().enumerate() {
        opened.insert(
            (declaration.name.span.start, declaration.name.span.end),
            index,
        );
    }
    let owners: Vec<Option<usize>> = protocol
        .scopes
        .iter()
        .map(|entry| {
            opened
                .get(&(entry.name.span.start, entry.name.span.end))
                .copied()
        })
        .collect();
    let mut children: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (index, declaration) in protocol.declarations.iter().enumerate() {
        let Some(parent) = declaration
            .scope
            .and_then(|scope| owners.get(scope.index()).copied().flatten())
        else {
            continue;
        };
        children.entry(parent).or_default().push(index);
    }
    for list in children.values_mut() {
        list.sort_by_key(|&index| protocol.declarations[index].name.span.start);
    }
    children
}

/// The edges a node's own rule adds, given its children.
struct Builder<'p> {
    protocol: &'p ProtocolDeclarationForm,
    children: BTreeMap<usize, Vec<usize>>,
    edges: Vec<CausalEdge>,
    /// Each control form by its declaration.
    parallels: FirstBy<usize, &'p ParallelForm>,
    repeats: FirstBy<usize, &'p RepeatForm>,
    awaits: FirstBy<usize, &'p AwaitForm>,
}

impl Builder<'_> {
    fn edge(&mut self, kind: EdgeKind, from: PortRef, to: PortRef) {
        self.edges.push(construct::causal_edge(kind, from, to));
    }

    fn children(&self, node: usize) -> &[usize] {
        self.children.get(&node).map_or(&[][..], Vec::as_slice)
    }

    /// The one control a `branch` or `case` holds.
    fn body(&self, label: usize) -> Option<usize> {
        match self.children(label) {
            [body] => Some(*body),
            _ => None,
        }
    }

    /// The child of `node` whose name lies inside `span`.
    fn child_within(&self, node: usize, span: Span) -> Option<usize> {
        self.children(node)
            .iter()
            .copied()
            .find(|&child| contains(span, self.protocol.declarations[child].name.span))
    }

    /// The structural edges of `node` (FSpec FR-464 table).
    fn structural(&mut self, node: usize) -> Result<(), ProtocolShape> {
        let protocol = self.protocol;
        let kind = protocol.declarations[node].kind;
        match kind {
            ProtocolNodeKind::Sequence => {
                let children = self.children(node).to_vec();
                match (children.first(), children.last()) {
                    (Some(&first), Some(&last)) => {
                        self.edge(EdgeKind::Sequence, enter(node), enter(first));
                        for pair in children.windows(2) {
                            self.edge(EdgeKind::Sequence, exit(pair[0]), enter(pair[1]));
                        }
                        self.edge(EdgeKind::Sequence, exit(last), exit(node));
                    }
                    _ => self.edge(EdgeKind::Sequence, enter(node), exit(node)),
                }
            }
            ProtocolNodeKind::Choice => {
                for case in self.children(node).to_vec() {
                    let body = self.body(case).ok_or(ProtocolShape::CaseBody)?;
                    self.edge(EdgeKind::Branch, enter(node), enter(body));
                    self.edge(EdgeKind::Branch, exit(body), exit(node));
                }
            }
            ProtocolNodeKind::Parallel => {
                let form = self
                    .parallels
                    .get(&node)
                    .ok_or(ProtocolShape::ParallelForm)?;
                let joined: BTreeSet<&str> = form
                    .labels
                    .iter()
                    .map(|label| label.name.as_str())
                    .collect();
                for branch in self.children(node).to_vec() {
                    let body = self.body(branch).ok_or(ProtocolShape::BranchBody)?;
                    self.edge(EdgeKind::Branch, enter(node), enter(body));
                    if joined.contains(protocol.declarations[branch].name.name.as_str()) {
                        self.edge(EdgeKind::Join, exit(body), exit(node));
                    }
                }
            }
            ProtocolNodeKind::Repeat => {
                let form = self.repeats.get(&node).ok_or(ProtocolShape::RepeatForm)?;
                let body = self
                    .child_within(node, form.body)
                    .ok_or(ProtocolShape::RepeatBody)?;
                self.edge(EdgeKind::RepeatProgress, enter(node), enter(body));
                self.edge(EdgeKind::RepeatProgress, exit(body), exit(node));
                if let Some(span) = form.exhausted {
                    let exhausted = self
                        .child_within(node, span)
                        .ok_or(ProtocolShape::RepeatExhausted)?;
                    self.edge(EdgeKind::RepeatProgress, enter(node), enter(exhausted));
                    self.edge(EdgeKind::RepeatProgress, exit(exhausted), exit(node));
                }
                self.edge(EdgeKind::RepeatBack, exit(body), enter(body));
            }
            ProtocolNodeKind::Await => {
                let form = self.awaits.get(&node).ok_or(ProtocolShape::AwaitForm)?;
                let event = self
                    .children(node)
                    .iter()
                    .copied()
                    .find(|&child| protocol.declarations[child].name.span == form.matched.span)
                    .ok_or(ProtocolShape::AwaitEvent)?;
                let then = self
                    .child_within(node, form.then)
                    .ok_or(ProtocolShape::AwaitThen)?;
                let timeout = self
                    .child_within(node, form.timeout)
                    .ok_or(ProtocolShape::AwaitTimeout)?;
                self.edge(EdgeKind::AwaitSuccess, enter(node), enter(event));
                self.edge(EdgeKind::AwaitSuccess, exit(event), enter(then));
                self.edge(EdgeKind::AwaitSuccess, exit(then), exit(node));
                self.edge(EdgeKind::AwaitTimeout, enter(node), enter(timeout));
                self.edge(EdgeKind::AwaitTimeout, exit(timeout), exit(node));
            }
            ProtocolNodeKind::Send
            | ProtocolNodeKind::Receive
            | ProtocolNodeKind::Attempt
            | ProtocolNodeKind::Effect
            | ProtocolNodeKind::Event
            | ProtocolNodeKind::Commit
            | ProtocolNodeKind::Check
            | ProtocolNodeKind::Fence
            | ProtocolNodeKind::Branch
            | ProtocolNodeKind::Case
            | ProtocolNodeKind::Finish
            | ProtocolNodeKind::CompensateTemplate => {}
        }
        Ok(())
    }
}

/// The checked control tree of `protocol`'s `run` control, its compiled
/// edge relation (`resolved` is each scoped anchor's resolved target, in
/// the order of `protocol.scoped_anchors`) and the refusals of the two
/// structural rules: a cycle without the `repeat` back edges, and a
/// `repeat` whose body does not necessarily step. `profile` is the
/// selected protocol profile's identity.
pub(super) fn compile(
    protocol: &ProtocolDeclarationForm,
    resolved: &[ProtocolNodeId],
    _profile: Option<&str>,
) -> Result<Compiled, Vec<(Span, SemanticCheckRefusal)>> {
    let mut roots = protocol
        .declarations
        .iter()
        .enumerate()
        .filter(|(_, declaration)| {
            declaration.scope.is_none()
                && !matches!(
                    declaration.kind,
                    ProtocolNodeKind::Finish | ProtocolNodeKind::CompensateTemplate
                )
        })
        .map(|(index, _)| index);
    let (Some(root), None) = (roots.next(), roots.next()) else {
        return Err(fault("protocol-one-run-root"));
    };
    let mut builder = Builder {
        protocol,
        children: children_of(protocol),
        edges: Vec::new(),
        parallels: FirstBy::new(&protocol.parallels, |form| form.declaration),
        repeats: FirstBy::new(&protocol.repeats, |form| form.declaration),
        awaits: FirstBy::new(&protocol.awaits, |form| form.declaration),
    };

    // Tree order: each node before its children, children in authored
    // order, on an explicit stack.
    let mut controls: Vec<CheckedControl> = Vec::new();
    let mut stack: Vec<(usize, Vec<String>)> = vec![(root, Vec::new())];
    while let Some((node, mut path)) = stack.pop() {
        let declaration = &protocol.declarations[node];
        path.push(declaration.name.name.clone());
        let children = builder.children(node).to_vec();
        for &child in children.iter().rev() {
            stack.push((child, path.clone()));
        }
        controls.push(construct::checked_control(
            ProtocolNodeId::new(node),
            declaration.kind,
            declaration.name.name.clone(),
            path,
            children.into_iter().map(ProtocolNodeId::new).collect(),
            declaration.observe_only,
        ));
    }
    for control in &controls {
        if let Err(shape) = builder.structural(control.node().index()) {
            return Err(fault(shape.invariant()));
        }
    }

    // Each `compensate` template's forward effect, the target of its `for`.
    let template_effects = FirstBy::new(
        protocol
            .scoped_anchors
            .iter()
            .zip(resolved)
            .filter(|(anchor, _)| anchor.site == AnchorSite::CompensateFor),
        |(anchor, _)| anchor.owner,
    );
    // The cross-reference edges.
    for (anchor, target) in protocol.scoped_anchors.iter().zip(resolved) {
        let owner = anchor.owner;
        match anchor.site {
            AnchorSite::ReceiveOf => {
                builder.edge(EdgeKind::Message, exit(target.index()), enter(owner))
            }
            AnchorSite::EffectOf => {
                builder.edge(EdgeKind::Effect, exit(target.index()), enter(owner))
            }
            AnchorSite::AwaitAfter => {
                let template = protocol.declarations[target.index()].kind
                    == ProtocolNodeKind::CompensateTemplate;
                if template {
                    // The compensation's forward effect: the target of the
                    // template's own `for` anchor.
                    let effect = template_effects
                        .get(&target.index())
                        .map(|(_, effect)| *effect);
                    let Some(effect) = effect else {
                        return Err(fault("protocol-template-effect"));
                    };
                    builder.edge(EdgeKind::AwaitAnchor, enter(effect.index()), enter(owner));
                } else {
                    builder.edge(EdgeKind::AwaitAnchor, exit(target.index()), enter(owner));
                }
            }
            AnchorSite::EventFor | AnchorSite::CompensateFor | AnchorSite::CompensateCommit => {}
        }
    }

    let tree = construct::checked_control_tree(controls);
    let refusals = cycles(protocol, &tree, &builder.edges);
    if refusals.is_empty() {
        Ok(Compiled {
            tree,
            edges: builder.edges,
        })
    } else {
        Err(refusals)
    }
}

/// The ports of the tree as dense indices, with the adjacency of `edges`
/// (those `keep` admits) and every leaf's enter-before-exit edge.
struct PortGraph {
    ports: Vec<PortRef>,
    next: Vec<Vec<usize>>,
}

impl PortGraph {
    fn new(
        tree: &CheckedControlTree,
        edges: &[CausalEdge],
        keep: impl Fn(&CausalEdge) -> bool,
    ) -> Self {
        let mut index = BTreeMap::new();
        let mut ports = Vec::new();
        for control in tree.controls() {
            for port in [Port::Enter, Port::Exit] {
                let port = construct::protocol_port(control.node(), port);
                index.insert(port, ports.len());
                ports.push(port);
            }
        }
        let mut next = vec![Vec::new(); ports.len()];
        let mut link = |from: PortRef, to: PortRef| {
            if let (Some(&from), Some(&to)) = (index.get(&from), index.get(&to)) {
                next[from].push(to);
            }
        };
        for control in tree.controls() {
            if is_leaf(control.kind()) {
                link(
                    construct::protocol_port(control.node(), Port::Enter),
                    construct::protocol_port(control.node(), Port::Exit),
                );
            }
        }
        for edge in edges.iter().filter(|edge| keep(edge)) {
            link(edge.from(), edge.to());
        }
        Self { ports, next }
    }

    /// The strongly connected components of more than one port, by
    /// Tarjan's algorithm on an explicit stack.
    fn cycles(&self) -> Vec<Vec<usize>> {
        super::super::scc::components(&self.next, &mut super::super::scc::Unbounded)
            .expect("protocol graph adjacency names existing ports")
            .into_iter()
            .filter(|component| component.len() > 1)
            .collect()
    }
}

/// One `definition-cycle` refusal per cycle of the relation without the
/// `repeat` back edges, naming its controls in tree order.
fn cycles(
    protocol: &ProtocolDeclarationForm,
    tree: &CheckedControlTree,
    edges: &[CausalEdge],
) -> Vec<(Span, SemanticCheckRefusal)> {
    let graph = PortGraph::new(tree, edges, |edge| edge.kind() != EdgeKind::RepeatBack);
    let position: BTreeMap<ProtocolNodeId, usize> = tree
        .controls()
        .iter()
        .enumerate()
        .map(|(position, control)| (control.node(), position))
        .collect();
    let mut refusals = Vec::new();
    for component in graph.cycles() {
        let mut nodes: Vec<ProtocolNodeId> = component
            .iter()
            .map(|&port| graph.ports[port].node())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        nodes.sort_by_key(|node| position.get(node).copied().unwrap_or(usize::MAX));
        let Some(first) = nodes.first() else {
            continue;
        };
        let span = protocol.declarations[first.index()].name.span;
        refusals.push((
            span,
            refusal(ProtocolAnchorCause::CausalCycle {
                nodes: nodes
                    .iter()
                    .map(|node| protocol.declarations[node.index()].name.name.clone())
                    .collect(),
                span,
            }),
        ));
    }
    refusals
}

/// The `declaration-form` refusal of the first `repeat`, in tree order,
/// whose body does not necessarily step (FSpec FR-464 "Progress").
pub(super) fn progress(
    protocol: &ProtocolDeclarationForm,
    tree: &CheckedControlTree,
    profile: Option<&str>,
    nested_false_feasible: &BTreeMap<ProtocolNodeId, bool>,
) -> Vec<(Span, SemanticCheckRefusal)> {
    // Children follow their parent in tree order, so a reverse walk sees
    // every child before its parent.
    let mut steps: BTreeMap<ProtocolNodeId, bool> = BTreeMap::new();
    let repeats = FirstBy::new(&protocol.repeats, |form| form.declaration);
    for control in tree.controls().iter().rev() {
        let child = |index: usize| {
            control
                .children()
                .get(index)
                .and_then(|child| steps.get(child))
                .copied()
                .unwrap_or(false)
        };
        use ProtocolNodeKind as K;
        let necessarily = match control.kind() {
            K::Send | K::Receive | K::Attempt | K::Effect | K::Event | K::Commit | K::Fence => true,
            K::Await | K::Parallel => true,
            K::Check | K::Finish | K::CompensateTemplate => false,
            // FSpec FR-464 "Nested `repeat` rule": a `repeat` steps for an
            // enclosing one only when its exit is infeasible, its maximum is
            // absent or at least 1 and its body steps. Its `exhausted`
            // control is never counted.
            K::Repeat => {
                let form = repeats.get(&control.node().index());
                let entered = form
                    .and_then(|form| form.max.as_ref())
                    .is_none_or(|max| max.value >= 1);
                !nested_false_feasible
                    .get(&control.node())
                    .copied()
                    .unwrap_or(false)
                    && entered
                    && form
                        .and_then(|form| repeat_body(protocol, control, form))
                        .is_some_and(|body| steps.get(&body).copied().unwrap_or(false))
            }
            K::Branch | K::Case => child(0),
            K::Sequence => control
                .children()
                .iter()
                .any(|child| steps.get(child).copied().unwrap_or(false)),
            K::Choice => control
                .children()
                .iter()
                .all(|child| steps.get(child).copied().unwrap_or(false)),
        };
        steps.insert(control.node(), necessarily);
    }
    let mut refusals = Vec::new();
    for control in tree.controls() {
        if control.kind() != ProtocolNodeKind::Repeat {
            continue;
        }
        let Some(form) = repeats.get(&control.node().index()) else {
            continue;
        };
        let body = repeat_body(protocol, control, form);
        if body.and_then(|body| steps.get(&body).copied()) == Some(true) {
            continue;
        }
        // FR-464 "Progress": the first such `repeat` in tree order is
        // refused, once.
        let span = form.name.span;
        refusals.push((
            span,
            refusal(ProtocolAnchorCause::NoProgress {
                repeat: form.name.name.clone(),
                profile: profile.map(str::to_owned),
                span,
            }),
        ));
        break;
    }
    refusals
}

/// The labels of `parallel`'s branches its join requires: those in every
/// set of completed branches that satisfies the policy (FR-381 "Retry,
/// commit and recovery"). `join all` requires every branch it lists; a
/// `quorum(n)` whose `n` is the number of distinct labels it lists, and a
/// `join any` listing one label, require each of their labels; any other
/// `join any` or `quorum(n)`, and every `join predicate`, require none.
fn required_labels(parallel: &ParallelForm) -> BTreeSet<&str> {
    let listed: BTreeSet<&str> = parallel
        .labels
        .iter()
        .map(|label| label.name.as_str())
        .collect();
    let all = match &parallel.join.value {
        JoinPolicy::All => true,
        JoinPolicy::Quorum(count) => usize::try_from(*count).is_ok_and(|n| n == listed.len()),
        JoinPolicy::Any => listed.len() == 1,
        JoinPolicy::Predicate(_) => false,
    };
    if all {
        listed
    } else {
        BTreeSet::new()
    }
}

/// Commit dominance over one control tree (FR-381 "Retry, commit and
/// recovery"), with what every `(commit, effect)` pair reads indexed once.
pub(crate) struct Dominance<'a> {
    protocol: &'a ProtocolDeclarationForm,
    controls: FirstBy<usize, &'a CheckedControl>,
    /// Each node's holder, and its place among the holder's children.
    places: HashMap<usize, (&'a CheckedControl, usize)>,
    /// The branches each `parallel`'s join requires.
    required: HashMap<usize, BTreeSet<&'a str>>,
}

impl<'a> Dominance<'a> {
    #[implements("NFR-011-AC-1")]
    pub(crate) fn new(protocol: &'a ProtocolDeclarationForm, tree: &'a CheckedControlTree) -> Self {
        let mut places = HashMap::new();
        for control in tree.controls() {
            for (place, child) in control.children().iter().enumerate() {
                step();
                places.insert(child.index(), (control, place));
            }
        }
        let mut required = HashMap::new();
        for parallel in &protocol.parallels {
            step();
            required
                .entry(parallel.declaration)
                .or_insert_with(|| required_labels(parallel));
        }
        Self {
            protocol,
            controls: FirstBy::new(tree.controls(), |control| control.node().index()),
            places,
            required,
        }
    }

    /// Whether `commit` dominates `effect`, decided on the control tree only,
    /// which is conservative and sound: some `sequence` holds, in order, a
    /// child that passes the commit and a later child that contains the
    /// effect. A control passes the commit when it is the commit, when it is
    /// a `sequence` (or the `branch` holding a body) with a child that passes
    /// it, or when it is a `parallel` whose join requires a branch that passes
    /// it; a `choice`, an `await` and a `repeat` pass none. The causal edge
    /// relation does not decide dominance: a commit in one branch of a
    /// `parallel` that a `send`/`receive` orders before an effect in a sibling
    /// branch is admitted (a later extension, STD-189).
    #[implements("NFR-011-AC-1")]
    pub(crate) fn dominates(&self, commit: ProtocolNodeId, effect: ProtocolNodeId) -> bool {
        use ProtocolNodeKind as K;
        // Only a leaf is the commit itself; a structural node is decided by
        // its children.
        let leaf = self.controls.get(&commit.index()).is_some_and(|control| {
            matches!(
                control.kind(),
                K::Send
                    | K::Receive
                    | K::Attempt
                    | K::Effect
                    | K::Event
                    | K::Commit
                    | K::Check
                    | K::Fence
                    | K::Finish
                    | K::CompensateTemplate
            )
        });
        if !leaf {
            return false;
        }
        // The nodes that pass the commit are one chain up from it: each
        // holder's passing child, by the holder.
        let mut passing: HashMap<usize, usize> = HashMap::new();
        let mut current = commit.index();
        // Both walks move to a strict ancestor each step; the bound guards a
        // malformed place map.
        for _ in 0..self.places.len() {
            let Some(&(holder, place)) = self.places.get(&current) else {
                break;
            };
            step();
            let node = holder.node().index();
            passing.insert(node, place);
            let passes = match holder.kind() {
                K::Sequence | K::Branch | K::Case => true,
                K::Parallel => self
                    .protocol
                    .declarations
                    .get(current)
                    .is_some_and(|branch| {
                        self.required
                            .get(&node)
                            .is_some_and(|labels| labels.contains(branch.name.name.as_str()))
                    }),
                // A `choice` takes one case, an `await` one of its two
                // paths, and a `repeat` may be skipped: none passes a commit.
                _ => false,
            };
            if !passes {
                break;
            }
            current = node;
        }
        let mut current = effect.index();
        for _ in 0..self.places.len() {
            let Some(&(holder, place)) = self.places.get(&current) else {
                return false;
            };
            step();
            current = holder.node().index();
            if holder.kind() == K::Sequence
                && passing
                    .get(&current)
                    .is_some_and(|earlier| *earlier < place)
            {
                return true;
            }
        }
        false
    }
}

/// Builds the synthetic protocol-clause fault row.
fn fault(invariant: &'static str) -> Vec<(Span, SemanticCheckRefusal)> {
    let location = filament_semantic_value::location::ExpressionLocation::root(
        filament_semantic_value::location::ExpressionOwner::Expression,
    );
    let identity = crate::check::fault::internal("check.protocol", invariant);
    vec![(
        Span { start: 0, end: 0 },
        semantic_key(&location, KeyFault::StageFault(identity)),
    )]
}
