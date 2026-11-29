// SPDX-License-Identifier: AGPL-3.0-or-later
//! The byte spans of a parsed form's expression nodes (FR-091-AC-10).
//!
//! A form's spans are held beside its [`Expression`] tree, one span per
//! node, in an arena shaped exactly as [`ExprNode::children`] numbers the
//! tree. That shape is what lets a `filament_semantic_value::location::ExpressionLocation`
//! (a declaration origin plus a child-index path) reach the span of the node it names (FR-096):
//! each path step `i` moves to child `i`.
//!
//! The arena is flat, so building, walking and dropping it never recurse,
//! however deep the tree.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::sync::Mutex;

use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_foundation::Span;
use ix_trace_rs::implements;

#[cfg(doc)]
use super::ExprNode;
use super::{ExprId, Expression};

/// One node of an [`ExpressionSpans`] arena. Minted only by the arena that
/// holds the node.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SpanId(usize);

#[derive(Clone, Debug, Eq, PartialEq)]
struct SpanNode {
    span: Span,
    operator: Option<Span>,
    binders: Vec<Span>,
    children: Vec<SpanId>,
}

/// The spans of one expression tree, one per node: the root at
/// [`Self::root`], and each node's children in [`ExprNode::children`]
/// order. Every child's span lies inside its parent's, and starts at or
/// after the end of its previous sibling's.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpressionSpans {
    nodes: Vec<SpanNode>,
    /// The node each location link reached, so resolving every location of
    /// a deep body costs the body's size, not its size times its depth. It is
    /// derived, never content: a clone starts empty and equality ignores it.
    reach: ReachCache,
}

/// The span node each location link reached, by the address of the link. A
/// node's span is its parent's child, so a located arena resolves each node
/// in constant time, never by walking its whole path again. It keeps a clone
/// of every location it remembered a link of, so no remembered address is
/// freed and reused by another chain while the cache lives.
#[derive(Default)]
struct ReachCache {
    state: Mutex<ReachState>,
}

#[derive(Default)]
struct ReachState {
    reached: HashMap<usize, Option<SpanId>>,
    held: Vec<Location>,
    /// Links whose addresses remain valid because `held` retains their chain.
    /// At most one is retained per span node; later independent chains use
    /// the uncached walk below.
    retained_links: usize,
    /// The ancestry links visited, so a test can bound the work.
    #[cfg(test)]
    visited: usize,
}

impl Clone for ReachCache {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl fmt::Debug for ReachCache {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("ReachCache")
    }
}

impl PartialEq for ReachCache {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for ReachCache {}

/// Why a span could not be added to an [`ExpressionSpans`] arena.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpanRefusal {
    /// The span starts after it ends.
    Reversed(Span),
    /// The parent names no node of this arena.
    UnknownParent(SpanId),
    /// The child's span does not lie inside its parent's.
    OutsideParent {
        /// The parent's span.
        parent: Span,
        /// The refused child span.
        child: Span,
    },
    /// The child starts before its previous sibling ends: children are
    /// pushed in source order, as [`ExprNode::children`] numbers them.
    BeforeSibling {
        /// The previous sibling's span.
        sibling: Span,
        /// The refused child span.
        child: Span,
    },
}

impl fmt::Display for SpanRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Reversed(span) => {
                write!(f, "span {}..{} starts after it ends", span.start, span.end)
            }
            Self::UnknownParent(parent) => write!(f, "span node {} is not in this tree", parent.0),
            Self::OutsideParent { parent, child } => write!(
                f,
                "span {}..{} lies outside its parent {}..{}",
                child.start, child.end, parent.start, parent.end
            ),
            Self::BeforeSibling { sibling, child } => write!(
                f,
                "span {}..{} starts before its previous sibling {}..{} ends",
                child.start, child.end, sibling.start, sibling.end
            ),
        }
    }
}

impl std::error::Error for SpanRefusal {}

impl ExpressionSpans {
    /// A tree holding only its root node's span.
    pub fn new(root: Span) -> Result<Self, SpanRefusal> {
        if root.start > root.end {
            return Err(SpanRefusal::Reversed(root));
        }
        Ok(Self {
            nodes: vec![SpanNode {
                span: root,
                operator: None,
                binders: Vec::new(),
                children: Vec::new(),
            }],
            reach: ReachCache::default(),
        })
    }

    /// The root node.
    pub fn root(&self) -> SpanId {
        SpanId(0)
    }

    /// Append `span` as the next child of `parent`, in
    /// [`ExprNode::children`] order.
    pub fn push_child(&mut self, parent: SpanId, span: Span) -> Result<SpanId, SpanRefusal> {
        if span.start > span.end {
            return Err(SpanRefusal::Reversed(span));
        }
        let id = SpanId(self.nodes.len());
        let node = self
            .nodes
            .get(parent.0)
            .ok_or(SpanRefusal::UnknownParent(parent))?;
        if !contains(node.span, span) {
            return Err(SpanRefusal::OutsideParent {
                parent: node.span,
                child: span,
            });
        }
        if let Some(sibling) = node.children.last().and_then(|last| self.span(*last)) {
            if span.start < sibling.end {
                return Err(SpanRefusal::BeforeSibling {
                    sibling,
                    child: span,
                });
            }
        }
        self.nodes
            .get_mut(parent.0)
            .ok_or(SpanRefusal::UnknownParent(parent))?
            .children
            .push(id);
        self.nodes.push(SpanNode {
            span,
            operator: None,
            binders: Vec::new(),
            children: Vec::new(),
        });
        // A link that reached no child may reach this one now.
        self.reach = ReachCache::default();
        Ok(id)
    }

    /// The tree rooted at `node`: the spans of its descendants, numbered as
    /// they are here, so a path from `node` locates the same span as it does
    /// in this tree. `None` when `node` is no node of this tree.
    pub fn subtree(&self, node: SpanId) -> Option<Self> {
        let root = self.nodes.get(node.0)?;
        let mut tree = Self::new(root.span).ok()?;
        let mut pending = vec![(node, tree.root())];
        while let Some((source, target)) = pending.pop() {
            tree.nodes[target.0].operator = self.nodes[source.0].operator;
            tree.nodes[target.0]
                .binders
                .clone_from(&self.nodes[source.0].binders);
            for &child in &self.nodes.get(source.0)?.children {
                let span = self.span(child)?;
                let added = tree.push_child(target, span).ok()?;
                pending.push((child, added));
            }
        }
        Some(tree)
    }

    /// Spans for `expression` that place every node at `point`, an empty span:
    /// the spans of a tree built from parts of a source rather than written
    /// at one place of it, located at `point`.
    pub fn at_point(expression: &Expression, point: usize) -> Result<Self, SpanRefusal> {
        let span = Span {
            start: point,
            end: point,
        };
        let mut tree = Self::new(span)?;
        let mut pending = vec![(expression.root_id(), tree.root())];
        while let Some((source, target)) = pending.pop() {
            let Some(node) = expression.get(source) else {
                continue;
            };
            for child in node.node().children() {
                let added = tree.push_child(target, span)?;
                pending.push((child, added));
            }
        }
        Ok(tree)
    }

    /// The spans of [`Expression::cut`]`(root, leaves)` when these spans
    /// fit `expression`: the tree under `root`'s span, each leaf keeping its
    /// own span and none of its descendants'. `None` when the spans do not
    /// fit or `root` is no node of `expression`.
    pub fn cut(
        &self,
        expression: &Expression,
        root: ExprId,
        leaves: &BTreeSet<ExprId>,
    ) -> Option<Self> {
        self.cut_removing(expression, root, leaves, &BTreeSet::new())
    }

    /// The spans of [`Expression::cut_removing`]`(root, leaves, removed)`:
    /// [`Self::cut`]'s, without the spans of each removed node and its
    /// descendants.
    pub fn cut_removing(
        &self,
        expression: &Expression,
        root: ExprId,
        leaves: &BTreeSet<ExprId>,
        removed: &BTreeSet<ExprId>,
    ) -> Option<Self> {
        let spans = self.of_nodes(expression)?;
        let mut operators = BTreeMap::new();
        let mut binders = BTreeMap::new();
        let mut pending = vec![(expression.root_id(), self.root())];
        while let Some((source, located)) = pending.pop() {
            operators.insert(source, self.operator_span(located));
            binders.insert(source, self.binder_spans(located).to_vec());
            for (index, child) in expression
                .get(source)?
                .node()
                .children()
                .into_iter()
                .enumerate()
            {
                pending.push((child, self.child(located, index)?));
            }
        }
        let span_of = |id: ExprId| spans.get(id.index()).copied();
        let mut tree = Self::new(span_of(root)?).ok()?;
        let mut pending = vec![(root, tree.root())];
        while let Some((source, target)) = pending.pop() {
            tree.nodes[target.0].operator = operators.get(&source).copied().flatten();
            tree.nodes[target.0].binders = binders.get(&source).cloned().unwrap_or_default();
            if leaves.contains(&source) {
                continue;
            }
            for child in expression.get(source)?.node().children() {
                if removed.contains(&child) {
                    continue;
                }
                let added = tree.push_child(target, span_of(child)?).ok()?;
                pending.push((child, added));
            }
        }
        Some(tree)
    }

    /// The span of each node of `expression`, indexed by its id, when these
    /// spans fit it.
    pub fn of_nodes(&self, expression: &Expression) -> Option<Vec<Span>> {
        let mut spans = vec![None; expression.len()];
        let mut stack = vec![(self.root(), expression.root_id())];
        while let Some((span, id)) = stack.pop() {
            let node = self.nodes.get(span.0)?;
            *spans.get_mut(id.index())? = Some(node.span);
            let children = expression.get(id)?.node().children();
            if node.children.len() != children.len() {
                return None;
            }
            stack.extend(node.children.iter().copied().zip(children));
        }
        spans.into_iter().collect()
    }

    /// The binder name spans of each node of `expression`, indexed by its id,
    /// when these spans fit it.
    pub fn binders_of_nodes(&self, expression: &Expression) -> Option<Vec<Vec<Span>>> {
        let mut binders = vec![Vec::new(); expression.len()];
        let mut stack = vec![(self.root(), expression.root_id())];
        while let Some((span, id)) = stack.pop() {
            let node = self.nodes.get(span.0)?;
            binders.get_mut(id.index())?.clone_from(&node.binders);
            let children = expression.get(id)?.node().children();
            if node.children.len() != children.len() {
                return None;
            }
            stack.extend(node.children.iter().copied().zip(children));
        }
        Some(binders)
    }

    /// The tree whose root has `span` and whose children are `children`, in
    /// order.
    pub fn joined(span: Span, children: &[Self]) -> Result<Self, SpanRefusal> {
        let mut tree = Self::new(span)?;
        for child in children {
            let top = tree.push_child(tree.root(), child.span(child.root()).unwrap_or(span))?;
            let mut pending = vec![(child.root(), top)];
            while let Some((source, target)) = pending.pop() {
                tree.nodes[target.0].operator = child.nodes[source.0].operator;
                tree.nodes[target.0]
                    .binders
                    .clone_from(&child.nodes[source.0].binders);
                for &grandchild in &child.nodes[source.0].children {
                    let added = tree.push_child(target, child.nodes[grandchild.0].span)?;
                    pending.push((grandchild, added));
                }
            }
        }
        Ok(tree)
    }

    /// The span of `node`, when it is a node of this tree.
    pub fn span(&self, node: SpanId) -> Option<Span> {
        self.nodes.get(node.0).map(|node| node.span)
    }

    /// The operator token of a binary expression read from source, if any.
    pub fn operator_span(&self, node: SpanId) -> Option<Span> {
        self.nodes.get(node.0)?.operator
    }

    /// The name tokens of the binders the node declares, in declaration
    /// order: a `let`'s name; a quantifier or query's binder; a fold's
    /// accumulator then element; each case arm's binders; a `seq` index.
    /// Empty when the node declares none or was not read from source.
    pub fn binder_spans(&self, node: SpanId) -> &[Span] {
        self.nodes.get(node.0).map_or(&[], |node| &node.binders)
    }

    pub(crate) fn set_binder_spans(&mut self, node: SpanId, binders: Vec<Span>) {
        if let Some(node) = self.nodes.get_mut(node.0) {
            node.binders = binders;
        }
    }

    pub(crate) fn set_operator_span(&mut self, node: SpanId, operator: Span) {
        if let Some(node) = self.nodes.get_mut(node.0) {
            node.operator = Some(operator);
        }
    }

    /// The node `location`'s path reaches from the root, each step `i` moving
    /// to child `i`: the one resolution of a location to a span node. Each
    /// retained ancestry link is reached once for the life of this tree.
    /// Retention is bounded by the tree size; independently rebuilt paths
    /// beyond that budget are resolved without caching their addresses.
    #[implements("FR-096-AC-1")]
    pub fn locate(&self, location: &Location) -> Option<SpanId> {
        let mut state = self
            .reach
            .state
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let state = &mut *state;
        // The unresolved links from the tip up to a link already reached.
        let mut pending: Vec<(usize, usize)> = Vec::new();
        let mut node = self.root();
        for (address, index) in location.ancestry() {
            #[cfg(test)]
            {
                state.visited += 1;
            }
            if let Some(known) = state.reached.get(&address) {
                node = (*known)?;
                break;
            }
            pending.push((address, index));
        }
        // A location may have been rebuilt from the root instead of sharing
        // its parent's chain. Retaining every such chain would keep the sum
        // of all path lengths alive (quadratic for a deep body). Bound the
        // address cache to the span tree's size. Once full, resolve this path
        // without inserting raw addresses, so the cache does not keep these
        // links alive after the caller releases the location.
        let link_budget = self.nodes.len().saturating_sub(1);
        let retain = state.retained_links.saturating_add(pending.len()) <= link_budget;
        if retain && !pending.is_empty() {
            state.held.push(location.clone());
            state.retained_links += pending.len();
        }
        for (address, index) in pending.into_iter().rev() {
            let next = self.child(node, index);
            if retain {
                state.reached.insert(address, next);
            }
            node = next?;
        }
        Some(node)
    }

    /// The span of the node `location` reaches ([`Self::locate`]).
    pub fn span_at(&self, location: &Location) -> Option<Span> {
        self.span(self.locate(location)?)
    }

    /// The operator token span of the node `location` reaches.
    pub fn operator_span_at(&self, location: &Location) -> Option<Span> {
        self.operator_span(self.locate(location)?)
    }

    /// The `ordinal`th binder name token of the node `location` reaches.
    pub fn binder_span_at(&self, location: &Location, ordinal: usize) -> Option<Span> {
        self.binder_spans(self.locate(location)?)
            .get(ordinal)
            .copied()
    }

    /// The `index`th child of `node`, numbered as [`ExprNode::children`]
    /// numbers it.
    pub fn child(&self, node: SpanId, index: usize) -> Option<SpanId> {
        self.nodes.get(node.0)?.children.get(index).copied()
    }

    /// The span of the node `path` reaches from the root, one child index
    /// per step (FR-096); `None` when a step names no child.
    pub fn at(&self, path: &[usize]) -> Option<Span> {
        let mut node = self.root();
        for &index in path {
            node = self.child(node, index)?;
        }
        self.span(node)
    }

    /// Whether the root's span lies inside `outer`.
    fn inside(&self, outer: Span) -> bool {
        self.span(self.root())
            .is_some_and(|root| contains(outer, root))
    }

    /// Whether this tree has exactly `expression`'s shape: one node per
    /// expression node, each with as many children as
    /// [`ExprNode::children`] lists. Walks both on an explicit stack.
    pub fn fits(&self, expression: &Expression) -> bool {
        let mut stack = vec![(self.root(), expression.root())];
        while let Some((node, expression)) = stack.pop() {
            let Some(node) = self.nodes.get(node.0) else {
                return false;
            };
            let children = expression.node().children();
            if node.children.len() != children.len() {
                return false;
            }
            for (span, child) in node.children.iter().copied().zip(children) {
                let Some(child) = expression.tree().get(child) else {
                    return false;
                };
                stack.push((span, child));
            }
        }
        true
    }
}

/// Whether `inner` lies inside `outer`.
fn contains(outer: Span, inner: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

/// The spans of one function declaration form (FR-091-AC-1, FR-091-AC-10):
/// the whole declaration's, and one per node of its body and of its
/// `decreases` measure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclarationSpans {
    /// The whole declaration.
    pub declaration: Span,
    /// The body's nodes.
    pub body: ExpressionSpans,
    /// The `decreases` measure's nodes, when the declaration writes one.
    pub measure: Option<ExpressionSpans>,
}

impl DeclarationSpans {
    /// Whether these spans fit a declaration with this `body` and
    /// `measure`: each tree has its expression's shape, and each root lies
    /// inside the declaration's span.
    pub(crate) fn fit(
        &self,
        body: &Expression,
        measure: Option<&Expression>,
    ) -> Result<(), SpansMismatch> {
        if !self.body.fits(body) {
            return Err(SpansMismatch::Body);
        }
        if !self.body.inside(self.declaration) {
            return Err(SpansMismatch::OutsideDeclaration);
        }
        match (&self.measure, measure) {
            (None, None) => Ok(()),
            (Some(spans), Some(measure)) if spans.fits(measure) => {
                if spans.inside(self.declaration) {
                    Ok(())
                } else {
                    Err(SpansMismatch::OutsideDeclaration)
                }
            }
            (Some(_), Some(_) | None) | (None, Some(_)) => Err(SpansMismatch::Measure),
        }
    }
}

/// Which part of a declaration its spans do not fit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpansMismatch {
    /// The body spans do not have the body's shape.
    Body,
    /// The measure spans do not have the measure's shape, or one of the two
    /// is absent.
    Measure,
    /// The body's or the measure's span lies outside the declaration's.
    OutsideDeclaration,
}

impl fmt::Display for SpansMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Body => f.write_str("the body spans do not fit the body"),
            Self::Measure => f.write_str("the measure spans do not fit the measure"),
            Self::OutsideDeclaration => {
                f.write_str("the body or measure span lies outside the declaration")
            }
        }
    }
}

impl std::error::Error for SpansMismatch {}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_semantic_value::location::ExpressionOwner as Origin;
    use ix_trace_rs::trace;

    /// FR-096-AC-1: one tree resolves every location of a deep body in work
    /// linear in the body's size. Walking each location's ancestry afresh
    /// would visit about `DEPTH * DEPTH / 2` links.
    #[trace("FR-096-AC-1")]
    #[test]
    fn a_tree_visits_each_ancestry_link_once_across_a_deep_body() {
        const DEPTH: usize = 2_000;
        let mut spans = ExpressionSpans::new(Span { start: 0, end: 1 }).unwrap();
        let mut node = spans.root();
        let mut location = Location::root(Origin::Expression);
        let mut locations = Vec::new();
        for _ in 0..DEPTH {
            node = spans.push_child(node, Span { start: 0, end: 1 }).unwrap();
            location = location.child(0);
            locations.push(location.clone());
        }
        for location in &locations {
            assert_eq!(spans.span_at(location), Some(Span { start: 0, end: 1 }));
        }
        let visited = spans.reach.state.lock().unwrap().visited;
        assert!(
            visited <= 2 * DEPTH,
            "{visited} links visited for {DEPTH} nested locations"
        );
        let separately: usize = locations
            .iter()
            .map(|location| {
                let each = spans.clone();
                each.span_at(location);
                let visited = each.reach.state.lock().unwrap().visited;
                visited
            })
            .sum();
        assert!(separately > 100 * DEPTH, "{separately}");
    }

    /// FR-096-AC-1: callers that rebuild locations from the root must not
    /// make the reach cache retain every full path. The cache may retain at
    /// most a linear number of ancestry links in the span tree.
    #[trace("FR-096-AC-1")]
    #[test]
    fn independently_rebuilt_locations_retain_only_linear_ancestry() {
        const DEPTH: usize = 512;
        let mut spans = ExpressionSpans::new(Span { start: 0, end: 1 }).unwrap();
        let mut node = spans.root();
        for _ in 0..DEPTH {
            node = spans.push_child(node, Span { start: 0, end: 1 }).unwrap();
        }

        for depth in (1..=DEPTH).rev() {
            let path = vec![0; depth];
            let location = Location::at(Origin::Expression, &path);
            assert_eq!(spans.span_at(&location), Some(Span { start: 0, end: 1 }));
        }

        let retained_links: usize = spans
            .reach
            .state
            .lock()
            .unwrap()
            .held
            .iter()
            .map(Location::depth)
            .sum();
        assert!(
            retained_links <= DEPTH,
            "reach cache retained {retained_links} path links for {DEPTH} span nodes"
        );
    }

    fn span(start: usize, end: usize) -> Span {
        Span { start, end }
    }

    fn tree(root: Span) -> ExpressionSpans {
        ExpressionSpans::new(root).expect("a forward root span")
    }

    #[test]
    fn a_reversed_span_is_refused() {
        assert_eq!(
            ExpressionSpans::new(span(5, 2)),
            Err(SpanRefusal::Reversed(span(5, 2)))
        );
        let mut spans = tree(span(0, 9));
        assert_eq!(
            spans.push_child(spans.root(), span(4, 3)),
            Err(SpanRefusal::Reversed(span(4, 3)))
        );
    }

    /// Children are pushed in source order: one that starts before its
    /// previous sibling ends is refused, so swapped children cannot be
    /// carried as a tree a path then walks to the wrong node.
    #[test]
    fn a_child_before_its_previous_sibling_is_refused() {
        let mut spans = tree(span(0, 9));
        spans.push_child(spans.root(), span(5, 6)).unwrap();
        assert_eq!(
            spans.push_child(spans.root(), span(2, 3)),
            Err(SpanRefusal::BeforeSibling {
                sibling: span(5, 6),
                child: span(2, 3),
            })
        );
        spans.push_child(spans.root(), span(6, 9)).unwrap();
    }

    #[test]
    fn a_child_outside_its_parent_is_refused() {
        let mut spans = tree(span(2, 5));
        let refused = spans.push_child(spans.root(), span(1, 3));
        assert_eq!(
            refused,
            Err(SpanRefusal::OutsideParent {
                parent: span(2, 5),
                child: span(1, 3),
            })
        );
        assert_eq!(spans.child(spans.root(), 0), None);
    }

    #[test]
    fn a_parent_from_another_tree_is_refused() {
        let mut other = tree(span(0, 9));
        let foreign = other.push_child(other.root(), span(0, 1)).unwrap();
        let mut spans = tree(span(0, 9));
        assert_eq!(
            spans.push_child(foreign, span(0, 1)),
            Err(SpanRefusal::UnknownParent(foreign))
        );
    }

    #[test]
    fn a_path_past_the_tree_reaches_no_span() {
        let mut spans = tree(span(0, 5));
        spans.push_child(spans.root(), span(0, 1)).unwrap();
        assert_eq!(spans.at(&[]), Some(span(0, 5)));
        assert_eq!(spans.at(&[0]), Some(span(0, 1)));
        assert_eq!(spans.at(&[1]), None);
        assert_eq!(spans.at(&[0, 0]), None);
    }

    /// A declaration's spans must have its body's and its measure's shape:
    /// a body span tree missing a node, or a measure span with no measure,
    /// is refused rather than carried to resolve a path to the wrong node.
    #[test]
    fn spans_that_do_not_fit_the_form_are_refused() {
        use crate::{BuiltinType, FunctionDeclaration, TypeForm};

        let declaration = || {
            FunctionDeclaration::new(
                "f",
                Vec::new(),
                TypeForm::builtin(BuiltinType::Boolean, span(0, 0)),
                None,
                Expression::logical_not(Expression::boolean(true)),
            )
        };
        let mut body = tree(span(0, 8));
        body.push_child(body.root(), span(4, 8)).unwrap();

        let outside = DeclarationSpans {
            declaration: span(0, 6),
            body: body.clone(),
            measure: None,
        };
        assert_eq!(
            declaration().with_spans(outside).err(),
            Some(SpansMismatch::OutsideDeclaration)
        );

        let bare = DeclarationSpans {
            declaration: span(0, 8),
            body: tree(span(0, 8)),
            measure: None,
        };
        assert_eq!(
            declaration().with_spans(bare).err(),
            Some(SpansMismatch::Body)
        );
        let stray_measure = DeclarationSpans {
            declaration: span(0, 8),
            body: body.clone(),
            measure: Some(tree(span(0, 1))),
        };
        assert_eq!(
            declaration().with_spans(stray_measure).err(),
            Some(SpansMismatch::Measure)
        );
        let fitting = DeclarationSpans {
            declaration: span(0, 8),
            body,
            measure: None,
        };
        let mut carried = declaration().with_spans(fitting.clone()).unwrap();
        assert_eq!(carried.spans(), Some(&fitting));

        // `body` is public: an edit that changes its shape withholds the
        // spans instead of letting them name the wrong node.
        carried.body = Expression::boolean(true);
        assert_eq!(carried.spans(), None);
    }

    /// A chain far deeper than any recursion would survive is built,
    /// walked, shape-checked and dropped without overflowing the stack.
    #[test]
    fn a_deep_chain_is_walked_and_dropped_without_recursion() {
        const DEPTH: usize = 200_000;
        let mut spans = tree(span(0, DEPTH));
        let mut node = spans.root();
        for _ in 0..DEPTH {
            node = spans.push_child(node, span(0, DEPTH)).unwrap();
        }
        let path = vec![0; DEPTH];
        assert_eq!(spans.at(&path), Some(span(0, DEPTH)));
        assert!(!spans.fits(&Expression::boolean(true)));
    }

    /// `body` read as the one clause of a unit, as an [`ExpressionForm`], and
    /// the unit text its spans index.
    fn read(body: &str) -> (String, crate::ExpressionForm) {
        use crate::syntax::DeclarationForm;
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile p = \"filament.value.complete/v1\";\npre C using p on M::T::op {{ {body} }}\n"
        );
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("binder-spans", "u"),
            "u.native",
            text.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .expect("S1 reads the unit");
        let built = crate::dispatch::build_unit(&parsed).expect("S2 builds the unit");
        let (_, forms) = built.into_parts();
        let Some(DeclarationForm::StateClause(clause)) = forms
            .into_iter()
            .next()
            .map(crate::dispatch::ParsedForm::into_form)
        else {
            panic!("one state clause");
        };
        let form = crate::ExpressionForm {
            expression: clause.body,
            spans: clause.spans.body,
        };
        (text, form)
    }

    /// The text of each binder name token `node` of `spans` declares.
    fn binder_texts(text: &str, spans: &ExpressionSpans, node: SpanId) -> Vec<String> {
        spans
            .binder_spans(node)
            .iter()
            .map(|span| text[span.start..span.end].to_owned())
            .collect()
    }

    /// FR-488-AC-29: a node's binder name tokens stay with it through every
    /// operation that copies spans: `negated`, `conjunction`, `cut`, `subtree`
    /// and `binders_of_nodes`.
    #[test]
    fn binder_spans_survive_subtree_cut_and_join() {
        let (text, fold) = read("fold<I>(a, b in xs: a + b, identity: 0)");
        let (case_text, case) = read("case u { A(x): x; B(y, z): y + z; }");
        let want_fold = ["a", "b"];
        let want_case = ["x", "y", "z"];
        let texts = |text: &str, form: &crate::ExpressionForm, node: SpanId| {
            binder_texts(text, &form.spans, node)
        };
        assert_eq!(texts(&text, &fold, fold.spans.root()), want_fold);
        assert_eq!(texts(&case_text, &case, case.spans.root()), want_case);

        // `binders_of_nodes` indexes by expression node id.
        let by_id = fold
            .spans
            .binders_of_nodes(&fold.expression)
            .expect("spans fit");
        let root_spans = &by_id[fold.expression.root_id().index()];
        let root_texts: Vec<_> = root_spans
            .iter()
            .map(|span| text[span.start..span.end].to_owned())
            .collect();
        assert_eq!(root_texts, want_fold);

        // `cut` with the fold body as a leaf keeps the root's binders.
        let body = fold
            .expression
            .get(fold.expression.root_id())
            .expect("root")
            .node()
            .children()[1];
        let cut = fold
            .spans
            .cut(
                &fold.expression,
                fold.expression.root_id(),
                &BTreeSet::from([body]),
            )
            .expect("cut");
        assert_eq!(binder_texts(&text, &cut, cut.root()), want_fold);

        // `negated` joins the spans under a new root: the form is child 0.
        let negated = fold.clone().negated().expect("negated");
        let child = negated
            .spans
            .child(negated.spans.root(), 0)
            .expect("child 0");
        assert_eq!(binder_texts(&text, &negated.spans, child), want_fold);

        // `conjunction` of both forms, read from one body so they share a source.
        let (both, pair) = read(
            "(fold<I>(a, b in xs: a + b, identity: 0)) and (case u { A(x): x; B(y, z): y + z; })",
        );
        let operands = pair
            .expression
            .get(pair.expression.root_id())
            .expect("root")
            .node()
            .children();
        let parts: Vec<crate::ExpressionForm> = operands
            .into_iter()
            .map(|operand| pair.cut(operand, &BTreeMap::new()).expect("cut"))
            .collect();
        let joined = crate::ExpressionForm::conjunction(parts).expect("conjunction");
        let first = joined.spans.child(joined.spans.root(), 0).expect("child 0");
        let second = joined.spans.child(joined.spans.root(), 1).expect("child 1");
        assert_eq!(binder_texts(&both, &joined.spans, first), want_fold);
        assert_eq!(binder_texts(&both, &joined.spans, second), want_case);

        // `subtree` of a child that holds binders.
        let sub = joined.spans.subtree(second).expect("subtree");
        assert_eq!(binder_texts(&both, &sub, sub.root()), want_case);
    }
}
