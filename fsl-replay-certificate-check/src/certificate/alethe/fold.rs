// SPDX-License-Identifier: AGPL-3.0-or-later
//! One heap-stack driver for the walks over a [`Term`] or an S-expression
//! (ADR-030 D-1.2, FR-356-AC-5).
//!
//! A [`Fold`] says what to do on entering a node, which child to visit next
//! and what a node returns once its children have returned. [`run`] keeps the
//! frames of the nodes in progress on a heap stack, so no input nests deeply
//! enough to overflow the native stack.

use ix_trace_rs::implements;

/// What entering a node gives: its result when it has no children to visit,
/// or the frame to continue from.
pub(super) enum Entered<F, R> {
    Leaf(R),
    Node(F),
}

/// What a frame does next.
pub(super) enum Advance<N, R> {
    /// Visit this child, then call `advance` again with its result.
    Descend(N),
    /// The node is finished with this result.
    Return(R),
}

/// A walk over a tree whose nodes are `Node`.
pub(super) trait Fold<'t> {
    type Node: Copy;
    type Frame;
    type Out;

    /// Enter `node`.
    fn enter(&mut self, node: Self::Node) -> Entered<Self::Frame, Self::Out>;

    /// Continue `frame`: `child` is `None` on the first call and the result
    /// of the child last descended into afterwards.
    fn advance(
        &mut self,
        frame: &mut Self::Frame,
        child: Option<Self::Out>,
    ) -> Advance<Self::Node, Self::Out>;
}

/// Walk from `root`, depth first and in order, and return the root's result.
#[implements("FR-356-AC-5")]
pub(super) fn run<'t, M: Fold<'t>>(machine: &mut M, root: M::Node) -> M::Out {
    let mut stack: Vec<M::Frame> = Vec::new();
    let mut entering = Some(root);
    let mut returned: Option<M::Out> = None;
    loop {
        if let Some(node) = entering.take() {
            match machine.enter(node) {
                Entered::Leaf(out) => returned = Some(out),
                Entered::Node(mut frame) => match machine.advance(&mut frame, None) {
                    Advance::Descend(child) => {
                        stack.push(frame);
                        entering = Some(child);
                        continue;
                    }
                    Advance::Return(out) => returned = Some(out),
                },
            }
        }
        let Some(out) = returned.take() else {
            unreachable!("a walk step either descends or returns");
        };
        let Some(frame) = stack.last_mut() else {
            return out;
        };
        match machine.advance(frame, Some(out)) {
            Advance::Descend(child) => entering = Some(child),
            Advance::Return(out) => {
                stack.pop();
                returned = Some(out);
            }
        }
    }
}
