// SPDX-License-Identifier: AGPL-3.0-or-later
//! A typed transition product shared by the syntax emitters.

use crate::term::{BlockId, BoundId, CallId, Slot};

/// One named execution lane and its original operation order.
#[derive(Debug)]
pub struct Lane {
    pub(crate) state: Slot,
    pub(crate) image: Slot,
    pub(crate) history: Slot,
    pub(crate) environment: Slot,
    pub(crate) cursor: Slot,
    pub(crate) operations: Box<[CallId]>,
}

impl Lane {
    /// The current state slot.
    pub const fn state(&self) -> Slot {
        self.state
    }
    /// The separately typed observed image.
    pub const fn image(&self) -> Slot {
        self.image
    }
    /// The trace history.
    pub const fn history(&self) -> Slot {
        self.history
    }
    /// The lane-local environment.
    pub const fn environment(&self) -> Slot {
        self.environment
    }
    /// The execution cursor.
    pub const fn cursor(&self) -> Slot {
        self.cursor
    }
    /// The original ordered invocation members for this lane.
    pub fn operations(&self) -> &[CallId] {
        &self.operations
    }
}

/// A product before its typed blocks and original invocation census are joined.
pub struct ProductDraft {
    /// Ordered independent execution lanes.
    pub lanes: Box<[Lane]>,
    /// The initial-state block.
    pub initial: BlockId,
    /// Ordered transition choice blocks.
    pub choices: Box<[BlockId]>,
    /// The original observation slots.
    pub captures: Box<[Slot]>,
    /// The selected monitor block.
    pub monitor: BlockId,
    /// The completeness or closure block.
    pub closure: BlockId,
    /// The original mandatory goal blocks.
    pub goals: Box<[BlockId]>,
    /// The original bound on this transition product.
    pub bound: BoundId,
}

/// A transition product admitted into a single checked program.
#[derive(Debug)]
pub struct Product {
    pub(crate) lanes: Box<[Lane]>,
    pub(crate) initial: BlockId,
    pub(crate) choices: Box<[BlockId]>,
    pub(crate) captures: Box<[Slot]>,
    pub(crate) monitor: BlockId,
    pub(crate) closure: BlockId,
    pub(crate) goals: Box<[BlockId]>,
    pub(crate) bound: BoundId,
}

impl Product {
    /// Ordered independent execution lanes.
    pub fn lanes(&self) -> &[Lane] {
        &self.lanes
    }
    /// The original initialization block.
    pub const fn initial(&self) -> BlockId {
        self.initial
    }
    /// The applicable transition choices.
    pub fn choices(&self) -> &[BlockId] {
        &self.choices
    }
    /// The declared trace observation slots.
    pub fn captures(&self) -> &[Slot] {
        &self.captures
    }
    /// The original monitor block.
    pub const fn monitor(&self) -> BlockId {
        self.monitor
    }
    /// The separate completeness or closure block.
    pub const fn closure(&self) -> BlockId {
        self.closure
    }
    /// The mandatory goals in order.
    pub fn goals(&self) -> &[BlockId] {
        &self.goals
    }
    /// The original transition bound.
    pub const fn bound(&self) -> BoundId {
        self.bound
    }
}
