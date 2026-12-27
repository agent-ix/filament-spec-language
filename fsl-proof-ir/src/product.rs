// SPDX-License-Identifier: AGPL-3.0-or-later
//! A typed transition product shared by the syntax emitters.

use filament_contract_model::{CheckedTerm, RequirementItemRow};
use filament_exact::Bounds;
use ix_trace_rs::implements;

use crate::rule::RuleKind;
use crate::term::{
    BlockId, BoundId, CallId, Diagnostic, DiagnosticCode, Occurrence, ProofRefusal, Slot,
};

/// The original checked term and scope a transition product must lower.
#[derive(Clone, Copy, Debug)]
pub struct ProductSubject<'a> {
    original: Occurrence<'a>,
    requirement: &'a RequirementItemRow,
    rule: RuleKind,
}

impl<'a> ProductSubject<'a> {
    /// Read the original admitted product requirement and retain its exact
    /// occurrence, ordered term and scope for the product lowerer.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn from_checked(
        original: Occurrence<'a>,
        requirement: &'a RequirementItemRow,
        rule: RuleKind,
        bounds: &Bounds,
    ) -> Result<Self, ProofRefusal<'a>> {
        let requirement = crate::term::admit_requirement(requirement, original, bounds)?;
        if !rule.requires_product() || !crate::term::checked_rule(rule, original, Some(requirement))
        {
            return Err(Diagnostic::at(DiagnosticCode::InvalidProgram, original).into());
        }
        Ok(Self {
            original,
            requirement,
            rule,
        })
    }

    /// The original occurrence of this product.
    pub const fn original(self) -> Occurrence<'a> {
        self.original
    }

    /// The original requirement, including its scope.
    pub const fn requirement(self) -> &'a RequirementItemRow {
        self.requirement
    }

    /// The checked rule this product owes.
    pub const fn rule(self) -> RuleKind {
        self.rule
    }

    /// The original typed product, retaining the original term order.
    pub const fn term(self) -> &'a CheckedTerm {
        &self.original.original().body
    }
}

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
pub struct Product<'a> {
    pub(crate) subject: ProductSubject<'a>,
    pub(crate) lanes: Box<[Lane]>,
    pub(crate) initial: BlockId,
    pub(crate) choices: Box<[BlockId]>,
    pub(crate) captures: Box<[Slot]>,
    pub(crate) monitor: BlockId,
    pub(crate) closure: BlockId,
    pub(crate) goals: Box<[BlockId]>,
    pub(crate) bound: BoundId,
}

impl<'a> Product<'a> {
    /// The exact checked subject from which this product was lowered.
    pub const fn subject(&self) -> ProductSubject<'a> {
        self.subject
    }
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
