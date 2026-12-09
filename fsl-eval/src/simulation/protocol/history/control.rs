// SPDX-License-Identifier: AGPL-3.0-or-later
//! Diagnostic structural cursor over the original checked native program.

use ix_trace_rs::implements;

use std::collections::BTreeMap;
use std::ops::ControlFlow;

use filament_checked::model::protocol::ProtocolNodeId;
use fsl_foundation::budget::DiagnosticBudget;
use fsl_semantics::source::ControlStep;

use super::admission::ProjectionStop;
use crate::simulation::protocol::program::{Cursor, Program, Rest};
use crate::simulation::protocol::ProtocolRefusal;

/// A suspension point whose data/guard the joint context driver must produce.
/// No Boolean, unavailable producer or queue entry is guessed here.
#[derive(Clone, Copy)]
pub(super) enum Action {
    Producer(ProtocolNodeId),
    Fork(ProtocolNodeId),
    Await(ProtocolNodeId),
    Check(ProtocolNodeId),
    Choice(ProtocolNodeId),
    RepeatGuard(ProtocolNodeId),
    Compensation { template: usize, retry: bool },
    Finish,
    End,
}

/// One thread's cursor and its native bounded-repeat counters. A new forked
/// child has a fresh instance of this type, while its binder roots are copied
/// separately. A whole configuration copy preserves these counters.
pub(super) struct Control {
    cursor: Cursor,
    compensation: Option<Rest>,
    counters: BTreeMap<ProtocolNodeId, u64>,
    message_ordinals: BTreeMap<ProtocolNodeId, u64>,
    effect_ordinals: BTreeMap<ProtocolNodeId, u64>,
}

pub(super) enum ControlStop {
    Admission(ProjectionStop),
    Native(ProtocolRefusal),
}

impl From<ProjectionStop> for ControlStop {
    fn from(stop: ProjectionStop) -> Self {
        Self::Admission(stop)
    }
}
impl From<ProtocolRefusal> for ControlStop {
    fn from(stop: ProtocolRefusal) -> Self {
        Self::Native(stop)
    }
}

impl Control {
    pub(super) fn new(root: ProtocolNodeId) -> Self {
        Self {
            cursor: Cursor::Enter(root),
            compensation: None,
            counters: BTreeMap::new(),
            message_ordinals: BTreeMap::new(),
            effect_ordinals: BTreeMap::new(),
        }
    }

    /// The original CP-3 thread suspends at its native template, not at an
    /// authored run-tree node. The ordinary run cursor is never consumed.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn new_compensation(root: ProtocolNodeId, template: usize) -> Self {
        let mut control = Self::new(root);
        control.compensation = Some(Rest::Compensate(template));
        control
    }

    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn retry_compensation(&mut self, template: usize) {
        self.compensation = Some(Rest::Retry(template));
    }

    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let entries = self
            .counters
            .len()
            .checked_add(self.message_ordinals.len())
            .and_then(|n| n.checked_add(self.effect_ordinals.len()))
            .ok_or_else(super::driver::overflow)?;
        super::driver::work(owner, entries)?;
        let bytes = u64::try_from(entries)
            .ok()
            .and_then(|n| n.checked_mul(256 + 8 + 8))
            .and_then(|n| n.checked_add(3 * 256))
            .ok_or_else(super::driver::overflow)?;
        owner.retain(bytes).map_err(ProjectionStop::Owned)?;
        Ok(Self {
            cursor: self.cursor,
            compensation: self.compensation,
            counters: self.counters.clone(),
            message_ordinals: self.message_ordinals.clone(),
            effect_ordinals: self.effect_ordinals.clone(),
        })
    }

    /// Proof comparison only; no native counter or cursor is rewritten.
    /// Opaque message counters are omitted only after the queue/native label
    /// owner establishes the corresponding unread, nonpending FIFO projection.
    pub(super) fn same_position(
        &self,
        other: &Self,
        keep_messages: bool,
        owner: &DiagnosticBudget,
    ) -> Result<bool, ProjectionStop> {
        super::driver::work(owner, 1)?;
        if self.compensation != other.compensation {
            return Ok(false);
        }
        let cursor = match (self.cursor, other.cursor) {
            (Cursor::Enter(left), Cursor::Enter(right))
            | (Cursor::Exit(left), Cursor::Exit(right))
            | (Cursor::Guard(left), Cursor::Guard(right)) => left == right,
            _ => false,
        };
        if !cursor {
            return Ok(false);
        }
        for (left, right) in [
            (&self.counters, &other.counters),
            (&self.effect_ordinals, &other.effect_ordinals),
        ] {
            super::driver::work(
                owner,
                left.len()
                    .checked_add(right.len())
                    .ok_or_else(super::driver::overflow)?,
            )?;
            if left != right {
                return Ok(false);
            }
        }
        if keep_messages {
            super::driver::work(
                owner,
                self.message_ordinals
                    .len()
                    .checked_add(other.message_ordinals.len())
                    .ok_or_else(super::driver::overflow)?,
            )?;
            if self.message_ordinals != other.message_ordinals {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Exit and guard positions have not yet consumed their actual frame.
    /// Reader retirement waits until that native continuation is selected.
    pub(super) fn rest(&self, program: &Program<'_>) -> Result<Option<Rest>, ProtocolRefusal> {
        if let Some(rest) = self.compensation {
            return Ok(Some(rest));
        }
        let Cursor::Enter(node) = self.cursor else {
            return Ok(None);
        };
        Ok(Some(match program.control(node)?.step {
            ControlStep::Parallel => Rest::Fork(node),
            ControlStep::Await => Rest::Await(node),
            ControlStep::Check => Rest::Check(node),
            ControlStep::Finish => Rest::Finish,
            _ => Rest::Node(node),
        }))
    }

    /// Query the next actual native suspension through the SAME original
    /// structural cursor kernel on a funded temporary copy. Guard/choice/check
    /// actions remain undecided here; their real evaluator must select them.
    /// No runtime/diagnostic ordinal or original control counter is advanced.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn scope_rest(
        &self,
        program: &Program<'_>,
        owner: &DiagnosticBudget,
    ) -> Result<Option<Rest>, ControlStop> {
        let mut cursor = self.copy(owner)?;
        Ok(match cursor.next(program, owner)? {
            Action::Producer(node) => Some(Rest::Node(node)),
            Action::Fork(node) => Some(Rest::Fork(node)),
            Action::Await(node) => Some(Rest::Await(node)),
            Action::Compensation {
                template,
                retry: false,
            } => Some(Rest::Compensate(template)),
            Action::Compensation {
                template,
                retry: true,
            } => Some(Rest::Retry(template)),
            Action::Finish => Some(Rest::Finish),
            Action::End => Some(Rest::End),
            Action::Check(_) | Action::Choice(_) | Action::RepeatGuard(_) => None,
        })
    }

    pub(super) fn clear_counters(
        &mut self,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        let entries = self
            .counters
            .len()
            .checked_add(self.message_ordinals.len())
            .and_then(|n| n.checked_add(self.effect_ordinals.len()))
            .ok_or_else(super::driver::overflow)?;
        super::driver::work(owner, entries)?;
        self.counters.clear();
        self.message_ordinals.clear();
        self.effect_ordinals.clear();
        Ok(())
    }

    pub(super) fn message_ordinal(
        &self,
        node: ProtocolNodeId,
        owner: &DiagnosticBudget,
    ) -> Result<u64, ProjectionStop> {
        ordinal(&self.message_ordinals, node, owner)
    }

    pub(super) fn effect_ordinal(
        &self,
        node: ProtocolNodeId,
        owner: &DiagnosticBudget,
    ) -> Result<u64, ProjectionStop> {
        ordinal(&self.effect_ordinals, node, owner)
    }

    pub(super) fn advance_message(
        &mut self,
        node: ProtocolNodeId,
        expected: u64,
        owner: &DiagnosticBudget,
    ) -> Result<(), ControlStop> {
        // Completing an original pending occurrence writes ITS following
        // ordinal. The path may have been retired/reused since that send was
        // frozen, so its current counter need not equal the old occurrence.
        let next = expected
            .checked_add(1)
            .ok_or_else(|| ProtocolRefusal::fault("a-message-ordinal-does-not-overflow"))?;
        super::driver::work(
            owner,
            self.message_ordinals
                .len()
                .saturating_add(1)
                .saturating_mul(2),
        )?;
        if !self.message_ordinals.contains_key(&node) {
            owner.retain(256 + 8 + 8).map_err(ProjectionStop::Owned)?;
        }
        self.message_ordinals.insert(node, next);
        Ok(())
    }

    pub(super) fn advance_effect(
        &mut self,
        node: ProtocolNodeId,
        expected: u64,
        owner: &DiagnosticBudget,
    ) -> Result<(), ControlStop> {
        advance(
            &mut self.effect_ordinals,
            node,
            expected,
            "a-business-effect-ordinal-does-not-overflow",
            owner,
        )
    }

    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn next(
        &mut self,
        program: &Program<'_>,
        owner: &DiagnosticBudget,
    ) -> Result<Action, ControlStop> {
        if let Some(rest) = self.compensation {
            super::driver::work(owner, 1)?;
            return match rest {
                Rest::Compensate(template) => Ok(Action::Compensation {
                    template,
                    retry: false,
                }),
                Rest::Retry(template) => Ok(Action::Compensation {
                    template,
                    retry: true,
                }),
                _ => {
                    Err(ProtocolRefusal::fault("a-compensation-cursor-has-its-native-rest").into())
                }
            };
        }
        loop {
            // Every structural revisit is owned by the request, independently
            // of the one candidate counter of the enclosing expansion.
            super::driver::work(owner, program.controls.len().saturating_add(1))?;
            self.cursor = match self.cursor {
                Cursor::Enter(node) => match program.control(node)?.step {
                    ControlStep::Sequence => program
                        .control(node)?
                        .children
                        .first()
                        .map_or(Cursor::Exit(node), |child| Cursor::Enter(*child)),
                    ControlStep::Branch | ControlStep::Case => {
                        match program.control(node)?.children.as_slice() {
                            [body] => Cursor::Enter(*body),
                            _ => return Err(ProtocolRefusal::fault("a-label-has-one-body").into()),
                        }
                    }
                    ControlStep::Parallel => return Ok(Action::Fork(node)),
                    ControlStep::Attempt
                    | ControlStep::Event
                    | ControlStep::Send
                    | ControlStep::Receive
                    | ControlStep::Fence => return Ok(Action::Producer(node)),
                    ControlStep::Await => return Ok(Action::Await(node)),
                    ControlStep::Check => return Ok(Action::Check(node)),
                    ControlStep::Choice => return Ok(Action::Choice(node)),
                    ControlStep::Repeat => {
                        let repeat = program.repeat(node)?;
                        if repeat.max.is_some() {
                            if !self.counters.contains_key(&node) {
                                owner.retain(256 + 8 + 8).map_err(ProjectionStop::Owned)?;
                            }
                            self.counters.insert(node, u64::from(repeat.post_test));
                        }
                        if repeat.post_test {
                            Cursor::Enter(repeat.body)
                        } else {
                            Cursor::Guard(node)
                        }
                    }
                    ControlStep::Finish => return Ok(Action::Finish),
                    ControlStep::CompensateTemplate => {
                        return Err(
                            ProtocolRefusal::fault("a-template-is-not-in-the-run-tree").into()
                        )
                    }
                    ControlStep::Unstepped(_) => {
                        return Err(ProtocolRefusal::fault("a-stepped-construct-is-admitted").into())
                    }
                },
                Cursor::Guard(node) => return Ok(Action::RepeatGuard(node)),
                Cursor::Exit(node) => {
                    if program.control(node)?.step == ControlStep::Repeat {
                        self.counters.remove(&node);
                    }
                    match program.continue_after(node)? {
                        ControlFlow::Continue(cursor) => cursor,
                        ControlFlow::Break(Rest::Finish) => return Ok(Action::Finish),
                        ControlFlow::Break(Rest::End) => return Ok(Action::End),
                        ControlFlow::Break(_) => {
                            return Err(ProtocolRefusal::fault(
                                "structural-exit-selects-a-native-continuation",
                            )
                            .into())
                        }
                    }
                }
            };
        }
    }

    /// Admission and exhaustive rejection both leave the producer's static
    /// position. The driver separately binds the actual production or rejects
    /// the current occurrence; rejection supplies neither a value nor a barrier.
    pub(super) fn after_producer(&mut self, node: ProtocolNodeId) {
        self.cursor = Cursor::Exit(node);
    }

    pub(super) fn enter(&mut self, node: ProtocolNodeId) {
        self.cursor = Cursor::Enter(node);
    }

    pub(super) fn select_choice(
        &mut self,
        selected: &[ProtocolNodeId],
    ) -> Result<(), ProtocolRefusal> {
        self.cursor = match selected {
            [case] => Cursor::Enter(*case),
            [] => return Err(ProtocolRefusal::fault("choice-guards-are-exhaustive")),
            _ => return Err(ProtocolRefusal::fault("choice-guards-are-exclusive")),
        };
        Ok(())
    }

    pub(super) fn repeat_guard(
        &mut self,
        node: ProtocolNodeId,
        admitted: bool,
        program: &Program<'_>,
        owner: &DiagnosticBudget,
    ) -> Result<(), ControlStop> {
        super::driver::work(owner, program.controls.len().saturating_add(1))?;
        let repeat = program.repeat(node)?;
        self.cursor = if !admitted {
            Cursor::Exit(node)
        } else if let Some(max) = repeat.max {
            let counter = self
                .counters
                .get_mut(&node)
                .ok_or_else(|| ProtocolRefusal::fault("a-bounded-repeat-has-a-counter"))?;
            if *counter < max {
                *counter += 1;
                Cursor::Enter(repeat.body)
            } else {
                repeat.exhausted.map_or(Cursor::Exit(node), Cursor::Enter)
            }
        } else {
            // As in the native cursor, an unbounded repeat has no numerical
            // iteration counter. Work/cancellation remain finite owner limits.
            Cursor::Enter(repeat.body)
        };
        Ok(())
    }
}

fn ordinal(
    counters: &BTreeMap<ProtocolNodeId, u64>,
    node: ProtocolNodeId,
    owner: &DiagnosticBudget,
) -> Result<u64, ProjectionStop> {
    super::driver::work(owner, counters.len().saturating_add(1))?;
    Ok(counters.get(&node).copied().unwrap_or(0))
}

fn advance(
    counters: &mut BTreeMap<ProtocolNodeId, u64>,
    node: ProtocolNodeId,
    expected: u64,
    overflow: &'static str,
    owner: &DiagnosticBudget,
) -> Result<(), ControlStop> {
    let current = ordinal(counters, node, owner)?;
    if current != expected {
        return Err(ProtocolRefusal::fault("an-occurrence-counter-is-current").into());
    }
    let next = current
        .checked_add(1)
        .ok_or_else(|| ProtocolRefusal::fault(overflow))?;
    super::driver::work(owner, counters.len().saturating_add(1).saturating_mul(2))?;
    if !counters.contains_key(&node) {
        owner.retain(256 + 8 + 8).map_err(ProjectionStop::Owned)?;
    }
    counters.insert(node, next);
    Ok(())
}
