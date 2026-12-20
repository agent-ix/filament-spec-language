// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-027 FO-1 and FO-2, PS-6: settling. After a step, each thread it moved
//! or created takes structural moves until it reaches a rest point: into
//! and out of a `sequence`, into the one `case` of a `choice` whose guard is
//! true, through a `repeat`'s guard, body and `exhausted` control with its
//! counter, past a true `check` or to rest at a false one, into an
//! `await`'s `then` after its matched event, and to `end` or `finish`.
//!
//! A guard or `check` reads binders and constants only, through the one
//! clause evaluator, so settling is a function of the state. A guard the
//! evaluator does not decide ends the settling with its finding instead of
//! a rest point, and the step that caused it is not taken.

use crate::context::EvalContext;
use filament_checked::model::protocol::ControlStep;
use std::ops::ControlFlow;

use filament_checked::model::protocol::ProtocolNodeId;

use filament_checked::CheckedBody;
use filament_exact::StorageBox;
use ix_trace_rs::implements;

use super::identity::ThreadPath;
use super::memory::MemoryModel;
use super::program::{Cursor, Rest};
use super::{undetermined, Instance, ProtocolRefusal, ProtocolSystem};
use crate::simulation::expansion::ExpansionStop;
use crate::simulation::model::{ClauseEvaluationVerdict, ModelFinding, ModelSimState};

/// Where a thread's settling ends.
pub(super) enum Settled {
    /// At a rest point.
    Rest(Rest),
    /// At a guard or `check` the evaluator does not decide, as its finding.
    Undecided(Box<ModelFinding>),
}

/// Why a settling stopped: an invariant of the checked protocol broke, or
/// an evaluation stopped. Kept apart so an initial state reports which.
#[derive(Debug)]
pub(super) enum SettleError {
    /// An invariant of the checked protocol broke.
    Refused(ProtocolRefusal),
    /// A guard's evaluation stopped.
    Stopped(ExpansionStop),
}

impl From<ProtocolRefusal> for SettleError {
    fn from(refusal: ProtocolRefusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<ExpansionStop> for SettleError {
    fn from(stop: ExpansionStop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<filament_exact::Stop> for SettleError {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stopped(stop.into())
    }
}

impl From<SettleError> for ExpansionStop {
    fn from(error: SettleError) -> Self {
        match error {
            SettleError::Refused(refusal) => refusal.into(),
            SettleError::Stopped(stop) => stop,
        }
    }
}

/// A guard's value, or the finding of an undecided one.
enum Decision {
    Value(bool),
    Undecided(Box<ModelFinding>),
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    /// FR-730: inspect one decision for the active loop-proof item. The
    /// returned variant value is retained only when the guard takes the
    /// back edge; a false guard still closes a preceding back edge.
    #[implements("FR-1048-AC-4")]
    fn loop_proof_decision(
        &self,
        instance: &mut Instance,
        path: &ThreadPath,
        node: ProtocolNodeId,
        model: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<filament_exact::Value>, ExpansionStop> {
        let Some(target) = self
            .loop_proof_target
            .filter(|target| target.repeat == node)
        else {
            return Ok(None);
        };
        let repeat = self.program.repeat(node).map_err(ExpansionStop::from)?;
        let proof = repeat
            .proof
            .as_ref()
            .ok_or_else(|| ProtocolRefusal::fault("a-loop-proof-target-has-proof"))
            .map_err(ExpansionStop::from)?;
        let frame = self.frame(instance, path, node, ctx)?;
        let evaluation = match proof {
            super::program::LoopProof::Source(proof) => self.evaluate_loop_value(
                match target.kind {
                    super::ProtocolLoopProofKind::Invariant => proof.invariant(),
                    super::ProtocolLoopProofKind::Termination => proof.variant(),
                },
                frame,
                model,
                ctx,
            )?,
            super::program::LoopProof::Package(proof) => self.evaluate_package_loop_value(
                match target.kind {
                    super::ProtocolLoopProofKind::Invariant => &proof.invariant,
                    super::ProtocolLoopProofKind::Termination => &proof.variant,
                },
                frame,
                model,
                ctx,
            )?,
        };
        match target.kind {
            super::ProtocolLoopProofKind::Invariant => {
                match evaluation {
                    Ok(filament_exact::Value::Boolean(true)) => {}
                    Ok(filament_exact::Value::Boolean(false)) => {
                        instance.loop_proof_violation.get_or_insert(
                            super::ProtocolLoopProofViolation {
                                repeat: node,
                                kind: target.kind,
                                failure: super::ProtocolLoopProofFailure::InvariantFalse,
                            },
                        );
                    }
                    Ok(_) => {
                        return Err(
                            ProtocolRefusal::fault("a-checked-loop-invariant-is-boolean").into(),
                        );
                    }
                    Err(failure) => {
                        instance.loop_proof_violation.get_or_insert(
                            super::ProtocolLoopProofViolation {
                                repeat: node,
                                kind: target.kind,
                                failure,
                            },
                        );
                    }
                }
                Ok(None)
            }
            super::ProtocolLoopProofKind::Termination => {
                let value = match evaluation {
                    Ok(value) => value,
                    Err(failure) => {
                        instance.loop_proof_violation.get_or_insert(
                            super::ProtocolLoopProofViolation {
                                repeat: node,
                                kind: target.kind,
                                failure,
                            },
                        );
                        return Ok(None);
                    }
                };
                let variant_type = match proof {
                    super::program::LoopProof::Source(proof) => proof.variant().root().value_type(),
                    super::program::LoopProof::Package(proof) => proof.variant.value_type(),
                };
                if let Some(previous) = instance.loop_variants.get(&(node, path.clone())) {
                    match super::compare_loop_variants(
                        previous,
                        &value,
                        variant_type,
                        self.model.value_typing(),
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .map_err(ExpansionStop::from_stop)?
                    {
                        Some(std::cmp::Ordering::Greater) => {}
                        Some(_) => {
                            instance.loop_proof_violation.get_or_insert(
                                super::ProtocolLoopProofViolation {
                                    repeat: node,
                                    kind: target.kind,
                                    failure: super::ProtocolLoopProofFailure::VariantDidNotDecrease,
                                },
                            );
                        }
                        None => {
                            return Err(ProtocolRefusal::fault(
                                "checked-loop-variant-values-have-the-checked-order",
                            )
                            .into());
                        }
                    }
                    if !super::loop_variant_floor_holds(
                        previous,
                        variant_type,
                        self.model.value_typing(),
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .map_err(ExpansionStop::from_stop)?
                    {
                        instance.loop_proof_violation.get_or_insert(
                            super::ProtocolLoopProofViolation {
                                repeat: node,
                                kind: target.kind,
                                failure: super::ProtocolLoopProofFailure::VariantBelowFloor,
                            },
                        );
                    }
                }
                Ok(Some(value))
            }
        }
    }

    /// FO-1: the structural moves of the thread `path` of `instance` from
    /// `cursor` until a rest point, with the `repeat` counters it enters,
    /// advances and leaves written to `instance`. `model` is the state the
    /// guards are evaluated at; they read no model state (FO-2).
    #[implements("FR-206-AC-1", "FR-206-AC-5")]
    #[implements("FR-941-AC-16")]
    pub(super) fn settle(
        &self,
        instance: &mut Instance,
        path: &ThreadPath,
        mut cursor: Cursor,
        model: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Settled, SettleError> {
        // Each move enters a child, leaves a node for its parent's
        // continuation or passes a `repeat`'s guard. A `repeat` body takes a
        // step on every cycle (PS-6), so a settling passes each control at
        // most twice per `repeat` it re-enters, and every `repeat` it
        // re-enters it re-enters once.
        let limit = self
            .program
            .controls
            .len()
            .saturating_add(1)
            .saturating_mul(6);
        for _ in 0..limit {
            cursor = match cursor {
                Cursor::Enter(node) => match self.program.control(node)?.step {
                    ControlStep::Sequence => match self.program.control(node)?.children.first() {
                        Some(first) => Cursor::Enter(*first),
                        None => Cursor::Exit(node),
                    },
                    ControlStep::Branch | ControlStep::Case => {
                        match self.program.control(node)?.children[..] {
                            [body] => Cursor::Enter(body),
                            _ => return Err(ProtocolRefusal::fault("a-label-has-one-body").into()),
                        }
                    }
                    ControlStep::Parallel => return Ok(Settled::Rest(Rest::Fork(node))),
                    ControlStep::Attempt
                    | ControlStep::Send
                    | ControlStep::Receive
                    | ControlStep::Event
                    | ControlStep::Fence => return Ok(Settled::Rest(Rest::Node(node))),
                    ControlStep::Finish => return Ok(Settled::Rest(Rest::Finish)),
                    ControlStep::CompensationTemplate => {
                        return Err(
                            ProtocolRefusal::fault("a-template-is-not-in-the-run-tree").into()
                        );
                    }
                    ControlStep::Await => return Ok(Settled::Rest(Rest::Await(node))),
                    ControlStep::Check => {
                        let decision = if let Some(condition) = self.program.checks.get(&node) {
                            self.decide(instance, path, node, condition, model, ctx)?
                        } else {
                            let frame = self.frame(instance, path, node, ctx)?;
                            match self
                                .evaluate_package_control(node, frame, model, ctx)?
                                .ok_or_else(|| ProtocolRefusal::fault("a-check-has-a-condition"))?
                            {
                                ClauseEvaluationVerdict::True => Decision::Value(true),
                                ClauseEvaluationVerdict::False => Decision::Value(false),
                                ClauseEvaluationVerdict::Undecided(outcome) => Decision::Undecided(
                                    Box::new(undetermined(self.program.text(node)?, outcome)),
                                ),
                            }
                        };
                        match decision {
                            Decision::Value(true) => Cursor::Exit(node),
                            Decision::Value(false) => return Ok(Settled::Rest(Rest::Check(node))),
                            Decision::Undecided(finding) => return Ok(Settled::Undecided(finding)),
                        }
                    }
                    ControlStep::Choice => {
                        let cases = self
                            .program
                            .choices
                            .get(&node)
                            .ok_or_else(|| ProtocolRefusal::fault("a-choice-has-cases"))?;
                        let mut entered = None;
                        for (case, guard) in cases {
                            #[cfg(feature = "test-support")]
                            {
                                use crate::simulation::model::finite_replay_probe::{
                                    visit, ReplayWorkEvent,
                                };
                                visit(&self.model, ReplayWorkEvent::Guard);
                            }
                            let decision = match guard {
                                super::program::ChoiceGuard::Source(guard) => {
                                    self.decide(instance, path, node, guard, model, ctx)?
                                }
                                super::program::ChoiceGuard::Package(slot) => {
                                    let frame = self.frame(instance, path, node, ctx)?;
                                    match self.evaluate_package_slot(slot, frame, model, ctx)? {
                                        ClauseEvaluationVerdict::True => Decision::Value(true),
                                        ClauseEvaluationVerdict::False => Decision::Value(false),
                                        ClauseEvaluationVerdict::Undecided(outcome) => {
                                            Decision::Undecided(Box::new(undetermined(
                                                self.program.text(node)?,
                                                outcome,
                                            )))
                                        }
                                    }
                                }
                            };
                            match decision {
                                Decision::Value(true) => {
                                    if entered.replace(*case).is_some() {
                                        return Err(ProtocolRefusal::fault(
                                            "choice-guards-are-exclusive",
                                        )
                                        .into());
                                    }
                                }
                                Decision::Value(false) => {}
                                Decision::Undecided(finding) => {
                                    return Ok(Settled::Undecided(finding));
                                }
                            }
                        }
                        Cursor::Enter(entered.ok_or_else(|| {
                            ProtocolRefusal::fault("choice-guards-are-exhaustive")
                        })?)
                    }
                    ControlStep::Repeat => {
                        let repeat = self.program.repeat(node)?;
                        instance.loop_variants.remove(&(node, path.clone()));
                        if repeat.max.is_some() {
                            instance
                                .counters
                                .insert((node, path.clone()), u64::from(repeat.post_test));
                        }
                        if repeat.post_test {
                            Cursor::Enter(repeat.body)
                        } else {
                            Cursor::Guard(node)
                        }
                    }
                },
                Cursor::Guard(node) => {
                    let repeat = self.program.repeat(node)?;
                    let variant = self.loop_proof_decision(instance, path, node, model, ctx)?;
                    let decision = match &repeat.guard {
                        super::program::LoopGuard::Source(guard) => {
                            self.decide(instance, path, node, guard, model, ctx)?
                        }
                        super::program::LoopGuard::Package => {
                            let frame = self.frame(instance, path, node, ctx)?;
                            match self
                                .evaluate_package_control(node, frame, model, ctx)?
                                .ok_or_else(|| {
                                    ProtocolRefusal::fault("a-package-repeat-has-a-guard")
                                })? {
                                ClauseEvaluationVerdict::True => Decision::Value(true),
                                ClauseEvaluationVerdict::False => Decision::Value(false),
                                ClauseEvaluationVerdict::Undecided(outcome) => Decision::Undecided(
                                    Box::new(undetermined(self.program.text(node)?, outcome)),
                                ),
                            }
                        }
                    };
                    match decision {
                        Decision::Undecided(finding) => return Ok(Settled::Undecided(finding)),
                        Decision::Value(false) => {
                            instance.loop_variants.remove(&(node, path.clone()));
                            Cursor::Exit(node)
                        }
                        Decision::Value(true) => {
                            if let Some(value) = variant {
                                instance.loop_variants.insert(
                                    (node, path.clone()),
                                    StorageBox::admitted(value, ctx.bounds(), ctx.builder())?,
                                );
                            }
                            match repeat.max {
                                None => Cursor::Enter(repeat.body),
                                Some(max) => {
                                    let counter = instance
                                        .counters
                                        .get_mut(&(node, path.clone()))
                                        .ok_or_else(|| {
                                            ProtocolRefusal::fault("a-bounded-repeat-has-a-counter")
                                        })?;
                                    if *counter < max {
                                        *counter = counter.saturating_add(1);
                                        Cursor::Enter(repeat.body)
                                    } else {
                                        // With no `exhausted` control, a guard
                                        // true at the maximum leaves the repeat.
                                        repeat.exhausted.map_or(Cursor::Exit(node), Cursor::Enter)
                                    }
                                }
                            }
                        }
                    }
                }
                Cursor::Exit(node) => {
                    if self.program.control(node)?.step == ControlStep::Repeat {
                        instance.counters.remove(&(node, path.clone()));
                        instance.loop_variants.remove(&(node, path.clone()));
                    }
                    match self.program.continue_after(node)? {
                        ControlFlow::Break(rest) => return Ok(Settled::Rest(rest)),
                        ControlFlow::Continue(cursor) => cursor,
                    }
                }
            };
        }
        Err(ProtocolRefusal::fault("settling-reaches-a-rest-point").into())
    }

    /// The value of the guard or condition `body` of `node`, read by the
    /// thread `path` over the binders it sees (FO-2).
    fn decide(
        &self,
        instance: &Instance,
        path: &ThreadPath,
        node: ProtocolNodeId,
        body: &CheckedBody,
        model: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Decision, ExpansionStop> {
        let frame = self.frame(instance, path, node, ctx)?;
        Ok(match self.evaluate(body, frame, model, ctx)? {
            ClauseEvaluationVerdict::True => Decision::Value(true),
            ClauseEvaluationVerdict::False => Decision::Value(false),
            ClauseEvaluationVerdict::Undecided(outcome) => {
                Decision::Undecided(Box::new(undetermined(self.program.text(node)?, outcome)))
            }
        })
    }
}
