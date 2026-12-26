// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower a checked expression without using the host stack.

use std::collections::HashMap;

use filament_checked::node::{Arithmetic, Connective, NodeKind, Slot};
use filament_checked::CheckedNode;
use filament_eval::UntranslatableConstruct;
use filament_exact::{Value, ValueType};
use fsl_eval::execution::coverage::OutsideCoverage;
use fsl_eval::execution::{PrepareFailure, PrepareSteps};
use ix_trace_rs::implements;

use crate::analysis::analysis;
use crate::builder::{fault, Builder};
use crate::{
    BlockId, Edge, Function, Instr, KernelOp, OpId, Operation, Rep, Repr, SlotId, Terminator,
};

/// A refusal to lower one body, or a stop of the shared prepare operation.
pub enum BodyFailure {
    /// The body uses a construct outside the plan's coverage.
    Outside(OutsideCoverage),
    /// A caller limit, cancellation or invariant failure stopped preparation.
    Prepare(PrepareFailure),
}

impl From<PrepareFailure> for BodyFailure {
    fn from(failure: PrepareFailure) -> Self {
        Self::Prepare(failure)
    }
}

/// Lower a checked body with parameters already assigned their representations.
///
/// # Errors
/// Returns the checked location of an outside construct or the shared
/// preparation failure. Stops discard operations generated for this body.
#[implements("FR-560-AC-9")]
pub fn lower_body<'g>(
    body: CheckedNode<'g>,
    params: &[Option<Rep>],
    result: Rep,
    ops: &mut Vec<Operation<KernelOp<'g>>>,
    meter: &mut PrepareSteps<'_>,
) -> Result<Function, BodyFailure> {
    let mut builder = Builder::new();
    let params = params
        .iter()
        .map(|rep| rep.map(|rep| builder.allocate(rep)))
        .collect::<Vec<_>>();
    let locals = params
        .iter()
        .enumerate()
        .filter_map(|(index, slot)| slot.map(|slot| (index, slot)))
        .collect();
    let checkpoint = ops.len();
    let lowered = Lower {
        builder,
        locals,
        ops,
        meter,
        work: Vec::new(),
        values: Vec::new(),
    }
    .run(body, params, result);
    if lowered.is_err() {
        ops.truncate(checkpoint);
    }
    lowered
}

enum Work<'g> {
    Visit(CheckedNode<'g>),
    Bind {
        local: Slot,
        body: CheckedNode<'g>,
    },
    Restore {
        local: Slot,
        old: Option<SlotId>,
    },
    Select {
        owner: CheckedNode<'g>,
        yes: CheckedNode<'g>,
        no: CheckedNode<'g>,
    },
    SelectOtherwise {
        owner: CheckedNode<'g>,
        body: CheckedNode<'g>,
        block: BlockId,
    },
    SelectJoin {
        owner: CheckedNode<'g>,
        first_block: BlockId,
        first_value: SlotId,
    },
    ShortCircuit {
        owner: CheckedNode<'g>,
        connective: Connective,
        right: CheckedNode<'g>,
    },
    ShortCircuitJoin {
        owner: CheckedNode<'g>,
        connective: Connective,
        left: SlotId,
        merge: BlockId,
        output: SlotId,
    },
    Apply {
        owner: CheckedNode<'g>,
        kind: KernelOp<'g>,
        operands: [Option<CheckedNode<'g>>; 2],
        result: Rep,
    },
}

struct Lower<'g, 'm, 'limits> {
    builder: Builder,
    locals: HashMap<Slot, SlotId>,
    ops: &'m mut Vec<Operation<KernelOp<'g>>>,
    meter: &'m mut PrepareSteps<'limits>,
    work: Vec<Work<'g>>,
    values: Vec<SlotId>,
}

impl<'g> Lower<'g, '_, '_> {
    fn run(
        mut self,
        body: CheckedNode<'g>,
        params: Vec<Option<SlotId>>,
        result: Rep,
    ) -> Result<Function, BodyFailure> {
        self.work.push(Work::Visit(body));
        while let Some(work) = self.work.pop() {
            self.step(work)?;
        }
        let value = self.pop()?;
        if !self.values.is_empty() {
            return Err(fault("plan-body-has-one-result").into());
        }
        let value = self.convert(body, value, result)?;
        self.builder.end(Terminator::Return(value))?;
        Ok(self.builder.finish(params, result)?)
    }

    fn pop(&mut self) -> Result<SlotId, BodyFailure> {
        self.values
            .pop()
            .ok_or_else(|| fault("plan-value-stack").into())
    }

    fn step(&mut self, work: Work<'g>) -> Result<(), BodyFailure> {
        match work {
            Work::Visit(node) => self.visit(node)?,
            Work::Bind { local, body } => {
                let value = self.pop()?;
                let old = self.locals.insert(local, value);
                self.work.push(Work::Restore { local, old });
                self.work.push(Work::Visit(body));
            }
            Work::Restore { local, old } => {
                if let Some(old) = old {
                    self.locals.insert(local, old);
                } else {
                    self.locals.remove(&local);
                }
            }
            Work::Select { owner, yes, no } => {
                let on = self.pop()?;
                self.require_boolean(owner, on)?;
                let then = self.builder.block();
                let otherwise = self.builder.block();
                self.branch(on, then, otherwise)?;
                self.builder.switch(then);
                self.work.push(Work::SelectOtherwise {
                    owner,
                    body: no,
                    block: otherwise,
                });
                self.work.push(Work::Visit(yes));
            }
            Work::SelectOtherwise { owner, body, block } => {
                let first_value = self.pop()?;
                self.work.push(Work::SelectJoin {
                    owner,
                    first_block: self.builder.current(),
                    first_value,
                });
                self.builder.switch(block);
                self.work.push(Work::Visit(body));
            }
            Work::SelectJoin {
                owner,
                first_block,
                first_value,
            } => {
                let second_value = self.pop()?;
                self.merge(
                    owner,
                    (first_block, first_value),
                    (self.builder.current(), second_value),
                )?;
            }
            Work::ShortCircuit {
                owner,
                connective,
                right,
            } => self.short_circuit(owner, connective, right)?,
            Work::ShortCircuitJoin {
                owner,
                connective,
                left,
                merge,
                output,
            } => {
                let right = self.pop()?;
                self.require_boolean(owner, right)?;
                let value = self.kernel(
                    owner,
                    KernelOp::Connective(connective),
                    [Some(left), Some(right)],
                    Rep::Boolean,
                );
                self.jump(merge, vec![value])?;
                self.builder.switch(merge);
                self.values.push(output);
            }
            Work::Apply {
                owner,
                kind,
                operands,
                result,
            } => {
                let b = operands[1].map(|_| self.pop()).transpose()?;
                let a = operands[0].map(|_| self.pop()).transpose()?;
                let value = self.kernel(owner, kind, [a, b], result);
                self.values.push(value);
            }
        }
        Ok(())
    }

    fn visit(&mut self, node: CheckedNode<'g>) -> Result<(), BodyFailure> {
        self.meter.visit_node()?;
        match node.kind() {
            NodeKind::Literal(literal) => {
                let value = match &literal.0 {
                    Value::Boolean(flag) => self.constant(i64::from(*flag), Rep::Boolean),
                    Value::Integer(integer) if matches!(node.value_type(), ValueType::Int(_)) => {
                        if let Some(word) = analysis().to_i64(integer) {
                            self.constant(
                                word,
                                Rep::Int {
                                    low: word,
                                    high: word,
                                },
                            )
                        } else {
                            self.kernel(node, KernelOp::Literal(&literal.0), [None; 2], Rep::Handle)
                        }
                    }
                    value => self.kernel(node, KernelOp::Literal(value), [None; 2], Rep::Handle),
                };
                self.values.push(value);
            }
            NodeKind::Local(local) => {
                self.values.push(
                    *self
                        .locals
                        .get(local)
                        .ok_or_else(|| outside(node, "name"))?,
                );
            }
            NodeKind::Let {
                slot, value, body, ..
            } => {
                self.work.push(Work::Bind {
                    local: *slot,
                    body: node.at(*body),
                });
                self.work.push(Work::Visit(node.at(*value)));
            }
            NodeKind::If {
                condition,
                then,
                otherwise,
            } => {
                self.work.push(Work::Select {
                    owner: node,
                    yes: node.at(*then),
                    no: node.at(*otherwise),
                });
                self.work.push(Work::Visit(node.at(*condition)));
            }
            NodeKind::Connective(connective, _, left, right) => {
                self.work.push(Work::ShortCircuit {
                    owner: node,
                    connective: *connective,
                    right: node.at(*right),
                });
                self.work.push(Work::Visit(node.at(*left)));
            }
            NodeKind::Not(operand) => self.apply(
                node,
                KernelOp::Not,
                [Some(node.at(*operand)), None],
                Rep::Boolean,
            ),
            NodeKind::Arithmetic(
                operator @ (Arithmetic::Add | Arithmetic::Subtract | Arithmetic::Multiply),
                left,
                right,
            ) => {
                self.apply(
                    node,
                    KernelOp::Arithmetic(*operator),
                    [Some(node.at(*left)), Some(node.at(*right))],
                    Rep::Handle,
                );
            }
            _ => return Err(outside(node, "operator")),
        }
        Ok(())
    }

    fn apply(
        &mut self,
        owner: CheckedNode<'g>,
        kind: KernelOp<'g>,
        operands: [Option<CheckedNode<'g>>; 2],
        result: Rep,
    ) {
        self.work.push(Work::Apply {
            owner,
            kind,
            operands,
            result,
        });
        for operand in operands.into_iter().rev().flatten() {
            self.work.push(Work::Visit(operand));
        }
    }

    fn short_circuit(
        &mut self,
        owner: CheckedNode<'g>,
        connective: Connective,
        right: CheckedNode<'g>,
    ) -> Result<(), BodyFailure> {
        let left = self.pop()?;
        self.require_boolean(owner, left)?;
        let skip = self.builder.block();
        let take = self.builder.block();
        let merge = self.builder.block();
        let output = self.builder.param(merge, Rep::Boolean);
        let (then, otherwise) = if connective == Connective::Or {
            (skip, take)
        } else {
            (take, skip)
        };
        self.branch(left, then, otherwise)?;
        self.builder.switch(skip);
        let known = self.constant(i64::from(connective != Connective::And), Rep::Boolean);
        self.jump(merge, vec![known])?;
        self.builder.switch(take);
        self.work.push(Work::ShortCircuitJoin {
            owner,
            connective,
            left,
            merge,
            output,
        });
        self.work.push(Work::Visit(right));
        Ok(())
    }

    fn merge(
        &mut self,
        owner: CheckedNode<'g>,
        first: (BlockId, SlotId),
        second: (BlockId, SlotId),
    ) -> Result<(), BodyFailure> {
        let rep = match (self.builder.rep(first.1), self.builder.rep(second.1)) {
            (Rep::Boolean, Rep::Boolean) => Rep::Boolean,
            (Rep::Boolean, _) | (_, Rep::Boolean) => return Err(outside(owner, "if")),
            (Rep::Int { low: a, high: b }, Rep::Int { low: c, high: d }) => Rep::Int {
                low: a.min(c),
                high: b.max(d),
            },
            _ => Rep::Handle,
        };
        let merge = self.builder.block();
        let output = self.builder.param(merge, rep);
        for (block, value) in [first, second] {
            self.builder.switch(block);
            let value = self.convert(owner, value, rep)?;
            self.jump(merge, vec![value])?;
        }
        self.builder.switch(merge);
        self.values.push(output);
        Ok(())
    }

    fn convert(
        &mut self,
        node: CheckedNode<'g>,
        value: SlotId,
        target: Rep,
    ) -> Result<SlotId, BodyFailure> {
        let operation = match (self.builder.rep(value), target) {
            (Rep::Boolean, Rep::Boolean)
            | (Rep::Int { .. }, Rep::Int { .. })
            | (Rep::Handle, Rep::Handle) => return Ok(value),
            (Rep::Int { .. }, Rep::Handle) => KernelOp::MaterializeInteger,
            (Rep::Handle, Rep::Int { .. }) => KernelOp::UnboxInteger,
            _ => return Err(outside(node, "operator")),
        };
        Ok(self.kernel(node, operation, [Some(value), None], target))
    }

    fn require_boolean(&self, node: CheckedNode<'g>, value: SlotId) -> Result<(), BodyFailure> {
        if self.builder.rep(value) == Rep::Boolean {
            Ok(())
        } else {
            Err(outside(node, "operator"))
        }
    }

    fn constant(&mut self, word: i64, rep: Rep) -> SlotId {
        let dst = self.builder.allocate(rep);
        self.builder.push(Instr::Const { dst, word });
        dst
    }

    fn kernel(
        &mut self,
        node: CheckedNode<'g>,
        kind: KernelOp<'g>,
        args: [Option<SlotId>; 2],
        rep: Rep,
    ) -> SlotId {
        let op = OpId(self.ops.len());
        let operands = args.map(|slot| match slot.map(|slot| self.builder.rep(slot)) {
            Some(Rep::Boolean | Rep::Int { .. }) => Repr::Register,
            Some(Rep::Handle) | None => Repr::Handle,
        });
        self.ops.push(Operation {
            kind,
            operands,
            location: node.location().clone(),
            sites: [None, None],
        });
        let dst = self.builder.allocate(rep);
        self.builder.push(Instr::Kernel { dst, op, args });
        dst
    }

    fn jump(&mut self, to: BlockId, args: Vec<SlotId>) -> Result<(), PrepareFailure> {
        self.builder.end(Terminator::Jump(Edge { to, args }))
    }

    fn branch(
        &mut self,
        on: SlotId,
        then: BlockId,
        otherwise: BlockId,
    ) -> Result<(), PrepareFailure> {
        self.builder.end(Terminator::Branch {
            on,
            then: Edge {
                to: then,
                args: Vec::new(),
            },
            otherwise: Edge {
                to: otherwise,
                args: Vec::new(),
            },
        })
    }
}

fn outside(node: CheckedNode<'_>, form: &str) -> BodyFailure {
    BodyFailure::Outside(OutsideCoverage {
        construct: UntranslatableConstruct::ExpressionForm(form.to_owned()),
        location: node.location().clone(),
    })
}
