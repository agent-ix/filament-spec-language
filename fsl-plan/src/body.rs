// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower a checked expression without using the host stack.

use std::collections::HashMap;

use filament_checked::node::{Arithmetic, CaseArm, Connective, NodeKind, Slot};
use filament_checked::CheckedNode;
use filament_eval::UntranslatableConstruct;
use filament_exact::{
    NativeIntegerInterval, NativeIntegerOperation, NativeIntegerPlan, Value, ValueType,
};
use filament_semantic_value::location::ExpressionLocation;
use fsl_eval::execution::coverage::{CoverageLocation, OutsideCoverage};
use fsl_eval::execution::{PrepareFailure, PrepareSteps};
use fsl_eval::value::plan_nodes::PlanNode;
use ix_trace_rs::implements;

use crate::analysis::analysis;
use crate::builder::{fault, Builder};
use crate::{
    BlockId, CallKind, Edge, Function, FunctionId, Instr, KernelOp, Machine, NativeArithmetic,
    OpId, Operation, Rep, Repr, SlotId, Terminator,
};

mod collection;
use collection::CollectionWork;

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

/// The call target selected for this body's checked call site.
#[derive(Clone, Copy)]
pub struct CallTarget {
    /// The plan function which will own the callee body.
    pub function: FunctionId,
    /// Representation returned by that function.
    pub result: Rep,
    /// Whether this call uses native frames or a saved activation.
    pub kind: CallKind,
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
    call_target: &dyn Fn(usize) -> Option<CallTarget>,
    ops: &mut Vec<Operation<KernelOp<'g>>>,
    meter: &mut PrepareSteps<'_>,
) -> Result<Function, BodyFailure> {
    lower_body_with_order_literals(body, params, result, call_target, ops, meter, false)
}

pub(crate) fn lower_body_with_order_literals<'g>(
    body: CheckedNode<'g>,
    params: &[Option<Rep>],
    result: Rep,
    call_target: &dyn Fn(usize) -> Option<CallTarget>,
    ops: &mut Vec<Operation<KernelOp<'g>>>,
    meter: &mut PrepareSteps<'_>,
    signed_order_literals: bool,
) -> Result<Function, BodyFailure> {
    lower_admitted_body(
        body,
        params,
        result,
        call_target,
        ops,
        meter,
        signed_order_literals,
    )
}

pub(crate) fn lower_admitted_body<'g, N: PlanNode<'g>>(
    body: N,
    params: &[Option<Rep>],
    result: Rep,
    call_target: &dyn Fn(usize) -> Option<CallTarget>,
    ops: &mut Vec<Operation<KernelOp<'g>>>,
    meter: &mut PrepareSteps<'_>,
    signed_order_literals: bool,
) -> Result<Function, BodyFailure> {
    let root_location = body.location().ok_or_else(|| fault("plan-body-location"))?;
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
        call_target,
        signed_order_literals,
        work: Vec::new(),
        values: Vec::new(),
        root_location,
        missing_location: false,
    }
    .run(body, params, result);
    if lowered.is_err() {
        ops.truncate(checkpoint);
    }
    lowered
}

enum Work<'g, N: PlanNode<'g>> {
    Visit(N),
    VisitOrderOperand(N),
    Bind {
        local: Slot,
        body: N,
    },
    Restore {
        local: Slot,
        old: Option<SlotId>,
    },
    Select {
        owner: N,
        yes: N,
        no: N,
        order_operand: bool,
    },
    SelectOtherwise {
        owner: N,
        body: N,
        block: BlockId,
        order_operand: bool,
    },
    SelectJoin {
        owner: N,
        first_block: BlockId,
        first_value: SlotId,
    },
    ShortCircuit {
        owner: N,
        connective: Connective,
        right: N,
        decision: Option<filament_semantic_value::location::ExpressionLocation>,
    },
    ShortCircuitJoin {
        owner: N,
        connective: Connective,
        left: SlotId,
        merge: BlockId,
        output: SlotId,
    },
    Apply {
        owner: N,
        kind: KernelOp<'g>,
        operands: [Option<N>; 2],
        result: Rep,
    },
    Call {
        owner: N,
        target: CallTarget,
        arity: usize,
    },
    Compute {
        node: N,
        operands: [Option<N>; 2],
    },
    Collection(CollectionWork<'g, N>),
    CaseStart {
        owner: N,
        declaration: &'g filament_exact::NodeKey,
        arms: &'g [CaseArm<N::Child>],
    },
    CaseCheck {
        owner: N,
        scrutinee: SlotId,
        declaration: &'g filament_exact::NodeKey,
        arms: &'g [CaseArm<N::Child>],
        index: usize,
        join: BlockId,
    },
    CaseArmFinish {
        owner: N,
        scrutinee: SlotId,
        declaration: &'g filament_exact::NodeKey,
        next: Option<BlockId>,
        arms: &'g [CaseArm<N::Child>],
        index: usize,
        join: BlockId,
    },
    CaseFinalize {
        join: BlockId,
        output: SlotId,
    },
    SequenceLow {
        owner: N,
        low: N,
        high: N,
        body: N,
        binder: Slot,
    },
    SequenceHigh {
        owner: N,
        high: N,
        body: N,
        binder: Slot,
        low_value: SlotId,
    },
    SequenceStart {
        owner: N,
        high: N,
        body: N,
        binder: Slot,
        low_value: SlotId,
    },
    SequenceBack {
        owner: N,
        state: SlotId,
        head: BlockId,
        finish: BlockId,
        body: N,
    },
}

struct Lower<'g, 'm, 'limits, N: PlanNode<'g>> {
    builder: Builder,
    locals: HashMap<Slot, SlotId>,
    ops: &'m mut Vec<Operation<KernelOp<'g>>>,
    meter: &'m mut PrepareSteps<'limits>,
    call_target: &'m dyn Fn(usize) -> Option<CallTarget>,
    signed_order_literals: bool,
    work: Vec<Work<'g, N>>,
    values: Vec<SlotId>,
    root_location: &'g ExpressionLocation,
    missing_location: bool,
}

impl<'g, N: PlanNode<'g>> Lower<'g, '_, '_, N> {
    fn run(
        mut self,
        body: N,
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
        if self.missing_location {
            return Err(outside(body, "checked expression location"));
        }
        self.builder.end(Terminator::Return(value))?;
        Ok(self
            .builder
            .finish(params, result, self.root_location.clone())?)
    }

    fn location(&mut self, node: N) -> ExpressionLocation {
        if let Some(location) = node.location() {
            return location.clone();
        }
        self.missing_location = true;
        self.root_location.clone()
    }

    fn pop(&mut self) -> Result<SlotId, BodyFailure> {
        self.values
            .pop()
            .ok_or_else(|| fault("plan-value-stack").into())
    }

    fn step(&mut self, work: Work<'g, N>) -> Result<(), BodyFailure> {
        match work {
            Work::Visit(node) => self.visit(node, false)?,
            Work::VisitOrderOperand(node) => self.visit(node, true)?,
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
            Work::Select {
                owner,
                yes,
                no,
                order_operand,
            } => {
                let on = self.pop()?;
                self.require_boolean(owner, on)?;
                let then = self.builder.block();
                let otherwise = self.builder.block();
                let decision = Some(self.location(owner));
                self.branch(on, then, otherwise, decision)?;
                self.builder.switch(then);
                self.work.push(Work::SelectOtherwise {
                    owner,
                    body: no,
                    block: otherwise,
                    order_operand,
                });
                self.visit_operand(yes, order_operand);
            }
            Work::SelectOtherwise {
                owner,
                body,
                block,
                order_operand,
            } => {
                let first_value = self.pop()?;
                self.work.push(Work::SelectJoin {
                    owner,
                    first_block: self.builder.current(),
                    first_value,
                });
                self.builder.switch(block);
                self.visit_operand(body, order_operand);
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
                decision,
            } => self.short_circuit(owner, connective, right, decision)?,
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
                let args = [a, b];
                let value =
                    if let (KernelOp::Arithmetic(operator), [Some(a), Some(b)]) = (&kind, args) {
                        if let Some((machine, plan, rep)) =
                            native_arithmetic(*operator, self.builder.rep(a), self.builder.rep(b))
                        {
                            let check = self.operation(
                                owner,
                                KernelOp::CheckNative(NativeArithmetic { plan, unary: false }),
                                args,
                                operands,
                            );
                            let dst = self.builder.allocate(rep);
                            self.builder.push(Instr::Native {
                                dst,
                                check,
                                machine,
                                args,
                            });
                            dst
                        } else {
                            self.located_kernel(owner, kind, args, operands, result)
                        }
                    } else {
                        self.located_kernel(owner, kind, args, operands, result)
                    };
                self.values.push(value);
            }
            Work::Call {
                owner,
                target,
                arity,
            } => {
                let first = self
                    .values
                    .len()
                    .checked_sub(arity)
                    .ok_or_else(|| fault("plan-call-has-arguments"))?;
                let args = self.values.split_off(first);
                let resume = self.builder.block();
                let result = self.builder.param(resume, target.result);
                let location = self.location(owner);
                self.builder.end(Terminator::Call {
                    callee: target.function,
                    args,
                    resume,
                    kind: target.kind,
                    location,
                })?;
                self.builder.switch(resume);
                self.values.push(result);
            }
            Work::Compute { node, operands } => {
                let b = operands[1].map(|_| self.pop()).transpose()?;
                let a = operands[0].map(|_| self.pop()).transpose()?;
                let value = self.compute(node, [a, b], operands)?;
                self.values.push(value);
            }
            Work::Collection(work) => self.collection(work)?,
            Work::CaseStart {
                owner,
                declaration,
                arms,
            } => {
                let scrutinee = self.pop()?;
                let result =
                    Rep::for_type(owner.value_type()).ok_or_else(|| outside(owner, "case"))?;
                let join = self.builder.block();
                let output = self.builder.param(join, result);
                if arms.is_empty() {
                    return Err(outside(owner, "case"));
                }
                self.work.push(Work::CaseFinalize { join, output });
                self.work.push(Work::CaseCheck {
                    owner,
                    scrutinee,
                    declaration,
                    arms,
                    index: 0,
                    join,
                });
            }
            Work::CaseCheck {
                owner,
                scrutinee,
                declaration,
                arms,
                index,
                join,
            } => self.case_check(owner, scrutinee, declaration, arms, index, join)?,
            Work::CaseArmFinish {
                owner,
                scrutinee,
                declaration,
                next,
                arms,
                index,
                join,
            } => {
                let value = self.pop()?;
                let result =
                    Rep::for_type(owner.value_type()).ok_or_else(|| outside(owner, "case"))?;
                let value = self.convert(owner, value, result)?;
                self.jump(join, vec![value])?;
                if let Some(next) = next {
                    self.builder.switch(next);
                    self.work.push(Work::CaseCheck {
                        owner,
                        scrutinee,
                        declaration,
                        arms,
                        index: index + 1,
                        join,
                    });
                }
            }
            Work::CaseFinalize { join, output } => {
                self.builder.switch(join);
                self.values.push(output);
            }
            Work::SequenceLow {
                owner,
                low,
                high,
                body,
                binder,
            } => {
                let low_value = self.pop()?;
                self.kernel(
                    low,
                    KernelOp::SequenceBound,
                    [Some(low_value), None],
                    Rep::Handle,
                );
                self.work.push(Work::SequenceHigh {
                    owner,
                    high,
                    body,
                    binder,
                    low_value,
                });
            }
            Work::SequenceHigh {
                owner,
                high,
                body,
                binder,
                low_value,
            } => {
                self.work.push(Work::SequenceStart {
                    owner,
                    high,
                    body,
                    binder,
                    low_value,
                });
                self.work.push(Work::Visit(high));
            }
            Work::SequenceStart {
                owner,
                high,
                body,
                binder,
                low_value,
            } => {
                let high_value = self.pop()?;
                self.kernel(
                    high,
                    KernelOp::SequenceBound,
                    [Some(high_value), None],
                    Rep::Handle,
                );
                self.sequence_start(owner, low_value, high_value, body, binder)?;
            }
            Work::SequenceBack {
                owner,
                state,
                head,
                finish,
                body,
            } => {
                let value = self.pop()?;
                let source = body.location().ok_or_else(|| outside(owner, "sequence"))?;
                self.kernel(
                    owner,
                    KernelOp::SequencePush {
                        boolean: self.builder.rep(value) == Rep::Boolean,
                        integer: matches!(self.builder.rep(value), Rep::Int { .. }),
                        source,
                    },
                    [Some(state), Some(value)],
                    Rep::Handle,
                );
                self.jump(head, vec![])?;
                self.builder.switch(finish);
                let result = self.kernel(
                    owner,
                    KernelOp::SequenceFinish {
                        collection_type: match owner.value_type() {
                            ValueType::Collection(collection) => collection,
                            _ => return Err(outside(owner, "seq")),
                        },
                    },
                    [Some(state), None],
                    Rep::Handle,
                );
                self.values.push(result);
            }
        }
        Ok(())
    }

    fn visit(&mut self, node: N, order_operand: bool) -> Result<(), BodyFailure> {
        self.meter.visit_node()?;
        match node.kind() {
            NodeKind::Literal(literal) => {
                let value = match &literal.0 {
                    Value::Boolean(flag) => self.constant(i64::from(*flag), Rep::Boolean),
                    Value::Integer(integer)
                        if order_operand || matches!(node.value_type(), ValueType::Int(_)) =>
                    {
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
                    order_operand,
                });
                self.work.push(Work::Visit(node.at(*condition)));
            }
            NodeKind::Case {
                scrutinee,
                declaration,
                arms,
            } => {
                self.work.push(Work::CaseStart {
                    owner: node,
                    declaration,
                    arms,
                });
                self.work.push(Work::Visit(node.at(*scrutinee)));
            }
            NodeKind::Seq {
                slot,
                low,
                high,
                body,
                ..
            } => {
                self.work.push(Work::SequenceLow {
                    owner: node,
                    low: node.at(*low),
                    high: node.at(*high),
                    body: node.at(*body),
                    binder: *slot,
                });
                self.work.push(Work::Visit(node.at(*low)));
            }
            NodeKind::Connective(connective, origin, left, right) => {
                let decision = matches!(origin, filament_checked::node::ConnectiveOrigin::Authored)
                    .then(|| self.location(node));
                self.work.push(Work::ShortCircuit {
                    owner: node,
                    connective: *connective,
                    right: node.at(*right),
                    decision,
                });
                self.work.push(Work::Visit(node.at(*left)));
            }
            NodeKind::Call {
                function,
                arguments,
            } => {
                let target = (self.call_target)(*function).ok_or_else(|| outside(node, "call"))?;
                self.work.push(Work::Call {
                    owner: node,
                    target,
                    arity: arguments.len(),
                });
                for &argument in arguments.iter().rev() {
                    self.work.push(Work::Visit(node.at(argument)));
                }
            }
            NodeKind::Record { .. }
            | NodeKind::Tuple { .. }
            | NodeKind::Collection { .. }
            | NodeKind::Query { .. }
            | NodeKind::Fold { .. }
            | NodeKind::AllInstances { .. }
            | NodeKind::PopulationObjects { .. } => self.collection_node(node)?,
            NodeKind::UnionValue { .. } => self.collection_node(node)?,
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
            NodeKind::Coerce(a, _)
            | NodeKind::Negate(a)
            | NodeKind::RationalNegate(a, _)
            | NodeKind::DecimalNegate(a, _)
            | NodeKind::ConvertDecimal(a, _)
            | NodeKind::ConvertText(_, a)
            | NodeKind::ConvertScalar(_, a)
            | NodeKind::ConvertCollection { operand: a, .. }
            | NodeKind::Flatten(a)
            | NodeKind::Size(a)
            | NodeKind::DropFirst(a)
            | NodeKind::Field { operand: a, .. }
            | NodeKind::TupleProject { operand: a, .. }
            | NodeKind::Present(a)
            | NodeKind::Value(a)
            | NodeKind::OptionSome(a)
            | NodeKind::Attribute { reference: a, .. }
            | NodeKind::Navigate { reference: a, .. } => {
                self.computation(node, [Some(node.at(*a)), None]);
            }
            NodeKind::Rational { left, right, .. }
            | NodeKind::Decimal { left, right, .. }
            | NodeKind::Divide { left, right, .. }
            | NodeKind::IntegerDivision { left, right, .. }
            | NodeKind::Order(_, _, left, right)
            | NodeKind::Equality(_, _, left, right)
            | NodeKind::Reaches {
                source: left,
                target: right,
                ..
            }
            | NodeKind::Contains(left, right)
            | NodeKind::RemoveOne(left, right)
            | NodeKind::Index {
                collection: left,
                index: right,
                ..
            } => {
                self.computation(node, [Some(node.at(*left)), Some(node.at(*right))]);
            }
            NodeKind::ImportedCall { .. } | NodeKind::Dispatch { .. } => {
                return Err(outside(node, "call"))
            }
            NodeKind::NamedPopulation { .. } => return Err(outside(node, "population")),
            NodeKind::ReferenceLiteral { .. }
            | NodeKind::Ieee(..)
            | NodeKind::IeeeSquareRoot(..)
            | NodeKind::IeeeFloat32Fma(..)
            | NodeKind::IeeeFloat64Fma(..)
            | NodeKind::Quantity(..)
            | NodeKind::QuantityScale { .. }
            | NodeKind::QuantityScaleDiv { .. }
            | NodeKind::QuantityNegate(..)
            | NodeKind::QuantityPower(..)
            | NodeKind::IeeeNumericEquality(..)
            | NodeKind::IeeeTotalOrder(..)
            | NodeKind::IeeeBitIdentical(..)
            | NodeKind::PlaceReference { .. }
            | NodeKind::PlacePresence { .. }
            | NodeKind::SlotPresence { .. }
            | NodeKind::Map { .. }
            | NodeKind::IeeeToRational(..)
            | NodeKind::BytesLength(..)
            | NodeKind::BytesConcat(..)
            | NodeKind::Lookup { .. }
            | NodeKind::Pre(..)
            | NodeKind::ReachesEnd { .. }
            | NodeKind::ProtocolReference { .. }
            | NodeKind::StepRead { .. }
            | NodeKind::StepIdentityProject { .. }
            | NodeKind::History { .. } => return Err(outside(node, "operator")),
            #[cfg(seam_probe)]
            NodeKind::__SeamProbe => return Err(outside(node, "seam-probe")),
        }
        Ok(())
    }

    #[implements("FR-560-AC-5", "FR-560-AC-8")]
    fn case_check(
        &mut self,
        owner: N,
        scrutinee: SlotId,
        declaration: &'g filament_exact::NodeKey,
        arms: &'g [CaseArm<N::Child>],
        index: usize,
        join: BlockId,
    ) -> Result<(), BodyFailure> {
        let arm = arms.get(index).ok_or_else(|| outside(owner, "case"))?;
        let (body_block, next) = if index + 1 == arms.len() {
            let body_block = self.builder.block();
            self.jump(body_block, vec![])?;
            (body_block, None)
        } else {
            let selected = self.kernel(
                owner,
                KernelOp::UnionIsMember {
                    declaration,
                    member: arm.member,
                },
                [Some(scrutinee), None],
                Rep::Boolean,
            );
            let body_block = self.builder.block();
            let next = self.builder.block();
            self.branch(selected, body_block, next, None)?;
            (body_block, Some(next))
        };
        self.builder.switch(body_block);
        let arm_body = owner.at(arm.body);
        let binder_types = self.binder_types(arm_body, &arm.binders)?;
        self.work.push(Work::CaseArmFinish {
            owner,
            scrutinee,
            declaration,
            next,
            arms,
            index,
            join,
        });
        for (position, binder) in arm.binders.iter().copied().enumerate() {
            let Some(value_type) = binder_types.get(&binder).copied() else {
                continue;
            };
            let rep = Rep::for_type(value_type).ok_or_else(|| outside(owner, "case"))?;
            let value = self.kernel(
                owner,
                KernelOp::UnionPayload {
                    declaration,
                    member: arm.member,
                    position,
                    boolean: rep == Rep::Boolean,
                    integer: matches!(rep, Rep::Int { .. }),
                },
                [Some(scrutinee), None],
                rep,
            );
            let old = self.locals.insert(binder, value);
            self.work.push(Work::Restore { local: binder, old });
        }
        self.work.push(Work::Visit(arm_body));
        Ok(())
    }

    fn binder_types(
        &mut self,
        root: N,
        binders: &[Slot],
    ) -> Result<HashMap<Slot, &'g ValueType>, BodyFailure> {
        let wanted = binders
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>();
        let mut found = HashMap::new();
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            self.meter.visit_node()?;
            if let NodeKind::Local(slot) = node.kind() {
                if wanted.contains(slot) {
                    found.entry(*slot).or_insert(node.value_type());
                }
            }
            for child in node.children().rev() {
                pending.push(child);
            }
        }
        Ok(found)
    }

    #[implements("FR-560-AC-5")]
    fn sequence_start(
        &mut self,
        owner: N,
        low_value: SlotId,
        high_value: SlotId,
        body: N,
        binder: Slot,
    ) -> Result<(), BodyFailure> {
        let state = self.kernel(
            owner,
            KernelOp::SequenceStart,
            [Some(low_value), Some(high_value)],
            Rep::Handle,
        );
        let head = self.builder.block();
        let visit = self.builder.block();
        let finish = self.builder.block();
        self.jump(head, vec![])?;
        self.builder.switch(head);
        let available = self.kernel(
            owner,
            KernelOp::SequenceHasNext,
            [Some(state), None],
            Rep::Boolean,
        );
        self.branch(available, visit, finish, None)?;
        self.builder.switch(visit);
        let item = self.kernel(
            owner,
            KernelOp::SequenceAdvance,
            [Some(state), None],
            Rep::Handle,
        );
        let old = self.locals.insert(binder, item);
        self.work.push(Work::SequenceBack {
            owner,
            state,
            head,
            finish,
            body,
        });
        self.work.push(Work::Restore { local: binder, old });
        self.work.push(Work::Visit(body));
        Ok(())
    }

    fn computation(&mut self, node: N, operands: [Option<N>; 2]) {
        let order_operand = self.signed_order_literals
            && matches!(
                node.kind(),
                NodeKind::Order(_, filament_checked::node::OrderedKind::Integers, ..)
            );
        self.work.push(Work::Compute { node, operands });
        for operand in operands.into_iter().rev().flatten() {
            self.visit_operand(operand, order_operand);
        }
    }

    fn visit_operand(&mut self, operand: N, order_operand: bool) {
        self.work.push(if order_operand {
            Work::VisitOrderOperand(operand)
        } else {
            Work::Visit(operand)
        });
    }

    #[implements("FR-560-AC-5")]
    fn compute(
        &mut self,
        node: N,
        args: [Option<SlotId>; 2],
        readings: [Option<N>; 2],
    ) -> Result<SlotId, BodyFailure> {
        let [a, b] = args.map(|argument| argument.map(|slot| self.builder.rep(slot)));
        let integer = |rep| matches!(rep, Some(Rep::Int { .. }));
        let boolean = |rep| rep == Some(Rep::Boolean);
        let checked = Rep::for_type(node.value_type()).ok_or_else(|| outside(node, "operator"))?;
        let carried = if checked == Rep::Boolean {
            checked
        } else {
            Rep::Handle
        };
        let operation = match node.kind() {
            NodeKind::Coerce(_, domain) => KernelOp::Coerce(domain),
            NodeKind::Negate(_) => KernelOp::Negate,
            NodeKind::Rational {
                operator, domain, ..
            } => KernelOp::Rational {
                operator: *operator,
                domain,
            },
            NodeKind::RationalNegate(_, domain) => KernelOp::RationalNegate(domain),
            NodeKind::Decimal {
                operator, target, ..
            } => KernelOp::Decimal {
                operator: *operator,
                target,
            },
            NodeKind::DecimalNegate(_, target) => KernelOp::DecimalNegate(target),
            NodeKind::Divide { domain, .. } => KernelOp::ExactDivide(domain),
            NodeKind::IntegerDivision {
                operator,
                selection,
                ..
            } => KernelOp::Divide {
                operator: *operator,
                selection: *selection,
            },
            NodeKind::Order(operator, kind, _, _) => KernelOp::Order {
                operator: *operator,
                kind: *kind,
            },
            NodeKind::Reaches { edge, .. } => KernelOp::Reaches(edge),
            NodeKind::Equality(_, checked, _, _) => KernelOp::Equality {
                checked,
                left_boolean: boolean(a),
                left_integer: integer(a),
                right_boolean: boolean(b),
                right_integer: integer(b),
            },
            NodeKind::ConvertDecimal(_, target) => KernelOp::ConvertDecimal { target },
            NodeKind::ConvertText(target, input) => KernelOp::ConvertText {
                target,
                operation: filament_checked::node::text_conversion_operation(
                    node.at(*input).value_type(),
                    target,
                )
                .map_err(|_| outside(node, "text-conversion-catalog-operation"))?,
            },
            NodeKind::ConvertScalar(operand, input) => KernelOp::ConvertScalar {
                operand,
                source_type: node.at(*input).value_type(),
                target_type: node.value_type(),
                source_boolean: boolean(a),
                source_integer: integer(a),
                integer_result: matches!(checked, Rep::Int { .. }),
            },
            NodeKind::ConvertCollection { target, .. } => KernelOp::ConvertCollection { target },
            NodeKind::Size(_) => KernelOp::Size,
            NodeKind::Flatten(_) => KernelOp::Flatten {
                result_type: node.value_type(),
            },
            NodeKind::DropFirst(_) => KernelOp::DropFirst,
            NodeKind::Field {
                operand,
                field,
                optional,
            } => KernelOp::Field {
                field: field.clone(),
                operand: self.location(node.at(*operand)),
                optional: *optional,
                value_type: node.value_type(),
            },
            NodeKind::Present(_) => KernelOp::Present,
            NodeKind::Value(_) => KernelOp::OptionValue,
            NodeKind::OptionSome(_) => KernelOp::OptionSome {
                value_type: node.value_type(),
                boolean: boolean(a),
                integer: integer(a),
            },
            NodeKind::Attribute {
                reference: operand,
                field,
                optional,
                ..
            } => KernelOp::Attribute {
                field,
                operand: self.location(node.at(*operand)),
                optional: *optional,
                value_type: node.value_type(),
            },
            NodeKind::Navigate {
                relationship,
                near,
                unique,
                ..
            } => KernelOp::Navigate {
                relationship,
                near: *near,
                unique: *unique,
                value_type: node.value_type(),
            },
            NodeKind::TupleProject {
                declaration,
                position,
                ..
            } => KernelOp::TupleProject {
                declaration: declaration.clone(),
                position: *position,
            },
            NodeKind::Index {
                kind:
                    filament_checked::node::IndexedKind::Sequence
                    | filament_checked::node::IndexedKind::OrderedSet,
                ..
            } => KernelOp::Index,
            NodeKind::Contains(..) => KernelOp::Contains {
                item_boolean: boolean(b),
                item_integer: integer(b),
            },
            NodeKind::RemoveOne(..) => KernelOp::RemoveOne {
                item_boolean: boolean(b),
                item_integer: integer(b),
            },
            _ => return Err(outside(node, "operator")),
        };
        Ok(self.located_kernel(node, operation, args, readings, carried))
    }

    fn apply(&mut self, owner: N, kind: KernelOp<'g>, operands: [Option<N>; 2], result: Rep) {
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
        owner: N,
        connective: Connective,
        right: N,
        decision: Option<filament_semantic_value::location::ExpressionLocation>,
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
        self.branch(left, then, otherwise, decision)?;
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
        owner: N,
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

    fn convert(&mut self, node: N, value: SlotId, target: Rep) -> Result<SlotId, BodyFailure> {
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

    fn require_boolean(&self, node: N, value: SlotId) -> Result<(), BodyFailure> {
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
        node: N,
        kind: KernelOp<'g>,
        args: [Option<SlotId>; 2],
        rep: Rep,
    ) -> SlotId {
        self.located_kernel(node, kind, args, [None; 2], rep)
    }

    fn located_kernel(
        &mut self,
        node: N,
        kind: KernelOp<'g>,
        args: [Option<SlotId>; 2],
        readings: [Option<N>; 2],
        rep: Rep,
    ) -> SlotId {
        let op = self.operation(node, kind, args, readings);
        let dst = self.builder.allocate(rep);
        self.builder.push(Instr::Kernel { dst, op, args });
        dst
    }

    fn operation(
        &mut self,
        node: N,
        kind: KernelOp<'g>,
        args: [Option<SlotId>; 2],
        readings: [Option<N>; 2],
    ) -> OpId {
        let op = OpId(self.ops.len());
        let operands = args.map(|slot| match slot.map(|slot| self.builder.rep(slot)) {
            Some(Rep::Boolean | Rep::Int { .. }) => Repr::Register,
            Some(Rep::Handle) | None => Repr::Handle,
        });
        let sites = std::array::from_fn(|i| {
            let reading = readings[i]?;
            (matches!(self.builder.rep(args[i]?), Rep::Int { .. })
                && matches!(reading.kind(), NodeKind::Local(_) | NodeKind::Literal(_)))
            .then(|| self.location(reading))
        });
        let location = self.location(node);
        self.ops.push(Operation {
            kind,
            operands,
            location,
            sites,
        });
        op
    }

    fn jump(&mut self, to: BlockId, args: Vec<SlotId>) -> Result<(), PrepareFailure> {
        self.builder.end(Terminator::Jump(Edge { to, args }))
    }

    fn branch(
        &mut self,
        on: SlotId,
        then: BlockId,
        otherwise: BlockId,
        decision: Option<filament_semantic_value::location::ExpressionLocation>,
    ) -> Result<(), PrepareFailure> {
        self.builder.end(Terminator::Branch {
            on,
            decision,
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

pub(crate) fn native_arithmetic(
    operator: Arithmetic,
    left: Rep,
    right: Rep,
) -> Option<(Machine, NativeIntegerPlan, Rep)> {
    let (Rep::Int { low: al, high: ah }, Rep::Int { low: bl, high: bh }) = (left, right) else {
        return None;
    };
    let [al, ah, bl, bh] = [al, ah, bl, bh].map(i128::from);
    let left = NativeIntegerInterval::new(al, ah).ok()?;
    let right = NativeIntegerInterval::new(bl, bh).ok()?;
    let (machine, op, low, high) = match operator {
        Arithmetic::Add => (
            Machine::Add,
            NativeIntegerOperation::Add { left, right },
            al + bl,
            ah + bh,
        ),
        Arithmetic::Subtract => (
            Machine::Subtract,
            NativeIntegerOperation::Subtract { left, right },
            al - bh,
            ah - bl,
        ),
        Arithmetic::Multiply => {
            let products = [al * bl, al * bh, ah * bl, ah * bh];
            (
                Machine::Multiply,
                NativeIntegerOperation::Multiply { left, right },
                products.into_iter().min()?,
                products.into_iter().max()?,
            )
        }
    };
    let rep = Rep::Int {
        low: i64::try_from(low).ok()?,
        high: i64::try_from(high).ok()?,
    };
    let plan = NativeIntegerPlan::new(op, None).ok()?;
    Some((machine, plan, rep))
}

fn outside<'g, N: PlanNode<'g>>(node: N, form: &str) -> BodyFailure {
    let Some(location) = node.location() else {
        return fault("plan-unsupported-node-location").into();
    };
    BodyFailure::Outside(OutsideCoverage {
        construct: UntranslatableConstruct::ExpressionForm(form.to_owned()),
        location: CoverageLocation::expression(location.clone()),
    })
}
