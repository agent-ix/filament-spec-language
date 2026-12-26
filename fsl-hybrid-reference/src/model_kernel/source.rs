// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed source cursors for direct hybrid expression execution.
//!
//! Instructions are decoded on demand from the original checked package.
//! The arenas contain lexical bindings and source paths, never an expanded
//! expression tree. In particular, substituting a local retains its argument's
//! source location rather than the location of the local's use.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::function::CheckedFunctions;
use filament_checked::node::{Arithmetic, Connective, NodeKind};
use filament_checked::CheckedNode;
use filament_exact::{ArithmeticOperator, OrderingOperator, Rational, Value, ValueType};
use filament_semantic_value::declaration::EqualityOperator;
use fsl_replay::{ExpansionGap, TermLocus};
#[cfg(test)]
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{ArithmeticOp, CheckedFunctionRef, CompareOp, HybridTerm, LogicOp};

use super::interval;
use super::resources::{Resources, Stop};

#[derive(Clone, Copy)]
enum Origin<'a> {
    Term(&'a HybridTerm),
    Body(CheckedFunctionRef, CheckedNode<'a>),
    Guard(usize),
    Register(usize),
}

/// A position in the original source, with a persistent lexical environment.
#[derive(Clone, Copy)]
pub(super) struct Cursor<'a> {
    origin: Origin<'a>,
    environment: Option<usize>,
    location: usize,
}

#[derive(Clone, Copy)]
pub(super) enum RangeRole {
    Parameter(CheckedFunctionRef, usize),
    Result(CheckedFunctionRef),
}

struct Guard<'a> {
    value: Cursor<'a>,
    ty: &'a ValueType,
    role: RangeRole,
}

struct Binding<'a> {
    parent: Option<usize>,
    slot: usize,
    value: Cursor<'a>,
}

#[derive(Clone, Copy)]
enum Step {
    Root,
    Term(usize),
    Body(CheckedFunctionRef, usize),
}

struct Location {
    parent: Option<usize>,
    step: Step,
}

/// An ephemeral decoding result. Children remain borrowed source cursors.
pub(super) enum Instruction<'a> {
    Register(usize),
    Number(Rational),
    Boolean(bool),
    Variable(usize),
    Activation(usize),
    Capture(usize),
    Forward(Cursor<'a>),
    Negate(Cursor<'a>),
    Not(Cursor<'a>),
    Arithmetic(ArithmeticOp, Cursor<'a>, Cursor<'a>),
    Compare(CompareOp, Cursor<'a>, Cursor<'a>),
    Logic(LogicOp, Cursor<'a>, Cursor<'a>),
    Conditional(Cursor<'a>, Cursor<'a>, Cursor<'a>),
    Let(usize, Cursor<'a>, Cursor<'a>),
    Call(CheckedFunctionRef, Vec<Cursor<'a>>),
    Ranged(Cursor<'a>, &'a ValueType, RangeRole),
}

/// A call retains its raw arguments until their source forms have been checked.
pub(super) enum Entered<'a> {
    Body(Cursor<'a>),
    Recursive {
        function: CheckedFunctionRef,
        arguments: Vec<Cursor<'a>>,
        measured: Vec<bool>,
        result: &'a ValueType,
    },
}

/// The root after lexical substitution and nonrecursive call entry.
pub(super) enum Head<'a> {
    Node(Instruction<'a>),
    Recursive(Vec<Cursor<'a>>),
}

pub(super) struct Source<'a> {
    functions: Option<&'a CheckedFunctions>,
    bindings: Vec<Binding<'a>>,
    guards: Vec<Guard<'a>>,
    locations: Vec<Location>,
    recursive: BTreeMap<usize, bool>,
}

/// An arena watermark; it contains no accounting or resource allowance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Scratch {
    bindings: usize,
    guards: usize,
    locations: usize,
}

struct Callees<'r, 'm, 'a> {
    resources: &'r Resources<'m>,
    result: Vec<usize>,
    node: std::marker::PhantomData<CheckedNode<'a>>,
}

impl<'a> filament_walk::Walk for Callees<'_, '_, 'a> {
    type Node = CheckedNode<'a>;
    type Frame = ();
    type Stop = Stop;

    fn enter(
        &mut self,
        node: Self::Node,
        below: &mut filament_walk::Children<'_, Self::Node>,
    ) -> std::ops::ControlFlow<Self::Stop, Self::Frame> {
        if let Err(stop) = self.resources.poll() {
            return std::ops::ControlFlow::Break(stop);
        }
        if let NodeKind::Call { function, .. } = node.kind() {
            self.result.push(*function);
        }
        for child in node.children() {
            below.push(child);
        }
        std::ops::ControlFlow::Continue(())
    }

    fn exit(&mut self, (): Self::Frame) -> std::ops::ControlFlow<Self::Stop> {
        std::ops::ControlFlow::Continue(())
    }
}

impl<'a> Source<'a> {
    pub(super) fn scratch(&self) -> Scratch {
        Scratch {
            bindings: self.bindings.len(),
            guards: self.guards.len(),
            locations: self.locations.len(),
        }
    }

    pub(super) fn release(&mut self, mark: Scratch) {
        self.bindings.truncate(mark.bindings);
        self.guards.truncate(mark.guards);
        self.locations.truncate(mark.locations);
    }

    pub(super) fn scoped<T>(
        &mut self,
        operation: impl FnOnce(&mut Self) -> Result<T, Stop>,
    ) -> Result<T, Stop> {
        let mark = self.scratch();
        let result = operation(self);
        self.release(mark);
        result
    }
    pub(super) fn head(
        &mut self,
        mut cursor: Cursor<'a>,
        resources: &Resources<'_>,
    ) -> Result<Head<'a>, Stop> {
        loop {
            match self.inspect(cursor, resources)? {
                Instruction::Forward(value) => cursor = value,
                Instruction::Let(slot, value, body) => {
                    cursor = self.let_body(cursor, slot, value, body)?
                }
                Instruction::Call(function, arguments) => match self
                    .enter(cursor, function, arguments, resources)?
                {
                    Entered::Body(body) => cursor = body,
                    Entered::Recursive { arguments, .. } => return Ok(Head::Recursive(arguments)),
                },
                instruction => return Ok(Head::Node(instruction)),
            }
        }
    }
    pub(super) fn register(&self, index: usize, at: Cursor<'a>) -> Cursor<'a> {
        Cursor {
            origin: Origin::Register(index),
            environment: None,
            ..at
        }
    }
    #[cfg(test)]
    pub(super) fn new(graph: &'a SourceCheckedGraph) -> Self {
        Self::with_functions(Some(graph.checked().functions()))
    }

    pub(super) fn with_functions(functions: Option<&'a CheckedFunctions>) -> Self {
        Self {
            functions,
            bindings: Vec::new(),
            guards: Vec::new(),
            locations: vec![Location {
                parent: None,
                step: Step::Root,
            }],
            recursive: BTreeMap::new(),
        }
    }

    pub(super) fn root(&self, term: &'a HybridTerm) -> Cursor<'a> {
        Cursor {
            origin: Origin::Term(term),
            environment: None,
            location: 0,
        }
    }

    fn location(&mut self, parent: usize, step: Step) -> usize {
        let result = self.locations.len();
        self.locations.push(Location {
            parent: Some(parent),
            step,
        });
        result
    }

    /// Reconstruct a public diagnostic only when it is needed.
    pub(super) fn locus(&self, cursor: Cursor<'a>) -> TermLocus {
        let mut pending = Vec::new();
        let mut current = Some(cursor.location);
        while let Some(index) = current {
            pending.push(index);
            current = self.locations[index].parent;
        }
        let mut result = TermLocus::default();
        for index in pending.into_iter().rev() {
            match self.locations[index].step {
                Step::Root => {}
                Step::Term(edge) => result.term.push(edge),
                Step::Body(function, node) => result.body.push((function, node)),
            }
        }
        result
    }

    fn term_child(&mut self, cursor: Cursor<'a>, term: &'a HybridTerm, edge: usize) -> Cursor<'a> {
        let location = self.location(cursor.location, Step::Term(edge));
        Cursor {
            origin: Origin::Term(term),
            location,
            ..cursor
        }
    }

    fn body_child(
        &mut self,
        cursor: Cursor<'a>,
        function: CheckedFunctionRef,
        node: CheckedNode<'a>,
    ) -> Cursor<'a> {
        // Replace the innermost body position, retaining the call stack.
        let parent = self.locations[cursor.location]
            .parent
            .expect("body has an enclosing call locus");
        let location = self.location(parent, Step::Body(function, node.id().index()));
        Cursor {
            origin: Origin::Body(function, node),
            location,
            ..cursor
        }
    }

    fn binding(
        &self,
        mut environment: Option<usize>,
        slot: usize,
        resources: &Resources<'_>,
    ) -> Result<Option<Cursor<'a>>, Stop> {
        while let Some(index) = environment {
            resources.poll()?;
            let binding = &self.bindings[index];
            if binding.slot == slot {
                return Ok(Some(binding.value));
            }
            environment = binding.parent;
        }
        Ok(None)
    }

    fn bind(&mut self, parent: Option<usize>, slot: usize, value: Cursor<'a>) -> usize {
        let index = self.bindings.len();
        self.bindings.push(Binding {
            parent,
            slot,
            value,
        });
        index
    }

    fn guard(
        &mut self,
        value: Cursor<'a>,
        ty: &'a ValueType,
        role: RangeRole,
        location: usize,
        resources: &Resources<'_>,
    ) -> Result<Cursor<'a>, Stop> {
        if interval::numeric_bounds(ty, resources)?
            .is_none_or(|range| range.lower.is_none() && range.upper.is_none())
        {
            return Ok(value);
        }
        let index = self.guards.len();
        self.guards.push(Guard { value, ty, role });
        Ok(Cursor {
            origin: Origin::Guard(index),
            environment: None,
            location,
        })
    }

    #[implements("FSpec-FR-193-AC-12")]
    pub(super) fn inspect(
        &mut self,
        cursor: Cursor<'a>,
        resources: &Resources<'_>,
    ) -> Result<Instruction<'a>, Stop> {
        resources.poll()?;
        Ok(match cursor.origin {
            Origin::Register(index) => Instruction::Register(index),
            Origin::Guard(index) => {
                let guard = &self.guards[index];
                Instruction::Ranged(guard.value, guard.ty, guard.role)
            }
            Origin::Term(term) => match term {
                HybridTerm::Constant(value) => {
                    Instruction::Number(resources.numbers().copy_rational(value)?)
                }
                HybridTerm::Boolean(value) => Instruction::Boolean(*value),
                HybridTerm::Variable(index) => Instruction::Variable(index.get()),
                HybridTerm::ActivationVariable(index) => Instruction::Activation(index.get()),
                HybridTerm::Capture(index) => Instruction::Capture(index.get()),
                HybridTerm::Negate(value) => Instruction::Negate(self.term_child(cursor, value, 0)),
                HybridTerm::Not(value) => Instruction::Not(self.term_child(cursor, value, 0)),
                HybridTerm::Arithmetic(op, left, right) => Instruction::Arithmetic(
                    *op,
                    self.term_child(cursor, left, 0),
                    self.term_child(cursor, right, 1),
                ),
                HybridTerm::Compare(op, left, right) => Instruction::Compare(
                    *op,
                    self.term_child(cursor, left, 0),
                    self.term_child(cursor, right, 1),
                ),
                HybridTerm::Logic(op, left, right) => Instruction::Logic(
                    *op,
                    self.term_child(cursor, left, 0),
                    self.term_child(cursor, right, 1),
                ),
                HybridTerm::Conditional(condition, yes, no) => Instruction::Conditional(
                    self.term_child(cursor, condition, 0),
                    self.term_child(cursor, yes, 1),
                    self.term_child(cursor, no, 2),
                ),
                HybridTerm::Call(function, arguments) => Instruction::Call(
                    *function,
                    arguments
                        .iter()
                        .enumerate()
                        .map(|(edge, value)| self.term_child(cursor, value, edge))
                        .collect(),
                ),
            },
            Origin::Body(function, node) => {
                let unsupported = ExpansionGap::UnsupportedBodyForm {
                    function,
                    node: node.id().index(),
                };
                let children = node
                    .children()
                    .into_iter()
                    .map(|node| self.body_child(cursor, function, node))
                    .collect::<Vec<_>>();
                match node.kind() {
                    NodeKind::Literal(literal) => match &literal.0 {
                        Value::Boolean(value) => Instruction::Boolean(*value),
                        Value::Integer(value) => {
                            Instruction::Number(resources.numbers().from_integer(value)?)
                        }
                        Value::Rational(value) => {
                            Instruction::Number(resources.numbers().copy_rational(value)?)
                        }
                        Value::Decimal(value) => Instruction::Number(
                            value
                                .normalized()
                                .to_rational(resources.bounds(), resources.storage())?,
                        ),
                        _ => return Err(unsupported.into()),
                    },
                    NodeKind::Local(slot) => Instruction::Forward(
                        self.binding(cursor.environment, *slot, resources)?
                            .ok_or(unsupported)?,
                    ),
                    NodeKind::Let { slot, .. } => Instruction::Let(*slot, children[0], children[1]),
                    NodeKind::If { .. } => {
                        Instruction::Conditional(children[0], children[1], children[2])
                    }
                    NodeKind::Arithmetic(operator, ..) => Instruction::Arithmetic(
                        match operator {
                            Arithmetic::Add => ArithmeticOp::Add,
                            Arithmetic::Subtract => ArithmeticOp::Sub,
                            Arithmetic::Multiply => ArithmeticOp::Mul,
                        },
                        children[0],
                        children[1],
                    ),
                    NodeKind::Rational { operator, .. } | NodeKind::Decimal { operator, .. } => {
                        Instruction::Arithmetic(
                            match operator {
                                ArithmeticOperator::Add => ArithmeticOp::Add,
                                ArithmeticOperator::Subtract => ArithmeticOp::Sub,
                                ArithmeticOperator::Multiply => ArithmeticOp::Mul,
                                ArithmeticOperator::Divide => ArithmeticOp::Div,
                            },
                            children[0],
                            children[1],
                        )
                    }
                    NodeKind::Divide { .. } => {
                        Instruction::Arithmetic(ArithmeticOp::Div, children[0], children[1])
                    }
                    NodeKind::Negate(_)
                    | NodeKind::RationalNegate(..)
                    | NodeKind::DecimalNegate(..) => Instruction::Negate(children[0]),
                    NodeKind::Order(operator, ..) => Instruction::Compare(
                        match operator {
                            OrderingOperator::Less => CompareOp::Lt,
                            OrderingOperator::LessOrEqual => CompareOp::Le,
                            OrderingOperator::Greater => CompareOp::Gt,
                            OrderingOperator::GreaterOrEqual => CompareOp::Ge,
                        },
                        children[0],
                        children[1],
                    ),
                    NodeKind::Equality(operator, ..) => Instruction::Compare(
                        match operator {
                            EqualityOperator::Equal => CompareOp::Eq,
                            EqualityOperator::NotEqual => CompareOp::Ne,
                        },
                        children[0],
                        children[1],
                    ),
                    NodeKind::Connective(operator, ..) => Instruction::Logic(
                        match operator {
                            Connective::And => LogicOp::And,
                            Connective::Or => LogicOp::Or,
                            Connective::Implies => LogicOp::Implies,
                        },
                        children[0],
                        children[1],
                    ),
                    NodeKind::Not(_) => Instruction::Not(children[0]),
                    NodeKind::Coerce(..)
                    | NodeKind::ConvertScalar(..)
                    | NodeKind::ConvertDecimal(..) => Instruction::Forward(children[0]),
                    NodeKind::Call { function, .. } => {
                        Instruction::Call(CheckedFunctionRef::new(*function), children)
                    }
                    _ => return Err(unsupported.into()),
                }
            }
        })
    }

    pub(super) fn let_body(
        &mut self,
        cursor: Cursor<'a>,
        slot: usize,
        value: Cursor<'a>,
        mut body: Cursor<'a>,
    ) -> Result<Cursor<'a>, Stop> {
        if let Origin::Body(function, _) = cursor.origin {
            let functions = self
                .functions
                .ok_or(ExpansionGap::UnreachableFunction(function))?;
            let state = functions
                .function_state(function.get())
                .ok_or(ExpansionGap::UnreachableFunction(function))?;
            if slot
                >= state.slots().max(
                    functions
                        .callable(state.name())
                        .map_or(0, |signature| signature.parameters().len()),
                )
            {
                return Err(ExpansionGap::UnsupportedBodyForm {
                    function,
                    node: match body.origin {
                        Origin::Body(_, node) => node.id().index(),
                        _ => unreachable!("a checked let retains its checked body"),
                    },
                }
                .into());
            }
        }
        body.environment = Some(self.bind(cursor.environment, slot, value));
        Ok(body)
    }

    fn callees(&self, function: usize, resources: &Resources<'_>) -> Result<Vec<usize>, Stop> {
        let Some(state) = self
            .functions
            .and_then(|functions| functions.function_state(function))
        else {
            return Ok(Vec::new());
        };
        let mut walk = Callees {
            resources,
            result: Vec::new(),
            node: std::marker::PhantomData,
        };
        match filament_walk::walk(&mut walk, state.body()) {
            std::ops::ControlFlow::Continue(()) => Ok(walk.result),
            std::ops::ControlFlow::Break(stop) => Err(stop),
        }
    }

    pub(super) fn recursive(
        &mut self,
        function: usize,
        resources: &Resources<'_>,
    ) -> Result<bool, Stop> {
        if let Some(answer) = self.recursive.get(&function) {
            return Ok(*answer);
        }
        let mut pending = self.callees(function, resources)?;
        let mut seen = BTreeSet::new();
        let mut answer = false;
        while let Some(next) = pending.pop() {
            resources.poll()?;
            if next == function {
                answer = true;
                break;
            }
            if seen.insert(next) {
                pending.extend(self.callees(next, resources)?);
            }
        }
        self.recursive.insert(function, answer);
        Ok(answer)
    }

    #[implements("FSpec-FR-193-AC-12")]
    pub(super) fn enter(
        &mut self,
        cursor: Cursor<'a>,
        function: CheckedFunctionRef,
        arguments: Vec<Cursor<'a>>,
        resources: &Resources<'_>,
    ) -> Result<Entered<'a>, Stop> {
        let functions = self
            .functions
            .ok_or(ExpansionGap::UnreachableFunction(function))?;
        let state = functions
            .function_state(function.get())
            .ok_or(ExpansionGap::UnreachableFunction(function))?;
        let signature = functions
            .callable(state.name())
            .ok_or(ExpansionGap::UnreachableFunction(function))?;
        if signature.parameters().len() != arguments.len() {
            return Err(ExpansionGap::UnreachableFunction(function).into());
        }
        if !matches!(signature.result(), ValueType::Boolean)
            && interval::numeric_bounds(signature.result(), resources)?.is_none()
        {
            return Err(ExpansionGap::UnsupportedBodyForm {
                function,
                node: state.body().id().index(),
            }
            .into());
        }
        let arguments = arguments
            .into_iter()
            .zip(signature.parameters())
            .enumerate()
            .map(|(slot, (argument, (_, ty)))| {
                self.guard(
                    argument,
                    ty,
                    RangeRole::Parameter(function, slot),
                    cursor.location,
                    resources,
                )
            })
            .collect::<Result<Vec<_>, Stop>>()?;
        if self.recursive(function.get(), resources)? {
            return Ok(Entered::Recursive {
                function,
                arguments,
                measured: signature
                    .parameters()
                    .iter()
                    .map(|(_, ty)| matches!(ty, ValueType::Integer | ValueType::Int(_)))
                    .collect(),
                result: signature.result(),
            });
        }
        let body = self.body(cursor, function, &arguments)?;
        Ok(Entered::Body(self.guard(
            body,
            signature.result(),
            RangeRole::Result(function),
            cursor.location,
            resources,
        )?))
    }

    /// Enter a raw checked body. Recursive execution uses the same operation
    /// after binding its argument values; no checker expression is consulted.
    pub(super) fn body(
        &mut self,
        cursor: Cursor<'a>,
        function: CheckedFunctionRef,
        arguments: &[Cursor<'a>],
    ) -> Result<Cursor<'a>, Stop> {
        let state = self
            .functions
            .and_then(|functions| functions.function_state(function.get()))
            .ok_or(ExpansionGap::UnreachableFunction(function))?;
        let mut environment = None;
        for (slot, argument) in arguments.iter().enumerate() {
            environment = Some(self.bind(environment, slot, *argument));
        }
        let location = self.location(
            cursor.location,
            Step::Body(function, state.body().id().index()),
        );
        Ok(Cursor {
            origin: Origin::Body(function, state.body()),
            environment,
            location,
        })
    }

    /// Validate the entire expansion order, including unused arguments and let
    /// values. This is original uncharged preparation, with borrowed controls.
    pub(super) fn validate(
        &mut self,
        root: Cursor<'a>,
        resources: &Resources<'_>,
    ) -> Result<(), Stop> {
        self.scoped(|source| source.validate_inner(root, resources))
    }

    fn validate_inner(&mut self, root: Cursor<'a>, resources: &Resources<'_>) -> Result<(), Stop> {
        enum Task<'a> {
            Read(Cursor<'a>),
            Enter(Cursor<'a>, CheckedFunctionRef, Vec<Cursor<'a>>),
            Let(Cursor<'a>, usize, Cursor<'a>, Cursor<'a>),
        }
        let mut pending = vec![Task::Read(root)];
        while let Some(task) = pending.pop() {
            resources.poll()?;
            match task {
                Task::Enter(cursor, function, arguments) => {
                    if let Entered::Body(body) =
                        self.enter(cursor, function, arguments, resources)?
                    {
                        pending.push(Task::Read(body));
                    }
                }
                Task::Let(cursor, slot, value, body) => {
                    pending.push(Task::Read(self.let_body(cursor, slot, value, body)?))
                }
                Task::Read(cursor) => match self.inspect(cursor, resources)? {
                    Instruction::Forward(value)
                    | Instruction::Negate(value)
                    | Instruction::Not(value)
                    | Instruction::Ranged(value, ..) => pending.push(Task::Read(value)),
                    Instruction::Arithmetic(_, left, right)
                    | Instruction::Compare(_, left, right)
                    | Instruction::Logic(_, left, right) => {
                        pending.push(Task::Read(right));
                        pending.push(Task::Read(left));
                    }
                    Instruction::Conditional(condition, yes, no) => {
                        pending.push(Task::Read(no));
                        pending.push(Task::Read(yes));
                        pending.push(Task::Read(condition));
                    }
                    Instruction::Let(slot, value, body) => {
                        pending.push(Task::Let(cursor, slot, value, body));
                        pending.push(Task::Read(value));
                    }
                    Instruction::Call(function, arguments) => {
                        pending.push(Task::Enter(cursor, function, arguments.clone()));
                        pending.extend(arguments.into_iter().rev().map(Task::Read));
                    }
                    Instruction::Register(_)
                    | Instruction::Number(_)
                    | Instruction::Boolean(_)
                    | Instruction::Variable(_)
                    | Instruction::Activation(_)
                    | Instruction::Capture(_) => {}
                },
            }
        }
        Ok(())
    }
}
