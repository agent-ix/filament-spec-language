// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned explicit continuations for checked finite bodies and calls.

use filament_exact::SemanticStop;
use ix_trace_rs::implements;

use super::bare_cursor::{Cursor, World};
use super::carried_sum;
use super::hyper::{Context, Stack};
use super::ordering::{Application, Position};
use super::stop::{admit_size, fault, poll, Halt};
use super::{collections, frames::Frame, ordering, scalar::Scalar, union, values::Values};
use filament_checked::model::expression::CheckedExpression;
use filament_checked::node::{Connective, NodeKind, Visit};
use filament_checked::CheckedNode;
use filament_eval::Exec;
use filament_eval::{Evaluation, FamilyOutcome, FamilyResult, LiveContext};
use filament_exact::Stop;
use filament_exact::Undefined;
use filament_exact::{
    evaluate_ieee, IeeeFlags, IeeeOperation, IeeeValue, IeeeWidth, Integer, IntegerInterval,
    Outcome, Rational, Value, ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::loss::LocatedLoss;
use filament_semantic_value::loss::ValueLoss;
use filament_semantic_value::quantity::UnitScope;
use filament_semantic_value::quantity::{evaluate_quantity_unit, QuantityOperation};
use fsl_eval::value::collections::ValueCollectionHalt as CollectionHalt;
use fsl_eval::value::collections::{Absorbed, Flow, Iteration, Sequence, Shape, Spec};
use fsl_eval::value::stop::from_stop as outcome_from_stop;
use fsl_eval::value::stop::into_stop as outcome_into_stop;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use std::mem;

struct Package<'a> {
    world: World<'a>,
    units: UnitScope<'a>,
}

enum Task<'a, N: Cursor<'a>> {
    Eval(N),
    At(N, Position),
    Apply(N, Application, Option<IntegerInterval>),
    Bind(usize),
    Branch(N),
    Short(N, Option<Position>),
    Retain,
    Select(N),
    Element,
    Return,
    Guard {
        node: N,
        function: usize,
        arguments: Vec<Value>,
        failure: filament_eval::PreconditionFailure,
    },
    Restore(Box<Package<'a>>),
    Iterate(N, Box<Iteration>),
    Sequence(N, Box<Sequence>),
}

pub(super) struct Driver<'a, 'run, N: Cursor<'a> = CheckedNode<'a>> {
    world: World<'a>,
    objects: &'a ObjectEnvironment,
    exec: &'run Exec<'run>,
    live: &'run mut LiveContext,
    units: UnitScope<'a>,
    values: Vec<Value>,
    provenance: Vec<bool>,
    context: Option<&'run Context<'a>>,
    frames: Vec<Frame>,
    tasks: Vec<Task<'a, N>>,
    losses: Vec<LocatedLoss>,
    imported: Vec<N>,
}

impl<'a, 'run> Driver<'a, 'run, CheckedNode<'a>> {
    #[implements("FR-898-AC-6", "FR-049-AC-6")]
    pub(super) fn run(
        graph: &'a SourceCheckedGraph,
        expression: &'a CheckedExpression,
        arguments: Vec<Value>,
        objects: &'a ObjectEnvironment,
        exec: &'run Exec<'run>,
        live: &'run mut LiveContext,
    ) -> Result<Evaluation, fsl_foundation::diagnostic::FaultEnvelope> {
        Self::new(World::Source(graph), objects, exec, live, None).cursor_root(
            expression.body().root(),
            expression.slots(),
            Some(expression.formed_units()),
            arguments,
        )
    }
    #[implements("FR-898-AC-6", "FR-049-AC-6")]
    pub(super) fn function(
        graph: &'a SourceCheckedGraph,
        function: filament_checked::model::function::FunctionState<'a>,
        arguments: Vec<Value>,
        objects: &'a ObjectEnvironment,
        exec: &'run Exec<'run>,
        live: &'run mut LiveContext,
    ) -> Result<Evaluation, fsl_foundation::diagnostic::FaultEnvelope> {
        Self::new(World::Source(graph), objects, exec, live, None).cursor_root(
            function.body(),
            function.slots(),
            Some(function.formed_units()),
            arguments,
        )
    }
}

impl<'a, 'run, N: Cursor<'a>> Driver<'a, 'run, N> {
    /// Initialize the shared evaluator state for one source or admitted world.
    pub(super) fn new(
        world: World<'a>,
        objects: &'a ObjectEnvironment,
        exec: &'run Exec<'run>,
        live: &'run mut LiveContext,
        context: Option<&'run Context<'a>>,
    ) -> Self {
        let units = UnitScope::new(world.types().units());
        Self {
            world,
            objects,
            exec,
            live,
            units,
            values: Vec::new(),
            provenance: Vec::new(),
            context,
            frames: Vec::new(),
            tasks: Vec::new(),
            losses: Vec::new(),
            imported: Vec::new(),
        }
    }

    #[implements("FR-487-AC-3", "FR-487-AC-9", "FR-487-AC-12")]
    #[implements("FR-898-AC-6", "FR-049-AC-6")]
    /// Evaluate a checked root using this driver's retained execution context.
    pub(super) fn cursor_root(
        mut self,
        root: N,
        slots: usize,
        formed: Option<&filament_checked::model::function::FormedUnits>,
        arguments: Vec<Value>,
    ) -> Result<Evaluation, fsl_foundation::diagnostic::FaultEnvelope> {
        if let Some(formed) = formed {
            let unseeded =
                mem::replace(&mut self.units, UnitScope::new(self.world.types().units()));
            match unseeded.seed(formed.units(), self.exec.bounds(), self.exec.builder()) {
                Ok(units) => self.units = units,
                Err(stop) => {
                    return Ok(Evaluation {
                        outcome: FamilyOutcome::Evaluated(outcome_from_stop(Err(stop))),
                        location: None,
                        losses: Vec::new(),
                        stop: None,
                        peak_live_occurrences: 0,
                    })
                }
            }
        }
        let flags = self.context.map_or_else(
            || vec![false; slots.max(arguments.len())],
            |context| context.root_flags(slots, arguments.len()),
        );
        self.frames
            .push(Frame::expression(slots, arguments).with_provenance(flags));
        self.tasks.push(Task::Eval(root));
        let result = self.drive(root);
        for frame in self.frames.drain(..).rev() {
            frame.close(self.live);
        }
        result
    }

    fn stack(&mut self) -> Stack<'a, '_> {
        Stack {
            values: &mut self.values,
            flags: &mut self.provenance,
            context: self.context,
        }
    }
    fn push(&mut self, value: Value) {
        self.push_forwarded(value, false);
    }
    fn push_forwarded(&mut self, value: Value, flag: bool) {
        self.values.push(value);
        self.provenance.push(flag);
    }

    #[implements("FR-898-AC-6", "FR-049-AC-6")]
    fn drive(&mut self, root: N) -> Result<Evaluation, fsl_foundation::diagnostic::FaultEnvelope> {
        while let Some(task) = self.tasks.pop() {
            let site = match &task {
                Task::Eval(n)
                | Task::At(n, _)
                | Task::Apply(n, ..)
                | Task::Branch(n)
                | Task::Short(n, _)
                | Task::Select(n)
                | Task::Iterate(n, _)
                | Task::Sequence(n, _) => *n,
                Task::Guard { node, .. } => *node,
                _ => root,
            };
            if let Err(halt) = self.step(task) {
                let site = self.imported.first().copied().unwrap_or(site);
                if let Halt::Recorded(stop) = &halt {
                    let location = site.location().cloned();
                    return Ok(Evaluation {
                        outcome: FamilyOutcome::Stopped(stop.clone()),
                        location,
                        losses: Vec::new(),
                        stop: Some(Box::new(stop.clone())),
                        peak_live_occurrences: self.live.peak(),
                    });
                }
                let (outcome, location) = match halt {
                    Halt::Fault(fault) => return Err(fault),
                    Halt::Family(result) => (
                        FamilyOutcome::FamilyEvaluated(result),
                        site.location().cloned(),
                    ),
                    Halt::Stop(Stop::Semantic(SemanticStop::Refused(
                        filament_exact::Refusal::CheckedInvariant { cause },
                    ))) => {
                        return Err(InternalFault::from_kernel(
                            "S6a",
                            "checked-program-invariant",
                            cause,
                        )
                        .into())
                    }
                    Halt::Stop(stop) => (
                        FamilyOutcome::Evaluated(outcome_from_stop(Err(stop))),
                        site.location().cloned(),
                    ),
                    Halt::Recorded(_) => unreachable!("recorded stop returned above"),
                    Halt::Located { stop, location } => {
                        let stop = match *stop {
                            Stop::Semantic(SemanticStop::Refused(
                                filament_exact::Refusal::CheckedInvariant { cause },
                            )) => {
                                return Err(InternalFault::from_kernel(
                                    "S6a",
                                    "checked-program-invariant",
                                    cause,
                                )
                                .into())
                            }
                            stop => stop,
                        };
                        let location = self
                            .imported
                            .first()
                            .and_then(|call| call.location().cloned())
                            .or(location);
                        (
                            FamilyOutcome::Evaluated(outcome_from_stop(Err(stop))),
                            location,
                        )
                    }
                };
                return Ok(Evaluation {
                    outcome,
                    location,
                    losses: Vec::new(),
                    stop: None,
                    peak_live_occurrences: self.live.peak(),
                });
            }
        }
        let value = self.pop().map_err(|halt| match halt {
            Halt::Fault(fault) => fault,
            _ => InternalFault::new("S6a", "evaluation-result-stack-invalid").into(),
        })?;
        if !self.values.is_empty() {
            return Err(InternalFault::new("S6a", "evaluation-result-stack-invalid").into());
        }
        Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(value)),
            location: None,
            losses: mem::take(&mut self.losses),
            stop: None,
            peak_live_occurrences: self.live.peak(),
        })
    }

    #[implements("FR-898-AC-6", "FR-049-AC-6")]
    fn step(&mut self, task: Task<'a, N>) -> Result<(), Halt> {
        match task {
            Task::Eval(node) => self.eval(node),
            Task::At(node, position) => {
                match (position, node.kind()) {
                    (Position::Part, NodeKind::IeeeNumericEquality(..)) => {
                        self.tasks
                            .push(Task::Apply(node, Application::OrderingPart, None));
                        for child in node.children_iter().rev() {
                            self.tasks.push(Task::Eval(child));
                        }
                    }
                    (Position::NotPart, NodeKind::Not(inner)) => {
                        self.tasks
                            .push(Task::Apply(node, Application::Standalone, None));
                        self.tasks.push(Task::At(node.at(*inner), Position::Part));
                    }
                    (
                        Position::Ordering | Position::Parts | Position::Tail,
                        NodeKind::Connective(..),
                    ) => self.eval_at(node, Some(position))?,
                    _ => return Err(fault("ordering-composition-position-mismatch")),
                }
                Ok(())
            }
            Task::Apply(node, application, domain) => self.apply(node, application, domain),
            Task::Bind(slot) => {
                let (value, absent) = self.stack().forwarded()?;
                self.frame()?
                    .bind_forwarded(slot, value, absent)
                    .map_err(Halt::from)?;
                Ok(())
            }
            Task::Branch(node) => {
                let NodeKind::If {
                    then, otherwise, ..
                } = node.kind()
                else {
                    return Err(fault("evaluation-branch-node-expected"));
                };
                let value = self.boolean()?;
                self.tasks
                    .push(Task::Eval(node.at(if value { *then } else { *otherwise })));
                Ok(())
            }
            Task::Short(node, position) => {
                let NodeKind::Connective(connective, _, _, right) = node.kind() else {
                    return Err(fault("evaluation-connective-node-expected"));
                };
                let left = self.boolean()?;
                let stopped = match connective {
                    Connective::And => (!left).then_some(false),
                    Connective::Or => left.then_some(true),
                    Connective::Implies => (!left).then_some(true),
                };
                if let Some(value) = stopped {
                    self.exec.bounds().poll()?;
                    self.push(Value::Boolean(value));
                } else {
                    self.tasks.push(Task::Retain);
                    let right = node.at(*right);
                    self.push_operand(right, position.map(|position| position.right(right)));
                }
                Ok(())
            }
            Task::Retain => {
                let value = self.boolean()?;
                self.exec.bounds().poll()?;
                self.push(Value::Boolean(value));
                Ok(())
            }
            Task::Select(node) => {
                let value = self.pop()?;
                let types = self.world.types();
                let exec = self.exec;
                let body = union::select(types, node, value, self.frame()?, exec)?;
                self.tasks.push(Task::Eval(body));
                Ok(())
            }
            Task::Element => Ok(poll(self.exec)?),
            Task::Return => {
                self.frames
                    .pop()
                    .ok_or_else(|| fault("evaluation-return-frame-missing"))?
                    .close(self.live);
                Ok(())
            }
            Task::Guard {
                node,
                function,
                arguments,
                failure,
            } => {
                let holds = self.boolean()?;
                self.frames
                    .pop()
                    .ok_or_else(|| fault("evaluation-return-frame-missing"))?
                    .close(self.live);
                if !holds {
                    return Err(Halt::Family(FamilyResult::Undefined(Box::new(
                        filament_eval::StateModelUndefined::PreconditionFalse(failure),
                    ))));
                }
                let (body, slots) = node
                    .callee(self.world.graph(), function)
                    .ok_or_else(|| fault("evaluation-callable-unresolved"))?;
                let frame = match Frame::call(slots, arguments, self.exec, self.live) {
                    Outcome::Completed(frame) => frame,
                    Outcome::Stopped(stop) => return Err(stop.into()),
                };
                self.frames.push(frame);
                self.tasks.push(Task::Return);
                self.tasks.push(Task::Eval(body));
                Ok(())
            }
            Task::Restore(package) => {
                self.world = package.world;
                self.units = package.units;
                self.imported.pop();
                Ok(())
            }
            Task::Iterate(node, state) => self.iterate(node, state),
            Task::Sequence(node, state) => self.sequence(node, state),
        }
    }

    fn push_operand(&mut self, node: N, position: Option<Position>) {
        self.tasks.push(match position {
            Some(position) => Task::At(node, position),
            None => Task::Eval(node),
        });
    }

    fn eval(&mut self, node: N) -> Result<(), Halt> {
        let position = ordering::composition(node).then_some(Position::Ordering);
        self.eval_at(node, position)
    }

    fn eval_at(&mut self, node: N, position: Option<Position>) -> Result<(), Halt> {
        match node.kind() {
            NodeKind::Literal(literal) => {
                let value = literal
                    .0
                    .checked_copy(self.exec.bounds(), self.exec.builder())?;
                self.push(value);
                return Ok(());
            }
            NodeKind::Local(slot) => {
                let exec = self.exec;
                let value = self
                    .frame()?
                    .read(*slot)
                    .map_err(Halt::from)?
                    .checked_copy(exec.bounds(), exec.builder())?;
                let absent = self.frame()?.is_absent(*slot).map_err(Halt::from)?;
                self.push_forwarded(value, absent);
                return Ok(());
            }
            NodeKind::ReferenceLiteral {
                object_type,
                identity,
            } => {
                let value = self
                    .context
                    .ok_or_else(|| fault("reference-literal-subject-binding-exists"))?
                    .reference(node, self.world, object_type, identity, self.exec)?;
                self.push(value);
                return Ok(());
            }
            NodeKind::Let {
                slot, value, body, ..
            } => {
                self.tasks.push(Task::Eval(node.at(*body)));
                self.tasks.push(Task::Bind(*slot));
                self.tasks.push(Task::Eval(node.at(*value)));
                return Ok(());
            }
            NodeKind::If { condition, .. } => {
                self.tasks.push(Task::Branch(node));
                self.tasks.push(Task::Eval(node.at(*condition)));
                return Ok(());
            }
            NodeKind::Connective(_, _, left, _) => {
                self.tasks.push(Task::Short(node, position));
                self.push_operand(node.at(*left), position.and_then(Position::left));
                return Ok(());
            }
            NodeKind::Coerce(inner, domain)
                if matches!(node.at(*inner).kind(), NodeKind::IntegerDivision { .. }) =>
            {
                let inner = node.at(*inner);
                self.tasks.push(Task::Apply(
                    inner,
                    Application::Standalone,
                    Some(domain.checked_copy(self.exec.bounds(), self.exec.builder())?),
                ));
                for child in inner.children_iter().rev() {
                    self.tasks.push(Task::Eval(child));
                }
                return Ok(());
            }
            NodeKind::Collection { elements, .. } => {
                self.tasks
                    .push(Task::Apply(node, Application::Standalone, None));
                for element in elements.iter().rev() {
                    self.tasks.push(Task::Eval(node.at(*element)));
                    self.tasks.push(Task::Element);
                }
                return Ok(());
            }
            NodeKind::Map { .. } => {
                return Err(Halt::Family(FamilyResult::Refused(Box::new(
                    fsl_eval::value::UnsupportedConstruct {
                        what: "map construction",
                    },
                ))))
            }
            NodeKind::Query { source, .. } => {
                self.tasks
                    .push(Task::Apply(node, Application::Standalone, None));
                self.tasks.push(Task::Eval(node.at(*source)));
                return Ok(());
            }
            NodeKind::Fold {
                source, identity, ..
            } => {
                self.tasks
                    .push(Task::Apply(node, Application::Standalone, None));
                if let Some(identity) = identity {
                    self.tasks.push(Task::Eval(node.at(*identity)));
                }
                self.tasks.push(Task::Eval(node.at(*source)));
                return Ok(());
            }
            NodeKind::Seq { low, high, .. } => {
                self.tasks
                    .push(Task::Apply(node, Application::Standalone, None));
                self.tasks.push(Task::Eval(node.at(*high)));
                self.tasks.push(Task::Eval(node.at(*low)));
                return Ok(());
            }
            NodeKind::Case { scrutinee, .. } => {
                self.tasks.push(Task::Select(node));
                self.tasks.push(Task::Eval(node.at(*scrutinee)));
                return Ok(());
            }
            NodeKind::AllInstances { population }
                if matches!(
                    node.at(*population).kind(),
                    NodeKind::NamedPopulation { .. }
                ) =>
            {
                self.tasks
                    .push(Task::Apply(node, Application::Standalone, None));
                return Ok(());
            }
            NodeKind::Lookup {
                population,
                reference,
                ..
            } if matches!(
                node.at(*population).kind(),
                NodeKind::NamedPopulation { .. }
            ) =>
            {
                self.tasks
                    .push(Task::Apply(node, Application::Standalone, None));
                self.tasks.push(Task::Eval(node.at(*reference)));
                return Ok(());
            }
            NodeKind::Pre(inner) => {
                // Checked value entries have no pre observation. A root pre is
                // rejected at admission; reusable checked bodies cannot capture it.
                self.tasks.push(Task::Eval(node.at(*inner)));
                return Ok(());
            }
            _ => {}
        }
        self.tasks
            .push(Task::Apply(node, Application::Standalone, None));
        for child in node.children_iter().rev() {
            self.tasks.push(Task::Eval(child));
        }
        Ok(())
    }

    #[implements("FR-898-AC-6", "FR-049-AC-6")]
    fn apply(
        &mut self,
        node: N,
        application: Application,
        domain: Option<IntegerInterval>,
    ) -> Result<(), Halt> {
        if let Some(value) = (Scalar {
            scope: self.world,
            units: &mut self.units,
            stack: Stack {
                values: &mut self.values,
                flags: &mut self.provenance,
                context: self.context,
            },
            losses: &mut self.losses,
            exec: self.exec,
        })
        .apply(node, domain)?
        {
            self.push(value);
            return Ok(());
        }
        if let Some(value) = (Values {
            scope: self.world,
            units: &mut self.units,
            stack: Stack {
                values: &mut self.values,
                flags: &mut self.provenance,
                context: self.context,
            },
            losses: &mut self.losses,
            exec: self.exec,
        })
        .apply(node, application)?
        {
            self.push(value);
            return Ok(());
        }
        match node.kind() {
            NodeKind::Call {
                function,
                arguments,
            } => {
                let (body, slots) = node
                    .callee(self.world.graph(), *function)
                    .ok_or_else(|| fault("evaluation-callable-unresolved"))?;
                let (arguments, flags) = self.stack().arguments_forwarded(arguments.len())?;
                let frame = match Frame::call(slots, arguments, self.exec, self.live) {
                    Outcome::Completed(frame) => frame,
                    Outcome::Stopped(stop) => return Err(stop.into()),
                };
                self.frames.push(frame.with_provenance(flags));
                self.tasks.push(Task::Return);
                self.tasks.push(Task::Eval(body));
                Ok(())
            }
            NodeKind::ImportedCall {
                callee,
                function,
                arguments,
            } => {
                let graph = self
                    .world
                    .imported(callee)
                    .ok_or_else(|| fault("evaluation-imported-graph-unresolved"))?;
                let (body, slots) = node
                    .callee(Some(graph), *function)
                    .ok_or_else(|| fault("evaluation-callable-unresolved"))?;
                let (arguments, flags) = self.stack().arguments_forwarded(arguments.len())?;
                let frame = match Frame::call(slots, arguments, self.exec, self.live) {
                    Outcome::Completed(frame) => frame,
                    Outcome::Stopped(stop) => return Err(stop.into()),
                };
                self.frames.push(frame.with_provenance(flags));
                let old = Package {
                    world: self.world,
                    units: mem::replace(
                        &mut self.units,
                        UnitScope::new(graph.checked().scope().types().units()),
                    ),
                };
                self.world = World::Source(graph);
                self.imported.push(node);
                self.tasks.push(Task::Restore(Box::new(old)));
                self.tasks.push(Task::Return);
                self.tasks.push(Task::Eval(body));
                Ok(())
            }
            NodeKind::Query { .. } | NodeKind::Fold { .. } => self.start_iteration(node),
            NodeKind::Seq { .. } => {
                let (Value::Integer(high), Value::Integer(low)) = (self.pop()?, self.pop()?) else {
                    return Err(fault("seq-integer-bounds-expected"));
                };
                self.sequence(node, Box::new(collections::sequence_new(low, high)))
            }
            NodeKind::Attribute { .. }
            | NodeKind::Navigate { .. }
            | NodeKind::PlaceReference { .. }
            | NodeKind::PlacePresence { .. }
            | NodeKind::SlotPresence { .. }
            | NodeKind::AllInstances { .. }
            | NodeKind::Lookup { .. }
            | NodeKind::Dispatch { .. }
            | NodeKind::Reaches { .. }
            | NodeKind::ReachesEnd { .. }
            | NodeKind::ProtocolReference { .. }
            | NodeKind::StepRead { .. }
            | NodeKind::PopulationObjects { .. }
            | NodeKind::NamedPopulation { .. }
            | NodeKind::History { .. } => self.model(node),
            NodeKind::Literal(..)
            | NodeKind::ReferenceLiteral { .. }
            | NodeKind::Coerce(..)
            | NodeKind::Local(..)
            | NodeKind::Let { .. }
            | NodeKind::If { .. }
            | NodeKind::Arithmetic(..)
            | NodeKind::IntegerDivision { .. }
            | NodeKind::Negate(..)
            | NodeKind::Divide { .. }
            | NodeKind::Rational { .. }
            | NodeKind::RationalNegate(..)
            | NodeKind::Decimal { .. }
            | NodeKind::DecimalNegate(..)
            | NodeKind::Ieee(..)
            | NodeKind::IeeeSquareRoot(..)
            | NodeKind::IeeeFloat32Fma(..)
            | NodeKind::IeeeFloat64Fma(..)
            | NodeKind::Quantity(..)
            | NodeKind::QuantityScale { .. }
            | NodeKind::QuantityScaleDiv { .. }
            | NodeKind::QuantityNegate(..)
            | NodeKind::QuantityPower(..)
            | NodeKind::ConvertDecimal(..)
            | NodeKind::Order(..)
            | NodeKind::Equality(..)
            | NodeKind::IeeeNumericEquality(..)
            | NodeKind::IeeeTotalOrder(..)
            | NodeKind::IeeeBitIdentical(..)
            | NodeKind::Connective(..)
            | NodeKind::Not(..)
            | NodeKind::Field { .. }
            | NodeKind::TupleProject { .. }
            | NodeKind::StepIdentityProject { .. }
            | NodeKind::Index { .. }
            | NodeKind::Present(..)
            | NodeKind::Value(..)
            | NodeKind::OptionSome(..)
            | NodeKind::Tuple { .. }
            | NodeKind::Record { .. }
            | NodeKind::Collection { .. }
            | NodeKind::Map { .. }
            | NodeKind::ConvertCollection { .. }
            | NodeKind::ConvertScalar(..)
            | NodeKind::ConvertText(..)
            | NodeKind::IeeeToRational(..)
            | NodeKind::Flatten(..)
            | NodeKind::Size(..)
            | NodeKind::Contains(..)
            | NodeKind::BytesLength(..)
            | NodeKind::BytesConcat(..)
            | NodeKind::DropFirst(..)
            | NodeKind::RemoveOne(..)
            | NodeKind::Pre(..)
            | NodeKind::Case { .. }
            | NodeKind::UnionValue { .. } => Err(fault("evaluation-apply-node-invalid")),
            #[cfg(seam_probe_eval_downstream)]
            NodeKind::__SeamProbe => Err(fault("compile-only-seam-probe")),
        }
    }

    fn frame(&mut self) -> Result<&mut Frame, Halt> {
        self.frames
            .last_mut()
            .ok_or_else(|| fault("evaluation-local-slot-unresolved"))
    }
    fn pop(&mut self) -> Result<Value, Halt> {
        self.stack().pop()
    }
    fn boolean(&mut self) -> Result<bool, Halt> {
        let Value::Boolean(value) = self.pop()? else {
            return Err(fault("boolean-value-expected"));
        };
        Ok(value)
    }
    fn arguments(&mut self, count: usize) -> Result<Vec<Value>, Halt> {
        self.stack().pop_many(count)
    }

    fn spec(node: N) -> Result<Spec<'a>, Halt> {
        let shape = match node.kind() {
            NodeKind::Query { visit, .. } => Shape::Query(*visit),
            NodeKind::Fold { .. } => Shape::Fold,
            _ => return Err(fault("iteration-node-invalid")),
        };
        Ok(Spec::new(shape, node.value_type()))
    }

    #[implements("FR-898-AC-6", "FR-049-AC-6")]
    fn start_iteration(&mut self, node: N) -> Result<(), Halt> {
        let (identity, reduce) = match node.kind() {
            NodeKind::Fold { identity, .. } => (
                if identity.is_some() {
                    Some(self.pop()?)
                } else {
                    None
                },
                identity.is_none(),
            ),
            NodeKind::Query { .. } => (None, false),
            _ => return Err(fault("iteration-node-invalid")),
        };
        let Value::Collection(source) = self.pop()? else {
            return Err(fault("collection-value-expected"));
        };
        let state = match collections::iteration_start(
            &Self::spec(node)?,
            source,
            identity,
            reduce,
            self.exec,
        ) {
            Ok(state) => state,
            Err(CollectionHalt::OnlyNotOne { .. }) => {
                let NodeKind::Query { source, .. } = node.kind() else {
                    return Err(fault("iteration-node-invalid"));
                };
                return Err(Halt::Family(FamilyResult::Undefined(Box::new(
                    fsl_eval::value::OnlyNotOneCause {
                        population: only_source_name(node.at(*source))?.to_owned(),
                        location: node.location().cloned(),
                        enclosing_row: None,
                    },
                ))));
            }
            Err(other) => return Err(other.into()),
        };
        self.iterate(node, Box::new(state))
    }

    #[implements("FR-898-AC-6", "FR-049-AC-6")]
    fn iterate(&mut self, node: N, mut state: Box<Iteration>) -> Result<(), Halt> {
        let spec = Self::spec(node)?;
        if state.awaiting {
            let result = self.pop()?;
            let body = match node.kind() {
                NodeKind::Query { body, .. } => node.at(*body),
                _ => node,
            };
            match collections::iteration_absorb(&mut state, &spec, result, |total, summand| {
                self.sum(node, body, total, summand)
            })? {
                Absorbed::Continue => {}
                Absorbed::Exit { found } => {
                    let value = collections::retain_scalar(Value::Boolean(found), self.exec)?;
                    self.push(value);
                    return Ok(());
                }
            }
        }
        match collections::iteration_next(&mut state, self.exec)? {
            Flow::Exhausted => {
                if spec.shape == Shape::Query(Visit::Sum)
                    && state.accumulator.is_none()
                    && !collections::is_exact_sum(spec.value_type)
                {
                    let zero = sum_zero(spec.value_type, self.exec)?;
                    if !sum_admits(spec.value_type, &zero, self.exec)? {
                        return Err(Stop::Semantic(SemanticStop::Undefined(
                            Undefined::SumOutOfDomain,
                        ))
                        .into());
                    }
                    state.accumulator = Some(zero);
                }
                let value = collections::iteration_finish(*state, &spec, false, self.exec)?.value;
                self.push(value);
            }
            Flow::Visit { element, .. } => {
                let body = match node.kind() {
                    NodeKind::Query { slot, body, .. } => {
                        self.frame()?.bind(*slot, element).map_err(Halt::from)?;
                        *body
                    }
                    NodeKind::Fold {
                        accumulator,
                        binder,
                        step,
                        ..
                    } => {
                        let total = collections::iteration_accumulator(&state)
                            .ok_or_else(|| fault("fold-accumulator-missing"))?
                            .checked_copy(self.exec.bounds(), self.exec.builder())?;
                        self.frame()?
                            .bind(*accumulator, total)
                            .map_err(Halt::from)?;
                        self.frame()?.bind(*binder, element).map_err(Halt::from)?;
                        *step
                    }
                    _ => return Err(fault("iteration-node-invalid")),
                };
                self.tasks.push(Task::Iterate(node, state));
                self.tasks.push(Task::Eval(node.at(body)));
            }
        }
        Ok(())
    }

    #[implements("FR-898-AC-6", "FR-049-AC-6")]
    fn sequence(&mut self, node: N, mut state: Box<Sequence>) -> Result<(), Halt> {
        let NodeKind::Seq { slot, body, .. } = node.kind() else {
            return Err(fault("seq-node-expected"));
        };
        let result = if state.awaiting {
            Some(self.pop()?)
        } else {
            None
        };
        if let Some(bound) = collections::sequence_step(&mut state, result, self.exec)? {
            self.frame()?
                .bind(*slot, Value::Integer(bound))
                .map_err(Halt::from)?;
            self.tasks.push(Task::Sequence(node, state));
            self.tasks.push(Task::Eval(node.at(*body)));
        } else {
            let value = collections::sequence_finish(*state, node.value_type(), self.exec)?;
            self.push(value);
        }
        Ok(())
    }
    fn record(&mut self, node: N, loss: ValueLoss) -> Result<(), Halt> {
        if let Some(location) = node.location() {
            self.losses.push(LocatedLoss {
                location: location.clone(),
                loss,
            });
        }
        Ok(())
    }

    fn model(&mut self, node: N) -> Result<(), Halt> {
        if let NodeKind::Dispatch {
            table,
            operation,
            arguments,
            ..
        } = node.kind()
        {
            let arguments = self.arguments(arguments.len())?;
            let Value::Reference(receiver) = self.pop()? else {
                return Err(fault("dispatch-reference-value-expected"));
            };
            let operation = self
                .world
                .dispatch_operations()
                .get(*operation)
                .ok_or_else(|| fault("dispatch-operation-unresolved"))?;
            let table = self
                .world
                .graph()
                .ok_or_else(|| fault("dispatch-table-unresolved"))?
                .checked()
                .dispatch_tables()
                .get(*table)
                .ok_or_else(|| fault("dispatch-table-unresolved"))?;
            admit_size(
                self.exec,
                filament_exact::LimitKind::ValueOccurrences,
                table.candidate_count(),
            )?;
            poll(self.exec)?;
            let selected = table
                .linked_for(receiver.object_type())
                .ok_or_else(|| fault("dispatch-candidate-unresolved"))?
                .clone();
            let mut full = Vec::with_capacity(arguments.len() + 1);
            full.push(Value::Reference(receiver.clone()));
            full.extend(arguments);
            if let Some(guard) = selected.precondition() {
                let (body, slots) = node
                    .callee(self.world.graph(), guard)
                    .ok_or_else(|| fault("evaluation-callable-unresolved"))?;
                let body_name = node
                    .callee_name(self.world.graph(), selected.body())
                    .ok_or_else(|| fault("evaluation-callable-unresolved"))?;
                let failure = filament_eval::PreconditionFailure::new(
                    operation.member.clone(),
                    body_name.to_owned(),
                    receiver,
                );
                let frame = match Frame::guard(
                    slots,
                    collections::copy_values(&full, self.exec)?,
                    self.exec,
                    self.live,
                ) {
                    Outcome::Completed(frame) => frame,
                    Outcome::Stopped(stop) => return Err(stop.into()),
                };
                self.frames.push(frame);
                self.tasks.push(Task::Guard {
                    node,
                    function: selected.body(),
                    arguments: full,
                    failure,
                });
                self.tasks.push(Task::Eval(body));
            } else {
                let (body, slots) = node
                    .callee(self.world.graph(), selected.body())
                    .ok_or_else(|| fault("evaluation-callable-unresolved"))?;
                let frame = match Frame::call(slots, full, self.exec, self.live) {
                    Outcome::Completed(frame) => frame,
                    Outcome::Stopped(stop) => return Err(stop.into()),
                };
                self.frames.push(frame);
                self.tasks.push(Task::Return);
                self.tasks.push(Task::Eval(body));
            }
            return Ok(());
        }
        // The component is resolved only for a node that reads objects. When
        // it names none and several components exist, the node faults, unless
        // its operand is an absent parameter and the node pops that operand
        // before reading: that read ends as the typed Undefined of the
        // operand's own pop, before any object is read.
        let objects = match self.context.map(|context| context.objects(node)) {
            None => self.objects,
            Some(Ok(objects)) => objects,
            Some(Err(_)) if !reads_objects(node.kind()) => self.objects,
            Some(Err(_))
                if self.provenance.last() == Some(&true) && pops_operand_first(node.kind()) =>
            {
                self.objects
            }
            Some(Err(halt)) => return Err(halt),
        };
        let value = super::model::Model {
            world: self.world,
            objects,
            exec: self.exec,
            stack: Stack {
                values: &mut self.values,
                flags: &mut self.provenance,
                context: self.context,
            },
        }
        .apply(node)?;
        self.push(value);
        Ok(())
    }

    #[implements("FR-898-AC-6", "FR-049-AC-6")]
    fn sum(
        &mut self,
        node: N,
        body: N,
        total: Option<Value>,
        summand: Value,
    ) -> Result<Value, Halt> {
        let value_type = node.value_type();
        // Exact families retain the first summand without an addition.
        if collections::is_exact_sum(value_type) {
            let stepped = collections::sum_exact(value_type, total, summand, self.exec)
                .ok_or_else(|| invariant("sum-family-invalid"))?;
            let (value, loss) = stepped.map_err(|halt| match halt {
                CollectionHalt::SumSeedOutOfDomain => Halt::Located {
                    stop: Box::new(Stop::Semantic(SemanticStop::Undefined(
                        Undefined::SumOutOfDomain,
                    ))),
                    location: body.location().cloned(),
                },
                other => other.into(),
            })?;
            if let Some(loss) = loss {
                self.record(node, ValueLoss::Decimal(loss))?;
            }
            return Ok(value);
        }
        let Some(total) = total else {
            if !sum_admits(value_type, &summand, self.exec)? {
                return Err(Halt::Located {
                    stop: Box::new(Stop::Semantic(SemanticStop::Undefined(
                        Undefined::SumOutOfDomain,
                    ))),
                    location: body.location().cloned(),
                });
            }
            return Ok(summand);
        };
        match (value_type, total, summand) {
            (ValueType::Float(float), Value::Float(total), Value::Float(summand)) => {
                if !self.world.has_ieee_profile() {
                    return Err(invariant("ieee-profile-unresolved"));
                }
                let result = outcome_into_stop(
                    evaluate_ieee(
                        IeeeOperation::Add(total, summand),
                        float.rounding(),
                        self.exec.bounds(),
                        self.exec.builder(),
                    )
                    .map_err(|_| invariant("ieee-operation-rejected"))?,
                )?;
                if result.flags() != IeeeFlags::EMPTY {
                    self.record(node, ValueLoss::IeeeFlags(result.flags()))?;
                }
                Ok(Value::Float(result.value()))
            }
            (ValueType::Quantity(_), Value::Quantity(total), Value::Quantity(summand)) => {
                let (Some(left), Some(right)) =
                    (self.units.resolve(&total), self.units.resolve(&summand))
                else {
                    return Err(unresolved_unit());
                };
                let (quantity, unit) = outcome_into_stop(
                    evaluate_quantity_unit(
                        QuantityOperation::Add(left, right),
                        filament_semantic_value::semantic_node::IDENTITY_LIMITS,
                        self.exec.bounds(),
                        self.exec.builder(),
                    )
                    .map_err(|_| invariant("quantity-operation-rejected"))?,
                )?;
                self.units
                    .form(unit, self.exec.bounds(), self.exec.builder())
                    .map_err(Halt::Stop)?;
                Ok(Value::Quantity(quantity))
            }
            (
                ValueType::CarriedQuantity(carried),
                Value::Quantity(total),
                Value::Quantity(summand),
            ) => {
                // FR-142: no unit edge, no rounding and no loss record; the
                // bound is decided after every addition.
                let quantity =
                    carried_sum::add(carried, &total, &summand, self.exec)?;
                Ok(Value::Quantity(quantity))
            }
            _ => Err(invariant("sum-accumulator-value-invalid")),
        }
    }
}

/// The node kinds `Model::apply` reads an object environment for.
/// Whether `kind` pops its top operand through `Stack::pop` before it reads any
/// object, so an absent parameter there ends as its typed Undefined first.
/// A `Lookup` takes its operand by `forwarded` and may read objects with it, so
/// it is not among them.
fn pops_operand_first<C, L>(kind: &NodeKind<C, L>) -> bool {
    matches!(
        kind,
        NodeKind::Attribute { .. }
            | NodeKind::History { .. }
            | NodeKind::PlacePresence { .. }
            | NodeKind::SlotPresence { .. }
            | NodeKind::PlaceReference { .. }
    )
}

fn reads_objects<C, L>(kind: &NodeKind<C, L>) -> bool {
    matches!(
        kind,
        NodeKind::Attribute { .. }
            | NodeKind::History { .. }
            | NodeKind::PlacePresence { .. }
            | NodeKind::SlotPresence { .. }
            | NodeKind::PlaceReference { .. }
            | NodeKind::PopulationObjects { .. }
            | NodeKind::AllInstances { .. }
            | NodeKind::Lookup { .. }
            | NodeKind::Navigate { .. }
            | NodeKind::Reaches { .. }
            | NodeKind::ReachesEnd { .. }
    )
}

fn sum_admits(value_type: &ValueType, value: &Value, exec: &Exec<'_>) -> Result<bool, Stop> {
    match (value_type, value) {
        (ValueType::CarriedQuantity(carried), Value::Quantity(quantity)) => Ok(quantity.unit()
            == carried.unit()
            && carried_sum::carrier_admits(carried, quantity.magnitude(), exec)?),
        _ => value_type.admits(value, exec.bounds(), exec.builder()),
    }
}

fn declared_population<'a, N: Cursor<'a>>(node: N) -> Option<&'a str> {
    match node.kind() {
        NodeKind::PopulationObjects { population } => Some(&population.node),
        NodeKind::AllInstances { population }
            if let NodeKind::NamedPopulation { population, .. } = node.at(*population).kind() =>
        {
            Some(&population.node)
        }
        _ => None,
    }
}
fn only_source_name<'a, N: Cursor<'a>>(mut node: N) -> Result<&'a str, Halt> {
    loop {
        if let Some(name) = declared_population(node) {
            return Ok(name);
        }
        match node.kind() {
            NodeKind::Query {
                visit: Visit::Filter,
                source,
                ..
            } => node = node.at(*source),
            _ if matches!(node.value_type(), ValueType::Collection(_)) => return Ok("collection"),
            _ => return Err(invariant("only-source-is-a-collection")),
        }
    }
}
fn invariant(id: &'static str) -> Halt {
    fault(id)
}
fn unresolved_unit() -> Halt {
    fault("quantity-unit-unresolved-past-admission")
}

fn sum_zero(value_type: &ValueType, exec: &Exec<'_>) -> Result<Value, Halt> {
    if let Some(zero) = collections::exact_zero(value_type, exec)? {
        return Ok(zero);
    }
    let zero = || {
        Rational::from_parts(
            &Integer::zero(),
            &Integer::one(),
            exec.bounds(),
            exec.builder(),
        )
    };
    Ok(match value_type {
        ValueType::Float(float) => Value::Float(match float.width() {
            IeeeWidth::Binary32 => IeeeValue::binary32(0),
            IeeeWidth::Binary64 => IeeeValue::binary64(0),
        }),
        ValueType::Quantity(unit) => {
            Value::Quantity(filament_exact::Quantity::new(zero()?, unit.clone()))
        }
        // Zero is not a member of every carrier; the caller decides that.
        ValueType::CarriedQuantity(carried) => Value::Quantity(filament_exact::Quantity::new(
            zero()?,
            carried.unit().clone(),
        )),
        _ => return Err(invariant("sum-family-invalid")),
    })
}
