// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned FR-1019 classification from original checked declarations.
//!
//! Call expansion retains only the first offending construct in each result
//! context. Arguments and let bindings still visit every node the expansion
//! visits, even when the result does not use their value.

use super::resources::{poll_handles, Resources, Stop};
use super::source::Source;
use filament_checked::model::function::CheckedFunctions;
use filament_checked::node::{Arithmetic, NodeKind};
use filament_checked::CheckedNode;
use filament_exact::{ArithmeticOperator, Cancel, Value, ValueType};
use fsl_replay::{ExpansionGap, ExpressionSite, HybridInput, TermLocus, UnsupportedConstruct};
use fsl_semantics::check::{
    ArithmeticOp, CheckedFunctionRef, HybridTerm, ModeIndex, VariableIndex,
};
use ix_trace_rs::implements;
use std::time::Instant;

#[derive(Clone, Copy)]
enum Context {
    Numeric,
    Boolean,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Gap {
    form: &'static str,
    locus: TermLocus,
}

/// A call's classification under each context, not an expanded expression.
#[derive(Clone, Default)]
struct Facts {
    numeric: Option<Gap>,
    boolean: Option<Gap>,
}

impl Facts {
    fn selected(&self, context: Context) -> Option<Gap> {
        match context {
            Context::Numeric => self.numeric.clone(),
            Context::Boolean => self.boolean.clone(),
        }
    }

    fn both(gap: Option<Gap>) -> Self {
        Self {
            numeric: gap.clone(),
            boolean: gap,
        }
    }
}

#[derive(Clone, Copy)]
enum Operation {
    Forward,
    Numeric,
    Boolean,
    Division,
    Conditional,
}

fn combined(operation: Operation, operands: &[Facts], locus: TermLocus) -> Facts {
    let first = |context| operands.iter().find_map(|value| value.selected(context));
    match operation {
        Operation::Forward => Facts {
            numeric: first(Context::Numeric),
            boolean: first(Context::Boolean),
        },
        Operation::Numeric => Facts::both(first(Context::Numeric)),
        Operation::Boolean => Facts::both(first(Context::Boolean)),
        Operation::Division => Facts::both(Some(Gap {
            form: "division",
            locus,
        })),
        Operation::Conditional => Facts {
            numeric: Some(Gap {
                form: "conditional",
                locus,
            }),
            boolean: first(Context::Boolean),
        },
    }
}

enum Task<'t, 'g> {
    Term(&'t HybridTerm, TermLocus),
    Node {
        function: CheckedFunctionRef,
        node: CheckedNode<'g>,
        frame: usize,
        locus: TermLocus,
    },
    Combine(Operation, usize, TermLocus),
    Call(CheckedFunctionRef, usize, TermLocus),
    Bind {
        function: CheckedFunctionRef,
        body: CheckedNode<'g>,
        frame: usize,
        slot: usize,
        locus: TermLocus,
    },
    Restore {
        frame: usize,
        slot: usize,
        saved: Option<Facts>,
    },
    EndFrame,
}

struct Classifier<'g> {
    functions: Option<&'g CheckedFunctions>,
    source: Source<'g>,
}

fn child(locus: &TermLocus, edge: usize) -> TermLocus {
    let mut result = locus.clone();
    if result.body.is_empty() {
        result.term.push(edge);
    }
    result
}

impl<'g> Classifier<'g> {
    fn call_facts(
        &mut self,
        term: &HybridTerm,
        resources: &mut Resources<'_>,
    ) -> Result<Facts, Stop> {
        let mut pending = vec![Task::Term(term, TermLocus::default())];
        let mut values: Vec<Facts> = Vec::new();
        let mut frames: Vec<Vec<Option<Facts>>> = Vec::new();
        while let Some(task) = pending.pop() {
            resources.poll()?;
            match task {
                Task::Term(term, locus) => {
                    resources.unit()?;
                    let mut children: Vec<&HybridTerm> = Vec::new();
                    match term {
                        HybridTerm::Constant(_)
                        | HybridTerm::Variable(_)
                        | HybridTerm::Boolean(_) => values.push(Facts::default()),
                        HybridTerm::ActivationVariable(_) | HybridTerm::Capture(_) => {
                            values.push(Facts::both(Some(Gap {
                                form: "activation",
                                locus: TermLocus::default(),
                            })))
                        }
                        HybridTerm::Negate(value) | HybridTerm::Not(value) => {
                            pending.push(Task::Combine(Operation::Forward, 1, locus.clone()));
                            children.push(value);
                        }
                        HybridTerm::Arithmetic(op, left, right) => {
                            pending.push(Task::Combine(
                                if *op == ArithmeticOp::Div {
                                    Operation::Division
                                } else {
                                    Operation::Numeric
                                },
                                2,
                                locus.clone(),
                            ));
                            children.extend([left.as_ref(), right.as_ref()]);
                        }
                        HybridTerm::Compare(_, left, right) => {
                            pending.push(Task::Combine(Operation::Numeric, 2, locus.clone()));
                            children.extend([left.as_ref(), right.as_ref()]);
                        }
                        HybridTerm::Logic(_, left, right) => {
                            pending.push(Task::Combine(Operation::Boolean, 2, locus.clone()));
                            children.extend([left.as_ref(), right.as_ref()]);
                        }
                        HybridTerm::Conditional(condition, yes, no) => {
                            pending.push(Task::Combine(Operation::Conditional, 3, locus.clone()));
                            children.extend([condition.as_ref(), yes.as_ref(), no.as_ref()]);
                        }
                        HybridTerm::Call(function, arguments) => {
                            pending.push(Task::Call(*function, arguments.len(), locus.clone()));
                            children.extend(arguments);
                        }
                    }
                    for (edge, term) in children.into_iter().enumerate().rev() {
                        pending.push(Task::Term(term, child(&locus, edge)));
                    }
                }
                Task::Node {
                    function,
                    node,
                    frame,
                    mut locus,
                } => {
                    resources.unit()?;
                    if let Some(last) = locus.body.last_mut() {
                        last.1 = node.id().index();
                    }
                    let unsupported = ExpansionGap::UnsupportedBodyForm {
                        function,
                        node: node.id().index(),
                    };
                    match node.kind() {
                        NodeKind::Literal(literal) => match &literal.0 {
                            Value::Boolean(_)
                            | Value::Integer(_)
                            | Value::Rational(_)
                            | Value::Decimal(_) => values.push(Facts::default()),
                            _ => return Err(unsupported.into()),
                        },
                        NodeKind::Local(slot) => values.push(
                            frames
                                .get(frame)
                                .and_then(|frame| frame.get(*slot))
                                .and_then(Option::as_ref)
                                .ok_or(unsupported)?
                                .clone(),
                        ),
                        NodeKind::Let {
                            slot, value, body, ..
                        } => {
                            pending.push(Task::Bind {
                                function,
                                body: node.at(*body),
                                frame,
                                slot: *slot,
                                locus: locus.clone(),
                            });
                            pending.push(Task::Node {
                                function,
                                node: node.at(*value),
                                frame,
                                locus,
                            });
                        }
                        kind => {
                            let children = node.children();
                            let operation = match kind {
                                NodeKind::If { .. } => Some(Operation::Conditional),
                                NodeKind::Arithmetic(
                                    Arithmetic::Add | Arithmetic::Subtract | Arithmetic::Multiply,
                                    ..,
                                ) => Some(Operation::Numeric),
                                NodeKind::Rational { operator, .. }
                                | NodeKind::Decimal { operator, .. } => {
                                    Some(if *operator == ArithmeticOperator::Divide {
                                        Operation::Division
                                    } else {
                                        Operation::Numeric
                                    })
                                }
                                NodeKind::Divide { .. } => Some(Operation::Division),
                                NodeKind::Negate(_)
                                | NodeKind::RationalNegate(..)
                                | NodeKind::DecimalNegate(..)
                                | NodeKind::Not(_) => Some(Operation::Forward),
                                NodeKind::Order(..) | NodeKind::Equality(..) => {
                                    Some(Operation::Numeric)
                                }
                                NodeKind::Connective(..) => Some(Operation::Boolean),
                                NodeKind::Coerce(..)
                                | NodeKind::ConvertScalar(..)
                                | NodeKind::ConvertDecimal(..) => None,
                                NodeKind::Call {
                                    function,
                                    arguments,
                                } => {
                                    pending.push(Task::Call(
                                        CheckedFunctionRef::new(*function),
                                        arguments.len(),
                                        locus.clone(),
                                    ));
                                    None
                                }
                                _ => return Err(unsupported.into()),
                            };
                            if let Some(operation) = operation {
                                pending.push(Task::Combine(
                                    operation,
                                    children.len(),
                                    locus.clone(),
                                ));
                            }
                            for node in children.into_iter().rev() {
                                pending.push(Task::Node {
                                    function,
                                    node,
                                    frame,
                                    locus: locus.clone(),
                                });
                            }
                        }
                    }
                }
                Task::Combine(operation, count, locus) => {
                    let start = values
                        .len()
                        .checked_sub(count)
                        .expect("expanded operands exist");
                    let operands = values.split_off(start);
                    values.push(combined(operation, &operands, locus));
                }
                Task::Call(function, count, mut locus) => {
                    let start = values
                        .len()
                        .checked_sub(count)
                        .expect("expanded arguments exist");
                    let arguments = values.split_off(start);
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
                    if !matches!(
                        signature.result(),
                        ValueType::Boolean
                            | ValueType::Integer
                            | ValueType::Float(_)
                            | ValueType::Int(_)
                            | ValueType::Rational(_)
                            | ValueType::Decimal(_)
                    ) {
                        return Err(ExpansionGap::UnsupportedBodyForm {
                            function,
                            node: state.body().id().index(),
                        }
                        .into());
                    }
                    if self.source.recursive(function.get(), resources)? {
                        values.push(Facts::both(Some(Gap {
                            form: "recursive-call",
                            locus,
                        })));
                        continue;
                    }
                    let mut slots = vec![None; state.slots().max(arguments.len())];
                    for (slot, argument) in slots.iter_mut().zip(arguments) {
                        *slot = Some(argument);
                    }
                    let frame = frames.len();
                    frames.push(slots);
                    locus.body.push((function, state.body().id().index()));
                    pending.push(Task::EndFrame);
                    pending.push(Task::Node {
                        function,
                        node: state.body(),
                        frame,
                        locus,
                    });
                }
                Task::Bind {
                    function,
                    body,
                    frame,
                    slot,
                    locus,
                } => {
                    let bound = values.pop().expect("expanded let value exists");
                    let entry = frames
                        .get_mut(frame)
                        .and_then(|frame| frame.get_mut(slot))
                        .ok_or(ExpansionGap::UnsupportedBodyForm {
                            function,
                            node: body.id().index(),
                        })?;
                    let saved = entry.replace(bound);
                    pending.push(Task::Restore { frame, slot, saved });
                    pending.push(Task::Node {
                        function,
                        node: body,
                        frame,
                        locus,
                    });
                }
                Task::Restore { frame, slot, saved } => frames[frame][slot] = saved,
                Task::EndFrame => {
                    frames
                        .pop()
                        .expect("function frame remains through its body");
                }
            }
        }
        Ok(values.pop().expect("one expanded root classification"))
    }
}

/// Parent-linked paths keep a deep source walk's storage linear.
struct Path {
    parent: usize,
    edge: usize,
}

fn path_at(paths: &[Path], mut index: usize) -> Vec<usize> {
    let mut result = Vec::new();
    while index != 0 {
        result.push(paths[index].edge);
        index = paths[index].parent;
    }
    result.reverse();
    result
}

enum ScanStop {
    Gap(Gap),
    Refusal(Stop),
}

struct SourceWalk<'t, 'c, F> {
    paths: Vec<Path>,
    call: F,
    cancel: &'c Cancel,
    deadline: Option<Instant>,
    term: std::marker::PhantomData<&'t HybridTerm>,
}

impl<'t, F> filament_walk::Walk for SourceWalk<'t, '_, F>
where
    F: FnMut(&'t HybridTerm, Context) -> Result<Option<Gap>, Stop>,
{
    type Node = (&'t HybridTerm, Context, usize);
    type Frame = ();
    type Stop = ScanStop;

    fn enter(
        &mut self,
        (term, context, path): Self::Node,
        children: &mut filament_walk::Children<'_, Self::Node>,
    ) -> std::ops::ControlFlow<Self::Stop, Self::Frame> {
        use std::ops::ControlFlow;
        if let Err(stop) = poll_handles(self.cancel, self.deadline) {
            return ControlFlow::Break(ScanStop::Refusal(stop));
        }
        let gap = |form| {
            ScanStop::Gap(Gap {
                form,
                locus: TermLocus {
                    term: path_at(&self.paths, path),
                    body: Vec::new(),
                },
            })
        };
        let mut next = Vec::new();
        match (term, context) {
            (HybridTerm::Constant(_) | HybridTerm::Variable(_), Context::Numeric)
            | (HybridTerm::Boolean(_), Context::Boolean) => {}
            (HybridTerm::Negate(value), Context::Numeric) => {
                next.push((value.as_ref(), Context::Numeric))
            }
            (HybridTerm::Not(value), Context::Boolean) => {
                next.push((value.as_ref(), Context::Boolean))
            }
            (HybridTerm::Arithmetic(ArithmeticOp::Div, ..), Context::Numeric) => {
                return ControlFlow::Break(gap("division"))
            }
            (HybridTerm::Arithmetic(_, left, right), Context::Numeric)
            | (HybridTerm::Compare(_, left, right), Context::Boolean) => next.extend([
                (left.as_ref(), Context::Numeric),
                (right.as_ref(), Context::Numeric),
            ]),
            (HybridTerm::Logic(_, left, right), Context::Boolean) => next.extend([
                (left.as_ref(), Context::Boolean),
                (right.as_ref(), Context::Boolean),
            ]),
            (HybridTerm::Conditional(condition, yes, no), Context::Boolean) => next.extend([
                (condition.as_ref(), Context::Boolean),
                (yes.as_ref(), Context::Boolean),
                (no.as_ref(), Context::Boolean),
            ]),
            (HybridTerm::Conditional(..), Context::Numeric) => {
                return ControlFlow::Break(gap("conditional"))
            }
            (HybridTerm::Call(..), _) => match (self.call)(term, context) {
                Ok(Some(mut found)) => {
                    let mut prefix = path_at(&self.paths, path);
                    prefix.append(&mut found.locus.term);
                    found.locus.term = prefix;
                    return ControlFlow::Break(ScanStop::Gap(found));
                }
                Ok(None) => {}
                Err(refusal) => return ControlFlow::Break(ScanStop::Refusal(refusal)),
            },
            (HybridTerm::ActivationVariable(_) | HybridTerm::Capture(_), _) => {
                return ControlFlow::Break(gap("activation"))
            }
            _ => return ControlFlow::Break(gap("mixed-kinds")),
        }
        for (edge, (term, context)) in next.into_iter().enumerate() {
            let index = self.paths.len();
            self.paths.push(Path { parent: path, edge });
            children.push((term, context, index));
        }
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): Self::Frame) -> std::ops::ControlFlow<Self::Stop> {
        std::ops::ControlFlow::Continue(())
    }
}

fn scan<'t>(
    term: &'t HybridTerm,
    context: Context,
    call: impl FnMut(&'t HybridTerm, Context) -> Result<Option<Gap>, Stop>,
    cancel: &Cancel,
    deadline: Option<Instant>,
) -> Result<Option<Gap>, Stop> {
    let mut walk = SourceWalk {
        paths: vec![Path { parent: 0, edge: 0 }],
        call,
        cancel,
        deadline,
        term: std::marker::PhantomData,
    };
    match filament_walk::walk(&mut walk, (term, context, 0)) {
        std::ops::ControlFlow::Continue(()) => Ok(None),
        std::ops::ControlFlow::Break(ScanStop::Gap(gap)) => Ok(Some(gap)),
        std::ops::ControlFlow::Break(ScanStop::Refusal(refusal)) => Err(refusal),
    }
}

/// Find the first unsupported source construct after independent call/let
/// substitution, preserving the request's original expansion resources.
#[implements("FR-1019-AC-3", "FR-1019-AC-14", "FR-1019-AC-15")]
pub(crate) fn polynomial_class_gap(
    input: HybridInput<'_>,
    resources: &mut Resources<'_>,
) -> Result<Option<UnsupportedConstruct>, Stop> {
    let mut classifier = Classifier {
        functions: input.functions(),
        source: Source::with_functions(input.functions()),
    };
    let model = input.model();
    let mut inspect = |term, context, site, mode, variable: Option<usize>| {
        let cancel = resources.cancel;
        let deadline = resources.deadline;
        scan(
            term,
            context,
            |term, context| Ok(classifier.call_facts(term, resources)?.selected(context)),
            cancel,
            deadline,
        )
        .map(|gap| {
            gap.map(|gap| UnsupportedConstruct {
                form: gap.form.to_owned(),
                site,
                term: gap.locus,
                mode: ModeIndex::new(mode),
                variable: variable.map(VariableIndex::new),
            })
        })
    };
    for (entry, initial) in model.initial.iter().enumerate() {
        if let Some(gap) = inspect(
            &initial.condition,
            Context::Boolean,
            ExpressionSite::Initial { entry },
            initial.mode.get(),
            None,
        )? {
            return Ok(Some(gap));
        }
    }
    for (mode_index, mode) in model.modes.iter().enumerate() {
        if let Some(gap) = inspect(
            &mode.invariant,
            Context::Boolean,
            ExpressionSite::Invariant { mode: mode_index },
            mode_index,
            None,
        )? {
            return Ok(Some(gap));
        }
        for (variable, rate) in mode.rates.iter().enumerate() {
            if let Some(gap) = inspect(
                rate,
                Context::Numeric,
                ExpressionSite::Rate {
                    mode: mode_index,
                    variable,
                },
                mode_index,
                Some(variable),
            )? {
                return Ok(Some(gap));
            }
        }
        for (transition, jump) in mode.transitions.iter().enumerate() {
            if let Some(gap) = inspect(
                &jump.guard,
                Context::Boolean,
                ExpressionSite::Guard {
                    mode: mode_index,
                    transition,
                },
                mode_index,
                None,
            )? {
                return Ok(Some(gap));
            }
            for (constraint, reset) in jump.resets.iter().enumerate() {
                if let Some(gap) = inspect(
                    &reset.value,
                    Context::Numeric,
                    ExpressionSite::Reset {
                        mode: mode_index,
                        transition,
                        constraint,
                    },
                    mode_index,
                    Some(reset.variable.get()),
                )? {
                    return Ok(Some(gap));
                }
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use filament_exact::{Integer, Rational};
    use fsl_semantics::check::CompareOp;
    use ix_trace_rs::trace;

    use super::*;

    fn constant() -> Box<HybridTerm> {
        Box::new(HybridTerm::Constant(Rational::from_integer(Integer::one())))
    }

    #[trace("FR-1019-AC-14")]
    #[test]
    fn source_walk_reports_outer_division_and_boolean_branch_order() {
        let term = HybridTerm::Arithmetic(
            ArithmeticOp::Div,
            Box::new(HybridTerm::Arithmetic(
                ArithmeticOp::Div,
                constant(),
                constant(),
            )),
            constant(),
        );
        let found = scan(
            &term,
            Context::Numeric,
            |_, _| panic!("no calls"),
            &Cancel::new(),
            None,
        )
        .expect("walk")
        .expect("division");
        assert_eq!(found.form, "division");
        assert!(found.locus.term.is_empty());
        let term = HybridTerm::Conditional(
            Box::new(HybridTerm::Boolean(true)),
            Box::new(HybridTerm::Boolean(false)),
            Box::new(HybridTerm::Compare(
                CompareOp::Eq,
                Box::new(term),
                constant(),
            )),
        );
        let found = scan(
            &term,
            Context::Boolean,
            |_, _| panic!("no calls"),
            &Cancel::new(),
            None,
        )
        .expect("walk")
        .expect("division");
        assert_eq!(found.locus.term, [2, 0]);
    }

    #[trace("FR-1019-AC-14")]
    #[test]
    fn numeric_conditionals_are_outside_the_polynomial_class() {
        let term =
            HybridTerm::Conditional(Box::new(HybridTerm::Boolean(true)), constant(), constant());
        let found = scan(
            &term,
            Context::Numeric,
            |_, _| panic!("no calls"),
            &Cancel::new(),
            None,
        )
        .expect("walk")
        .expect("conditional gap");
        assert_eq!(found.form, "conditional");
        assert!(found.locus.term.is_empty());
    }

    #[trace("NFR-141-AC-27")]
    #[test]
    fn source_walk_keeps_deep_paths_off_the_native_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut term = HybridTerm::ActivationVariable(VariableIndex::new(0));
                for _ in 0..100_000 {
                    term = HybridTerm::Negate(Box::new(term));
                }
                let found = scan(
                    &term,
                    Context::Numeric,
                    |_, _| panic!("no calls"),
                    &Cancel::new(),
                    None,
                )
                .expect("walk")
                .expect("activation");
                assert_eq!(found.form, "activation");
                assert_eq!(found.locus.term, vec![0; 100_000]);
            })
            .expect("small-stack worker")
            .join()
            .expect("iterative walk and native term drop");
    }
}
