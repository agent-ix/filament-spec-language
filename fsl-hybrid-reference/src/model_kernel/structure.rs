// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural queries after direct lexical substitution of original source.

use super::resources::{Resources, Stop};
use super::source::{Cursor, Head, Instruction, Source};
use fsl_semantics::check::{CompareOp, LogicOp};
use std::collections::BTreeSet;
use std::ops::ControlFlow;

pub(super) fn flip(op: CompareOp) -> CompareOp {
    match op {
        CompareOp::Lt => CompareOp::Gt,
        CompareOp::Le => CompareOp::Ge,
        CompareOp::Gt => CompareOp::Lt,
        CompareOp::Ge => CompareOp::Le,
        other => other,
    }
}

pub(super) fn conjuncts<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    resources: &Resources<'_>,
) -> Result<Vec<Cursor<'a>>, Stop> {
    let mut walk = StructuralWalk {
        source,
        resources,
        conjuncts: Some(Vec::new()),
        features: Features::default(),
    };
    match filament_walk::walk(&mut walk, root) {
        ControlFlow::Continue(()) => Ok(walk.conjuncts.expect("conjunct collection mode")),
        ControlFlow::Break(stop) => Err(stop),
    }
}

pub(super) fn bound<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    resources: &Resources<'_>,
) -> Result<Option<(usize, Cursor<'a>, CompareOp)>, Stop> {
    let Head::Node(_, Instruction::Compare(op, left, right)) = source.head(root, resources)? else {
        return Ok(None);
    };
    if let Head::Node(_, Instruction::Variable(index)) = source.head(left, resources)? {
        return Ok(Some((index, right, op)));
    }
    if let Head::Node(_, Instruction::Variable(index)) = source.head(right, resources)? {
        return Ok(Some((index, left, flip(op))));
    }
    Ok(None)
}

#[derive(Default)]
pub(super) struct Features {
    pub(super) variables: BTreeSet<usize>,
    pub(super) activation: bool,
    pub(super) conditional: bool,
    pub(super) recursive: bool,
    pub(super) parameter: bool,
}

impl Features {
    pub(super) fn plain(&self) -> bool {
        !self.conditional && !self.recursive
    }
    pub(super) fn closed(&self) -> bool {
        self.variables.is_empty()
            && !self.activation
            && !self.conditional
            && !self.recursive
            && !self.parameter
    }
}

pub(super) fn children<'a>(instruction: Instruction<'a>) -> Vec<Cursor<'a>> {
    match instruction {
        Instruction::Forward(value)
        | Instruction::Negate(value)
        | Instruction::Not(value)
        | Instruction::Ranged(value, ..) => vec![value],
        Instruction::Arithmetic(_, left, right)
        | Instruction::Compare(_, left, right)
        | Instruction::Logic(_, left, right) => vec![left, right],
        Instruction::Conditional(condition, yes, no) => vec![condition, yes, no],
        Instruction::Let(_, value, body) => vec![value, body],
        Instruction::Call(_, arguments) => arguments,
        _ => Vec::new(),
    }
}

pub(super) fn features<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    resources: &Resources<'_>,
) -> Result<Features, Stop> {
    source.scoped(|source| features_inner(source, root, resources))
}

fn features_inner<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    resources: &Resources<'_>,
) -> Result<Features, Stop> {
    let mut walk = StructuralWalk {
        source,
        resources,
        conjuncts: None,
        features: Features::default(),
    };
    match filament_walk::walk(&mut walk, root) {
        ControlFlow::Continue(()) => Ok(walk.features),
        ControlFlow::Break(stop) => Err(stop),
    }
}

struct StructuralWalk<'s, 'a, 'r, 'm> {
    source: &'s mut Source<'a>,
    resources: &'r Resources<'m>,
    conjuncts: Option<Vec<Cursor<'a>>>,
    features: Features,
}

impl<'a> filament_walk::Walk for StructuralWalk<'_, 'a, '_, '_> {
    type Node = Cursor<'a>;
    type Frame = ();
    type Stop = Stop;

    fn enter(
        &mut self,
        cursor: Self::Node,
        below: &mut filament_walk::Children<'_, Self::Node>,
    ) -> ControlFlow<Self::Stop, Self::Frame> {
        let head = match self.source.head(cursor, self.resources) {
            Ok(head) => head,
            Err(stop) => return ControlFlow::Break(stop),
        };
        if let Some(conjuncts) = &mut self.conjuncts {
            match head {
                Head::Node(_, Instruction::Logic(LogicOp::And, left, right)) => {
                    below.push(left);
                    below.push(right);
                }
                _ => conjuncts.push(cursor),
            }
            return ControlFlow::Continue(());
        }
        let next = match head {
            Head::Recursive(arguments) => {
                self.features.recursive = true;
                arguments
            }
            Head::Node(_, instruction) => {
                match &instruction {
                    Instruction::Variable(index) => {
                        self.features.variables.insert(*index);
                    }
                    Instruction::Activation(_) | Instruction::Capture(_) => {
                        self.features.activation = true
                    }
                    Instruction::Conditional(..) => self.features.conditional = true,
                    Instruction::Register(_) => self.features.parameter = true,
                    _ => {}
                }
                children(instruction)
            }
        };
        for child in next {
            below.push(child);
        }
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): Self::Frame) -> ControlFlow<Self::Stop> {
        ControlFlow::Continue(())
    }
}

pub(super) fn literal_zero<'a>(
    source: &mut Source<'a>,
    cursor: Cursor<'a>,
    resources: &Resources<'_>,
) -> Result<bool, Stop> {
    Ok(
        matches!(source.head(cursor, resources)?, Head::Node(_, Instruction::Number(value)) if value.is_zero()),
    )
}
