// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native operations over conditional measure-document owners.

use core::{convert::Infallible, fmt, marker::PhantomData};

use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use ix_trace_rs::implements;

use super::{Conditional, MeasureProbabilityDocument};

struct CopyDocuments<'a>(PhantomData<&'a MeasureProbabilityDocument>);

impl<'a> Fold for CopyDocuments<'a> {
    type Node = &'a MeasureProbabilityDocument;
    type Frame = MeasureProbabilityDocument;
    type Out = Option<MeasureProbabilityDocument>;
    type Err = Infallible;

    #[implements("FR-356-AC-14")]
    fn enter(
        &mut self,
        node: Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, Self::Out>, Infallible> {
        let mut copy = MeasureProbabilityDocument {
            identity: node.identity.clone(),
            payoff: node.payoff,
            values: node.values.clone(),
            ranking: node.ranking.clone(),
            objective: node.objective.clone(),
            conditional: None,
        };
        match node.conditional.as_deref() {
            Some(Conditional::Ratio(numerator, denominator)) => {
                kids.push(numerator);
                kids.push(denominator);
            }
            Some(Conditional::Vacuous) => copy.conditional = Some(Box::new(Conditional::Vacuous)),
            None => {}
        }
        Ok(Entered::Open(copy))
    }

    #[implements("FR-356-AC-14")]
    fn exit(
        &mut self,
        mut copy: Self::Frame,
        kids: &mut [Self::Out],
    ) -> Result<Self::Out, Infallible> {
        if let [numerator, denominator] = kids {
            copy.conditional = Some(Box::new(Conditional::Ratio(
                Box::new(numerator.take().expect("ratio numerator was folded")),
                Box::new(denominator.take().expect("ratio denominator was folded")),
            )));
        }
        Ok(Some(copy))
    }
}

impl Clone for MeasureProbabilityDocument {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        let Ok(copy) = fold(&mut CopyDocuments(PhantomData), self);
        copy.expect("the root document was folded")
    }
}

impl Clone for Conditional {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        match self {
            Self::Vacuous => Self::Vacuous,
            Self::Ratio(numerator, denominator) => {
                Self::Ratio(numerator.clone(), denominator.clone())
            }
        }
    }
}

impl PartialEq for MeasureProbabilityDocument {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            if left.identity != right.identity
                || left.payoff != right.payoff
                || left.values != right.values
                || left.ranking != right.ranking
                || left.objective != right.objective
            {
                return false;
            }
            match (left.conditional.as_deref(), right.conditional.as_deref()) {
                (None, None) | (Some(Conditional::Vacuous), Some(Conditional::Vacuous)) => {}
                (Some(Conditional::Ratio(ln, ld)), Some(Conditional::Ratio(rn, rd))) => {
                    pending.push((ld, rd));
                    pending.push((ln, rn));
                }
                _ => return false,
            }
        }
        true
    }
}

impl PartialEq for Conditional {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Vacuous, Self::Vacuous) => true,
            (Self::Ratio(ln, ld), Self::Ratio(rn, rd)) => ln == rn && ld == rd,
            _ => false,
        }
    }
}

enum Shown<'a> {
    Document(&'a MeasureProbabilityDocument),
    Conditional(&'a Conditional),
    Optional(Option<&'a Conditional>),
}

#[implements("FR-356-AC-14")]
fn show(f: &mut fmt::Formatter<'_>, root: Shown<'_>) -> fmt::Result {
    debug_tree(f, root, |node| match node {
        Shown::Document(document) => DebugNode::record(
            "MeasureProbabilityDocument",
            [
                ("identity", DebugField::Value(&document.identity)),
                ("payoff", DebugField::Value(&document.payoff)),
                ("values", DebugField::Value(&document.values)),
                ("ranking", DebugField::Value(&document.ranking)),
                ("objective", DebugField::Value(&document.objective)),
                (
                    "conditional",
                    DebugField::Node(Shown::Optional(document.conditional.as_deref())),
                ),
            ],
        ),
        Shown::Optional(None) => DebugNode::unit("None"),
        Shown::Optional(Some(conditional)) => {
            DebugNode::tuple("Some", [DebugField::Node(Shown::Conditional(conditional))])
        }
        Shown::Conditional(Conditional::Vacuous) => DebugNode::unit("Vacuous"),
        Shown::Conditional(Conditional::Ratio(numerator, denominator)) => DebugNode::tuple(
            "Ratio",
            [
                DebugField::Node(Shown::Document(numerator)),
                DebugField::Node(Shown::Document(denominator)),
            ],
        ),
    })
}

impl fmt::Debug for MeasureProbabilityDocument {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show(f, Shown::Document(self))
    }
}

impl fmt::Debug for Conditional {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show(f, Shown::Conditional(self))
    }
}
