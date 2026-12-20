// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native operations over conditional measure-document owners.

use core::fmt;

use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;

use super::{Conditional, MeasureProbabilityDocument};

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
