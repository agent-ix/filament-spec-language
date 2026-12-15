// SPDX-License-Identifier: AGPL-3.0-or-later
//! Why timed-model nodes do not project from, or write to, a checked graph.

use std::collections::BTreeMap;

use filament_contract_model::CheckedNodeId;

use super::CheckedClockPlace;

/// Each node's reading as a clock place.
#[doc(hidden)]
pub(crate) type ClockPlaces = BTreeMap<CheckedNodeId, Result<CheckedClockPlace, TimedModelError>>;

/// A timed-model node, edge or term the closed graph form does not admit.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.invariant())]
pub enum TimedModelError {
    /// A funded read stopped; its outer entry returns the original typed failure.
    PreparationStopped,
    /// Clock place reference has wrong form.
    ClockPlaceReferenceHasWrongForm,
    /// Timed source reference has wrong form.
    TimedSourceReferenceHasWrongForm,
    /// Unknown timed source kind.
    UnknownTimedSourceKind,
    /// Unknown clock path step.
    UnknownClockPathStep,
    /// Clock reset reference has wrong form.
    ClockResetReferenceHasWrongForm,
    /// Unknown clock reset kind.
    UnknownClockResetKind,
    /// Clock guard reference has wrong form.
    ClockGuardReferenceHasWrongForm,
    /// A guard part does not begin with its predicate.
    AGuardPartDoesNotBeginWithItsPredicate,
    /// A guard part has an unknown quantifier.
    AGuardPartHasAnUnknownQuantifier,
    /// A family guard part needs binders and constraints.
    AFamilyGuardPartNeedsBindersAndConstraints,
    /// Time invariant reference has wrong form.
    TimeInvariantReferenceHasWrongForm,
    /// Urgency reference has wrong form.
    UrgencyReferenceHasWrongForm,
    /// Unknown urgency kind.
    UnknownUrgencyKind,
    /// Clock constraint reference has wrong form.
    ClockConstraintReferenceHasWrongForm,
    /// Unknown clock constraint kind.
    UnknownClockConstraintKind,
    /// Admitted timed-model term is not an aggregate.
    AdmittedTimedModelTermIsNotAnAggregate,
    /// Admitted timed-model term is not a reference.
    AdmittedTimedModelTermIsNotAReference,
    /// Admitted timed-model term is not text.
    AdmittedTimedModelTermIsNotText,
    /// Admitted timed-model term is not a literal.
    AdmittedTimedModelTermIsNotALiteral,
    /// Admitted timed-model term is not an integer.
    AdmittedTimedModelTermIsNotAnInteger,
    /// Unknown clock comparison.
    UnknownClockComparison,
    /// Timed nodes lack a text type.
    TimedNodesLackATextType,
    /// Timed model needs an integer literal type to write this clock path.
    TimedModelNeedsAnIntegerLiteralTypeToWriteThisClockPath,
    /// A guard part is empty.
    AGuardPartIsEmpty,
    /// Admitted timed-model edge is absent.
    AdmittedTimedModelEdgeIsAbsent,
    /// Admitted timed-model binding is absent.
    AdmittedTimedModelBindingIsAbsent,
    /// Text literal is malformed.
    TextLiteralIsMalformed,
    /// Literal string is malformed.
    LiteralStringIsMalformed,
    /// Integer literal is malformed.
    IntegerLiteralIsMalformed,
    /// Rational numerator is malformed.
    RationalNumeratorIsMalformed,
    /// Rational denominator is malformed.
    RationalDenominatorIsMalformed,
    /// Rational denominator is zero.
    RationalDenominatorIsZero,
}

impl TimedModelError {
    /// The failure's message.
    #[must_use]
    pub const fn invariant(self) -> &'static str {
        match self {
            Self::PreparationStopped => "timed projection preparation stopped",
            Self::ClockPlaceReferenceHasWrongForm => "clock place reference has wrong form",
            Self::TimedSourceReferenceHasWrongForm => "timed source reference has wrong form",
            Self::UnknownTimedSourceKind => "unknown timed source kind",
            Self::UnknownClockPathStep => "unknown clock path step",
            Self::ClockResetReferenceHasWrongForm => "clock reset reference has wrong form",
            Self::UnknownClockResetKind => "unknown clock reset kind",
            Self::ClockGuardReferenceHasWrongForm => "clock guard reference has wrong form",
            Self::AGuardPartDoesNotBeginWithItsPredicate => {
                "a guard part does not begin with its predicate"
            }
            Self::AGuardPartHasAnUnknownQuantifier => "a guard part has an unknown quantifier",
            Self::AFamilyGuardPartNeedsBindersAndConstraints => {
                "a family guard part needs binders and constraints"
            }
            Self::TimeInvariantReferenceHasWrongForm => "time invariant reference has wrong form",
            Self::UrgencyReferenceHasWrongForm => "urgency reference has wrong form",
            Self::UnknownUrgencyKind => "unknown urgency kind",
            Self::ClockConstraintReferenceHasWrongForm => {
                "clock constraint reference has wrong form"
            }
            Self::UnknownClockConstraintKind => "unknown clock constraint kind",
            Self::AdmittedTimedModelTermIsNotAnAggregate => {
                "admitted timed-model term is not an aggregate"
            }
            Self::AdmittedTimedModelTermIsNotAReference => {
                "admitted timed-model term is not a reference"
            }
            Self::AdmittedTimedModelTermIsNotText => "admitted timed-model term is not text",
            Self::AdmittedTimedModelTermIsNotALiteral => {
                "admitted timed-model term is not a literal"
            }
            Self::AdmittedTimedModelTermIsNotAnInteger => {
                "admitted timed-model term is not an integer"
            }
            Self::UnknownClockComparison => "unknown clock comparison",
            Self::TimedNodesLackATextType => "timed nodes lack a text type",
            Self::TimedModelNeedsAnIntegerLiteralTypeToWriteThisClockPath => {
                "timed model needs an integer literal type to write this clock path"
            }
            Self::AGuardPartIsEmpty => "a guard part is empty",
            Self::AdmittedTimedModelEdgeIsAbsent => "admitted timed-model edge is absent",
            Self::AdmittedTimedModelBindingIsAbsent => "admitted timed-model binding is absent",
            Self::TextLiteralIsMalformed => "text literal is malformed",
            Self::LiteralStringIsMalformed => "literal string is malformed",
            Self::IntegerLiteralIsMalformed => "integer literal is malformed",
            Self::RationalNumeratorIsMalformed => "rational numerator is malformed",
            Self::RationalDenominatorIsMalformed => "rational denominator is malformed",
            Self::RationalDenominatorIsZero => "rational denominator is zero",
        }
    }
}
