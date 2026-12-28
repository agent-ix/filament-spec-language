// SPDX-License-Identifier: AGPL-3.0-or-later
//! The closed rule census and checked claim dispatch.

use filament_contract_model::ClaimForm;
use ix_trace_rs::implements;

/// A proof rule from ADR-005 §6, in its published order.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[repr(u8)]
pub enum RuleKind {
    /// The selected value or implementation agreement.
    Value,
    /// Definedness at a demanded site.
    Definedness,
    /// A defined precondition and its application cover.
    Precondition,
    /// The selected postcondition on each actual outcome.
    Postcondition,
    /// Effects contained in the original location set.
    Frame,
    /// The invariant on admitted initial states.
    Initial,
    /// The invariant preserved by each original operation.
    Preserved,
    /// A constraint at its selected state or transition.
    Constraint,
    /// A whole bound implementation function.
    Function,
    /// The selected trace property.
    Temporal,
    /// The selected fairness premise or requirement.
    Fairness,
    /// A reachable graph property.
    Graph,
    /// The relation on two independent executions.
    TwoRun,
    /// The relation on the original execution lanes.
    StepRelation,
    /// A checked timing obligation.
    Timing,
    /// A role or transition in the selected protocol.
    Protocol,
    /// Initial and step correspondence between models or a model and code.
    Refinement,
}

impl RuleKind {
    /// Every rule in the order that indexes the coverage inventory.
    pub const ALL: [Self; 17] = [
        Self::Value,
        Self::Definedness,
        Self::Precondition,
        Self::Postcondition,
        Self::Frame,
        Self::Initial,
        Self::Preserved,
        Self::Constraint,
        Self::Function,
        Self::Temporal,
        Self::Fairness,
        Self::Graph,
        Self::TwoRun,
        Self::StepRelation,
        Self::Timing,
        Self::Protocol,
        Self::Refinement,
    ];

    /// The one-based published rule number.
    pub const fn ordinal(self) -> u8 {
        self as u8 + 1
    }

    pub(crate) const fn completion_goal(self) -> bool {
        matches!(
            self,
            Self::Definedness | Self::Precondition | Self::Function
        )
    }

    pub(crate) const fn requires_product(self) -> bool {
        matches!(
            self,
            Self::Temporal
                | Self::Fairness
                | Self::Graph
                | Self::TwoRun
                | Self::StepRelation
                | Self::Timing
                | Self::Protocol
                | Self::Refinement
        )
    }
}

/// How a checked claim form reaches its precise rule.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClaimRoute {
    /// This form fixes the proof rule.
    Rule(RuleKind),
    /// The selected checked clause or function fixes the ordered member census.
    Operation,
    /// The original checked target supplies the proof form.
    VerificationTarget,
    /// Only the checked timing members of this form enter proof lowering.
    TimingMembers,
    /// A dedicated analysis reader owns the form.
    Analysis,
}

impl ClaimRoute {
    /// Read the semantic form decoded by the checked package reader.
    #[implements("FSpec-FR-840-AC-5")]
    pub const fn from_form(form: ClaimForm) -> Self {
        match form {
            ClaimForm::VerificationClaim => Self::VerificationTarget,
            ClaimForm::AnalysisClaim
            | ClaimForm::SynthesisRequest
            | ClaimForm::ProbabilisticClaim => Self::Analysis,
            ClaimForm::Hyperproperty => Self::Rule(RuleKind::TwoRun),
            ClaimForm::StateGraph => Self::Rule(RuleKind::Graph),
            ClaimForm::StepRelation => Self::Rule(RuleKind::StepRelation),
            ClaimForm::Schedulability => Self::TimingMembers,
            ClaimForm::ValueValidity => Self::Rule(RuleKind::Value),
            ClaimForm::OperationContract => Self::Operation,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-840-AC-5")]
    fn every_checked_claim_form_has_one_dispatch() {
        let routes = ClaimForm::ALL
            .iter()
            .copied()
            .map(ClaimRoute::from_form)
            .collect::<Vec<_>>();
        assert_eq!(
            routes,
            [
                ClaimRoute::VerificationTarget,
                ClaimRoute::Analysis,
                ClaimRoute::Rule(RuleKind::TwoRun),
                ClaimRoute::Analysis,
                ClaimRoute::Analysis,
                ClaimRoute::Rule(RuleKind::Graph),
                ClaimRoute::Rule(RuleKind::StepRelation),
                ClaimRoute::TimingMembers,
                ClaimRoute::Rule(RuleKind::Value),
                ClaimRoute::Operation,
            ]
        );
    }
}
