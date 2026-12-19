// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plan-synthesis data that holds no rule (ADR-039 rank 0): the plan-length
//! domain, objective direction and kind, evaluated values, monitor verdicts,
//! and weighted outcomes of a probabilistic prefix. The plan step, the plan
//! view and the rule interface stay in the parent module.

use filament_exact::Rational;
use fsl_eval::simulation::model::ModelSimState;

/// The plan lengths the declaration's `domain` admits: an integer range
/// with both bounds and no negative value (FSpec FR-650, FR-806).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlanLengths {
    pub(super) min: u64,
    pub(super) max: u64,
}

impl PlanLengths {
    /// The lengths `min..=max`; `None` when `min > max`.
    pub const fn new(min: u64, max: u64) -> Option<Self> {
        if min > max {
            None
        } else {
            Some(Self { min, max })
        }
    }

    /// Whether a plan of `length` steps is a value of the domain.
    pub const fn contains(&self, length: u64) -> bool {
        self.min <= length && length <= self.max
    }

    /// `max D`, the longest plan explored.
    pub const fn max(&self) -> u64 {
        self.max
    }

    /// `min D`, the shortest plan admitted by the domain.
    pub const fn min(&self) -> u64 {
        self.min
    }
}

/// The objective's direction (FSpec FR-802 "Comparison").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Direction {
    /// Smaller values improve.
    Minimize,
    /// Greater values improve.
    Maximize,
}

/// FSpec FR-802's classification of the objective.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObjectiveKind {
    /// A sum of per-step costs (including `length`, whose cost is 1 per
    /// step): `PlanRules::step_cost` supplies each term.
    StepSum,
    /// Any other objective: `PlanRules::objective` evaluates it on a
    /// completed plan.
    General,
}

/// The result of evaluating a general objective on a completed plan.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ObjectiveEvaluation {
    /// A comparable exact projection of the typed objective value.
    Value(Rational),
    /// The objective is undefined for this plan.
    Undefined,
    /// A floating-point NaN excludes this plan under FR-802.
    NaN,
}

/// A policy monitor's verdict after reading one position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MonitorStep {
    /// The prefix is still admissible; the monitor's next canonical state.
    Continue(Vec<u8>),
    /// A safety monitor rejected the prefix, which is pruned (FSpec FR-803).
    Reject,
}

/// One model state and its exact weight in a probabilistic plan prefix.
#[derive(Clone, Debug)]
pub struct PlanOutcome {
    /// The model state reached on this outcome.
    pub state: ModelSimState,
    /// The exact probability of reaching `state`.
    pub probability: Rational,
    /// Policy monitor state on this outcome.
    pub monitors: Vec<Vec<u8>>,
}

/// One adversarial choice of the model's stochastic transition relation.
#[derive(Clone, Debug)]
pub struct PlanScenario {
    /// The exact weighted support in this adversarial scenario.
    pub outcomes: Vec<PlanOutcome>,
}

/// A running exact objective value, including its family's admitted payload.
/// The payload preserves Decimal scale and rounding state across extensions;
/// ordering and certificate values use the exact Rational projection.
#[derive(Clone, Debug)]
pub struct StepTotal {
    /// Exact rational projection used for comparisons and certificate values.
    pub value: Rational,
    pub(crate) carried: Option<filament_exact::Value>,
}

impl StepTotal {
    /// A Rational-only adapter's running value. Source adapters retain their
    /// typed payload instead of reconstructing it from this projection.
    pub fn from_rational(value: Rational) -> Self {
        Self {
            value,
            carried: None,
        }
    }

    /// The exact mathematical value used for canonical objective ordering.
    pub fn value(&self) -> &Rational {
        &self.value
    }
}

#[doc(hidden)]
pub fn retained_step(value: Rational, carried: filament_exact::Value) -> StepTotal {
    StepTotal {
        value,
        carried: Some(carried),
    }
}
#[doc(hidden)]
pub fn retained_value(total: &StepTotal) -> Option<&filament_exact::Value> {
    total.carried.as_ref()
}
