// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051's export of one probabilistic claim and its model to the PRISM
//! language, for an external tool used as a test oracle only. Every construct
//! the text cannot state with the claim's meaning is refused by name.

use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::UnaryTemporal;
use std::fmt::Write as _;

use filament_checked::model::probabilistic::{
    Bound, CheckedPredicate, CheckedProbabilisticClaim, Event, ProbForm, ProbScheduler, ReachTarget,
};
use filament_checked::model::temporal::CheckedInterval;
use filament_exact::{Integer, Rational, Value};
use filament_semantic_value::bound::TemporalUpper;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

use crate::interpreter::{evaluate_boolean, ReferenceFiniteState};
use crate::model::{ReferenceObject, ReferenceOperation};
use crate::weighted::ReferenceWeightedModel;
use crate::ReferenceRefusal;

/// One exported model with the one property that states its claim's value,
/// and the counts a tool that builds the same model reports.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReferencePrismExport {
    /// The model text.
    pub model: String,
    /// The property: the claim's quantity, not its bound.
    pub property: String,
    /// The number of states.
    pub states: usize,
    /// The number of actions over all states.
    pub choices: usize,
    /// The number of `(action, post-state)` rows.
    pub transitions: usize,
}

fn refuse(construct: impl Into<String>) -> ReferenceRefusal {
    ReferenceRefusal {
        construct: construct.into(),
    }
}

/// The quantity a claim's form asks for.
enum Quantity<'claim> {
    Within(u64),
    Eventually,
    Reward(&'claim str),
    LongRun,
}

fn quantity(
    claim: &CheckedProbabilisticClaim,
) -> Result<(Quantity<'_>, &Bound, &CheckedPredicate), ReferenceRefusal> {
    const WINDOW: &str = "window other than eventually[0, h] holds(P)";
    match &claim.form() {
        ProbForm::Probability { bound, event } => {
            let Event::Formula {
                formula, horizon, ..
            } = event
            else {
                return Err(refuse("measure comparison"));
            };
            let nodes = formula.formula().nodes();
            let FormulaNode::Unary {
                operator: UnaryTemporal::Eventually,
                interval: Some(CheckedInterval::Steps(steps)),
                operand,
            } = &nodes[formula.formula().root().index()]
            else {
                return Err(refuse(WINDOW));
            };
            let from_zero = steps.lower() == 0;
            let to_horizon = matches!(
                steps.upper(),
                TemporalUpper::Finite(upper)
                    if upper == *horizon
            );
            if !from_zero
                || !to_horizon
                || !matches!(nodes[operand.index()], FormulaNode::Holds { .. })
            {
                return Err(refuse(WINDOW));
            }
            let target = formula
                .condition(operand.index())
                .ok_or_else(|| refuse("holds atom without a checked condition"))?;
            Ok((Quantity::Within(*horizon), bound, target))
        }
        ProbForm::Reach { bound, target } => match target {
            ReachTarget::Eventually(target) => Ok((Quantity::Eventually, bound, target)),
            ReachTarget::Until(..) | ReachTarget::Always(_) => {
                Err(refuse("until or always reachability"))
            }
        },
        ProbForm::ExpectedReward {
            bound,
            reward,
            until,
        } => Ok((Quantity::Reward(reward.as_str()), bound, until)),
        ProbForm::LongRunFraction {
            bound,
            predicate,
            weight: None,
        } => Ok((Quantity::LongRun, bound, predicate)),
        ProbForm::LongRunFraction { .. } => Err(refuse("weighted long-run fraction")),
        ProbForm::Quantile { .. } => Err(refuse("quantile")),
        ProbForm::MeanOfFraction { .. } => Err(refuse("mean of a fraction")),
        ProbForm::MeanTime { .. } => Err(refuse("probabilistic timed claim")),
    }
}

fn number(value: &Rational) -> String {
    if *value.denominator() == Integer::one() {
        value.numerator().to_string()
    } else {
        format!("{}/{}", value.numerator(), value.denominator())
    }
}

fn valuation(state: &ReferenceFiniteState) -> String {
    let fields: Vec<String> = state
        .entries()
        .map(|((object, field), value)| {
            let value = match value {
                Value::Boolean(value) => value.to_string(),
                Value::Integer(value) => value.to_string(),
                _ => "?".to_owned(),
            };
            format!("{object}.{field}={value}")
        })
        .collect();
    fields.join(" ")
}

/// Exports `claim` over the model explored from `initial`. `instance` is the
/// value of the claim's `over` parameter. The property asks for the minimum
/// under every scheduler for a lower bound and the maximum for an upper one.
#[implements("FR-1051-AC-29")]
pub fn export_prism(
    graph: &SourceCheckedGraph,
    claim: &CheckedProbabilisticClaim,
    objects: &[ReferenceObject],
    operations: &[ReferenceOperation],
    initial: &ReferenceFiniteState,
    instance: &Value,
) -> Result<ReferencePrismExport, ReferenceRefusal> {
    if !claim.fairness().is_empty() {
        return Err(refuse("fairness set"));
    }
    if claim.activation().is_each() {
        return Err(refuse("on each activation"));
    }
    let (quantity, bound, target) = quantity(claim)?;
    let reward = match quantity {
        Quantity::Reward(name) => Some(name),
        _ => None,
    };
    let explored = ReferenceWeightedModel::explore(
        graph,
        objects,
        operations,
        initial,
        &claim.scheduler(),
        reward,
    )?;
    let states = explored.states();
    if states.len() < 2 {
        return Err(refuse("model of one state"));
    }
    let body = target
        .body()
        .map(|body| body.root())
        .ok_or_else(|| refuse("claim predicate without a source body"))?;
    let mut labelled = Vec::new();
    for (index, state) in states.iter().enumerate() {
        if evaluate_boolean(
            graph,
            body,
            std::slice::from_ref(instance),
            state,
            state,
        )? {
            labelled.push(format!("s={index}"));
        }
    }
    if labelled.is_empty() {
        return Err(refuse("target label on no state"));
    }

    let decides = matches!(claim.scheduler(), ProbScheduler::Every);
    let mut model = String::new();
    // Writing to a `String` cannot fail.
    let _ = writeln!(model, "{}\n", if decides { "mdp" } else { "dtmc" });
    for (index, state) in states.iter().enumerate() {
        let _ = writeln!(model, "// s={index}: {}", valuation(state));
    }
    let _ = writeln!(
        model,
        "module model\n  s : [0..{}] init 0;",
        states.len() - 1
    );
    let mut choices = 0;
    let mut transitions = 0;
    let mut rewards = Vec::new();
    for (index, actions) in explored.actions().iter().enumerate() {
        for (choice, action) in actions.iter().enumerate() {
            let label = if decides {
                format!("c{index}_{choice}")
            } else {
                String::new()
            };
            let row: Vec<String> = action
                .successors
                .iter()
                .map(|(target, probability)| format!("{} : (s'={target})", number(probability)))
                .collect();
            let _ = writeln!(model, "  [{label}] s={index} -> {};", row.join(" + "));
            let guard = if decides {
                format!("[{label}] s={index}")
            } else {
                format!("s={index}")
            };
            rewards.push(format!("  {guard} : {};", number(&action.reward)));
            choices += 1;
            transitions += action.successors.len();
        }
    }
    let _ = writeln!(model, "endmodule\n");
    let _ = writeln!(model, "label \"target\" = {};", labelled.join(" | "));
    if let Some(name) = reward {
        let _ = writeln!(model, "\nrewards \"{name}\"");
        for row in rewards {
            let _ = writeln!(model, "{row}");
        }
        let _ = writeln!(model, "endrewards");
    }

    let optimum = match (decides, bound) {
        (false, _) => "",
        (true, Bound::AtLeast(_)) => "min",
        (true, Bound::AtMost(_)) => "max",
    };
    let property = match quantity {
        Quantity::Within(horizon) => format!("P{optimum}=? [ F<={horizon} \"target\" ]"),
        Quantity::Eventually => format!("P{optimum}=? [ F \"target\" ]"),
        Quantity::Reward(name) => format!("R{{\"{name}\"}}{optimum}=? [ F \"target\" ]"),
        Quantity::LongRun => format!("LRA{optimum}=? [ \"target\" ]"),
    };
    Ok(ReferencePrismExport {
        model,
        property,
        states: states.len(),
        choices,
        transitions,
    })
}
