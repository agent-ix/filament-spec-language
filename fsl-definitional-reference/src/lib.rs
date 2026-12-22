// SPDX-License-Identifier: AGPL-3.0-or-later
//! Support for an exact, deliberately small semantic reference used by checker tests.
//!
//! This crate is a test oracle, never a verdict route. Its dependency surface
//! is restricted to checked packages and data crates so it cannot inherit a
//! producer, analyzer, or checker decision. Unsupported expressions are
//! refused rather than delegated to production semantics.

#![forbid(unsafe_code)]

use filament_checked::model::probabilistic::{CheckedReward, ProbScheduler};
use filament_checked::node::NodeKind;
use filament_exact::{Bounds, Stop, StorageBudget, Value};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::reward::{RewardEvaluationFailure, RewardEvaluator};
use ix_trace_rs::implements;

use crate::exact::{copy_all, exact};

mod exact;
mod export_prism;
mod export_tchecker;
mod fragment;
mod interpreter;
mod model;
mod weighted;
pub use export_prism::{export_prism, ReferencePrismExport};
pub use export_tchecker::{export_tchecker, ReferenceTcheckerExport, ReferenceTimedClaim};
pub use fragment::validate_tiny_fragment;
#[cfg(any(test, feature = "test-support"))]
pub use interpreter::ReferenceClockState;
pub use interpreter::{
    checked_random_operation_mdp, checked_support_expected_reward, checked_support_probability,
    evaluate_boolean, evaluate_finite_value, measure_mass_at_most, ReferenceFiniteState,
    ReferenceLasso, ReferenceMeasureOutcome, ReferenceTimedTrace, ReferenceTransitionGraph,
};
pub use model::{
    can_reach_target, decide_bounded_probability_claim, has_exactly_one_path, ReferenceModel,
    ReferenceObject, ReferenceOperation,
};
pub use weighted::{ReferenceAction, ReferenceWeightedModel};

/// Maximum horizon enumerated by the reference's finite-horizon solver.
pub const MAX_HORIZON_STEPS: usize = 256;

/// Scheduler quantifiers understood independently of the source claim syntax.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReferenceSchedulerQuantifier {
    /// A claim required to hold under every enabled scheduler.
    Every,
    /// A claim whose truth asks whether some scheduler can achieve the bound.
    Some,
    /// A claim evaluated under this fixed, declared workload.
    Workload(String),
}

/// The scheduler quantifier represented by a checked probabilistic claim.
pub fn scheduler_quantifier(scheduler: &ProbScheduler) -> ReferenceSchedulerQuantifier {
    match scheduler {
        ProbScheduler::Every => ReferenceSchedulerQuantifier::Every,
        ProbScheduler::Workload(name) => ReferenceSchedulerQuantifier::Workload(name.clone()),
    }
}

/// Refuses a quantile over some scheduler. A declared workload is one fixed
/// scheduler and is admitted, as is every scheduler.
#[implements("FR-1051-AC-19")]
pub fn validate_quantile_scheduler(
    scheduler: &ReferenceSchedulerQuantifier,
) -> Result<(), ReferenceRefusal> {
    match scheduler {
        ReferenceSchedulerQuantifier::Some => Err(ReferenceRefusal {
            construct: "quantile claim over some scheduler".to_owned(),
        }),
        ReferenceSchedulerQuantifier::Every | ReferenceSchedulerQuantifier::Workload(_) => Ok(()),
    }
}

/// A state-indexed action relation for a finite, exact probabilistic model.
/// Each action is a finite distribution over state indices. The target set is
/// supplied separately to the reachability query.
#[derive(Debug, PartialEq)]
pub struct TinyMdp {
    actions: Vec<Vec<Vec<(usize, filament_exact::Rational)>>>,
}

impl TinyMdp {
    /// Builds a model from state, action and transition rows. Every state must
    /// have at least one action; distributions must be nonempty, in range,
    /// nonnegative and sum exactly to one.
    pub fn new(
        actions: Vec<Vec<Vec<(usize, filament_exact::Rational)>>>,
    ) -> Result<Self, ReferenceRefusal> {
        for state in &actions {
            if state.is_empty() {
                return Err(ReferenceRefusal {
                    construct: "state with no available action".to_owned(),
                });
            }
            for action in state {
                if action.is_empty() {
                    return Err(ReferenceRefusal {
                        construct: "empty probabilistic support".to_owned(),
                    });
                }
                let exact = exact();
                let mut total = exact.zero()?;
                for (destination, probability) in action {
                    if *destination >= actions.len() {
                        return Err(ReferenceRefusal {
                            construct: "transition destination outside finite state space"
                                .to_owned(),
                        });
                    }
                    if exact.lt(probability, &exact.zero()?)? {
                        return Err(ReferenceRefusal {
                            construct: "negative probability weight".to_owned(),
                        });
                    }
                    total = exact.add(&total, probability)?;
                }
                if total != exact.one()? {
                    return Err(ReferenceRefusal {
                        construct: "probability weights do not sum to one".to_owned(),
                    });
                }
            }
        }
        if actions.is_empty() {
            return Err(ReferenceRefusal {
                construct: "empty finite state space".to_owned(),
            });
        }
        Ok(Self { actions })
    }

    /// Maximum probability of reaching a target within `horizon` steps,
    /// allowing deterministic scheduler choices to depend on both state and
    /// steps remaining. An iterative dynamic program keeps the best exact
    /// expectation at each horizon.
    #[implements("FR-1051-AC-19")]
    pub fn some_scheduler_reachability_within(
        &self,
        initial: usize,
        targets: &[bool],
        horizon: usize,
    ) -> Result<filament_exact::Rational, ReferenceRefusal> {
        if horizon > MAX_HORIZON_STEPS {
            return Err(ReferenceRefusal {
                construct: "horizon exceeds the reference step bound".to_owned(),
            });
        }
        if initial >= self.actions.len() || targets.len() != self.actions.len() {
            return Err(ReferenceRefusal {
                construct: "initial state or target set outside finite state space".to_owned(),
            });
        }
        let exact = exact();
        let mut values = targets
            .iter()
            .map(|target| if *target { exact.one() } else { exact.zero() })
            .collect::<Result<Vec<_>, _>>()?;
        for _ in 0..horizon {
            let mut next = copy_all(&values)?;
            for (state, actions) in self.actions.iter().enumerate() {
                if targets[state] {
                    continue;
                }
                let mut best: Option<filament_exact::Rational> = None;
                for action in actions {
                    let mut sum = exact.zero()?;
                    for (destination, probability) in action {
                        sum = exact.add(&sum, &exact.mul(probability, &values[*destination])?)?;
                    }
                    best = Some(match best {
                        Some(held) if !exact.lt(&held, &sum)? => held,
                        _ => sum,
                    });
                }
                next[state] = best.expect("construction requires at least one action per state");
            }
            values = next;
        }
        exact.copy(&values[initial])
    }

    /// Maximum exact accumulated state-action reward over a finite horizon.
    /// `rewards[state][action]` must have one entry per available action.
    pub fn some_scheduler_expected_reward_within(
        &self,
        initial: usize,
        rewards: &[Vec<filament_exact::Rational>],
        horizon: usize,
    ) -> Result<filament_exact::Rational, ReferenceRefusal> {
        if horizon > MAX_HORIZON_STEPS {
            return Err(ReferenceRefusal {
                construct: "horizon exceeds the reference step bound".to_owned(),
            });
        }
        if initial >= self.actions.len()
            || rewards.len() != self.actions.len()
            || rewards
                .iter()
                .zip(&self.actions)
                .any(|(state_rewards, actions)| state_rewards.len() != actions.len())
        {
            return Err(ReferenceRefusal {
                construct: "reward table outside finite state/action space".to_owned(),
            });
        }
        let exact = exact();
        let mut values = (0..self.actions.len())
            .map(|_| exact.zero())
            .collect::<Result<Vec<_>, _>>()?;
        for _ in 0..horizon {
            let mut next = Vec::with_capacity(values.len());
            for (state, actions) in self.actions.iter().enumerate() {
                let mut best: Option<filament_exact::Rational> = None;
                for (action_index, action) in actions.iter().enumerate() {
                    let mut sum = exact.copy(&rewards[state][action_index])?;
                    for (destination, probability) in action {
                        sum = exact.add(&sum, &exact.mul(probability, &values[*destination])?)?;
                    }
                    best = Some(match best {
                        Some(held) if !exact.lt(&held, &sum)? => held,
                        _ => sum,
                    });
                }
                next.push(best.expect("model construction requires one action per state"));
            }
            values = next;
        }
        exact.copy(&values[initial])
    }
}

/// Reference-owned evaluator supplied when package checking needs a reward
/// evaluator. It only admits reward bodies in the tiny literal fragment.
#[derive(Clone, Copy, Debug, Default)]
pub struct ReferenceRewardEvaluator;

/// A construct the tiny reference does not define. Callers must not attach a
/// truth value to a package refused with this error.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReferenceRefusal {
    /// The unsupported construct, in stable diagnostic wording.
    pub construct: String,
}

/// Refuses an operation guard containing disjunction.
///
/// The fragment admits conjunctive guards. This check walks the checked
/// operation clauses from [`SourceCheckedGraph`]; it does not parse or reinterpret
/// source text.
#[implements("FR-1051-AC-19")]
pub fn validate_conjunctive_guards(graph: &SourceCheckedGraph) -> Result<(), ReferenceRefusal> {
    for model in graph.checked().timed_models() {
        for guard in model.guards() {
            if guard.parts().len() > 1 {
                return Err(ReferenceRefusal {
                    construct: "disjunctive timed guard".to_owned(),
                });
            }
        }
    }
    for clause in graph.checked().state_clauses() {
        if clause.kind() != StateClauseKind::Precondition || clause.operation().is_none() {
            continue;
        }
        let mut pending = vec![clause.body().root()];
        while let Some(node) = pending.pop() {
            if matches!(
                node.kind(),
                NodeKind::Connective(filament_checked::node::Connective::Or, _, _, _)
            ) {
                return Err(ReferenceRefusal {
                    construct: "disjunctive operation guard".to_owned(),
                });
            }
            pending.extend(node.children());
        }
    }
    Ok(())
}

impl RewardEvaluator for ReferenceRewardEvaluator {
    fn evaluate(
        &self,
        _graph: &filament_checked::CheckedGraph,
        reward: &CheckedReward,
        arguments: Vec<Value>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<Value, RewardEvaluationFailure>, fsl_foundation::stop_record::StopRecord>
    {
        let expression = reward.body().root();
        match expression.kind() {
            NodeKind::Literal(literal)
                if matches!(
                    &literal.0,
                    Value::Integer(_) | Value::Rational(_) | Value::Quantity(_)
                ) && arguments.len() == reward.parameters().len() =>
            {
                match literal.0.checked_copy(bounds, storage) {
                    Ok(value) => Ok(Ok(value)),
                    Err(filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::Allocation { requested_bytes },
                    )) => Ok(Err(RewardEvaluationFailure {
                        diagnostic_code: Code::ResourceExhausted,
                        catalog: CatalogCode::new("resource_exhausted", "allocation-failed"),
                        fields: vec![("requested_bytes", requested_bytes.to_string())],
                        semantic_incomplete: None,
                    })),
                    Err(filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::Capacity { .. },
                    )) => Ok(Err(RewardEvaluationFailure {
                        diagnostic_code: Code::ResourceExhausted,
                        catalog: CatalogCode::new(
                            "resource_exhausted",
                            "reservation-size-overflow",
                        ),
                        fields: vec![],
                        semantic_incomplete: None,
                    })),
                    Err(stop) => fsl_foundation::stop_record::StopRecord::from_kernel(
                        stop,
                        "storage.session_bytes",
                    )
                    .map_err(|not_a_stop| match not_a_stop {
                        fsl_foundation::stop_record::NotAStop(stop) => {
                            unreachable!("handled non-stop physical failures: {stop:?}")
                        }
                    })
                    .map(Err),
                }
            }
            _ => Ok(Err(RewardEvaluationFailure {
                diagnostic_code: Code::UnsupportedConstruct,
                catalog: CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                fields: vec![("what", "reward outside literal rational fragment".into())],
                semantic_incomplete: None,
            })),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::TinyMdp;
    use crate::exact::exact;
    use filament_exact::Rational;
    use ix_trace_rs::trace;

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        exact()
            .ratio(numerator, denominator)
            .expect("hand-derived probabilities have nonzero denominators")
    }

    /// The first action is best with one step left, while the other is best
    /// with two: a scheduler must observe the remaining horizon.
    #[trace("FR-1051-AC-19")]
    #[test]
    fn horizon_reachability_uses_remaining_steps_in_scheduler_choice() {
        // At state 0, action A reaches target 2 with 3/5 immediately. Action
        // B reaches state 1, whose sole action reaches target with 9/10.
        // Thus the hand values are 3/5 at horizon one and 9/10 at horizon
        // two; a stationary choice at state 0 cannot achieve both.
        let model = TinyMdp::new(vec![
            vec![
                vec![(2, ratio(3, 5)), (3, ratio(2, 5))],
                vec![(1, ratio(1, 1))],
            ],
            vec![vec![(2, ratio(9, 10)), (3, ratio(1, 10))]],
            vec![vec![(2, ratio(1, 1))]],
            vec![vec![(3, ratio(1, 1))]],
        ])
        .expect("all finite distributions sum exactly to one");
        let targets = [false, false, true, false];

        assert_eq!(
            model
                .some_scheduler_reachability_within(0, &targets, 1)
                .expect("valid initial state and target set"),
            ratio(3, 5)
        );
        assert_eq!(
            model
                .some_scheduler_reachability_within(0, &targets, 2)
                .expect("valid initial state and target set"),
            ratio(9, 10)
        );
    }

    #[test]
    fn finite_horizon_reward_uses_exact_transition_weights() {
        let model = TinyMdp::new(vec![
            vec![vec![(1, ratio(1, 2)), (2, ratio(1, 2))]],
            vec![vec![(1, ratio(1, 1))]],
            vec![vec![(2, ratio(1, 1))]],
        ])
        .expect("each exact support sums to one");
        // One step earns zero. On step two, state 1 earns 4 and state 2
        // earns 0, so the exact two-step expected reward is 1/2 * 4 = 2.
        let rewards = vec![vec![ratio(0, 1)], vec![ratio(4, 1)], vec![ratio(0, 1)]];
        assert_eq!(
            model
                .some_scheduler_expected_reward_within(0, &rewards, 2)
                .expect("finite exact reward is supported"),
            ratio(2, 1)
        );
    }

    #[test]
    fn horizon_solver_refuses_steps_past_its_declared_bound() {
        let model = TinyMdp::new(vec![vec![vec![(0, ratio(1, 1))]]])
            .expect("the self-loop distribution is exact");
        let refusal = model
            .some_scheduler_reachability_within(0, &[false], super::MAX_HORIZON_STEPS + 1)
            .expect_err("the reference refuses horizons beyond its bound");
        assert_eq!(
            refusal.construct,
            "horizon exceeds the reference step bound"
        );
    }

    #[trace("FR-1051-AC-19")]
    #[test]
    fn quantile_refuses_some_but_preserves_every_and_workload_schedulers() {
        use super::{validate_quantile_scheduler, ReferenceSchedulerQuantifier};

        assert_eq!(
            validate_quantile_scheduler(&ReferenceSchedulerQuantifier::Some)
                .expect_err("AC-19's some-scheduler quantile is refused")
                .construct,
            "quantile claim over some scheduler"
        );
        assert!(validate_quantile_scheduler(&ReferenceSchedulerQuantifier::Every).is_ok());
        assert!(
            validate_quantile_scheduler(&ReferenceSchedulerQuantifier::Workload("Even".into()))
                .is_ok()
        );
    }
}
