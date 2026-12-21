// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051's weighted exploration: the states of a checked model reachable
//! from one initial state, with the actions, probabilities and rewards FSpec
//! FR-406 gives them, read with the reference's own interpreter.

use filament_checked::model::state_clause::CheckedStateClause;
use std::collections::BTreeMap;

use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::node::NodeKind;
use filament_exact::{Rational, Value};
use filament_semantic_value::temporal::StateClauseKind;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

use crate::interpreter::{
    evaluate_boolean, operation_frame_allows_transition, ReferenceFiniteState,
};
use crate::model::{data_states, ReferenceObject, ReferenceOperation};
use crate::exact::{copy_values, exact};
use crate::ReferenceRefusal;

/// The product of valuations the post-state search reads per draw.
const MAX_WEIGHTED_STATES: usize = 4096;

/// The draws of one operation's random parameters the reference enumerates.
const MAX_DRAWS: usize = 4096;

fn refuse(construct: impl Into<String>) -> ReferenceRefusal {
    ReferenceRefusal {
        construct: construct.into(),
    }
}

/// One action of a state: its distribution over post-states and its expected
/// step reward.
#[derive(Debug)]
pub struct ReferenceAction {
    /// The expected reward of the step.
    pub reward: Rational,
    /// `(post-state, probability)`, one row per post-state, in state order.
    pub successors: Vec<(usize, Rational)>,
}

/// The reachable weighted graph of a model. State 0 is the initial state.
/// Under a workload each state has one action; under every scheduler it has
/// one per enabled operation identity. A state with no enabled identity has
/// one action that stays there with probability 1 and reward 0, FSpec
/// FR-406's terminal stutter step.
#[derive(Debug)]
pub struct ReferenceWeightedModel {
    states: Vec<ReferenceFiniteState>,
    actions: Vec<Vec<ReferenceAction>>,
}

/// What one identity does at one state.
struct Step {
    operation: usize,
    reward: Rational,
    successors: BTreeMap<usize, Rational>,
}

/// One operation identity with the checked rows the exploration reads.
struct Identity<'graph> {
    name: &'graph str,
    receiver: Value,
    preconditions: Vec<&'graph CheckedStateClause>,
    postconditions: Vec<&'graph CheckedStateClause>,
    /// Each joint draw of the arguments, by declared position, with its
    /// probability.
    draws: Vec<(Vec<Value>, Rational)>,
    reward: Option<Rational>,
}

fn identity<'graph>(
    graph: &'graph SourceCheckedGraph,
    objects: &[ReferenceObject],
    operation: &'graph ReferenceOperation,
    reward: Option<&str>,
) -> Result<Identity<'graph>, ReferenceRefusal> {
    let name = operation.operation.as_str();
    let receiver = &objects
        .iter()
        .find(|object| object.id == operation.receiver)
        .ok_or_else(|| refuse("operation receiver is not an object of the model"))?
        .reference;
    let receiver = exact().copy_value(receiver)?;
    let clauses: Vec<_> = graph
        .checked()
        .state_clauses()
        .iter()
        .filter(|clause| {
            clause
                .operation()
                .is_some_and(|item| item.declaration().name() == name)
        })
        .collect();
    let Some(declared) = clauses.first().and_then(|clause| clause.operation()) else {
        return Err(refuse("operation without checked clauses"));
    };
    let parameters = declared.declaration().parameters().len();
    let mut random: Vec<_> = graph
        .checked()
        .probabilistic_model()
        .random_parameters()
        .iter()
        .filter(|random| random.operation().name() == name)
        .collect();
    random.sort_by_key(|random| random.position());
    if random.len() != parameters
        || random
            .iter()
            .enumerate()
            .any(|(position, random)| random.position() != position)
    {
        return Err(refuse("operation parameter that is not random"));
    }
    let exact = exact();
    let mut draws = vec![(Vec::new(), exact.one()?)];
    for parameter in random {
        let mut longer = Vec::new();
        for (drawn, probability) in &draws {
            for support in parameter.support() {
                let mut drawn: Vec<Value> = copy_values(drawn)?;
                drawn.push(exact.copy_value(&support.value().0)?);
                longer.push((drawn, exact.mul(probability, support.probability())?));
            }
        }
        if longer.len() > MAX_DRAWS {
            return Err(refuse("more than 4096 draws of one operation"));
        }
        draws = longer;
    }
    let reward = match reward {
        None => None,
        Some(wanted) => {
            let declared = graph
                .checked()
                .probabilistic_model()
                .rewards()
                .iter()
                .find(|reward| reward.name() == wanted && reward.operation().name() == name)
                .ok_or_else(|| refuse("operation without a declared reward"))?;
            Some(match declared.body().root().kind() {
                NodeKind::Literal(literal) => match &literal.0 {
                    Value::Integer(value) => exact.of_integer(value)?,
                    Value::Rational(value) => exact.copy(value)?,
                    _ => return Err(refuse("reward that is not a plain number")),
                },
                _ => return Err(refuse("non-literal reward")),
            })
        }
    };
    let of_kind = |kind| {
        clauses
            .iter()
            .copied()
            .filter(|clause| clause.kind() == kind)
            .collect::<Vec<_>>()
    };
    Ok(Identity {
        name,
        receiver,
        preconditions: of_kind(StateClauseKind::Precondition),
        postconditions: of_kind(StateClauseKind::Postcondition),
        draws,
        reward,
    })
}

impl Identity<'_> {
    /// The distribution over valuations from `source`, `None` when the
    /// identity is not enabled there. One draw with no post-state beside one
    /// with a post-state, or with several, is outside the fragment.
    fn step(
        &self,
        graph: &SourceCheckedGraph,
        valuations: &[ReferenceFiniteState],
        source: &ReferenceFiniteState,
    ) -> Result<Option<BTreeMap<usize, Rational>>, ReferenceRefusal> {
        let mut successors = BTreeMap::<usize, Rational>::new();
        let mut without = 0_usize;
        let mut guarded = None;
        for (arguments, probability) in &self.draws {
            let mut locals = vec![exact().copy_value(&self.receiver)?];
            locals.extend(copy_values(arguments)?);
            let mut holds = true;
            for clause in &self.preconditions {
                holds &= evaluate_boolean(graph, clause.body().root(), &locals, source, source)?;
            }
            if guarded.replace(holds).is_some_and(|before| before != holds) {
                return Err(refuse("precondition that reads a drawn argument"));
            }
            if !holds {
                continue;
            }
            let mut found = None;
            for (target, after) in valuations.iter().enumerate() {
                let mut accepted = !self.postconditions.is_empty() || after.same_valuation(source);
                for clause in &self.postconditions {
                    accepted &=
                        evaluate_boolean(graph, clause.body().root(), &locals, source, after)?;
                }
                accepted = accepted
                    && operation_frame_allows_transition(graph, self.name, &locals, source, after)?;
                if accepted && found.replace(target).is_some() {
                    return Err(refuse("several post-states for one draw"));
                }
            }
            match found {
                Some(target) => {
                    let exact = exact();
                    let held = match successors.remove(&target) {
                        Some(held) => held,
                        None => exact.zero()?,
                    };
                    successors.insert(target, exact.add(&held, probability)?);
                }
                None => without += 1,
            }
        }
        if successors.is_empty() {
            return Ok(None);
        }
        if without > 0 {
            return Err(refuse("draw with no post-state"));
        }
        Ok(Some(successors))
    }
}

impl ReferenceWeightedModel {
    /// Explores from `initial` under `scheduler`, with the steps of the named
    /// `reward`, or no reward.
    #[implements("FR-1051-AC-29")]
    pub fn explore(
        graph: &SourceCheckedGraph,
        objects: &[ReferenceObject],
        operations: &[ReferenceOperation],
        initial: &ReferenceFiniteState,
        scheduler: &ProbScheduler,
        reward: Option<&str>,
    ) -> Result<Self, ReferenceRefusal> {
        crate::validate_tiny_fragment(graph)?;
        if !graph.checked().timed_models().is_empty() {
            return Err(refuse("probabilistic timed claim"));
        }
        let valuations = data_states(graph, objects, false)?;
        if valuations.len() > MAX_WEIGHTED_STATES {
            return Err(refuse(
                "weighted exploration over more than 4096 valuations",
            ));
        }
        let identities = operations
            .iter()
            .map(|operation| identity(graph, objects, operation, reward))
            .collect::<Result<Vec<_>, _>>()?;
        let start = valuations
            .iter()
            .position(|state| state.same_valuation(initial))
            .ok_or_else(|| refuse("initial valuation outside the declared domains"))?;
        let weights = match scheduler {
            ProbScheduler::Every => None,
            ProbScheduler::Workload(name) => Some(
                graph
                    .checked()
                    .probabilistic_model()
                    .workload(name)
                    .ok_or_else(|| refuse("missing checked workload"))?
                    .operations(),
            ),
        };

        let mut order = vec![start];
        let mut index = BTreeMap::from([(start, 0_usize)]);
        let mut actions = Vec::new();
        let mut next = 0;
        while next < order.len() {
            let source = &valuations[order[next]];
            let mut steps = Vec::new();
            for (operation, identity) in identities.iter().enumerate() {
                if let Some(successors) = identity.step(graph, &valuations, source)? {
                    steps.push(Step {
                        operation,
                        reward: match &identity.reward {
                            Some(reward) => exact().copy(reward)?,
                            None => exact().zero()?,
                        },
                        successors,
                    });
                }
            }
            for step in &mut steps {
                let mut renamed = BTreeMap::new();
                for (valuation, probability) in std::mem::take(&mut step.successors) {
                    let state = *index.entry(valuation).or_insert_with(|| {
                        order.push(valuation);
                        order.len() - 1
                    });
                    renamed.insert(state, probability);
                }
                step.successors = renamed;
            }
            actions.push(if steps.is_empty() {
                vec![ReferenceAction {
                    reward: exact().zero()?,
                    successors: vec![(next, exact().one()?)],
                }]
            } else if let Some(weights) = weights {
                vec![under_workload(weights, &identities, &steps)?]
            } else {
                steps
                    .into_iter()
                    .map(|step| ReferenceAction {
                        reward: step.reward,
                        successors: step.successors.into_iter().collect(),
                    })
                    .collect()
            });
            next += 1;
        }
        Ok(Self {
            states: order
                .into_iter()
                .map(|valuation| valuations[valuation].try_copy())
                .collect::<Result<_, _>>()?,
            actions,
        })
    }

    /// The reachable states; the first is the initial one.
    pub fn states(&self) -> &[ReferenceFiniteState] {
        &self.states
    }

    /// The actions of each state, indexed as [`Self::states`].
    pub fn actions(&self) -> &[Vec<ReferenceAction>] {
        &self.actions
    }
}

/// FSpec FR-406 "Under a workload": the enabled operations of positive weight
/// are chosen in proportion to their weights, or every enabled operation
/// uniformly when none has a positive weight; then each enabled identity of
/// the chosen operation uniformly.
fn under_workload(
    weights: &[(
        filament_checked::model::task::ProbabilisticOperation,
        Rational,
    )],
    identities: &[Identity<'_>],
    steps: &[Step],
) -> Result<ReferenceAction, ReferenceRefusal> {
    let exact = exact();
    let zero = exact.zero()?;
    let mut enabled = BTreeMap::<&str, (Rational, u32)>::new();
    for step in steps {
        let name = identities[step.operation].name;
        let weight = exact.copy(
            weights
                .iter()
                .find(|(operation, _)| operation.name() == name)
                .map(|(_, weight)| weight)
                .ok_or_else(|| refuse("operation without a workload weight"))?,
        )?;
        enabled.entry(name).or_insert((weight, 0)).1 += 1;
    }
    if enabled.values().all(|(weight, _)| *weight == zero) {
        for (weight, _) in enabled.values_mut() {
            *weight = exact.one()?;
        }
    }
    let mut total = exact.zero()?;
    for (weight, _) in enabled.values() {
        total = exact.add(&total, weight)?;
    }
    let mut reward = exact.zero()?;
    let mut successors = BTreeMap::<usize, Rational>::new();
    for step in steps {
        let (weight, count) = &enabled[identities[step.operation].name];
        let divisor = exact.mul(&total, &exact.of_i64(i64::from(*count))?)?;
        if divisor == zero {
            return Err(refuse("workload of total weight zero"));
        }
        let chosen = exact.div(weight, &divisor)?;
        if chosen == zero {
            continue;
        }
        reward = exact.add(&reward, &exact.mul(&chosen, &step.reward)?)?;
        for (target, probability) in &step.successors {
            let held = match successors.remove(target) {
                Some(held) => held,
                None => exact.zero()?,
            };
            successors.insert(
                *target,
                exact.add(&held, &exact.mul(&chosen, probability)?)?,
            );
        }
    }
    Ok(ReferenceAction {
        reward,
        successors: successors.into_iter().collect(),
    })
}
