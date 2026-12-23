// SPDX-License-Identifier: AGPL-3.0-or-later
//! S3's finite reward-domain validation (FR-185).

use super::exact_ops::Exact;
use super::stage_exec::StageExec;
use crate::check::node_walk::NodeWalk;
use filament_checked::model::probabilistic::CheckedReward;
use filament_checked::node::NodeKind;
use filament_exact::{EnumMember, Integer, Stop, Value, ValueType};

use super::{CheckCause, SemanticCheckRefusal, SourceCheckedGraph};
use crate::model::reward::RewardEvaluator;

enum Domain {
    Values { values: Vec<Value>, index: usize },
    Integers { current: Integer, upper: Integer },
    Empty,
}

impl Domain {
    fn current(&self, exact: Exact<'_>) -> Result<Option<Value>, Stop> {
        Ok(match self {
            Self::Values { values, index } => values
                .get(*index)
                .map(|value| value.checked_copy(exact.bounds(), exact.storage()))
                .transpose()?,
            Self::Integers { current, .. } => Some(Value::Integer(exact.copy(current)?)),
            Self::Empty => None,
        })
    }

    fn advance(&mut self, exact: Exact<'_>) -> Result<bool, Stop> {
        Ok(match self {
            Self::Values { values, index } if *index + 1 < values.len() => {
                *index += 1;
                true
            }
            Self::Integers { current, upper } => {
                let next = exact.add(current, &Integer::one())?;
                if exact.less(upper, &next)? {
                    false
                } else {
                    *current = next;
                    true
                }
            }
            Self::Values { .. } | Self::Empty => false,
        })
    }

    fn reset(&mut self) {
        match self {
            Self::Values { index, .. } => *index = 0,
            Self::Integers { .. } | Self::Empty => {}
        }
    }
}

/// Check every finite argument vector of every reward read at S3. A reward
/// that reads an unbounded domain is deferred to model admission (FR-187).
pub(super) fn check_reward_signs(
    graph: &SourceCheckedGraph,
    evaluator: &dyn RewardEvaluator,
    exec: &mut StageExec,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    for reward in graph.checked().probabilistic_model().rewards() {
        check_reward(graph, reward, evaluator, exec)?;
    }
    Ok(())
}

fn check_reward(
    graph: &SourceCheckedGraph,
    reward: &CheckedReward,
    evaluator: &dyn RewardEvaluator,
    exec: &mut StageExec,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let parameter_count = reward.parameters().len();
    let mut read = vec![false; parameter_count];
    for node in reward.body().root().descendants() {
        if let NodeKind::Local(slot) = node.kind() {
            if *slot < parameter_count {
                read[*slot] = true;
            }
        }
    }

    let exact = Exact::new(exec.bounds(), exec.storage());
    let stopped = |stop: Stop| {
        vec![super::stage_exec::stop_refusal(
            &crate::check::probabilistic::evaluation_location(reward.declared()),
            &stop,
        )]
    };
    let mut arguments = reward
        .parameters()
        .iter()
        .map(|(_, ty)| representative(ty, exact))
        .collect::<Result<Vec<_>, _>>()
        .map_err(stopped)?;
    let mut positions = Vec::new();
    let mut domains = Vec::new();
    for (position, (name, ty)) in reward.parameters().iter().enumerate() {
        if !read[position] {
            continue;
        }
        let domain = match graph
            .checked()
            .probabilistic_model()
            .random_parameter(reward.operation().key(), name)
        {
            Some(random) => Some(Domain::Values {
                values: random
                    .support()
                    .iter()
                    .map(|support| {
                        support
                            .value()
                            .0
                            .checked_copy(exact.bounds(), exact.storage())
                    })
                    .collect::<Result<_, _>>()
                    .map_err(stopped)?,
                index: 0,
            }),
            None => finite_domain(ty, exact).map_err(stopped)?,
        };
        let Some(domain) = domain else {
            return Ok(());
        };
        if matches!(domain, Domain::Empty) {
            return Ok(());
        }
        if let Some(value) = domain.current(exact).map_err(stopped)? {
            arguments[position] = value;
        }
        positions.push(position);
        domains.push(domain);
    }

    loop {
        exec.bounds().poll().map_err(stopped)?;

        let copied = arguments
            .iter()
            .map(|argument| argument.checked_copy(exact.bounds(), exact.storage()))
            .collect::<Result<Vec<_>, _>>()
            .map_err(stopped)?;
        match evaluator
            .evaluate(
                &graph.checked,
                reward,
                copied,
                exec.bounds(),
                exec.storage(),
            )
            .map_err(|record| {
                vec![super::stage_exec::model_stop_refusal(
                    &crate::check::probabilistic::evaluation_location(reward.declared()),
                    &record,
                )]
            })? {
            Ok(Value::Integer(value)) if value.is_negative() => {
                return Err(vec![
                    negative_refusal(reward, &arguments, exact).map_err(stopped)?
                ]);
            }
            Ok(Value::Quantity(value)) if value.magnitude().numerator().is_negative() => {
                return Err(vec![
                    negative_refusal(reward, &arguments, exact).map_err(stopped)?
                ]);
            }
            Ok(_) => {}
            Err(failure) => {
                return Err(vec![SemanticCheckRefusal {
                    location: crate::check::probabilistic::evaluation_location(reward.declared()),
                    cause: Box::new(CheckCause::RewardEvaluation(Box::new(failure))),
                }]);
            }
        }

        if positions.is_empty() {
            break;
        }
        let mut advanced = false;
        for index in (0..domains.len()).rev() {
            if domains[index].advance(exact).map_err(stopped)? {
                arguments[positions[index]] = domains[index]
                    .current(exact)
                    .map_err(stopped)?
                    .expect("a finite non-empty domain advances to a value");
                advanced = true;
                break;
            }
            domains[index].reset();
            arguments[positions[index]] = domains[index]
                .current(exact)
                .map_err(stopped)?
                .expect("a finite non-empty domain resets to a value");
        }
        if !advanced {
            break;
        }
    }
    Ok(())
}

fn finite_domain(ty: &ValueType, exact: Exact<'_>) -> Result<Option<Domain>, Stop> {
    Ok(match ty {
        ValueType::Boolean => Some(Domain::Values {
            values: vec![Value::Boolean(false), Value::Boolean(true)],
            index: 0,
        }),
        ValueType::Int(interval) => Some(Domain::Integers {
            current: exact.copy(interval.lower())?,
            upper: exact.copy(interval.upper())?,
        }),
        ValueType::Enum(shape) => {
            let values = shape
                .variants()
                .enumerate()
                .map(|(rank, variant)| {
                    Ok(Value::Enum(EnumMember::construct(
                        variant.clone(),
                        u32::try_from(rank).expect("enum rank fits u32"),
                        exact.bounds(),
                        exact.storage(),
                    )?))
                })
                .collect::<Result<Vec<_>, Stop>>()?;
            if values.is_empty() {
                Some(Domain::Empty)
            } else {
                Some(Domain::Values { values, index: 0 })
            }
        }
        _ => None,
    })
}

fn representative(ty: &ValueType, exact: Exact<'_>) -> Result<Value, Stop> {
    Ok(match ty {
        ValueType::Boolean => Value::Boolean(false),
        ValueType::Integer | ValueType::Int(_) => Value::Integer(Integer::from(0_i64)),
        ValueType::Enum(shape) => match shape.variants().next() {
            Some(variant) => Value::Enum(EnumMember::construct(
                variant.clone(),
                0,
                exact.bounds(),
                exact.storage(),
            )?),
            None => Value::Boolean(false),
        },
        _ => Value::Boolean(false),
    })
}

/// The refusal of a negative reward, naming each argument by its complete
/// value spelling under the stage bounds.
fn negative_refusal(
    reward: &CheckedReward,
    arguments: &[Value],
    exact: Exact<'_>,
) -> Result<SemanticCheckRefusal, Stop> {
    let spelling = fsl_foundation::diagnostic::Spelling::new(exact.bounds(), exact.storage());
    let values = reward
        .parameters()
        .iter()
        .zip(arguments)
        .map(|((name, _), value)| Ok((name.clone(), spelling.value(value)?)))
        .collect::<Result<_, Stop>>()?;
    Ok(SemanticCheckRefusal {
        location: crate::check::probabilistic::evaluation_location(reward.declared()),
        cause: Box::new(CheckCause::Probabilistic(Box::new(
            super::ProbabilisticCause::NegativeReward {
                operation: reward.operation().name().to_owned(),
                reward: reward.name().to_owned(),
                arguments: values,
            },
        ))),
    })
}
