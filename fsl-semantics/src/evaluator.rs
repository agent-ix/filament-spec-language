// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free evaluator projections shared with downstream evaluator crates.

/// Project a checked FSL temporal profile to the provider's evaluator enum.
pub fn temporal_profile(
    profile: crate::check::TemporalProfile,
) -> filament_checked::model::temporal::TemporalProfile {
    match profile {
        crate::check::TemporalProfile::EventPositionFalseExtension => {
            filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
        }
        crate::check::TemporalProfile::FixedSampleFalseExtension => {
            filament_checked::model::temporal::TemporalProfile::FixedSampleFalseExtension
        }
        crate::check::TemporalProfile::TimestampedEventFiniteWindow => {
            filament_checked::model::temporal::TemporalProfile::TimestampedEventFiniteWindow
        }
        crate::check::TemporalProfile::InfiniteTrace => {
            filament_checked::model::temporal::TemporalProfile::InfiniteTrace
        }
        crate::check::TemporalProfile::Timed => {
            filament_checked::model::temporal::TemporalProfile::Timed
        }
    }
}

/// Project an authored channel delivery premise into its source-free
/// evaluator value.
pub fn channel_delivery(
    delivery: fsl_forms::ChannelDelivery,
) -> filament_semantic_value::protocol::ChannelDelivery {
    use filament_semantic_value::protocol::ChannelDelivery as EvaluatorDelivery;

    match delivery {
        fsl_forms::ChannelDelivery::Unknown => EvaluatorDelivery::Unknown,
        fsl_forms::ChannelDelivery::AtMostOnce => EvaluatorDelivery::AtMostOnce,
        fsl_forms::ChannelDelivery::AtLeastOnce => EvaluatorDelivery::AtLeastOnce,
        fsl_forms::ChannelDelivery::ExactlyOncePremise => EvaluatorDelivery::ExactlyOncePremise,
        fsl_forms::ChannelDelivery::Between { lower, upper } => {
            EvaluatorDelivery::Between { lower, upper }
        }
    }
}

/// Project an authored channel overflow premise into its source-free
/// evaluator value.
pub fn channel_overflow(
    overflow: fsl_forms::ChannelOverflow,
) -> filament_semantic_value::protocol::ChannelOverflow {
    use filament_semantic_value::protocol::{ChannelOverflow as EvaluatorOverflow, LossSelector};

    match overflow {
        fsl_forms::ChannelOverflow::Reject => EvaluatorOverflow::Reject,
        fsl_forms::ChannelOverflow::Block => EvaluatorOverflow::Block,
        fsl_forms::ChannelOverflow::Loss(selector) => EvaluatorOverflow::Loss(match selector {
            fsl_forms::LossSelector::Head => LossSelector::Head,
            fsl_forms::LossSelector::Tail => LossSelector::Tail,
            fsl_forms::LossSelector::New => LossSelector::New,
        }),
    }
}

/// Project an authored channel capacity premise into its source-free
/// evaluator value.
pub fn channel_capacity(
    capacity: &fsl_forms::ChannelCapacity,
) -> filament_semantic_value::protocol::ChannelCapacity {
    use filament_semantic_value::protocol::ChannelCapacity as EvaluatorCapacity;

    match capacity {
        fsl_forms::ChannelCapacity::Literal(value) => EvaluatorCapacity::Literal(*value),
        fsl_forms::ChannelCapacity::Symbolic(name) => EvaluatorCapacity::Symbolic(name.clone()),
    }
}

/// Project an authored access ordering into its source-free evaluator value.
pub fn access_ordering(
    ordering: fsl_forms::AccessOrdering,
) -> filament_semantic_value::protocol::AccessOrdering {
    use filament_semantic_value::protocol::AccessOrdering as EvaluatorOrdering;

    match ordering {
        fsl_forms::AccessOrdering::Relaxed => EvaluatorOrdering::Relaxed,
        fsl_forms::AccessOrdering::Acquire => EvaluatorOrdering::Acquire,
        fsl_forms::AccessOrdering::Release => EvaluatorOrdering::Release,
        fsl_forms::AccessOrdering::AcqRel => EvaluatorOrdering::AcqRel,
        fsl_forms::AccessOrdering::SeqCst => EvaluatorOrdering::SeqCst,
    }
}

/// Project the checker-classified access family into its evaluator value.
pub fn access_class(
    class: crate::check::AccessClass,
) -> filament_checked::model::protocol::AccessClass {
    use filament_checked::model::protocol::AccessClass as EvaluatorClass;

    match class {
        crate::check::AccessClass::Load => EvaluatorClass::Load,
        crate::check::AccessClass::Store => EvaluatorClass::Store,
        crate::check::AccessClass::Rmw => EvaluatorClass::Rmw,
        crate::check::AccessClass::Local => EvaluatorClass::Local,
    }
}

/// Project FSL's closed temporal profile enum to the provider evaluator enum.
pub fn temporal_profile(
    profile: crate::check::TemporalProfile,
) -> filament_checked::model::temporal::TemporalProfile {
    match profile {
        crate::check::TemporalProfile::EventPositionFalseExtension => {
            filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
        }
        crate::check::TemporalProfile::FixedSampleFalseExtension => {
            filament_checked::model::temporal::TemporalProfile::FixedSampleFalseExtension
        }
        crate::check::TemporalProfile::TimestampedEventFiniteWindow => {
            filament_checked::model::temporal::TemporalProfile::TimestampedEventFiniteWindow
        }
        crate::check::TemporalProfile::InfiniteTrace => {
            filament_checked::model::temporal::TemporalProfile::InfiniteTrace
        }
        crate::check::TemporalProfile::Timed => {
            filament_checked::model::temporal::TemporalProfile::Timed
        }
    }
}

/// Project the source checker's task-set records to the provider's
/// span-free evaluator records. The original checker records remain on the
/// checked graph for source diagnostics and location lookup.
pub fn task_sets(
    checked: &crate::check::CheckedTaskSets,
) -> filament_checked::model::task::CheckedTaskSets {
    use filament_checked::construct;
    use filament_checked::model::task as evaluator;

    let operation = |operation: &crate::check::ProbabilisticOperation| {
        construct::probabilistic_operation(
            operation.model().to_owned(),
            operation.key().clone(),
            operation.declaring(),
            operation.declaring_key().cloned(),
            operation.name().to_owned(),
        )
    };
    let task_sets = checked
        .task_sets()
        .iter()
        .map(|set| {
            let unit = set.unit.as_ref();
            let tasks = set
                .tasks
                .iter()
                .map(|task| {
                    let arrival = match &task.arrival {
                        crate::check::Arrival::Periodic { period } => {
                            evaluator::Arrival::Periodic {
                                period: period.clone(),
                            }
                        }
                        crate::check::Arrival::Sporadic { min_interarrival } => {
                            evaluator::Arrival::Sporadic {
                                min_interarrival: min_interarrival.clone(),
                            }
                        }
                    };
                    let wcet = match &task.wcet {
                        crate::check::Wcet::Single(work) => evaluator::Wcet::Single(work.clone()),
                        crate::check::Wcet::Dual { lo, hi } => evaluator::Wcet::Dual {
                            lo: lo.clone(),
                            hi: hi.clone(),
                        },
                    };
                    let criticality = match task.criticality {
                        crate::check::Criticality::Lo => evaluator::Criticality::Lo,
                        crate::check::Criticality::Hi => evaluator::Criticality::Hi,
                    };
                    construct::task(
                        task.name.clone(),
                        arrival,
                        task.deadline.clone(),
                        task.bcet.clone(),
                        wcet,
                        task.priority,
                        criticality,
                        task.jitter.clone(),
                        task.blocking.clone(),
                    )
                })
                .collect();
            construct::checked_task_set(
                set.name.clone(),
                unit.map(|unit| unit.name.clone()),
                unit.map(|unit| unit.node.clone()),
                unit.map(|unit| unit.dimension.clone()),
                tasks,
            )
        })
        .collect();
    let claims = checked
        .claims()
        .iter()
        .map(|source_claim| {
            let claim = match &source_claim.claim {
                crate::check::ScheduleClaim::Schedulable(policy) => {
                    let policy = match policy {
                        crate::check::SchedulingPolicy::FixedPriority => {
                            evaluator::SchedulingPolicy::FixedPriority
                        }
                        crate::check::SchedulingPolicy::Edf => evaluator::SchedulingPolicy::Edf,
                        crate::check::SchedulingPolicy::Amc => evaluator::SchedulingPolicy::Amc,
                    };
                    evaluator::ScheduleClaim::Schedulable(policy)
                }
                crate::check::ScheduleClaim::Response { task, bound } => {
                    evaluator::ScheduleClaim::Response {
                        task: task.clone(),
                        bound: bound.clone(),
                    }
                }
            };
            construct::checked_schedule_claim(
                source_claim.name.clone(),
                source_claim.task_set.clone(),
                claim,
                source_claim.node_id.clone(),
                source_claim.occurrence,
            )
        })
        .collect();
    let releases = checked
        .releases()
        .iter()
        .map(|release| {
            construct::checked_release(
                release.task_set().to_owned(),
                release.task().to_owned(),
                operation(release.operation()),
            )
        })
        .collect();
    let mode_switches = checked
        .mode_switches()
        .iter()
        .map(|switch| {
            construct::checked_mode_switch(
                switch.task_set().to_owned(),
                operation(switch.operation()),
            )
        })
        .collect();

    construct::checked_task_sets(task_sets, claims, releases, mode_switches)
}

/// Project a checked probabilistic model to the provider's source-free
/// evaluator records. FSL retains the original records and their locations
/// on `CheckedGraph`.
pub fn probabilistic_model(
    checked: &crate::check::CheckedProbabilisticModel,
) -> filament_checked::model::probabilistic::CheckedProbabilisticModel {
    use filament_checked::construct;
    use filament_checked::model::probabilistic as evaluator;

    let operation = |operation: &crate::check::ProbabilisticOperation| {
        construct::probabilistic_operation(
            operation.model().to_owned(),
            operation.key().clone(),
            operation.declaring(),
            operation.declaring_key().cloned(),
            operation.name().to_owned(),
        )
    };
    let random_parameters = checked
        .random_parameters()
        .iter()
        .enumerate()
        .map(|(declared, parameter)| {
            let support = parameter
                .support()
                .iter()
                .map(|item| {
                    construct::support_value(
                        item.value.clone(),
                        item.weight.clone(),
                        item.probability.clone(),
                    )
                })
                .collect();
            construct::checked_random_parameter(
                declared,
                operation(parameter.operation()),
                parameter.parameter().to_owned(),
                parameter.position(),
                parameter.value_type().clone(),
                support,
            )
        })
        .collect();
    let rewards = checked
        .rewards()
        .iter()
        .enumerate()
        .map(|(declared, reward)| {
            let function = reward.function().cloned();
            construct::checked_reward(
                declared,
                reward.name().to_owned(),
                operation(reward.operation()),
                reward.parameters().to_vec(),
                reward.value_type().clone(),
                reward.evaluator_body().clone(),
                reward.slots(),
                reward.slot_names().to_vec(),
                function.clone(),
                reward.expression_operand().cloned(),
                reward.declaring_node().cloned(),
                function
                    .as_ref()
                    .and_then(|node| checked.reward_function_check_mode(node)),
            )
        })
        .collect();
    let read_rewards = checked
        .read_rewards()
        .iter()
        .map(|reward| {
            construct::checked_read_reward(
                reward.declared,
                reward.name.clone(),
                operation(&reward.operation),
                reward.parameters.clone(),
                reward.value_type.clone(),
                reward.function.clone(),
            )
        })
        .collect();
    let workloads = checked
        .workloads()
        .iter()
        .enumerate()
        .map(|(declared, workload)| {
            construct::workload(
                declared,
                workload.name().to_owned(),
                workload.model().to_owned(),
                workload.model_key().cloned(),
                workload
                    .weights()
                    .iter()
                    .map(|(operation_value, weight)| (operation(operation_value), weight.clone()))
                    .collect(),
            )
        })
        .collect();
    let delays = checked
        .delays()
        .iter()
        .enumerate()
        .map(|(declared, delay)| {
            construct::checked_delay(
                declared,
                operation(delay.operation()),
                match delay.distribution() {
                    crate::check::DelayDistribution::Uniform => {
                        evaluator::DelayDistribution::Uniform
                    }
                    crate::check::DelayDistribution::UniformRange { a, b } => {
                        evaluator::DelayDistribution::UniformRange {
                            lower: a.clone(),
                            upper: b.clone(),
                        }
                    }
                    crate::check::DelayDistribution::Exponential { rate } => {
                        evaluator::DelayDistribution::Exponential { rate: rate.clone() }
                    }
                    crate::check::DelayDistribution::Discrete(values) => {
                        evaluator::DelayDistribution::Discrete(values.clone())
                    }
                },
            )
        })
        .collect();
    let claims = checked.claims().iter().map(probabilistic_claim).collect();

    construct::checked_probabilistic_model(
        random_parameters,
        rewards,
        read_rewards,
        workloads,
        delays,
        claims,
    )
}

/// Project one probabilistic claim to its source-free evaluator value.
pub fn probabilistic_claim(
    claim: &crate::check::CheckedProbabilisticClaim,
) -> filament_checked::model::probabilistic::CheckedProbabilisticClaim {
    use filament_checked::construct;
    use filament_checked::model::probabilistic as evaluator;

    let predicate = |predicate: &crate::check::CheckedPredicate| {
        construct::checked_probabilistic_predicate(
            predicate.evaluator_body().cloned(),
            predicate.package_node().cloned(),
            predicate.slots(),
        )
    };
    let bound = |bound: &crate::check::Bound| match bound {
        crate::check::Bound::AtLeast(value) => construct::probabilistic_bound(true, value.clone()),
        crate::check::Bound::AtMost(value) => construct::probabilistic_bound(false, value.clone()),
    };
    let weighting = |weight: &crate::check::Weighting| match weight {
        crate::check::Weighting::Delay => evaluator::Weighting::Delay,
        crate::check::Weighting::Reward(name) => evaluator::Weighting::Reward(name.clone()),
    };
    let fraction = |measure: &crate::check::FractionMeasure| {
        construct::fraction_measure(
            predicate(&measure.predicate),
            measure.window,
            measure.timed_window.clone(),
            measure.weight.as_ref().map(weighting),
        )
    };
    let measure = |measure: &crate::check::BoundedMeasure| match measure {
        crate::check::BoundedMeasure::Accumulate {
            reward,
            from,
            until,
            within,
            timed_within,
        } => evaluator::BoundedMeasure::Accumulate {
            reward: reward.clone(),
            from: Box::new(predicate(from)),
            until: Box::new(predicate(until)),
            within: *within,
            timed_within: timed_within.clone(),
        },
        crate::check::BoundedMeasure::Steps {
            from,
            until,
            within,
            timed_within,
        } => evaluator::BoundedMeasure::Steps {
            from: Box::new(predicate(from)),
            until: Box::new(predicate(until)),
            within: *within,
            timed_within: timed_within.clone(),
        },
        crate::check::BoundedMeasure::Elapsed {
            from,
            until,
            within,
            ..
        } => evaluator::BoundedMeasure::Elapsed {
            from: Box::new(predicate(from)),
            until: Box::new(predicate(until)),
            within: within.clone(),
        },
        crate::check::BoundedMeasure::Fraction(fraction_value) => {
            evaluator::BoundedMeasure::Fraction(fraction(fraction_value))
        }
    };
    let event = |event: &crate::check::Event| match event {
        crate::check::Event::Formula {
            formula,
            horizon,
            timed_horizon,
        } => {
            let conditions = formula
                .conditions()
                .iter()
                .map(|(index, condition)| (*index, predicate(condition)))
                .collect();
            evaluator::Event::Formula {
                formula: construct::checked_probabilistic_temporal_formula(
                    formula.formula().evaluator_view(),
                    conditions,
                ),
                horizon: *horizon,
                timed_horizon: timed_horizon.clone(),
            }
        }
        crate::check::Event::Compare {
            measure: measured,
            bound: threshold,
        } => evaluator::Event::Compare {
            measure: measure(measured),
            bound: bound(threshold),
        },
    };
    let form = match &claim.form {
        crate::check::ProbForm::Probability {
            bound: threshold,
            event: claim_event,
        } => evaluator::ProbForm::Probability {
            bound: bound(threshold),
            event: event(claim_event),
        },
        crate::check::ProbForm::Quantile {
            q,
            measure: measured,
            threshold,
        } => evaluator::ProbForm::Quantile {
            q: q.clone(),
            measure: measure(measured),
            threshold: bound(threshold),
        },
        crate::check::ProbForm::MeanOfFraction {
            bound: threshold,
            fraction: measured,
        } => evaluator::ProbForm::MeanOfFraction {
            bound: bound(threshold),
            fraction: fraction(measured),
        },
        crate::check::ProbForm::LongRunFraction {
            bound: threshold,
            predicate: pred,
            weight,
        } => evaluator::ProbForm::LongRunFraction {
            bound: bound(threshold),
            predicate: predicate(pred),
            weight: weight.as_ref().map(weighting),
        },
        crate::check::ProbForm::Reach {
            bound: threshold,
            target,
        } => {
            let target = match target {
                crate::check::ReachTarget::Eventually(pred) => {
                    evaluator::ReachTarget::Eventually(predicate(pred))
                }
                crate::check::ReachTarget::Until(left, right) => {
                    evaluator::ReachTarget::Until(predicate(left), predicate(right))
                }
                crate::check::ReachTarget::Always(pred) => {
                    evaluator::ReachTarget::Always(predicate(pred))
                }
            };
            evaluator::ProbForm::Reach {
                bound: bound(threshold),
                target,
            }
        }
        crate::check::ProbForm::ExpectedReward {
            bound: threshold,
            reward,
            until,
        } => evaluator::ProbForm::ExpectedReward {
            bound: bound(threshold),
            reward: reward.clone(),
            until: predicate(until),
        },
        crate::check::ProbForm::MeanTime {
            bound: threshold,
            until,
        } => evaluator::ProbForm::MeanTime {
            bound: bound(threshold),
            until: predicate(until),
        },
    };
    let activation = match &claim.activation {
        crate::check::ClaimActivation::Origin => construct::claim_activation(None, None, None, 0),
        crate::check::ClaimActivation::Each {
            binder,
            value_type,
            guard,
            guard_slots,
            ..
        } => construct::claim_activation(
            Some(binder.clone()),
            Some(value_type.clone()),
            guard.as_ref().map(|guard| guard.evaluator_view().clone()),
            *guard_slots,
        ),
    };
    let scheduler = match &claim.scheduler {
        crate::check::ProbScheduler::Workload(name) => {
            evaluator::ProbScheduler::Workload(name.clone())
        }
        crate::check::ProbScheduler::Every => evaluator::ProbScheduler::Every,
    };
    let confidence = claim.confidence.as_ref().map(|confidence| {
        construct::confidence(
            confidence.alpha.clone(),
            confidence.beta.clone(),
            confidence.indifference.clone(),
        )
    });
    let over = claim.over.as_ref().map(|over| {
        (
            over.name.clone(),
            over.value_type.clone(),
            over.node().cloned(),
        )
    });
    let profile = crate::check::TemporalProfile::from_identity(claim.profile.identity())
        .expect("checked probabilistic claims have a recognized temporal profile")
        .evaluator_view();
    construct::checked_probabilistic_claim(
        claim.name.clone(),
        claim.subject.alias.clone(),
        profile,
        scheduler,
        claim.fairness.clone(),
        activation,
        form,
        confidence,
        over,
    )
}
