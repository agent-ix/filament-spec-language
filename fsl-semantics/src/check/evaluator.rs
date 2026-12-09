// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free evaluator projections shared with downstream evaluator crates.

use ix_trace_rs::implements;

impl crate::model::operation::OperationTable {
    /// Project declared operations into the provider's evaluator-only table.
    #[implements("FR-103-AC-1", "FR-230-AC-23", "FR-400-AC-3")]
    pub(crate) fn evaluator_view(&self) -> filament_checked::model::operation::OperationTable {
        use filament_checked::construct;

        let mut table = construct::operation_table();
        for (owner, operations) in self.evaluator_entries() {
            let operations = operations
                .iter()
                .map(|operation| {
                    let effect = filament_checked::model::domain_package::OperationEffect {
                        modifies: operation.effect().modifies.clone(),
                        creates: operation.effect().creates.clone(),
                        deletes: operation.effect().deletes.clone(),
                        receiver_modifies: operation.effect().receiver_modifies.clone(),
                        deletes_receiver: operation.effect().deletes_receiver,
                        deletes_arguments: operation.effect().deletes_arguments.clone(),
                    };
                    let optional = (0..operation.parameters().len())
                        .map(|index| operation.parameter_is_optional(index))
                        .collect::<Vec<_>>();
                    let declaration = construct::operation_declaration(
                        operation.name().to_owned(),
                        operation.parameters().to_vec(),
                        operation.result().cloned(),
                        effect,
                    );
                    let declaration = construct::operation_declaration_with_optional_parameters(
                        declaration,
                        &optional,
                    );
                    construct::operation_declaration_with_clocks(
                        declaration,
                        operation.clock_parameters().to_vec(),
                        operation.clock_result(),
                    )
                })
                .collect();
            construct::declare_operations(&mut table, owner.clone(), operations);
        }
        table
    }
}

/// The canonical operation text used for a terminal stutter step.
pub const STUTTER_TEXT: &str = "stutter";

/// Whether a checked step argument has a canonical value-text decoder.
pub fn decodable_argument(value_type: &filament_exact::ValueType) -> bool {
    use filament_exact::ValueType;

    let mut current = value_type;
    loop {
        match current {
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::String
            | ValueType::Reference(_) => return true,
            ValueType::Option(payload) => current = payload,
            _ => return false,
        }
    }
}

/// Project an authored channel delivery premise into its source-free
/// evaluator value.
pub fn channel_delivery(
    delivery: filament_semantic_value::protocol::ChannelDelivery,
) -> filament_semantic_value::protocol::ChannelDelivery {
    delivery
}

/// The compiler's copy group restricted to classes without fairness.
///
/// EN-1 can quotient only these classes: a fair variable must retain its own
/// slot throughout a concrete behaviour. This projection stays in the
/// checker-owned evaluator boundary because provider constructors are sealed.
#[implements("FR-174-AC-5")]
pub fn fairness_preserving_copy_group(
    clause: &filament_checked::model::hyper::CheckedHyperClause,
) -> filament_checked::model::hyper::CopyGroup {
    use filament_checked::construct;
    use filament_checked::model::hyper::CopyGenerator;

    let group = clause.copy_group();
    let quantifiers = clause.quantifiers();
    let fair = |name: &str| {
        quantifiers
            .iter()
            .any(|quantifier| quantifier.variable() == name && !quantifier.fairness().is_empty())
    };
    let classes: Vec<Vec<String>> = group
        .classes()
        .iter()
        .filter(|class| !class.iter().any(|name| fair(name)))
        .cloned()
        .collect();
    let kept = |position: usize| {
        quantifiers.get(position).is_some_and(|quantifier| {
            classes
                .iter()
                .any(|class| class.contains(&quantifier.variable().to_owned()))
        })
    };
    let generators: Vec<CopyGenerator> = group
        .generators()
        .iter()
        .filter(|generator| kept(generator.first()))
        .map(|generator| {
            construct::copy_generator(
                generator.first(),
                generator.second(),
                generator.atoms().to_vec(),
            )
        })
        .collect();
    construct::copy_group(classes, generators)
}

/// Project an authored channel overflow premise into its source-free
/// evaluator value.
pub fn channel_overflow(
    overflow: filament_semantic_value::protocol::ChannelOverflow,
) -> filament_semantic_value::protocol::ChannelOverflow {
    overflow
}

/// Project an authored channel capacity premise into its source-free
/// evaluator value.
pub fn channel_capacity(
    capacity: &filament_semantic_value::protocol::ChannelCapacity,
) -> filament_semantic_value::protocol::ChannelCapacity {
    capacity.clone()
}

/// Project an authored access ordering into its source-free evaluator value.
pub fn access_ordering(
    ordering: filament_semantic_value::protocol::AccessOrdering,
) -> filament_semantic_value::protocol::AccessOrdering {
    ordering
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
                workload.package().to_owned(),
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
            predicate
                .package_claim()
                .cloned()
                .zip(predicate.package_node().cloned()),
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
        crate::check::ClaimActivation::Origin => construct::claim_activation(None, None, None),
        crate::check::ClaimActivation::Each {
            binder,
            value_type,
            guard,
            guard_slots,
            ..
        } => construct::claim_activation(
            Some(binder.clone()),
            Some(value_type.clone()),
            guard.as_ref().map(|guard| {
                construct::checked_probabilistic_predicate(
                    Some(guard.evaluator_view().clone()),
                    None,
                    *guard_slots,
                )
            }),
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
        evaluator::ModelSubjectRef {
            alias: claim.subject.alias.clone(),
            package: claim.subject.package.clone(),
        },
        profile,
        scheduler,
        claim.fairness.clone(),
        activation,
        form,
        confidence,
        over,
    )
}

impl super::CheckedExpression {
    /// Source-free expression projection used by evaluator consumers.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_view(&self) -> filament_checked::model::expression::CheckedExpression {
        filament_checked::construct::checked_expression(
            self.parameters.clone(),
            self.root.evaluator_view().clone(),
            self.slots,
            self.formed_units.evaluator_view(),
        )
    }
}

#[cfg(test)]
mod stack_safe_decodable_argument_tests {
    use super::decodable_argument;
    use crate::small_stack::on_small_stack;
    use filament_exact::ValueType;
    use ix_trace_rs::trace;

    /// The old recursive `decodable_argument`.
    fn decodable_argument_recursive(value_type: &ValueType) -> bool {
        match value_type {
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::String
            | ValueType::Reference(_) => true,
            ValueType::Option(payload) => decodable_argument_recursive(payload),
            _ => false,
        }
    }

    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_decodable_argument_matches_recursive() {
        let mut decodable = 0;
        for leaf in [
            ValueType::Boolean,
            ValueType::Integer,
            ValueType::String,
            ValueType::Uuid,
            ValueType::Bytes,
            ValueType::Timestamp,
        ] {
            let mut value_type = leaf;
            for _ in 0..8 {
                assert_eq!(
                    decodable_argument(&value_type),
                    decodable_argument_recursive(&value_type),
                    "{value_type:?}"
                );
                decodable += usize::from(decodable_argument(&value_type));
                value_type = ValueType::option(value_type);
            }
        }
        assert_eq!(decodable, 3 * 8);
    }

    /// A parameter typed with a 100,000-deep `Option` (reachable from source,
    /// as `check/lowering/tests/depth.rs` shows): the guard reads it on 512 KiB.
    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_decodable_argument_deep() {
        on_small_stack(|| {
            let decodable =
                (0..100_000).fold(ValueType::Integer, |inner, _| ValueType::option(inner));
            assert!(decodable_argument(&decodable));
            let undecodable =
                (0..100_000).fold(ValueType::Uuid, |inner, _| ValueType::option(inner));
            assert!(!decodable_argument(&undecodable));
        });
    }
}
