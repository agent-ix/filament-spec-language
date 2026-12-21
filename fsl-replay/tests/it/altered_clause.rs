// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked clauses rebuilt through the provider's constructors with one
//! value altered, as a clause that breaks an invariant S3 guarantees.

use filament_checked::construct;
use filament_checked::model::hyper::{
    CheckedHyperClause, HyperIdentity, PackageStepPredicate, StepRead,
};
use filament_checked::model::temporal::{
    AggregateKind, AggregateWindow, CheckedAggregate, CheckedFormula, CheckedInterval,
    CheckedTemporalClause, FormulaNode, TemporalProfile,
};
use filament_exact::NodeKey;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};

fn fixture_step_read(read: &StepRead) -> StepRead {
    match read {
        StepRead::Operation { trace } => StepRead::Operation {
            trace: trace.clone(),
        },
        StepRead::Receiver { trace, object } => StepRead::Receiver {
            trace: trace.clone(),
            object: object
                .checked_copy(fixture_bounds(), fixture_storage())
                .expect("the receiver identity copies"),
        },
        StepRead::Argument(argument) => StepRead::Argument(Box::new(construct::argument_read(
            argument.trace().to_owned(),
            argument.operation().clone(),
            argument.parameter().to_owned(),
            argument.index(),
            argument
                .parameter_type()
                .checked_copy(fixture_bounds(), fixture_storage())
                .expect("the argument type copies"),
        ))),
        StepRead::Stutter => StepRead::Stutter,
    }
}

fn fixture_reads(reads: &[StepRead]) -> Vec<StepRead> {
    reads.iter().map(fixture_step_read).collect()
}

fn fixture_hyper_identity(identity: &HyperIdentity) -> HyperIdentity {
    let package_steps = identity.package_steps();
    let predicates = |predicates: &[PackageStepPredicate]| {
        predicates
            .iter()
            .map(|predicate| {
                let (condition, slots) = predicate.condition();
                construct::package_step_predicate(
                    predicate.variables().to_vec(),
                    fixture_reads(predicate.reads()),
                    fixture_reads(predicate.slots()),
                    condition.clone(),
                    slots,
                )
            })
            .collect()
    };
    construct::hyper_identity_with_package_steps(
        identity.aliases().to_vec(),
        identity.parameters().to_vec(),
        identity.prefix().to_vec(),
        identity.mu_universal().to_vec(),
        identity.mu_existential().to_vec(),
        identity.align_skip().to_vec(),
        identity.body().to_vec(),
        predicates(package_steps.mu_universal()),
        predicates(package_steps.mu_existential()),
        package_steps.align_skip().to_vec(),
    )
}

fn fixture_interval(interval: &CheckedInterval) -> CheckedInterval {
    use filament_semantic_value::bound::TimedInterval;
    match interval {
        CheckedInterval::Steps(steps) => CheckedInterval::Steps(*steps),
        CheckedInterval::Timed(timed) => {
            let lower = timed
                .lower()
                .checked_copy(fixture_bounds(), fixture_storage())
                .expect("the interval lower bound copies");
            let copy = match timed.upper() {
                Some(upper) => TimedInterval::new(
                    lower,
                    timed.lower_closed(),
                    upper
                        .checked_copy(fixture_bounds(), fixture_storage())
                        .expect("the interval upper bound copies"),
                    timed.upper_closed(),
                    fixture_bounds(),
                    fixture_storage(),
                ),
                None => TimedInterval::unbounded(lower, timed.lower_closed(), fixture_bounds()),
            }
            .expect("the fixture interval admits");
            CheckedInterval::Timed(copy)
        }
    }
}

fn fixture_formula(formula: &CheckedFormula) -> CheckedFormula {
    let nodes = formula
        .nodes()
        .iter()
        .map(|node| match node {
            FormulaNode::Constant(value) => FormulaNode::Constant(*value),
            FormulaNode::Holds => FormulaNode::Holds,
            FormulaNode::Aggregate => FormulaNode::Aggregate,
            FormulaNode::Not(operand) => FormulaNode::Not(*operand),
            FormulaNode::And(left, right) => FormulaNode::And(*left, *right),
            FormulaNode::Or(left, right) => FormulaNode::Or(*left, *right),
            FormulaNode::Implies(left, right) => FormulaNode::Implies(*left, *right),
            FormulaNode::Unary {
                operator,
                interval,
                operand,
            } => FormulaNode::Unary {
                operator: *operator,
                interval: interval.as_ref().map(fixture_interval),
                operand: *operand,
            },
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => FormulaNode::Binary {
                operator: *operator,
                interval: interval.as_ref().map(fixture_interval),
                left: *left,
                right: *right,
            },
        })
        .collect();
    construct::checked_formula(nodes, formula.root())
}

fn fixture_aggregate(aggregate: &CheckedAggregate) -> CheckedAggregate {
    let kind = match aggregate.kind() {
        AggregateKind::Count => AggregateKind::Count,
        AggregateKind::Sum => AggregateKind::Sum,
        AggregateKind::Min => AggregateKind::Min,
        AggregateKind::Max => AggregateKind::Max,
        AggregateKind::Fraction => AggregateKind::Fraction,
        AggregateKind::Quantile(level) => AggregateKind::Quantile(
            level
                .checked_copy(fixture_bounds(), fixture_storage())
                .expect("the quantile level copies"),
        ),
    };
    let window = match aggregate.window() {
        AggregateWindow::Positions { lower, upper } => AggregateWindow::Positions {
            lower: *lower,
            upper: *upper,
        },
        AggregateWindow::Duration(duration) => {
            AggregateWindow::Duration(Box::new(construct::duration_window(
                duration
                    .lower()
                    .checked_copy(fixture_bounds(), fixture_storage())
                    .expect("the duration lower bound copies"),
                duration
                    .upper()
                    .checked_copy(fixture_bounds(), fixture_storage())
                    .expect("the duration upper bound copies"),
                duration.unit().clone(),
            )))
        }
    };
    construct::checked_aggregate(kind, window, aggregate.min_count(), aggregate.comparison())
}

/// `clause` with every object parameter's alias replaced by `alias`.
pub fn with_parameter_alias(clause: &CheckedHyperClause, alias: &str) -> CheckedHyperClause {
    assert!(
        !clause.parameters().is_empty(),
        "the clause has a parameter"
    );
    let parameters = clause
        .parameters()
        .iter()
        .map(|parameter| {
            construct::hyper_object_parameter(
                parameter.name().to_owned(),
                alias.to_owned(),
                parameter.object().clone(),
            )
        })
        .collect();
    let atoms = (0..clause.formula().nodes().len())
        .filter_map(|index| {
            clause
                .condition(
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(index),
                )
                .map(|condition| {
                    (
                        index,
                        construct::checked_atom_condition(
                            condition
                                .body()
                                .checked_copy(fixture_bounds(), fixture_storage())
                                .expect("the fixture atom copies"),
                            condition.slots(),
                            condition.components().clone(),
                        ),
                    )
                })
        })
        .collect();
    let predicates = |predicates: &[filament_checked::model::hyper::CheckedStepPredicate]| {
        predicates
            .iter()
            .map(|predicate| {
                let (condition, slots) = predicate.condition();
                construct::checked_step_predicate(
                    predicate.variables().to_vec(),
                    fixture_reads(predicate.reads()),
                    fixture_reads(predicate.slots()),
                    condition
                        .checked_copy(fixture_bounds(), fixture_storage())
                        .expect("the step predicate copies"),
                    slots,
                )
            })
            .collect()
    };
    construct::checked_hyper_clause(
        clause.name().to_owned(),
        clause.profile(),
        clause.quantifiers().to_vec(),
        parameters,
        clause.align_skip().to_vec(),
        fixture_formula(clause.formula()),
        clause.form(),
        clause.copy_group().clone(),
        predicates(clause.mu_universal()),
        predicates(clause.mu_existential()),
        clause.atom_slots().to_vec(),
        atoms,
        clause.package_atoms().clone(),
        fixture_hyper_identity(clause.identity()),
        clause.node().cloned(),
        clause.occurrence().cloned(),
        clause.claim().clone(),
        clause.package_subject_models().cloned(),
        clause.fairness_preserving_copy_group().clone(),
    )
}

/// `clause` with its profile replaced by `profile`.
pub fn with_profile(
    clause: &CheckedTemporalClause,
    profile: TemporalProfile,
) -> CheckedTemporalClause {
    let _: &NodeKey = clause.clock_binding();
    let named_type = |(name, ty): &(String, filament_exact::ValueType)| {
        (
            name.clone(),
            ty.checked_copy(fixture_bounds(), fixture_storage())
                .expect("the fixture type copies"),
        )
    };
    construct::checked_temporal_clause(
        clause.name().to_owned(),
        profile,
        named_type(clause.over()),
        clause.clock().to_owned(),
        clause.clock_binding().clone(),
        clause.horizon(),
        fixture_formula(clause.formula()),
        clause.activation(),
        clause.trigger().map(named_type),
        clause.captures().iter().map(named_type).collect(),
        clause.fairness().to_vec(),
        clause.protocol_fairness().to_vec(),
        clause.claim().clone(),
        clause.capture_site(),
        clause
            .aggregates()
            .iter()
            .map(|(key, aggregate)| (*key, fixture_aggregate(aggregate)))
            .collect(),
        clause.property_form(),
        clause.timed_form().is_some(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the altered fixture clause constructs")
}
