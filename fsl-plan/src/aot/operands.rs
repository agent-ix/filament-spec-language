// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rebind operation descriptors to strict checked-package data.

use filament_checked::node::{IntegerDivisionOperator, NodeKind, RecordSlot};
use filament_checked::CheckedNode;
use filament_exact::{ArithmeticOperator, ComparisonOperator, OrderingOperator, ValueType};
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use fsl_eval::value::collections::Shape;
use fsl_foundation::expression_location_wire::ExpressionLocationWire;
use fsl_foundation::identity_text::WireLimits;
use fsl_semantics::check::SourceCheckedGraph;

use crate::executor::{Executor, Halt};
use crate::executor_data::{
    BuildCollectionData, BuildRecordData, BuildTupleData, BuildUnionData, BuildValueData,
    CoerceData, ContainsData, ConvertCollectionData, ConvertDecimalData, ConvertScalarData,
    ConvertTextData, DivideOperationData, EqualityOperationData, FieldData, FlattenData,
    IterationAbsorbData, IterationAccumulatorData, IterationFinishData, IterationNextData,
    IterationStartData, NamedAllInstancesData, OptionSomeData, PopulationObjectsData, ReachesData,
    RemoveOneData, SequencePushData, TupleProjectData, UnionMemberData, UnionPayloadData,
};
use crate::Repr;

use super::operations::Kind;
use super::ProjectionError;

pub(super) type Bound<'g> = Box<
    dyn Fn(&mut Executor<'_, '_>, [Repr; 2], i64, i64, &ExpressionLocation) -> Result<i64, Halt>
        + 'g,
>;

fn plain<'g>(
    run: impl Fn(&mut Executor<'_, '_>, [Repr; 2], i64, i64) -> Result<i64, Halt> + 'g,
) -> Bound<'g> {
    Box::new(move |state, operands, left, right, _location| run(state, operands, left, right))
}

pub(super) struct Site<'g, Child> {
    pub(super) kind: &'g NodeKind<Child>,
    pub(super) value_type: &'g ValueType,
    pub(super) scalar_source_type: Option<&'g ValueType>,
    pub(super) conversion_source_type: Option<&'g ValueType>,
    pub(super) population: Option<&'g NodeKind<Child>>,
}

impl<'g, Child> Site<'g, Child> {
    pub(super) fn new(
        kind: &'g NodeKind<Child>,
        value_type: &'g ValueType,
        child: impl Fn(&Child) -> Option<(&'g NodeKind<Child>, &'g ValueType)>,
    ) -> Self {
        let scalar_source_type = match kind {
            NodeKind::ConvertScalar(_, index) => child(index).map(|(_, value_type)| value_type),
            _ => None,
        };
        let conversion_source_type = match kind {
            NodeKind::ConvertText(_, index) => child(index).map(|(_, value_type)| value_type),
            _ => None,
        };
        let population = match kind {
            NodeKind::AllInstances { population } => child(population).map(|(kind, _)| kind),
            _ => None,
        };
        Self {
            kind,
            value_type,
            scalar_source_type,
            conversion_source_type,
            population,
        }
    }
}

pub(super) fn bind<'g>(
    operation: &Kind,
    graph: &'g SourceCheckedGraph,
    location: &ExpressionLocation,
    limits: &WireLimits<'_>,
) -> Result<Bound<'g>, ProjectionError> {
    bind_at(operation, location, || {
        let node = checked_site(graph, location, limits)?;
        Ok(Site::new(node.kind(), node.value_type(), |child| {
            let child = node.at(*child);
            Some((child.kind(), child.value_type()))
        }))
    })
}

pub(super) fn bind_at<'g, Child: 'g>(
    operation: &Kind,
    location: &ExpressionLocation,
    node: impl FnOnce() -> Result<Site<'g, Child>, ProjectionError>,
) -> Result<Bound<'g>, ProjectionError> {
    match *operation {
        Kind::And => Ok(Box::new(move |state, _, a, b, location| {
            state.run_and(a, b, location)
        })),
        Kind::Or => Ok(Box::new(move |state, _, a, b, location| {
            state.run_or(a, b, location)
        })),
        Kind::Implies => Ok(Box::new(move |state, _, a, b, location| {
            state.run_implies(a, b, location)
        })),
        Kind::BuildValue { boolean, integer } => {
            let data = BuildValueData { boolean, integer };
            Ok(plain(move |state, repr, a, b| {
                state.run_build_value(&data, repr, a, b)
            }))
        }
        Kind::Contains { boolean, integer } => {
            let data = ContainsData {
                item_boolean: boolean,
                item_integer: integer,
            };
            Ok(plain(move |state, repr, a, b| {
                state.run_contains(&data, repr, a, b)
            }))
        }
        Kind::RemoveOne { boolean, integer } => {
            let data = RemoveOneData {
                item_boolean: boolean,
                item_integer: integer,
            };
            Ok(plain(move |state, repr, a, b| {
                state.run_remove_one(&data, repr, a, b)
            }))
        }
        Kind::BuildRecord | Kind::BuildTuple | Kind::BuildUnion | Kind::BuildCollection => {
            constructor(operation, node()?.kind, location)
        }
        Kind::Present | Kind::OptionValue | Kind::OptionSome { .. } => {
            projection(operation, node()?, location)
        }
        Kind::Field { .. }
        | Kind::TupleProject
        | Kind::UnionIsMember { .. }
        | Kind::UnionPayload { .. } => projection(operation, node()?, location),
        Kind::Coerce
        | Kind::ConvertCollection
        | Kind::ConvertDecimal
        | Kind::ConvertText
        | Kind::ConvertScalar { .. } => conversion(operation, node()?, location),
        Kind::Equality {
            left_boolean,
            left_integer,
            right_boolean,
            right_integer,
        } => {
            let NodeKind::Equality(_, checked, _, _) = node()?.kind else {
                return Err(unavailable("equality", location));
            };
            let data = EqualityOperationData {
                checked,
                left_boolean,
                left_integer,
                right_boolean,
                right_integer,
            };
            Ok(Box::new(move |state, repr, a, b, location| {
                state.run_equality(&data, repr, a, b, location)
            }))
        }
        Kind::Reaches => {
            let NodeKind::Reaches { edge, .. } = node()?.kind else {
                return Err(unavailable("reaches", location));
            };
            let data = ReachesData { edge };
            Ok(plain(move |state, _, a, b| state.run_reaches(&data, a, b)))
        }
        Kind::Flatten => {
            let node = node()?;
            if !matches!(node.kind, NodeKind::Flatten(_)) {
                return Err(unavailable("flatten", location));
            }
            let data = FlattenData {
                result_type: node.value_type,
            };
            Ok(plain(move |state, _, a, _| state.run_flatten(&data, a)))
        }
        Kind::Divide
        | Kind::ExactDivide
        | Kind::Order
        | Kind::Rational
        | Kind::RationalNegate
        | Kind::Decimal
        | Kind::DecimalNegate => numeric(operation, node()?.kind, location),
        Kind::SequencePush {
            boolean,
            integer,
            ref source,
        } => {
            let source = source.clone().read();
            Ok(Box::new(move |state, repr, a, b, _location| {
                let data = SequencePushData {
                    source: &source,
                    boolean,
                    integer,
                };
                state.run_sequence_push(&data, repr, a, b)
            }))
        }
        Kind::SequenceFinish => {
            let site = node()?;
            match (site.kind, site.value_type) {
                (NodeKind::Seq { .. }, ValueType::Collection(target)) => {
                    Ok(Box::new(move |state, _, a, _, location| {
                        state.run_sequence_finish(target, a, location)
                    }))
                }
                _ => Err(unavailable("seq result type", location)),
            }
        }
        Kind::PopulationObjects | Kind::NamedAllInstances => {
            population(operation, node()?, location)
        }
        Kind::IterationStart { .. }
        | Kind::IterationAbsorb { .. }
        | Kind::IterationFinish { .. } => iteration(operation, node()?, location),
        Kind::IterationNext {
            boolean,
            integer,
            ref source,
            binder,
            query_binder,
        } => {
            let data = IterationNextData {
                element_boolean: boolean,
                element_integer: integer,
                source: source.clone().read(),
                binder,
                query_binder,
            };
            Ok(plain(move |state, _, a, _| {
                state.run_iteration_next(&data, a)
            }))
        }
        Kind::IterationAccumulator { boolean, integer } => {
            let data = IterationAccumulatorData { boolean, integer };
            Ok(plain(move |state, _, a, _| {
                state.run_iteration_accumulator(&data, a)
            }))
        }
        _ => Err(ProjectionError::Reference("checked operation descriptor")),
    }
}

fn population<'g, Child: 'g>(
    operation: &Kind,
    site: Site<'g, Child>,
    location: &ExpressionLocation,
) -> Result<Bound<'g>, ProjectionError> {
    match (operation, site.kind) {
        (Kind::PopulationObjects, NodeKind::PopulationObjects { population }) => {
            let data = PopulationObjectsData {
                population: population.clone(),
                value_type: site.value_type,
            };
            Ok(plain(move |state, _, _, _| {
                state.run_population_objects(&data)
            }))
        }
        (Kind::NamedAllInstances, NodeKind::AllInstances { .. }) => {
            let (
                Some(NodeKind::NamedPopulation {
                    population,
                    members,
                }),
                ValueType::Collection(collection),
            ) = (site.population, site.value_type)
            else {
                return Err(unavailable("named allinstances population", location));
            };
            let ValueType::Reference(target) = collection.element() else {
                return Err(unavailable("named allinstances element", location));
            };
            let data = NamedAllInstancesData {
                population: population.clone(),
                members,
                kind: collection.kind(),
                target,
                bound: collection.bound(),
            };
            Ok(plain(move |state, _, _, _| {
                state.run_named_all_instances(&data)
            }))
        }
        _ => Err(unavailable("population", location)),
    }
}

fn iteration<'g, Child: 'g>(
    operation: &Kind,
    site: Site<'g, Child>,
    location: &ExpressionLocation,
) -> Result<Bound<'g>, ProjectionError> {
    let shape = match site.kind {
        NodeKind::Query { visit, .. } => Shape::Query(*visit),
        NodeKind::Fold { .. } => Shape::Fold,
        _ => return Err(unavailable("collection iteration", location)),
    };
    let value_type = site.value_type;
    match *operation {
        Kind::IterationStart {
            ref source,
            reduce,
            has_identity,
            boolean,
            integer,
            ..
        } => {
            let data = IterationStartData {
                shape,
                value_type,
                source: source.clone().map(ExpressionLocationWire::read),
                reduce,
                has_identity,
                identity_boolean: boolean,
                identity_integer: integer,
            };
            Ok(plain(move |state, repr, a, b| {
                state.run_iteration_start(&data, repr, a, b)
            }))
        }
        Kind::IterationAbsorb {
            ref summand,
            boolean,
            integer,
        } => {
            let data = IterationAbsorbData {
                shape,
                value_type,
                summand: summand.clone().map(|site| site.read()),
                result_boolean: boolean,
                result_integer: integer,
            };
            Ok(Box::new(move |state, repr, a, b, location| {
                state.run_iteration_absorb(&data, repr, a, b, location)
            }))
        }
        Kind::IterationFinish { boolean, integer } => {
            let data = IterationFinishData {
                shape,
                value_type,
                result_boolean: boolean,
                result_integer: integer,
            };
            Ok(Box::new(move |state, _, a, _, location| {
                state.run_iteration_finish(&data, a, location)
            }))
        }
        _ => Err(unavailable("collection iteration", location)),
    }
}

fn numeric<'g, Child: 'g>(
    operation: &Kind,
    node: &'g NodeKind<Child>,
    location: &ExpressionLocation,
) -> Result<Bound<'g>, ProjectionError> {
    match (operation, node) {
        (
            Kind::Rational,
            NodeKind::Rational {
                operator, domain, ..
            },
        ) => Ok(match operator {
            ArithmeticOperator::Add => {
                plain(move |state, _, a, b| state.run_rational_add(domain, a, b))
            }
            ArithmeticOperator::Subtract => {
                plain(move |state, _, a, b| state.run_rational_subtract(domain, a, b))
            }
            ArithmeticOperator::Multiply => {
                plain(move |state, _, a, b| state.run_rational_multiply(domain, a, b))
            }
            ArithmeticOperator::Divide => {
                plain(move |state, _, a, b| state.run_rational_divide(domain, a, b))
            }
        }),
        (Kind::RationalNegate, NodeKind::RationalNegate(_, domain)) => {
            Ok(plain(move |state, _, a, _| {
                state.run_rational_negate(domain, a)
            }))
        }
        (
            Kind::Decimal,
            NodeKind::Decimal {
                operator, target, ..
            },
        ) => Ok(match operator {
            ArithmeticOperator::Add => Box::new(move |state, _, a, b, location| {
                state.run_decimal_add(target, location, a, b)
            }),
            ArithmeticOperator::Subtract => Box::new(move |state, _, a, b, location| {
                state.run_decimal_subtract(target, location, a, b)
            }),
            ArithmeticOperator::Multiply => Box::new(move |state, _, a, b, location| {
                state.run_decimal_multiply(target, location, a, b)
            }),
            ArithmeticOperator::Divide => Box::new(move |state, _, a, b, location| {
                state.run_decimal_divide(target, location, a, b)
            }),
        }),
        (Kind::DecimalNegate, NodeKind::DecimalNegate(_, target)) => {
            Ok(Box::new(move |state, _, a, _, location| {
                state.run_decimal_negate(target, location, a)
            }))
        }
        (Kind::ExactDivide, NodeKind::Divide { domain, .. }) => {
            Ok(plain(move |state, repr, a, b| {
                state.run_exact_divide(domain, repr, a, b)
            }))
        }
        (
            Kind::Divide,
            NodeKind::IntegerDivision {
                operator,
                selection: Some(selection),
                ..
            },
        ) => {
            let data = DivideOperationData {
                selection: Some(*selection),
            };
            match operator {
                IntegerDivisionOperator::Div => Ok(plain(move |state, repr, a, b| {
                    state.run_divide_quotient(&data, repr, a, b)
                })),
                IntegerDivisionOperator::Rem => Ok(plain(move |state, repr, a, b| {
                    state.run_divide_remainder(&data, repr, a, b)
                })),
                IntegerDivisionOperator::Mod => {
                    Err(unavailable("integer division profile", location))
                }
            }
        }
        (Kind::Order, NodeKind::Order(operator, kind, _, _)) => {
            let (operator, kind) = (*operator, *kind);
            let text = match operator {
                OrderingOperator::Less => ComparisonOperator::Less,
                OrderingOperator::LessOrEqual => ComparisonOperator::LessOrEqual,
                OrderingOperator::Greater => ComparisonOperator::Greater,
                OrderingOperator::GreaterOrEqual => ComparisonOperator::GreaterOrEqual,
            };
            Ok(Box::new(move |state, repr, a, b, location| {
                state.run_order(operator, text, kind, repr, a, b, location)
            }))
        }
        _ => Err(unavailable("numeric operation authority", location)),
    }
}

fn constructor<'g, Child: 'g>(
    operation: &Kind,
    node: &'g NodeKind<Child>,
    location: &ExpressionLocation,
) -> Result<Bound<'g>, ProjectionError> {
    match (operation, node) {
        (Kind::BuildRecord, NodeKind::Record { declaration, slots }) => {
            let data = BuildRecordData {
                declaration: declaration.clone(),
                slots: slots
                    .iter()
                    .map(|slot| match slot {
                        RecordSlot::Absent => RecordSlot::Absent,
                        RecordSlot::Null => RecordSlot::Null,
                        RecordSlot::Present(_) => RecordSlot::Present(()),
                    })
                    .collect(),
            };
            Ok(plain(move |state, _, a, _| {
                state.run_build_record(&data, a)
            }))
        }
        (Kind::BuildTuple, NodeKind::Tuple { declaration, .. }) => {
            let data = BuildTupleData {
                declaration: declaration.clone(),
            };
            Ok(plain(move |state, _, a, _| state.run_build_tuple(&data, a)))
        }
        (
            Kind::BuildUnion,
            NodeKind::UnionValue {
                declaration,
                member,
                ..
            },
        ) => {
            let data = BuildUnionData {
                declaration: declaration.clone(),
                member: *member,
            };
            Ok(plain(move |state, _, a, _| state.run_build_union(&data, a)))
        }
        (
            Kind::BuildCollection,
            NodeKind::Collection {
                collection_type, ..
            },
        ) => {
            let data = BuildCollectionData { collection_type };
            Ok(plain(move |state, _, a, _| {
                state.run_build_collection(&data, a)
            }))
        }
        _ => Err(unavailable("composite construction", location)),
    }
}

fn projection<'g, Child: 'g>(
    operation: &Kind,
    node: Site<'g, Child>,
    location: &ExpressionLocation,
) -> Result<Bound<'g>, ProjectionError> {
    match (operation, node.kind) {
        (Kind::Present, NodeKind::Present(_)) => {
            Ok(plain(move |state, _, a, _| state.run_present(a)))
        }
        (Kind::OptionValue, NodeKind::Value(_)) => {
            Ok(plain(move |state, _, a, _| state.run_option_value(a)))
        }
        (Kind::OptionSome { boolean, integer }, NodeKind::OptionSome(_)) => {
            let data = OptionSomeData {
                value_type: node.value_type,
                boolean: *boolean,
                integer: *integer,
            };
            Ok(plain(move |state, _, a, _| state.run_option_some(&data, a)))
        }
        (
            Kind::Field { ref operand },
            NodeKind::Field {
                field, optional, ..
            },
        ) => {
            let data = FieldData {
                field: field.clone(),
                operand: operand.clone().read(),
                optional: *optional,
                value_type: node.value_type,
            };
            Ok(Box::new(move |state, _, a, _, location| {
                state.run_field(&data, a, location)
            }))
        }
        (
            Kind::TupleProject,
            NodeKind::TupleProject {
                declaration,
                position,
                ..
            },
        ) => {
            let data = TupleProjectData {
                declaration: declaration.clone(),
                position: *position,
            };
            Ok(plain(move |state, _, a, _| {
                state.run_tuple_project(&data, a)
            }))
        }
        (
            Kind::UnionIsMember { member },
            NodeKind::Case {
                declaration, arms, ..
            },
        ) if arms.iter().any(|arm| arm.member == *member) => {
            let data = UnionMemberData {
                declaration,
                member: *member,
            };
            Ok(plain(move |state, _, a, _| {
                state.run_union_is_member(&data, a)
            }))
        }
        (
            Kind::UnionPayload {
                member,
                position,
                boolean,
                integer,
            },
            NodeKind::Case {
                declaration, arms, ..
            },
        ) if arms
            .iter()
            .any(|arm| arm.member == *member && *position < arm.binders.len()) =>
        {
            let data = UnionPayloadData {
                declaration,
                member: *member,
                position: *position,
                boolean: *boolean,
                integer: *integer,
            };
            Ok(plain(move |state, _, a, _| {
                state.run_union_payload(&data, a)
            }))
        }
        _ => Err(unavailable("composite projection", location)),
    }
}

fn conversion<'g, Child: 'g>(
    operation: &Kind,
    node: Site<'g, Child>,
    location: &ExpressionLocation,
) -> Result<Bound<'g>, ProjectionError> {
    match (operation, node.kind) {
        (Kind::Coerce, NodeKind::Coerce(_, target)) => {
            let data = CoerceData { target };
            Ok(plain(move |state, repr, a, _| {
                state.run_coerce(&data, repr, a)
            }))
        }
        (Kind::ConvertCollection, NodeKind::ConvertCollection { target, .. }) => {
            let data = ConvertCollectionData { target };
            Ok(plain(move |state, _, a, _| {
                state.run_convert_collection(&data, a)
            }))
        }
        (Kind::ConvertDecimal, NodeKind::ConvertDecimal(_, target)) => {
            let data = ConvertDecimalData { target };
            Ok(Box::new(move |state, _, a, _, location| {
                state.run_convert_decimal(&data, location, a)
            }))
        }
        (Kind::ConvertText, NodeKind::ConvertText(target, _)) => {
            let source_type = node
                .conversion_source_type
                .ok_or_else(|| unavailable("text conversion input", location))?;
            let operation = filament_checked::node::text_conversion_operation(source_type, target)
                .map_err(|_| unavailable("text conversion catalog identity", location))?;
            let data = ConvertTextData { target, operation };
            Ok(Box::new(move |state, repr, a, _, location| {
                state.run_convert_text(&data, location, repr, a)
            }))
        }
        (
            Kind::ConvertScalar {
                boolean,
                integer,
                integer_result,
            },
            NodeKind::ConvertScalar(operand, _),
        ) => {
            let data = ConvertScalarData {
                operand,
                source_type: node
                    .scalar_source_type
                    .ok_or_else(|| unavailable("scalar conversion input", location))?,
                target_type: node.value_type,
                source_boolean: *boolean,
                source_integer: *integer,
                integer_result: *integer_result,
            };
            Ok(plain(move |state, repr, a, _| {
                state.run_convert_scalar(&data, repr, a)
            }))
        }
        _ => Err(unavailable("checked conversion", location)),
    }
}

fn checked_site<'g>(
    graph: &'g SourceCheckedGraph,
    location: &ExpressionLocation,
    limits: &WireLimits<'_>,
) -> Result<CheckedNode<'g>, ProjectionError> {
    let missing = || unavailable("checked descriptor authority", location);
    let mut node = match &location.origin {
        ExpressionOwner::Body { index, .. } => graph
            .checked()
            .functions()
            .function_state(*index)
            .map(|function| function.body()),
        ExpressionOwner::StateClause { clause, .. } => graph
            .checked()
            .state_clause(clause)
            .map(|clause| clause.body().root()),
        _ => None,
    }
    .ok_or_else(missing)?;
    for component in location.path() {
        limits.bounds.poll()?;
        node = node
            .children_iter()
            .find(|child| child.location().last_index() == Some(component))
            .ok_or_else(missing)?;
    }
    if node.location() == location {
        Ok(node)
    } else {
        Err(missing())
    }
}

fn unavailable(construct: &'static str, location: &ExpressionLocation) -> ProjectionError {
    ProjectionError::Unsupported {
        construct,
        location: Box::new(location.clone()),
    }
}
