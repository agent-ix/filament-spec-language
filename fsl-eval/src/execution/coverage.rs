// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-560: check a function body's checked constructs against backend coverage.

use std::collections::BTreeSet;

use filament_checked::node::{
    Arithmetic, Connective, IntegerDivisionOperator, NodeKind, OrderedKind, Visit,
};
use filament_checked::CheckedGraph;
use filament_checked::CheckedNode;
use filament_eval::{UntranslatableConstruct, UntranslatableLocation};
use filament_exact::ArithmeticOperator;
use filament_exact::{OrderingOperator, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeShape, EqualityOperator};
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use fsl_package_base::CheckedPackage;
use ix_trace_rs::implements;

use super::{
    BackendCoverage, CoverageOperation, CoverageOperator, CoverageValueType, EntryKind,
    EntrySelection, PrepareFailure,
};
use filament_exact::{Bounds, Stop, StorageBudget};

/// The first checked construct outside a coverage set and its source location.
#[derive(Debug)]
pub struct OutsideCoverage {
    /// FR-294's typed unsupported cause.
    pub construct: UntranslatableConstruct,
    /// Source location of the first uncovered construct.
    pub location: CoverageLocation,
}

/// A coverage failure's location, including parameter declarations that are
/// not expression nodes.
#[derive(Clone, Debug)]
pub enum CoverageLocation {
    /// A checked expression node.
    Expression(ExpressionLocation),
    /// A function parameter, identified by its function body owner and slot.
    /// The existing expression-only unsupported-result API can expose only
    /// the body root until it carries this parameter location directly.
    FunctionParameter {
        /// The owning function body root.
        body: ExpressionLocation,
        /// The declared function name.
        function: String,
        /// The zero-based parameter slot.
        slot: usize,
    },
}

impl CoverageLocation {
    /// Wrap an ordinary expression node location.
    #[must_use]
    pub fn expression(location: ExpressionLocation) -> Self {
        Self::Expression(location)
    }

    /// The expression-only compatibility location used by existing
    /// unsupported-cause APIs. A parameter result currently maps to its body
    /// root; callers needing the parameter slot must retain this enum.
    #[implements("FR-560-AC-8")]
    #[must_use]
    pub fn expression_location(&self) -> ExpressionLocation {
        match self {
            Self::Expression(location) => location.clone(),
            Self::FunctionParameter { body, .. } => body.clone(),
        }
    }

    /// Project the checked location into the prepared backend refusal.
    ///
    /// # Errors
    /// A parameter owner or slot that disagrees with the checked function is
    /// an internal preparation fault.
    #[implements("FR-560-AC-8")]
    pub fn into_untranslatable_location(
        self,
        graph: &CheckedGraph,
    ) -> Result<UntranslatableLocation, PrepareFailure> {
        match self {
            Self::Expression(location) => Ok(UntranslatableLocation::Expression(location)),
            Self::FunctionParameter {
                body,
                function,
                slot,
            } => {
                let invalid_owner = || {
                    PrepareFailure::Fault(InternalFault::new(
                        "execution-coverage",
                        "function-parameter-location-matches-checked-function",
                    ))
                };
                let functions = graph.functions();
                let callable = functions.callable(&function).ok_or_else(invalid_owner)?;
                let state = functions
                    .function_by_identity(callable.identity())
                    .ok_or_else(invalid_owner)?;
                if state.body().location() != &body || callable.parameters().get(slot).is_none() {
                    return Err(invalid_owner());
                }
                Ok(UntranslatableLocation::FunctionParameter {
                    function: callable.identity().clone(),
                    slot,
                })
            }
        }
    }
}

/// Find the first function parameter, form, type or operator outside coverage.
///
/// Traversal is pre-order with an explicit stack so a deep checked body does
/// not consume native call stack. Parameters precede the body as FR-294
/// requires.
///
/// # Errors
/// Returns an internal fault if the package does not hold the function, or a
/// checked operation has lost its semantic key; the stop of a declaration
/// read or type copy under `bounds` and `storage`.
pub fn first_outside(
    package: &CheckedPackage,
    entry: &str,
    coverage: &BackendCoverage,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<OutsideCoverage>, PrepareFailure> {
    let graph = package.checked();
    let (parameters, body) = function_entry(graph, entry).map_err(PrepareFailure::Fault)?;
    first_outside_body(graph, parameters, body, coverage, bounds, storage)
}

/// Find the first uncovered construct in a checked body when the backend
/// already holds its checked graph, callable parameter list and body node.
///
/// # Errors
/// Returns an internal fault if a checked operation has lost its semantic key,
/// or the stop of a declaration read or type copy.
#[implements("FR-560-AC-3")]
fn first_outside_body(
    graph: &CheckedGraph,
    parameters: &[(String, ValueType)],
    body: CheckedNode<'_>,
    coverage: &BackendCoverage,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<OutsideCoverage>, PrepareFailure> {
    first_outside_body_with_calls(
        graph,
        parameters,
        body,
        coverage,
        bounds,
        storage,
        |_, _| {},
    )
}

/// Visit the calls preceding the first local coverage failure in clause-node
/// order. A backend must resolve these targets before reporting that failure.
///
/// # Errors
/// Returns an internal fault if a checked operation has lost its semantic key,
/// or the stop of a declaration read or type copy.
#[implements("FR-560-AC-3", "FR-560-AC-8")]
pub fn first_outside_body_with_calls<'a>(
    graph: &CheckedGraph,
    parameters: &[(String, ValueType)],
    body: CheckedNode<'a>,
    coverage: &BackendCoverage,
    bounds: &Bounds,
    storage: &StorageBudget,
    mut visit_call: impl FnMut(usize, CheckedNode<'a>),
) -> Result<Option<OutsideCoverage>, PrepareFailure> {
    for (slot, (_, value_type)) in parameters.iter().enumerate() {
        bounds.poll()?;
        if let Some(value_type) =
            first_unlisted_type(graph, &coverage.value_types, value_type, bounds, storage)?
        {
            let function = match &body.location().origin {
                ExpressionOwner::Body { function, .. } => function.clone(),
                _ => {
                    return Err(PrepareFailure::Fault(InternalFault::new(
                        "execution-coverage",
                        "function-parameter-location-has-body-owner",
                    )));
                }
            };
            return Ok(Some(OutsideCoverage {
                construct: UntranslatableConstruct::ValueType(Box::new(value_type)),
                location: CoverageLocation::FunctionParameter {
                    body: body.location().clone(),
                    function,
                    slot,
                },
            }));
        }
    }
    let mut pending = vec![body];
    while let Some(node) = pending.pop() {
        bounds.poll()?;
        if let Some(construct) = outside_node(graph, node, coverage, bounds, storage)? {
            return Ok(Some(OutsideCoverage {
                construct,
                location: CoverageLocation::Expression(node.location().clone()),
            }));
        }
        if let NodeKind::Call { function, .. } = node.kind() {
            visit_call(*function, node);
        }
        for child in node.children_iter().rev() {
            bounds.poll()?;
            pending.push(child);
        }
    }
    Ok(None)
}

/// Whether every construct of the selected entry, and of every function it
/// calls directly or transitively, lies in coverage. A call to a function
/// outside coverage is itself outside it (FR-560).
///
/// # Errors
/// Returns an internal fault if the package does not hold the selected entry,
/// or a checked function or operation has lost its retained state; the stop
/// of a declaration read or type copy under `bounds` and `storage`.
pub fn entry_within_coverage(
    package: &CheckedPackage,
    entry: &EntrySelection,
    coverage: &BackendCoverage,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, PrepareFailure> {
    let graph = package.checked();
    let Some(name) = entry.name() else {
        return Ok(false);
    };
    let name = name.render_double_colon();
    let (parameters, body): (&[(String, ValueType)], _) = match entry.kind() {
        EntryKind::Function => function_entry(graph, &name).map_err(PrepareFailure::Fault)?,
        // A clause binds its inputs itself; only its body is translated.
        EntryKind::Clause => {
            let clause = graph.state_clause(&name).ok_or_else(|| {
                PrepareFailure::Fault(InternalFault::new(
                    "execution-coverage",
                    "selected-clause-exists-in-checked-package",
                ))
            })?;
            (&[], clause.body().root())
        }
        EntryKind::Expression => return Ok(false),
    };
    if first_outside_body(graph, parameters, body, coverage, bounds, storage)?.is_some() {
        return Ok(false);
    }
    // An explicit stack and a visited set: recursion and deep call chains
    // terminate without consuming native call stack.
    let mut visited = BTreeSet::new();
    let mut pending = vec![body];
    while let Some(node) = pending.pop() {
        bounds.poll()?;
        if let NodeKind::Call {
            function: callee, ..
        } = node.kind()
        {
            if visited.insert(*callee) {
                let (Some(function), Some(identity)) = (
                    graph.functions().function_state(*callee),
                    graph.functions().function_identity_at(*callee),
                ) else {
                    return Err(PrepareFailure::Fault(InternalFault::new(
                        "execution-coverage",
                        "called-function-state-is-retained",
                    )));
                };
                let Some(callable) = graph.functions().callable_by_identity(identity) else {
                    return Ok(false);
                };
                if first_outside_body(
                    graph,
                    callable.parameters(),
                    function.body(),
                    coverage,
                    bounds,
                    storage,
                )?
                .is_some()
                {
                    return Ok(false);
                }
                pending.push(function.body());
            }
        }
        for child in node.children_iter() {
            bounds.poll()?;
            pending.push(child);
        }
    }
    Ok(true)
}

/// A callable entry's parameters and body.
type EntryBody<'g> = (&'g [(String, ValueType)], CheckedNode<'g>);

/// The parameters and body of the function callable as `entry`.
fn function_entry<'g>(
    graph: &'g CheckedGraph,
    entry: &str,
) -> Result<EntryBody<'g>, InternalFault> {
    let callable = graph.functions().callable(entry).ok_or_else(|| {
        InternalFault::new(
            "execution-coverage",
            "selected-function-exists-in-checked-package",
        )
    })?;
    let function = graph
        .functions()
        .function_by_identity(&callable.identity().clone())
        .ok_or_else(|| {
            InternalFault::new("execution-coverage", "callable-function-state-is-retained")
        })?;
    Ok((callable.parameters(), function.body()))
}

impl BackendCoverage {
    /// Whether the checked type is in the declared type set, its composite
    /// declarations read under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a declaration read.
    pub fn lists_type(
        &self,
        graph: &CheckedGraph,
        value_type: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        lists_type_inner(graph, &self.value_types, value_type, bounds, storage)
    }

    /// Whether this typed operation is listed.
    #[must_use]
    pub fn lists_operation(&self, operation: &CoverageOperation) -> bool {
        self.operations.contains(operation)
    }
}

/// Whether `value_type` and every type it reaches through collection
/// elements and composite members is listed. The answer is a conjunction
/// over the reachable types, so they are checked from a pending list in any
/// order; each composite declaration is expanded once.
fn lists_type_inner(
    graph: &CheckedGraph,
    coverage: &std::collections::BTreeSet<CoverageValueType>,
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    Ok(first_unlisted_type(graph, coverage, value_type, bounds, storage)?.is_none())
}

/// Return the first unlisted type reached through a collection or composite.
/// Composite members are visited in declaration and position order so a
/// diagnostic can retain the first offending member type.
fn first_unlisted_type(
    graph: &CheckedGraph,
    coverage: &std::collections::BTreeSet<CoverageValueType>,
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<ValueType>, Stop> {
    let mut visited = std::collections::BTreeSet::<filament_exact::NodeKey>::new();
    let mut pending = vec![value_type];
    while let Some(value_type) = pending.pop() {
        bounds.poll()?;
        if !coverage.contains(&coverage_type(graph, &value_type, bounds, storage)?) {
            return Ok(Some(value_type.checked_copy(bounds, storage)?));
        }
        match &value_type {
            ValueType::Collection(collection) => pending.push(collection.element()),
            ValueType::Option(payload) => pending.push(payload),
            ValueType::Composite(key) => {
                if !visited.insert(key.clone()) {
                    continue;
                }
                let Some(declaration) = graph.scope().types().composite(key, bounds, storage)?
                else {
                    return Ok(Some(value_type.checked_copy(bounds, storage)?));
                };
                match declaration.shape() {
                    CompositeShape::Record(fields) => {
                        for field in fields.iter().rev() {
                            bounds.poll()?;
                            pending.push(field.value_type());
                        }
                    }
                    CompositeShape::Tuple(elements) => {
                        for element in elements.iter().rev() {
                            pending.push(element);
                        }
                    }
                    CompositeShape::Union(members) => {
                        for member in members.iter().rev() {
                            for position in member.positions().iter().rev() {
                                bounds.poll()?;
                                pending.push(position);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Ok(None)
}

fn coverage_type(
    graph: &CheckedGraph,
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CoverageValueType, Stop> {
    Ok(match value_type {
        ValueType::Boolean => CoverageValueType::Boolean,
        ValueType::Integer | ValueType::Int(_) => CoverageValueType::Integer,
        ValueType::Rational(_) => CoverageValueType::Rational,
        ValueType::Decimal(_) => CoverageValueType::Decimal,
        ValueType::Text(_) => CoverageValueType::Text,
        ValueType::Composite(key) => match graph.scope().types().composite(key, bounds, storage)? {
            Some(declaration) => match declaration.shape() {
                CompositeShape::Record(_) => CoverageValueType::Record,
                CompositeShape::Tuple(_) => CoverageValueType::Tuple,
                CompositeShape::Union(_) => CoverageValueType::Union,
            },
            None => CoverageValueType::Composite,
        },
        ValueType::Collection(_) => CoverageValueType::Collection,
        ValueType::Reference(_) => CoverageValueType::Reference,
        ValueType::Timestamp => CoverageValueType::Timestamp,
        ValueType::Float(_) => CoverageValueType::Other("Float".to_owned()),
        ValueType::Quantity(_) => CoverageValueType::Other("Quantity".to_owned()),
        ValueType::CarriedQuantity(_) => CoverageValueType::Other("CarriedQuantity".to_owned()),
        ValueType::String => CoverageValueType::Other("String".to_owned()),
        ValueType::Bytes => CoverageValueType::Other("Bytes".to_owned()),
        ValueType::JsonObject => CoverageValueType::Other("JsonObject".to_owned()),
        ValueType::ClockReference => CoverageValueType::Other("ClockReference".to_owned()),
        ValueType::Uuid => CoverageValueType::Other("Uuid".to_owned()),
        ValueType::Enum(_) => CoverageValueType::Other("Enum".to_owned()),
        ValueType::Option(_) => CoverageValueType::Other("Option".to_owned()),
        ValueType::Map(_) => CoverageValueType::Other("Map".to_owned()),
        ValueType::BoundedQuantity(_) => CoverageValueType::Other("BoundedQuantity".to_owned()),
        ValueType::Population(_) => CoverageValueType::Other("Population".to_owned()),
    })
}

fn covered_named_population(node: CheckedNode<'_>) -> bool {
    matches!(node.kind(), NodeKind::NamedPopulation { members, .. } if members.len() == 1)
}

#[implements("FR-560-AC-3", "FR-560-AC-5")]
fn outside_node(
    graph: &CheckedGraph,
    node: CheckedNode<'_>,
    coverage: &BackendCoverage,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<UntranslatableConstruct>, PrepareFailure> {
    if let Some(form) = form_name(graph, node, bounds, storage)? {
        if !coverage.contains_form(&form) {
            return Ok(Some(UntranslatableConstruct::ExpressionForm(form)));
        }
    }
    // A singleton `NamedPopulation` is a checked query operand, not a runtime
    // value carried by the backend. Its parent `AllInstances` consumes the
    // name and the declaration's single member type directly. Backends that
    // publish the population form without supporting union member types must
    // not claim coverage for multi-member populations.
    if !covered_named_population(node) {
        if let Some(value_type) = first_unlisted_type(
            graph,
            &coverage.value_types,
            node.value_type(),
            bounds,
            storage,
        )? {
            return Ok(Some(UntranslatableConstruct::ValueType(Box::new(
                value_type,
            ))));
        }
    }
    for child in node.children_iter() {
        bounds.poll()?;
        if !covered_named_population(child) {
            if let Some(value_type) = first_unlisted_type(
                graph,
                &coverage.value_types,
                child.value_type(),
                bounds,
                storage,
            )? {
                return Ok(Some(UntranslatableConstruct::ValueType(Box::new(
                    value_type,
                ))));
            }
        }
    }
    let Some(operation) = operation_of(graph, node, bounds, storage)? else {
        return Ok(None);
    };
    if coverage.lists_operation(&operation) {
        Ok(None)
    } else {
        graph
            .node_key(node)
            .cloned()
            .map(UntranslatableConstruct::Operation)
            .map(Some)
            .ok_or_else(|| {
                PrepareFailure::Fault(InternalFault::new(
                    "execution-coverage",
                    "checked-operation-has-node-key",
                ))
            })
    }
}

fn form_name(
    graph: &CheckedGraph,
    node: CheckedNode<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<String>, Stop> {
    let name = match node.kind() {
        NodeKind::Local(0)
            if matches!(&node.location().origin, ExpressionOwner::StateClause { .. }) =>
        {
            "self"
        }
        NodeKind::Local(_) => "name",
        NodeKind::Literal(_) => "literal",
        NodeKind::Let { .. } => "let",
        NodeKind::If { .. } => "if",
        NodeKind::Coerce(..)
        | NodeKind::Arithmetic(..)
        | NodeKind::IntegerDivision { .. }
        | NodeKind::Negate(_)
        | NodeKind::Divide { .. }
        | NodeKind::Rational { .. }
        | NodeKind::RationalNegate(..)
        | NodeKind::Decimal { .. }
        | NodeKind::DecimalNegate(..)
        | NodeKind::ConvertDecimal(..)
        | NodeKind::ConvertScalar(..)
        | NodeKind::ConvertText(..)
        | NodeKind::Index { .. }
        | NodeKind::DropFirst(_)
        | NodeKind::RemoveOne(..)
        | NodeKind::Flatten(_)
        | NodeKind::ConvertCollection { .. }
        | NodeKind::Size(_)
        | NodeKind::Contains(..)
        | NodeKind::Order(..)
        | NodeKind::Equality(..)
        | NodeKind::Connective(..)
        | NodeKind::Not(_) => "operator",
        NodeKind::Call { .. } => "call",
        NodeKind::Record { .. } | NodeKind::Tuple { .. } => "record",
        NodeKind::Collection { .. } => "collection",
        NodeKind::Map { .. } => "map",
        NodeKind::Fold { .. } => "collection",
        NodeKind::PopulationObjects { .. } => "population",
        NodeKind::NamedPopulation { .. } => "population",
        NodeKind::Query { visit, .. } => match visit {
            Visit::Forall => "forall",
            Visit::Exists => "exists",
            _ => "collection",
        },
        NodeKind::Present(_) | NodeKind::PlacePresence { .. } | NodeKind::SlotPresence { .. } => {
            "present"
        }
        NodeKind::Attribute { .. } | NodeKind::Navigate { .. } => "deref",
        NodeKind::Field { .. } => {
            let record = match node.children().first() {
                Some(operand) => matches!(
                    coverage_type(graph, operand.value_type(), bounds, storage)?,
                    CoverageValueType::Record
                ),
                None => false,
            };
            if record {
                "record"
            } else {
                "field"
            }
        }
        NodeKind::Reaches { .. } | NodeKind::ReachesEnd { .. } => "reaches",
        NodeKind::Case { .. } => "case",
        NodeKind::UnionValue { .. } => "union",
        NodeKind::Seq { .. } => "seq",
        other => return Ok(Some(variant_name(other))),
    };
    Ok(Some(name.to_owned()))
}

/// Name a future checked form conservatively so it cannot pass a coverage
/// set that has not listed it.
fn variant_name<C: std::fmt::Debug>(kind: &NodeKind<C>) -> String {
    format!("{kind:?}")
        .chars()
        .take_while(|character| character.is_ascii_alphanumeric())
        .collect::<String>()
        .to_ascii_lowercase()
}

fn operation_of(
    graph: &CheckedGraph,
    node: CheckedNode<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<CoverageOperation>, Stop> {
    let coverage_type = |value_type: &ValueType| coverage_type(graph, value_type, bounds, storage);
    if let NodeKind::Query { visit, source, .. } = node.kind() {
        let source = node.at(*source);
        return Ok(Some(CoverageOperation {
            operator: CoverageOperator::Other(format!("query-{visit:?}").to_ascii_lowercase()),
            operand_types: vec![
                if matches!(source.kind(), NodeKind::NamedPopulation { .. }) {
                    CoverageValueType::Collection
                } else {
                    coverage_type(source.value_type())?
                },
            ],
            result_type: coverage_type(node.value_type())?,
        }));
    }
    if let NodeKind::Fold { source, .. } = node.kind() {
        let source = node.at(*source);
        return Ok(Some(CoverageOperation {
            operator: CoverageOperator::Other("fold".to_owned()),
            operand_types: vec![coverage_type(source.value_type())?],
            result_type: coverage_type(node.value_type())?,
        }));
    }
    if matches!(node.kind(), NodeKind::AllInstances { .. }) {
        return Ok(Some(CoverageOperation {
            operator: CoverageOperator::Other("all-instances".to_owned()),
            operand_types: Vec::new(),
            result_type: coverage_type(node.value_type())?,
        }));
    }
    if matches!(node.kind(), NodeKind::NamedPopulation { .. }) {
        return Ok(None);
    }
    let record_field = match (node.kind(), node.children_iter().next()) {
        (NodeKind::Field { .. }, Some(child)) => {
            coverage_type(child.value_type())? == CoverageValueType::Record
        }
        _ => false,
    };
    let operator = match node.kind() {
        NodeKind::Arithmetic(Arithmetic::Add, ..) => CoverageOperator::Add,
        NodeKind::Arithmetic(Arithmetic::Subtract, ..) => CoverageOperator::Subtract,
        NodeKind::Arithmetic(Arithmetic::Multiply, ..) => CoverageOperator::Multiply,
        NodeKind::Negate(_) => CoverageOperator::Negate,
        NodeKind::IntegerDivision { operator, .. } => match operator {
            IntegerDivisionOperator::Div => CoverageOperator::Divide,
            IntegerDivisionOperator::Rem => CoverageOperator::Remainder,
            IntegerDivisionOperator::Mod => CoverageOperator::Modulo,
        },
        NodeKind::Order(operator, OrderedKind::Integers, ..) => order_operator(operator),
        NodeKind::Equality(operator, ..) => match operator {
            EqualityOperator::Equal => CoverageOperator::Equal,
            EqualityOperator::NotEqual => CoverageOperator::NotEqual,
        },
        NodeKind::Connective(connective, ..) => match connective {
            Connective::And => CoverageOperator::And,
            Connective::Or => CoverageOperator::Or,
            Connective::Implies => CoverageOperator::Implies,
        },
        NodeKind::Not(_) => CoverageOperator::Not,
        NodeKind::Divide { .. } => CoverageOperator::ExactDivide,
        NodeKind::Order(operator, ..) => order_operator(operator),
        NodeKind::Coerce(..) => CoverageOperator::Other("coerce".to_owned()),
        NodeKind::Rational { operator, .. } | NodeKind::Decimal { operator, .. } => {
            match operator {
                ArithmeticOperator::Add => CoverageOperator::Add,
                ArithmeticOperator::Subtract => CoverageOperator::Subtract,
                ArithmeticOperator::Multiply => CoverageOperator::Multiply,
                ArithmeticOperator::Divide => CoverageOperator::Divide,
            }
        }
        NodeKind::RationalNegate(..) | NodeKind::DecimalNegate(..) => CoverageOperator::Negate,
        NodeKind::ConvertDecimal(..) => CoverageOperator::Other("convert-decimal".to_owned()),
        NodeKind::Value(_) => CoverageOperator::Other("value".to_owned()),
        NodeKind::OptionSome(_) => CoverageOperator::Other("optionsome".to_owned()),
        NodeKind::Field { .. } if record_field => {
            CoverageOperator::Other("record-field-read".to_owned())
        }
        NodeKind::Contains(..) => CoverageOperator::Other("contains".to_owned()),
        NodeKind::Index { .. } => CoverageOperator::Other("index".to_owned()),
        NodeKind::TupleProject { .. } => CoverageOperator::Other("tuple-project".to_owned()),
        NodeKind::StepIdentityProject { .. } => {
            CoverageOperator::Other("step-identity-project".to_owned())
        }
        NodeKind::DropFirst(_) => CoverageOperator::Other("drop-first".to_owned()),
        NodeKind::RemoveOne(..) => CoverageOperator::Other("remove-one".to_owned()),
        NodeKind::Flatten(_) => CoverageOperator::Other("flatten".to_owned()),
        NodeKind::ConvertCollection { .. } => {
            CoverageOperator::Other("convert-collection".to_owned())
        }
        NodeKind::PopulationObjects { .. } => {
            CoverageOperator::Other("population-objects".to_owned())
        }
        NodeKind::ConvertText(..) => CoverageOperator::Other("convert-text".to_owned()),
        NodeKind::Reaches { .. } => CoverageOperator::Other("reaches".to_owned()),
        // `ReachesEnd` is FR-365's relationship-extent traversal, distinct
        // from FR-107's covered field-edge `reaches`. Keep the user-visible
        // form name `reaches`, but report the unlisted operation rather than
        // claiming the relationship-end node is covered.
        NodeKind::ReachesEnd { .. } => {
            CoverageOperator::Other("reaches-relationship-end".to_owned())
        }
        // `ConvertScalar` is an internal equality-plan adapter. The parent
        // Equality node publishes and checks the user-visible operation.
        NodeKind::ConvertScalar(..) => return Ok(None),
        NodeKind::Local(_)
        | NodeKind::Literal(_)
        | NodeKind::Let { .. }
        | NodeKind::If { .. }
        | NodeKind::Call { .. }
        | NodeKind::ImportedCall { .. }
        | NodeKind::Dispatch { .. }
        | NodeKind::Record { .. }
        | NodeKind::Tuple { .. }
        | NodeKind::Collection { .. }
        | NodeKind::Map { .. }
        | NodeKind::Present(_)
        | NodeKind::PlacePresence { .. }
        | NodeKind::SlotPresence { .. }
        | NodeKind::Attribute { .. }
        | NodeKind::Navigate { .. }
        | NodeKind::Field { .. }
        | NodeKind::Case { .. }
        | NodeKind::UnionValue { .. }
        | NodeKind::Seq { .. } => return Ok(None),
        other => CoverageOperator::Other(variant_name(other)),
    };
    let operand_types = node
        .children_iter()
        .map(|child| coverage_type(child.value_type()))
        .collect::<Result<_, _>>()?;
    Ok(Some(CoverageOperation {
        operator,
        operand_types,
        result_type: coverage_type(node.value_type())?,
    }))
}

fn order_operator(operator: &OrderingOperator) -> CoverageOperator {
    match operator {
        OrderingOperator::Less => CoverageOperator::Less,
        OrderingOperator::LessOrEqual => CoverageOperator::LessOrEqual,
        OrderingOperator::Greater => CoverageOperator::Greater,
        OrderingOperator::GreaterOrEqual => CoverageOperator::GreaterOrEqual,
    }
}

#[cfg(test)]
mod walk_tests {
    use std::collections::BTreeSet;

    use filament_checked::CheckedGraph;
    use filament_exact::{CollectionKind, CollectionType, NodeKey, ValueType};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use filament_semantic_value::declaration::CompositeShape;
    use ix_trace_rs::trace;

    use super::{coverage_type, lists_type_inner, CoverageValueType};

    /// The recursive [`lists_type_inner`] body replaced, kept as its oracle.
    fn lists_type_recursive(
        graph: &CheckedGraph,
        coverage: &BTreeSet<CoverageValueType>,
        value_type: &ValueType,
        visited: &mut BTreeSet<NodeKey>,
    ) -> bool {
        let (bounds, storage) = crate::test_support::context();
        if !coverage
            .contains(&coverage_type(graph, value_type, &bounds, &storage).expect("classifies"))
        {
            return false;
        }
        match value_type {
            ValueType::Collection(collection) => {
                lists_type_recursive(graph, coverage, collection.element(), visited)
            }
            ValueType::Composite(key) => {
                if !visited.insert(key.clone()) {
                    return true;
                }
                let Some(declaration) = graph
                    .scope()
                    .types()
                    .composite(key, &bounds, &storage)
                    .expect("looks up")
                else {
                    return false;
                };
                let members = match declaration.shape() {
                    CompositeShape::Record(fields) => fields
                        .iter()
                        .map(|field| field.value_type())
                        .collect::<Vec<_>>(),
                    CompositeShape::Tuple(elements) => elements.iter().collect(),
                    CompositeShape::Union(_) => return false,
                };
                members
                    .into_iter()
                    .all(|member| lists_type_recursive(graph, coverage, member, visited))
            }
            _ => true,
        }
    }

    /// Two records that hold each other through sequences, a tuple over
    /// one of them, and the graph they check into.
    fn graph() -> std::sync::Arc<CheckedGraph> {
        let context = fsl_cst::ParserContext::new();
        let source = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            record A { x: Integer; s: Sequence<B>; }\n\
            record B { y: Boolean; t: Sequence<A>; z: Integer?; }\n\
            tuple T(Integer, A);\n";
        let parsed = fsl_cst::parse(
            &context,
            fsl_foundation::SourceIdentity::new("test", "coverage-walk"),
            "coverage.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("source parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("forms build");
        let (bounds, storage) = crate::test_support::context();
        fsl_semantics::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "coverage-walk".to_owned(),
            unit,
            Vec::new(),
            Vec::new(),
            &bounds,
            &storage,
        )
        .expect("declarations assemble")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the records check: {refusals:?}"))
        .checked()
        .clone()
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }
    }

    /// A random type over the declared composites, an undeclared one,
    /// scalars, options and collections.
    fn random_type(rng: &mut Rng, composites: &[NodeKey], depth: usize) -> ValueType {
        let choice = if depth == 0 {
            rng.below(4)
        } else {
            rng.below(7)
        };
        let (bounds, storage) = crate::test_support::context();
        match choice {
            0 => ValueType::Integer,
            1 => ValueType::Boolean,
            2 => ValueType::Composite(composites[rng.below(composites.len())].clone()),
            3 => ValueType::option(ValueType::Integer, &bounds, &storage).expect("an option type"),
            _ => ValueType::collection(
                CollectionType::new(
                    [
                        CollectionKind::Sequence,
                        CollectionKind::Set,
                        CollectionKind::Bag,
                    ][rng.below(3)],
                    random_type(rng, composites, depth - 1),
                    None,
                ),
                &bounds,
                &storage,
            )
            .expect("a collection type"),
        }
    }

    /// Whether a type is listed equals the recursive body's answer on
    /// random types and coverage sets, through records that hold each
    /// other, a tuple and an undeclared composite.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn listing_matches_the_recursive_body() {
        let graph = graph();
        let mut composites: Vec<NodeKey> = graph
            .scope()
            .types()
            .composites()
            .map(|declaration| declaration.key())
            .collect();
        assert_eq!(composites.len(), 3, "A, B and T are declared");
        composites.push(crate::test_ids::node_key(b"Undeclared"));
        let kinds = [
            CoverageValueType::Integer,
            CoverageValueType::Boolean,
            CoverageValueType::Record,
            CoverageValueType::Tuple,
            CoverageValueType::Collection,
            CoverageValueType::Composite,
            CoverageValueType::Other("Option".to_owned()),
        ];
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        let (mut listed, mut unlisted) = (0, 0);
        for _ in 0..4000 {
            let coverage: BTreeSet<CoverageValueType> = kinds
                .iter()
                .filter(|_| rng.below(6) != 0)
                .cloned()
                .collect();
            let depth = 1 + rng.below(4);
            let value_type = random_type(&mut rng, &composites, depth);
            let expected =
                lists_type_recursive(&graph, &coverage, &value_type, &mut BTreeSet::new());
            let (bounds, storage) = crate::test_support::context();
            assert_eq!(
                lists_type_inner(&graph, &coverage, &value_type, &bounds, &storage).expect("lists"),
                expected
            );
            if expected {
                listed += 1;
            } else {
                unlisted += 1;
            }
        }
        assert!(
            listed > 300 && unlisted > 300,
            "{listed} listed, {unlisted} not"
        );
    }
}
