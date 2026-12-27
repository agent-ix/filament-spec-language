// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the selected authored bodies from the strict graph, by their links.

use super::{affine, compare, integer_term, AuthoredQueryFailure, Meter, Result};
use crate::certificate::exact_ops::{self, Route};
use crate::certificate::smt::independent_query::script::{Sort, Term};
use filament_contract_model::{
    CheckedBindingNameKind as Binding, CheckedLiteralValue, CheckedNodeId, CheckedNodeKind,
    CheckedOccurrenceRole, CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm, ScalarTypeForm,
};
use filament_exact::{length_amount, Integer, IntegerArithmetic};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package_read::analysis_view::{AnalysisView, ValueFunction};
use fsl_package_read::BarePackage;
use std::collections::BTreeMap;

type NodeMap<'p> = BTreeMap<&'p CheckedNodeId, &'p CheckedSemanticNodeV2>;

pub(super) struct Selection<'p> {
    nodes: NodeMap<'p>,
    pub(super) property: Function<'p>,
    pub(super) base: Function<'p>,
    pub(super) step: Function<'p>,
    pub(super) rank: Function<'p>,
}

impl<'p> Selection<'p> {
    pub(super) fn of(
        package: &'p CheckedPackageV2,
        occurrence: &OccurrenceKey,
        meter: &mut Meter<'_>,
    ) -> Result<Self> {
        with_roles(
            package,
            occurrence,
            meter,
            |nodes, [property, base, step, rank], _| {
                let property = Function::read(package, &nodes, property, 1)?;
                let base = Function::read(package, &nodes, base, 1)?;
                let step = Function::read(package, &nodes, step, 2)?;
                let rank = Function::read(package, &nodes, rank, 1)?;
                Ok(Self {
                    nodes,
                    property,
                    base,
                    step,
                    rank,
                })
            },
        )
    }
}

pub(super) fn with_roles<'p, T>(
    package: &'p CheckedPackageV2,
    occurrence: &OccurrenceKey,
    meter: &mut Meter<'_>,
    read: impl FnOnce(NodeMap<'p>, [&CheckedNodeId; 4], &mut Meter<'_>) -> Result<T>,
) -> Result<T> {
    use AuthoredQueryFailure::Selection as Missing;
    if !matches!(occurrence.origin().role().as_str(), "claim" | "declaration") {
        return Err(Missing);
    }
    let graph = &package.resolved_graph().nodes;
    meter.reserve(length_amount(graph.len()).saturating_mul(64))?;
    let mut nodes = BTreeMap::new();
    let mut inductions = Vec::new();
    for node in graph {
        meter.route.bounds().poll()?;
        nodes.insert(&node.node_id, node);
        if node.semantic_form.as_ref() == "induction" {
            inductions.push(&node.node_id);
        }
    }
    let bare = BarePackage::new(package);
    let mut matches = None;
    for id in inductions {
        meter.route.bounds().poll()?;
        let induction = package.induction_body(id).ok_or(Missing)?;
        let property_node = nodes.get(induction.property()).ok_or(Missing)?;
        let name = property_node
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.qualified_name.last())
            .ok_or(Missing)?;
        let mut declarations = property_node
            .occurrences
            .iter()
            .filter(|role| role.role == CheckedOccurrenceRole::Declaration);
        let declaration = declarations.next().ok_or(Missing)?;
        if declarations.next().is_some() {
            return Err(Missing);
        }
        let function = ValueFunction {
            node: induction.property().clone(),
            name: name.to_string(),
            declaration: declaration.clone(),
        };
        if bare
            .value_function_clause(&function, meter.route.bounds(), meter.route.storage())?
            .is_some_and(|body| body.occurrences.contains(occurrence))
            && matches.replace(induction).is_some()
        {
            return Err(Missing);
        }
    }
    let induction = matches.ok_or(Missing)?;
    read(
        nodes,
        [
            induction.property(),
            induction.base(),
            induction.step(),
            induction.order(),
        ],
        meter,
    )
}

#[cfg(feature = "test-support")]
pub(super) struct ExactSelection {
    pub(super) domain: filament_exact::ValueType,
    pub(super) roles: [fsl_package_read::reader_protocol_projection::ReaderProtocolProjection; 4],
}

#[cfg(feature = "test-support")]
impl ExactSelection {
    pub(super) fn of(
        bare: &BarePackage<'_>,
        occurrence: &OccurrenceKey,
        meter: &mut Meter<'_>,
    ) -> Result<Self> {
        use filament_exact::ValueType;
        use AuthoredQueryFailure::Unencodable as Refusal;

        if bare.identities().is_none() || bare.supply().and_then(|supply| supply.equality).is_none()
        {
            eprintln!("exact authored-induction checker requires joined original identity and equality evidence");
            return Err(Refusal);
        }
        with_roles(bare.package(), occurrence, meter, |nodes, roles, meter| {
            let mut read = Vec::with_capacity(4);
            for (role, role_name) in roles.into_iter().zip(["property", "base", "step", "rank"]) {
                meter.visit()?;
                let (name, occurrence) = exact_role_source(&nodes, role)?;
                let name_bytes = name.iter().fold(0u64, |total, part| {
                    total.saturating_add(length_amount(part.len()).saturating_add(1))
                });
                meter.reserve(name_bytes.saturating_add(256))?;
                let function = ValueFunction {
                    node: role.clone(),
                    name: name.join("."),
                    declaration: occurrence.clone(),
                };
                let projection = bare
                    .project_value_function(&function, meter.route.bounds(), meter.route.storage())
                    .map_err(|failure| match failure.into_stop() {
                        Ok(stop) => AuthoredQueryFailure::Stopped(stop),
                        Err(error) => {
                            use fsl_package_read::BareSelectionFailure as ReadFailure;
                            let kind = match error {
                                ReadFailure::Identity(_) => "identity witness",
                                ReadFailure::Equality(_) => "equality witness",
                                ReadFailure::FunctionParameterType { .. } => {
                                    "checked parameter type"
                                }
                                ReadFailure::FunctionResultType { .. } => "checked result type",
                                _ => "checked body",
                            };
                            eprintln!(
                                "exact authored-induction checker refused {role_name} {kind}"
                            );
                            Refusal
                        }
                    })?
                    .ok_or(Refusal)?;
                let expected = bare
                    .node_key(role, meter.route.bounds(), meter.route.storage())?
                    .ok_or(Refusal)?;
                if !projection
                    .selected_function()
                    .is_some_and(|found| found.node == &expected)
                {
                    return Err(Refusal);
                }
                read.push(projection);
            }
            let roles: [_; 4] = read.try_into().map_err(|_| Refusal)?;
            let property = roles[0].selected_function().ok_or(Refusal)?;
            let domain = &property.parameters.first().ok_or(Refusal)?.value_type;
            if !matches!(domain, ValueType::Rational(_) | ValueType::Decimal(_)) {
                return Err(Refusal);
            }
            for (position, (projection, arity)) in roles.iter().zip([1, 1, 2, 1]).enumerate() {
                let role = projection.selected_function().ok_or(Refusal)?;
                if role.parameters.len() != arity
                    || !role
                        .parameters
                        .iter()
                        .all(|parameter| &parameter.value_type == domain)
                    || if position == 3 {
                        !matches!(role.result_type, ValueType::Integer | ValueType::Int(_))
                    } else {
                        !matches!(role.result_type, ValueType::Boolean)
                    }
                {
                    return Err(Refusal);
                }
            }
            let domain = domain.checked_copy(meter.route.bounds(), meter.route.storage())?;
            Ok(Self { domain, roles })
        })
    }
}

#[cfg(any(test, feature = "test-support"))]
fn exact_role_source<'a, Body>(
    nodes: &BTreeMap<&CheckedNodeId, &'a CheckedSemanticNodeV2<Body>>,
    role: &CheckedNodeId,
) -> Result<(
    &'a [Box<str>],
    &'a filament_contract_model::CheckedOccurrence,
)> {
    use AuthoredQueryFailure::Unencodable as Refusal;
    let node = nodes.get(role).ok_or(Refusal)?;
    let declaration = node.declaration.as_ref().ok_or(Refusal)?;
    let mut declarations = node
        .occurrences
        .iter()
        .filter(|row| row.role == CheckedOccurrenceRole::Declaration);
    let occurrence = declarations.next().ok_or(Refusal)?;
    if declarations.next().is_some() || declaration.qualified_name.is_empty() {
        return Err(Refusal);
    }
    Ok((&declaration.qualified_name, occurrence))
}

#[cfg(test)]
mod exact_role_tests {
    use super::*;
    use filament_contract_model::{CheckedDeclaration, CheckedNodePathSegment, CheckedOccurrence};
    use ix_trace_rs::trace;

    fn row(namespace: &str, ordinal: u64) -> CheckedSemanticNodeV2<()> {
        let id = CheckedNodeId {
            package: "test/exact-role-identity".into(),
            path: vec![
                CheckedNodePathSegment::Name(namespace.into()),
                CheckedNodePathSegment::Name("Step".into()),
            ],
            ordinal: 0,
        };
        CheckedSemanticNodeV2 {
            node_id: id.clone(),
            schema_version: "filament.checked-semantic-graph/v2".into(),
            node_tag: "function".into(),
            semantic_form: "function".into(),
            semantic_type: id,
            dependencies: Vec::new(),
            occurrences: vec![CheckedOccurrence {
                role: CheckedOccurrenceRole::Declaration,
                ordinal,
            }],
            recursion_group: None,
            declaration: Some(CheckedDeclaration {
                qualified_name: vec![namespace.into(), "Step".into()],
            }),
            owner: None,
            owner_model: None,
            check_mode: None,
            body: (),
        }
    }

    #[test]
    #[trace("FR-1064-AC-14")]
    fn authenticated_role_ignores_an_unrelated_same_leaf_declaration() {
        let selected = row("Selected", 3);
        let sibling = row("Unrelated", 9);
        let graph = BTreeMap::from([(&selected.node_id, &selected), (&sibling.node_id, &sibling)]);
        let Ok((name, occurrence)) = exact_role_source(&graph, &selected.node_id) else {
            panic!("the exact role selects its authenticated graph node")
        };
        assert_eq!(name.join("."), "Selected.Step");
        assert_eq!(occurrence.ordinal, 3);
        let absent = row("Absent", 5);
        assert!(matches!(
            exact_role_source(&graph, &absent.node_id),
            Err(AuthoredQueryFailure::Unencodable)
        ));
    }
}

pub(super) struct Function<'p> {
    parameters: Vec<&'p CheckedNodeId>,
    body: &'p CheckedTerm,
}

impl<'p> Function<'p> {
    fn read(
        package: &CheckedPackageV2,
        nodes: &NodeMap<'p>,
        id: &CheckedNodeId,
        arity: usize,
    ) -> Result<Self> {
        use AuthoredQueryFailure::Unencodable as Refusal;
        let CheckedTerm::Aggregate { members, .. } = &nodes.get(id).ok_or(Refusal)?.body else {
            return Err(Refusal);
        };
        let member = |binding| {
            members.iter().find_map(|term| match term {
                CheckedTerm::Binding { name, value, .. } if name.kind() == binding => {
                    Some(value.as_ref())
                }
                _ => None,
            })
        };
        let Some(CheckedTerm::Aggregate { members, .. }) = member(Binding::Parameters) else {
            return Err(Refusal);
        };
        if members.len() != arity {
            return Err(Refusal);
        }
        let mut parameters = Vec::with_capacity(arity);
        for param in members {
            let CheckedTerm::Reference { target } = param else {
                return Err(Refusal);
            };
            let parameter = nodes.get(target).ok_or(Refusal)?;
            if package.node_kind(&parameter.semantic_type)
                != Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Integer))
            {
                return Err(Refusal);
            }
            parameters.push(target);
        }
        Ok(Self {
            parameters,
            body: member(Binding::Body).ok_or(Refusal)?,
        })
    }

    pub(super) fn predicate(
        &self,
        arguments: &[&Term],
        selection: &Selection<'_>,
        meter: &mut Meter<'_>,
    ) -> Result<Term> {
        self.project(arguments, selection, meter)?
            .expect_sort(Sort::Bool)
    }

    pub(super) fn integer(
        &self,
        arguments: &[&Term],
        selection: &Selection<'_>,
        meter: &mut Meter<'_>,
    ) -> Result<Term> {
        self.project(arguments, selection, meter)?
            .expect_sort(Sort::Int)
    }

    fn project(
        &self,
        arguments: &[&Term],
        selection: &Selection<'_>,
        meter: &mut Meter<'_>,
    ) -> Result<Scalar> {
        use AuthoredQueryFailure::Unencodable as Refusal;
        enum Read<'t> {
            Term(&'t CheckedTerm),
            Apply(&'t str, usize),
        }
        let mut work = vec![Read::Term(self.body)];
        let mut values = Vec::new();
        while let Some(next) = work.pop() {
            let term = match next {
                Read::Apply(operation, arity) => {
                    let offset = values.len().checked_sub(arity).ok_or(Refusal)?;
                    let inputs = values.split_off(offset);
                    values.push(apply(operation, inputs, meter.route)?);
                    continue;
                }
                Read::Term(term) => term,
            };
            meter.visit()?;
            match term {
                CheckedTerm::Reference { target } => {
                    if let Some(position) = self
                        .parameters
                        .iter()
                        .position(|parameter| *parameter == target)
                    {
                        let term = meter.copy(arguments.get(position).ok_or(Refusal)?)?;
                        values.push(Scalar::new(Sort::Int, term));
                    } else {
                        work.push(Read::Term(
                            &selection.nodes.get(target).ok_or(Refusal)?.body,
                        ));
                    }
                }
                CheckedTerm::Literal { .. } => {
                    let literal = term
                        .literal_read(meter.route.bounds(), meter.route.storage())?
                        .ok_or(Refusal)?;
                    match literal.value {
                        CheckedLiteralValue::Boolean(value) => {
                            values.push(Scalar::new(Sort::Bool, Term::literal(value)))
                        }
                        CheckedLiteralValue::Integer(value) => values.push(Scalar {
                            sort: Sort::Int,
                            term: integer_term(value),
                            integer_literal: true,
                        }),
                        _ => return Err(Refusal),
                    }
                }
                CheckedTerm::Application {
                    operation,
                    arguments,
                    ..
                } => {
                    let identity = operation.identity().ok_or(Refusal)?;
                    if arguments.len() > 3 {
                        return Err(Refusal);
                    }
                    work.push(Read::Apply(identity, arguments.len()));
                    work.extend(arguments.iter().rev().map(Read::Term));
                }
                _ => return Err(Refusal),
            }
        }
        match values.pop() {
            Some(value) if values.is_empty() => Ok(value),
            _ => Err(Refusal),
        }
    }
}

struct Scalar {
    sort: Sort,
    term: Term,
    integer_literal: bool,
}

impl Scalar {
    fn new(sort: Sort, term: Term) -> Self {
        Self {
            sort,
            term,
            integer_literal: false,
        }
    }

    fn expect_sort(self, sort: Sort) -> Result<Term> {
        if self.sort != sort {
            return Err(AuthoredQueryFailure::Unencodable);
        }
        Ok(self.term)
    }
}

/// Catalog discriminants of the total Boolean and linear Integer fragment.
#[ix_trace_rs::string_edge]
fn apply(operation: &str, mut inputs: Vec<Scalar>, route: &dyn Route) -> Result<Scalar> {
    use AuthoredQueryFailure::Unencodable as Refusal;
    use Sort::{Bool, Int};
    let mut take = || inputs.pop().ok_or(Refusal);
    let output = match operation {
        "filament.op.control.if" => {
            let otherwise = take()?;
            let sort = otherwise.sort;
            let then = take()?.expect_sort(sort)?;
            let condition = take()?.expect_sort(Bool)?;
            Scalar::new(sort, condition.select(then, otherwise.term))
        }
        "filament.op.boolean.not" => Scalar::new(Bool, !take()?.expect_sort(Bool)?),
        "filament.op.integer.negate" => {
            let value = take()?;
            let literal = value.integer_literal;
            let term = value.expect_sort(Int)?;
            let negated = match &term {
                Term::Int(value) if literal => integer_term(exact_ops::integer(
                    IntegerArithmetic::Subtract(&Integer::zero(), value),
                    route,
                )?),
                _ => term.negated(),
            };
            Scalar::new(Int, negated)
        }
        _ => binary(operation, take()?, take()?, route)?,
    };
    if inputs.is_empty() {
        Ok(output)
    } else {
        Err(Refusal)
    }
}

#[ix_trace_rs::string_edge]
fn binary(operation: &str, right: Scalar, left: Scalar, route: &dyn Route) -> Result<Scalar> {
    use AuthoredQueryFailure::Unencodable as Refusal;
    use Sort::{Bool, Int};
    let (sort, left, right) = match operation {
        "filament.op.boolean.and"
        | "filament.op.boolean.or"
        | "filament.op.boolean.implies"
        | "filament.op.boolean.eq"
        | "filament.op.boolean.ne" => (Bool, left.expect_sort(Bool)?, right.expect_sort(Bool)?),
        _ => (Int, left.expect_sort(Int)?, right.expect_sort(Int)?),
    };
    let (result, term) = match operation {
        "filament.op.boolean.and" => (Bool, Term::all([left, right])),
        "filament.op.boolean.or" => (Bool, Term::any([left, right])),
        "filament.op.boolean.implies" => (Bool, left.implies(right)),
        "filament.op.boolean.eq"
        | "filament.op.boolean.ne"
        | "filament.op.integer.eq"
        | "filament.op.integer.ne" => {
            let equality = if sort == Int {
                match (affine(&left, route)?, affine(&right, route)?) {
                    (Some((lhs, a)), Some((rhs, b))) if lhs == rhs => Term::truth(a == b),
                    _ => left.equal(right),
                }
            } else {
                left.equal(right)
            };
            (
                Bool,
                if operation.ends_with(".ne") {
                    !equality
                } else {
                    equality
                },
            )
        }
        "filament.op.integer.add" => (Int, left.plus(right)),
        "filament.op.integer.sub" => (Int, left.minus(right)),
        "filament.op.integer.mul" => (Int, left.times(right).ok_or(Refusal)?),
        "filament.op.integer.lt" => (Bool, compare(left, right, true, route)?),
        "filament.op.integer.le" => (Bool, compare(left, right, false, route)?),
        "filament.op.integer.gt" => (Bool, compare(right, left, true, route)?),
        "filament.op.integer.ge" => (Bool, compare(right, left, false, route)?),
        _ => return Err(Refusal),
    };
    Ok(Scalar::new(result, term))
}
