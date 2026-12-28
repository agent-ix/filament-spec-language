// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1065's source-authenticated scalar queries.

use std::sync::Arc;

#[path = "scalar_smt/induction.rs"]
mod induction;
#[path = "scalar_smt/script.rs"]
mod script;
#[path = "scalar_smt/universal.rs"]
mod universal;
pub use induction::{
    encode_induction_queries, InductionEncodingRefusal, InductionQueries, InductionQueryPart,
};
#[cfg(feature = "test-support")]
pub use induction::encode_exact_induction_candidate;

use filament_checked::node::{
    Arithmetic, CheckedLiteral, Connective, IntegerDivisionOperator, NodeId, NodeKind, OrderedKind,
};
use filament_checked::CheckedNode;
use filament_exact::{Integer, NodeKey, OrderingOperator, Stop, Value};
use filament_semantic_value::declaration::EqualityOperator;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use ix_trace_rs::implements;

use self::script::{Comparison, IntLiteral, Script, Sort, Term};
use crate::value_check::{ClaimForm, ParameterDomain, ValueTarget};
use fsl_eval::smt::{ExpressionLocus, Measure, Refusal, SmtEncodingLimits, SmtEncodingRefusal};

/// At most this many distinct comparison literals seed a native demand search.
const DEMAND_BOUNDARIES: usize = 8;

/// A canonical QF_LIA query bound to one authentic selected value target.
///
/// Cloning shares the immutable bytes and preserves the private target binding,
/// so independent solver invocations consume identical input.
#[derive(Clone)]
pub struct ScalarSmtQuery {
    function: String,
    bytes: filament_exact::StorageBox<QueryBytes>,
    claim: OccurrenceKey,
    parameters: Arc<[NodeKey]>,
    operation: ScalarSmtOperation,
    demand_boundaries: [Option<NodeId>; DEMAND_BOUNDARIES],
    binding: Arc<()>,
    target_binding: Arc<()>,
}

struct QueryBytes {
    bytes: Vec<u8>,
    _storage: filament_exact::StorageLease,
}

/// The authentic integer operation at a scalar query's selected occurrence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarSmtOperation {
    /// Integer quotient (`div`).
    Div,
    /// The selected division-law remainder (`rem`).
    Rem,
    /// The Euclidean modulus (`mod`).
    Mod,
    /// A universal value-validity clause over an admitted integer set.
    IntegerSetUniversal,
}

impl ScalarSmtQuery {
    /// The exact canonical UTF-8 SMT-LIB bytes for this query.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes.bytes
    }

    /// The selected source occurrence whose definedness this query checks.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim
    }

    /// The checked operation selected at this occurrence.
    pub fn operation(&self) -> ScalarSmtOperation {
        self.operation
    }

    /// The target parameters in declaration order.
    pub fn parameters(&self) -> &[NodeKey] {
        &self.parameters
    }

    /// Whether this query was encoded from this exact selected target object.
    pub fn is_for_target(&self, target: &ValueTarget<'_>) -> bool {
        Arc::ptr_eq(&self.target_binding, &target.scalar_smt_identity())
            && self.claim == *target.claim()
            && self.function == target.function_name().render_dotted()
            && self.parameters.as_ref()
                == target
                    .parameters()
                    .iter()
                    .map(|parameter| parameter.node())
                    .collect::<Vec<_>>()
            && target.form()
                == if self.operation == ScalarSmtOperation::IntegerSetUniversal {
                    ClaimForm::Clause
                } else {
                    ClaimForm::ScalarOperation
                }
    }

    /// Whether two opaque query handles came from the same encoding event.
    /// Equal bytes from another target selection do not carry this binding.
    pub fn has_same_binding(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.binding, &other.binding)
    }

    /// Author-written integer comparison literals on the selected site's
    /// path. These are candidates for native evidence of demand, independent
    /// of the canonical query bytes and solver status.
    #[implements("FR-1065-AC-10")]
    pub fn demand_boundaries<'p>(
        &self,
        target: &ValueTarget<'p>,
    ) -> [Option<&'p Integer>; DEMAND_BOUNDARIES] {
        if !self.is_for_target(target) {
            return [None; DEMAND_BOUNDARIES];
        }
        let root = target.scalar_smt_source().map(|(_, root)| root);
        self.demand_boundaries
            .map(|hint| match root?.at(hint?).kind() {
                NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => Some(value),
                _ => None,
            })
    }
}

/// Why scalar query encoding refused before emitting a query.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ScalarSmtEncodingRefusal {
    /// The checked target or an expression does not belong to the initial
    /// total-linear div/rem/mod fragment.
    #[error(transparent)]
    Unsupported(#[from] SmtEncodingRefusal),
    /// The request owner refused the projected query.
    #[error("output admission refused: {0:?}")]
    OutputAdmission(OutputAdmissionFailure),
    /// The kernel stopped encoding under the route's bounds: a cancellation,
    /// a deadline, a value limit or a storage limit.
    #[error("scalar SMT encoding stopped: {0:?}")]
    Stopped(Stop),
}

enum ScalarTerm {
    Boolean(Term),
    Integer(Term),
}

/// Encode the selected definedness or integer-set universal obligation.
///
/// The current encoder reads the source-checked function body directly; the
/// admitted target and claim are never reconstructed from display names.
#[implements(
    "FR-1065-AC-1",
    "FR-1065-AC-2",
    "FR-1065-AC-3",
    "FR-1065-AC-4",
    "FR-1065-AC-9"
)]
pub fn encode_scalar_smt_query(
    target: &ValueTarget<'_>,
    limits: &SmtEncodingLimits,
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
) -> Result<ScalarSmtQuery, ScalarSmtEncodingRefusal> {
    ctx.bounds()
        .poll()
        .map_err(ScalarSmtEncodingRefusal::Stopped)?;
    if target.form() == ClaimForm::Clause {
        return universal::encode(target, limits, owner, ctx);
    }
    if target.form() != ClaimForm::ScalarOperation {
        return Err(unsupported("non-scalar claim", target, 0));
    }
    let Some((graph, root)) = target.scalar_smt_source() else {
        return Err(unsupported("non-source target", target, 0));
    };
    let occurrence_location = graph
        .occurrences()
        .resolve(target.claim().node(), target.claim().origin())
        .ok_or_else(|| unsupported("unlocated scalar occurrence", target, 0))?;
    let mut pending = vec![(
        root,
        Vec::<(CheckedNode<'_>, filament_checked::node::NodeId)>::new(),
    )];
    let mut selected = None;
    while let Some((node, path)) = pending.pop() {
        ctx.bounds()
            .poll()
            .map_err(ScalarSmtEncodingRefusal::Stopped)?;
        let exact_node = graph.node_key(node) == Some(target.claim().node())
            && node.location() == occurrence_location;
        if exact_node {
            selected = Some((node, path));
            break;
        }
        let children: Vec<_> = node.children_iter().collect();
        for child in children.into_iter().rev() {
            let mut child_path = path.clone();
            child_path.push((node, child.id()));
            pending.push((child, child_path));
        }
    }
    let Some((division, path)) = selected else {
        return Err(unsupported(
            "selected occurrence is not in the function body",
            target,
            0,
        ));
    };
    let (operator, dividend_node, right) = match division.kind() {
        NodeKind::IntegerDivision {
            operator,
            left,
            right,
            ..
        } => (*operator, division.at(*left), division.at(*right)),
        _ => {
            return Err(unsupported(
                "selected occurrence is not integer div/rem/mod",
                target,
                division.id().index(),
            ))
        }
    };
    if target.result_bound() != Some(&filament_exact::ValueType::Integer) {
        return Err(unsupported(
            "bounded or missing result bound",
            target,
            division.id().index(),
        ));
    }
    validate_fragment(root, division, target, ctx)?;
    let parameters = target.parameters();
    let parameter_count = u64::try_from(parameters.len()).unwrap_or(u64::MAX);
    if parameter_count > limits.max_constants {
        return Err(ScalarSmtEncodingRefusal::Unsupported(
            SmtEncodingRefusal::Refused(Refusal::TooLarge {
                measure: Measure::Constants,
                value: parameter_count,
                limit: limits.max_constants,
                setting: Measure::Constants.setting(),
            }),
        ));
    }
    let mut script = Script::with_max_bytes(limits.max_script_bytes);
    let mut assumptions = Vec::new();
    for (index, parameter) in parameters.iter().enumerate() {
        ctx.bounds()
            .poll()
            .map_err(ScalarSmtEncodingRefusal::Stopped)?;
        match parameter.domain() {
            ParameterDomain::Boolean => script.declare(&format!("p{index}"), Sort::Bool),
            ParameterDomain::Unbounded => script.declare(&format!("p{index}"), Sort::Int),
            ParameterDomain::Integers(Some(interval)) => {
                script.declare(&format!("p{index}"), Sort::Int);
                let value = Term::constant(format!("p{index}"));
                assumptions.push(Term::all([
                    Term::Int(literal(interval.lower(), ctx)?)
                        .compare(Comparison::LessOrEqual, value.clone()),
                    value.compare(
                        Comparison::LessOrEqual,
                        Term::Int(literal(interval.upper(), ctx)?),
                    ),
                ]));
            }
            ParameterDomain::Integers(None) => {
                script.declare(&format!("p{index}"), Sort::Int);
                assumptions.push(Term::truth(false));
            }
            _ => {
                return Err(unsupported(
                    "non-Boolean or non-integer parameter",
                    target,
                    division.id().index(),
                ))
            }
        }
    }
    let mut path_terms = Vec::new();
    let mut demand_boundaries = [None; DEMAND_BOUNDARIES];
    let mut locals = Vec::new();
    for (ancestor, child_id) in path {
        let child_position = ancestor
            .children_iter()
            .position(|child| child.id() == child_id)
            .ok_or_else(|| {
                unsupported(
                    "checked child is not in its parent",
                    target,
                    ancestor.id().index(),
                )
            })?;
        for prefix in ancestor.children_iter().take(child_position) {
            remember_demand_boundaries(prefix, &mut demand_boundaries);
            let prefix_term = encode_term(prefix, graph, parameters, target, &mut locals, ctx, 0)?;
            if !matches!(prefix_term, ScalarTerm::Boolean(_) | ScalarTerm::Integer(_)) {
                return Err(unsupported(
                    "non-scalar evaluation prefix",
                    target,
                    prefix.id().index(),
                ));
            }
        }
        match ancestor.kind() {
            NodeKind::If {
                condition,
                then,
                otherwise,
            } if child_position == 1 || child_position == 2 => {
                let condition = encode_term(
                    ancestor.at(*condition),
                    graph,
                    parameters,
                    target,
                    &mut locals,
                    ctx,
                    0,
                )?;
                let ScalarTerm::Boolean(condition) = condition else {
                    return Err(unsupported(
                        "non-Boolean conditional guard",
                        target,
                        ancestor.id().index(),
                    ));
                };
                path_terms.push(if child_position == 1 {
                    condition
                } else {
                    !condition
                });
                let selected_child = if child_position == 1 {
                    *then
                } else {
                    *otherwise
                };
                if selected_child != child_id {
                    return Err(unsupported(
                        "conditional path identity mismatch",
                        target,
                        ancestor.id().index(),
                    ));
                }
            }
            NodeKind::Connective(Connective::And, _, left, _) if child_position == 1 => {
                let left = encode_term(
                    ancestor.at(*left),
                    graph,
                    parameters,
                    target,
                    &mut locals,
                    ctx,
                    0,
                )?;
                let ScalarTerm::Boolean(left) = left else {
                    return Err(unsupported(
                        "non-Boolean conjunction prefix",
                        target,
                        ancestor.id().index(),
                    ));
                };
                path_terms.push(left);
            }
            NodeKind::Connective(Connective::Or, _, left, _) if child_position == 1 => {
                let left = encode_term(
                    ancestor.at(*left),
                    graph,
                    parameters,
                    target,
                    &mut locals,
                    ctx,
                    0,
                )?;
                let ScalarTerm::Boolean(left) = left else {
                    return Err(unsupported(
                        "non-Boolean disjunction prefix",
                        target,
                        ancestor.id().index(),
                    ));
                };
                path_terms.push(!left);
            }
            NodeKind::Connective(Connective::Implies, _, left, _) if child_position == 1 => {
                let left = encode_term(
                    ancestor.at(*left),
                    graph,
                    parameters,
                    target,
                    &mut locals,
                    ctx,
                    0,
                )?;
                let ScalarTerm::Boolean(left) = left else {
                    return Err(unsupported(
                        "non-Boolean implication prefix",
                        target,
                        ancestor.id().index(),
                    ));
                };
                path_terms.push(left);
            }
            _ => {}
        }
        if let NodeKind::Let {
            slot, value, body, ..
        } = ancestor.kind()
        {
            if child_id == *body {
                let value = encode_term(
                    ancestor.at(*value),
                    graph,
                    parameters,
                    target,
                    &mut locals,
                    ctx,
                    0,
                )?;
                locals.push((*slot, value));
            }
        }
    }
    let dividend = encode_term(
        dividend_node,
        graph,
        parameters,
        target,
        &mut locals,
        ctx,
        0,
    )?;
    if !matches!(dividend, ScalarTerm::Integer(_)) {
        return Err(unsupported(
            "non-integer dividend",
            target,
            division.id().index(),
        ));
    }
    let divisor = encode_term(right, graph, parameters, target, &mut locals, ctx, 0)?;
    let ScalarTerm::Integer(divisor) = divisor else {
        return Err(unsupported(
            "non-integer divisor",
            target,
            division.id().index(),
        ));
    };
    let mut assertion = assumptions;
    assertion.extend(path_terms);
    assertion.push(divisor.equal(Term::Int(IntLiteral::zero())));
    script.assert(&Term::all(assertion));
    let operation = match operator {
        IntegerDivisionOperator::Div => ScalarSmtOperation::Div,
        IntegerDivisionOperator::Rem => ScalarSmtOperation::Rem,
        IntegerDivisionOperator::Mod => ScalarSmtOperation::Mod,
    };
    finish_query(
        script,
        target,
        division.id(),
        operation,
        demand_boundaries,
        owner,
        ctx,
    )
}

fn finish_query(
    script: Script,
    target: &ValueTarget<'_>,
    locus: NodeId,
    operation: ScalarSmtOperation,
    demand_boundaries: [Option<NodeId>; DEMAND_BOUNDARIES],
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
) -> Result<ScalarSmtQuery, ScalarSmtEncodingRefusal> {
    if script.closing_command_exceeded() {
        return Err(unsupported(
            "scalar query exceeds script byte bound",
            target,
            locus.index(),
        ));
    }
    owner
        .admit_projected_nodes(1)
        .map_err(ScalarSmtEncodingRefusal::OutputAdmission)?;
    ctx.bounds()
        .poll()
        .map_err(ScalarSmtEncodingRefusal::Stopped)?;
    let held = ctx
        .builder()
        .reserve(filament_exact::length_amount(script.rendered_len()))
        .map_err(ScalarSmtEncodingRefusal::Stopped)?;
    let bytes = filament_exact::StorageBox::admitted(
        QueryBytes {
            bytes: script.render(),
            _storage: held,
        },
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(ScalarSmtEncodingRefusal::Stopped)?;
    let parameter_nodes: Arc<[NodeKey]> = target
        .parameters()
        .iter()
        .map(|parameter| parameter.node())
        .collect();
    Ok(ScalarSmtQuery {
        function: target.function_name().render_dotted(),
        bytes,
        claim: target.claim().clone(),
        parameters: parameter_nodes,
        operation,
        demand_boundaries,
        binding: Arc::new(()),
        target_binding: target.scalar_smt_identity(),
    })
}

/// Keep direct literals of a comparison in an evaluated prefix. A site can
/// occur repeatedly through shared checked syntax, so keep each node once.
fn remember_demand_boundaries(
    prefix: CheckedNode<'_>,
    hints: &mut [Option<NodeId>; DEMAND_BOUNDARIES],
) {
    let (left, right) = match prefix.kind() {
        NodeKind::Order(_, OrderedKind::Integers, left, right)
        | NodeKind::Equality(_, _, left, right) => (*left, *right),
        _ => return,
    };
    for id in [left, right] {
        if !matches!(
            prefix.at(id).kind(),
            NodeKind::Literal(CheckedLiteral(Value::Integer(_)))
        ) || hints.contains(&Some(id))
        {
            continue;
        }
        let Some(slot) = hints.iter_mut().find(|slot| slot.is_none()) else {
            break;
        };
        *slot = Some(id);
    }
}

/// `value` as a script literal, rendered under the route's bounds.
fn literal(
    value: &filament_exact::Integer,
    ctx: &EvalContext<'_>,
) -> Result<IntLiteral, ScalarSmtEncodingRefusal> {
    IntLiteral::of(value, ctx.bounds(), ctx.builder()).map_err(ScalarSmtEncodingRefusal::Stopped)
}

fn validate_fragment(
    root: CheckedNode<'_>,
    selected: CheckedNode<'_>,
    target: &ValueTarget<'_>,
    ctx: &EvalContext<'_>,
) -> Result<(), ScalarSmtEncodingRefusal> {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        ctx.bounds()
            .poll()
            .map_err(ScalarSmtEncodingRefusal::Stopped)?;
        let allowed = match node.kind() {
            NodeKind::Literal(_)
            | NodeKind::Local(_)
            | NodeKind::Let { .. }
            | NodeKind::If { .. }
            | NodeKind::Arithmetic(Arithmetic::Add | Arithmetic::Subtract, ..)
            | NodeKind::Negate(_)
            | NodeKind::Order(..)
            | NodeKind::Equality(..)
            | NodeKind::Connective(..)
            | NodeKind::Not(_) => true,
            NodeKind::Arithmetic(Arithmetic::Multiply, left, right) => {
                matches!(
                    node.at(*left).kind(),
                    NodeKind::Literal(CheckedLiteral(Value::Integer(_)))
                ) || matches!(
                    node.at(*right).kind(),
                    NodeKind::Literal(CheckedLiteral(Value::Integer(_)))
                )
            }
            NodeKind::IntegerDivision { .. } => node.id() == selected.id(),
            _ => false,
        };
        if !allowed {
            return Err(unsupported(
                "expression outside total linear scalar fragment",
                target,
                node.id().index(),
            ));
        }
        pending.extend(node.children_iter());
    }
    Ok(())
}

fn encode_term(
    node: CheckedNode<'_>,
    graph: &filament_checked::CheckedGraph,
    parameters: &[crate::value_check::TargetParameter],
    target: &ValueTarget<'_>,
    locals: &mut Vec<(usize, ScalarTerm)>,
    ctx: &EvalContext<'_>,
    depth: usize,
) -> Result<ScalarTerm, ScalarSmtEncodingRefusal> {
    if depth > 4096 {
        return Err(unsupported(
            "scalar expression nesting exceeds bound",
            target,
            node.id().index(),
        ));
    }
    macro_rules! child {
        ($id:expr) => {
            encode_term(
                node.at($id),
                graph,
                parameters,
                target,
                locals,
                ctx,
                depth + 1,
            )
        };
    }
    match node.kind() {
        NodeKind::Literal(CheckedLiteral(Value::Boolean(value))) => {
            Ok(ScalarTerm::Boolean(Term::literal(*value)))
        }
        NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => {
            Ok(ScalarTerm::Integer(Term::Int(literal(value, ctx)?)))
        }
        NodeKind::Local(_) => {
            if let NodeKind::Local(slot) = node.kind() {
                if let Some((_, value)) = locals.iter().rev().find(|(bound, _)| bound == slot) {
                    return Ok(match value {
                        ScalarTerm::Boolean(term) => ScalarTerm::Boolean(term.clone()),
                        ScalarTerm::Integer(term) => ScalarTerm::Integer(term.clone()),
                    });
                }
            }
            let Some(key) = graph.node_key(node) else {
                return Err(unsupported(
                    "local is not a declared parameter",
                    target,
                    node.id().index(),
                ));
            };
            let Some(position) = parameters
                .iter()
                .position(|parameter| parameter.node() == *key)
            else {
                return Err(unsupported(
                    "local is foreign to target parameters",
                    target,
                    node.id().index(),
                ));
            };
            let symbol = Term::constant(format!("p{position}"));
            match node.value_type() {
                filament_exact::ValueType::Boolean => Ok(ScalarTerm::Boolean(symbol)),
                filament_exact::ValueType::Integer | filament_exact::ValueType::Int(_) => {
                    Ok(ScalarTerm::Integer(symbol))
                }
                _ => Err(unsupported(
                    "local has unsupported scalar type",
                    target,
                    node.id().index(),
                )),
            }
        }
        NodeKind::Negate(operand) => match child!(*operand)? {
            ScalarTerm::Integer(value) => Ok(ScalarTerm::Integer(value.negated())),
            _ => Err(unsupported(
                "negation of non-integer",
                target,
                node.id().index(),
            )),
        },
        NodeKind::Arithmetic(operator, left, right) => {
            let (ScalarTerm::Integer(left), ScalarTerm::Integer(right)) =
                (child!(*left)?, child!(*right)?)
            else {
                return Err(unsupported(
                    "arithmetic of non-integers",
                    target,
                    node.id().index(),
                ));
            };
            match operator {
                Arithmetic::Add => Ok(ScalarTerm::Integer(left.plus(right))),
                Arithmetic::Subtract => Ok(ScalarTerm::Integer(left.minus(right))),
                Arithmetic::Multiply => {
                    left.times(right).map(ScalarTerm::Integer).ok_or_else(|| {
                        unsupported("nonlinear multiplication", target, node.id().index())
                    })
                }
            }
        }
        NodeKind::Equality(operator, _, left, right) => {
            let left = child!(*left)?;
            let right = child!(*right)?;
            let equality = match (left, right) {
                (ScalarTerm::Boolean(left), ScalarTerm::Boolean(right))
                | (ScalarTerm::Integer(left), ScalarTerm::Integer(right)) => left.equal(right),
                _ => {
                    return Err(unsupported(
                        "mixed-sort equality",
                        target,
                        node.id().index(),
                    ))
                }
            };
            Ok(ScalarTerm::Boolean(
                if *operator == EqualityOperator::Equal {
                    equality
                } else {
                    !equality
                },
            ))
        }
        NodeKind::Order(operator, OrderedKind::Integers, left, right) => {
            let (ScalarTerm::Integer(left), ScalarTerm::Integer(right)) =
                (child!(*left)?, child!(*right)?)
            else {
                return Err(unsupported(
                    "ordering of non-integers",
                    target,
                    node.id().index(),
                ));
            };
            let op = match operator {
                OrderingOperator::Less => Comparison::Less,
                OrderingOperator::LessOrEqual => Comparison::LessOrEqual,
                OrderingOperator::Greater => Comparison::Greater,
                OrderingOperator::GreaterOrEqual => Comparison::GreaterOrEqual,
            };
            Ok(ScalarTerm::Boolean(left.compare(op, right)))
        }
        NodeKind::Connective(connective, _, left, right) => {
            let (ScalarTerm::Boolean(left), ScalarTerm::Boolean(right)) =
                (child!(*left)?, child!(*right)?)
            else {
                return Err(unsupported(
                    "connective of non-Booleans",
                    target,
                    node.id().index(),
                ));
            };
            let term = match connective {
                Connective::And => Term::all([left, right]),
                Connective::Or => Term::any([left, right]),
                Connective::Implies => left.implies(right),
            };
            Ok(ScalarTerm::Boolean(term))
        }
        NodeKind::Not(operand) => match child!(*operand)? {
            ScalarTerm::Boolean(value) => Ok(ScalarTerm::Boolean(!value)),
            _ => Err(unsupported("not of non-Boolean", target, node.id().index())),
        },
        NodeKind::If {
            condition,
            then,
            otherwise,
        } => {
            let (ScalarTerm::Boolean(condition), then, otherwise) =
                (child!(*condition)?, child!(*then)?, child!(*otherwise)?)
            else {
                return Err(unsupported(
                    "conditional has mixed sorts",
                    target,
                    node.id().index(),
                ));
            };
            match (then, otherwise) {
                (ScalarTerm::Boolean(then), ScalarTerm::Boolean(otherwise)) => {
                    Ok(ScalarTerm::Boolean(condition.select(then, otherwise)))
                }
                (ScalarTerm::Integer(then), ScalarTerm::Integer(otherwise)) => {
                    Ok(ScalarTerm::Integer(condition.select(then, otherwise)))
                }
                _ => Err(unsupported(
                    "conditional has mixed sorts",
                    target,
                    node.id().index(),
                )),
            }
        }
        NodeKind::Let {
            slot, value, body, ..
        } => {
            let value = child!(*value)?;
            locals.push((*slot, value));
            let result = child!(*body);
            locals.pop();
            result
        }
        _ => Err(unsupported(
            "unsupported scalar term",
            target,
            node.id().index(),
        )),
    }
}

fn unsupported(
    form: &'static str,
    target: &ValueTarget<'_>,
    node: usize,
) -> ScalarSmtEncodingRefusal {
    let clause = target.function_name().render_dotted();
    ScalarSmtEncodingRefusal::Unsupported(
        Refusal::OutOfFragment {
            form,
            locus: ExpressionLocus {
                clause,
                node,
                component: None,
            },
        }
        .into(),
    )
}
