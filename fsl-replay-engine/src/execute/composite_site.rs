// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-358 steps 2 and 3: where a claimed equality node sits in the
//! recompiled package, and what its two operands are.
//!
//! Each operand is a parameter reference or a literal. The node is found in
//! the selected function's checked body by the source location its
//! occurrence records, so the operands' kinds and a literal's value come from
//! the checked body itself: a literal operand's value is the closed
//! subexpression, evaluated.

use filament_checked::node::NodeKind;
use filament_checked::CheckedNode;
use filament_eval::FamilyOutcome;
use filament_exact::NodeKey;
use filament_exact::Origin as BodyKey;
use filament_exact::{Outcome, Stop, Value, ValueType};
use filament_semantic_value::declaration::EqualityOperator;
use filament_semantic_value::location::ExpressionOwner as BodyOrigin;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::value::evaluate_closed_with_frame;

use super::refusal::fault;
use super::scalar_site::{equality_operator, in_body};
use super::ScalarIdentityMismatch;
use super::{lookup, Recompiled, ReplayRefusal};
use fsl_foundation::QualifiedName;
use fsl_replay_spine::spine::call_site::value_identity::callable_parameter_keys;

/// One operand of the claimed equality.
pub(crate) enum Operand {
    /// A reference to a parameter of the enclosing function.
    Parameter {
        /// The parameter's node id.
        node: NodeKey,
        /// The parameter's declared type.
        value_type: ValueType,
    },
    /// A literal: its type and its value in the recompiled package.
    Literal {
        /// The operand's checked type.
        value_type: ValueType,
        /// The literal's value.
        value: Value,
    },
}

impl Operand {
    /// The operand's declared type: a parameter's declared type, or a
    /// literal's checked type.
    pub(crate) fn value_type(&self) -> &ValueType {
        match self {
            Self::Parameter { value_type, .. } | Self::Literal { value_type, .. } => value_type,
        }
    }
}

/// The claimed node: its occurrence key and its two operands.
pub(crate) struct Site {
    pub(crate) occurrence: OccurrenceKey,
    pub(crate) operands: [Operand; 2],
}

/// Locate the equality `operator` at `node` in the body of `function`
/// (FR-358 step 2) and read its operands (step 3).
pub(crate) fn locate(
    compiled: &Recompiled,
    function: &QualifiedName,
    node: &NodeKey,
    occurrence: &BodyKey,
    operator: EqualityOperator,
    ctx: &mut EvalContext<'_>,
) -> Result<Site, ReplayRefusal> {
    let package_name = compiled.package.clone();
    let mismatch = |cause: ScalarIdentityMismatch| ReplayRefusal::ScalarIdentity(Box::new(cause));
    let (segment, callable) = lookup(compiled.own(), function)?;
    let package = compiled.checked.package();
    let graph = package.checker_record().semantic_graph();
    let semantic = graph.node(node.clone()).ok_or_else(|| {
        mismatch(ScalarIdentityMismatch::Node {
            node: node.clone(),
            package: package_name.clone(),
        })
    })?;
    if !in_body(graph, callable.identity(), semantic.key()) {
        return Err(mismatch(ScalarIdentityMismatch::Function {
            node: node.clone(),
            function: function.clone(),
            package: package_name.clone(),
        }));
    }
    if equality_operator(semantic) != Some(operator) {
        return Err(mismatch(ScalarIdentityMismatch::Equality {
            node: node.clone(),
            operator,
            package: package_name.clone(),
        }));
    }
    // The claimed occurrence must be one of this node in this function's
    // body: a node shared by two occurrences is two obligations.
    let refused = || {
        mismatch(ScalarIdentityMismatch::Occurrence {
            node: node.clone(),
            occurrence: occurrence.clone(),
        })
    };
    let location = package
        .checked()
        .occurrences()
        .resolve(&semantic.key().clone(), occurrence)
        .filter(|location| match &location.origin {
            BodyOrigin::Body { function, .. } => function == segment.as_str(),
            BodyOrigin::Measure { .. }
            | BodyOrigin::Expression
            | BodyOrigin::TypeDeclaration { .. }
            | BodyOrigin::StateClause { .. }
            | BodyOrigin::ModelOperationClause { .. }
            | BodyOrigin::ProtocolAttempt { .. } => false,
        })
        .cloned()
        .ok_or_else(refused)?;
    let state = package
        .checked()
        .functions()
        .function_by_identity(&callable.identity().clone())
        .ok_or_else(|| fault("function-identity-has-a-checked-body"))?;
    let (left, right) = equality_operands(state.body(), &location)
        .ok_or_else(|| fault("claimed-node-has-a-checked-twin"))?;
    let parameters = callable_parameter_keys(package, &callable).map_err(ReplayRefusal::Fault)?;
    let mut operand =
        |position: usize, checked: CheckedNode<'_>| -> Result<Operand, ReplayRefusal> {
            let refused = || {
                mismatch(ScalarIdentityMismatch::Operand {
                    node: node.clone(),
                    position,
                    package: package_name.clone(),
                })
            };
            if let NodeKind::Local(slot) = checked.kind() {
                let (_, value_type) = callable.parameters().get(*slot).ok_or_else(refused)?;
                let key = parameters
                    .get(*slot)
                    .ok_or_else(|| fault("parameter-slot-has-a-node"))?;
                let value_type = value_type
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(|stop| super::stop_refusal(ctx, stop))?;
                return Ok(Operand::Parameter {
                    node: key.clone(),
                    value_type,
                });
            }
            if reads_a_local(checked) {
                return Err(refused());
            }
            let evaluation = evaluate_closed_with_frame(
                package,
                checked,
                state.slots(),
                Vec::new(),
                state.formed_units(),
                ctx,
            )
            .map_err(ReplayRefusal::Fault)?;
            let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
                return Err(fault("literal-operand-evaluates-to-a-value"));
            };
            let value = match outcome {
                Outcome::Completed(value) => value,
                Outcome::Stopped(Stop::Semantic(_)) => {
                    return Err(fault("literal-operand-evaluates-to-a-value"))
                }
                Outcome::Stopped(stop) => return Err(super::stop_refusal(ctx, stop)),
            };
            let value_type = checked
                .value_type()
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| super::stop_refusal(ctx, stop))?;
            Ok(Operand::Literal { value_type, value })
        };
    Ok(Site {
        occurrence: OccurrenceKey::new(node.clone(), occurrence.clone()),
        operands: [operand(0, left)?, operand(1, right)?],
    })
}

/// The two operand nodes of the equality at `location` in `body`, found by a
/// walk on an explicit stack.
fn equality_operands<'a>(
    body: CheckedNode<'a>,
    location: &filament_semantic_value::location::ExpressionLocation,
) -> Option<(CheckedNode<'a>, CheckedNode<'a>)> {
    let mut pending = vec![body];
    while let Some(node) = pending.pop() {
        if node.location() == location {
            if let NodeKind::Equality(_, _, left, right) = node.kind() {
                return Some((node.at(*left), node.at(*right)));
            }
        }
        pending.extend(node.children());
    }
    None
}

/// Whether the subexpression at `node` reads a local, so it is no closed
/// literal.
fn reads_a_local(node: CheckedNode<'_>) -> bool {
    let mut pending = vec![node];
    while let Some(node) = pending.pop() {
        if let NodeKind::Local(_) = node.kind() {
            return true;
        }
        pending.extend(node.children());
    }
    false
}
