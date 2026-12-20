// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-357: where a scalar node sits in a recompiled package. It reads the
//! checked nodes' preimages as JSON values to find the operation a node
//! applies and the nodes a function's body reaches; it encodes nothing and
//! computes no digest.

use filament_exact::{Bounds, Integer, NodeKey, Stop, StorageBudget};
use fsl_eval::context::EvalContext;
use fsl_semantics::check::{ApplicationTerm, LeafTerm, LiteralValue, MemberTerm, SemanticNode};

use filament_semantic_value::catalog::InternalFault;

use super::ReplayRefusal;
use super::ScalarIdentityMismatch;
use crate::scalar::{OperandIdentity, ScalarOperand, ScalarOperation};
use filament_semantic_value::declaration::EqualityOperator;

pub(crate) use fsl_replay_spine::execute::scalar_site::walk;

pub(crate) use walk::{applies, in_body};

/// [`check_operands`] over `node`'s own body, as the refusal the replay
/// settles.
pub(super) fn check_node_operands(
    node: &SemanticNode,
    application: &NodeKey,
    operation: &ScalarOperation,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let term = node.body().application_term().ok_or_else(|| {
        ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "a-checked-application-node-has-an-application-body",
        ))
    })?;
    check_operands(term, application, operation, ctx.bounds(), ctx.builder())
        .map_err(|stop| super::stop_refusal(ctx, stop))?
        .map_err(|mismatch| ReplayRefusal::ScalarIdentity(Box::new(mismatch)))
}

/// The leaf `argument` is, when it is a bare leaf.
fn leaf_of(argument: &MemberTerm) -> Option<&LeafTerm> {
    match argument {
        MemberTerm::Leaf(leaf) => Some(leaf),
        MemberTerm::Group(_) | MemberTerm::Binding(_) => None,
    }
}

/// The node a leaf references, when it is a reference.
fn referenced(leaf: &LeafTerm) -> Option<NodeKey> {
    match leaf {
        LeafTerm::Reference { target } => target.admitted().cloned(),
        LeafTerm::Literal { .. } | LeafTerm::DependencyReference { .. } => None,
    }
}

/// The integer an inline integer literal leaf holds.
fn integer_literal(leaf: &LeafTerm) -> Option<&Integer> {
    match leaf {
        LeafTerm::Literal {
            value: LiteralValue::Integer(value),
            ..
        } => Some(value),
        _ => None,
    }
}

/// Whether `term`, an application node's body, carries the operands the
/// claim names, position by position (FR-357-AC-17): the same number of
/// arguments; for a `GraphChild` the argument is a reference to that node;
/// for an `InlineLiteral` the argument is an inline integer literal, whose
/// value is the operand's value and whose singleton range is the operand's.
/// The outer error is a stop of the caller's bounds while a mismatched
/// literal was rendered.
pub(crate) fn check_operands(
    term: &ApplicationTerm,
    application: &NodeKey,
    operation: &ScalarOperation,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<(), ScalarIdentityMismatch>, Stop> {
    let (first, second) = operation.operands();
    let claimed: Vec<&ScalarOperand> = std::iter::once(first).chain(second).collect();
    let arguments = &term.arguments;
    if arguments.len() != claimed.len() {
        return Ok(Err(ScalarIdentityMismatch::OperandCount {
            node: application.clone(),
            claimed: claimed.len(),
            found: arguments.len(),
        }));
    }
    for (position, (operand, argument)) in claimed.into_iter().zip(arguments).enumerate() {
        let leaf = leaf_of(argument);
        match &operand.identity {
            OperandIdentity::GraphChild(node) => {
                let found = leaf.and_then(referenced);
                if found.as_ref() != Some(node) {
                    return Ok(Err(ScalarIdentityMismatch::OperandChild {
                        node: application.clone(),
                        position,
                        claimed: Box::new(node.clone()),
                        found: found.map(Box::new),
                    }));
                }
            }
            OperandIdentity::InlineLiteral => {
                let Some(found) = leaf.and_then(integer_literal) else {
                    return Ok(Err(ScalarIdentityMismatch::NotInlineLiteral {
                        node: application.clone(),
                        position,
                    }));
                };
                // A literal ranges over exactly its value.
                let point = Integer::from(operand.value);
                if found != &point
                    || operand.range.lower() != &point
                    || operand.range.upper() != &point
                {
                    let found = found.to_decimal_text(bounds, storage)?;
                    return Ok(Err(ScalarIdentityMismatch::LiteralValue {
                        node: application.clone(),
                        position,
                        found: found.as_str().to_owned(),
                    }));
                }
            }
        }
    }
    Ok(Ok(()))
}

/// The equality operator `node` applies, when its body's operation is a
/// catalog `filament.op.<family>.eq` or `filament.op.<family>.ne` (FSpec FR-149's
/// `=` and `!=`).
#[ix_trace_rs::string_edge]
pub(crate) fn equality_operator(node: &SemanticNode) -> Option<EqualityOperator> {
    let identity = node.body().application_term()?.operation.identity();
    let (_, suffix) = identity.strip_prefix("filament.op.")?.rsplit_once('.')?;
    match suffix {
        "eq" => Some(EqualityOperator::Equal),
        "ne" => Some(EqualityOperator::NotEqual),
        _ => None,
    }
}

/// FR-358: the identity of each argument of the application `node`, in
/// position order: a reference is a `GraphChild`, an inline integer literal
/// an `InlineLiteral`. The composite arm names exactly two operands.
pub(crate) fn operand_identities(
    node: &SemanticNode,
    application: &NodeKey,
) -> Result<Vec<OperandIdentity>, ScalarIdentityMismatch> {
    let fault = || ScalarIdentityMismatch::OperandCount {
        node: application.clone(),
        claimed: 2,
        found: 0,
    };
    let term = node.body().application_term().ok_or_else(fault)?;
    if term.arguments.len() != 2 {
        return Err(ScalarIdentityMismatch::OperandCount {
            node: application.clone(),
            claimed: 2,
            found: term.arguments.len(),
        });
    }
    term.arguments
        .iter()
        .enumerate()
        .map(|(position, argument)| {
            let leaf = leaf_of(argument);
            if let Some(target) = leaf.and_then(referenced) {
                Ok(OperandIdentity::GraphChild(target))
            } else if leaf.and_then(integer_literal).is_some() {
                Ok(OperandIdentity::InlineLiteral)
            } else {
                Err(ScalarIdentityMismatch::NotInlineLiteral {
                    node: application.clone(),
                    position,
                })
            }
        })
        .collect()
}
