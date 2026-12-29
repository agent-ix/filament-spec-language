// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked source subset for the stationary survival experiment.

use super::ProductRequest;
use filament_checked::model::probabilistic::{Event, ProbForm};
use filament_checked::node::{Connective, OrderedKind};
use filament_checked::{CheckedNode, NodeKind};
use filament_exact::{Integer, OrderingOperator, Value, ValueType};
use filament_semantic_value::declaration::FieldRef;
use filament_semantic_value::temporal::StateClauseKind;
use ix_trace_rs::implements;

fn attribute(node: CheckedNode<'_>) -> Option<&FieldRef> {
    let NodeKind::Attribute {
        reference,
        field,
        optional: false,
        derefed: false,
    } = node.kind()
    else {
        return None;
    };
    matches!(node.at(*reference).kind(), NodeKind::Local(0)).then_some(field)
}

fn negated(node: CheckedNode<'_>) -> Option<&FieldRef> {
    let NodeKind::Not(child) = node.kind() else {
        return None;
    };
    let field = node.at(*child);
    (field.value_type() == &ValueType::Boolean).then(|| attribute(field))?
}

fn guard(node: CheckedNode<'_>) -> Option<(&FieldRef, &FieldRef, &Integer)> {
    let NodeKind::Connective(Connective::And, _, healthy, limit) = node.kind() else {
        return None;
    };
    let NodeKind::Order(OrderingOperator::Less, OrderedKind::Integers, field, constant) =
        node.at(*limit).kind()
    else {
        return None;
    };
    let NodeKind::Literal(literal) = node.at(*constant).kind() else {
        return None;
    };
    let Value::Integer(cap) = &literal.0 else {
        return None;
    };
    if cap.is_negative() || cap.magnitude_bits() > 63 {
        return None;
    }
    Some((
        negated(node.at(*healthy))?,
        attribute(node.at(*field))?,
        cap,
    ))
}

/// Reject unknown guards before even an ordered limit check can expand them.
#[doc(hidden)]
#[implements("FR-741-AC-17", "FR-741-AC-18")]
pub fn stationary_guard_admissible(request: &ProductRequest<'_>) -> bool {
    checked(request).is_some()
}

fn checked(request: &ProductRequest<'_>) -> Option<()> {
    let ProbForm::Probability {
        event:
            Event::Formula {
                formula,
                horizon,
                timed_horizon: None,
            },
        ..
    } = request.claim.form()
    else {
        return None;
    };
    // No outgoing guard is needed to prove closure at an endpoint.
    if *horizon < 2 {
        return Some(());
    }
    let simulation = &request.subject.simulation;
    let input = &simulation.input;
    let graph = input.source?.checked();
    let [universe] = simulation.universes.as_slice() else {
        return None;
    };
    if universe.keys.len() != 1
        || !input.time_sources.is_empty()
        || !input.timed_models.is_empty()
        || !graph.operation_clauses().is_empty()
        || formula.conditions().len() != 1
    {
        return None;
    }
    let flag = negated(formula.conditions().values().next()?.body()?.root())?;
    let object = input.types.object_type_ref(&flag.owner)?;
    if !object.supertypes().is_empty()
        || input.types.object_types().count() != 1
        || object.attributes().len() != 2
        || object
            .attributes()
            .iter()
            .any(|field| match field.value_type() {
                ValueType::Boolean => false,
                ValueType::Int(range) => {
                    range.lower().magnitude_bits() > 63 || range.upper().magnitude_bits() > 63
                }
                _ => true,
            })
    {
        return None;
    }
    let operations = input.operations.declared_by(flag.owner.clone());
    if operations.len() != 2
        || operations.iter().any(|op| {
            op.required_arity() != 1
                || !matches!(op.parameters(), [(_, ValueType::Boolean)])
                || op.result().is_some()
                || !op.clock_parameters().is_empty()
        })
    {
        return None;
    }
    let mut guards = graph
        .state_clauses()
        .iter()
        .filter(|c| c.kind() == StateClauseKind::Precondition);
    let mut expected = None;
    let mut first = None;
    for _ in 0..2 {
        let clause = guards.next()?;
        let operation = clause.operation()?;
        let name = operation.declaration().name();
        let parts = guard(clause.body().root())?;
        if clause.context() != &flag.owner
            || operation.declaring() != &flag.owner
            || !operations.iter().any(|op| op.name() == name)
            || first == Some(name)
            || parts.0 != flag
            || parts.1.owner != flag.owner
            || expected.is_some_and(|g| g != parts)
        {
            return None;
        }
        first = Some(name);
        expected = Some(parts);
    }
    guards.next().is_none().then_some(())
}
