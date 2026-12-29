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

/// Additional live storage retained on behalf of omitted source layers.
/// Returning None preserves the queue. This screen never issues a stop.
#[implements("FR-741-AC-15", "FR-741-AC-18")]
pub(super) fn funding(
    horizon: u64,
    before: u64,
    owner: &filament_exact::StorageBudget,
    root_bytes: usize,
    fault_bytes: usize,
) -> Option<u64> {
    use std::mem::size_of;
    if horizon > 1_000 || fault_bytes > root_bytes {
        return None;
    }
    // The first expansion retains four edge labels, two new model keys
    // and both readings. A repetition of that exact source and those
    // same draws adds just one new monitor key and no new reading.
    let retained = owner
        .live()
        .checked_sub(before)?
        .checked_mul(horizon.saturating_sub(1))?;
    let high = owner.peak_live();
    let sweep = if horizon >= 2 {
        // The sole receiver has the same two direct scalar fields. Both
        // disabled guards are prefixes of the healthy guard walk. The
        // healthy relation also funded two actions, their postconditions,
        // probabilities and rewards. Allow its entire peak again for the
        // disabled walk, stutter and zero rewards, plus both sweep keys.
        let copies = fault_bytes
            .checked_mul(2)?
            .checked_add(size_of::<Vec<u8>>())?
            .checked_add(size_of::<super::Swept>())?;
        high.checked_add(u64::try_from(copies).ok()?)?
    } else {
        0
    };
    #[cfg(feature = "test-support")]
    let sweep = sweep.checked_add(super::super::SWEEP_WORKSPACE.get())?;
    // Each fixed half coefficient is at most 25 bits. The unreduced
    // double-width operation and the final small threshold fit in this
    // many 64-bit words, including two carry words. One stored rational
    // per state has two parts. Allow two further parts for capacity
    // rounding, plus its box, topology, policy and terminal slots.
    let words = horizon.checked_mul(50)?.checked_add(128)?.div_ceil(64) + 2;
    let block = words.checked_mul(8)?;
    let slots = size_of::<filament_exact::Rational>()
        + size_of::<Option<filament_exact::StorageLease>>()
        + size_of::<super::Q>()
        + size_of::<Option<usize>>()
        + 8 * size_of::<usize>();
    let values = block
        .checked_mul(4)?
        .checked_add(u64::try_from(slots).ok()?)?
        .checked_mul(horizon + 2)?;
    // Only one Exact operation is active. Cross-cancellation uses the
    // short-coefficient path. A nonzero prefix either copies or doubles
    // the identical half term. Leave separate space for operand copies,
    // both cross pairs, gcd/division, multiply scratch and final reduction.
    // Per call, two cross pairs each need a gcd and up to two
    // divisions. The product needs two multiplies, doubling one divide
    // and a copy. Normalization needs a gcd and two divisions. Allow an
    // additional operation per input/output part and one spare group per
    // operand for conversion. Each group can fit two input blocks, three
    // normalized-division blocks, a result, two carry blocks and eight
    // multiplication scratch blocks (mul_scratch halves both lengths or
    // recurses on the shorter one). This is an admission ceiling, not a
    // synthetic charge or authority to report a stop.
    let cross_pairs = 2 * (1 + 2);
    let product_and_double = 2 + 2;
    let normalization = 1 + 2;
    let copies_and_conversion = 2 * 6 + 6;
    let groups = cross_pairs + product_and_double + normalization + copies_and_conversion;
    let scratch = block.checked_mul(groups * 16)?;
    let total = high
        .checked_add(retained)?
        .checked_add(sweep)?
        .checked_add(values)?
        .checked_add(scratch)?;
    (total <= owner.bound()).then_some(retained)
}
