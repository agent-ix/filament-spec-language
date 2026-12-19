// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned selection and construction of checked union values.

use super::bare_cursor::Cursor;
use super::frames::Frame;
use super::stop::{fault, Halt};
use filament_checked::node::NodeKind;
use filament_exact::{retain_composite, NodeKey, Value};
use fsl_foundation::exec::Exec;
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::stop::outcome_into_stop;

pub(super) fn construct(
    types: &TypeEnvironment,
    declaration: &NodeKey,
    member: usize,
    arguments: Vec<Value>,
    exec: &Exec<'_>,
) -> Result<Value, Halt> {
    let binding = match types
        .composite(declaration.clone())
        .map(|declared| declared.shape())
    {
        Some(CompositeShape::Union(members)) => members
            .get(member)
            .filter(|declared| declared.positions().len() == arguments.len())
            .and_then(|declared| declared.member()),
        _ => None,
    }
    .ok_or_else(|| fault("union-member-unresolved"))?;
    Ok(outcome_into_stop(retain_composite(
        filament_exact::UnionValue::from_admitted(binding.clone(), arguments),
        exec.bounds(),
        exec.storage().budget(),
    ))?)
}

pub(super) fn select<'a, C: Cursor<'a>>(
    types: &TypeEnvironment,
    node: C,
    scrutinee: Value,
    frame: &mut Frame,
) -> Result<C, Halt> {
    let NodeKind::Case {
        declaration, arms, ..
    } = node.kind()
    else {
        return Err(fault("evaluation-case-node-expected"));
    };
    let Value::Union(scrutinee) = scrutinee else {
        return Err(fault("case-scrutinee-union-expected"));
    };
    let (member, _) = types
        .union_member(declaration.clone(), scrutinee.variant().clone())
        .ok_or_else(|| fault("case-scrutinee-member-unresolved"))?;
    let arm = arms
        .iter()
        .find(|arm| arm.member == member)
        .ok_or_else(|| fault("case-arm-unmatched"))?;
    if arm.binders.len() != scrutinee.payload().len() {
        return Err(fault("case-arm-binder-arity"));
    }
    for (slot, value) in arm.binders.iter().zip(scrutinee.payload()) {
        frame.bind(*slot, value.clone()).map_err(Halt::from)?;
    }
    Ok(node.at(arm.body))
}
