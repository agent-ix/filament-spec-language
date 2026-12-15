// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked argument identity for source and package match conjuncts.

use super::{ArgumentRead, EffectiveId, Identifier, OperationKey, StateModel, StepRead, ValueType};
use filament_checked::key::DeclarationKey;
use filament_checked::model::operation::{OperationDeclaration, OperationTable};
use filament_semantic_value::declaration::TypeEnvironment;
use ix_trace_rs::implements;

type Charge<'a, E> = dyn FnMut(usize, usize) -> Result<(), E> + 'a;
type Candidate<'a> = (&'a EffectiveId, &'a OperationDeclaration);

#[cfg(test)]
mod tests;

/// The caller selects the unique parameter on the resolved declaration.
/// Its index and payload come from that same declaration on both routes.
#[implements("FR-172-AC-7", "FR-940-AC-84")]
pub(super) fn read(
    trace: String,
    operation: OperationKey,
    index: usize,
    declaration: &OperationDeclaration,
) -> StepRead {
    let (parameter, payload) = &declaration.parameters()[index];
    StepRead::Argument(Box::new(filament_checked::construct::argument_read(
        trace,
        operation,
        parameter.clone(),
        index,
        payload.clone(),
    )))
}

/// Resolve a package slot against the selected identity and admitted operation
/// table. A missing, ambiguous or inconsistent join returns `None`.
///
/// # Errors
/// Preserves the reader's first denied reservation.
#[implements("FR-940-AC-84")]
pub fn package_argument_read<E>(
    (model, types, operations): (&StateModel, &TypeEnvironment, &OperationTable),
    (written, owner): (&DeclarationKey, &EffectiveId),
    trace: String,
    operation: &str,
    parameter: &str,
    payload: &ValueType,
    charge: &mut Charge<'_, E>,
) -> Result<Option<StepRead>, E> {
    let mut work = |units: u64| charge(usize::try_from(units).unwrap_or(usize::MAX), 0);
    let Some(actual) = model.type_identity_with_work(written, &mut work)? else {
        return Ok(None);
    };
    if !StateModel::reference_identity_equal_with_work(owner, actual, &mut work)? {
        return Ok(None);
    }
    let Some((declaring, declaration)) = resolve(types, operations, actual, operation, charge)?
    else {
        return Ok(None);
    };
    let Some(key) = model.declaration_key_with_work(declaring, &mut |units| {
        charge(usize::try_from(units).unwrap_or(usize::MAX), 0)
    })?
    else {
        return Ok(None);
    };
    let mut selected = None;
    for (index, (name, ty)) in declaration.parameters().iter().enumerate() {
        charge(1 + name.len().min(parameter.len()), 0)?;
        if name == parameter && selected.replace((index, ty)).is_some() {
            return Ok(None);
        }
    }
    let Some((index, declared)) = selected else {
        return Ok(None);
    };
    if !same_payload(declared, payload, charge)? {
        return Ok(None);
    }
    let bytes = key
        .package
        .len()
        .saturating_add(key.node.len())
        .saturating_add(operation.len())
        .saturating_add(parameter.len());
    charge(bytes, bytes.saturating_add(size_of::<ArgumentRead>()))?;
    let Ok(operation) = Identifier::new(operation) else {
        return Ok(None);
    };
    Ok(Some(read(
        trace,
        OperationKey {
            declaring: key.clone(),
            operation,
        },
        index,
        declaration,
    )))
}

/// The provider's `OperationTable::resolve` does not accept a work hook.
/// Enumerate the same candidates via declared_by on each admitted object.
/// A candidate is hidden exactly when another declaring type conforms to it.
/// Two unhidden declarations, even on the same type, are ambiguous.
#[implements("FR-940-AC-84")]
fn resolve<'a, E>(
    types: &'a TypeEnvironment,
    operations: &'a OperationTable,
    owner: &EffectiveId,
    name: &str,
    charge: &mut Charge<'_, E>,
) -> Result<Option<Candidate<'a>>, E> {
    let mut candidates = Vec::new();
    fund_identity(owner, charge)?;
    if types.object_type(owner.clone()).is_none() {
        return Ok(None);
    }
    for object in types.object_types() {
        charge(1, 0)?;
        let key = object.key_ref();
        if !types.conforms_with_work_ref(owner, key, &mut || charge(1, 0))? {
            continue;
        }
        fund_identity(key, charge)?;
        for operation in operations.declared_by(key.clone()) {
            charge(1 + name.len().min(operation.name().len()), 0)?;
            if operation.name() == name {
                if candidates.len() == candidates.capacity() {
                    let additional = candidates.capacity().max(1);
                    charge(
                        additional,
                        additional.saturating_mul(size_of::<Candidate<'_>>()),
                    )?;
                    candidates.reserve_exact(additional);
                }
                candidates.push((key, operation));
            }
        }
    }
    let mut selected = None;
    'candidate: for &(declaring, operation) in &candidates {
        for &(other, _) in &candidates {
            charge(1, 0)?;
            if !StateModel::reference_identity_equal_with_work(other, declaring, &mut |units| {
                charge(usize::try_from(units).unwrap_or(usize::MAX), 0)
            })? && types.conforms_with_work_ref(other, declaring, &mut || charge(1, 0))?
            {
                continue 'candidate;
            }
        }
        if selected.replace((declaring, operation)).is_some() {
            return Ok(None);
        }
    }
    Ok(selected)
}

/// The provider's lookup APIs consume a full effective identity by value.
#[implements("FR-940-AC-84")]
fn fund_identity<E>(id: &EffectiveId, charge: &mut Charge<'_, E>) -> Result<(), E> {
    charge(1, size_of_val(id.owner_chain()))?;
    for row in id.owner_chain() {
        let bytes = row.package().len().saturating_add(row.node().len());
        charge(1usize.saturating_add(bytes), bytes)?;
    }
    Ok(())
}

/// Compare the exact payload (including every nested Option) without invoking
/// unbounded recursive type equality on a malformed declaration.
#[implements("FR-940-AC-84")]
fn same_payload<E>(
    mut declared: &ValueType,
    mut projected: &ValueType,
    charge: &mut Charge<'_, E>,
) -> Result<bool, E> {
    loop {
        charge(1, 0)?;
        match (declared, projected) {
            (ValueType::Option(a), ValueType::Option(b)) => {
                declared = a;
                projected = b;
            }
            (ValueType::Option(_), _) | (_, ValueType::Option(_)) => return Ok(false),
            (ValueType::Reference(a), ValueType::Reference(b)) => {
                fund_identity(a, charge)?;
                return StateModel::reference_identity_equal_with_work(a, b, &mut |units| {
                    charge(usize::try_from(units).unwrap_or(usize::MAX), 0)
                });
            }
            (ValueType::Int(a), ValueType::Int(b)) => {
                for endpoint in [a.lower(), a.upper(), b.lower(), b.upper()] {
                    let bytes = usize::try_from(endpoint.magnitude_bits().div_ceil(64))
                        .unwrap_or(usize::MAX)
                        .saturating_mul(8);
                    charge(bytes, bytes)?;
                }
                return Ok(a == b);
            }
            _ => {
                return Ok(filament_checked::model::hyper::decodable_argument(declared)
                    && declared == projected)
            }
        }
    }
}
