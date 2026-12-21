// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded copies of type-environment declarations.
//!
//! The semantic-value declarations own value types that have no unbounded
//! clone, so a declaration the checker admits more than once is copied under
//! the invocation's bounds and storage.

use filament_exact::{Bounds, Identifier, PhysicalStop, Stop, StorageBudget};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, ObjectTypeDeclaration,
    UnionMemberDeclaration,
};

fn vector<T>(count: usize) -> Result<Vec<T>, Stop> {
    let mut values = Vec::new();
    values.try_reserve_exact(count).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: count.saturating_mul(std::mem::size_of::<T>()),
        })
    })?;
    Ok(values)
}

/// A bounded copy of `values`, each type copied under `bounds` and `storage`.
pub(crate) fn value_types(
    values: &[filament_exact::ValueType],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<filament_exact::ValueType>, Stop> {
    let mut copy = vector(values.len())?;
    for value in values {
        copy.push(value.checked_copy(bounds, storage)?);
    }
    Ok(copy)
}

/// A bounded copy of the named types `parameters`, in order.
pub(crate) fn parameters(
    parameters: &[(String, filament_exact::ValueType)],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<(String, filament_exact::ValueType)>, Stop> {
    let mut copy = vector(parameters.len())?;
    for (name, value_type) in parameters {
        copy.push((name.clone(), value_type.checked_copy(bounds, storage)?));
    }
    Ok(copy)
}

/// A bounded copy of one field declaration.
pub(crate) fn field(
    field: &FieldDeclaration,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<FieldDeclaration, Stop> {
    let copy = FieldDeclaration::new(
        field.name(),
        field.value_type().checked_copy(bounds, storage)?,
        field.presence(),
    );
    Ok(match field.redefines() {
        Some(target) => copy.with_redefines(target.clone()),
        None => copy,
    })
}

/// A bounded copy of `fields`.
pub(crate) fn fields(
    fields: &[FieldDeclaration],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<FieldDeclaration>, Stop> {
    let mut copy = vector(fields.len())?;
    for declared in fields {
        copy.push(field(declared, bounds, storage)?);
    }
    Ok(copy)
}

fn union_member(
    member: &UnionMemberDeclaration,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UnionMemberDeclaration, Stop> {
    let positions = value_types(member.positions(), bounds, storage)?;
    Ok(match member.member() {
        Some(verified) => UnionMemberDeclaration::from_verified(verified.clone(), positions),
        None => UnionMemberDeclaration::resolved(
            Identifier::construct(member.identifier().to_owned(), bounds, storage)?,
            positions,
        ),
    })
}

/// A bounded copy of one composite declaration.
pub(crate) fn composite(
    declaration: &CompositeDeclaration,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CompositeDeclaration, Stop> {
    let shape = match declaration.shape() {
        CompositeShape::Record(declared) => {
            CompositeShape::Record(fields(declared, bounds, storage)?)
        }
        CompositeShape::Tuple(positions) => {
            CompositeShape::Tuple(value_types(positions, bounds, storage)?)
        }
        CompositeShape::Union(members) => {
            let mut copy = vector(members.len())?;
            for member in members {
                copy.push(union_member(member, bounds, storage)?);
            }
            CompositeShape::Union(copy)
        }
    };
    Ok(
        CompositeDeclaration::new(declaration.key(), declaration.name(), shape)
            .with_supertypes(declaration.supertypes().to_vec()),
    )
}

/// A bounded copy of `declarations`.
pub(crate) fn composites(
    declarations: &[CompositeDeclaration],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<CompositeDeclaration>, Stop> {
    let mut copy = vector(declarations.len())?;
    for declaration in declarations {
        copy.push(composite(declaration, bounds, storage)?);
    }
    Ok(copy)
}

/// A bounded copy of one object-type declaration.
pub(crate) fn object(
    declaration: &ObjectTypeDeclaration,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ObjectTypeDeclaration, Stop> {
    Ok(ObjectTypeDeclaration::new(
        declaration.key(),
        declaration.name(),
        fields(declaration.attributes(), bounds, storage)?,
    )
    .with_supertypes(declaration.supertypes().to_vec()))
}

/// A bounded copy of `declarations`.
pub(crate) fn objects(
    declarations: &[ObjectTypeDeclaration],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<ObjectTypeDeclaration>, Stop> {
    let mut copy = vector(declarations.len())?;
    for declaration in declarations {
        copy.push(object(declaration, bounds, storage)?);
    }
    Ok(copy)
}

/// A bounded copy of the model operation `declaration`: its parameter and
/// result types copied under `bounds` and `storage`, its effect, optional
/// parameters and clock places kept.
pub(crate) fn operation(
    declaration: &filament_checked::model::operation::OperationDeclaration,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_checked::model::operation::OperationDeclaration, Stop> {
    use filament_checked::construct;
    let mut parameters = vector(declaration.parameters().len())?;
    let mut optional = vector(declaration.parameters().len())?;
    for (index, (name, value_type)) in declaration.parameters().iter().enumerate() {
        parameters.push((name.clone(), value_type.checked_copy(bounds, storage)?));
        optional.push(declaration.parameter_is_optional(index));
    }
    let result = declaration
        .result()
        .map(|value_type| value_type.checked_copy(bounds, storage))
        .transpose()?;
    let copy = construct::operation_declaration(
        declaration.name(),
        parameters,
        result,
        declaration.effect().clone(),
    );
    let copy = construct::operation_declaration_with_optional_parameters(copy, &optional);
    Ok(construct::operation_declaration_with_clocks(
        copy,
        declaration.clock_parameters().to_vec(),
        declaration.clock_result(),
    ))
}

/// A bounded copy of the clause operation `operation`: its declaring type
/// kept and its declaration copied as [`operation`] copies it.
pub(crate) fn clause_operation(
    operation: &filament_checked::model::operation::ClauseOperation,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<filament_checked::model::operation::ClauseOperation, Stop> {
    Ok(filament_checked::construct::clause_operation(
        operation.declaring().clone(),
        self::operation(operation.declaration(), bounds, storage)?,
    ))
}
