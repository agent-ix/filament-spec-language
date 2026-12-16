// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reattach original verified union members during environment admission.

use filament_exact::Cancel;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, DeclarationCause, EnvironmentFailure, TypeEnvironment,
    UnionMemberDeclaration,
};
use ix_trace_rs::implements;

/// Re-admit the original composite handles, then reattach verified union keys.
/// Checked package bindings can name a settled key distinct from the handle
/// used in member types. Topology is checked at the handle before installing
/// the authenticated final binding.
///
/// # Errors
/// Preserves the caller's funding denial and the semantic-value refusal.
#[implements("FR-533-AC-5", "FR-1012-AC-20")]
pub fn admit_with_original_union_keys<B, E>(
    mut declarations: Vec<CompositeDeclaration>,
    cancel: Option<&Cancel>,
    budget: &mut B,
    mut before: impl FnMut(&mut B, &CompositeDeclaration, &[UnionMemberDeclaration]) -> Result<(), E>,
    admit: impl FnOnce(&mut B, Vec<CompositeDeclaration>) -> Result<TypeEnvironment, E>,
) -> Result<TypeEnvironment, filament_semantic_value::declaration::AdmissionWorkError<E>> {
    use filament_exact::Identifier;
    use filament_semantic_value::declaration::{
        AdmissionWorkError, InvalidDeclaration, StorageRequest, StorageUnit,
    };

    let mut seals = Vec::new();
    let reserve = |count| {
        AdmissionWorkError::Environment(EnvironmentFailure::Allocation(StorageRequest::new(
            count,
            StorageUnit::AdditionalElements,
        )))
    };
    let poll = || {
        use filament_semantic_value::declaration::{EnvironmentLimit, EnvironmentLimitKind};
        if cancel.is_some_and(Cancel::poll) {
            return Err(AdmissionWorkError::Environment(EnvironmentFailure::Limit(
                EnvironmentLimit::new(EnvironmentLimitKind::WorkUnits, 0, 1),
            )));
        }
        Ok(())
    };
    for declaration in &mut declarations {
        poll()?;
        let handle = declaration.key();
        let CompositeShape::Union(members) = declaration.shape() else {
            continue;
        };
        let Some(final_key) = members
            .first()
            .and_then(UnionMemberDeclaration::member)
            .map(|member| member.declaration())
            .filter(|key| *key != &handle)
        else {
            continue;
        };
        before(budget, declaration, members).map_err(AdmissionWorkError::Caller)?;
        let malformed = || {
            AdmissionWorkError::Environment(EnvironmentFailure::Refused(InvalidDeclaration {
                declaration: declaration.name().to_owned(),
                cause: DeclarationCause::Type(filament_exact::IllTypedCause::TypeMismatch),
            }))
        };
        let mut resolved = Vec::new();
        let mut bindings = Vec::new();
        resolved
            .try_reserve_exact(members.len())
            .map_err(|_| reserve(members.len()))?;
        bindings
            .try_reserve_exact(members.len())
            .map_err(|_| reserve(members.len()))?;
        seals.try_reserve(1).map_err(|_| reserve(1))?;
        for member in members {
            poll()?;
            let binding = member.member().ok_or_else(&malformed)?;
            let name = Identifier::new(member.identifier()).map_err(|_| malformed())?;
            resolved.push(UnionMemberDeclaration::resolved(
                name,
                member.positions().to_vec(),
            ));
            bindings.push(binding.clone());
        }
        seals.push((handle.clone(), final_key.clone(), bindings));
        *declaration =
            CompositeDeclaration::new(handle, declaration.name(), CompositeShape::Union(resolved));
    }
    let mut types = admit(budget, declarations).map_err(AdmissionWorkError::Caller)?;
    for (handle, final_key, members) in seals {
        poll()?;
        types
            .seal_union_verified(handle, final_key, members)
            .map_err(AdmissionWorkError::Environment)?;
    }
    Ok(types)
}
