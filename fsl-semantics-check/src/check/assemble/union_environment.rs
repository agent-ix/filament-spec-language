// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reattach original verified union members during environment admission.

use std::collections::BTreeMap;

use filament_exact::Cancel;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, DeclarationCause, EnvironmentFailure,
    ObjectTypeDeclaration, TypeEnvironment, TypeEnvironmentLimits, UnionMemberDeclaration,
};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::{admit_types, environment_cause, AssemblyError, AssemblyRefusal};

/// Re-admit package types with their original union bindings and units.
#[implements("FR-940-AC-66", "FR-940-AC-67", "FR-1012-AC-20")]
pub(super) fn readmit_package_environment(
    composites: BTreeMap<filament_exact::NodeKey, CompositeDeclaration>,
    objects: BTreeMap<filament_exact::EffectiveId, ObjectTypeDeclaration>,
    spans: &BTreeMap<String, Span>,
    limits: TypeEnvironmentLimits,
    cancel: &Cancel,
    existing: &TypeEnvironment,
) -> Result<TypeEnvironment, AssemblyRefusal> {
    use filament_semantic_value::declaration::AdmissionWorkError;

    admit_with_original_union_keys(
        composites.into_values().collect(),
        Some(cancel),
        &mut (),
        |_, _, _| Ok(()),
        |_, declarations| {
            admit_types(
                declarations,
                &objects.into_values().collect::<Vec<_>>(),
                spans,
                limits,
                cancel,
            )
            .map(|admitted| admitted.types)
        },
    )
    .map(|types| types.with_units(existing.units().clone()))
    .map_err(|failure| match failure {
        AdmissionWorkError::Caller(failure) => failure,
        AdmissionWorkError::Environment(failure) => {
            let span = match &failure {
                EnvironmentFailure::Refused(refused) => spans.get(&refused.declaration).copied(),
                _ => None,
            }
            .unwrap_or(Span { start: 0, end: 0 });
            AssemblyRefusal::one(AssemblyError {
                span,
                cause: environment_cause(failure),
            })
        }
    })
}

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
