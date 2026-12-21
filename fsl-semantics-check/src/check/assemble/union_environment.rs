// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reattach original verified union members during environment admission.

use std::collections::BTreeMap;

use filament_exact::{
    length_amount, Bounds, Identifier, NodeKey, PhysicalStop, Stop, StorageBudget, StorageLease,
};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, DeclarationCause, EnvironmentError, EnvironmentFailure,
    InvalidDeclaration, ObjectTypeDeclaration, TypeEnvironment, TypeEnvironmentLimits,
    UnionMemberDeclaration,
};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::{admit_types, AdmittedTypes, AssemblyCause, AssemblyError, AssemblyRefusal};

/// Why re-admitting a package's types produced no environment: assembly's own
/// refusal of a declaration, or the kernel's environment error.
enum Readmission {
    Assembly(AssemblyRefusal),
    Environment(EnvironmentError),
}

impl From<EnvironmentError> for Readmission {
    fn from(error: EnvironmentError) -> Self {
        Self::Environment(error)
    }
}

/// Re-admit package types with their original union bindings and units.
#[implements("FR-940-AC-66", "FR-940-AC-67", "FR-1012-AC-20")]
pub(super) fn readmit_package_environment(
    composites: BTreeMap<NodeKey, CompositeDeclaration>,
    objects: BTreeMap<filament_exact::EffectiveId, ObjectTypeDeclaration>,
    spans: &BTreeMap<String, Span>,
    limits: TypeEnvironmentLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
    existing: &TypeEnvironment,
) -> Result<TypeEnvironment, AssemblyRefusal> {
    let objects = objects.into_values().collect::<Vec<_>>();
    let units = existing
        .units()
        .checked_copy(bounds, storage)
        .map_err(|stop| super::stopped(Span { start: 0, end: 0 }, stop))?;
    admit_with_original_union_keys(
        composites.into_values().collect(),
        bounds,
        storage,
        |declarations| {
            admit_types(declarations, &objects, spans, limits, bounds, storage)
                .map(|AdmittedTypes { types, .. }| types)
                .map_err(Readmission::Assembly)
        },
    )
    .map(|types| types.with_units(units))
    .map_err(|failure| match failure {
        Readmission::Assembly(refusal) => refusal,
        Readmission::Environment(error) => {
            let span = match &error {
                EnvironmentError::Failure(EnvironmentFailure::Refused(refused)) => {
                    spans.get(&refused.declaration).copied()
                }
                _ => None,
            }
            .unwrap_or(Span { start: 0, end: 0 });
            AssemblyRefusal::one(AssemblyError {
                span,
                cause: AssemblyCause::from_environment(error),
            })
        }
    })
}

/// Grow `values` by `additional` after the storage owner admits the bytes,
/// holding the admission in `leases` until the work ends.
fn reserve<T>(
    values: &mut Vec<T>,
    additional: usize,
    storage: &StorageBudget,
    leases: &mut Vec<StorageLease>,
) -> Result<(), Stop> {
    let bytes = additional.saturating_mul(std::mem::size_of::<T>());
    leases
        .try_reserve(1)
        .map_err(|_| allocation(std::mem::size_of::<StorageLease>()))?;
    let lease = storage.reserve(length_amount(bytes))?;
    values
        .try_reserve_exact(additional)
        .map_err(|_| allocation(bytes))?;
    leases.push(lease);
    Ok(())
}

fn allocation(requested_bytes: usize) -> Stop {
    Stop::Physical(PhysicalStop::Allocation { requested_bytes })
}

/// Re-admit the original composite handles, then reattach verified union keys.
/// Checked package bindings can name a settled key distinct from the handle
/// used in member types. Topology is checked at the handle before installing
/// the authenticated final binding.
///
/// # Errors
/// The refusal or stop of the semantic-value admission, and the caller's own
/// error from `admit`, unchanged.
#[implements("FR-533-AC-5", "FR-1012-AC-20")]
pub fn admit_with_original_union_keys<E: From<EnvironmentError>>(
    mut declarations: Vec<CompositeDeclaration>,
    bounds: &Bounds,
    storage: &StorageBudget,
    admit: impl FnOnce(Vec<CompositeDeclaration>) -> Result<TypeEnvironment, E>,
) -> Result<TypeEnvironment, E> {
    let mut seals = Vec::new();
    let mut leases = Vec::new();
    for declaration in &mut declarations {
        bounds.poll().map_err(EnvironmentError::from)?;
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
        let malformed = || {
            EnvironmentError::from(EnvironmentFailure::Refused(InvalidDeclaration {
                declaration: declaration.name().to_owned(),
                cause: DeclarationCause::Type(filament_exact::IllTypedCause::TypeMismatch),
            }))
        };
        let mut resolved = Vec::new();
        let mut bindings = Vec::new();
        reserve(&mut resolved, members.len(), storage, &mut leases)
            .map_err(EnvironmentError::from)?;
        reserve(&mut bindings, members.len(), storage, &mut leases)
            .map_err(EnvironmentError::from)?;
        reserve(&mut seals, 1, storage, &mut leases).map_err(EnvironmentError::from)?;
        for member in members {
            bounds.poll().map_err(EnvironmentError::from)?;
            let binding = member.member().ok_or_else(&malformed)?;
            let name = Identifier::construct(member.identifier().to_owned(), bounds, storage)
                .map_err(EnvironmentError::from)?;
            let mut positions = Vec::new();
            reserve(
                &mut positions,
                member.positions().len(),
                storage,
                &mut leases,
            )
            .map_err(EnvironmentError::from)?;
            for position in member.positions() {
                positions.push(
                    position
                        .checked_copy(bounds, storage)
                        .map_err(EnvironmentError::from)?,
                );
            }
            resolved.push(UnionMemberDeclaration::resolved(name, positions));
            bindings.push(binding.clone());
        }
        seals.push((handle.clone(), final_key.clone(), bindings));
        *declaration =
            CompositeDeclaration::new(handle, declaration.name(), CompositeShape::Union(resolved));
    }
    let mut types = admit(declarations)?;
    for (handle, final_key, members) in seals {
        bounds.poll().map_err(EnvironmentError::from)?;
        types.seal_union_verified(handle, final_key, members, bounds, storage)?;
    }
    Ok(types)
}
