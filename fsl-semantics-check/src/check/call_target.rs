// SPDX-License-Identifier: AGPL-3.0-or-later
//! The S3 call-target seam (FR-317, ADR-012 §16.2): the one place an
//! `Expression::Call` or `Expression::Name` is resolved to its target.
//!
//! A qualified reference `q::m` has as candidates the declared unions,
//! declared enums and import aliases named `q` that have a member `m`. This
//! module counts them and refuses more than one; with exactly one union
//! candidate the target is a [`UnionMember`], whose check the `SumCase`
//! family owns; every other reference keeps `Value`'s existing resolution,
//! which the caller supplies.

use filament_exact::{IllTypedCause, NodeKey, ValueType};
use filament_semantic_value::declaration::CompositeShape;
use filament_semantic_value::location::ExpressionLocation as Location;

use super::check::Typer;
use super::imports::ImportedNames;
use super::refusal::{AmbiguousQualified, CheckCause, QualifiedCandidate, SemanticCheckRefusal};
use super::sum_case::{UnionMember, UnionRef};

/// What a call or name resolved to.
pub(crate) enum ResolvedTarget<'a, V> {
    /// A member of a declared union, checked by the `SumCase` family.
    UnionMember(UnionMember<'a>),
    /// Any other target, as `Value` resolved it.
    Value(V),
}

/// The declared unions named `qualifier` that have a member `member`, as
/// (declaration, position) pairs, in declaration order, each looked up under
/// the typer's bounds.
fn unions(
    typer: &Typer<'_>,
    qualifier: &str,
    member: &str,
) -> Result<Vec<(NodeKey, usize)>, filament_exact::Stop> {
    let scope = typer.scope();
    let exact = super::exact_ops::Exact::new(typer.bounds(), typer.storage());
    let mut found = Vec::new();
    for named in typer.source_scope().named_types(qualifier) {
        let ValueType::Composite(declaration) = named else {
            continue;
        };
        let Some(union) = UnionRef::declared(scope.types(), declaration.clone(), exact)? else {
            continue;
        };
        if let Some(position) = union.position_of(member) {
            found.push((declaration.clone(), position));
        }
    }
    Ok(found)
}

/// Whether a declared union is named `qualifier`, each declaration looked up
/// under the typer's bounds and a stop refused at `location`.
fn names_a_union(
    typer: &Typer<'_>,
    qualifier: &str,
    location: &Location,
) -> Result<bool, SemanticCheckRefusal> {
    let scope = typer.scope();
    for named in typer.source_scope().named_types(qualifier).iter() {
        let ValueType::Composite(declaration) = named else {
            continue;
        };
        let declared = scope
            .types()
            .composite(declaration, typer.bounds(), typer.storage())
            .map_err(|stop| typer.stopped(location, &stop))?;
        if matches!(
            declared.map(|declared| declared.shape()),
            Some(CompositeShape::Union(_))
        ) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Resolve `name` at `location` to exactly one target or refuse it.
///
/// `existing` is `Value`'s own resolution of `name`, run when the target is
/// not a union member; it makes the same refusals it made before unions
/// existed. Every unqualified name takes that path unchanged.
pub(crate) fn resolve_target<'a, V>(
    typer: &Typer<'a>,
    name: &str,
    location: &Location,
    existing: impl FnOnce() -> Result<V, SemanticCheckRefusal>,
) -> Result<ResolvedTarget<'a, V>, SemanticCheckRefusal> {
    resolve_with_import(typer, name, location, None, existing)
}

/// Use a verified export entry already visited by an authoring scope walk.
pub(crate) fn resolve_with_import<'a, V>(
    typer: &Typer<'a>,
    name: &str,
    location: &Location,
    exported: Option<bool>,
    existing: impl FnOnce() -> Result<V, SemanticCheckRefusal>,
) -> Result<ResolvedTarget<'a, V>, SemanticCheckRefusal> {
    let Some((qualifier, member)) = name.rsplit_once("::") else {
        return existing().map(ResolvedTarget::Value);
    };
    typer.check_domain_qualifier(name, location)?;
    let scope = typer.scope();
    let declared =
        unions(typer, qualifier, member).map_err(|stop| typer.stopped(location, &stop))?;
    let enums: Vec<NodeKey> = if typer.is_domain_clause() {
        Vec::new()
    } else {
        scope
            .enum_members_named(name)
            .map(|(binding, _)| binding.declaration.key())
            .collect()
    };
    let import = name.split_once("::").and_then(|(alias, imported)| {
        let import = typer.imported(alias)?;
        exported
            .unwrap_or_else(|| ImportedNames::of(&import.view).resolve(imported).is_ok())
            .then(|| alias.to_owned())
    });
    let candidates = declared.len() + enums.len() + usize::from(import.is_some());
    // A name only enums share is refused as it always was; every other
    // overlap is the FR-317 ambiguity.
    if candidates > 1 && !(declared.is_empty() && import.is_none()) {
        let candidates = declared
            .iter()
            .map(|(declaration, _)| QualifiedCandidate::Union(declaration.clone()))
            .chain(enums.into_iter().map(QualifiedCandidate::Enum))
            .chain(import.map(QualifiedCandidate::Import))
            .collect();
        return Err(SemanticCheckRefusal {
            location: location.clone(),
            cause: Box::new(CheckCause::AmbiguousQualified(Box::new(
                AmbiguousQualified {
                    name: name.to_owned(),
                    candidates,
                },
            ))),
        });
    }
    if let ([(declaration, position)], true) = (&declared[..], enums.is_empty() && import.is_none())
    {
        let exact = super::exact_ops::Exact::new(typer.bounds(), typer.storage());
        let member = UnionRef::declared(scope.types(), declaration.clone(), exact)
            .map_err(|stop| typer.stopped(location, &stop))?
            .and_then(|union| UnionMember::of(union, *position));
        if let Some(member) = member {
            return Ok(ResolvedTarget::UnionMember(member));
        }
    }
    // `U::m` where `U` is a union that declares no `m` is an undeclared
    // member, not an unresolved name (FSpec FR-143).
    if candidates == 0 && names_a_union(typer, qualifier, location)? {
        return Err(SemanticCheckRefusal::ill_typed(
            location,
            IllTypedCause::TypeMismatch,
        ));
    }
    existing().map(ResolvedTarget::Value)
}
