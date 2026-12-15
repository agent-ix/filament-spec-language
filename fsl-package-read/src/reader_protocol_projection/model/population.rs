// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolve an anonymous bounded domain against the selected population catalog.

use super::{
    operation, population_descriptor, BuildError, CheckedNodeId, CheckedTerm, DeclarationKey,
    EffectiveId, Member, Model, ReaderBuilder, ReaderProtocolProjection, TypeError, ValueType,
};
use ix_trace_rs::implements;

#[derive(Debug)]
pub(in super::super) struct PopulationBound {
    population: DeclarationKey,
    maximum: u64,
}

impl ReaderProtocolProjection {
    /// Borrow the original population and inclusive maximum linked to this walk.
    #[implements("FR-380-AC-7")]
    pub fn population_bound(&self, index: usize) -> Option<(&DeclarationKey, u64)> {
        let bound = self.nodes.get(index)?.population_bound.as_deref()?;
        Some((&bound.population, bound.maximum))
    }
}

impl ReaderBuilder<'_, '_> {
    #[implements("FR-380-AC-7", "FR-226-AC-13")]
    pub(in super::super) fn project_population_bound(
        &self,
        id: &CheckedNodeId,
        body: &CheckedTerm,
    ) -> Result<Option<Box<PopulationBound>>, BuildError> {
        let CheckedTerm::Application { operation, .. } = body else {
            return Ok(None);
        };
        let Some(identity) = operation.identity() else {
            return Ok(None);
        };
        if !matches!(
            operation::resolve(identity),
            Some(operation::Operation::Model(
                Model::Reaches | Model::ReachesField
            ))
        ) {
            return Ok(None);
        }
        let unavailable = || self.unsupported_operation(id, identity);
        let member = operation.read().map_err(|_| unavailable())?.member;
        let Some(
            Member::RelationshipEnd {
                population: Some(domain),
                ..
            }
            | Member::Field {
                population: Some(domain),
                ..
            },
        ) = member
        else {
            return Ok(None);
        };
        let (reference, maximum) =
            population_descriptor(&self.types(), domain).map_err(|error| match error {
                TypeError::Preparation => BuildError::Preparation,
                TypeError::Fault(original) => BuildError::Fault(original),
                TypeError::Unsupported => unavailable(),
            })?;
        let (ValueType::Reference(object), Some(maximum)) = (&reference, maximum) else {
            return Err(unavailable());
        };
        let package = self.index.populations.ok_or_else(unavailable)?;
        let objects = package.object_declarations().map_err(|_| unavailable())?;
        let ancestors = self.supertypes_including_self(object, objects)?;
        let mut selected = None;
        for (population, members) in package.population_declarations() {
            self.work(1)?;
            let covered = fsl_semantics::model::state::population_covers(
                members,
                |member| self.contains_effective(&[object], member),
                |member| self.contains_effective(&ancestors[1..], member),
            )?;
            if covered && selected.replace(population).is_some() {
                return Err(unavailable());
            }
        }
        let declaration = selected.ok_or_else(unavailable)?;
        self.storage(std::mem::size_of::<PopulationBound>())?;
        let population = DeclarationKey {
            package: self.copy_text(&declaration.package)?,
            node: self.copy_text(&declaration.node)?,
        };
        Ok(Some(Box::new(PopulationBound {
            population,
            maximum,
        })))
    }

    // Source population coverage includes a population of a supertype. Visit
    // each original declaration at most once, including in diamond hierarchies.
    #[implements("FR-380-AC-7", "FR-226-AC-13")]
    fn supertypes_including_self<'a>(
        &self,
        object: &'a EffectiveId,
        declarations: &'a [filament_semantic_value::declaration::ObjectTypeDeclaration],
    ) -> Result<Vec<&'a EffectiveId>, BuildError> {
        let mut types = Vec::new();
        self.room(&mut types)?;
        types.push(object);
        let mut next = 0;
        while let Some(&ty) = types.get(next) {
            next += 1;
            for declaration in declarations {
                if self.contains_effective(&[ty], declaration.key_ref())? {
                    for parent in declaration.supertypes() {
                        if !self.contains_effective(&types, parent)? {
                            self.room(&mut types)?;
                            types.push(parent);
                        }
                    }
                    break;
                }
            }
        }
        Ok(types)
    }

    #[implements("FR-380-AC-7", "FR-226-AC-13")]
    fn contains_effective(
        &self,
        types: &[&EffectiveId],
        wanted: &EffectiveId,
    ) -> Result<bool, BuildError> {
        for ty in types {
            self.work(1)?;
            let same = match self.preparation {
                Some(caller) => caller
                    .effective_equal(ty, wanted)
                    .map_err(|_| BuildError::Preparation)?,
                None => *ty == wanted,
            };
            if same {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
