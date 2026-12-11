// SPDX-License-Identifier: AGPL-3.0-or-later
//! The populations and mappable types of one side of a refinement, and the
//! admitted-model invariants reading them can find broken.

use super::*;

/// An admitted-model fact a refinement side's tables rely on and lack.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.invariant())]
pub(super) enum ModelInvariant {
    /// An admitted population has no artifact name.
    PopulationName,
    /// An admitted object type is absent from the type environment.
    ObjectTypeAbsent,
    /// An admitted state machine is absent from the type environment.
    StateMachineAbsent,
}

impl ModelInvariant {
    /// The broken invariant's name.
    pub(super) const fn invariant(self) -> &'static str {
        match self {
            Self::PopulationName => "population-identity-is-an-artifact-name",
            Self::ObjectTypeAbsent => "admitted-object-type-is-in-the-environment",
            Self::StateMachineAbsent => "admitted-state-machine-is-in-the-type-environment",
        }
    }
}

impl<'a> Side<'a> {
    /// Every population of the model, or the invariant an admitted
    /// population breaks by having no artifact name.
    pub(super) fn populations(&self) -> Result<Vec<Population<'a>>, ModelInvariant> {
        self.model
            .population_domains()
            .map(|(_, record, _)| {
                let segment = type_identity_segment(&record.key.package, &record.key.node)
                    .ok_or(ModelInvariant::PopulationName)?;
                Ok(Population {
                    name: format!("{}::{segment}", self.alias),
                    record,
                })
            })
            .collect()
    }

    /// Every object type of the model, or the invariant an admitted object
    /// type breaks by being absent from the type environment.
    pub(super) fn object_types(
        &self,
        types: &TypeEnvironment,
    ) -> Result<Vec<ObjectType>, ModelInvariant> {
        self.model
            .object_types()
            .map(|(key, id)| {
                Ok(ObjectType {
                    name: types
                        .object_type(id.clone())
                        .ok_or(ModelInvariant::ObjectTypeAbsent)?
                        .name()
                        .to_owned(),
                    id,
                    key: key.clone(),
                    kind: RefinementTypeKind::ObjectType,
                })
            })
            .collect()
    }

    /// Every object-type or state-machine field set a refinement can map.
    pub(super) fn refinement_types(
        &self,
        types: &TypeEnvironment,
    ) -> Result<Vec<ObjectType>, ModelInvariant> {
        let mut found = self.object_types(types)?;
        found.extend(
            self.model
                .state_machine_types()
                .map(|(key, id)| {
                    let name = types
                        .object_type(id.clone())
                        .ok_or(ModelInvariant::StateMachineAbsent)?
                        .name()
                        .to_owned();
                    Ok(ObjectType {
                        name,
                        id,
                        key: key.clone(),
                        kind: RefinementTypeKind::StateMachine,
                    })
                })
                .collect::<Result<Vec<_>, ModelInvariant>>()?,
        );
        Ok(found)
    }
}
