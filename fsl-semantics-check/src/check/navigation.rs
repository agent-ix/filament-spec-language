// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-363: the relationship ends a receiver type navigates.
//!
//! A relationship is read under the role of the end nearest the receiver: the
//! source end's role names the forward end, and the target end's role, when it
//! declares one, names the inverse end.

use filament_checked::node::EndSide;
use std::collections::BTreeMap;

use filament_exact::{EffectiveId, Stop};

use super::exact_ops::Exact;
use filament_semantic_value::declaration::TypeEnvironment;
use ix_trace_rs::implements;

use crate::model::domain_package::{Multiplicity, RelationshipDirection};
use filament_checked::key::DeclarationKey;

/// One declared end: the object type it names, its role and its multiplicity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EndDeclaration {
    /// The object type the end names, by effective identity.
    pub object: EffectiveId,
    /// The end's declared role.
    pub role: Option<String>,
    /// The end's declared multiplicity; `None` when it declares none.
    pub multiplicity: Option<Multiplicity>,
}

/// One relationship between two object types of an admitted model.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelationshipDeclaration {
    /// The relationship's own declaration key.
    pub key: DeclarationKey,
    /// The declared traversal direction.
    pub direction: RelationshipDirection,
    /// The source end.
    pub source: EndDeclaration,
    /// The target end.
    pub target: EndDeclaration,
}

impl RelationshipDeclaration {
    /// The end on `side`.
    pub fn end(&self, side: EndSide) -> &EndDeclaration {
        match side {
            EndSide::Source => &self.source,
            EndSide::Target => &self.target,
        }
    }
}

/// A relationship end navigable from a receiver type, nearest end first.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Navigable<'a> {
    pub(crate) relationship: &'a RelationshipDeclaration,
    /// The end nearest the receiver, whose role names the navigation.
    pub(crate) near: EndSide,
    /// The near end's role: the member name the source wrote.
    pub(crate) role: &'a str,
}

impl<'a> Navigable<'a> {
    /// The end the navigation reaches, which its multiplicity types.
    pub(crate) fn destination(&self) -> &'a EndDeclaration {
        match self.near {
            EndSide::Source => &self.relationship.target,
            EndSide::Target => &self.relationship.source,
        }
    }

    /// Whether the relationship's direction admits this traversal: forward
    /// along `source-to-target`, `bidirectional` or `undirected`, inverse
    /// along `target-to-source`, `bidirectional` or `undirected`.
    pub(crate) fn direction_admitted(&self) -> bool {
        match (self.near, self.relationship.direction) {
            (
                EndSide::Source,
                RelationshipDirection::SourceToTarget
                | RelationshipDirection::Bidirectional
                | RelationshipDirection::Undirected,
            )
            | (
                EndSide::Target,
                RelationshipDirection::TargetToSource
                | RelationshipDirection::Bidirectional
                | RelationshipDirection::Undirected,
            ) => true,
            (EndSide::Source, RelationshipDirection::TargetToSource)
            | (EndSide::Target, RelationshipDirection::SourceToTarget) => false,
        }
    }
}

/// Every relationship of the admitted models, indexed by near-end role.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Relationships {
    declared: Vec<RelationshipDeclaration>,
    /// A role to each (relationship, near end) that role names.
    by_role: BTreeMap<String, Vec<(usize, EndSide)>>,
}

impl Relationships {
    /// Every end of `declared` indexed by its role.
    pub fn new(declared: Vec<RelationshipDeclaration>) -> Self {
        let mut by_role: BTreeMap<String, Vec<(usize, EndSide)>> = BTreeMap::new();
        for (position, relationship) in declared.iter().enumerate() {
            for side in [EndSide::Source, EndSide::Target] {
                if let Some(role) = &relationship.end(side).role {
                    by_role
                        .entry(role.clone())
                        .or_default()
                        .push((position, side));
                }
            }
        }
        Self { declared, by_role }
    }

    /// Whether `receiver` can use `role` to name a relationship end, even
    /// when an explicit `deref` prevents using that end as a field.
    ///
    /// # Errors
    ///
    /// The [`Stop`] of a conformance test under `exact`.
    #[implements("FR-363-AC-5")]
    pub(crate) fn declares_role_for(
        &self,
        types: &TypeEnvironment,
        receiver: EffectiveId,
        role: &str,
        exact: Exact<'_>,
    ) -> Result<bool, Stop> {
        Ok(!self.navigable(types, receiver, role, exact)?.is_empty())
    }

    /// The object type the end on `side` of the relationship `key` names.
    pub(crate) fn end_object(&self, key: &DeclarationKey, side: EndSide) -> Option<EffectiveId> {
        self.declared
            .iter()
            .find(|relationship| &relationship.key == key)
            .map(|relationship| relationship.end(side).object.clone())
    }

    pub(crate) fn roles(&self) -> impl Iterator<Item = &str> {
        self.by_role.keys().map(String::as_str)
    }

    /// The relationship ends `name` names that a value of the object type
    /// `receiver` navigates: those whose near end's type `receiver` conforms
    /// to, each conformance tested under `exact`.
    ///
    /// # Errors
    ///
    /// The [`Stop`] of a conformance test.
    pub(crate) fn navigable<'a>(
        &'a self,
        types: &'a TypeEnvironment,
        receiver: EffectiveId,
        name: &str,
        exact: Exact<'_>,
    ) -> Result<Vec<Navigable<'a>>, Stop> {
        self.navigable_while(types, receiver, name, exact, || true)
    }

    /// [`Self::navigable`], visiting ends only while `before` admits one more.
    ///
    /// # Errors
    ///
    /// The [`Stop`] of a conformance test.
    pub(crate) fn navigable_while<'a>(
        &'a self,
        types: &'a TypeEnvironment,
        receiver: EffectiveId,
        name: &str,
        exact: Exact<'_>,
        mut before: impl FnMut() -> bool,
    ) -> Result<Vec<Navigable<'a>>, Stop> {
        let mut navigable = Vec::new();
        let Some((role, ends)) = self.by_role.get_key_value(name) else {
            return Ok(navigable);
        };
        for &(position, near) in ends {
            if !before() {
                break;
            }
            let Some(relationship) = self.declared.get(position) else {
                continue;
            };
            if types.conforms(
                &receiver,
                &relationship.end(near).object,
                exact.bounds(),
                exact.storage(),
            )? {
                navigable.push(Navigable {
                    relationship,
                    near,
                    role: role.as_str(),
                });
            }
        }
        Ok(navigable)
    }
}
