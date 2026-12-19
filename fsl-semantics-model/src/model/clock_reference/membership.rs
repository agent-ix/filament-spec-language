// SPDX-License-Identifier: AGPL-3.0-or-later
//! Trusted same-run Clock membership under the caller's bounds and storage.

use ix_trace_rs::implements;

use filament_exact::{Bounds, EffectiveId, ObjectReference, PhysicalStop, Stop, StorageBudget};
use filament_semantic_value::declaration::TypeEnvironment;

use super::super::observation::ObservationPreparationError;
use super::identity::{
    self, Carrier, CarrierLayer, CarrierLeaf, CollectionShape, DeclarationScope, IdentityError,
    PathEntry, PlaceIdentity, PlaceTemplate,
};
use super::normalization::ClockDeclarationTable;

pub(super) struct Check<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl<'a> Check<'a> {
    pub(super) fn new(bounds: &'a Bounds, storage: &'a StorageBudget) -> Self {
        Self { bounds, storage }
    }
    fn work(&mut self) -> Result<(), IdentityError> {
        Ok(self.bounds.poll()?)
    }
    fn text(&mut self, left: &str, right: &str) -> Result<bool, IdentityError> {
        let (mut left, mut right) = (left.bytes(), right.bytes());
        loop {
            self.work()?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left == right => {}
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }
    fn scope(
        &mut self,
        left: &DeclarationScope,
        right: &DeclarationScope,
    ) -> Result<bool, IdentityError> {
        self.work()?;
        match (left, right) {
            (
                DeclarationScope::Source {
                    authority: la,
                    identity: li,
                    declaration: ld,
                },
                DeclarationScope::Source {
                    authority: ra,
                    identity: ri,
                    declaration: rd,
                },
            ) => Ok(self.text(la, ra)? && self.text(li, ri)? && self.text(ld, rd)?),
            (
                DeclarationScope::Model {
                    identity: li,
                    declaration: ld,
                },
                DeclarationScope::Model {
                    identity: ri,
                    declaration: rd,
                },
            ) => Ok(self.text(li, ri)? && self.text(ld, rd)?),
            _ => Ok(false),
        }
    }
    fn shape(
        &mut self,
        left: &CollectionShape,
        right: &CollectionShape,
    ) -> Result<bool, IdentityError> {
        self.work()?;
        if left.kind != right.kind || !self.text(left.minimum.as_str(), right.minimum.as_str())? {
            return Ok(false);
        }
        self.work()?;
        match (&left.maximum, &right.maximum) {
            (Some(left), Some(right)) => self.text(left.as_str(), right.as_str()),
            (None, None) => Ok(true),
            _ => Ok(false),
        }
    }
    fn carrier(&mut self, left: &Carrier, right: &Carrier) -> Result<bool, IdentityError> {
        self.work()?;
        if left.layers.len() != right.layers.len() {
            return Ok(false);
        }
        for (left, right) in left.layers.iter().zip(&right.layers) {
            self.work()?;
            match (left, right) {
                (CarrierLayer::Option, CarrierLayer::Option) => {}
                (CarrierLayer::Collection(left), CarrierLayer::Collection(right))
                    if self.shape(left, right)? => {}
                _ => return Ok(false),
            }
        }
        self.work()?;
        match (&left.leaf, &right.leaf) {
            (CarrierLeaf::Declared(left), CarrierLeaf::Declared(right)) => self.scope(left, right),
            (CarrierLeaf::Clock, CarrierLeaf::Clock)
            | (CarrierLeaf::Tuple, CarrierLeaf::Tuple)
            | (CarrierLeaf::Union, CarrierLeaf::Union)
            | (CarrierLeaf::Record, CarrierLeaf::Record) => Ok(true),
            _ => Ok(false),
        }
    }
    fn entry(&mut self, left: &PathEntry, right: &PathEntry) -> Result<bool, IdentityError> {
        self.work()?;
        match (left, right) {
            (
                PathEntry::Field {
                    declaring: ld,
                    member: lm,
                    carrier: lc,
                },
                PathEntry::Field {
                    declaring: rd,
                    member: rm,
                    carrier: rc,
                },
            ) => Ok(self.scope(ld, rd)? && self.text(lm, rm)? && self.carrier(lc, rc)?),
            (
                PathEntry::Tuple {
                    position: lp,
                    carrier: lc,
                },
                PathEntry::Tuple {
                    position: rp,
                    carrier: rc,
                },
            ) => Ok(self.text(lp.as_str(), rp.as_str())? && self.carrier(lc, rc)?),
            (
                PathEntry::Case {
                    name: ln,
                    carrier: lc,
                },
                PathEntry::Case {
                    name: rn,
                    carrier: rc,
                },
            ) => Ok(self.text(ln, rn)? && self.carrier(lc, rc)?),
            (
                PathEntry::Collection {
                    shape: ls,
                    carrier: lc,
                },
                PathEntry::Collection {
                    shape: rs,
                    carrier: rc,
                },
            ) => Ok(self.shape(ls, rs)? && self.carrier(lc, rc)?),
            (PathEntry::Option, PathEntry::Option) => Ok(true),
            _ => Ok(false),
        }
    }
    fn template(
        &mut self,
        left: &PlaceTemplate,
        right: &PlaceTemplate,
    ) -> Result<bool, IdentityError> {
        if !self.scope(&left.scope, &right.scope)? {
            return Ok(false);
        }
        self.work()?;
        if left.path.len() != right.path.len() {
            return Ok(false);
        }
        for (left, right) in left.path.iter().zip(&right.path) {
            if !self.entry(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn origin(
        &mut self,
        table: &ClockDeclarationTable,
        template: &PlaceTemplate,
    ) -> Result<bool, IdentityError> {
        self.work()?;
        let mut entries = table.entries();
        loop {
            self.work()?;
            let Some((candidate, _)) = entries.next() else {
                return Ok(false);
            };
            if self.template(candidate, template)? {
                return Ok(true);
            }
        }
    }
    fn conforms(
        &mut self,
        types: &TypeEnvironment,
        actual: &EffectiveId,
        target: &EffectiveId,
    ) -> Result<bool, IdentityError> {
        Ok(types.conforms(actual, target, self.bounds, self.storage)?)
    }

    #[implements("FR-1040-AC-9", "FR-226-AC-13")]
    #[cfg(any(test, feature = "test-support"))]
    pub(super) fn owner_scope(
        &mut self,
        scope: &DeclarationScope,
        owner: &ObjectReference,
        declarations: &ClockDeclarationTable,
        types: &TypeEnvironment,
    ) -> Result<bool, IdentityError> {
        self.work()?;
        let mut declarations_iter = types.object_types();
        loop {
            self.work()?;
            let Some(declaration) = declarations_iter.next() else {
                return Ok(false);
            };
            let target = declaration.key_ref();
            let original = target.original();
            let actual_scope = declarations
                .source_declarations()
                .catalog_scope_parts_with(
                    original.package(),
                    original.node(),
                    self.bounds,
                    self.storage,
                )?;
            if let Some(actual_scope) = actual_scope {
                if self.scope(actual_scope, scope)?
                    && self.conforms(types, owner.object_type(), target)?
                {
                    return Ok(true);
                }
            }
        }
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub(super) fn declared_template(
        &mut self,
        identity: &PlaceIdentity,
        population: &DeclarationScope,
        owner: &ObjectReference,
        declarations: &ClockDeclarationTable,
        types: &TypeEnvironment,
    ) -> Result<bool, IdentityError> {
        if !self.scope(&identity.population, population)?
            || !self.text(&identity.owner, owner.object().as_str())?
            || !self.origin(declarations, &identity.template)?
        {
            return Ok(false);
        }
        self.work()?;
        let mut places = declarations.run_places();
        loop {
            self.work()?;
            let Some((_, place)) = places.next() else {
                return Ok(false);
            };
            if self.template(place.template.as_ref(), &identity.template)?
                && self.conforms(types, owner.object_type(), &place.owner)?
            {
                return Ok(true);
            }
        }
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub(super) fn selectors(&mut self, identity: &PlaceIdentity) -> Result<bool, IdentityError> {
        let mut indices = identity.indices.iter();
        for (position, step) in identity.template.path.iter().enumerate() {
            self.work()?;
            let PathEntry::Collection { shape, .. } = step else {
                continue;
            };
            self.work()?;
            let Some(index) = indices.next() else {
                return Ok(false);
            };
            let position =
                identity::position_with_preparation(position, self.bounds, self.storage)?;
            if !self.text(index.path_position.as_str(), &position)? {
                return Ok(false);
            }
            if let Some(maximum) = &shape.maximum {
                let index = index.index.as_str();
                let maximum = maximum.as_str();
                self.work()?;
                if index.len() > maximum.len() {
                    return Ok(false);
                }
                if index.len() == maximum.len() {
                    let (mut left, mut right) = (index.bytes(), maximum.bytes());
                    loop {
                        self.work()?;
                        match (left.next(), right.next()) {
                            (Some(left), Some(right)) if left < right => break,
                            (Some(left), Some(right)) if left == right => {}
                            _ => return Ok(false),
                        }
                    }
                }
            }
        }
        self.work()?;
        Ok(indices.next().is_none())
    }

    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub(super) fn contains(
        &mut self,
        table: &ClockDeclarationTable,
        reference: &ObjectReference,
        owner: &ObjectReference,
        types: &TypeEnvironment,
    ) -> Result<bool, IdentityError> {
        self.work()?;
        if !super::is_clock_type(reference.object_type()) {
            return Ok(false);
        }
        self.work()?;
        if reference.universe() != owner.universe() {
            return Ok(false);
        }
        let text = reference.object().as_str();
        let limit = u64::try_from(text.len()).unwrap_or(u64::MAX);
        let identity = match PlaceIdentity::decode_with_budget(
            text,
            filament_canonical::Limits::new(limit),
            self.bounds,
            self.storage,
        ) {
            Ok(identity) => identity,
            Err(IdentityError::Malformed) => return Ok(false),
            Err(IdentityError::Read(
                filament_canonical::ReadError::Malformed { .. }
                | filament_canonical::ReadError::NumberOutOfRange { .. }
                | filament_canonical::ReadError::DuplicateName { .. }
                | filament_canonical::ReadError::Limit(_),
            )) => return Ok(false),
            Err(IdentityError::Canonical(filament_canonical::Error::Limit(_))) => return Ok(false),
            Err(original) => return Err(original),
        };
        Ok(
            self.declared_template(&identity, &identity.population, owner, table, types)?
                && self.selectors(&identity)?,
        )
    }
}

/// A codec stop or allocator refusal stays a kernel stop; every other codec
/// error is the Clock identity's own evidence.
#[implements("FR-226-AC-13")]
pub(super) fn error(original: IdentityError) -> ObservationPreparationError {
    match original {
        IdentityError::Stopped(stop) => ObservationPreparationError::Stopped(stop),
        IdentityError::Canonical(filament_canonical::Error::Allocation { requested })
        | IdentityError::Read(filament_canonical::ReadError::Allocation { requested }) => {
            ObservationPreparationError::Stopped(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: requested,
            }))
        }
        original => ObservationPreparationError::ClockIdentity(original),
    }
}
