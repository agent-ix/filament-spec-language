// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original trusted same-run Clock membership with caller admission.

use ix_trace_rs::implements;
use std::borrow::Cow;

use crate::model::footprint::FootprintBudget;
use filament_exact::{EffectiveId, ObjectReference};
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_foundation::budget::DiagnosticPreparationBudget;

use super::super::object_environment::ReferenceOriginProjectionError;
use super::super::observation::ObservationPreparationError;
use super::identity::{
    self, Carrier, CarrierLayer, CarrierLeaf, CollectionShape, DeclarationScope, PathEntry,
    PlaceIdentity, PlaceTemplate,
};
use super::normalization::ClockDeclarationTable;

type IdentityError = identity::IdentityError<ReferenceOriginProjectionError>;

pub(super) trait ClockBudget: DiagnosticPreparationBudget + FootprintBudget {}
impl<B: DiagnosticPreparationBudget + FootprintBudget + ?Sized> ClockBudget for B {}

pub(super) struct Check<'a, B: ?Sized> {
    budget: Option<&'a mut B>,
}

impl<'a, B: ClockBudget + ?Sized> Check<'a, B> {
    pub(super) fn new(budget: Option<&'a mut B>) -> Self {
        Self { budget }
    }
    fn work(&mut self) -> Result<(), IdentityError> {
        match self.budget.as_deref_mut() {
            Some(budget) => budget
                .work(1)
                .map_err(|_| IdentityError::Preparation(ReferenceOriginProjectionError::Denied)),
            None => Ok(()),
        }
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
        if self.budget.is_none() {
            return Ok(table.origin(template).is_some());
        }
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
        target: Cow<'_, EffectiveId>,
    ) -> Result<bool, IdentityError> {
        match self.budget.as_deref_mut() {
            Some(budget) => types.conforms_with_work_ref(actual, target.as_ref(), &mut || {
                budget
                    .work(1)
                    .map_err(|_| IdentityError::Preparation(ReferenceOriginProjectionError::Denied))
            }),
            None => Ok(types.conforms(actual.clone(), target.into_owned())),
        }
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
            let target = match self.budget {
                Some(_) => Cow::Borrowed(declaration.key_ref()),
                None => Cow::Owned(declaration.key()),
            };
            let original = target.original();
            let source = declarations.source_declarations();
            let actual_scope = match self.budget.as_deref_mut() {
                Some(budget) => source
                    .catalog_scope_parts_with(original.package(), original.node(), budget)
                    .map_err(IdentityError::Preparation)?,
                None => {
                    let key = filament_checked::key::DeclarationKey {
                        package: original.package().to_owned(),
                        node: original.node().to_owned(),
                    };
                    source.catalog_scope(&key)
                }
            };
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
                && self.conforms(types, owner.object_type(), Cow::Borrowed(&place.owner))?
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
            let position = match self.budget.as_deref_mut() {
                Some(budget) => identity::position_with_preparation(position, budget)
                    .map_err(identity::IdentityError::prepare)?,
                None => position.to_string(),
            };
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
        let is_clock = match self.budget.as_deref_mut() {
            Some(budget) => super::is_clock_type_with(reference.object_type(), budget)
                .map_err(|_| IdentityError::Preparation(ReferenceOriginProjectionError::Denied))?,
            None => super::is_clock_type(reference.object_type()),
        };
        if !is_clock {
            return Ok(false);
        }
        if let Some(budget) = self.budget.as_deref_mut() {
            budget
                .admit_node_comparisons(
                    reference.universe().root_type(),
                    owner.universe().root_type(),
                    1,
                )
                .map_err(|_| IdentityError::Preparation(ReferenceOriginProjectionError::Denied))?;
        }
        if reference.universe() != owner.universe() {
            return Ok(false);
        }
        let text = reference.object().as_str();
        let limit = u64::try_from(text.len()).unwrap_or(u64::MAX);
        let identity = match self.budget.as_deref_mut() {
            Some(budget) => match PlaceIdentity::decode_with_budget(
                text,
                filament_canonical::Limits::new(limit),
                budget,
            ) {
                Ok(identity) => identity,
                Err(IdentityError::Malformed) => return Ok(false),
                Err(IdentityError::Read(
                    filament_canonical::ReadError::Malformed { .. }
                    | filament_canonical::ReadError::NumberOutOfRange { .. }
                    | filament_canonical::ReadError::DuplicateName { .. }
                    | filament_canonical::ReadError::Limit(_),
                )) => return Ok(false),
                Err(IdentityError::Canonical(filament_canonical::Error::Limit(_))) => {
                    return Ok(false)
                }
                Err(original) => return Err(original),
            },
            None => match PlaceIdentity::decode(text, filament_canonical::Limits::new(limit)) {
                Ok(identity) => identity,
                Err(_) => return Ok(false), // original ordinary trusted-seam policy
            },
        };
        Ok(
            self.declared_template(&identity, &identity.population, owner, table, types)?
                && self.selectors(&identity)?,
        )
    }
}

#[implements("FR-226-AC-13")]
pub(super) fn error(original: IdentityError) -> ObservationPreparationError {
    match original {
        IdentityError::Preparation(ReferenceOriginProjectionError::Denied)
        | IdentityError::Canonical(filament_canonical::Error::ReservationDenied { .. })
        | IdentityError::Read(filament_canonical::ReadError::ReservationDenied { .. }) => {
            ObservationPreparationError::Denied
        }
        original @ (IdentityError::Canonical(filament_canonical::Error::AdmissionDenied {
            ..
        })
        | IdentityError::Read(filament_canonical::ReadError::AdmissionDenied {
            ..
        })) => {
            let request = match &original {
                IdentityError::Canonical(filament_canonical::Error::AdmissionDenied {
                    request,
                })
                | IdentityError::Read(filament_canonical::ReadError::AdmissionDenied { request }) => {
                    request
                }
                _ => unreachable!("the original record is retained by the arm pattern"),
            };
            if matches!(
                request,
                filament_canonical::ReservationRequest::Capacity { .. }
                    | filament_canonical::ReservationRequest::Work { .. }
                    | filament_canonical::ReservationRequest::Initialized { .. }
            ) {
                ObservationPreparationError::Denied
            } else {
                ObservationPreparationError::ClockIdentity(original)
            }
        }
        IdentityError::Preparation(ReferenceOriginProjectionError::Allocation { requested })
        | IdentityError::Canonical(filament_canonical::Error::Allocation { requested })
        | IdentityError::Read(filament_canonical::ReadError::Allocation { requested }) => {
            ObservationPreparationError::Allocation { requested }
        }
        IdentityError::Preparation(ReferenceOriginProjectionError::SizeOverflow) => {
            ObservationPreparationError::SizeOverflow
        }
        original => ObservationPreparationError::ClockIdentity(original),
    }
}
