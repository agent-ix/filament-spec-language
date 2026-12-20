// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine normalization-owner charging for reference conversion.
//!
//! Storage and cancellation come from the caller's route bounds; this owner
//! only carries the normalization work counters a reference result pays.

use fsl_semantics::model::accounting::{NormalizationChargePoint, NormalizationIncomplete};

#[derive(Clone, Copy)]
enum ResultOwner<'a> {
    Source(&'a fsl_semantics::model::intake::SelectedModels),
    Snapshot(&'a fsl_package_read::reference_catalog::ReferenceCatalog<'a>),
}

/// Borrow the genuine normalization owner for catalog and result conversion.
/// A snapshot catalog's references charge the declaration owner the codec
/// selects for them; work outside any reference charges no normalization
/// owner and is bounded by the route bounds alone.
#[derive(Clone, Copy)]
pub struct NormalizationReferenceBudget<'a> {
    owner: ResultOwner<'a>,
    point: NormalizationChargePoint,
}

impl<'a> NormalizationReferenceBudget<'a> {
    /// Charge the original source-unit model-admission meter at `point`.
    pub fn source(
        owner: &'a fsl_semantics::model::intake::SelectedModels,
        point: NormalizationChargePoint,
    ) -> Self {
        Self {
            owner: ResultOwner::Source(owner),
            point,
        }
    }

    /// Select each snapshot reference's real declaration owner before writing.
    pub fn snapshot(owner: &'a fsl_package_read::reference_catalog::ReferenceCatalog<'a>) -> Self {
        Self {
            owner: ResultOwner::Snapshot(owner),
            point: NormalizationChargePoint::ReferenceResult,
        }
    }

    /// Charge `units` of reference work to the owner.
    ///
    /// # Errors
    /// The owner's normalization refusal; its counters keep every earlier
    /// charge.
    pub fn charge(&self, units: u64) -> Result<(), NormalizationIncomplete> {
        match self.owner {
            ResultOwner::Source(owner) => owner.charge_reference_work(self.point, units),
            ResultOwner::Snapshot(_) => Ok(()),
        }
    }

    /// The declaration owner a snapshot reference charges, `None` for a
    /// source owner (which charges itself).
    ///
    /// # Errors
    /// The catalog's normalization refusal while selecting the owner.
    pub fn owner_for(
        &self,
        reference: &filament_exact::ObjectReference,
    ) -> Result<Option<&'a fsl_semantics::model::intake::NormalizedModel>, NormalizationIncomplete>
    {
        match self.owner {
            ResultOwner::Source(_) => Ok(None),
            ResultOwner::Snapshot(catalog) => catalog.normalization_owner_for(reference),
        }
    }
}

/// A caller's own per-unit work charge for reference conversion: it charges
/// `units` to the caller's run and answers `false` when that run stopped.
/// The caller keeps the stop it recorded and reports it in place of the
/// codec's refusal.
pub type CallerWork<'a> = &'a dyn Fn(u64) -> bool;

/// The route resources one reference conversion runs under: the caller's
/// bounds and storage owner, plus the normalization owner its reference work
/// charges, if any.
#[derive(Clone, Copy)]
pub struct ReferenceResources<'a> {
    /// The route's value bounds and cancellation.
    pub bounds: &'a filament_exact::Bounds,
    /// The storage owner every retained byte is reserved from.
    pub storage: &'a filament_exact::StorageBudget,
    /// The normalization owner reference work is charged to.
    pub charge: Option<NormalizationReferenceBudget<'a>>,
    /// The caller's own work charge, if any.
    pub work: Option<CallerWork<'a>>,
}

impl<'a> ReferenceResources<'a> {
    /// Resources charging no normalization owner.
    #[must_use]
    pub const fn new(
        bounds: &'a filament_exact::Bounds,
        storage: &'a filament_exact::StorageBudget,
    ) -> Self {
        Self {
            bounds,
            storage,
            charge: None,
            work: None,
        }
    }

    /// The same resources, charging reference work to `owner`.
    #[must_use]
    pub const fn charging(self, owner: NormalizationReferenceBudget<'a>) -> Self {
        Self {
            charge: Some(owner),
            ..self
        }
    }

    /// The same resources, charging each unit of reference work to the
    /// caller's own run through `work` as well.
    #[must_use]
    pub fn with_work(self, work: CallerWork<'a>) -> Self {
        Self {
            work: Some(work),
            ..self
        }
    }
}
