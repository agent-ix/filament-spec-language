// SPDX-License-Identifier: AGPL-3.0-or-later
//! The two invocation owners of a checked consuming-use walk.

use super::*;
use crate::bare_term::ImportedClauseFailure;
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::native_row::{NativeLedger, NativeRowFunding};
use crate::wire_id::{StructuralKeys, WireGraph};

/// Keep the caller's original refusal type across row selection and path reconstruction.
pub(crate) trait VisitFunding: NativeRowFunding {
    type Failure: From<Self::Error> + From<OccurrenceSourceRefusal> + From<UseSourceRefusal>;
    fn begin(&mut self, form: &'static str) -> Result<NativeJoinLocus, Self::Failure>;
    /// The occurrence `role`/`ordinal`, built under the invocation's bounds
    /// and storage owner.
    fn origin(
        &mut self,
        role: &str,
        ordinal: u64,
    ) -> Result<filament_exact::Origin, Self::Failure>;
}

impl VisitFunding for NativeLedger<'_> {
    type Failure = UseSourceRefusal;

    #[implements("FR-531-AC-69")]
    fn begin(&mut self, form: &'static str) -> Result<NativeJoinLocus, Self::Failure> {
        Ok(native_row::start(self, form)?)
    }

    fn origin(
        &mut self,
        role: &str,
        ordinal: u64,
    ) -> Result<filament_exact::Origin, Self::Failure> {
        crate::exact::origin(role, ordinal, self.bounds(), self.owner())
            .map_err(|stop| crate::row_ledger::stopped("consuming_use_origin")(stop).into())
    }
}

impl VisitFunding for InputPreparation<'_> {
    type Failure = ImportedClauseFailure;

    #[implements("FR-940-AC-85")]
    fn begin(&mut self, form: &'static str) -> Result<NativeJoinLocus, Self::Failure> {
        self.work(1)?;
        Ok(NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form,
        })
    }

    fn origin(
        &mut self,
        role: &str,
        ordinal: u64,
    ) -> Result<filament_exact::Origin, Self::Failure> {
        crate::exact::origin(role, ordinal, self.bounds(), self.storage_owner())
            .map_err(|stop| ImportedClauseFailure::Preparation(stop.into()))
    }
}

/// Structural keys converted under the native caller's original owner, whose
/// cache is shared across every visit of one projection.
pub(crate) struct NativeKeys<'o> {
    keys: StructuralKeys,
    owner: &'o NativeJoinBudget,
}

impl<'o> NativeKeys<'o> {
    pub(crate) fn new(owner: &'o NativeJoinBudget) -> Self {
        Self {
            keys: StructuralKeys::default(),
            owner,
        }
    }
}

/// A native caller retains the structural-key owner. Model preparation already
/// holds the admitted graph and must use its scoped keys and original allowance.
pub(crate) trait VisitKeys<B: VisitFunding> {
    fn application_key(
        &mut self,
        package: &CheckedPackageV2,
        application: &CheckedNodeId,
        budget: &mut B,
        locus: NativeJoinLocus,
    ) -> Result<NodeKey, B::Failure>;
}

impl VisitKeys<NativeLedger<'_>> for NativeKeys<'_> {
    #[implements("FR-531-AC-69")]
    fn application_key(
        &mut self,
        package: &CheckedPackageV2,
        application: &CheckedNodeId,
        _budget: &mut NativeLedger<'_>,
        locus: NativeJoinLocus,
    ) -> Result<NodeKey, UseSourceRefusal> {
        let structural = package
            .structural_key(application)
            .ok_or(OccurrenceSourceRefusal::UnknownNode)?;
        Ok(self.keys.try_key(structural, self.owner, locus)?)
    }
}

impl VisitKeys<InputPreparation<'_>> for &WireGraph {
    #[implements("FR-940-AC-85")]
    fn application_key(
        &mut self,
        _package: &CheckedPackageV2,
        application: &CheckedNodeId,
        budget: &mut InputPreparation<'_>,
        _locus: NativeJoinLocus,
    ) -> Result<NodeKey, ImportedClauseFailure> {
        Ok(self
            .try_key_native(application, budget)
            .map_err(InputPreparationFailure::from)?)
    }
}
