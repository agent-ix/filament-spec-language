// SPDX-License-Identifier: AGPL-3.0-or-later
//! An explicit E4 operation over authenticated source captures retained from its original check.

use super::*;
use ix_trace_rs::implements;
use std::sync::Arc;

enum Owner<'a> {
    Original(UseEmissionBudget),
    Caller(&'a mut UseEmissionBudget),
}

/// One explicit source emission operation. Continuing this value, or explicitly
/// resuming the original prepared operation, retains its cumulative ledger and
/// first denial. An independent request supplies another caller-owned budget;
/// it borrows the immutable retained captures, never partial earlier E4 output.
pub struct SourceEmissionOperation<'a> {
    pub(super) package: &'a CheckedPackage,
    owner: Owner<'a>,
}

impl<'a> SourceEmissionOperation<'a> {
    pub(crate) fn original(package: &'a CheckedPackage) -> Result<Self, EmitRefusal> {
        let owner = checked_data::source_use_owner(package)
            .ok_or(fsl_package_base::EmitRefusal::SourceUseOwnerRequired)?
            .lock()
            .map_err(|_| fsl_package_base::EmitRefusal::SourceUseOwnerPoisoned)?;
        if !owner
            .prepared_graph
            .as_ref()
            .is_some_and(|identity| identity.matches(package.checker_record()))
        {
            return Err(fsl_package_base::EmitRefusal::SourceUseOwnerRequired);
        }
        Ok(Self {
            package,
            owner: Owner::Original(UseEmissionBudget::from_shared(Arc::clone(
                checked_data::source_use_owner(package)
                    .ok_or(fsl_package_base::EmitRefusal::SourceUseOwnerRequired)?,
            ))),
        })
    }

    pub(crate) fn caller(
        package: &'a CheckedPackage,
        owner: &'a mut UseEmissionBudget,
    ) -> Result<Self, EmitRefusal> {
        let retained = checked_data::source_use_owner(package)
            .ok_or(fsl_package_base::EmitRefusal::SourceUseOwnerRequired)?;
        let grant = {
            let retained_owner = retained
                .lock()
                .map_err(|_| fsl_package_base::EmitRefusal::SourceUseOwnerPoisoned)?;
            if !retained_owner
                .prepared_graph
                .as_ref()
                .is_some_and(|identity| identity.matches(package.checker_record()))
            {
                return Err(fsl_package_base::EmitRefusal::SourceUseOwnerRequired);
            }
            retained_owner
                .retention_grant
                .clone()
                .unwrap_or_else(|| Arc::clone(retained))
        };
        // Flatten inherited grants: every borrower retains the original
        // source owner, rather than another borrower's operation state.
        if !grant
            .lock()
            .map_err(|_| fsl_package_base::EmitRefusal::SourceUseOwnerPoisoned)?
            .prepared_graph
            .as_ref()
            .is_some_and(|identity| identity.matches(package.checker_record()))
        {
            return Err(fsl_package_base::EmitRefusal::SourceUseOwnerRequired);
        }
        owner.retain_source_captures(package.checker_record(), grant)?;
        Ok(Self {
            package,
            owner: Owner::Caller(owner),
        })
    }

    pub(super) fn budget(&mut self) -> &mut UseEmissionBudget {
        match &mut self.owner {
            Owner::Original(owner) => owner,
            Owner::Caller(owner) => owner,
        }
    }

    /// The typed document nodes of this operation's emission, for tests that
    /// read the emitter's own nodes.
    #[cfg(test)]
    pub(crate) fn document_nodes(
        &mut self,
        regions: impl Fn(&Location) -> Option<SourceRegion>,
        limits: EmitLimits,
    ) -> Result<Vec<CheckedSemanticNodeV2>, EmitRefusal> {
        let package = self.package;
        let cancel = self.budget().cancel();
        emit_package_nodes(
            package,
            regions,
            |_| None,
            &cancel,
            EmitPackagePlan {
                decodes: &ir_decodes,
                temporal_selections: &[],
                limits,
                accounting_policy: EmitRequest::new(limits)
                    .selected_for(self.package)?
                    .selected_policy(),
            },
            true,
            None,
            &mut NoopEmitProbe,
            Some(self.budget()),
        )
        .map(|(_, nodes)| nodes)
    }

    /// Emit this operation's package for the request's purpose, charging the
    /// operation's cumulative ledger. Without a cancel handle it emits under
    /// the operation's original cancellation identity; with one, the caller
    /// must still supply that exact operation's cancel. The operation has no
    /// implicit cache or reset.
    ///
    /// Each purpose preserves source/metadata, clock, output, cancellation and
    /// original budget refusals; changing the operation context is refused.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn emit<P: EmitPurpose>(&mut self, request: &EmitRequest<'_, P>) -> P::Output<'a> {
        match request.selected_for(self.package) {
            Ok(request) => <P as purpose::Run>::within(&request, self),
            Err(refusal) => <P as purpose::Run>::refused(refusal),
        }
    }

    /// The handle an emission of this operation runs under.
    pub(super) fn cancel_for(&mut self, requested: Option<&Cancel>) -> Cancel {
        requested.cloned().unwrap_or_else(|| self.budget().cancel())
    }

    /// One pass of this explicit operation as `request` selects, with
    /// caller-placed `regions` when given.
    #[implements("FSpec-FR-322-AC-662", "FSpec-FR-322-AC-663", "FSpec-FR-322-AC-666")]
    pub(super) fn pass<P>(
        &mut self,
        request: &EmitRequest<'_, P>,
        regions: Option<&RegionResolver<'_>>,
    ) -> Result<Emission, EmitRefusal> {
        let cancel = self.cancel_for(request.cancel);
        let package = self.package;
        require_protocol_results_for_refusals(package)?;
        emit_placed(package, request, regions, &cancel, Some(self.budget()))
    }
}
