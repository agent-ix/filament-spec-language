// SPDX-License-Identifier: AGPL-3.0-or-later
//! An explicit E4 operation over authenticated source captures retained from its original check.

use super::*;
use ix_trace_rs::implements;
use std::sync::{Arc, MutexGuard};

enum Owner<'a> {
    Original(MutexGuard<'a, UseEmissionBudget>),
    Caller(&'a mut UseEmissionBudget),
}

/// One explicit source emission operation. Continuing this value, or explicitly
/// resuming the original prepared operation, retains its cumulative ledger and
/// first denial. An independent request supplies another caller-owned budget;
/// it borrows the immutable retained captures, never partial earlier E4 output.
pub struct SourceEmissionOperation<'a> {
    package: &'a CheckedPackage,
    owner: Owner<'a>,
}

impl<'a> SourceEmissionOperation<'a> {
    pub(crate) fn original(package: &'a CheckedPackage) -> Result<Self, EmitRefusal> {
        let owner = package
            .source_use_owner()
            .ok_or(EmitRefusal::SourceUseOwnerRequired)?
            .lock()
            .map_err(|_| EmitRefusal::SourceUseOwnerPoisoned)?;
        if !owner.prepared_for(package.graph()) {
            return Err(EmitRefusal::SourceUseOwnerRequired);
        }
        Ok(Self {
            package,
            owner: Owner::Original(owner),
        })
    }

    pub(crate) fn caller(
        package: &'a CheckedPackage,
        owner: &'a mut UseEmissionBudget,
    ) -> Result<Self, EmitRefusal> {
        let retained = package
            .source_use_owner()
            .ok_or(EmitRefusal::SourceUseOwnerRequired)?;
        let grant = {
            let retained_owner = retained
                .lock()
                .map_err(|_| EmitRefusal::SourceUseOwnerPoisoned)?;
            if !retained_owner.prepared_for(package.graph()) {
                return Err(EmitRefusal::SourceUseOwnerRequired);
            }
            retained_owner
                .retention_grant()
                .cloned()
                .unwrap_or_else(|| Arc::clone(retained))
        };
        // Flatten inherited grants: every borrower retains the original
        // source owner, rather than another borrower's operation state.
        if !grant
            .lock()
            .map_err(|_| EmitRefusal::SourceUseOwnerPoisoned)?
            .prepared_for(package.graph())
        {
            return Err(EmitRefusal::SourceUseOwnerRequired);
        }
        owner.retain_source_captures(package.graph(), grant)?;
        Ok(Self {
            package,
            owner: Owner::Caller(owner),
        })
    }

    fn budget(&mut self) -> &mut UseEmissionBudget {
        match &mut self.owner {
            Owner::Original(owner) => owner,
            Owner::Caller(owner) => owner,
        }
    }

    /// This operation's cancellation handle, for callers that must pass the
    /// owner's own context back unchanged.
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) fn cancel(&mut self) -> Cancel {
        self.budget().cancel()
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
            &ir_decodes,
            &[],
            limits,
            true,
            None,
            &mut NoopEmitProbe,
            Some(self.budget()),
        )
        .map(|(_, nodes)| nodes)
    }

    /// Emit this operation's package under [`EmitRequest`]. Without a cancel
    /// handle it emits under the operation's original cancellation identity;
    /// with one, the caller must still supply that exact operation's cancel.
    ///
    /// Without clock selections a complete emission is remembered for the
    /// package's importers; with them it is not. The operation never reads a
    /// remembered emission, and has no implicit cache or reset.
    /// # Errors
    /// Preserves source/metadata, clock, output, cancellation and original
    /// budget refusals; changing the operation context is refused.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn emit_checked<'r>(
        &mut self,
        request: impl Into<EmitRequest<'r>>,
    ) -> Result<Emission, EmitRefusal> {
        let EmitRequest {
            limits,
            temporal_selections,
            cancel,
        } = request.into();
        let cancel = cancel.cloned().unwrap_or_else(|| self.budget().cancel());
        if let Some(selections) = temporal_selections {
            return self.emit_pass(selections, &cancel, limits);
        }
        let emission = self.emit_pass(&[], &cancel, limits)?;
        if emission.omitted.is_empty() {
            self.package.remember_emission(&emission);
        }
        Ok(emission)
    }

    /// One pass of this explicit operation under `selections`.
    #[implements("FSpec-FR-322-AC-662", "FSpec-FR-322-AC-663", "FSpec-FR-322-AC-666")]
    fn emit_pass(
        &mut self,
        selections: &[TemporalClockSelection],
        cancel: &Cancel,
        limits: EmitLimits,
    ) -> Result<Emission, EmitRefusal> {
        let package = self.package;
        require_protocol_results_for_refusals(package)?;
        emit_package_nodes(
            package,
            |location| package.graph().region(location),
            |_| None,
            cancel,
            &ir_decodes,
            selections,
            limits,
            false,
            None,
            &mut NoopEmitProbe,
            Some(self.budget()),
        )
        .map(|(emission, _)| emission)
        .map_err(|refusal| locate_output_limit(refusal, package.graph()))
    }

    /// Emit with caller-placed regions, retaining native source-faithfulness checks.
    /// # Errors
    /// Preserves native region, budget and output refusals.
    #[implements("FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
    pub fn emit_package<'r>(
        &mut self,
        regions: impl Fn(&Location) -> Option<SourceRegion>,
        request: impl Into<EmitRequest<'r>>,
    ) -> Result<Emission, EmitRefusal> {
        let EmitRequest {
            limits,
            temporal_selections,
            cancel,
        } = request.into();
        let package = self.package;
        let cancel = cancel.cloned().unwrap_or_else(|| self.budget().cancel());
        require_protocol_results_for_refusals(package)?;
        emit_package_nodes(
            package,
            regions,
            |_| None,
            &cancel,
            &ir_decodes,
            temporal_selections.unwrap_or_default(),
            limits,
            false,
            None,
            &mut NoopEmitProbe,
            Some(self.budget()),
        )
        .map(|(emission, _)| emission)
        .map_err(|refusal| locate_output_limit(refusal, package.graph()))
    }

    /// Test-support form of [`emit_checked_with_fault`] under this operation's
    /// retained original source owner.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    #[implements("FSpec-FR-322-AC-666")]
    pub fn emit_checked_with_fault(
        &mut self,
        fault: impl Fn(&CheckedNodeId) -> Option<EmitRefusal>,
        limits: EmitLimits,
    ) -> Result<Emission, EmitRefusal> {
        let package = self.package;
        require_protocol_results_for_refusals(package)?;
        let graph = package.graph();
        let cancel = self.budget().cancel();
        emit_package_nodes(
            package,
            |location| graph.region(location),
            fault,
            &cancel,
            &ir_decodes,
            &[],
            limits,
            false,
            None,
            &mut NoopEmitProbe,
            Some(self.budget()),
        )
        .map(|(emission, _)| emission)
        .map_err(|refusal| locate_output_limit(refusal, graph))
    }

    /// Emit an analysis pass, retaining a graph only for missing clock selections.
    /// Each continuation uses this same explicit owner's original ledger.
    /// Absent selections are the empty table; an absent cancel handle is the
    /// operation's own.
    #[implements("FR-621-AC-31", "FSpec-FR-322-AC-666")]
    pub fn emit_for_analysis<'r>(
        &mut self,
        request: impl Into<EmitRequest<'r>>,
    ) -> crate::AnalysisEmission {
        let EmitRequest {
            limits,
            temporal_selections,
            cancel,
        } = request.into();
        let cancel = cancel.cloned().unwrap_or_else(|| self.budget().cancel());
        let package = self.package;
        emit_checked_for_analysis_impl(
            package,
            temporal_selections.unwrap_or_default(),
            &cancel,
            limits,
            Some(self.budget()),
        )
    }

    /// Emit protocol results within this explicit prepared source operation.
    /// # Errors
    /// Preserves original protocol, context, budget and emission refusals.
    #[implements("FR-869-AC-10", "FSpec-FR-322-AC-666")]
    pub fn emit_protocol_results<'r>(
        &mut self,
        request: impl Into<EmitRequest<'r>>,
    ) -> Result<ProtocolEmission<'a>, EmitRefusal> {
        let EmitRequest {
            limits,
            temporal_selections,
            cancel,
        } = request.into();
        let cancel = cancel.cloned().unwrap_or_else(|| self.budget().cancel());
        let package = self.package;
        emit_checked_protocol_results_impl(
            package,
            temporal_selections.unwrap_or_default(),
            &cancel,
            limits,
            &mut NoopEmitProbe,
            Some(self.budget()),
        )
    }

    /// Emit a library's one complete artifact and remember it for its importers.
    /// # Errors
    /// Preserves original explicit operation and E4 refusals.
    #[implements("FR-640-AC-17", "FSpec-FR-322-AC-666")]
    pub fn emit_dependency(
        &mut self,
        selections: &[TemporalClockSelection],
        cancel: &Cancel,
        limits: EmitLimits,
    ) -> Result<Emission, EmitRefusal> {
        let emission = self.emit_pass(selections, cancel, limits)?;
        if emission.omitted.is_empty() {
            self.package.remember_emission(&emission);
        }
        Ok(emission)
    }

    /// Test observer over the same original protocol emission operation.
    #[cfg(any(test, feature = "test-support"))]
    #[doc(hidden)]
    pub fn emit_protocol_results_with_probe<'r>(
        &mut self,
        request: impl Into<EmitRequest<'r>>,
        probe: &mut dyn EmitProbe,
    ) -> Result<ProtocolEmission<'a>, EmitRefusal> {
        let EmitRequest {
            limits,
            temporal_selections,
            cancel,
        } = request.into();
        let cancel = cancel.cloned().unwrap_or_else(|| self.budget().cancel());
        let package = self.package;
        emit_checked_protocol_results_impl(
            package,
            temporal_selections.unwrap_or_default(),
            &cancel,
            limits,
            probe,
            Some(self.budget()),
        )
    }
}
