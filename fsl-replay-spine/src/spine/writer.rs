// SPDX-License-Identifier: AGPL-3.0-or-later
//! A closed source operation. Only the producer selects the package binding.

#[cfg(any(test, feature = "fsl-package"))]
use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_exact::{Bounds, Cancel, StorageBudget};
use fsl_package_base::internal::source::ProtocolProvision;
use fsl_package_base::{
    CheckedPackage, Emission, EmitLimits, EmitRefusal, Import, LinkRefusal, TemporalClockSelection,
};
use fsl_semantics::check::{
    ContextSourcePreparedCheckRefusal, SourceCheckedGraph, SourcePreparation, SourceUseRefusal,
};
use fsl_semantics::library::LibraryName;

pub(super) mod private {
    pub trait WriterBinding {
        fn checked_occurrence(
            origin: &filament_exact::Origin,
        ) -> Option<filament_contract_model::CheckedOccurrence>;

        fn source_use_owner(&self) -> fsl_package_base::SourceUseOwnerIdentity;

        fn begin_for_e4(
            _limits: fsl_package_base::EmitLimits,
            _cancel: &filament_exact::Cancel,
        ) -> Option<Self>
        where
            Self: super::SourceWriter,
        {
            None
        }

        fn protocols_for_e4<'a>(
            owner: Option<&'a mut Self>,
            package: &'a fsl_package_base::CheckedPackage,
            selections: &[fsl_package_base::TemporalClockSelection],
            limits: fsl_package_base::EmitLimits,
            cancel: &filament_exact::Cancel,
            output: &std::sync::OnceLock<(
                fsl_semantics::check::SourceUseIdentity,
                fsl_package_base::EmittedPackage,
            )>,
        ) -> Result<
            fsl_package_base::internal::source::ProtocolProvision<'a>,
            fsl_package_base::EmitRefusal,
        >
        where
            Self: super::SourceWriter,
        {
            let owner = owner.ok_or(fsl_package_base::EmitRefusal::SourceUseOwnerRequired)?;
            <Self as super::SourceWriter>::protocols(
                owner,
                package,
                selections,
                limits,
                cancel,
                output,
            )
        }
    }
}

/// A source producer whose closure evidence is consumed by the strict reader.
/// A foreign implementation cannot be selected for a source compilation.
///
/// ```compile_fail,E0277
/// # use ix_trace_rs::trace;
/// # use std::collections::BTreeMap;
/// # use filament_exact::{Bounds, Cancel, StorageBudget};
/// # use fsl_semantics::check::{ContextSourcePreparedCheckRefusal, SourceCheckedGraph, SourcePreparation, SourceUseRefusal};
/// # use fsl_semantics::library::LibraryName;
/// # use fsl_package_base::{CheckedPackage, Emission, EmitLimits, EmitRefusal, Import, LinkRefusal, TemporalClockSelection};
/// # use fsl_package_base::internal::source::ProtocolProvision;
/// # use fsl_replay_spine::spine::SourceWriter;
/// struct Foreign;
/// impl SourceWriter for Foreign {
///
///     fn begin(limits: EmitLimits, bounds: &Bounds, storage: &StorageBudget) -> Self { unreachable!() }
///
///     fn prepare(
///         &mut self,
///         request: SourcePreparation<'_>,
///     ) -> Result<(), ContextSourcePreparedCheckRefusal<EmitRefusal>> { unreachable!() }
///
///     fn source_refusal(refusal: SourceUseRefusal<EmitRefusal>) -> EmitRefusal { unreachable!() }
///
///     fn link(
///         self,
///         graph: SourceCheckedGraph,
///         imports: Vec<Import>,
///         limits: EmitLimits,
///     ) -> Result<CheckedPackage, LinkRefusal> { unreachable!() }
///
///     fn selection(
///         source: fsl_foundation::source::provenance::RawSourceRef,
///         span: fsl_foundation::Span,
///         clock: filament_contract_model::ClockConfiguration,
///     ) -> TemporalClockSelection { unreachable!() }
///
///     fn dependency(
///         package: &CheckedPackage,
///         selections: &[TemporalClockSelection],
///         limits: EmitLimits,
///         cancel: &Cancel,
///     ) -> Result<std::sync::Arc<Emission>, EmitRefusal> { unreachable!() }
///
///     fn protocols<'a>(
///         package: &'a CheckedPackage,
///         selections: &[TemporalClockSelection],
///         limits: EmitLimits,
///         cancel: &Cancel,
///         output: &std::sync::OnceLock<(
///             fsl_semantics::check::SourceUseIdentity,
///             fsl_package_base::EmittedPackage,
///         )>,
///     ) -> Result<ProtocolProvision<'a>, EmitRefusal> { unreachable!() }
///
///     fn dependencies(
///         package: &CheckedPackage,
///         limits: EmitLimits,
///         admitted: Option<&fsl_package_read::AdmittedPackages>,
///     ) -> Result<BTreeMap<LibraryName, std::sync::Arc<Emission>>, fsl_package_read::ImportViewRefusal> { unreachable!() }
/// }
/// #[trace("FR-1051-AC-4")]
/// fn caller() {
///     fn requires_writer<W: fsl_replay_spine::spine::SourceWriter>() {}
///     requires_writer::<Foreign>();
/// }
/// ```
///
/// Producer operations needed during source compilation. One value owns the
/// original source-use allowance from preparation through linking. The E4
/// lifecycle resumes that owner from the linked package. The caller supplies
/// the model inputs, evaluator, checking mode, bounds and cancellation.
pub trait SourceWriter: Sized + private::WriterBinding {
    /// Start one operation with the specified allowance.
    fn begin(limits: EmitLimits, bounds: &Bounds, storage: &StorageBudget) -> Self;

    /// Prepare the declarations under this operation's budget.
    fn prepare(
        &mut self,
        request: SourcePreparation<'_>,
    ) -> Result<(), ContextSourcePreparedCheckRefusal<EmitRefusal>>;

    /// Preserve the original cause of a refused capture.
    fn source_refusal(refusal: SourceUseRefusal<EmitRefusal>) -> EmitRefusal;

    /// Consume the owner when linking its checked graph and imports.
    fn link(
        self,
        graph: SourceCheckedGraph,
        imports: Vec<Import>,
        limits: EmitLimits,
    ) -> Result<CheckedPackage, LinkRefusal>;

    /// Configure one source declaration under the producer's clock profile.
    fn selection(
        source: fsl_foundation::source::provenance::RawSourceRef,
        span: fsl_foundation::Span,
        clock: filament_contract_model::ClockConfiguration,
    ) -> TemporalClockSelection;

    /// Continue a dependency's original prepared operation.
    fn dependency(
        package: &CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
    ) -> Result<std::sync::Arc<Emission>, EmitRefusal>;

    /// Emit protocol evidence under an independent caller allowance.
    fn protocols<'a>(
        &'a mut self,
        package: &'a CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
        output: &std::sync::OnceLock<(
            fsl_semantics::check::SourceUseIdentity,
            fsl_package_base::EmittedPackage,
        )>,
    ) -> Result<ProtocolProvision<'a>, EmitRefusal>;

    /// Supply the missing dependency emissions for an independent reader.
    fn dependencies(
        package: &CheckedPackage,
        limits: EmitLimits,
        admitted: Option<&fsl_package_read::AdmittedPackages>,
    ) -> Result<BTreeMap<LibraryName, std::sync::Arc<Emission>>, fsl_package_read::ImportViewRefusal>;
}

#[cfg(any(test, feature = "fsl-package"))]
impl private::WriterBinding for fsl_package::UseEmissionBudget {
    #[implements("FR-367-AC-5")]
    fn checked_occurrence(
        origin: &filament_exact::Origin,
    ) -> Option<filament_contract_model::CheckedOccurrence> {
        fsl_package::checked_occurrence(origin)
    }

    fn source_use_owner(&self) -> fsl_package_base::SourceUseOwnerIdentity {
        self.owner_identity()
    }

    fn protocols_for_e4<'a>(
        owner: Option<&'a mut Self>,
        package: &'a CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
        output: &std::sync::OnceLock<(
            fsl_semantics::check::SourceUseIdentity,
            fsl_package_base::EmittedPackage,
        )>,
    ) -> Result<ProtocolProvision<'a>, EmitRefusal> {
        if owner.is_some() {
            return Err(EmitRefusal::SourceUseContextChanged);
        }
        let produced = fsl_package::original_source_operation(package)?.emit(
            &fsl_package::EmitRequest::new(limits)
                .selections(selections)
                .cancel(cancel)
                .protocol_results(),
        )?;
        if let Some(emission) = produced.emission() {
            output
                .set((
                    package.checker_record().source_use_identity(),
                    emission.package().clone(),
                ))
                .map_err(|_| EmitRefusal::SourceUseContextChanged)?;
        }
        Ok(produced.into())
    }
}

#[cfg(any(test, feature = "fsl-package"))]
impl SourceWriter for fsl_package::UseEmissionBudget {
    fn begin(limits: EmitLimits, bounds: &Bounds, storage: &StorageBudget) -> Self {
        Self::for_execution(limits, bounds, storage)
    }

    fn prepare(
        &mut self,
        request: SourcePreparation<'_>,
    ) -> Result<(), ContextSourcePreparedCheckRefusal<EmitRefusal>> {
        self.prepare_source_in_context(request)
    }

    fn source_refusal(refusal: SourceUseRefusal<EmitRefusal>) -> EmitRefusal {
        Self::source_refusal(refusal)
    }

    fn link(
        self,
        graph: SourceCheckedGraph,
        imports: Vec<Import>,
        limits: EmitLimits,
    ) -> Result<CheckedPackage, LinkRefusal> {
        self.link(graph, imports, limits)
    }

    fn selection(
        source: fsl_foundation::source::provenance::RawSourceRef,
        span: fsl_foundation::Span,
        clock: filament_contract_model::ClockConfiguration,
    ) -> TemporalClockSelection {
        Self::selection(source, span, clock)
    }

    fn dependency(
        package: &CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
    ) -> Result<std::sync::Arc<Emission>, EmitRefusal> {
        Self::dependency(package, selections, limits, cancel)
    }

    fn protocols<'a>(
        &'a mut self,
        package: &'a CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
        output: &std::sync::OnceLock<(
            fsl_semantics::check::SourceUseIdentity,
            fsl_package_base::EmittedPackage,
        )>,
    ) -> Result<ProtocolProvision<'a>, EmitRefusal> {
        self.protocols(package, selections, limits, cancel, output)
    }

    fn dependencies(
        package: &CheckedPackage,
        limits: EmitLimits,
        admitted: Option<&fsl_package_read::AdmittedPackages>,
    ) -> Result<BTreeMap<LibraryName, std::sync::Arc<Emission>>, fsl_package_read::ImportViewRefusal>
    {
        Self::dependencies(package, limits, admitted)
    }
}
