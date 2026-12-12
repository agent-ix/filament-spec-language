// SPDX-License-Identifier: AGPL-3.0-or-later
//! The package writer's binding of the compiler's source operations.

use std::collections::BTreeMap;

use filament_exact::Cancel;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_package_base::internal::source::{ProtocolProvision, SourceWriter};
use fsl_semantics::check::{
    PackageDeclarations, SourceCheckedGraph, SourcePreparedCheckRefusal, SourceUseRefusal,
};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::reward::RewardEvaluator;

use super::{
    link_with_prepared, original_source_operation, provide_closure_emissions,
    source_emission_operation, temporal_clock_selection, AdmittedPackages, CheckedPackage,
    Emission, EmitLimits, EmitRefusal, EmitRequest, Import, ImportViewRefusal, LinkRefusal,
    ProtocolEmission, TemporalClockSelection, UseEmissionBudget,
};

impl<'a> From<ProtocolEmission<'a>> for ProtocolProvision<'a> {
    fn from(value: ProtocolEmission<'a>) -> Self {
        Self {
            results: value.results,
            aggregate: value.aggregate,
            emission: value.emission,
        }
    }
}

impl SourceWriter for UseEmissionBudget {
    type Admitted = AdmittedPackages;
    type ClosureError = ImportViewRefusal;

    fn begin(limits: EmitLimits, cancel: &Cancel) -> Self {
        Self::new(limits, cancel)
    }

    fn prepare(
        &mut self,
        declarations: PackageDeclarations,
        mode: CheckMode,
        limits: CheckingLimits,
        evaluator: &dyn RewardEvaluator,
        continue_protocols: bool,
    ) -> Result<SourceCheckedGraph, SourcePreparedCheckRefusal<EmitRefusal>> {
        self.check_source(declarations, mode, limits, evaluator, continue_protocols)
    }

    fn source_refusal(refusal: SourceUseRefusal<EmitRefusal>) -> EmitRefusal {
        UseEmissionBudget::source_refusal(refusal)
    }

    fn link(
        self,
        graph: SourceCheckedGraph,
        imports: Vec<Import>,
        limits: EmitLimits,
    ) -> Result<CheckedPackage, LinkRefusal> {
        link_with_prepared(graph, imports, limits, self)
    }

    fn selection(
        source: fsl_foundation::source::provenance::RawSourceRef,
        span: fsl_foundation::Span,
        clock: filament_contract_model::ClockConfiguration,
    ) -> TemporalClockSelection {
        temporal_clock_selection(source, span, clock)
    }

    fn dependency(
        package: &CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
    ) -> Result<Emission, EmitRefusal> {
        original_source_operation(package)?.emit(
            &EmitRequest::new(limits)
                .selections(selections)
                .cancel(cancel)
                .dependency(),
        )
    }

    fn protocols<'a>(
        &'a mut self,
        package: &'a CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
    ) -> Result<ProtocolProvision<'a>, EmitRefusal> {
        source_emission_operation(package, self)?
            .emit(
                &EmitRequest::new(limits)
                    .selections(selections)
                    .cancel(cancel)
                    .protocol_results(),
            )
            .map(Into::into)
    }

    fn dependencies(
        package: &CheckedPackage,
        limits: EmitLimits,
        admitted: Option<&Self::Admitted>,
    ) -> Result<BTreeMap<LibraryName, Emission>, Self::ClosureError> {
        provide_closure_emissions(package, limits, admitted)
    }
}
