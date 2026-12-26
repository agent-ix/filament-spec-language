// SPDX-License-Identifier: AGPL-3.0-or-later
//! A genuine graph from another check cannot discharge this source request.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use super::SourceWriter;
use filament_contract_model::ClockConfiguration;
use filament_exact::{Bounds, Cancel, StorageBudget};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::{SourceIdentity, Span};
use fsl_package::UseEmissionBudget;
use fsl_package_base::internal::checked_package::{set_source_use_owner, source_use_owner};
use fsl_package_base::internal::source::ProtocolProvision;
use fsl_package_base::{
    CheckedPackage, Emission, EmitLimits, EmitRefusal, Import, LinkRefusal, TemporalClockSelection,
    UseEmissionBudgetState,
};
use fsl_package_read::{AdmittedPackages, ImportViewRefusal};
use fsl_semantics::check::{
    ContextSourcePreparedCheckRefusal, SourceCheckedGraph, SourcePreparation, SourceUseRefusal,
};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::trace;

use super::{
    check, parse, refusal_or_fault, select, CheckedUnit, CompileRefusal, DependencyInput,
    FrontEndFailure, ParseRequest, SpineLimits, UnitCheckOptions,
};

fn compile<W: super::SourceWriter>() -> Result<CheckedUnit, FrontEndFailure> {
    compile_named::<W>("original")
}

fn compile_named<W: super::SourceWriter>(name: &str) -> Result<CheckedUnit, FrontEndFailure> {
    compile_under::<W>(name, &Cancel::new())
}

/// Compile under `cancel`, which every later emission of the unit's source-use
/// owner must present (FSpec FR-322-AC-666).
fn compile_under<W: super::SourceWriter>(
    name: &str,
    cancel: &Cancel,
) -> Result<CheckedUnit, FrontEndFailure> {
    let limits = SpineLimits::default();
    let bounds = crate::route::route_bounds(crate::route::test_limits(), cancel);
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    let parsed = parse(
        &ParseRequest {
            source: &SourceIdentity::new("test", name),
            path: "source.native",
            bytes: br#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function f using v(): Boolean pure { true }
"#,
        },
        limits.source,
        cancel,
    )?
    .into_value();
    let models = select(
        &parsed,
        &Default::default(),
        limits.model,
        &bounds,
        &storage,
    )?
    .into_value();
    check::<W>(
        &parsed,
        UnitCheckOptions::new(
            name.into(),
            &models,
            &DependencyInput::default(),
            limits,
            &bounds,
            &storage,
        ),
    )
    .map(|stage| stage.into_value())
}

// Run a second complete compilation, even with identical names and source bytes.
fn other_package() -> CheckedPackage {
    let checked = compile::<UseEmissionBudget>().expect("independent check succeeds");
    let package = Arc::clone(checked.shared_package());
    drop(checked);
    Arc::try_unwrap(package).expect("the fixture releases its single checked unit")
}

struct Substitute<
    const AT_LINK: bool,
    const STRIP_OWNER: bool = false,
    const SWAP: bool = false,
    const FOREIGN_OWNER: bool = false,
>(UseEmissionBudget);

impl<const A: bool, const B: bool, const C: bool, const D: bool>
    super::writer::private::WriterBinding for Substitute<A, B, C, D>
{
    fn checked_occurrence(
        origin: &filament_exact::Origin,
    ) -> Option<filament_contract_model::CheckedOccurrence> {
        fsl_package::checked_occurrence(origin)
    }

    fn source_use_owner(&self) -> fsl_package_base::SourceUseOwnerIdentity {
        self.0.owner_identity()
    }

    fn begin_for_e4(limits: EmitLimits, cancel: &Cancel) -> Option<Self> {
        Some(Self(UseEmissionBudget::new(limits, cancel)))
    }
}

impl<const AT_LINK: bool, const STRIP_OWNER: bool, const SWAP: bool, const FOREIGN_OWNER: bool>
    SourceWriter for Substitute<AT_LINK, STRIP_OWNER, SWAP, FOREIGN_OWNER>
{
    fn begin(limits: EmitLimits, bounds: &Bounds, storage: &StorageBudget) -> Self {
        Self(UseEmissionBudget::for_execution(limits, bounds, storage))
    }

    fn prepare(
        &mut self,
        request: SourcePreparation<'_>,
    ) -> Result<(), ContextSourcePreparedCheckRefusal<EmitRefusal>> {
        if AT_LINK {
            self.0.prepare_source_in_context(request)
        } else {
            let _other = other_package();
            Ok(())
        }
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
        if STRIP_OWNER {
            return Ok(CheckedPackage::link(graph));
        }
        let mut package = self.0.link(graph, imports, limits)?;
        if FOREIGN_OWNER {
            let foreign = {
                let owner = source_use_owner(&package).expect("original source-use owner");
                let state = owner.lock().expect("unpoisoned source-use owner");
                Arc::new(Mutex::new(UseEmissionBudgetState {
                    bounds: state.bounds.clone(),
                    storage: state.storage.clone(),
                    use_location_storage: state.use_location_storage,
                    prepared_graph: state.prepared_graph.clone(),
                    retention_grant: None,
                }))
            };
            set_source_use_owner(&mut package, foreign);
            return Ok(package);
        }
        Ok(other_package())
    }

    fn selection(
        source: RawSourceRef,
        span: Span,
        clock: ClockConfiguration,
    ) -> TemporalClockSelection {
        UseEmissionBudget::selection(source, span, clock)
    }

    fn dependency(
        package: &CheckedPackage,
        selections: &[TemporalClockSelection],
        limits: EmitLimits,
        cancel: &Cancel,
    ) -> Result<std::sync::Arc<Emission>, EmitRefusal> {
        UseEmissionBudget::dependency(package, selections, limits, cancel)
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
        let own = std::sync::OnceLock::new();
        let mut first = self.0.protocols(
            package,
            selections,
            limits,
            cancel,
            if SWAP { &own } else { output },
        )?;
        if SWAP {
            let other =
                compile_under::<UseEmissionBudget>("second", cancel).expect("second real package");
            let replacement =
                super::package::<UseEmissionBudget>(&other, SpineLimits::default().package, cancel)
                    .expect("second real emission")
                    .into_value();
            let alternate = replacement.shared_emission().clone();
            let alternate = Arc::try_unwrap({
                drop(replacement);
                alternate
            })
            .expect("the replacement emission is still uniquely owned");
            assert_ne!(alternate.package().name(), package.checked().package_name());
            assert!(output
                .set((
                    package.checker_record().source_use_identity(),
                    alternate.package().clone(),
                ))
                .is_ok());
            first.emission = Some(alternate);
            return Ok(first);
        }
        let second = std::sync::OnceLock::new();
        let mut other = UseEmissionBudget::new(limits, cancel);
        let emission = other
            .protocols(package, selections, limits, cancel, &second)?
            .emission;
        assert_eq!(
            first
                .emission
                .as_ref()
                .expect("original output")
                .package()
                .bytes(),
            emission
                .as_ref()
                .expect("repeated output")
                .package()
                .bytes()
        );
        first.emission = emission;
        Ok(first)
    }

    fn dependencies(
        package: &CheckedPackage,
        limits: EmitLimits,
        admitted: Option<&AdmittedPackages>,
    ) -> Result<BTreeMap<LibraryName, std::sync::Arc<Emission>>, ImportViewRefusal> {
        UseEmissionBudget::dependencies(package, limits, admitted)
    }
}

#[test]
#[trace("FSpec-FR-322-AC-666")]
fn another_successful_preparation_cannot_complete_the_original_request() {
    let error = compile::<Substitute<false>>().expect_err("the original request was skipped");
    assert!(matches!(
        *refusal_or_fault(error).expect("typed refusal"),
        CompileRefusal::Emit(EmitRefusal::SourceUseOwnerRequired, _)
    ));
}

#[test]
#[trace("FSpec-FR-322-AC-666")]
fn a_linked_package_from_a_second_check_of_identical_bytes_is_refused() {
    let error = compile::<Substitute<true>>().expect_err("the linked graph was substituted");
    assert!(matches!(
        *refusal_or_fault(error).expect("typed refusal"),
        CompileRefusal::Link(LinkRefusal::SourceUseOwnerRequired)
    ));
}

#[test]
#[trace("FSpec-FR-322-AC-666")]
fn the_original_checked_graph_without_its_prepared_owner_is_refused() {
    let error = compile::<Substitute<true, true>>().expect_err("the link discarded its owner");
    assert!(matches!(
        *refusal_or_fault(error).expect("typed refusal"),
        CompileRefusal::Link(LinkRefusal::SourceUseOwnerRequired)
    ));
}

#[test]
#[trace("FSpec-FR-322-AC-666")]
fn the_original_checked_graph_with_a_foreign_owner_is_refused() {
    let error = compile::<Substitute<true, false, false, true>>()
        .expect_err("the link replaced its original source-use owner");
    assert!(matches!(
        *refusal_or_fault(error).expect("typed refusal"),
        CompileRefusal::Link(LinkRefusal::SourceUseOwnerRequired)
    ));
}

#[test]
#[trace("FSpec-FR-322-AC-666")]
fn identical_bytes_from_a_second_operation_on_the_same_checked_graph_are_refused() {
    let checked = compile::<UseEmissionBudget>().expect("original owner");
    let result = super::package::<Substitute<true>>(
        &checked,
        SpineLimits::default().package,
        &Cancel::new(),
    );
    let error = result.expect_err("second operation replaced the original emission");
    assert!(matches!(
        *refusal_or_fault(error).expect("typed refusal"),
        CompileRefusal::Emit(EmitRefusal::SourceUseContextChanged, _)
    ));
}

#[test]
#[trace("FSpec-FR-322-AC-666", "FR-282-AC-20")]
fn a_second_emission_with_a_consistent_writer_receipt_is_refused() {
    let checked = compile::<UseEmissionBudget>().expect("original owner");
    let result = super::package::<Substitute<true, false, true>>(
        &checked,
        SpineLimits::default().package,
        &Cancel::new(),
    );
    let failure = result.expect_err("swapped emission cannot stand for the original source");
    assert!(matches!(
        *refusal_or_fault(failure).expect("typed refusal"),
        CompileRefusal::Emit(EmitRefusal::SourceUseContextChanged, _)
    ));
}
