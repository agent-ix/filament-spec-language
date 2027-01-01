// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-098's recompile, a service FR-1051 admits to checker code (B-11): the
//! request's limits, the recompile of its source unit against its
//! dependency input, and the recorded check modes it must reproduce.

use super::refusal::{DependencySelectionsCause, ReplayRefusal};
use crate::bounds::{BoundExceeded, ReplayLimits};
use crate::identity::DefinitionSourceRef;
use crate::limits::spine_limits::LimitAboveReader;
use crate::limits::spine_limits::StageLimits;
use crate::limits::CallerLimits;
use crate::request::{ReplayPackage, ReplayRequest, ReplayRequestRefusal};
use crate::spine::{
    self, CompileRefusal, DependencyInput, ParseRequest, SpineLimits, SuppliedLibrary,
};
use filament_exact::{Cancel, CancelCause, StorageBudget, StorageClass, Stop};
use fsl_foundation::exec::Exec;
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::Setting;
use fsl_foundation::SourceIdentity;
use fsl_package_base::CheckedPackage;
use fsl_replay_base::limits::CallerLimitsExt as _;
use fsl_replay_base::request::package::ReplayPackageExt as _;
use fsl_replay_base::request::ByteProvisionExt as _;
use fsl_replay_spine::spine::DependencyInputExt as _;
use fsl_replay_spine::spine::SourceWriter;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;
use std::collections::BTreeSet;
use std::mem::size_of;

mod preparation;
pub use preparation::prepare_frame_source;

#[doc(hidden)]
pub trait ParseCallCounter {
    fn record_source_parse(&mut self);
    fn record_package_parses(&mut self, count: usize);
}

#[doc(hidden)]
pub struct NoopParseCallCounter;

const _: () = assert!(size_of::<NoopParseCallCounter>() == 0);

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static NOOP_PARSE_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(any(test, feature = "test-support"))]
/// Reset the current thread’s test parse counter.
pub fn reset_noop_parse_calls() {
    NOOP_PARSE_CALLS.with(|calls| calls.set(0));
}

#[cfg(any(test, feature = "test-support"))]
/// Read the current thread’s test parse counter.
pub fn noop_parse_call_count() -> u64 {
    NOOP_PARSE_CALLS.with(std::cell::Cell::get)
}

impl ParseCallCounter for NoopParseCallCounter {
    #[inline(always)]
    fn record_source_parse(&mut self) {
        #[cfg(any(test, feature = "test-support"))]
        NOOP_PARSE_CALLS.with(|calls| calls.set(calls.get().saturating_add(1)));
    }

    fn record_package_parses(&mut self, _count: usize) {}
}

/// The limits a request replays under: every stage at the request's
/// `stage_limits` entry for its setting, or at its published default, and
/// `replay.input_bytes` from the library entry's own limits. An `s1.input_bytes`
/// entry above `replay.input_bytes` refuses before the recompile.
#[doc(hidden)]
pub fn request_limits(
    stage_limits: &StageLimits,
    value: filament_exact::ValueLimits,
    replay: ReplayLimits,
) -> Result<CallerLimits, ReplayRefusal> {
    let limits = CallerLimits::for_request(stage_limits, value, replay);
    if let Some(requested) = stage_limits.bound(Setting::S1InputBytes) {
        if requested > replay.input_bytes {
            return Err(ReplayRefusal::LimitAboveReader(LimitAboveReader {
                requested,
                reader: replay.input_bytes,
            }));
        }
    }
    Ok(limits)
}

/// Poll the route's cancellation and deadline; a stop is the route's own
/// stop record.
pub(crate) fn poll(exec: &Exec<'_>) -> Result<(), ReplayRefusal> {
    exec.poll().map_err(ReplayRefusal::Stopped)
}

/// A kernel stop on the route as its stop record; a semantic stop here is
/// a broken measurement invariant.
pub(crate) fn stopped(exec: &Exec<'_>, stop: Stop) -> ReplayRefusal {
    match exec.stop_record(stop) {
        Ok(record) => ReplayRefusal::Stopped(record),
        Err(_) => ReplayRefusal::Fault(InternalFault::new("replay", "measure-is-not-semantic")),
    }
}

/// A front-end stage that observed the route's cancellation or deadline, as
/// the route's own stop record.
fn cancelled(exec: &Exec<'_>, cause: CancelCause) -> ReplayRefusal {
    match exec.stop_record(Stop::Cancelled { cause }) {
        Ok(record) => ReplayRefusal::Stopped(record),
        Err(_) => ReplayRefusal::Fault(InternalFault::new("replay", "cancel-is-a-stop")),
    }
}

/// The recompile of a request's unit: its checked package and the bytes it
/// emits.
#[doc(hidden)]
pub struct Recompiled {
    binding: Option<(std::sync::Arc<()>, fsl_semantics::check::SourceUseIdentity)>,
    /// The recompiled in-process package, with the sources it came from.
    #[doc(hidden)]
    pub checked: spine::CheckedUnit,
    /// The recompiled package's v2 bytes.
    #[doc(hidden)]
    pub emitted: spine::EmittedUnit,
    /// The package the unit declares, by its source identity.
    #[doc(hidden)]
    pub package: LibraryName,
    /// The domain packages the recompile read, by package identity.
    #[doc(hidden)]
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
    /// The limits the models were normalized under.
    #[doc(hidden)]
    pub model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
}

impl Recompiled {
    /// A preflight may consume only its own compilation, including the graph
    /// actually checked before the request's package evidence was admitted.
    #[implements("FR-170-AC-4", "FR-128-AC-1", "FR-217-AC-1")]
    pub(crate) fn package_for(
        &self,
        request: &ReplayRequest,
    ) -> Result<&fsl_package_base::CheckedPackage, ReplayRefusal> {
        let package = self.checked.package();
        if self.binding.as_ref().is_some_and(|(admission, graph)| {
            std::sync::Arc::ptr_eq(admission, request.admission())
                && graph.matches(package.checker_record())
        }) {
            Ok(package)
        } else {
            Err(ReplayRefusal::Request(
                ReplayRequestRefusal::AdmissionMismatch,
            ))
        }
    }

    /// The unit's own package, the one a one-segment function name resolves in.
    #[doc(hidden)]
    pub fn own(&self) -> Declaring<'_> {
        Declaring {
            package: self.checked.package(),
            library: &self.package,
            imported: false,
        }
    }

    /// The package that declares a `function` target's function: the unit's
    /// own, or the checked package of the direct import `owner` names (FR-121:
    /// `CheckedPackage::dependencies` holds only direct imports, built from the
    /// request's dependency lock).
    #[doc(hidden)]
    pub fn declaring<'a>(
        &'a self,
        owner: Option<&'a LibraryName>,
    ) -> Result<Declaring<'a>, ReplayRefusal> {
        let Some(owner) = owner else {
            return Ok(self.own());
        };
        let package = self
            .checked
            .package()
            .dependencies()
            .get(owner)
            .ok_or_else(|| ReplayRefusal::UnknownOwner {
                owner: owner.clone(),
                package: self.package.clone(),
            })?;
        Ok(Declaring {
            package,
            library: owner,
            imported: true,
        })
    }
}

/// The checked package a replayed function is declared in, with the name its
/// refusals pair the function with.
#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct Declaring<'a> {
    #[doc(hidden)]
    pub package: &'a CheckedPackage,
    #[doc(hidden)]
    pub library: &'a LibraryName,
    /// The package is a direct import's, not the unit's own.
    #[doc(hidden)]
    pub imported: bool,
}

mod unit {
    use super::*;
    /// The one source unit a spine run recompiles: its identity, the library name
    /// its nodes are keyed under, its display path and its bytes.
    pub struct SpineUnit<'a> {
        /// Identity of the admitted source.
        pub identity: &'a SourceIdentity,
        /// Library name used to qualify the source nodes.
        pub package: &'a LibraryName,
        /// Display path for compiler diagnostics.
        pub path: &'a str,
        /// Bytes submitted to the spine.
        pub bytes: &'a [u8],
    }

    fn refusal(exec: &Exec<'_>, failure: spine::FrontEndFailure) -> ReplayRefusal {
        match failure {
            fsl_foundation::diagnostic::StageFailure::Cancelled(cause) => {
                super::cancelled(exec, cause)
            }
            fsl_foundation::diagnostic::StageFailure::RefusedWithPayload(
                refusal,
                protocol_results,
            ) if !protocol_results.protocol_results.is_empty() => {
                ReplayRefusal::RecompileWithProtocolResults {
                    refusal: *refusal,
                    protocol_results: protocol_results.protocol_results,
                    pointer: None,
                }
            }
            fsl_foundation::diagnostic::StageFailure::LimitWithPayload(limit, protocol_results)
                if !protocol_results.protocol_results.is_empty() =>
            {
                ReplayRefusal::RecompileWithProtocolResults {
                    refusal: Box::new(CompileRefusal::Limit(limit)),
                    protocol_results: protocol_results.protocol_results,
                    pointer: None,
                }
            }
            failure => match spine::refusal_or_fault(failure) {
                Ok(refusal) => ReplayRefusal::Recompile {
                    refusal,
                    pointer: None,
                },
                Err(spine::FrontEndStop::Cancelled(cause)) => super::cancelled(exec, cause),
                Err(spine::FrontEndStop::Kernel(stop)) => super::stopped(exec, stop),
                Err(spine::FrontEndStop::Fault(fault)) => ReplayRefusal::Fault(fault),
            },
        }
    }

    pub(in crate::execute) struct UnitInputs<'a> {
        pub unit: SpineUnit<'a>,
        pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        pub dependencies: &'a DependencyInput,
        pub execution_points: &'a spine::StateClauseExecutionPoints,
        pub temporal_selections: &'a [fsl_package_base::TemporalClockSelection],
        pub integer_division: Option<filament_checked::integer_division::AdmittedIntegerDivision>,
        pub limits: SpineLimits,
    }

    pub(in crate::execute) fn compile_unit(
        inputs: UnitInputs<'_>,
        check: impl FnOnce(
            spine::CheckSubject<'_>,
            spine::UnitCheckOptions<'_>,
        ) -> Result<
            fsl_foundation::diagnostic::Staged<spine::CheckedUnit>,
            spine::FrontEndFailure,
        >,
        package_unit: impl FnOnce(
            &spine::CheckedUnit,
            &[fsl_package_base::TemporalClockSelection],
            spine::PackageEmissionLimits,
            &Cancel,
        ) -> Result<
            fsl_foundation::diagnostic::Staged<spine::EmittedUnit>,
            spine::FrontEndFailure,
        >,
        exec: &Exec<'_>,
    ) -> Result<Recompiled, ReplayRefusal> {
        let UnitInputs {
            unit,
            packages,
            dependencies,
            execution_points,
            temporal_selections,
            integer_division,
            limits,
        } = inputs;
        let SpineUnit {
            identity: unit,
            package,
            path,
            bytes,
        } = unit;
        #[cfg(any(test, feature = "test-support"))]
        SPINE_RUNS.with(|runs| runs.set(runs.get() + 1));
        let cancel = exec.bounds().cancel();
        let parsed = spine::parse_for_continuation(
            &ParseRequest {
                source: unit,
                path,
                bytes,
            },
            limits.source,
            cancel,
        )
        .map_err(|failure| refusal(exec, failure))?
        .into_value();
        let models = spine::select(
            &parsed,
            packages,
            limits.model,
            exec.bounds(),
            exec.storage().budget(),
        )
            .map_err(|failure| refusal(exec, failure))?
            .into_value();
        let checked = check(
            spine::CheckSubject {
                parsed: &parsed,
                execution_points: Some(execution_points),
            },
            spine::UnitCheckOptions {
                integer_division,
                temporal_selections,
                ..spine::UnitCheckOptions::new(
                    package.as_str().to_owned(),
                    &models,
                    dependencies,
                    limits,
                    exec.bounds(),
                    exec.storage().budget(),
                )
            },
        )
        .map_err(|failure| refusal(exec, failure))?
        .into_value();
        let emitted = package_unit(&checked, temporal_selections, limits.package, cancel)
            .map_err(|failure| refusal(exec, failure))?
            .into_value();
        Ok(Recompiled {
            binding: None,
            checked,
            emitted,
            package: package.clone(),
            packages: packages.clone(),
            model_limits: limits.model,
        })
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "spine inputs plus selected temporal clocks"
    )]
    /// Recompile a single source with its authored clock and execution selections.
    #[cfg(feature = "test-support")]
    pub fn run_spine_with_temporal_selections_and_execution_points<W: SourceWriter>(
        unit: SpineUnit<'_>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        dependencies: &DependencyInput,
        execution_points: &spine::StateClauseExecutionPoints,
        temporal_selections: &[fsl_package_base::TemporalClockSelection],
        integer_division: Option<filament_checked::integer_division::AdmittedIntegerDivision>,
        function_modes: Option<
            &std::collections::BTreeMap<String, filament_semantic_value::checking::CheckMode>,
        >,
        limits: SpineLimits,
        exec: &Exec<'_>,
    ) -> Result<Recompiled, ReplayRefusal> {
        compile_unit(
            UnitInputs {
                unit,
                packages,
                dependencies,
                execution_points,
                temporal_selections,
                integer_division,
                limits,
            },
            |subject, options| spine::check_for_continuation::<W>(subject, options, function_modes),
            spine::package_with_temporal_selections::<W>,
            exec,
        )
    }

    #[cfg(test)]
    mod stop_mapping_tests {
        use super::*;
        use filament_exact::{
            Bounds, Cancel, CancelCause, Needed, PhysicalStop, StorageBudget, StorageClass, Stop,
        };
        use fsl_foundation::diagnostic::StageFailure;
        use fsl_foundation::exec::StorageOwner;
        use fsl_foundation::stop_record::StopCause;

        fn exec(bounds: &Bounds) -> Exec<'_> {
            let storage = StorageBudget::new(StorageClass::Builder, 64);
            Exec::route_root(
                bounds,
                StorageOwner::new(storage, "storage.builder_bytes"),
            )
        }

        #[test]
        fn physical_workspace_stop_remains_an_incomplete_stop() {
            let bounds = Bounds::new(crate::exec_fixture::LIMITS, Cancel::new());
            let exec = exec(&bounds);
            let stop = Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Workspace,
                bound: 0,
                requested: Needed::Exact(1),
            });
            let refusal = super::refusal(&exec, StageFailure::Stopped(stop));
            assert!(matches!(
                refusal,
                ReplayRefusal::Stopped(record)
                    if record.cause == StopCause::StorageLimit
                        && record.setting == Some("storage.builder_bytes")
            ));
        }

        #[test]
        fn cancelled_stage_remains_a_cancelled_stop() {
            let bounds = Bounds::new(crate::exec_fixture::LIMITS, Cancel::new());
            let exec = exec(&bounds);
            let refusal = super::refusal(
                &exec,
                StageFailure::Cancelled(CancelCause::Requested),
            );
            assert!(matches!(
                refusal,
                ReplayRefusal::Stopped(record)
                    if record.cause == StopCause::Cancelled
            ));
        }

        #[test]
        fn stage_fault_remains_a_fault() {
            let bounds = Bounds::new(crate::exec_fixture::LIMITS, Cancel::new());
            let exec = exec(&bounds);
            let fault = InternalFault::new("front-end", "test-fault");
            let refusal = super::refusal(&exec, StageFailure::Fault(fault.clone()));
            assert!(matches!(
                refusal,
                ReplayRefusal::Fault(found)
                    if found.stage() == fault.stage()
                        && found.invariant() == fault.invariant()
            ));
        }
    }
}
pub(super) use unit::{compile_unit, UnitInputs};
#[cfg(feature = "test-support")]
pub use unit::{run_spine_with_temporal_selections_and_execution_points, SpineUnit};
#[cfg(not(feature = "test-support"))]
pub(crate) use unit::SpineUnit;

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static SPINE_RUNS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(any(test, feature = "test-support"))]
/// Read the number of spine invocations on this test thread.
pub fn spine_run_count() -> u64 {
    SPINE_RUNS.with(std::cell::Cell::get)
}

/// Recompile the request's one source unit from the byte provision against
/// the dependency input its `dependencies` entries build, with every domain
/// package the provision carries under its package identity as I1's
/// package input, applying ADR-015 D-4's seven rules in order: each rule
/// over every entry, in entry order, before the next.
#[doc(hidden)]
#[implements("FR-071-AC-7", "FR-098-AC-1")]
pub fn recompile<W: SourceWriter>(
    request: &ReplayRequest,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &CallerLimits,
    exec: &Exec<'_>,
) -> Result<Recompiled, ReplayRefusal> {
    recompile_with_temporal_selections::<W>(request, packages, limits, &[], exec)
}

/// [`recompile`] for a replay route: under the published value limits, with the
/// cancel handle and the storage of `route`. The request's `value_limits` bound
/// argument conversion, environment admission and the call, not the compile.
#[doc(hidden)]
#[implements("FR-098-AC-9")]
pub fn recompile_under_published_limits<W: SourceWriter>(
    request: &ReplayRequest,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &CallerLimits,
    route: &Exec<'_>,
) -> Result<Recompiled, ReplayRefusal> {
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        route.bounds().cancel(),
    );
    recompile::<W>(
        request,
        packages,
        limits,
        &Exec::route_root(&bounds, route.storage().clone()),
    )
}

pub(crate) fn recompile_with_temporal_selections<W: SourceWriter>(
    request: &ReplayRequest,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &CallerLimits,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
    exec: &Exec<'_>,
) -> Result<Recompiled, ReplayRefusal> {
    recompile_with_temporal_selections_and_counter::<W, _>(
        request,
        packages,
        limits,
        temporal_selections,
        &mut NoopParseCallCounter,
        exec,
    )
}

#[implements("NFR-141-AC-5")]
#[implements("NFR-141-AC-30")]
#[doc(hidden)]
#[implements("FR-071-AC-7", "FR-098-AC-1")]
pub fn recompile_with_temporal_selections_and_counter<W: SourceWriter, C: ParseCallCounter>(
    request: &ReplayRequest,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &CallerLimits,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
    parse_calls: &mut C,
    exec: &Exec<'_>,
) -> Result<Recompiled, ReplayRefusal> {
    crate::execute::recompile::poll(exec)?;
    request
        .validate_execution(limits.replay, false)
        .map_err(ReplayRefusal::Request)?;
    let admitted = request_limits(request.stage_limits(), limits.value, limits.replay)?;
    if *limits != admitted {
        return Err(ReplayRefusal::Request(
            ReplayRequestRefusal::AdmissionMismatch,
        ));
    }
    let provide = |reference: &DefinitionSourceRef| {
        request
            .byte_provision()
            .shared_source(reference)
            .map(OfferedSource::Shared)
    };
    let input = RecompileInput {
        package: request.package(),
        package_name: request.package_name(),
        sources: request.sources(),
        dependencies: request.dependencies(),
        refinement_internals: request.refinement_internals(),
        documents: request.byte_provision().documents().collect(),
        provide: &provide,
        encoded_input_bytes: request.encoded_input_bytes(),
        replay_limits: limits.replay,
    };
    let (mut compiled, _) = recompile_input::<W, C>(
        &input,
        packages,
        limits,
        temporal_selections,
        parse_calls,
        exec,
    )?;
    compiled.binding = Some((
        std::sync::Arc::clone(request.admission()),
        compiled
            .checked
            .package()
            .checker_record()
            .source_use_identity(),
    ));
    Ok(compiled)
}

#[implements("FR-121-AC-42", "FR-121-AC-43", "FR-121-AC-45")]
#[implements("FR-357-AC-21")]
fn recompile_input<W: SourceWriter, C: ParseCallCounter>(
    request: &RecompileInput<'_>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &CallerLimits,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
    parse_calls: &mut C,
    exec: &Exec<'_>,
) -> Result<(Recompiled, Box<filament_contract_model::CheckedPackageV2>), ReplayRefusal> {
    // Rule 1: strictly ascending identities, before anything is built.
    for (index, pair) in request.dependencies().windows(2).enumerate() {
        crate::execute::recompile::poll(exec)?;
        if let [before, entry] = pair {
            if entry.identity() <= before.identity() {
                return Err(ReplayRefusal::DependencySelections(
                    DependencySelectionsCause::Unordered {
                        index: index + 1,
                        identity: entry.identity().clone(),
                    },
                ));
            }
        }
    }
    // Rule 2: the proved package's and each dependency's sources name
    // non-empty sets of unique source units, independent of request order.
    // Parse package documents once for this request and reuse the same
    // request-local input for owner checks and later admission.
    let definition_documents = DefinitionDocumentOwners::from_request(request, Some(packages));
    let sources = package_sources(request, &definition_documents, exec)?;
    let library_sources = request
        .dependencies()
        .iter()
        .enumerate()
        .map(|(index, entry)| {
            canonical_dependency_sources(index, entry.sources(), &definition_documents, exec)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let provided = |reference: &DefinitionSourceRef| provide_source(exec, request.provide, reference);
    // Rule 3: the dependency input.
    let libraries = request
        .dependencies()
        .iter()
        .zip(library_sources)
        .map(|(entry, references)| {
            references
                .into_iter()
                .map(|reference| {
                    Ok(SuppliedLibrary {
                        identity: entry.identity().as_str().to_owned(),
                        source: labels(reference),
                        path: reference.identity().to_owned(),
                        bytes: provided(reference)?.retain(),
                    })
                })
                .collect::<Result<Vec<_>, ReplayRefusal>>()
        })
        .collect::<Result<Vec<_>, ReplayRefusal>>()?;
    let dependencies = DependencyInput::new_shared(libraries.iter().map(|units| {
        units
            .first()
            .expect("dependency sources are non-empty")
            .clone()
    }))
    .map_err(ReplayRefusal::DependencyInput)?;
    let dependencies = request.dependencies().iter().zip(libraries).try_fold(
        dependencies,
        |dependencies, (entry, units)| {
            dependencies
                .with_shared_library_units(entry.identity().as_str(), units)
                .map_err(ReplayRefusal::DependencyInput)
        },
    )?;
    let supplied_internals = request
        .dependencies()
        .iter()
        .filter_map(|entry| {
            entry.refinement_internals().map(|rows| {
                internals_value(rows).map(|value| (entry.identity().as_str().to_owned(), value))
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let dependencies = dependencies
        .with_refinement_internals(supplied_internals)
        .map_err(ReplayRefusal::DependencyInput)?;
    for source in &sources {
        crate::execute::recompile::poll(exec)?;
        dependencies
            .check_unit_owner(&labels(source))
            .map_err(ReplayRefusal::DependencyInput)?;
    }
    parse_calls.record_package_parses(packages.parse_count());
    // Rule 4: the recompile.
    let package_name =
        LibraryName::new(request.package_name()).map_err(ReplayRefusal::InvalidPackageName)?;
    let units = supplied_source_units(&sources, |reference| {
        provided(reference).map(OfferedSource::bytes)
    })?;
    // FR-640-AC-8: without explicit selections the recompile reads its
    // clocks from the proving package's `temporal_bindings` rows; a replay
    // request carries no `clocks` member of its own.
    let read;
    let clocks = if temporal_selections.is_empty() {
        read = request.package().clocks()?;
        RecompileClocks::ByName(&read)
    } else {
        RecompileClocks::Explicit(temporal_selections)
    };
    crate::execute::recompile::poll(exec)?;
    let integer_division = request
        .package()
        .admit_integer_division(|| crate::execute::recompile::poll(exec))?
        .map_err(|_| ReplayRequestRefusal::AdmissionMismatch)?;
    let (compiled, evidence) = run_spine_units::<W, _>(
        SpineUnitRun {
            units: &units,
            package: &package_name,
            packages,
            dependencies: &dependencies,
            clocks,
            integer_division,
            limits: limits.spine,
            refinement_internals: request.refinement_internals(),
            check_mode: request.package().check_mode(),
            function_modes: &request.package().function_modes(),
            external_package_bytes: &request.external_package_allowance(),
            exec,
        },
        parse_calls,
    )
    .map_err(|failure| {
        locate_dependency_clock_refusal(
            request.package(),
            locate_supplied_refinement_internals(
                request.dependencies(),
                request.refinement_internals(),
                failure,
            ),
        )
    })?;
    // Rule 6: every entry names a selection of the recompiled closure.
    let selections = compiled.checked.package().dependency_selections();
    for entry in request.dependencies() {
        crate::execute::recompile::poll(exec)?;
        if !selections.contains_key(entry.identity()) {
            return Err(ReplayRefusal::DependencySelections(
                DependencySelectionsCause::Unselected {
                    identity: entry.identity().clone(),
                },
            ));
        }
    }
    check_recorded_modes(request.package().functions(), compiled.emitted.emission())?;
    crate::execute::recompile::poll(exec)?;
    // The strict read holds its own live storage, bounded by
    // `i2.read_storage_bytes` and not by the route's working storage.
    let read_storage = StorageBudget::new(
        StorageClass::Workspace,
        limits.spine.imports.read_storage_bytes,
    );
    let proved = request.package().admit_bounded(
        &evidence,
        limits.spine.imports,
        exec.bounds(),
        &read_storage,
    )
    .map_err(|refusal| ReplayRefusal::PackageWithIdentity {
        refusal,
        identity: request.sources().first().and_then(|source| {
            fsl_foundation::source::provenance::RawSourceRef::new(
                source.authority().to_owned(),
                source.identity().to_owned(),
            )
            .ok()
        }),
    })?;
    Ok((compiled, proved))
}

#[cfg(any(test, feature = "test-support"))]
test_support_public!(pub(super),
/// Compose the request location only when the genuine compiler owner path
/// identifies an explicitly supplied list. Ordinary compile failures stay intact.
fn locate_refinement_internals(
    request: &ReplayRequest,
    failure: ReplayRefusal,
) -> ReplayRefusal {
    locate_supplied_refinement_internals(
        request.dependencies(), request.refinement_internals(), failure,
    )
}
);

#[implements("FR-350-AC-16", "FR-121-AC-42")]
fn locate_supplied_refinement_internals(
    dependencies: &[crate::request::DependencyEntry],
    root_internals: Option<&[filament_contract_model::CheckedRefinementInternal]>,
    failure: ReplayRefusal,
) -> ReplayRefusal {
    let (refusal, protocol_results) = match failure {
        ReplayRefusal::Recompile { refusal, .. } => (refusal, None),
        ReplayRefusal::RecompileWithProtocolResults {
            refusal,
            protocol_results,
            ..
        } => (refusal, Some(protocol_results)),
        other => return other,
    };
    let pointer = refinement_internals_pointer(dependencies, root_internals, &refusal);
    match pointer {
        Some(pointer) => ReplayRefusal::RefinementInternals {
            refusal,
            pointer,
            protocol_results,
        },
        None => match protocol_results {
            Some(protocol_results) => ReplayRefusal::RecompileWithProtocolResults {
                refusal,
                protocol_results,
                pointer: None,
            },
            None => ReplayRefusal::Recompile {
                refusal,
                pointer: None,
            },
        },
    }
}

fn locate_dependency_clock_refusal(
    package: &ReplayPackage,
    failure: ReplayRefusal,
) -> ReplayRefusal {
    let (refusal, protocol_results) = match failure {
        ReplayRefusal::Recompile { refusal, .. } => (refusal, None),
        ReplayRefusal::RecompileWithProtocolResults {
            refusal,
            protocol_results,
            ..
        } => (refusal, Some(protocol_results)),
        other => return other,
    };
    let mut current = refusal.as_ref();
    let mut nested_dependency = false;
    let mut clock_refusal = None;
    loop {
        match current {
            CompileRefusal::Dependency { refusal, .. } => {
                nested_dependency = true;
                current = refusal;
            }
            CompileRefusal::Emit(
                fsl_package_base::EmitRefusal::ClockSelection(selection),
                region,
            ) => {
                clock_refusal = Some((selection, region));
                break;
            }
            _ => break,
        }
    }
    let fsl_replay_clock = clock_refusal.and_then(|(selection, region)| {
        let dependency_locus = nested_dependency
            || region
                .as_ref()
                .is_some_and(|region| !package.is_program_source(region.source()));
        let (cause, clock) = fsl_package_base::internal::clock_selection_refusal_fields(selection);
        let unused_dependency_row =
            *cause == fsl_package_base::ClockSelectionCause::UnusedClockSelection;
        (dependency_locus || unused_dependency_row)
            .then(|| package.dependency_clock_pointer(clock, *cause))
            .flatten()
    });
    match fsl_replay_clock {
        Some(pointer) => ReplayRefusal::Recompile {
            refusal,
            pointer: Some(pointer),
        },
        None => match protocol_results {
            Some(protocol_results) => ReplayRefusal::RecompileWithProtocolResults {
                refusal,
                protocol_results,
                pointer: None,
            },
            None => ReplayRefusal::Recompile {
                refusal,
                pointer: None,
            },
        },
    }
}

#[implements("FR-350-AC-16", "FR-121-AC-42")]
fn refinement_internals_pointer(
    dependencies: &[crate::request::DependencyEntry],
    root_internals: Option<&[filament_contract_model::CheckedRefinementInternal]>,
    refusal: &CompileRefusal,
) -> Option<String> {
    let (owner, refusal) = match refusal {
        CompileRefusal::Dependency { path, refusal } => (Some(path.last()?), refusal.as_ref()),
        refusal => (None, refusal),
    };
    let CompileRefusal::Check { refusals } = refusal else {
        return None;
    };
    let fsl_semantics::check::CheckCause::Refinement(refinement) = &*refusals.head().refusal.cause
    else {
        return None;
    };
    let fsl_semantics::check::RefinementCause::InternalList(defect) = &refinement.cause else {
        return None;
    };
    let prefix = match owner {
        Some(owner) => {
            // ADR-015 rule 1 has already rejected duplicate identities. The
            // compiler's actual dependency path names this unique supplied row.
            let (index, entry) = dependencies
                .iter()
                .enumerate()
                .find(|(_, entry)| entry.identity() == owner)?;
            entry.refinement_internals()?;
            format!("/dependencies/{index}/refinement_internals")
        }
        None => {
            root_internals?;
            "/package/lock/refinement_internals".to_owned()
        }
    };
    Some(format!("{prefix}{}", defect.pointer))
}

fn internals_value(
    rows: &[filament_contract_model::CheckedRefinementInternal],
) -> Result<serde_json::Value, ReplayRefusal> {
    serde_json::to_value(rows).map_err(|_| {
        ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "typed-refinement-internals-serialize",
        ))
    })
}

/// A dependency entry's source references in canonical owner order, else
/// the entry's [`ReplayRefusal::DependencySources`].
#[implements("FR-121-AC-42", "FR-121-AC-43")]
fn canonical_dependency_sources<'a>(
    index: usize,
    references: &'a [DefinitionSourceRef],
    definition_documents: &DefinitionDocumentOwners,
    exec: &Exec<'_>,
) -> Result<Vec<&'a DefinitionSourceRef>, ReplayRefusal> {
    canonical_sources(references, definition_documents, exec, |reason| {
        ReplayRefusal::DependencySources { index, reason }
    })
}

/// Validate a non-empty list of unique, non-definition-document source
/// references and return it in canonical authority and identity order.
#[implements("FR-121-AC-42", "FR-121-AC-43")]
fn canonical_sources<'a>(
    references: &'a [DefinitionSourceRef],
    definition_documents: &DefinitionDocumentOwners,
    exec: &Exec<'_>,
    refuse: impl Fn(&'static str) -> ReplayRefusal,
) -> Result<Vec<&'a DefinitionSourceRef>, ReplayRefusal> {
    if references.is_empty() {
        return Err(refuse("the list is empty"));
    }
    for (second, source) in references.iter().enumerate() {
        crate::execute::recompile::poll(exec)?;
        if references[..second].iter().any(|earlier| {
            earlier.authority() == source.authority() && earlier.identity() == source.identity()
        }) {
            return Err(refuse("an owner is repeated"));
        }
        if definition_documents.contains(source) {
            return Err(refuse("a source reference names a definition document"));
        }
    }
    let mut canonical = references.iter().collect::<Vec<_>>();
    canonical.sort_by(|left, right| {
        left.authority()
            .as_bytes()
            .cmp(right.authority().as_bytes())
            .then_with(|| left.identity().as_bytes().cmp(right.identity().as_bytes()))
    });
    Ok(canonical)
}
fn provide_source<T>(
    exec: &Exec<'_>,
    provision: &dyn Fn(&DefinitionSourceRef) -> Option<T>,
    reference: &DefinitionSourceRef,
) -> Result<T, ReplayRefusal> {
    poll(exec)?;
    // The decoded replay request requires a complete provision.
    provision(reference).ok_or_else(|| ReplayRefusal::Fault(InternalFault::new(
        "replay", "decoded-request-byte-provision-complete",
    )))
}

// Borrow each admitted definition's actual source bytes in canonical order.
fn supplied_source_units<'a>(
    sources: &[&DefinitionSourceRef],
    provide: impl Fn(&DefinitionSourceRef) -> Result<&'a [u8], ReplayRefusal>,
) -> Result<Vec<(SourceIdentity, String, &'a [u8])>, ReplayRefusal> {
    sources.iter().map(|source| {
        Ok((labels(source), source.identity().to_owned(), provide(source)?))
    }).collect()
}

enum OfferedSource<'a> {
    Borrowed(&'a [u8]),
    Shared(&'a std::sync::Arc<Vec<u8>>),
}

impl<'a> OfferedSource<'a> {
    fn bytes(self) -> &'a [u8] {
        match self {
            Self::Borrowed(bytes) => bytes,
            Self::Shared(bytes) => bytes.as_slice(),
        }
    }

    fn retain(self) -> std::sync::Arc<Vec<u8>> {
        match self {
            Self::Borrowed(bytes) => std::sync::Arc::new(bytes.to_vec()),
            Self::Shared(bytes) => std::sync::Arc::clone(bytes),
        }
    }
}

struct RecompileInput<'a> {
    package: &'a ReplayPackage,
    package_name: &'a str,
    sources: &'a [DefinitionSourceRef],
    dependencies: &'a [crate::request::DependencyEntry],
    refinement_internals: Option<&'a [filament_contract_model::CheckedRefinementInternal]>,
    documents: Vec<&'a [u8]>,
    provide: &'a dyn Fn(&DefinitionSourceRef) -> Option<OfferedSource<'a>>,
    encoded_input_bytes: usize,
    replay_limits: ReplayLimits,
}

impl RecompileInput<'_> {
    fn package(&self) -> &ReplayPackage {
        self.package
    }
    fn package_name(&self) -> &str {
        self.package_name
    }
    fn sources(&self) -> &[DefinitionSourceRef] {
        self.sources
    }
    fn dependencies(&self) -> &[crate::request::DependencyEntry] {
        self.dependencies
    }
    fn refinement_internals(
        &self,
    ) -> Option<&[filament_contract_model::CheckedRefinementInternal]> {
        self.refinement_internals
    }
    fn external_package_allowance(
        &self,
    ) -> impl Fn(usize) -> Result<(), fsl_foundation::diagnostic::LimitExceeded> {
        crate::request::decoder::external_package_allowance(
            self.encoded_input_bytes,
            self.replay_limits,
        )
    }
}

struct DefinitionDocumentOwners {
    source_owners: BTreeSet<(String, String)>,
    package_identities: BTreeSet<String>,
}
impl DefinitionDocumentOwners {
    #[implements("FR-121-AC-41")]
    fn from_request(
        request: &RecompileInput<'_>,
        packages: Option<&fsl_semantics::model::intake::ModelPackageInput>,
    ) -> Self {
        let source_owners = request
            .documents
            .iter()
            .copied()
            .filter(|bytes| fsl_semantics::model::observation::document_format(bytes).is_some())
            .filter_map(fsl_semantics::model::observation::document_reference)
            .map(|document| (document.authority, document.identity))
            .collect();
        let package_identities = packages
            .map(|packages| packages.keys().cloned().collect())
            .unwrap_or_default();
        Self {
            source_owners,
            package_identities,
        }
    }

    fn contains(&self, source: &DefinitionSourceRef) -> bool {
        self.source_owners
            .contains(&(source.authority().to_owned(), source.identity().to_owned()))
            || self.package_identities.contains(source.identity())
    }
}
/// The proved package's source references in canonical owner order.
fn package_sources<'a>(
    request: &'a RecompileInput<'_>,
    definition_documents: &DefinitionDocumentOwners,
    exec: &Exec<'_>,
) -> Result<Vec<&'a DefinitionSourceRef>, ReplayRefusal> {
    canonical_sources(
        request.sources(),
        definition_documents,
        exec,
        ReplayRefusal::PackageSources,
    )
}

/// The clock configurations a recompile compiles under: the caller's
/// explicit selections, keyed by declaration locus, or the `clocks` by clock
/// name read from the proving package (FR-640-AC-8).
#[derive(Clone, Copy)]
enum RecompileClocks<'a> {
    Explicit(&'a [fsl_package_base::TemporalClockSelection]),
    ByName(&'a spine::RequestClocks),
}

struct SpineUnitRun<'a> {
    exec: &'a Exec<'a>,
    units: &'a [(SourceIdentity, String, &'a [u8])],
    package: &'a LibraryName,
    packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &'a DependencyInput,
    clocks: RecompileClocks<'a>,
    integer_division: Option<filament_checked::integer_division::AdmittedIntegerDivision>,
    limits: SpineLimits,
    refinement_internals: Option<&'a [filament_contract_model::CheckedRefinementInternal]>,
    check_mode: filament_semantic_value::checking::CheckMode,
    function_modes:
        &'a std::collections::BTreeMap<String, filament_semantic_value::checking::CheckMode>,
    /// The `replay.input_bytes` allowance the closure's library packages are
    /// charged against as each is emitted.
    external_package_bytes:
        &'a dyn Fn(usize) -> Result<(), fsl_foundation::diagnostic::LimitExceeded>,
}

/// A library-package charge that crossed `replay.input_bytes` is the
/// request's [`BoundExceeded`] refusal, not a recompile refusal.
fn external_package_bound(refusal: ReplayRefusal) -> ReplayRefusal {
    let ReplayRefusal::Recompile {
        refusal: compile, ..
    } = &refusal
    else {
        return refusal;
    };
    match replay_input_limit(compile) {
        Some(limit) => ReplayRequestRefusal::BoundExceeded(BoundExceeded {
            bound: limit.configured_bound(),
            actual: limit.actual(),
        })
        .into(),
        None => refusal,
    }
}

/// The `replay.input_bytes` limit `refusal` reports, seen through a library
/// path that wraps it.
fn replay_input_limit(
    refusal: &CompileRefusal,
) -> Option<&fsl_foundation::diagnostic::LimitExceeded> {
    let mut refusal = refusal;
    while let CompileRefusal::Dependency { refusal: inner, .. } = refusal {
        refusal = inner.as_ref();
    }
    match refusal {
        CompileRefusal::Limit(limit) if limit.setting() == Setting::ReplayInputBytes => Some(limit),
        _ => None,
    }
}

#[implements("FR-121-AC-42", "FR-121-AC-43")]
fn run_spine_units<W: SourceWriter, C: ParseCallCounter>(
    input: SpineUnitRun<'_>,
    parse_calls: &mut C,
) -> Result<(Recompiled, filament_contract_model::CheckedPackageEvidence), ReplayRefusal> {
    let SpineUnitRun {
        exec,
        units,
        package,
        packages,
        dependencies,
        clocks,
        integer_division,
        limits,
        refinement_internals,
        check_mode,
        function_modes,
        external_package_bytes,
    } = input;
    #[cfg(any(test, feature = "test-support"))]
    SPINE_RUNS.with(|runs| runs.set(runs.get() + 1));
    let refusal = |failure: spine::FrontEndFailure| match failure {
        fsl_foundation::diagnostic::StageFailure::Cancelled(cause) => cancelled(exec, cause),
        fsl_foundation::diagnostic::StageFailure::RefusedWithPayload(refusal, protocol_results)
            if !protocol_results.protocol_results.is_empty() =>
        {
            ReplayRefusal::RecompileWithProtocolResults {
                refusal: *refusal,
                protocol_results: protocol_results.protocol_results,
                pointer: None,
            }
        }
        fsl_foundation::diagnostic::StageFailure::LimitWithPayload(limit, protocol_results)
            if !protocol_results.protocol_results.is_empty() =>
        {
            ReplayRefusal::RecompileWithProtocolResults {
                refusal: Box::new(CompileRefusal::Limit(limit)),
                protocol_results: protocol_results.protocol_results,
                pointer: None,
            }
        }
        failure => match spine::refusal_or_fault(failure) {
            Ok(refusal) => ReplayRefusal::Recompile {
                refusal,
                pointer: None,
            },
            Err(spine::FrontEndStop::Cancelled(cause)) => cancelled(exec, cause),
            Err(spine::FrontEndStop::Kernel(stop)) => stopped(exec, stop),
            Err(spine::FrontEndStop::Fault(fault)) => ReplayRefusal::Fault(fault),
        },
    };
    let requests = units
        .iter()
        .map(|(identity, path, bytes)| ParseRequest {
            source: identity,
            path,
            bytes,
        })
        .collect::<Vec<_>>();
    spine::preflight_unit_list(&requests, dependencies).map_err(|refusal| {
        ReplayRefusal::Recompile {
            refusal,
            pointer: None,
        }
    })?;
    let parsed = requests
        .iter()
        .map(|request| {
            parse_calls.record_source_parse();
            spine::parse_for_continuation(request, limits.source, exec.bounds().cancel())
                .map(|parsed| parsed.into_value())
                .map_err(&refusal)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let admitted = spine::admit_parsed_unit_list(parsed, dependencies).map_err(|refusal| {
        ReplayRefusal::Recompile {
            refusal,
            pointer: None,
        }
    })?;
    let models = spine::select_units(
        &admitted,
        packages,
        limits.model,
        limits.source,
        exec.bounds(),
        exec.storage().budget(),
    )
        .map_err(&refusal)?
        .into_value();
    let check_selections: Vec<_> = match clocks {
        RecompileClocks::Explicit(selections) => selections.to_vec(),
        RecompileClocks::ByName(clocks) => admitted
            .units()
            .iter()
            .flat_map(|unit| crate::spine::request_check_selections::<W>(clocks, unit))
            .collect(),
    };
    let checked = spine::check_units_controlled::<W>(
        &admitted,
        spine::UnitCheckOptions {
            temporal_selections: &check_selections,
            integer_division,
            clocks: match clocks {
                RecompileClocks::Explicit(_) => None,
                RecompileClocks::ByName(clocks) => Some(clocks),
            },
            refinement_internals: refinement_internals
                .map(internals_value)
                .transpose()?
                .as_ref(),
            check_mode: Some(check_mode),
            ..spine::UnitCheckOptions::new(
                package.as_str().to_owned(),
                &models,
                dependencies,
                limits,
                exec.bounds(),
                exec.storage().budget(),
            )
        },
        spine::CheckControls {
            external_package_bytes: Some(external_package_bytes),
            continue_protocol_refusals: true,
            function_modes: Some(function_modes),
            extension_catalog: None,
        },
    )
    .map_err(&refusal)
    .map_err(external_package_bound)?
    .into_value();
    let checked = checked.into_iter().next().ok_or_else(|| {
        ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "non-empty-package-has-checked-unit",
        ))
    })?;
    let package_selections = match clocks {
        RecompileClocks::Explicit(selections) => selections.to_vec(),
        RecompileClocks::ByName(clocks) => {
            let units: Vec<_> = admitted.units().iter().collect();
            crate::spine::request_package_selections::<W>(clocks, &checked, &units).map_err(
                |refusal| ReplayRefusal::Recompile {
                    refusal,
                    pointer: None,
                },
            )?
        }
    };
    let emitted = spine::package_with_temporal_selections::<W>(
        &checked,
        &package_selections,
        limits.package,
        exec.bounds().cancel(),
    )
    .map_err(&refusal)?
    .into_value();
    let evidence = spine::admission_evidence::<W>(
        &models,
        &checked,
        &emitted,
        limits.imports,
        limits.package.emit(),
        exec.bounds().cancel(),
    )
    .map_err(|refusal| match *refusal {
        spine::RunRefusal::Compile(refusal) => ReplayRefusal::Recompile {
            refusal,
            pointer: None,
        },
        refusal => ReplayRefusal::PackageEvidence(Box::new(refusal)),
    })?;
    Ok((
        Recompiled {
            binding: None,
            checked,
            emitted,
            package: package.clone(),
            packages: packages.clone(),
            model_limits: limits.model,
        },
        evidence,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::FixtureContext;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-636", "TC-1165", "FR-282-AC-21")]
    fn source_provision_observes_cancellation_after_a_real_source() {
        const FIRST: &[u8] = b"language \"ix:native\" edition \"1-draft\";\n";
        const NEXT: &[u8] = b"profile v = \"filament.value.complete/v1\";\n";
        let first = DefinitionSourceRef::new("test".into(), "a.native".into());
        let next = DefinitionSourceRef::new("test".into(), "b.native".into());
        let selected = [&first, &next];

        for expected in [None, Some(CancelCause::Requested), Some(CancelCause::Deadline)] {
            let cancel = Cancel::new();
            let fixture = FixtureContext::new().with_cancel(cancel.clone());
            let exec = Exec::route_root(fixture.bounds(), fsl_foundation::exec::StorageOwner::new(
                fixture.storage().clone(), "storage.builder_bytes",
            ));
            let visits = std::cell::Cell::new(0);
            let provision = |reference: &DefinitionSourceRef| {
                visits.set(visits.get() + 1);
                if reference == &first {
                    if let Some(cause) = expected {
                        cancel.cancel(cause);
                    }
                    Some(FIRST)
                } else {
                    assert_eq!(reference, &next);
                    Some(NEXT)
                }
            };
            let result = supplied_source_units(&selected, |reference| provide_source(&exec, &provision, reference));
            if let Some(cause) = expected {
                assert_eq!(visits.get(), 1);
                assert!(matches!(result, Err(ReplayRefusal::Stopped(record))
                    if record.cause == fsl_foundation::stop_record::StopCause::from(cause)));
            } else {
                let units = result.unwrap();
                assert_eq!(visits.get(), 2);
                assert_eq!((units[0].2, units[1].2), (FIRST, NEXT));
            }
        }
    }
}

/// A source reference's two FR-001 labels.
fn labels(reference: &DefinitionSourceRef) -> SourceIdentity {
    SourceIdentity::new(reference.authority(), reference.identity())
}

test_support_public!(pub(super),
/// FR-098-AC-34: [`verify_recorded_modes`] over the recompile's function nodes,
/// read from its typed nodes (not its bytes) with each id spelled as the
/// emitted bytes spell it, the form `function_records` reads from the
/// proving package.
#[implements("FR-098-AC-34")]
fn check_recorded_modes(
    recorded: &[crate::request::FunctionRecord],
    recompiled: &fsl_package_base::Emission,
) -> Result<(), ReplayRefusal> {
    let recompiled_modes = recompiled
        .function_check_modes()
        .iter()
        .map(|(id, mode)| {
            (
                filament_canonical::to_vec(id, filament_canonical::Limits::new(u64::MAX))
                    .unwrap_or_default(),
                mode.map(str::to_owned),
            )
        })
        .collect();
    verify_recorded_modes(recorded, &recompiled_modes)
}
);

/// FR-098-AC-34: every function the proving package records is rechecked
/// under exactly the mode it records; a function whose recompile records
/// another mode, or none, is refused at its node. `recompiled_modes` is the
/// recompile's recorded mode by canonical node id.
#[implements("FR-098-AC-34")]
fn verify_recorded_modes(
    recorded: &[crate::request::FunctionRecord],
    recompiled_modes: &std::collections::BTreeMap<Vec<u8>, Option<String>>,
) -> Result<(), ReplayRefusal> {
    for record in recorded {
        if recompiled_modes.get(&record.node_id) != Some(&record.mode) {
            return Err(ReplayRefusal::Request(
                crate::ReplayRequestRefusal::PackageMember {
                    pointer: format!(
                        "/package/semantic_graph/nodes/{}/check_mode",
                        record.position
                    ),
                    cause: crate::PackageMemberCause::CheckModeMismatch,
                },
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod external_package_bound_tests {
    use crate::bounds::BoundExceeded;
    use crate::execute::recompile::{external_package_bound, CompileRefusal, ReplayRequestRefusal};
    use crate::execute::refusal::ReplayRefusal;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use fsl_semantics::library::LibraryName;

    fn crossing() -> LimitExceeded {
        LimitExceeded::new(Setting::ReplayInputBytes, 10, 25)
    }

    fn expected() -> BoundExceeded {
        BoundExceeded {
            bound: 10,
            actual: 25,
        }
    }

    /// QSL-2849, FR-255-AC-1: the library-package charge that crosses
    /// `replay.input_bytes` surfaces as the request's `BoundExceeded`, with the
    /// same message, whether or not a library path wraps it.
    #[test]
    fn a_library_package_charge_surfaces_as_the_request_bound_refusal() {
        let direct = ReplayRefusal::Recompile {
            refusal: Box::new(CompileRefusal::Limit(crossing())),
            pointer: None,
        };
        let nested = ReplayRefusal::Recompile {
            refusal: Box::new(CompileRefusal::Dependency {
                path: vec![LibraryName::new("test/z").expect("a library name")],
                refusal: crate::spine::NestedRefusal::new(CompileRefusal::Limit(crossing())),
            }),
            pointer: None,
        };
        for refusal in [direct, nested] {
            let mapped = external_package_bound(refusal);
            assert_eq!(
                mapped.to_string(),
                ReplayRequestRefusal::BoundExceeded(expected()).to_string()
            );
            assert!(matches!(
                mapped,
                ReplayRefusal::Request(ReplayRequestRefusal::BoundExceeded(found))
                    if found == expected()
            ));
        }
    }
}

#[cfg(test)]
mod deep_dependency_tests {
    use crate::execute::recompile::replay_input_limit;
    use crate::spine::CompileRefusal;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::setting::Setting;
    use ix_trace_rs::trace;

    /// FR-356-AC-5: `replay_input_limit` sees through a 100,000-deep
    /// dependency chain on a 512 KiB stack, and dropping the chain is
    /// iterative too (FR-356-AC-8).
    #[trace("FR-356-AC-5", "FR-356-AC-8")]
    #[test]
    fn replay_input_limit_walks_a_deep_dependency_chain_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut refusal =
                    CompileRefusal::Limit(LimitExceeded::new(Setting::ReplayInputBytes, 1, 2));
                for _ in 0..100_000 {
                    refusal = CompileRefusal::Dependency {
                        path: Vec::new(),
                        refusal: crate::spine::NestedRefusal::new(refusal),
                    };
                }
                assert!(replay_input_limit(&refusal).is_some());
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }
}
