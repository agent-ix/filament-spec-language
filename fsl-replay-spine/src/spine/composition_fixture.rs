// SPDX-License-Identifier: AGPL-3.0-or-later
// Test-only composition of the four public lifecycle operations.
use fsl_replay_spine::spine::lifecycle::{check_units_controlled, CheckControls};
use fsl_replay_spine::spine::{
    admit_parsed_unit_list, check, package, parse, refusal_or_fault, select, select_units,
    AdmittedModels, CheckedUnit, CompileRefusal, DependencyInput, EmittedUnit, ParseRequest,
    SpineLimits, UnitCheckOptions,
};
use filament_semantic_value::checking::CheckMode;
use fsl_foundation::{source::Source, SourceIdentity};
use fsl_package_base as pkg;
use std::{collections::BTreeMap, sync::Arc};

/// One unit through all four operations, over a handle nobody cancels: the
/// compile the spine's unit tests use to build their fixtures. Production
/// callers compose the operations themselves.
pub struct ComposedUnit {
    /// The S4 in-process package.
    pub package: Arc<pkg::CheckedPackage>,
    /// The emitted wire bytes for the compiled package.
    pub emitted: pkg::EmittedPackage,
    /// The source and evidence retained with the emitted package.
    pub emitted_unit: EmittedUnit,
    /// The unit's own source.
    pub source: Source,
    /// The checked unit returned by S3 and S4.
    pub checked: CheckedUnit,
    /// The admitted model set selected for this unit.
    pub models: AdmittedModels,
}

#[derive(Debug)]
/// A fixture composition's refusal, cancellation, raw stop, or internal fault.
pub enum ComposeFailure {
    /// The front end refused the source or reached a configured limit.
    Compile(Box<CompileRefusal>),
    /// The caller's cancellation handle stopped the composition.
    Cancelled(filament_exact::CancelCause),
    /// A bounded kernel operation stopped; retain its exact cause.
    Stopped(filament_exact::Stop),
    /// An internal invariant failed.
    Fault(filament_semantic_value::catalog::InternalFault),
}

impl From<Box<CompileRefusal>> for ComposeFailure {
    fn from(refusal: Box<CompileRefusal>) -> Self {
        Self::Compile(refusal)
    }
}

impl std::fmt::Debug for ComposedUnit {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ComposedUnit")
            .field("package", &self.package)
            .field("emitted", &self.emitted)
            .field("emitted_unit", &self.emitted_unit)
            .field("source", &self.source)
            .field("checked", &self.checked)
            .field("models", &self.models)
            .finish()
    }
}

/// [`ComposedUnit`] of `bytes` under `limits`.
pub fn compose(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
) -> Result<ComposedUnit, ComposeFailure> {
    compose_in_mode(
        source,
        path,
        bytes,
        packages,
        dependencies,
        limits,
        ComposeModes {
            check_mode: None,
            function_modes: &BTreeMap::new(),
        },
    )
}

/// Function-body checking modes for a composed test unit.
pub struct ComposeModes<'a> {
    pub check_mode: Option<CheckMode>,
    pub function_modes: &'a BTreeMap<String, CheckMode>,
}

/// [`compose`] with every function body checked under `check_mode` (`None`
/// is `Linked`), the way a `Kernel` package is produced.
#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
)]
pub fn compose_in_mode(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    modes: ComposeModes<'_>,
) -> Result<ComposedUnit, ComposeFailure> {
    let ComposeModes {
        check_mode,
        function_modes,
    } = modes;
    let bounds = fsl_replay_spine::route::test_bounds();
    let cancel = bounds.cancel();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        fsl_replay_spine::route::DEFAULT_BUILDER_BYTES,
    );
    let refusal = |failure| match refusal_or_fault(failure) {
        Ok(refusal) => ComposeFailure::Compile(refusal),
        Err(fsl_replay_spine::spine::lifecycle::FrontEndStop::Cancelled(cause)) => {
            ComposeFailure::Cancelled(cause)
        }
        Err(fsl_replay_spine::spine::lifecycle::FrontEndStop::Kernel(stop)) => {
            ComposeFailure::Stopped(stop)
        }
        Err(fsl_replay_spine::spine::lifecycle::FrontEndStop::Fault(fault)) => {
            ComposeFailure::Fault(fault)
        }
    };
    let parsed = parse(
        &ParseRequest {
            source: &source,
            path,
            bytes,
        },
        limits.source,
        cancel,
    )
    .map_err(refusal)?
    .into_value();
    let models = select(&parsed, packages, limits.model, &bounds, &storage)
        .map_err(refusal)?
        .into_value();
    let checked = if let Some(check_mode) = check_mode {
        let admitted = admit_parsed_unit_list(vec![parsed], dependencies)?;
        let models = select_units(
            &admitted,
            packages,
            limits.model,
            limits.source,
            &bounds,
            &storage,
        )
            .map_err(refusal)?
            .into_value();
        check_units_controlled::<fsl_package::UseEmissionBudget>(
            &admitted,
            UnitCheckOptions {
                check_mode: Some(check_mode),
                ..UnitCheckOptions::new(
                    "fixture".to_owned(),
                    &models,
                    dependencies,
                    limits,
                    &bounds,
                    &storage,
                )
            },
            CheckControls {
                function_modes: Some(function_modes),
                ..CheckControls::default()
            },
        )
        .map_err(refusal)?
        .into_value()
        .into_iter()
        .next()
        .expect("one admitted unit checks to one unit")
    } else {
        check::<fsl_package::UseEmissionBudget>(
            &parsed,
            fsl_replay_spine::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                dependencies,
                limits,
                &bounds,
                &storage,
            ),
        )
        .map_err(refusal)?
        .into_value()
    };
    let emitted = package::<fsl_package::UseEmissionBudget>(&checked, limits.package, cancel)
        .map_err(refusal)?
        .into_value();
    record_declarations(checked.package());
    let emitted_package = emitted.package().clone();
    Ok(ComposedUnit {
        emitted: emitted_package,
        emitted_unit: emitted,
        source: checked.source().clone(),
        package: checked.shared_package().clone(),
        checked,
        models,
    })
}

thread_local! {
    /// The `declaration` occurrence of each function of each composed
    /// package, by the callable's own node key: the key a `function` replay
    /// request carries for the predicate claim (FR-098).
    static DECLARATIONS: std::cell::RefCell<BTreeMap<filament_exact::NodeKey, filament_semantic_value::provenance::OccurrenceKey>> =
        const { std::cell::RefCell::new(BTreeMap::new()) };
}

/// Remember the `declaration` occurrence of each function of `package`.
fn record_declarations(package: &pkg::CheckedPackage) {
    use filament_exact::{Origin, Role};
    use filament_semantic_value::provenance::OccurrenceKey;
    let graph = package.checker_record();
    for state in (0..).map_while(|index| graph.checked().functions().function_state(index)) {
        if let Some(callable) = graph.checked().functions().callable(state.name()) {
            let bounds = fsl_replay_spine::route::test_bounds();
            let exec = fsl_replay_spine::route::route_exec(&bounds);
            let role = Role::construct(
                "declaration".to_owned(),
                exec.bounds(),
                exec.storage().budget(),
            )
            .expect("the declaration role is well formed");
            let origin = Origin::construct(role, 0, exec.bounds(), exec.storage().budget())
                .expect("the declaration origin is well formed");
            let key = OccurrenceKey::new(callable.identity().clone(), origin);
            DECLARATIONS.with(|declarations| {
                declarations
                    .borrow_mut()
                    .insert(callable.identity().clone(), key);
            });
        }
    }
}
