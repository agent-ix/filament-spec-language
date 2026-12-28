// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original decoded target checks at the owner of the private parity guard.
use crate::request_fixture::wire;
use fsl_foundation::QualifiedName;
use fsl_replay_base::request::ReplayRequestRefusal;
use fsl_replay_base::target::{ReplayTarget, ReplayTargetMembers, RequestTargetWire};
use fsl_replay_certificate_check::request::decoder::{decode, to_wire};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::trace;

use super::{
    compose, units_source, Importing, SourceIdentity, SpineLimits, AUTHORITY, BIG, IDENTITY,
    PROFILE, UNITS_IDENTITY,
};

impl Importing {
    pub(super) fn new() -> Self {
        Self::with_library(BIG)
    }

    pub(super) fn with_library(body: &str) -> Self {
        let units = units_source(body);
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
             import \"test/units\" as u;\n\
             function q using v(x: Int[0, 9]): Boolean pure {{ u::big(x) }}\n"
        );
        let dependencies = fsl_replay_spine::spine::DependencyInput::new(vec![
            fsl_replay_spine::spine::SuppliedLibrary {
                identity: "test/units".to_owned(),
                source: SourceIdentity::new(AUTHORITY, UNITS_IDENTITY),
                path: UNITS_IDENTITY.to_owned(),
                bytes: units.clone().into_bytes(),
            },
        ])
        .unwrap();
        let compiled = compose(
            SourceIdentity::new(AUTHORITY, IDENTITY),
            IDENTITY,
            unit.as_bytes(),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &dependencies,
            SpineLimits::default(),
        )
        .expect("the importing unit compiles");
        Self {
            unit,
            units,
            compiled,
        }
    }
}

#[trace("FR-640-AC-17", "FSpec-FR-840-AC-6")]
#[test]
fn emitted_import_evidence_belongs_to_the_same_source_acquisition() {
    use filament_contract_model::{
        read_checked_package_bounded, CheckedPackageDispatchResult, CheckedPackageReadLimits,
    };
    use fsl_replay_spine::spine::EmittedDependencyRefusal;

    let original = super::Importing::new();
    let changed = super::Importing::with_library(
        "function big using v(x: Int[0, 9]): Boolean pure { x > 4 }\n",
    );
    let emitted = &original.compiled.emitted_unit;
    let changed_emission = &changed.compiled.emitted_unit;
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let mut evidence = emitted.evidence().clone();
    emitted
        .supply_admitted_dependencies(&mut evidence, &bounds)
        .unwrap();
    let result = read_checked_package_bounded(
        emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
        &bounds,
        exec.storage().budget(),
    );
    let CheckedPackageDispatchResult::AdmittedV2(package) = result else {
        panic!("the original source's dependency must be available: {result:?}");
    };
    let mut dependencies = package.direct_dependencies();
    assert_eq!(dependencies.len(), 1);
    let dependency = dependencies.next().unwrap();
    assert_eq!(dependency.name(), "test/units");
    let selected = LibraryName::new("test/units").unwrap();
    let [source] = emitted
        .library_sources(&selected)
        .expect("the original import")
    else {
        panic!("this selected library has one authored source");
    };
    assert_eq!(source.text(), original.units);
    let [changed_source] = changed_emission.library_sources(&selected).unwrap() else {
        panic!("the substitute imports a different body from one source");
    };
    assert_ne!(source.text(), changed_source.text());
    assert!(emitted
        .library_sources(&LibraryName::new("test/missing").unwrap())
        .is_none());
    assert!(matches!(
        changed_emission.supply_admitted_dependencies(&mut evidence, &bounds),
        Err(EmittedDependencyRefusal::Evidence { identity, .. }) if identity.as_ref() == "test/units"
    ));
}

#[trace("FR-255-AC-49", "FSpec-FR-840-AC-6")]
#[test]
fn checked_closure_retains_its_exact_typed_stage_selection() {
    use fsl_replay_spine::spine::{compile::CompileUnit, DependencyInput};

    let context = fsl_replay_base::test_support::FixtureContext::new();
    let exec = context.exec();
    let acquire = |limits| {
        crate::compile_entry::acquire_checked_closure(
            CompileUnit {
                source: fsl_foundation::SourceIdentity::new("test", "stage-policy.native"),
                package_name: "stage-policy".to_owned(),
                path: "stage-policy.native",
                bytes: b"language \"ix:native\" edition \"1-draft\";\n\
                         profile v = \"filament.value.complete/v1\";\n\
                         function f using v(): Boolean pure { true }\n",
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            limits,
            fsl_replay_base::bounds::ReplayLimits::default(),
            &exec,
        )
        .expect("the source acquires through the real compiler")
    };
    let empty = fsl_replay_base::limits::spine_limits::StageLimits::default();
    let explicit = empty
        .clone()
        .with_named("s1.input_bytes", 1_048_576)
        .unwrap();
    let original = acquire(empty.clone());
    let same_effective_policy = acquire(explicit.clone());
    assert_eq!(
        original.package().package().bytes(),
        same_effective_policy.package().package().bytes()
    );
    assert_eq!(original.stage_limits(), &empty);
    assert_eq!(same_effective_policy.stage_limits(), &explicit);
}
/// FR-071, FR-098-AC-32: a `function` target round-trips its
/// `function_owner`, an owner-less one decodes owner-less, and an owner
/// without a `function` refuses at `/replay/function_owner`.
#[trace("FR-098-AC-32", "TC-444")]
#[trace("FSpec-TC-1484", "FSpec-FR-323-AC-36", "FSpec-FR-323-AC-37")]
#[test]
fn a_function_target_round_trips_its_owner() {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let function = QualifiedName::parse("f", &bounds, exec.storage().budget()).unwrap();
    let owner = LibraryName::new("test/units".to_owned()).unwrap();
    let key = fsl_replay_base::target::test_key();
    let mut owned = wire(1);
    owned.replay_target =
        RequestTargetWire::imported_function(owner.clone(), function.clone(), key.clone());
    let request = decode(owned, fsl_replay_base::bounds::ReplayLimits::default()).unwrap();
    let target = request.replay_target().unwrap();
    assert_eq!(target.function_owner(), Some(&owner));
    assert_eq!(target.as_function(), Some(&function));
    let again = decode(
        to_wire(&request, &bounds, exec.storage().budget())
            .expect("the bounded target converts")
            .expect("external request target converts"),
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
    .unwrap();
    assert_eq!(again.replay_target(), request.replay_target());
    assert_eq!(
        again.replay_target().and_then(ReplayTarget::function_owner),
        Some(&owner)
    );

    let mut plain = wire(1);
    plain.replay_target = RequestTargetWire::function(function.clone(), key.clone());
    let plain = decode(plain, fsl_replay_base::bounds::ReplayLimits::default()).unwrap();
    assert_eq!(
        plain.replay_target().and_then(ReplayTarget::function_owner),
        None
    );
    assert_ne!(plain.replay_target(), request.replay_target());
    // The unit-only entries refuse an owner-carrying target, and accept
    // the owner-less one.
    for entry in [
        fsl_replay_base::target::ReplayEntry::ReplayValueParity,
        fsl_replay_base::target::ReplayEntry::ReplayOperatorParity,
        fsl_replay_base::target::ReplayEntry::ReplayCompositeParity,
    ] {
        assert!(matches!(
            crate::execute::function_target(&request, entry),
            Err(fsl_replay_certificate_check::execute::refusal::ReplayRefusal::ImportedFunctionTarget { .. })
        ));
        assert_eq!(
            crate::execute::function_target(&plain, entry).unwrap(),
            &function
        );
    }

    let mut orphan = wire(1);
    orphan.replay_target = RequestTargetWire {
        members: ReplayTargetMembers {
            function_owner: Some(owner),
            ..ReplayTargetMembers::default()
        },
        ..RequestTargetWire::default()
    };
    let refusal = decode(orphan, fsl_replay_base::bounds::ReplayLimits::default()).unwrap_err();
    assert_eq!(refusal, ReplayRequestRefusal::FunctionOwnerWithoutFunction);
    assert_eq!(refusal.pointer(), Some("/replay/function_owner"));
    assert_eq!(refusal.cause(), Some("unknown-member"));
}
