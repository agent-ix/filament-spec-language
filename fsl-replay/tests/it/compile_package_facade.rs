// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-908 (FR-060-AC-5, FR-060-AC-6, FR-060-AC-7): `compile_package` emits the bytes and
//! package bytes the spine emits, and refuses as the spine does. As an
//! integration test it reaches only the crate's public API.

use filament_exact::Cancel;
use fsl_foundation::Setting;
use fsl_replay::spine::{self, CompileRefusal, ParseRequest, SpineLimits};
use fsl_replay::{
    compile_package, Code, DependencyInput, ReplayLimits, ReplayRefusal, SourceIdentity,
    StageLimits, SuppliedLibrary,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureContext};
use fsl_replay_spine::route::{route_exec, test_bounds, test_limits};
use ix_trace_rs::trace;

/// `compile_package` over a route that is never cancelled.
fn emit(request: fsl_replay::CompileRequest<'_>) -> Result<fsl_replay::EmittedUnit, ReplayRefusal> {
    let route = test_bounds();
    let exec = route_exec(&route);
    compile_package(request, &exec)
}

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
const LIST: &str = "record List { next: List?; }\n";
const TREE: &str = "record Tree { kids: Sequence<Tree>[0, 3]; }\n";

fn identity() -> SourceIdentity {
    SourceIdentity::new("a", "u")
}

fn limits(source_bytes: u64) -> StageLimits {
    [(Setting::S1InputBytes, source_bytes)]
        .into_iter()
        .collect()
}

/// The spine's own run over `text`: its package bytes, or its refusal.
fn spine_run(
    text: &str,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> Result<Vec<u8>, Box<CompileRefusal>> {
    let source = identity();
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let refusal = |failure| {
        spine::refusal_or_fault(failure).expect("the front end does not fault on this source")
    };
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .map_err(refusal)?
    .into_value();
    let models = spine::select(
        &parsed,
        packages,
        limits.model,
        fixture_bounds(),
        fixture_storage(),
    )
    .map_err(refusal)?
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            fixture_bounds(),
            fixture_storage(),
        ),
    )
    .map_err(refusal)?
    .into_value();
    let emitted = spine::package(&checked, spine::PackageEmissionLimits::default(), &cancel)
        .map_err(refusal)?
        .into_value();
    Ok(emitted.package().bytes().to_vec())
}

fn compile(text: &str, stages: StageLimits) -> Result<fsl_replay::EmittedUnit, ReplayRefusal> {
    emit(fsl_replay::CompileRequest::new(
        fsl_replay::CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        stages,
        ReplayLimits::default(),
    ))
}

#[trace("FSpec-FR-322-AC-666")]
#[test]
fn a_foreign_prepared_source_owner_cannot_resume_a_spine_check() {
    let fixture = FixtureContext::new().with_limits(test_limits());
    let bounds = fixture.bounds();
    let storage = fixture.storage();
    let limits = SpineLimits::default();
    let source = identity();
    let text = format!("{HEADER}{LIST}");
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        bounds.cancel(),
    )
    .expect("the source parses")
    .into_value();
    let models = spine::select(&parsed, &Default::default(), limits.model, bounds, storage)
        .expect("the source models select")
        .into_value();
    let checked = spine::check(
        &parsed,
        spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            bounds,
            storage,
        ),
    )
    .expect("the original source checks under the caller's bounds")
    .into_value();
    fsl_package::original_source_operation(checked.package())
        .expect("the original prepared operation is retained");

    // An independent check of the same bytes under the same resources still
    // owns a different preparation.
    let foreign = fsl_cst::parse_with_cancel(
        &fsl_cst::ParserContext::new(),
        source,
        "unit.native",
        text.as_bytes(),
        limits.source,
        bounds.cancel(),
    )
    .expect("the second source parses");
    let declarations = fsl_semantics::check::PackageDeclarations::assemble(
        foreign.source().reference().clone(),
        "fixture".to_owned(),
        fsl_forms::build_unit(&foreign).expect("the second unit forms"),
        Vec::new(),
        Vec::new(),
        bounds,
        storage,
    )
    .expect("the second unit assembles");
    let mut owner =
        fsl_package::UseEmissionBudget::for_execution(limits.package.emit(), bounds, storage);
    let graph = owner
        .check_source_with_execution(
            declarations,
            filament_semantic_value::checking::CheckMode::Linked,
            limits.checking,
            &fsl_eval::value::S6aRewardEvaluator,
            bounds,
            storage,
            false,
        )
        .expect("the second source independently checks");
    assert!(matches!(
        fsl_package::source_emission_operation(checked.package(), &mut owner),
        Err(fsl_package::EmitRefusal::SourceUseOwnerRequired)
    ));
    fsl_package::link_prepared(graph, owner).expect("the second owner's own graph still links");
}

/// FR-092's recursive `List` and `Tree` compile through the facade to the
/// spine's bytes.
#[trace("TC-908", "FR-060-AC-5")]
#[test]
fn recursive_records_compile_to_the_spine_bytes() {
    for record in [LIST, TREE] {
        let text = format!("{HEADER}{record}");
        let bytes = spine_run(
            &text,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
        )
        .expect("the spine compiles the record");
        let compiled = compile(&text, limits(1 << 20)).expect("the facade compiles the record");
        assert!(!bytes.is_empty());
        assert_eq!(compiled.package().bytes(), bytes.as_slice());
    }
    let list = compile(&format!("{HEADER}{LIST}"), limits(1 << 20)).unwrap();
    let tree = compile(&format!("{HEADER}{TREE}"), limits(1 << 20)).unwrap();
    assert_ne!(list.package().bytes(), tree.package().bytes());
}

/// A malformed source refuses with the spine refusal's code and stage.
#[trace("TC-908", "FR-060-AC-6")]
#[test]
fn a_malformed_source_refuses_as_the_spine_does() {
    let text = format!("{HEADER}record {{ ");
    let expected = spine_run(
        &text,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    )
    .expect_err("the spine refuses the source");
    let Err(ReplayRefusal::Recompile { refusal, .. }) = compile(&text, limits(1 << 20)) else {
        panic!("the facade refuses the source at the recompile");
    };
    assert_eq!(refusal.code(), expected.code());
    assert_eq!(refusal.stage(), expected.stage());
    assert_eq!(refusal.code(), Code::InvalidSyntax);
}

/// A library whose source has the unit's owner is no dependency input of it.
#[trace("TC-908", "FR-060-AC-6")]
#[test]
fn a_library_with_the_units_owner_refuses() {
    let library = SuppliedLibrary {
        identity: "lib".to_owned(),
        source: SourceIdentity::new("a", "u"),
        path: "lib.native".to_owned(),
        bytes: HEADER.as_bytes().to_vec(),
    };
    let dependencies = DependencyInput::new([library]).unwrap();
    let refusal = emit(fsl_replay::CompileRequest::new(
        fsl_replay::CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: format!("{HEADER}{LIST}").as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &dependencies,
        limits(1 << 20),
        ReplayLimits::default(),
    ));
    assert!(matches!(refusal, Err(ReplayRefusal::DependencyInput(_))));
}

/// The S1 byte limit stops a source above it, and a limit above the reader
/// limit is an invalid request.
#[trace("TC-908", "FR-060-AC-6")]
#[test]
fn stage_limits_refuse_as_the_replay_recompile_does() {
    let text = format!("{HEADER}{LIST}");
    let Err(ReplayRefusal::Recompile { refusal, .. }) = compile(&text, limits(4)) else {
        panic!("a 4-byte S1 limit stops the source");
    };
    assert_eq!(refusal.code(), Code::StageLimitExceeded);
    assert!(matches!(
        compile(&text, limits(u64::MAX)),
        Err(ReplayRefusal::LimitAboveReader(_))
    ));
}

/// `replay.input_bytes` is the caller's: an S1 limit above the default reader
/// limit refuses under the default `ReplayLimits` and compiles once the
/// caller raises it.
#[trace("TC-908", "FR-060-AC-6")]
#[test]
fn a_raised_replay_input_bound_admits_an_s1_limit_the_default_refuses() {
    let text = format!("{HEADER}{LIST}");
    let above = fsl_replay::DEFAULT_REPLAY_INPUT_BYTES * 2;
    let compile_with = |replay: ReplayLimits| {
        emit(fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: identity(),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: text.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            limits(above),
            replay,
        ))
    };
    assert!(matches!(
        compile_with(ReplayLimits::default()),
        Err(ReplayRefusal::LimitAboveReader(_))
    ));
    assert!(compile_with(ReplayLimits::default().with_input_bytes(above)).is_ok());
}

/// A unit selecting a domain package compiles through the facade to the
/// spine's bytes when the package is supplied, and refuses
/// at I1 as the spine does when it is not.
#[trace("TC-908", "FR-060-AC-7")]
#[test]
fn a_domain_package_is_the_i1_input_as_in_the_spine() {
    let document = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .unwrap();
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let text = format!(
        "{HEADER}model M = \"acme/orders\";\n\
         function small using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n"
    );
    let bytes = spine_run(&text, &packages).expect("the spine compiles the unit");
    let compiled = emit(fsl_replay::CompileRequest::new(
        fsl_replay::CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        &fsl_model_intake::package_input(
            [document.as_slice()],
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("fixture model packages admit"),
        &DependencyInput::default(),
        limits(1 << 20),
        ReplayLimits::default(),
    ))
    .expect("the facade compiles the unit");
    assert_eq!(compiled.package().bytes(), bytes.as_slice());

    let expected = spine_run(
        &text,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    )
    .expect_err("the spine refuses at I1");
    let Err(ReplayRefusal::Recompile { refusal, .. }) = compile(&text, limits(1 << 20)) else {
        panic!("the facade refuses the unit at the recompile");
    };
    assert_eq!(refusal.code(), expected.code());
    assert_eq!(refusal.stage(), expected.stage());
    assert_eq!(refusal.code(), Code::MissingImport);
}
