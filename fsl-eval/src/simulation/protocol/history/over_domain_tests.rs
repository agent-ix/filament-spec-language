// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stored native OVER choices. Admission/setup and the ordinary oracle are
//! outside the measured request; this is not a complete history/GC oracle.

use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause, Value};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticStop, DiagnosticUsage};
use fsl_package::{AnalysisView, BarePackage, BareSupply, CheckedPackage, V2ReadLimits};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::object_environment::ReferenceOrigins;
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use ix_trace_rs::trace;

use super::producer::Producers;
use super::source_tests::{assert_values_equal, LIMITS, SESSION};
use super::values::ValueConstructionStop;
use crate::model_subject::{ModelInstance, ModelSubject, ProtocolSubject, RoleBinding};
use crate::simulation::model::{
    DiagnosticValueBuild, ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
    PackageModelInput, PopulationUniverse,
};
use crate::simulation::protocol::{ProtocolSystem, ResolvedMemory, Sc};
use crate::simulation::ExpansionStop;

pub(super) fn fixture(
    over: &str,
    run: impl FnOnce(ProtocolSystem<'_, Sc>, ProtocolSystem<'_, Sc>),
) {
    let text = format!(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: {over}) on origin {{
  role Observer on M::ConfigVersion;
  run sequence Main {{ check Ready using v {{ true }}; }}
  finish End as (finished: Boolean) {{ true }};
}}
"#
    );
    fixture_source(&text, run);
}

/// Shared original Source/strict-Bare constructor fixture. Authored text is
/// checked and strictly admitted by the same original recipe before callback.
pub(super) fn fixture_source(
    text: &str,
    run: impl FnOnce(ProtocolSystem<'_, Sc>, ProtocolSystem<'_, Sc>),
) {
    let models = crate::simulation::protocol::history::test_kit::package_input([include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original model");
    fixture_source_with_models(text, &models, run);
}

/// The SAME original private setup with explicitly supplied authentic model
/// input. Existing callers immediately lend their unchanged original bytes.
pub(super) fn fixture_source_with_models(
    text: &str,
    models: &fsl_semantics::model::intake::ModelPackageInput,
    run: impl FnOnce(ProtocolSystem<'_, Sc>, ProtocolSystem<'_, Sc>),
) {
    fixture_source_with_models_and_subjects(text, models, |source, bare, _, _| run(source, bare));
}

/// The same original fixture additionally lends the original constructor
/// subjects. Its callback never reconstructs a subject from a returned system.
pub(super) fn fixture_source_with_models_and_subjects(
    text: &str,
    models: &fsl_semantics::model::intake::ModelPackageInput,
    run: impl for<'source, 'package> FnOnce(
        ProtocolSystem<'source, Sc>,
        ProtocolSystem<'package, Sc>,
        &'source ProtocolSubject<'source>,
        &'package ProtocolSubject<'package>,
    ),
) {
    fixture_source_with_models_and_check_mode(text, models, CheckMode::Linked, run);
}

/// Explicit Kernel function checking retains native undefined-reading fixtures.
pub(super) fn fixture_source_with_models_and_check_mode(
    text: &str,
    models: &fsl_semantics::model::intake::ModelPackageInput,
    mode: CheckMode,
    run: impl for<'source, 'package> FnOnce(
        ProtocolSystem<'source, Sc>,
        ProtocolSystem<'package, Sc>,
        &'source ProtocolSubject<'source>,
        &'package ProtocolSubject<'package>,
    ),
) {
    fixture_source_using_snapshot(
        text,
        models,
        mode,
        || {
            serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "stored-over-state"},
        "observation": "current", "model": {"identity": "example/config-version"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [{"key": "c1", "type": "ix://example/config-version/ConfigVersion",
                "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]}]
    })).expect("real snapshot document")
        },
        |population| {
            vec![PopulationUniverse {
                population: population.clone(),
                keys: vec!["c1".to_owned()],
            }]
        },
        run,
    );
}

/// Actual explicit universe inputs for an authored native snapshot. Neither
/// membership nor keys are inferred from the snapshot or returned values.
pub(super) fn fixture_source_with_models_snapshot_and_universes(
    text: &str,
    models: &fsl_semantics::model::intake::ModelPackageInput,
    snapshot: &[u8],
    universes: Vec<PopulationUniverse>,
    run: impl FnOnce(ProtocolSystem<'_, Sc>, ProtocolSystem<'_, Sc>),
) {
    fixture_source_using_snapshot(
        text,
        models,
        CheckMode::Linked,
        || snapshot.to_vec(),
        move |_| universes,
        |source, bare, _, _| run(source, bare),
    );
}

fn fixture_source_using_snapshot(
    text: &str,
    models: &fsl_semantics::model::intake::ModelPackageInput,
    mode: CheckMode,
    snapshot: impl FnOnce() -> Vec<u8>,
    universes: impl FnOnce(&filament_checked::key::DeclarationKey) -> Vec<PopulationUniverse>,
    run: impl for<'source, 'package> FnOnce(
        ProtocolSystem<'source, Sc>,
        ProtocolSystem<'package, Sc>,
        &'source ProtocolSubject<'source>,
        &'package ProtocolSubject<'package>,
    ),
) {
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "stored-over-domain"),
        "stored-over-domain.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("authored protocol parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("actual forms");
    let selected = crate::simulation::protocol::history::test_kit::admit_unit(
        &unit.selections().models,
        models,
        ModelNormalizationLimits::default(),
    )
    .expect("actual selected model");
    let source = CheckedPackage::link(
        crate::simulation::protocol::history::test_kit::assemble(
            parsed.source().reference().clone(),
            "stored-over-domain".to_owned(),
            unit,
            selected,
            Vec::new(),
        )
        .expect("actual declarations")
        .check(
            mode,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("actual source protocol checks"),
    );
    let initial = DocumentRef {
        authority: "test".to_owned(),
        identity: "stored-over-state".to_owned(),
    };
    let snapshot = snapshot();
    let snapshots = BTreeMap::from([(initial.clone(), snapshot)]);
    let population = filament_checked::key::DeclarationKey {
        package: "example/config-version".to_owned(),
        node: "ix://example/config-version/config_history".to_owned(),
    };
    let request = ModelSimulationRequest {
        input: ModelCheckInput::source(&source),
        packages: models,
        snapshots: &snapshots,
        initial: vec![initial],
        universes: universes(&population),
        limits: crate::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 100,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let bounds = crate::simulation::test_route::bounds();
    let mut ctx = crate::simulation::test_route::root(&bounds);
    let original_protocol = source
        .checked()
        .protocol("Flow")
        .expect("actual source protocol");
    let source_model =
        ModelSystem::new(request.clone(), &mut ctx).expect("actual source model admission");
    let source_roles = original_protocol
        .roles()
        .iter()
        .filter(|role| !role.replicated())
        .filter_map(|role| {
            role.context().map(|context| RoleBinding {
                role: role.name().to_owned(),
                model: source_model
                    .declaring_package(context.clone())
                    .expect("the original selected model declares this role context")
                    .to_owned(),
            })
        })
        .collect();
    let subject = ProtocolSubject {
        model: ModelSubject {
            simulation: request.clone(),
            proof_bounds: Vec::new(),
        },
        protocol: "Flow".to_owned(),
        over: ModelInstance {
            population,
            key: "c1".to_owned(),
        },
        roles: source_roles,
        capacities: Vec::new(),
        memory: ResolvedMemory::resolve(original_protocol, &[])
            .expect("actual source SC selection"),
    };
    let ordinary_source = ProtocolSystem::new(source_model, &subject, Sc, &mut ctx)
        .expect("original source protocol constructor");
    let read = fsl_package::read_evaluation_package(
        &source,
        fsl_semantics::library::LibraryName::new("stored-over-domain").expect("library"),
        models,
        V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("actual checked emission strictly reads");
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("actual joined native identities");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("actual equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("strict native Bare supply");
    let input = PackageModelInput::of(
        &bare,
        models,
        ModelNormalizationLimits::default(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("actual package model context");
    let mut package_request = request;
    package_request.input = input.input();
    let package_protocol = bare
        .protocol_execution_named("Flow")
        .expect("actual admitted protocol selection")
        .expect("Flow");
    let package_model = ModelSystem::new(package_request.clone(), &mut ctx)
        .expect("actual package model admission");
    let package_memory = ResolvedMemory::resolve_package(&package_protocol, &[])
        .expect("actual package SC selection");
    let program =
        crate::simulation::protocol::package_program::PackageProtocolProgram::with_memory(
            &package_request.input,
            package_protocol,
            package_memory.clone(),
            &ctx,
        )
        .expect("the admitted original protocol program");
    let package_roles = program
        .roles
        .iter()
        .filter(|role| !role.replicated && !role.whole_model)
        .map(|role| RoleBinding {
            role: role.name.clone(),
            model: package_model
                .declaring_package(
                    role.model_identity
                        .clone()
                        .expect("the admitted contextual role has its original type identity"),
                )
                .expect("the original package model declares this role context")
                .to_owned(),
        })
        .collect();
    let package_subject = ProtocolSubject {
        model: ModelSubject {
            simulation: package_request,
            proof_bounds: Vec::new(),
        },
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: package_roles,
        capacities: Vec::new(),
        memory: package_memory,
    };
    let ordinary_package =
        ProtocolSystem::new_package(package_model, &package_subject, Sc, &mut ctx)
            .expect("original admitted protocol constructor");
    assert!(package_subject.model.simulation.source_package().is_none());
    run(
        ordinary_source,
        ordinary_package,
        &subject,
        &package_subject,
    );
}

struct Attempt {
    result: Result<(), ExpansionStop>,
    first: Option<ValueConstructionStop>,
    native: Option<DiagnosticStop>,
    values: Vec<Value>,
    expected: Vec<Value>,
    usage: DiagnosticUsage,
}
fn attempt(
    system: ProtocolSystem<'_, Sc>,
    retained: u64,
    maximum: u64,
    cancelled: bool,
) -> Attempt {
    let bounds = crate::simulation::test_route::bounds();
    let ctx = crate::simulation::test_route::root(&bounds);
    let expected: Vec<_> = (0..system.over_values.len())
        .map(|index| {
            system
                .over_values
                .nth(index, &ctx)
                .expect("the stored OVER value builds under the fixture bounds")
                .expect("an index below the cardinality names a value")
        })
        .collect();
    let state = system
        .model
        .precheck_observation(&ctx)
        .expect("original first-state generation succeeds")
        .expect("the constructor retained its actual first state");
    assert!(
        state
            .state()
            .populations
            .values()
            .any(|objects| objects.contains_key("c1")),
        "the actual admitted O contains an object reference, even for scalar OVER"
    );
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(retained, LIMITS, &request);
    if cancelled {
        owner.cancel(CancelCause::Requested);
    }
    let model = system.model.for_diagnostics(
        &owner,
        ExpansionLimits {
            max_candidates: maximum,
        },
    );
    let producers = RefCell::new(Producers::new(&owner));
    let first = RefCell::new(None);
    let construct_origins = |raw| match producers.borrow_mut().construct_origins(raw) {
        Ok(origins) => Ok(origins),
        Err(original) => {
            if first.borrow().is_none() {
                *first.borrow_mut() = Some(ValueConstructionStop::Projection(original));
            }
            Err(unwind())
        }
    };
    let construct_value = |build: &mut DiagnosticValueBuild<'_>| match producers
        .borrow_mut()
        .construct_value(build, SESSION)
    {
        Ok(value) => Ok(value),
        Err(original) => {
            if first.borrow().is_none() {
                *first.borrow_mut() = Some(original);
            }
            Err(unwind())
        }
    };
    let values = RefCell::new(Vec::new());
    let visitor = |value, origins: ReferenceOrigins| {
        assert!(
            origins.is_empty(),
            "empty native reference choices do not invent P"
        );
        values.borrow_mut().push(value);
        Ok(())
    };
    let mut candidates = model.budget();
    let result = model.visit_diagnostic_over_values(
        &system.over_values,
        &mut candidates,
        &construct_origins,
        &construct_value,
        &visitor,
        &mut super::admission::diagnostic_context(&owner),
    );
    let native = model.take_diagnostic_stop();
    assert_eq!(request.tripped(), None);
    Attempt {
        result,
        first: first.into_inner(),
        native,
        values: values.into_inner(),
        expected,
        usage: owner.usage(),
    }
}

#[trace("FR-882-AC-3", "FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn stored_over_native_choices_match_original_source_and_strict_bare_domains() {
    for ty in [
        "Boolean",
        "Option<Reference<M::ConfigVersion>>",
        "Option<Option<Reference<M::ConfigVersion>>>",
    ] {
        fixture(ty, |source, package| {
            let source = attempt(source, 100_000_000, 100, false);
            let package = attempt(package, 100_000_000, 100, false);
            for actual in [&source, &package] {
                assert!(actual.result.is_ok(), "{:?}", actual.result);
                assert!(actual.first.is_none(), "{:?}", actual.first);
                assert!(actual.native.is_none(), "{:?}", actual.native);
                assert_values_equal(&actual.values, &actual.expected);
            }
            assert_values_equal(&source.values, &package.values);
            match ty {
                "Boolean" => assert_values_equal(
                    &source.values,
                    &[Value::Boolean(false), Value::Boolean(true)],
                ),
                "Option<Reference<M::ConfigVersion>>" => {
                    assert_eq!(source.values.len(), 1);
                    assert!(
                        matches!(&source.values[0], Value::Option(value) if value.payload().is_none())
                    );
                }
                _ => {
                    assert_eq!(source.values.len(), 2);
                    assert!(
                        matches!(&source.values[0], Value::Option(value) if value.payload().is_none())
                    );
                    let Value::Option(outer) = &source.values[1] else {
                        panic!("original nested Option")
                    };
                    assert!(
                        matches!(outer.payload(), Some(Value::Option(inner)) if inner.payload().is_none())
                    );
                }
            }
        });
    }
}

#[trace("FR-882-AC-3", "FR-226-AC-13")]
#[test]
fn stored_over_candidate_and_owner_denials_keep_original_prefixes_on_both_routes() {
    for (retained, maximum, cancelled) in [
        (100_000_000, 0, false),
        (100_000_000, 1, false),
        (0, 100, false),
        (100_000_000, 100, true),
    ] {
        fixture(
            "Option<Option<Reference<M::ConfigVersion>>>",
            |source, package| {
                for actual in [
                    attempt(source, retained, maximum, cancelled),
                    attempt(package, retained, maximum, cancelled),
                ] {
                    assert!(actual.result.is_err());
                    assert_eq!(actual.values.len(), usize::from(maximum == 1));
                    if maximum <= 1 {
                        assert!(
                            matches!(actual.native, Some(DiagnosticStop::Budget(BudgetStop::Limit(original)))
                        if original.setting() == fsl_foundation::Setting::ExpansionMaxCandidates
                            && original.configured_bound() == maximum && original.actual() == u128::from(maximum) + 1)
                        );
                    } else if cancelled {
                        assert!(matches!(
                            actual.native,
                            Some(DiagnosticStop::Budget(BudgetStop::Cancelled(
                                CancelCause::Requested
                            )))
                        ));
                    } else {
                        assert!(
                            matches!(&actual.first, Some(ValueConstructionStop::Projection(
                        super::admission::ProjectionStop::Owned(original)))
                        if super::test_kit::is_storage_denial(original, 0)),
                            "{:?}, {:?}",
                            actual.first,
                            actual.native
                        );
                    }
                    if maximum == 1 {
                        assert!(actual.usage.retained_bytes > 0);
                        assert!(actual.first.is_none());
                    } else {
                        assert_eq!(actual.usage.retained_bytes, 0);
                    }
                }
            },
        );
    }
}

fn unwind() -> ExpansionStop {
    ExpansionStop {
        cause: crate::simulation::model::EXHAUSTED,
        limit: None,
        allocation_requested: None,
        kernel: None,
    }
}
