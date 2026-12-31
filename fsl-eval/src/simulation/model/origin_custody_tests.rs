// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authentic initial-reader custody and original native typed writes. These
//! are component controls, not a completed warning-history or GC oracle.

use super::{
    Cell, ExpansionLimits, ModelCheckInput, ModelSimState, ModelSimulationRequest, ModelSystem,
    PackageModelInput, PopulationUniverse,
};
use crate::context::{EvalContext, StorageSettings};
use crate::simulation::test_route;
use filament_checked::key::DeclarationKey;
use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, Value, ValueLimits};
use filament_semantic_value::admission::PathStep;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_package::{BarePackage, BareSupply, CheckedPackage, V2ReadLimits};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{DocumentRef, Observation, ObservationLimits};
use ix_trace_rs::trace;
use std::collections::BTreeMap;

/// Route bounds and a builder roomy enough for the fixture's observations.
fn owner() -> (Bounds, StorageBudget) {
    (
        test_route::bounds(),
        StorageBudget::new(StorageClass::Builder, 1 << 30),
    )
}

pub(super) fn fixture(run: impl FnOnce(ModelSystem<'_>, ModelSystem<'_>)) {
    let bounds = test_route::bounds();
    let mut ctx = test_route::root(&bounds);
    let models = fsl_model_intake::package_input(
        [include_bytes!("../../../../examples/config-version/model.semantic-ir.json").as_slice()],
        ctx.bounds(),
        ctx.builder(),
    )
    .expect("original model");
    let parser = fsl_cst::ParserContext::new();
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Reference<M::ConfigVersion>) on origin {
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#;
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
    let selected = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &models,
        ModelNormalizationLimits::default(),
        ctx.bounds(),
        ctx.builder(),
    )
    .expect("actual selected model");
    let source = CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "stored-over-domain".to_owned(),
            unit,
            selected,
            Vec::new(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("actual declarations")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("actual source protocol checks"),
    );
    let initial = DocumentRef {
        authority: "test".to_owned(),
        identity: "stored-over-state".to_owned(),
    };
    let snapshot = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "stored-over-state"},
        "observation": "current", "model": {"identity": "example/config-version"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [{"key": "c1", "type": "ix://example/config-version/ConfigVersion",
                "fields": {"versionNumber": {"integer": "1"}, "parent": {"present": {"reference": {"population": "ix://example/config-version/config_history", "key": "c2"}}}}},
                {"key": "c2", "type": "ix://example/config-version/ConfigVersion", "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}}]}]
    })).expect("real snapshot document");
    let snapshots = BTreeMap::from([(initial.clone(), snapshot)]);
    let population = filament_checked::key::DeclarationKey {
        package: "example/config-version".to_owned(),
        node: "ix://example/config-version/config_history".to_owned(),
    };
    let request = ModelSimulationRequest {
        input: ModelCheckInput::source(&source),
        packages: &models,
        snapshots: &snapshots,
        initial: vec![initial],
        universes: vec![PopulationUniverse {
            population: population.clone(),
            keys: vec!["c1".to_owned(), "c2".to_owned()],
        }],
        limits: crate::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 100,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let original_source =
        ModelSystem::new(request.clone(), &mut ctx).expect("actual original source initial reader");
    let read = fsl_package::read_evaluation_package(
        &source,
        fsl_semantics::library::LibraryName::new("stored-over-domain").expect("library"),
        &models,
        V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("actual checked emission strictly reads");
    let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("actual joined native identities");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("actual equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("strict native Bare supply");
    let input = PackageModelInput::of_bounded(
        &bare,
        &models,
        ModelNormalizationLimits::default(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("actual package model context");
    let mut package_request = request;
    package_request.input = input.input();
    let original_package =
        ModelSystem::new(package_request, &mut ctx).expect("actual strict Bare initial reader");
    run(original_source, original_package);
}

/// An owned copy of `value` for a cell write under `ctx`.
fn boxed(value: &Value, ctx: &EvalContext<'_>) -> filament_exact::StorageBox<Value> {
    filament_exact::StorageBox::admitted(
        crate::test_support::copy(value),
        ctx.bounds(),
        ctx.builder(),
    )
    .expect("the copy fits the route")
}

fn population() -> DeclarationKey {
    DeclarationKey {
        package: "example/config-version".to_owned(),
        node: "ix://example/config-version/config_history".to_owned(),
    }
}
pub(super) fn cell(system: &ModelSystem<'_>, name: &str) -> Cell {
    let (bounds, storage) = owner();
    let population = population();
    let state = &system.initial_base[0];
    let object = &state.state().populations[&population]["c1"];
    let fields = system
        .reference_model()
        .fields_shared(&object.type_identity, &bounds, &storage)
        .expect("real fields")
        .expect("type");
    let field = fields
        .iter()
        .find(|field| field.name == name)
        .expect("actual native field");
    Cell {
        population,
        key: "c1".to_owned(),
        field: field.key.clone(),
        name: name.to_owned(),
    }
}
pub(super) fn observe(system: &ModelSystem<'_>, state: &ModelSimState) -> Observation {
    let identity = DocumentRef {
        authority: "test".to_owned(),
        identity: "custody-read".to_owned(),
    };
    let (bounds, storage) = owner();
    match state.origin_custody() {
        Some((indices, writes)) => system
            .reference_model()
            .observation_with_origins_with_budget(
                state.state(),
                identity,
                indices,
                writes.map(|writes| writes.as_ref()),
                &bounds,
                &storage,
            )
            .expect("same original observer"),
        None => system
            .reference_model()
            .observation(state.state(), identity, &bounds, &storage)
            .expect("same original observer"),
    }
}
fn origins_for(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    observation: &Observation,
    population: &DeclarationKey,
    key: &str,
    name: &str,
) -> Option<fsl_semantics::model::object_environment::ReferenceOrigins> {
    let object = &state.state().populations[population][key];
    let (bounds, storage) = owner();
    let fields = system
        .reference_model()
        .fields_shared(&object.type_identity, &bounds, &storage)
        .expect("real fields")
        .expect("type");
    let field = fields
        .iter()
        .find(|field| field.name == name)
        .expect("declared field");
    let identity = system
        .reference_model()
        .field_identity(field)
        .expect("actual declaring identity");
    let (indices, _) = state
        .origin_custody()
        .expect("actual reader/producer custody");
    let holder = indices
        .population_node_with_work(population, &mut |_| Ok::<(), std::convert::Infallible>(()))
        .expect("lookup")
        .expect("original declaration/P pairing");
    observation
        .environment
        .field_reference_origins(holder, key, &identity)
        .cloned()
}
fn parent_origins(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    observation: &Observation,
) -> Option<fsl_semantics::model::object_environment::ReferenceOrigins> {
    origins_for(system, state, observation, &population(), "c1", "parent")
}

pub(super) fn parent_has_population(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    observation: &Observation,
) -> bool {
    parent_origins(system, state, observation).is_some_and(|origins| {
        assert!(
            origins.population().is_none(),
            "the optional wrapper itself has no reference population"
        );
        origins
            .population_at_path(&[PathStep::OptionValue])
            .is_some()
    })
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn source_and_strict_bare_initial_reader_origins_survive_the_same_observer() {
    fixture(|source, bare| {
        let bounds = test_route::bounds();
        let ctx = test_route::root(&bounds);
        for system in [&source, &bare] {
            let state = &system.initial_base[0];
            assert!(
                state.origin_custody().is_some(),
                "actual document/initial producer moved custody"
            );
            let before = system
                .state_key_of(state.state(), &ctx)
                .expect("native canonical key");
            let observation = observe(system, state);
            assert!(
                parent_has_population(system, state, &observation),
                "raw explicit target P was not lost"
            );
            assert_eq!(
                before,
                system.state_key_of(state.state(), &ctx).expect("same key")
            );
            let generated = system
                .generated_initial()
                .pull(&ctx)
                .expect("actual initial generator")
                .expect("fixture native state generation succeeds");
            assert!(
                parent_has_population(system, &generated, &observe(system, &generated)),
                "unchanged original choice keeps custody"
            );
        }
    });
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn actual_native_equal_scalar_and_absent_cell_writes_shadow_only_their_field() {
    fixture(|source, bare| {
        let bounds = test_route::bounds();
        let ctx = test_route::root(&bounds);
        for system in [&source, &bare] {
            let original = &system.initial_base[0];
            let original_origins = parent_origins(system, original, &observe(system, original))
                .expect("original reference field has exact producer roots");
            let parent = cell(system, "parent");
            let scalar = cell(system, "versionNumber");
            let mut unchanged = original.clone();
            unchanged.set_cell(
                &scalar,
                Some(boxed(unchanged.cell(&scalar).expect("scalar"), &ctx)),
            );
            let unchanged_origins =
                parent_origins(system, &unchanged, &observe(system, &unchanged))
                    .expect("unrelated scalar write keeps the original roots");
            assert_eq!(
                unchanged_origins.population_at_path(&[PathStep::OptionValue]),
                original_origins.population_at_path(&[PathStep::OptionValue]),
                "a scalar write cannot change the exact roots of an unrelated reference field"
            );
            let mut rewritten = original.clone();
            let old_key = system
                .state_key_of(original.state(), &ctx)
                .expect("original key");
            rewritten.set_cell(
                &parent,
                Some(boxed(rewritten.cell(&parent).expect("reference"), &ctx)),
            );
            assert_eq!(
                old_key,
                system
                    .state_key_of(rewritten.state(), &ctx)
                    .expect("equal-valued native state key")
            );
            let rewritten_origins =
                parent_origins(system, &rewritten, &observe(system, &rewritten))
                    .expect("equal reference write retains an explicit empty shadow");
            assert_eq!(
                rewritten_origins.population_at_path(&[PathStep::OptionValue]),
                None,
                "equal-value write clears only the written field's reference origin"
            );
            assert!(
                !parent_has_population(system, &rewritten, &observe(system, &rewritten)),
                "same reference value does not authenticate a NEW writer"
            );
            let mut absent = original.clone();
            absent.set_cell(&parent, None);
            assert!(absent.cell(&parent).is_none());
            assert!(parent_origins(system, &absent, &observe(system, &absent))
                .expect("explicit empty shadow survives lookup")
                .population()
                .is_none());
            assert!(
                !parent_has_population(system, &absent, &observe(system, &absent)),
                "actual absent write shadows old P"
            );
            assert!(
                parent_has_population(system, original, &observe(system, original)),
                "COW writes must leave original actual root intact"
            );
            assert_eq!(
                parent_origins(system, original, &observe(system, original)).and_then(|origins| {
                    origins
                        .population_at_path(&[PathStep::OptionValue])
                        .cloned()
                }),
                original_origins
                    .population_at_path(&[PathStep::OptionValue])
                    .cloned(),
                "the exact original roots survive both successor writes"
            );
        }
    });
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn arbitrary_equal_state_mutation_cannot_keep_original_admission_authority() {
    fixture(|source, bare| {
        let bounds = test_route::bounds();
        let ctx = test_route::root(&bounds);
        for system in [&source, &bare] {
            let mut state = system.initial_base[0].clone();
            let before = system
                .state_key_of(state.state(), &ctx)
                .expect("original key");
            let _arbitrary = state.state_mut();
            assert!(state.origin_custody().is_none());
            assert_eq!(
                before,
                system
                    .state_key_of(state.state(), &ctx)
                    .expect("unchanged semantic key")
            );
            let parent = cell(system, "parent");
            let Value::Reference(reference) =
                state.cell(&parent).expect("still same native reference")
            else {
                panic!("actual reference")
            };
            assert_eq!(reference.object().as_str(), "c2");
            assert!(system.initial_base[0].origin_custody().is_some());
        }
    });
}

#[trace("FR-226-AC-9", "FR-120-AC-37")]
#[test]
fn original_generated_reference_choice_shadows_an_equal_written_field() {
    fn assert_original_shadow<'model>(system: &mut ModelSystem<'model>) {
        let original = system.initial_base[0].clone();
        let parent = cell(system, "parent");
        let type_key = original.state().populations[&parent.population]["c1"]
            .type_identity
            .clone();
        let value = crate::test_support::copy(
            original
                .cell(&parent)
                .expect("authentic original reference value"),
        );
        system.initial_stages.push(super::InitialStage {
            type_key,
            field: parent.field.clone(),
            values: super::domain::Domain::Listed(vec![value]),
        });
        let bounds = test_route::bounds();
        let ctx = test_route::root(&bounds);
        let generated = system
            .generated_initial()
            .pull(&ctx)
            .expect("actual original staged generator")
            .expect("fixture native state generation succeeds");
        assert!(
            !parent_has_population(system, &generated, &observe(system, &generated)),
            "plain native nth has no origin producer, even for equal reference data"
        );
        assert!(
            parent_origins(system, &generated, &observe(system, &generated)).is_some(),
            "written field has an actual empty shadow"
        );
        assert!(
            parent_has_population(system, &original, &observe(system, &original)),
            "source COW root unchanged"
        );
    }
    fixture(|mut source, mut bare| {
        assert_original_shadow(&mut source);
        assert_original_shadow(&mut bare);
    });
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn authentic_first_observation_cache_requires_its_exact_state_pointer() {
    fixture(|source, bare| {
        let bounds = test_route::bounds();
        let ctx = test_route::root(&bounds);
        for system in [&source, &bare] {
            let first = system
                .precheck_observation(&ctx)
                .expect("actual retained first state")
                .expect("fixture has a first state");
            let original = system
                .native_precheck_observation(first, ctx.bounds(), ctx.builder())
                .expect("no stop")
                .expect("actual retained state authorizes its O")
                .as_ref()
                .expect("native observation");
            assert!(parent_has_population(system, first, original));
            let second = system
                .native_precheck_observation(first, ctx.bounds(), ctx.builder())
                .expect("no stop")
                .expect("same original authority")
                .as_ref()
                .expect("same native O");
            assert!(
                std::ptr::eq(original, second),
                "cache lends SAME original observation allocation"
            );
            let foreign = first.clone();
            assert_eq!(
                system
                    .state_key_of(first.state(), &ctx)
                    .expect("original native key"),
                system
                    .state_key_of(foreign.state(), &ctx)
                    .expect("equal native key")
            );
            assert!(
                system
                    .native_precheck_observation(&foreign, ctx.bounds(), ctx.builder())
                    .expect("no stop")
                    .is_none(),
                "equal data/roots/key on another state pointer cannot borrow retained first-O"
            );
        }
    });
}

fn reference_operation_fixture(run: impl FnOnce(ModelSystem<'_>, ModelSystem<'_>)) {
    use crate::simulation::sampled::world::{Model, Operation, World};
    let world = World::new(&Model {
        package: "test/origin-copy",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![("peer", "ix://test/origin-copy/Cell".to_owned())],
        operations: vec![Operation {
            name: "touch",
            parameters: Vec::new(),
            modifies: vec!["peer"],
        }],
        body: "invariant Live using v on M::Cell at current { true }\n\
               post Keep using v on M::Cell::touch { true }"
            .to_owned(),
        initial: serde_json::json!({"peer":{"reference":{"population":"ix://test/origin-copy/cells","key":"a"}}}),
    });
    let request = world.request_input(ModelCheckInput::source(&world.package), 100);
    let bounds = test_route::bounds();
    let mut ctx = test_route::root(&bounds);
    let source = ModelSystem::new(request.clone(), &mut ctx).expect("actual source setup");
    let read = fsl_package::read_evaluation_package(
        &world.package,
        fsl_semantics::library::LibraryName::new(world.package.checked().package_name())
            .expect("library"),
        request.packages,
        V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("original checked emission/read");
    let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("actual identities");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("actual equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("strict Bare supply");
    let input = PackageModelInput::of_bounded(
        &bare,
        request.packages,
        ModelNormalizationLimits::default(),
        &witness_bounds,
        &witness_storage,
    )
    .expect("actual native package context");
    let mut bare_request = request;
    bare_request.input = input.input();
    let package = ModelSystem::new(bare_request, &mut ctx).expect("actual strict Bare setup");
    run(source, package);
}

#[trace("FR-226-AC-9", "FR-1097-AC-9")]
#[test]
fn lowered_action_custody_matches_borrowed_equal_reference_write() {
    use crate::simulation::runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, RetainedObservation, SuccessorSink,
    };
    use crate::simulation::NativeParentOrdinal;

    #[derive(Default)]
    struct Capture(Option<RetainedObservation>);
    impl SuccessorSink for Capture {
        type Error = super::RowKeyExpansionError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::EnabledSelfLoop(step) = event else {
                panic!("expected the explicit equal write: {event:?}");
            };
            assert!(self.0.is_none());
            self.0 = Some(step.retain_observation()?);
            Ok(())
        }
    }

    reference_operation_fixture(|source, package| {
        for system in [&source, &package] {
            let root = &system.initial_base[0];
            let bounds = test_route::bounds();
            let mut ctx = test_route::root(&bounds);
            let population = root
                .state()
                .populations
                .keys()
                .next()
                .expect("fixture population");
            let object = &root.state().populations[population]["a"];
            let fields = system
                .reference_model()
                .fields_shared(&object.type_identity, ctx.bounds(), ctx.builder())
                .expect("field declarations")
                .expect("live object");
            let peer = fields
                .iter()
                .find(|field| field.name == "peer")
                .expect("peer field");
            let field = system
                .reference_model()
                .field_identity(peer)
                .expect("peer identity");
            let (indices, _) = root.origin_custody().expect("initial reader custody");
            let node = indices
                .population_node_with_work(population, &mut |_| {
                    Ok::<_, std::convert::Infallible>(())
                })
                .expect("population read")
                .expect("checked population");
            let has_origin =
                |indices: &fsl_semantics::model::object_environment::ReferenceOriginIndices| {
                    indices
                        .field_reference_origins(node, "a", &field)
                        .expect("known field origin or shadow")
                        .population()
                        .is_some()
                };
            assert!(has_origin(indices));
            for (force_general, lower) in [(false, false), (true, false), (true, true)] {
                let mut relation = if lower {
                    system.borrowed_relation_with_lowered_actions(root, "Live", &mut ctx)
                } else {
                    system.borrowed_relation(root, "Live", &mut ctx)
                }
                .expect("preparation")
                .expect("admitted rows");
                if force_general && !lower {
                    relation
                        .prepare_general_for_test("Live", &ctx)
                        .expect("general reference producer");
                }
                let initial = relation
                    .with_admitted_root(root, &mut ctx, |loan, _| Ok(loan.retain_observation()?))
                    .expect("retain the exact root");
                let before = relation
                    .retained_context(NativeParentOrdinal(0), &initial)
                    .expect("root custody");
                let mut capture = Capture::default();
                let row = initial.row().expect("retained root");
                relation
                    .expand(
                        row,
                        &before,
                        &mut ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut capture,
                    )
                    .expect("one equal write");
                let reached = capture.0.expect("retained successor");
                assert_eq!(
                    relation.canonical_key_bytes(row, &ctx).expect("before key"),
                    relation
                        .canonical_key_bytes(reached.row().expect("reached row"), &ctx)
                        .expect("after key"),
                );
                let after = relation
                    .retained_context(NativeParentOrdinal(1), &reached)
                    .expect("candidate custody");
                assert!(!has_origin(
                    after.parent_origins.expect("post origin custody")
                ));
                assert!(has_origin(
                    before.parent_origins.expect("pre origin custody")
                ));
            }
        }
    });
}

#[trace("FR-226-AC-9", "FR-120-AC-3")]
#[test]
fn actual_source_and_bare_equal_reference_application_keeps_native_keys_and_shadows_origins() {
    reference_operation_fixture(|source, bare| {
        let mut charges = Vec::new();
        let bounds = Bounds::new(
            ValueLimits {
                integer_bits: 100_000,
                decimal_digits: 100_000,
                scale_expansion: 100_000,
                text_input_bytes: 100_000,
                text_scalars: 100_000,
                normalized_scalars: 100_000,
                unit_edges: 100_000,
                value_occurrences: 100_000,
            },
            Cancel::new(),
        );
        let mut ctx = EvalContext::route_root(
            &bounds,
            StorageLimits {
                pending_bytes: 1 << 24,
                builder_bytes: 1 << 24,
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        for system in [&source, &bare] {
            let state = &system.initial_base[0];
            let population = DeclarationKey {
                package: "test/origin-copy".to_owned(),
                node: "ix://test/origin-copy/cells".to_owned(),
            };
            assert!(origins_for(
                system,
                state,
                &observe(system, state),
                &population,
                "a",
                "peer"
            )
            .expect("raw field evidence")
            .population()
            .is_some());
            let row = super::key_purpose_tests::with_context(|ctx| {
                super::walk::rows_of(system, state.state(), ctx)
            })
            .expect("original native row")
            .into_iter()
            .next()
            .expect("actual receiver");
            let operation = super::application::OperationRef {
                declaring: row.type_id().clone(),
                name: "touch",
                receiver: row.type_id().clone(),
            };
            let mut zero = super::walk::CandidateCount::new(0);
            assert!(system
                .apply_operation(state, &operation, &|_| true, &mut zero, &mut ctx)
                .is_err());
            assert_eq!(
                zero.used(),
                0,
                "original rejected candidate is not consumed"
            );
            let mut candidates = super::walk::CandidateCount::new(100);
            let result = system
                .apply_operation(state, &operation, &|_| true, &mut candidates, &mut ctx)
                .expect("actual native application/clauses");
            assert!(result.findings.is_empty());
            assert_eq!(
                result.successors.len(),
                1,
                "the original self-reference domain has exactly one choice"
            );
            let after = &result.successors[0].state;
            assert_eq!(
                system
                    .state_key_of(state.state(), &ctx)
                    .expect("native pre key"),
                system
                    .state_key_of(after.state(), &ctx)
                    .expect("native post key")
            );
            assert!(origins_for(
                system,
                after,
                &observe(system, after),
                &population,
                "a",
                "peer"
            )
            .expect("actual explicit write shadow")
            .population()
            .is_none());
            assert!(origins_for(
                system,
                state,
                &observe(system, state),
                &population,
                "a",
                "peer"
            )
            .expect("original P remains")
            .population()
            .is_some());
            charges.push(candidates.used());
        }
        assert_eq!(
            charges[0], charges[1],
            "source and strict Bare keep actual native candidate accounting"
        );
    });
}
