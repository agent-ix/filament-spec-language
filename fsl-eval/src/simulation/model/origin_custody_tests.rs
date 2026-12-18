// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authentic initial-reader custody and original native typed writes. These
//! are component controls, not a completed warning-history or GC oracle.

use super::{
    Cell, ExpansionLimits, ModelCheckInput, ModelSimState, ModelSimulationRequest, ModelSystem,
    PackageModelInput, PopulationUniverse,
};
use filament_checked::key::DeclarationKey;
use filament_exact::{ScalarLimits, Value};
use filament_semantic_value::admission::PathStep;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_package::{BarePackage, BareSupply, CheckedPackage, V2ReadLimits};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{DocumentRef, Observation, ObservationLimits};
use ix_trace_rs::trace;
use std::collections::BTreeMap;

const LIMITS: ScalarLimits = ScalarLimits {
    integer_bits: 100_000,
    decimal_digits: 100_000,
    scale_expansion: 100_000,
    text_input_bytes: 100_000,
    text_scalars: 100_000,
    normalized_scalars: 100_000,
    unit_edges: 100_000,
    value_occurrences: 100_000,
    work_units: 1_000_000,
    result_units: 100_000,
    projection_bytes: 0,
};

pub(super) fn fixture(run: impl FnOnce(ModelSystem<'_>, ModelSystem<'_>)) {
    let models = fsl_model_intake::package_input([include_bytes!(
        "../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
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
    )
    .expect("actual selected model");
    let source = CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "stored-over-domain".to_owned(),
            unit,
            selected,
            Vec::new(),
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
            evaluation_live_occurrences: 1_048_576,
            accounting_work_units: 1_000_000,
            meter: LIMITS,
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let original_source =
        ModelSystem::new(request.clone()).expect("actual original source initial reader");
    let read = fsl_package::read_evaluation_package(
        &source,
        fsl_semantics::library::LibraryName::new("stored-over-domain").expect("library"),
        &models,
        V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("actual checked emission strictly reads");
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("actual joined native identities");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("actual equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("strict native Bare supply");
    let input = PackageModelInput::of(&bare, &models, ModelNormalizationLimits::default())
        .expect("actual package model context");
    let mut package_request = request;
    package_request.input = input.input();
    let original_package =
        ModelSystem::new(package_request).expect("actual strict Bare initial reader");
    run(original_source, original_package);
}

fn population() -> DeclarationKey {
    DeclarationKey {
        package: "example/config-version".to_owned(),
        node: "ix://example/config-version/config_history".to_owned(),
    }
}
pub(super) fn cell(system: &ModelSystem<'_>, name: &str) -> Cell {
    let population = population();
    let state = &system.initial_base[0];
    let object = &state.state().populations[&population]["c1"];
    let fields = system
        .reference_model()
        .fields_shared(&object.type_identity)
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
    match state.origin_custody() {
        Some((indices, writes)) => system.reference_model().observation_with_origins(
            state.state(),
            identity,
            indices,
            writes.map(|writes| writes.as_ref()),
        ),
        None => system
            .reference_model()
            .observation(state.state(), identity),
    }
    .expect("same original observer")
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
    let fields = system
        .reference_model()
        .fields_shared(&object.type_identity)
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
        for system in [&source, &bare] {
            let state = &system.initial_base[0];
            assert!(
                state.origin_custody().is_some(),
                "actual document/initial producer moved custody"
            );
            let before = system
                .state_key_of(state.state())
                .expect("native canonical key");
            let observation = observe(system, state);
            assert!(
                parent_has_population(system, state, &observation),
                "raw explicit target P was not lost"
            );
            assert_eq!(
                before,
                system.state_key_of(state.state()).expect("same key")
            );
            let generated = system
                .generated_initial()
                .next()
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
        for system in [&source, &bare] {
            let original = &system.initial_base[0];
            let parent = cell(system, "parent");
            let scalar = cell(system, "versionNumber");
            let mut unchanged = original.clone();
            unchanged.set_cell(
                &scalar,
                Some(unchanged.cell(&scalar).expect("scalar").clone()),
            );
            assert!(
                parent_has_population(system, &unchanged, &observe(system, &unchanged)),
                "scalar write cannot erase unrelated genuine evidence"
            );
            let mut rewritten = original.clone();
            let old_key = system.state_key_of(original.state()).expect("original key");
            rewritten.set_cell(
                &parent,
                Some(rewritten.cell(&parent).expect("reference").clone()),
            );
            assert_eq!(
                old_key,
                system
                    .state_key_of(rewritten.state())
                    .expect("equal-valued native state key")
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
        }
    });
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn arbitrary_equal_state_mutation_cannot_keep_original_admission_authority() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let mut state = system.initial_base[0].clone();
            let before = system.state_key_of(state.state()).expect("original key");
            let _arbitrary = state.state_mut();
            assert!(state.origin_custody().is_none());
            assert_eq!(
                before,
                system
                    .state_key_of(state.state())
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

// This adapter owns NO counters or payload ledger. The control below qualifies
// only the native outgoing-handle operation, not full backing registration/GC.
struct Handles<'a> {
    owner: &'a fsl_foundation::budget::DiagnosticBudget,
    first: Option<fsl_foundation::budget::BudgetStop>,
}
impl Handles<'_> {
    fn result(
        &mut self,
        result: Result<(), fsl_foundation::budget::BudgetStop>,
    ) -> Result<(), filament_exact::ReservationDenied> {
        match result {
            Ok(()) => Ok(()),
            Err(original) => {
                if self.first.is_none() {
                    self.first = Some(original);
                }
                Err(filament_exact::ReservationDenied)
            }
        }
    }
}
impl filament_exact::Reservation for Handles<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        let bytes = u64::try_from(bytes).expect("actual native handle bytes fit u64");
        self.result(self.owner.retain(bytes))
    }
}
impl filament_exact::IntegerDecimalBudget for Handles<'_> {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.result(
            self.owner.charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                    .work(filament_exact::Integer::from(units)),
            ),
        )
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn original_custody_handles_keep_exact_zero_boundary_work_and_cancel_prefix() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            use filament_exact::{Cancel, CancelCause, LimitKind};
            use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
            let (indices, _) = system.initial_base[0]
                .origin_custody()
                .expect("real reader product");
            // This actual reader installs field+population roots; the
            // original product has no context or written delta. EACH real outgoing ref is8.
            let exact = 16;
            for retained in [0, exact - 1, exact, exact + 1] {
                let request = Cancel::new();
                let _counting = request.count_charges();
                let owner = DiagnosticBudget::new(retained, LIMITS, &request);
                let mut handles = Handles {
                    owner: &owner,
                    first: None,
                };
                let result = indices.try_clone_with_budget(&mut handles);
                if retained >= exact {
                    let copied = result.expect("exact actual outgoing roots fit");
                    assert!(handles.first.is_none());
                    assert_eq!(owner.usage().retained_bytes, exact);
                    assert_eq!(owner.usage().work_units, 2);
                    let expected = indices
                        .population_node_with_work(&population(), &mut |_| {
                            Ok::<_, std::convert::Infallible>(())
                        })
                        .expect("native lookup")
                        .expect("original P");
                    assert_eq!(
                        copied
                            .population_node_with_work(&population(), &mut |_| Ok::<
                                _,
                                std::convert::Infallible,
                            >(
                                ()
                            ))
                            .expect("same lookup"),
                        Some(expected)
                    );
                } else {
                    assert!(result.is_err());
                    let Some(BudgetStop::Limit(original)) = handles.first.take() else {
                        panic!("original retained stop")
                    };
                    assert_eq!(
                        original.setting(),
                        fsl_foundation::setting::Setting::AnalysisRetainedBytes
                    );
                    assert_eq!(original.configured_bound(), retained);
                    assert_eq!(
                        owner.usage().retained_bytes,
                        if retained == 0 { 0 } else { 8 }
                    );
                }
                assert_eq!(
                    request.charges(),
                    0,
                    "diagnostic metadata must not poll the verdict"
                );
            }
            let request = Cancel::new();
            let mut limits = LIMITS;
            limits.work_units = 1;
            let owner = DiagnosticBudget::new(exact, limits, &request);
            let mut handles = Handles {
                owner: &owner,
                first: None,
            };
            assert!(indices.try_clone_with_budget(&mut handles).is_err());
            let Some(BudgetStop::Accounting(original)) = handles.first.take() else {
                panic!("original work stop")
            };
            assert_eq!(original.limit_kind, LimitKind::WorkUnits);
            assert_eq!(original.consumed, 1);
            assert_eq!(owner.usage().retained_bytes, 8);
            owner.cancel(CancelCause::Requested);
            assert_eq!(
                original.limit, 1,
                "later cancellation cannot rewrite the returned native prefix"
            );
            let owner = DiagnosticBudget::new(exact, LIMITS, &request);
            owner.cancel(CancelCause::Requested);
            let mut handles = Handles {
                owner: &owner,
                first: None,
            };
            assert!(indices.try_clone_with_budget(&mut handles).is_err());
            assert!(matches!(
                handles.first,
                Some(BudgetStop::Cancelled(CancelCause::Requested))
            ));
            assert_eq!(owner.usage().work_units, 0);
            assert_eq!(owner.usage().retained_bytes, 0);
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
        let value = original
            .cell(&parent)
            .expect("authentic original reference value")
            .clone();
        system.initial_stages.push(super::InitialStage {
            type_key,
            field: parent.field.clone(),
            values: super::domain::Domain::Listed(vec![value]),
        });
        let generated = system
            .generated_initial()
            .next()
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
        for system in [&source, &bare] {
            let first = system
                .precheck_observation()
                .expect("actual retained first state")
                .expect("fixture has a first state");
            let original = system
                .native_precheck_observation(first)
                .expect("actual retained state authorizes its O")
                .as_ref()
                .expect("native observation");
            assert!(parent_has_population(system, first, original));
            let second = system
                .native_precheck_observation(first)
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
                    .state_key_of(first.state())
                    .expect("original native key"),
                system
                    .state_key_of(foreign.state())
                    .expect("equal native key")
            );
            assert!(
                system.native_precheck_observation(&foreign).is_none(),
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
        body: "post Keep using v on M::Cell::touch { true }".to_owned(),
        initial: serde_json::json!({"peer":{"reference":{"population":"ix://test/origin-copy/cells","key":"a"}}}),
    });
    let request = world.request_input(ModelCheckInput::source(&world.package), 100);
    let source = ModelSystem::new(request.clone()).expect("actual source setup");
    let read = fsl_package::read_evaluation_package(
        &world.package,
        fsl_semantics::library::LibraryName::new(world.package.checked().package_name())
            .expect("library"),
        request.packages,
        V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("original checked emission/read");
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("actual identities");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("actual equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("strict Bare supply");
    let input = PackageModelInput::of(&bare, request.packages, ModelNormalizationLimits::default())
        .expect("actual native package context");
    let mut bare_request = request;
    bare_request.input = input.input();
    let package = ModelSystem::new(bare_request).expect("actual strict Bare setup");
    run(source, package);
}

#[trace("FR-226-AC-9", "FR-120-AC-3")]
#[test]
fn actual_source_and_bare_equal_reference_application_keeps_native_keys_and_shadows_origins() {
    reference_operation_fixture(|source, bare| {
        let mut charges = Vec::new();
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
            let row = super::walk::rows_of(system, state.state())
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
                .apply_operation(state, &operation, &|_| true, &mut zero)
                .is_err());
            assert_eq!(
                zero.used(),
                0,
                "original rejected candidate is not consumed"
            );
            let mut candidates = super::walk::CandidateCount::new(100);
            let result = system
                .apply_operation(state, &operation, &|_| true, &mut candidates)
                .expect("actual native application/clauses");
            assert!(result.findings.is_empty());
            assert_eq!(
                result.successors.len(),
                1,
                "the original self-reference domain has exactly one choice"
            );
            let after = &result.successors[0].state;
            assert_eq!(
                system.state_key_of(state.state()).expect("native pre key"),
                system.state_key_of(after.state()).expect("native post key")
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
