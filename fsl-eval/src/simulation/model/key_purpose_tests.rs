// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real Source/Bare key and restore component controls; no C1 entry activation.

use super::{
    ModelKeyBudget, ModelKeyError, ModelKeyPurpose, ModelKeyResultBudget, ModelSimState,
    ModelSystem, PackageModelInput,
};
use filament_exact::{
    Bounds, Cancel, CancelCause, Integer, StorageBudget, StorageClass, ValueLimits,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use ix_trace_rs::trace;

/// The existing checker caller: it owns the value bounds and the storage owner
/// of its key work and declares the emission unit its final-output chunks are
/// counted in. A denial is retained by the caller that issued it.
struct Caller {
    bounds: Bounds,
    storage: StorageBudget,
    emit_limit: Option<usize>,
    denied: bool,
    emitted: usize,
}

impl Caller {
    fn new(cancel: &Cancel, emit_limit: Option<usize>) -> Self {
        Self {
            bounds: Bounds::new(
                ValueLimits {
                    integer_bits: 1 << 16,
                    decimal_digits: 1 << 16,
                    scale_expansion: 1 << 16,
                    text_input_bytes: 1 << 20,
                    text_scalars: 1 << 20,
                    normalized_scalars: 1 << 20,
                    unit_edges: 1 << 10,
                    value_occurrences: 1 << 20,
                },
                cancel.clone(),
            ),
            storage: StorageBudget::new(StorageClass::Builder, 1 << 30),
            emit_limit,
            denied: false,
            emitted: 0,
        }
    }

    fn poll(&self) -> Result<(), ModelKeyError> {
        self.bounds.poll().map_err(|stop| match stop {
            filament_exact::Stop::Cancelled { cause } => ModelKeyError::Cancelled(cause),
            _ => ModelKeyError::Denied,
        })
    }
}
impl ModelKeyBudget for Caller {
    fn integer(&mut self, _value: &Integer) -> Result<(), ModelKeyError> {
        self.poll()
    }
}
impl ModelKeyResultBudget for Caller {
    fn emitted_key_bytes(&mut self, bytes: usize) -> Result<(), ModelKeyError> {
        self.poll()?;
        if self
            .emit_limit
            .is_some_and(|limit| self.emitted.saturating_add(bytes) > limit)
        {
            self.denied = true;
            return Err(ModelKeyError::Denied);
        }
        self.emitted += bytes;
        Ok(())
    }
}
fn fixture(run: impl FnOnce(ModelSystem<'_>, ModelSystem<'_>)) {
    fixture_with_source(
        b"language \"ix:native\" edition \"1-draft\"; profile v = \"filament.model.complete/v1\"; model M = \"example/config-version\"; function noop using v(): Boolean pure { true }",
        run,
    )
}

/// Run `run` with a fresh route-root context under generous value limits, as
/// the model tests' route roots do.
pub(super) fn with_context<R>(run: impl FnOnce(&mut crate::context::EvalContext<'_>) -> R) -> R {
    let bounds = Bounds::new(crate::test_support::value_limits(), Cancel::new());
    let mut ctx = crate::context::EvalContext::route_root(
        &bounds,
        filament_eval::StorageLimits {
            pending_bytes: 1 << 20,
            builder_bytes: 1 << 20,
        },
        crate::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    run(&mut ctx)
}

/// The same native source/package owners for sibling model API controls.
pub(super) fn fixture_with_source(
    source: &[u8],
    run: impl FnOnce(ModelSystem<'_>, ModelSystem<'_>),
) {
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    let packages = fsl_model_intake::package_input([include_bytes!(
        "../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original config-version model document");
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "key-purpose"),
        "key-purpose.native",
        source,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("original native source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("original source forms");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("original model selection");
    let graph = fsl_semantics::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "key-purpose".to_owned(),
        unit,
        models,
        Vec::new(),
    )
    .expect("original checked declarations")
    .check(
        filament_semantic_value::checking::CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .expect("original checker accepts the fixture");
    let package = fsl_package::CheckedPackage::link(graph);
    let identity = fsl_semantics::model::observation::DocumentRef {
        authority: "test".to_owned(),
        identity: "key-purpose".to_owned(),
    };
    let snapshots = std::collections::BTreeMap::from([(
        identity.clone(),
        serde_json::to_vec(&serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "key-purpose"},
            "observation": "current", "model": {"identity": "example/config-version"},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{
                "population": "ix://example/config-version/config_history", "complete": true,
                "objects": [{"key": "c1", "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]
            }]
        }))
        .expect("original snapshot encoding"),
    )]);
    let request = super::ModelSimulationRequest {
        input: super::ModelCheckInput::source(&package),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![identity],
        universes: vec![super::PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: "example/config-version".to_owned(),
                node: "ix://example/config-version/config_history".to_owned(),
            },
            keys: vec!["c1".to_owned()],
        }],
        limits: crate::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: super::ExpansionLimits {
                max_candidates: 1_000_000,
            },
            emit: EmitLimits::fixture(),
        },
    };
    let source = ModelSystem::new(request.clone()).expect("original checked Source model");
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).unwrap(),
        &packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("strict admission of the same checked emission");
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("actual identity rows");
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
        .expect("strict native supply");
    let input = PackageModelInput::of(
        &bare,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("original Bare model intake");
    let mut bare_request = request;
    bare_request.input = input.input();
    let bare_system = ModelSystem::new(bare_request).expect("strict Bare original model");
    run(source, bare_system);
}

fn first(system: &ModelSystem<'_>) -> ModelSimState {
    system
        .generated_initial()
        .next()
        .expect("actual native first state")
        .expect("original initial producer succeeds")
}

#[trace("FR-120-AC-42", "FR-120-AC-4")]
#[test]
fn source_and_strict_bare_share_original_key_bytes_and_explicit_emission_units() {
    fixture(|source, bare| {
        let mut keys = Vec::new();
        for system in [&source, &bare] {
            let state = first(system);
            let cancel = Cancel::new();
            let mut budget = Caller::new(&cancel, None);
            let temporary = system
                .state_key_bytes_with_purpose(
                    &state,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Temporary(&mut budget),
                    &cancel,
                )
                .expect("temporary native key");
            assert_eq!(budget.emitted, 0);
            let original_entry = system
                .state_key_bytes_with_budget(
                    &state,
                    IdentityLimits::default(),
                    &mut budget,
                    &cancel,
                )
                .expect("existing physical-policy entry");
            assert_eq!(original_entry, temporary);
            assert_eq!(budget.emitted, 0);
            let emitted = system
                .state_key_bytes_with_purpose(
                    &state,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Emitted(&mut budget),
                    &cancel,
                )
                .expect("declared emitted native key");
            assert_eq!(emitted, temporary);
            assert_eq!(budget.emitted, emitted.len());
            let restored = with_context(|ctx| {
                system.restore_state_key(&emitted, IdentityLimits::default(), ctx)
            })
            .expect("same-caller original typed restoration");
            assert_eq!(
                budget.emitted,
                emitted.len(),
                "restore comparison is Temporary"
            );
            assert!(!budget.denied);
            let restored_key = system
                .state_key_bytes_with_purpose(
                    &restored,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Temporary(&mut budget),
                    &cancel,
                )
                .expect("original restored state key");
            assert_eq!(restored_key, emitted);
            assert_eq!(budget.emitted, emitted.len());
            keys.push(emitted);
        }
        assert_eq!(
            keys[0], keys[1],
            "same checked Source and strict Bare identity"
        );
    });
}

#[trace("FR-120-AC-42")]
#[test]
fn source_and_strict_bare_emission_bounds_are_held_by_the_caller_that_declared_them() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let state = first(system);
            let cancel = Cancel::new();
            let mut oracle = Caller::new(&cancel, None);
            let expected = system
                .state_key_bytes_with_purpose(
                    &state,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Temporary(&mut oracle),
                    &cancel,
                )
                .expect("native ordinary byte oracle outside bounded operation");
            assert!(!expected.is_empty());
            for limit in [0, expected.len() - 1, expected.len(), expected.len() + 1] {
                let mut budget = Caller::new(&cancel, Some(limit));
                let result = system.state_key_bytes_with_purpose(
                    &state,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Emitted(&mut budget),
                    &cancel,
                );
                if limit < expected.len() {
                    assert_eq!(result, Err(ModelKeyError::Denied));
                    assert!(budget.denied, "the caller retains its own denial");
                    assert!(budget.emitted <= limit);
                } else {
                    assert_eq!(result.unwrap(), expected);
                    assert!(!budget.denied);
                    assert_eq!(budget.emitted, expected.len());
                }
            }
        }
    });
}

#[trace("FR-120-AC-42")]
#[test]
fn source_and_strict_bare_cancel_before_key_work_keeps_the_observed_cause() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let state = first(system);
            let cancel = Cancel::new();
            let mut budget = Caller::new(&cancel, None);
            cancel.cancel(CancelCause::Requested);
            assert_eq!(
                system.state_key_bytes_with_purpose(
                    &state,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Emitted(&mut budget),
                    &cancel,
                ),
                Err(ModelKeyError::Cancelled(CancelCause::Requested))
            );
            assert_eq!(budget.emitted, 0);
            assert!(!budget.denied);
        }
    });
}
