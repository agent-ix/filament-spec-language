// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real Source/Bare key and restore component controls; no C1 entry activation.

use super::{ModelKeyError, ModelSimState, ModelSystem, PackageModelInput};
use filament_exact::{Bounds, Cancel, CancelCause, PhysicalStop, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use ix_trace_rs::trace;

/// Run `run` under a route-root context over `bounds` whose builder and
/// pending owners hold `bytes` each.
fn with_storage<R>(
    bounds: &Bounds,
    bytes: u64,
    run: impl FnOnce(&mut crate::context::EvalContext<'_>) -> R,
) -> R {
    let mut ctx = crate::context::EvalContext::route_root(
        bounds,
        filament_eval::StorageLimits {
            pending_bytes: bytes,
            builder_bytes: bytes,
        },
        crate::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    run(&mut ctx)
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
    let kernel_bounds = Bounds::new(crate::test_support::value_limits(), Cancel::new());
    let kernel_storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 30);
    let packages = fsl_model_intake::package_input(
        [include_bytes!("../../../../examples/config-version/model.semantic-ir.json").as_slice()],
        &kernel_bounds,
        &kernel_storage,
    )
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
        &kernel_bounds,
        &kernel_storage,
    )
    .expect("original model selection");
    let graph = fsl_semantics::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "key-purpose".to_owned(),
        unit,
        models,
        Vec::new(),
        &kernel_bounds,
        &kernel_storage,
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
    let source = with_context(|ctx| ModelSystem::new(request.clone(), ctx))
        .expect("original checked Source model");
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
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("actual identity rows");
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
        .expect("strict native supply");
    let input = PackageModelInput::of(
        &bare,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("original Bare model intake");
    let mut bare_request = request;
    bare_request.input = input.input();
    let bare_system = with_context(|ctx| ModelSystem::new(bare_request, ctx))
        .expect("strict Bare original model");
    run(source, bare_system);
}

/// The first generated initial state, built under the test route.
fn first(system: &ModelSystem<'_>) -> ModelSimState {
    with_context(|ctx| {
        system
            .generated_initial()
            .pull(ctx)
            .expect("actual native first state")
            .expect("original initial producer succeeds")
    })
}

#[trace("FR-120-AC-42", "FR-120-AC-4")]
#[test]
fn source_and_strict_bare_share_original_key_bytes_and_restore() {
    fixture(|source, bare| {
        let mut keys = Vec::new();
        for system in [&source, &bare] {
            let state = first(system);
            let key = with_context(|ctx| {
                system.state_key_bytes_with_budget(&state, IdentityLimits::default(), ctx)
            })
            .expect("native key");
            let restored =
                with_context(|ctx| system.restore_state_key(&key, IdentityLimits::default(), ctx))
                    .expect("same-caller original typed restoration");
            let restored_key = with_context(|ctx| {
                system.state_key_bytes_with_budget(&restored, IdentityLimits::default(), ctx)
            })
            .expect("original restored state key");
            assert_eq!(restored_key, key);
            keys.push(key);
        }
        assert_eq!(
            keys[0], keys[1],
            "same checked Source and strict Bare identity"
        );
    });
}

/// The key's builder bytes are held on the route's builder owner: the
/// smallest admitting bound admits, one byte below it is the storage stop.
#[trace("FR-120-AC-42")]
#[test]
fn source_and_strict_bare_key_work_stops_on_a_small_builder_budget() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let state = first(system);
            let bounds = Bounds::new(crate::test_support::value_limits(), Cancel::new());
            let encode = |bytes: u64| {
                with_storage(&bounds, bytes, |ctx| {
                    system.state_key_bytes_with_budget(&state, IdentityLimits::default(), ctx)
                })
            };
            let expected = encode(1 << 20).expect("an ample builder owner admits the key");
            let (mut low, mut high) = (0_u64, 1_u64 << 20);
            while low < high {
                let middle = low + (high - low) / 2;
                if encode(middle).is_ok() {
                    high = middle;
                } else {
                    low = middle + 1;
                }
            }
            assert!(low > 0, "the key holds builder bytes");
            assert_eq!(encode(low).expect("the held bytes admit"), expected);
            assert!(
                matches!(
                    encode(low - 1),
                    Err(ModelKeyError::Stopped(Stop::Physical(
                        PhysicalStop::WorkspaceLimit { .. }
                    )))
                ),
                "one byte below the held bytes is the storage stop"
            );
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
            cancel.cancel(CancelCause::Requested);
            let bounds = Bounds::new(crate::test_support::value_limits(), cancel);
            assert_eq!(
                with_storage(&bounds, 1 << 20, |ctx| {
                    system.state_key_bytes_with_budget(&state, IdentityLimits::default(), ctx)
                }),
                Err(ModelKeyError::Stopped(Stop::Cancelled {
                    cause: CancelCause::Requested
                }))
            );
        }
    });
}
