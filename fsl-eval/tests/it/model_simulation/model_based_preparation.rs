// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepared model-based targets retain their original invocation authority.

use super::*;
#[path = "model_based_preparation/declaring_context.rs"]
mod declaring_context;
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, CancelCause, Stop, StorageBudget};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{
    run_model_based_test, ModelBasedTestError, ModelBasedTestEvidence, ModelBasedTestInput,
    ModelBasedTestRefusal, ModelBasedTestRequest, ModelBasedTestSubject, NativeAdmission,
    PackageModelInput, PendingClauseForm, PendingPackageForm, ReferenceExecution, RootAdmission,
};
use std::cell::Cell;
use std::sync::Arc;

type SharedReference = Arc<ReferenceExecution>;

fn temporal_world() -> World {
    build_world_document_with_header(
        counters_document(
            vec![operation("observe", &[], None, frame(&[], false, false))],
            false,
        ),
        "temporal Prepared using ep over (c: M::Counter) clock \"model-steps\" \
         on origin { always[0,3] holds(c.value >= 0) }",
        "profile ep = \"filament.temporal.event-position.false-extension/v1\";\n",
        false,
        false,
    )
    .expect("the real temporal fixture checks")
}

fn request<'a>(
    world: &'a World,
    initial: &DocumentRef,
    positions: u64,
) -> ModelBasedTestRequest<'a> {
    ModelBasedTestRequest {
        clause: Some(
            world.package.checked().temporal_clauses()[0]
                .identity()
                .clone(),
        ),
        profile: sampler(),
        seed: 7,
        max_cases: 1,
        max_trace_length: Some(4),
        max_steps: u64::MAX,
        max_value_bits: None,
        subject: Some(ModelBasedTestSubject {
            packages: &world.packages,
            snapshots: &world.snapshots,
            initial: vec![initial.clone()],
            universes: universe(&["c1"]),
        }),
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        position_limit: positions,
    }
}

/// Run `run` over the model input of `world`'s genuine emission, bound to
/// its original native context.
fn with_input<T>(
    world: &World,
    run: impl FnOnce(PackageModelInput<'_>, SharedReference) -> T,
) -> T {
    let emit = fsl_package::EmitLimits::fixture();
    let graph = world.package.checker_record();
    let selections = [fsl_package::temporal_clock_selection(
        graph.source().clone(),
        graph.temporal_clause_facts()[0].span(),
        filament_contract_model::ClockConfiguration::EventPosition {
            sequence_authority: "model-steps".into(),
        },
    )];
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&selections),
            ..fsl_package::EmitRequest::original(emit)
        },
    )
    .expect("the checked fixture emits with its genuine event-position clock selection");
    let limits = fsl_package::V2ReadLimits::fixture();
    let read = fsl_package::read_evaluation_emission(
        &world.package,
        &emission,
        fsl_semantics::library::LibraryName::new(world.package.checked().package_name())
            .expect("the source package has its checked name"),
        &world.packages,
        limits,
        emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("the emitted bytes admit unchanged");
    let bounds = route::bounds();
    let storage = route::builder(route::STORAGE_BYTES);
    let supply = fsl_package::source_supply(&read, &bounds, &storage)
        .expect("the same caller holds the real supply");
    let bare = supply
        .bare(&read, &bounds, &storage)
        .expect("the same caller holds the admitted package view");
    let input = PackageModelInput::of_item_inputs_cancellable(
        &bare,
        None,
        &[],
        &world.packages,
        ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("the original invocation constructs its model input");
    let original = Arc::new(ReferenceExecution::new(&bounds, &storage));
    let input = input.with_reference_budget(Arc::clone(&original), IdentityLimits::default());
    assert!(Arc::ptr_eq(
        input
            .input()
            .reference_budget()
            .expect("the original binding is retained")
            .0,
        &original,
    ));
    run(input, original)
}

/// Prepare `request` under the caller's `bounds` and `storage`.
fn prepare_under(
    input: &PackageModelInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), Box<ModelBasedTestError>> {
    input
        .prepare_model_based_target(request, bounds, storage)
        .map_err(Box::new)
}

/// Prepare `request` under the generous test route.
fn prepare(
    input: &PackageModelInput<'_>,
    request: &ModelBasedTestRequest<'_>,
) -> Result<(), Box<ModelBasedTestError>> {
    prepare_under(
        input,
        request,
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
}

#[derive(Default)]
struct CountAdmission(Cell<u64>);

impl RootAdmission for CountAdmission {
    fn parameter(
        &self,
        ty: &filament_exact::ValueType,
        value: &Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, filament_exact::Stop> {
        self.0.set(self.0.get() + 1);
        NativeAdmission.parameter(ty, value, bounds, storage)
    }

    fn value(
        &self,
        ty: &filament_exact::ValueType,
        value: &Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, filament_exact::Stop> {
        self.0.set(self.0.get() + 1);
        NativeAdmission.value(ty, value, bounds, storage)
    }
}

fn assert_unprepared(input: &PackageModelInput<'_>, request: &ModelBasedTestRequest<'_>) {
    let admission = CountAdmission::default();
    let refusal = run_model_based_test(
        ModelBasedTestInput::Package(input),
        request,
        &admission,
        &mut route::root(&route::bounds()),
    )
    .map_err(expect_model_request_refusal)
    .expect_err("a failed or stale preparation cannot authorize a test case");
    assert_binding_refusal(refusal);
    assert_eq!(admission.0.get(), 0, "no root is admitted and no case runs");
}

fn assert_binding_refusal(refusal: ModelBasedTestRefusal) {
    assert_eq!(
        (refusal.member, refusal.code, refusal.cause),
        ("package", "invalid_model_binding", "malformed-declaration"),
    );
}

fn classification_limit(error: ModelBasedTestError) -> fsl_foundation::diagnostic::LimitExceeded {
    let ModelBasedTestError::PackageClause { failure, .. } = error else {
        panic!("the original package clause owns the position limit: {error:?}");
    };
    let PendingClauseForm::Build(fsl_semantics::source::PackageClauseRefusal::Domains(
        fsl_semantics::family::ClassifyFailure::Limit(limit),
    )) = *failure
    else {
        panic!("the actual domain classifier retains its limit: {failure:?}");
    };
    limit
}

/// The kernel stop a preparation or a run returned: either the run's own
/// stop or the stop its native preparation owner retains.
fn kernel_stop(error: ModelBasedTestError) -> Stop {
    match error {
        ModelBasedTestError::Stopped(stop) => *stop,
        ModelBasedTestError::PackageValueInput { failure, .. } => {
            let PendingPackageForm::Preparation(failure) = *failure else {
                panic!("the original package preparation owns this stop: {failure:?}");
            };
            failure
                .stop()
                .cloned()
                .unwrap_or_else(|| panic!("the preparation retains its kernel stop: {failure:?}"))
        }
        other => panic!("a stop is never an authorization miss: {other:?}"),
    }
}

const DEADLINE: Stop = Stop::Cancelled {
    cause: CancelCause::Deadline,
};

#[trace("FR-752-AC-26")]
#[test]
fn a_generous_temporal_preparation_cannot_authorize_an_insufficient_position_bound() {
    let mut world = temporal_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let high = request(&world, &initial, 10_000);
    let low = request(&world, &initial, 0);
    let cold = with_input(&world, |input, _| {
        let limit = classification_limit(
            *prepare(&input, &low)
                .expect_err("zero positions cannot classify the actual subject root"),
        );
        assert_unprepared(&input, &low);
        limit
    });
    with_input(&world, |input, _| {
        prepare(&input, &high).expect("the high bound prepares the actual claim");
        let warm = classification_limit(
            *prepare(&input, &low)
                .expect_err("the high success cannot replace low-bound classification"),
        );
        assert_eq!(
            warm, cold,
            "warm and cold retain the same setting, bound, actual and locus"
        );
        assert_eq!(warm.configured_bound(), 0);
        assert_eq!(warm.actual(), 1);
        assert_unprepared(&input, &low);
        prepare(&input, &high)
            .expect("a failed different tuple does not corrupt a valid high-bound target");
    });
}

#[trace("FR-752-AC-26")]
#[test]
fn a_prepared_cache_hit_observes_the_callers_cancellation() {
    let mut world = temporal_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let request = request(&world, &initial, 10_000);
    with_input(&world, |input, _| {
        prepare(&input, &request).expect("the target prepares before cancellation");
        let stop = kernel_stop(
            *prepare_under(
                &input,
                &request,
                &route::cancelled(CancelCause::Deadline),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect_err("an exact cache hit must still observe the caller's cancellation"),
        );
        assert_eq!(stop, DEADLINE, "cancellation is never relabeled");
    });
}

#[trace("FR-752-AC-26")]
#[test]
fn a_direct_sole_entry_hit_stops_on_its_callers_cancellation_or_storage_before_admission() {
    let mut world = temporal_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let request = request(&world, &initial, 10_000);
    with_input(&world, |input, _| {
        prepare(&input, &request).unwrap();
        let record = run_model_based_test(
            ModelBasedTestInput::Package(&input),
            &request,
            &NativeAdmission,
            &mut route::root(&route::bounds()),
        )
        .expect("a genuine direct hit runs from the prepared original owner");
        assert_eq!(record.result, ModelBasedTestEvidence::Tested);
        assert_eq!(record.counts.generated, 1);
    });
    for cancelled in [false, true] {
        with_input(&world, |input, _| {
            prepare(&input, &request).unwrap();
            let admission = CountAdmission::default();
            let bounds = if cancelled {
                route::cancelled(CancelCause::Deadline)
            } else {
                route::bounds()
            };
            let mut ctx = if cancelled {
                route::root(&bounds)
            } else {
                route::root_with_storage(&bounds, 0)
            };
            let stop = kernel_stop(
                run_model_based_test(
                    ModelBasedTestInput::Package(&input),
                    &request,
                    &admission,
                    &mut ctx,
                )
                .expect_err("the direct hit cannot run past its caller's stop"),
            );
            assert_eq!(admission.0.get(), 0, "the stop precedes root admission");
            if cancelled {
                assert_eq!(stop, DEADLINE);
            } else {
                assert!(
                    matches!(stop, Stop::Physical(_)),
                    "an empty owner is a storage stop: {stop:?}"
                );
            }
        });
    }
}

#[trace("FR-752-AC-26")]
#[test]
fn identical_reference_binding_preserves_preparation_but_ledger_or_policy_rebind_refuses() {
    let mut world = temporal_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let request = request(&world, &initial, 10_000);
    with_input(&world, |input, ledger| {
        prepare(&input, &request).expect("the target prepares on its original owner");
        let input = input.with_reference_budget(Arc::clone(&ledger), IdentityLimits::default());
        let record = run_model_based_test(
            ModelBasedTestInput::Package(&input),
            &request,
            &NativeAdmission,
            &mut route::root(&route::bounds()),
        )
        .expect("reattaching the exact original handle and policy preserves authorization");
        assert_eq!(record.result, ModelBasedTestEvidence::Tested);
        assert_eq!(record.counts.generated, 1);
        assert_eq!(record.clause_node, request.clause);
    });
    for change_identity_policy in [false, true] {
        with_input(&world, |input, ledger| {
            prepare(&input, &request).expect("the original binding prepares");
            let replacement = if change_identity_policy {
                Arc::clone(&ledger)
            } else {
                Arc::new(ReferenceExecution::new(
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                ))
            };
            let policy = if change_identity_policy {
                IdentityLimits::default().with_input_bytes(1_048_576)
            } else {
                IdentityLimits::default()
            };
            let input = input.with_reference_budget(replacement, policy);
            let failure = *prepare(&input, &request)
                .expect_err("a different ledger or identity policy cannot inherit preparation");
            let ModelBasedTestError::RequestRefused(refusal) = failure else {
                panic!("rebinding is the specified package-binding refusal: {failure:?}");
            };
            assert_binding_refusal(*refusal);
            assert_unprepared(&input, &request);
        });
    }
}
