// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepared model-based targets retain their original invocation authority.

use super::*;
#[path = "model_based_preparation/declaring_context.rs"]
mod declaring_context;
#[path = "model_based_preparation/fault_ownership.rs"]
mod fault_ownership;
use filament_contract_model::{
    CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::CancelCause;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{
    run_model_based_test, ModelBasedTestError, ModelBasedTestEvidence, ModelBasedTestInput,
    ModelBasedTestRefusal, ModelBasedTestRequest, ModelBasedTestSubject, NativeAdmission,
    PackageModelInput, PendingClauseForm, PendingPackageForm, RootAdmission,
};
use fsl_package::input_preparation::InputPreparationStop;
use std::cell::Cell;
use std::sync::{Arc, Mutex};

type SharedBudget = Arc<Mutex<NativeJoinBudget>>;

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

fn with_input<T>(
    world: &World,
    work: u64,
    cancel: &Cancel,
    run: impl FnOnce(PackageModelInput<'_>, SharedBudget) -> T,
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
    let mut original = NativeJoinBudget::new(work, u64::MAX).with_read_storage_limit(u64::MAX);
    original
        .accounted_charge(
            NativeJoinChargeKind::Work,
            3,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "caller-prefix",
            },
        )
        .expect("the caller's earlier sibling already spent three work units");
    let supply = fsl_package::source_supply(&read, &mut original)
        .expect("the same caller funds the real supply");
    let bare = supply
        .bare(&read, &mut original)
        .expect("the same caller funds the admitted package view");
    let input = PackageModelInput::of_item_inputs_cancellable(
        &bare,
        None,
        &[],
        &world.packages,
        ModelNormalizationLimits::default(),
        cancel,
    )
    .expect("the original invocation constructs its model input");
    let original = Arc::new(Mutex::new(original));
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

fn stopped_consumer(
    input: &PackageModelInput<'_>,
    request: &ModelBasedTestRequest<'_>,
) -> CheckedTraversalBudgetError {
    let admission = CountAdmission::default();
    let error = run_model_based_test(
        ModelBasedTestInput::Package(input),
        request,
        &admission,
        &mut route::root(&route::bounds()),
    )
    .expect_err("an original stopped lookup cannot complete an authority-miss decision");
    assert_eq!(admission.0.get(), 0, "the stopped lookup admits no root");
    native_stop(error)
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

fn native_stop(error: ModelBasedTestError) -> CheckedTraversalBudgetError {
    let ModelBasedTestError::PackageValueInput { failure, .. } = error else {
        panic!("the native preparation boundary retains its original stop: {error:?}");
    };
    let PendingPackageForm::Preparation(failure) = *failure else {
        panic!("the original package preparation owns this stop: {failure:?}");
    };
    match failure.stop() {
        Some(InputPreparationStop::Native(original)) => original,
        other => panic!("the original ledger and cancellation are retained: {other:?}"),
    }
}

#[trace("FR-752-AC-26")]
#[test]
fn a_generous_temporal_preparation_cannot_authorize_an_insufficient_position_bound() {
    let mut world = temporal_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let high = request(&world, &initial, 10_000);
    let low = request(&world, &initial, 0);
    let cold = with_input(&world, u64::MAX, &Cancel::new(), |input, _| {
        let limit = classification_limit(
            input
                .prepare_model_based_target(
                    &low,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect_err("zero positions cannot classify the actual subject root"),
        );
        assert_unprepared(&input, &low);
        limit
    });
    with_input(&world, u64::MAX, &Cancel::new(), |input, _| {
        input
            .prepare_model_based_target(
                &high,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the high bound prepares the actual claim");
        let warm = classification_limit(
            input
                .prepare_model_based_target(
                    &low,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect_err("the high success cannot replace low-bound classification"),
        );
        assert_eq!(
            warm, cold,
            "warm and cold retain the same setting, bound, actual and locus"
        );
        assert_eq!(warm.configured_bound(), 0);
        assert_eq!(warm.actual(), 1);
        assert_unprepared(&input, &low);
        input
            .prepare_model_based_target(
                &high,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("a failed different tuple does not corrupt a valid high-bound target");
    });
}

#[trace("FR-752-AC-26")]
#[test]
fn a_cache_hit_spends_the_original_ledger_and_retains_its_first_unpaid_charge() {
    let mut world = temporal_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let request = request(&world, &initial, 10_000);
    let first_success_work = with_input(&world, u64::MAX, &Cancel::new(), |input, ledger| {
        input
            .prepare_model_based_target(
                &request,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the initial target prepares");
        let before = ledger.lock().unwrap().consumed();
        input
            .prepare_model_based_target(
                &request,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the exact cache hit is funded");
        let after = ledger.lock().unwrap().consumed();
        assert!(
            after.work > before.work,
            "a cache hit keeps its original native visit charge"
        );
        assert!(after.storage >= before.storage);
        before.work
    });
    with_input(
        &world,
        first_success_work,
        &Cancel::new(),
        |input, ledger| {
            input
                .prepare_model_based_target(
                    &request,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("the exact measured original allowance completes the first preparation");
            let paid_before = ledger.lock().unwrap().consumed();
            assert_eq!(paid_before.work, first_success_work);
            let stop = native_stop(
                input
                    .prepare_model_based_target(
                        &request,
                        &route::bounds(),
                        &route::builder(route::STORAGE_BYTES),
                    )
                    .expect_err("the next cache-hit charge is unpaid on the original allowance"),
            );
            let CheckedTraversalBudgetError::Exhausted {
                denied,
                bound,
                paid,
                locus,
            } = stop
            else {
                panic!("the original work denial remains typed: {stop:?}");
            };
            let original = ledger.lock().unwrap();
            assert_eq!(bound, first_success_work);
            assert_eq!(paid, paid_before);
            assert_eq!(original.consumed(), paid);
            assert_eq!(original.first_unpaid(), Some(denied));
            assert_eq!(original.first_unpaid_locus(), Some(locus));
            assert_eq!(denied.kind, NativeJoinChargeKind::Work);
            assert!(u128::from(paid.work) + denied.amount > u128::from(bound));
            drop(original);
            assert_eq!(stopped_consumer(&input, &request), stop);
            let original = ledger.lock().unwrap();
            assert_eq!(
                original.consumed(),
                paid,
                "the failed attempt creates no fresh allowance"
            );
            assert_eq!(original.first_unpaid(), Some(denied));
        },
    );
}

#[trace("FR-752-AC-26")]
#[test]
fn a_prepared_cache_hit_observes_the_original_cancellation_handle() {
    let mut world = temporal_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let request = request(&world, &initial, 10_000);
    let cancel = Cancel::new();
    with_input(&world, u64::MAX, &cancel, |input, ledger| {
        input
            .prepare_model_based_target(
                &request,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the target prepares before cancellation");
        let paid_before = ledger.lock().unwrap().consumed();
        cancel.cancel(CancelCause::Deadline);
        let stop = native_stop(
            input
                .prepare_model_based_target(
                    &request,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect_err("an exact cache hit must still observe the retained cancellation"),
        );
        let CheckedTraversalBudgetError::Cancelled { cause, paid, locus } = stop else {
            panic!("cancellation is never relabeled as native exhaustion: {stop:?}");
        };
        assert_eq!(cause, CancelCause::Deadline);
        assert_eq!(paid, paid_before);
        assert_eq!(ledger.lock().unwrap().consumed(), paid_before);
        assert_eq!(locus.source, NativeJoinLocusSource::Package);
        let CheckedTraversalBudgetError::Cancelled { cause, paid, .. } =
            stopped_consumer(&input, &request)
        else {
            panic!("the retained cancellation remains a native stop");
        };
        assert_eq!(cause, CancelCause::Deadline);
        assert_eq!(paid, paid_before);
    });
}

#[trace("FR-752-AC-26")]
#[test]
fn a_direct_sole_entry_hit_uses_its_original_ledger_and_cancel_before_admission() {
    let mut world = temporal_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let request = request(&world, &initial, 10_000);
    let prepared_work = with_input(&world, u64::MAX, &Cancel::new(), |input, ledger| {
        input
            .prepare_model_based_target(
                &request,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap();
        let before = ledger.lock().unwrap().consumed();
        let record = run_model_based_test(
            ModelBasedTestInput::Package(&input),
            &request,
            &NativeAdmission,
            &mut route::root(&route::bounds()),
        )
        .expect("a genuine direct hit runs from the prepared original owner");
        assert_eq!(record.result, ModelBasedTestEvidence::Tested);
        assert_eq!(record.counts.generated, 1);
        assert!(ledger.lock().unwrap().consumed().work > before.work);
        before.work
    });
    for cancelled in [false, true] {
        let original_cancel = Cancel::new();
        let work = if cancelled { u64::MAX } else { prepared_work };
        with_input(&world, work, &original_cancel, |input, ledger| {
            input
                .prepare_model_based_target(
                    &request,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .unwrap();
            let paid_before = ledger.lock().unwrap().consumed();
            if cancelled {
                original_cancel.cancel(CancelCause::Deadline);
            }
            let admission = CountAdmission::default();
            let other_healthy_handle = Cancel::new();
            let stop = native_stop(
                run_model_based_test(
                    ModelBasedTestInput::Package(&input),
                    &request,
                    &admission,
                    &other_healthy_handle,
                )
                .expect_err("the direct hit cannot replace its original allowance or cancellation"),
            );
            assert_eq!(admission.0.get(), 0);
            assert_eq!(other_healthy_handle.cause(), None);
            match stop {
                CheckedTraversalBudgetError::Cancelled { cause, paid, locus } if cancelled => {
                    assert_eq!(cause, CancelCause::Deadline);
                    assert_eq!(paid, paid_before);
                    assert_eq!(locus.form, "prepared-model-target");
                }
                CheckedTraversalBudgetError::Exhausted {
                    denied,
                    bound,
                    paid,
                    locus,
                } if !cancelled => {
                    assert_eq!(bound, prepared_work);
                    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
                    assert_eq!(denied.amount, 1);
                    assert_eq!(paid, paid_before);
                    assert_eq!(locus.form, "prepared-model-target");
                    let original = ledger.lock().unwrap();
                    assert_eq!(original.first_unpaid(), Some(denied));
                    assert_eq!(original.first_unpaid_locus(), Some(locus));
                }
                other => panic!("the direct hit keeps the actual original stop: {other:?}"),
            }
            assert_eq!(ledger.lock().unwrap().consumed(), paid_before);
        });
    }
}

#[trace("FR-752-AC-26")]
#[test]
fn identical_reference_binding_preserves_preparation_but_ledger_or_policy_rebind_refuses() {
    let mut world = temporal_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let request = request(&world, &initial, 10_000);
    with_input(&world, u64::MAX, &Cancel::new(), |input, ledger| {
        input
            .prepare_model_based_target(
                &request,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the target prepares on its original owner");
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
        with_input(&world, u64::MAX, &Cancel::new(), |input, ledger| {
            input
                .prepare_model_based_target(
                    &request,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("the original binding prepares");
            let original_paid = ledger.lock().unwrap().consumed();
            let replacement = if change_identity_policy {
                Arc::clone(&ledger)
            } else {
                Arc::new(Mutex::new(NativeJoinBudget::new(u64::MAX, u64::MAX)))
            };
            let replacement_paid = replacement.lock().unwrap().consumed();
            let policy = if change_identity_policy {
                IdentityLimits::default().with_input_bytes(1_048_576)
            } else {
                IdentityLimits::default()
            };
            let input = input.with_reference_budget(Arc::clone(&replacement), policy);
            let failure = input
                .prepare_model_based_target(
                    &request,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect_err("a different ledger or identity policy cannot inherit preparation");
            let ModelBasedTestError::RequestRefused(refusal) = failure else {
                panic!("rebinding is the specified package-binding refusal: {failure:?}");
            };
            assert_binding_refusal(*refusal);
            assert_unprepared(&input, &request);
            assert_eq!(ledger.lock().unwrap().consumed(), original_paid);
            assert_eq!(replacement.lock().unwrap().consumed(), replacement_paid);
        });
    }
}
