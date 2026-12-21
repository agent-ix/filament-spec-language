// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clockless admitted clauses keep an absent optional binding channel.

use super::{
    validate_settlement_clocks, CheckItem, CheckedSubject, OccurrenceKey, ReplayRefusal,
    SettlementClockSelection, SubjectBinding, SubjectPackage, World,
};
use filament_contract_model::{
    CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::{Cancel, CancelCause, Origin, Role};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_replay_spine::route::{route_bounds, route_ctx, test_limits};
use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm};
use fsl_foundation::Code;
use fsl_package::{emit, EmitRequest};
use fsl_package_base::{EmitLimits, V2ReadLimits};
use fsl_package_read::bare::{BarePackage, BareSupply};
use fsl_package_read::input_preparation::InputPreparationStop;
use fsl_package_read::internal::read::{reset_wire_graph_build_count, wire_graph_build_count};
use ix_trace_rs::trace;
use std::sync::{Arc, Mutex};

#[test]
#[trace("FR-1051-AC-43")]
fn an_infinite_native_reading_accepts_its_absent_optional_binding_table() {
    with_clockless_subject(false, |subject, claim, _, cancel| {
        let bounds = route_bounds(test_limits(), cancel);
        let ctx = route_ctx(&bounds, filament_eval::StorageLimits::default());
        for selected in [
            SettlementClockSelection::RetainedNative,
            SettlementClockSelection::Configured(Vec::new()),
        ] {
            validate_settlement_clocks(subject, CheckItem::Clause { claim }, &[], &selected, &ctx)
                .expect("an infinite clause requires no clock row in either explicit mode");
            assert_eq!(wire_graph_build_count(), 0);
        }
    });
}

#[test]
#[trace("FR-1051-AC-43", "FR-752-AC-26")]
fn package_clock_gate_retains_the_original_first_unpaid_charge() {
    with_clockless_subject(true, |subject, claim, budget, cancel| {
        let driver_locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "clock-preflight-test-prefix",
        };
        let (bound, previous) = {
            let mut original = budget.lock().unwrap();
            let remaining = original.work_limit() - original.consumed().work;
            original.resume();
            original
                .accounted_charge(NativeJoinChargeKind::Work, remaining.into(), driver_locus)
                .unwrap();
            (original.work_limit(), original.consumed())
        };
        let original = gate_stop(subject, claim, Code::StageLimitExceeded, cancel);
        let CheckedTraversalBudgetError::Exhausted {
            denied,
            bound: stop_bound,
            paid,
            locus,
        } = original
        else {
            panic!("expected native exhaustion, got {original:?}");
        };
        assert_eq!(stop_bound, bound);
        assert_eq!(paid, previous);
        assert_eq!(paid.work, bound);
        assert_eq!(denied.kind, NativeJoinChargeKind::Work);
        assert_eq!(denied.amount, 1);
        assert_eq!(locus.source, NativeJoinLocusSource::Package);
        assert_eq!(locus.form, "model-input-graph");
        {
            let budget = budget.lock().unwrap();
            assert_eq!(budget.first_unpaid(), Some(denied));
            assert_eq!(budget.first_unpaid_locus(), Some(locus));
            assert_eq!(budget.consumed(), paid);
        }
        cancel.cancel(CancelCause::Deadline);
        assert_eq!(
            gate_stop(subject, claim, Code::StageLimitExceeded, cancel),
            original
        );
    });
}

#[test]
#[trace("FR-1051-AC-43", "FR-752-AC-26")]
fn package_clock_gate_observes_the_original_cancellation() {
    with_clockless_subject(true, |subject, claim, budget, cancel| {
        let previous = budget.lock().unwrap().consumed();
        cancel.cancel(CancelCause::Deadline);
        let original = gate_stop(subject, claim, Code::Cancelled, cancel);
        let CheckedTraversalBudgetError::Cancelled { cause, paid, locus } = original else {
            panic!("expected native cancellation, got {original:?}");
        };
        assert_eq!(cause, CancelCause::Deadline);
        assert_eq!(paid, previous);
        assert_eq!(locus.source, NativeJoinLocusSource::Package);
        assert_eq!(locus.form, "model-input-graph");
        let budget = budget.lock().unwrap();
        assert_eq!(budget.first_unpaid(), None);
        assert_eq!(budget.consumed(), paid);
    });
}

fn gate_stop(
    subject: &CheckedSubject<'_>,
    claim: &OccurrenceKey,
    expected: Code,
    cancel: &Cancel,
) -> CheckedTraversalBudgetError {
    // A fresh context over the shared handle, so a cancel raised since the
    // previous gate is observed by this one.
    let bounds = route_bounds(test_limits(), cancel);
    let ctx = route_ctx(&bounds, filament_eval::StorageLimits::default());
    let refusal = validate_settlement_clocks(
        subject,
        CheckItem::Clause { claim },
        &[],
        &SettlementClockSelection::RetainedNative,
        &ctx,
    )
    .expect_err("the selected package clock gate must observe its original stop");
    assert_eq!(wire_graph_build_count(), 0);
    assert_eq!(refusal.code(), expected);
    let ReplayRefusal::NativeClausePreparation(original) = refusal else {
        panic!("the original package clause preparation must survive settlement: {refusal:?}");
    };
    let PendingPackageForm::Preparation(failure) = *original else {
        panic!("the original key preparation must survive settlement: {original:?}");
    };
    let Some(InputPreparationStop::Native(stop)) = failure.stop() else {
        panic!("the original native stop must survive settlement: {failure:?}");
    };
    stop
}

fn with_clockless_subject(
    native: bool,
    check: impl FnOnce(&CheckedSubject<'_>, &OccurrenceKey, &Arc<Mutex<NativeJoinBudget>>, &Cancel),
) {
    let world = World::new(
        "temporal Clockless using inf over (c: Impl::Counter) clock \"model-steps\" on origin {\n\
        always holds(c.value >= 0) }\n",
    );
    let emission = emit(world.package(), &EmitRequest::new(EmitLimits::fixture())).unwrap();
    let limits = V2ReadLimits::fixture();
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        world.package_provision(),
        limits,
    )
    .unwrap();
    assert!(
        admitted.temporal_bindings().is_none(),
        "the genuine writer omits the unused optional channel"
    );
    let mut budget = limits.native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let identities = fsl_package_read::identity_rows(&emission, &admitted, &mut budget).unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: None,
            },
            &mut budget,
        )
        .unwrap();
    let cancel = Cancel::new();
    let input = if native {
        PackageModelInput::of_with_native_budget(
            &bare,
            world.package_provision(),
            Default::default(),
            &mut budget,
        )
    } else {
        PackageModelInput::of(
            &bare,
            world.package_provision(),
            Default::default(),
            &mut budget,
        )
    }
    .unwrap();
    let budget = Arc::new(Mutex::new(budget));
    let identity = IdentityLimits {
        input_bytes: 1_000_000,
    };
    let input = if native {
        input.with_reference_budget(Arc::clone(&budget), identity)
    } else {
        input
    };
    let named = admitted
        .temporal_clause_names()
        .unwrap()
        .iter()
        .find(|row| row.name.as_ref() == "Clockless")
        .unwrap();
    let claim = OccurrenceKey::new(
        bare.node_key(&named.declaration).unwrap(),
        Origin::construct(
            Role::construct("claim".to_owned(), fixture_bounds(), fixture_storage()).unwrap(),
            named.occurrence,
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap(),
    );
    let simulation = world.concrete_request();
    let subject = CheckedSubject {
        package: SubjectPackage::Package(&input),
        binding: SubjectBinding {
            packages: simulation.packages,
            snapshots: simulation.snapshots,
            initial: simulation.initial,
            universe_selectors: Vec::new(),
            universes: simulation.universes,
        },
        limits: simulation.limits,
        proof_bounds: Vec::new(),
        reference_budget: native.then(|| (Arc::clone(&budget), identity)),
    };
    reset_wire_graph_build_count();
    check(&subject, &claim, &budget, &cancel);
}
