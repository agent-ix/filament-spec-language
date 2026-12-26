// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clockless admitted clauses keep an absent optional binding channel.

use super::{
    validate_settlement_clocks, CheckItem, CheckedSubject, OccurrenceKey, ReplayRefusal,
    SettlementClockSelection, SubjectBinding, SubjectPackage, World,
};
use filament_exact::{CancelCause, Origin, Role, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm, ReferenceExecution};
use fsl_foundation::Code;
use fsl_package::{emit, EmitRequest};
use fsl_package_base::{EmitLimits, V2ReadLimits};
use fsl_package_read::bare::{BarePackage, BareSupply};
use fsl_package_read::internal::read::{reset_wire_graph_build_count, wire_graph_build_count};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureContext};
use fsl_replay_spine::route::route_ctx;
use ix_trace_rs::trace;
use std::sync::Arc;

#[test]
#[trace("FR-1051-AC-43")]
fn an_infinite_native_reading_accepts_its_absent_optional_binding_table() {
    with_clockless_subject(false, |subject, claim, ctx| {
        for selected in [
            SettlementClockSelection::RetainedNative,
            SettlementClockSelection::Configured(Vec::new()),
        ] {
            validate_settlement_clocks(subject, CheckItem::Clause { claim }, &[], &selected, ctx)
                .expect("an infinite clause requires no clock row in either explicit mode");
            assert_eq!(wire_graph_build_count(), 0);
        }
    });
}

#[test]
#[trace("FR-1051-AC-43", "FR-752-AC-26")]
fn package_clock_gate_observes_the_original_cancellation() {
    with_clockless_subject(true, |subject, claim, ctx| {
        let previous = ctx.builder().live();
        ctx.bounds().cancel().cancel(CancelCause::Deadline);
        let original = gate_stop(subject, claim, Code::Cancelled, ctx);
        assert_eq!(
            original,
            Stop::Cancelled {
                cause: CancelCause::Deadline
            }
        );
        assert_eq!(ctx.builder().live(), previous);
    });
}

fn gate_stop(
    subject: &CheckedSubject<'_>,
    claim: &OccurrenceKey,
    expected: Code,
    ctx: &EvalContext<'_>,
) -> Stop {
    let refusal = validate_settlement_clocks(
        subject,
        CheckItem::Clause { claim },
        &[],
        &SettlementClockSelection::RetainedNative,
        ctx,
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
    failure
        .stop()
        .expect("the original stop must survive settlement")
        .clone()
}

fn with_clockless_subject(
    native: bool,
    check: impl FnOnce(&CheckedSubject<'_>, &OccurrenceKey, &EvalContext<'_>),
) {
    let world = World::new(
        "temporal Clockless using inf over (c: Impl::Counter) clock \"model-steps\" on origin {\n\
        always holds(c.value >= 0) }\n",
    );
    let emission = emit(
        world.package(),
        &EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .unwrap();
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
    let fixture = FixtureContext::new();
    let ctx = route_ctx(fixture.bounds(), filament_eval::StorageLimits::default());
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let identities =
        fsl_package_read::identity_rows(&emission, &admitted, bounds, storage).unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: None,
            },
            bounds,
            storage,
        )
        .unwrap();
    let input = PackageModelInput::of_bounded(
        &bare,
        world.package_provision(),
        Default::default(),
        bounds,
        storage,
    )
    .unwrap();
    let budget = Arc::new(ReferenceExecution::new(bounds, storage));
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
        bare.node_key(&named.declaration, bounds, storage)
            .expect("bounded key read")
            .expect("the clock clause is present"),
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
        expansions: Default::default(),
        reference_budget: native.then(|| (Arc::clone(&budget), identity)),
    };
    reset_wire_graph_build_count();
    check(&subject, &claim, &ctx);
}
