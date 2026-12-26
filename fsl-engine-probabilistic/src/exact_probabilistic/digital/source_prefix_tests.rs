// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original caller admission at the existing source arithmetic owner.

use super::*;
use crate::exact_probabilistic::item::fixture::{shared, shared_with};
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

/// Lease every free byte of the item's builder storage, so that the next
/// reservation stops.
fn exhaust(item: &ItemExec<'_>) -> filament_exact::StorageLease {
    let storage = item.storage();
    storage
        .reserve(storage.bound() - storage.live())
        .expect("the free bytes reserve")
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
fn source_valuation_denies_original_storage_scalar_work_and_cancel_prefixes<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for case in 0..3 {
        let (request, claim, _) = scenario.fixture(case);
        let setup = shared(Cancel::new());
        let system = ModelSystem::new(request, &mut setup.ctx_mut()).expect("the system admits");
        let timed = TimedSystem::for_subject(&system, claim.subject(), &setup.ctx()).unwrap();
        let limits = scenario.exact_limits();
        let cancel = Cancel::new();
        let integer_bits = if case == 1 { 3 } else { 1 << 20 };
        let item = shared_with(cancel.clone(), u64::MAX, integer_bits);
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            item,
            Some(true),
            scenario.operations(),
        )
        .unwrap();
        if case == 2 {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        // PORT-JUDGEMENT: case 0 spent a 17-byte prefix against a 17-byte bound.
        // The storage is now the item's builder budget, so case 0 leases every
        // free byte and the first reservation of the valuation must stop.
        let exhausted = (case == 0).then(|| exhaust(item));
        let admission = scenario.operations().admission(item);
        builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
        builder.working_bytes = None;
        let refusal = builder
            .valuation(&[8])
            .expect_err("the original prefix refuses before producing a valuation");
        match (case, refusal) {
            (0, Halt::Refusal(ProductRefusal::Stopped(stopped)))
                if stop_cause(&stopped) == Some(StopCause::StorageLimit) => {}
            (1, Halt::Refusal(ProductRefusal::Stopped(_))) => {}
            (2, Halt::Refusal(ProductRefusal::Stopped(stopped)))
                if stop_cause(&stopped) == Some(StopCause::Deadline) => {}
            (_, _) => panic!("the original caller cause must survive as a stop"),
        }
        drop(builder);
        // PORT-JUDGEMENT: `assert_eq!(storage, 17)` asserted a cumulative counter
        // that leases no longer have; the typed first stop is asserted above.
        drop(exhausted);
    }
}

#[trace("FR-204-AC-45", "FR-877-AC-12")]
fn admitted_source_valuation_and_grid_conversion_keep_legacy_exact_values<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let item = shared(Cancel::new());
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let limits = scenario.exact_limits();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        item,
        Some(true),
        scenario.operations(),
    )
    .unwrap();
    builder.scale = 2;
    builder.caps = vec![100, 100, u64::MAX];
    let clocks = [0, 3, u64::MAX];
    let expected = builder
        .valuation(&clocks)
        .unwrap_or_else(|_| panic!("legacy valuation"));
    let legacy_grid = builder
        .digital(&expected)
        .unwrap_or_else(|_| panic!("legacy grid"));
    let retained_before = item.storage().live();
    let admission = scenario.operations().admission(item);
    builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
    builder.working_bytes = None;
    let actual = builder
        .valuation(&clocks)
        .unwrap_or_else(|_| panic!("admitted valuation"));
    assert_eq!(actual, expected);
    assert_eq!(
        builder
            .digital(&actual)
            .unwrap_or_else(|_| panic!("admitted grid")),
        legacy_grid
    );
    // PORT-JUDGEMENT: `storage > 23` read the cumulative prefix; the admitted
    // view and its valuation now lease from the item, so its live bytes grow.
    assert!(item.storage().live() > retained_before);
    drop(builder);
}

#[trace("FR-196-AC-28", "FR-204-AC-45")]
fn source_scheduled_identity_copy_denies_the_original_retained_prefix<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let item = shared(Cancel::new());
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let initial = timed
        .initial(&item.ctx())
        .expect("the fixture initial domain constructs");
    let actions = timed
        .actions(initial[0].discrete(), &mut item.ctx_mut())
        .expect("defined original actions")
        .expect("decided actions");
    let identity = &actions[0].identity;
    assert!(!identity.operation.is_empty());
    let limits = scenario.exact_limits();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        item,
        Some(true),
        scenario.operations(),
    )
    .unwrap();
    // PORT-JUDGEMENT: the old test spent a 19-byte prefix against a 19-byte
    // bound. The copy is now leased from the item's builder budget, so the
    // test leases every free byte before the copy.
    let exhausted = exhaust(item);
    let admission = scenario.operations().admission(item);
    builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
    builder.working_bytes = None;
    let result = builder.copy_schedule(identity);
    assert!(matches!(
        result,
        Err(Halt::Refusal(ProductRefusal::Stopped(stopped)))
            if stop_cause(&stopped) == Some(StopCause::StorageLimit)
    ));
    drop(builder);
    // PORT-JUDGEMENT: `assert_eq!(storage, 19)` asserted a cumulative counter
    // that leases no longer have; the typed stop is asserted above.
    drop(exhausted);
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
fn source_clock_comparison_admits_its_operand_sizes<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let setup = shared(Cancel::new());
    let system = ModelSystem::new(request, &mut setup.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &setup.ctx()).unwrap();
    let initial = timed
        .initial(&setup.ctx())
        .expect("the fixture initial domain constructs");
    let constraints = timed
        .invariants(initial[0].discrete(), &mut setup.ctx_mut())
        .expect("actual invariant bounds");
    assert!(!constraints.is_empty());
    let seven = setup
        .integer(7)
        .expect("seven fits the setup bounds")
        .checked_copy(setup.bounds(), setup.storage())
        .expect("seven copies under the setup bounds");
    let clocks = ClockValuation::new(vec![seven], setup.bounds(), setup.storage())
        .expect("one clock fits the setup bounds");
    assert!(!constraints.iter().all(|bound| bound
        .holds(&clocks, setup.bounds(), setup.storage())
        .expect("the setup bounds hold every operand")));
    let limits = scenario.exact_limits();
    let item = shared_with(Cancel::new(), u64::MAX, 3);
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        item,
        Some(true),
        scenario.operations(),
    )
    .unwrap();
    let admission = scenario.operations().admission(item);
    builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
    builder.working_bytes = None;
    // The kernel admits a comparison by its operand sizes: seven and each
    // bound fit three bits, so the guard is decided false.
    assert!(matches!(
        builder.constraints_hold(&constraints, &clocks),
        Ok(false)
    ));
    // Eight needs four bits, so the same comparison stops rather than return
    // the false guard.
    let eight = setup
        .integer(8)
        .expect("eight fits the setup bounds")
        .checked_copy(setup.bounds(), setup.storage())
        .expect("eight copies under the setup bounds");
    let oversized = ClockValuation::new(vec![eight], setup.bounds(), setup.storage())
        .expect("one clock fits the setup bounds");
    let result = builder.constraints_hold(&constraints, &oversized);
    assert!(
        matches!(result, Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Record(record))))
            if record.cause == fsl_foundation::stop_record::StopCause::ValueLimit),
        "a value limit is a stopped check, never the false guard"
    );
}

#[trace("FR-204-AC-45")]
fn source_capacity_growth_uses_original_prefix_before_changing_the_buffer<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for case in 0..2 {
        let cancel = Cancel::new();
        let item = shared(cancel.clone());
        // PORT-JUDGEMENT: case 0 spent a 17-byte prefix against a 17-byte bound.
        // The storage is now the item's builder budget, so case 0 leases every
        // free byte and the first growth request must stop.
        let exhausted = (case == 0).then(|| exhaust(item));
        if case == 1 {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        let admission = Rc::new(RefCell::new(scenario.operations().admission(item)));
        let mut values: Vec<u64> = Vec::new();
        let refusal = reserve_source_capacity(Some(&admission), &mut values, 1)
            .expect_err("original consumed storage or cancel refuses the actual growth request");
        assert!(values.is_empty());
        assert_eq!(
            values.capacity(),
            0,
            "denial precedes even the first requested allocation"
        );
        match (case, refusal) {
            (0, Halt::Refusal(ProductRefusal::Stopped(stopped)))
                if stop_cause(&stopped) == Some(StopCause::StorageLimit) => {}
            (1, Halt::Refusal(ProductRefusal::Stopped(stopped)))
                if stop_cause(&stopped) == Some(StopCause::Deadline) => {}
            _ => panic!("the original caller cause survives the capacity owner"),
        }
        drop(admission);
        // PORT-JUDGEMENT: `assert_eq!(storage, 17, "no copied or re-funded storage
        // prefix")` asserted a cumulative counter that leases no longer have; the
        // view that stopped holds only the leased free bytes of this test.
        drop(exhausted);
    }
}

#[trace("FR-204-AC-45")]
fn source_capacity_growth_remains_geometric_and_preserves_legacy_none<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let item = shared(Cancel::new());
    let retained_before = item.storage().live();
    let admission = Rc::new(RefCell::new(scenario.operations().admission(item)));
    let mut values = Vec::new();
    for value in 0_u64..64 {
        reserve_source_capacity(Some(&admission), &mut values, 1).unwrap_or_else(|_| {
            panic!("geometric requested layouts fit the original cumulative bound")
        });
        values.push(value);
    }
    assert_eq!(values, (0_u64..64).collect::<Vec<_>>());
    // PORT-JUDGEMENT: the cumulative prefix `storage > 11 && storage <= 4096` is
    // gone; the view holds its requested layouts as leases on the item until it
    // drops, so the same bound reads as the bytes the view leased.
    let leased = item.storage().live() - retained_before;
    assert!(leased > 0 && leased <= 4096);
    drop(admission);
    let mut legacy: Vec<u64> = Vec::new();
    assert!(reserve_source_capacity(
        None::<&Rc<RefCell<<S::Operations as ProbabilityOperations>::Admission<'_>>>>,
        &mut legacy,
        64
    )
    .is_ok());
    assert_eq!(
        legacy.capacity(),
        0,
        "the legacy push still owns its original allocation path"
    );
}

#[trace("FR-204-AC-45")]
fn source_intern_denies_node_capacity_before_mutating_the_index_or_queue<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let item = shared(Cancel::new());
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let limits = scenario.exact_limits();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        item,
        Some(true),
        scenario.operations(),
    )
    .unwrap();
    let initial = builder
        .timed
        .initial(&builder.item.ctx())
        .expect("the fixture initial domain constructs")
        .remove(0);
    let (model, clocks) = initial.into_parts();
    let state = DState {
        model,
        activation: None,
        clocks: builder
            .digital(&clocks)
            .unwrap_or_else(|_| panic!("the source clocks are representable")),
        corner: None,
        deadline: Some(0),
        tail: Tail::Running,
        tied: Vec::new(),
        residual: None,
        window: None,
    };
    let key = builder
        .key_of(&state, 0, None, None)
        .unwrap_or_else(|_| panic!("the source state has a canonical key"));
    let target = Target {
        key,
        state,
        truths: Vec::new(),
        resolution: None,
        trace_step: None,
    };
    // PORT-JUDGEMENT: the old test spent a 23-byte prefix against a 23-byte
    // bound. The storage is now the item's builder budget, so the test leases
    // every free byte before the intern.
    let exhausted = exhaust(item);
    builder.caller_admission = Some(Rc::new(RefCell::new(scenario.operations().admission(item))));
    builder.working_bytes = None;
    assert!(matches!(
        builder.intern(target, None, None, 0),
        Err(Halt::Refusal(ProductRefusal::Stopped(stopped)))
            if stop_cause(&stopped) == Some(StopCause::StorageLimit)
    ));
    assert!(builder.nodes.is_empty() && builder.index.is_empty() && builder.queue.is_empty());
    assert_eq!(
        builder.nodes.capacity(),
        0,
        "real intern refuses before its first node allocation"
    );
    drop(builder);
    // PORT-JUDGEMENT: `assert_eq!(storage, 23)` asserted a cumulative counter
    // that leases no longer have; the typed stop is asserted above.
    drop(exhausted);
}

#[trace("FR-877-AC-10")]
fn builder_visits_stop_at_the_item_bound_exact_fit_and_one_over<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let item = shared_with(Cancel::new(), 3, 1 << 20);
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let limits = scenario.exact_limits();
    let builder = configured(
        &system,
        timed,
        claim,
        &limits,
        item,
        Some(true),
        scenario.operations(),
    )
    .unwrap();
    for _ in 0..3 {
        assert!(builder.poll().is_ok(), "a visit within the bound is taken");
    }
    match builder.poll() {
        Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Record(record)))) => {
            assert_eq!(
                record.cause,
                fsl_foundation::stop_record::StopCause::SearchLimit
            );
            assert_eq!(
                record.setting,
                Some(super::super::item::MAX_STATE_EDGE_VISITS)
            );
            assert_eq!(record.bound, Some(3));
        }
        _ => panic!("the visit over the bound is a stopped item"),
    }
}

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "source_valuation_denies_original_storage_scalar_work_and_cancel_prefixes" => {
            source_valuation_denies_original_storage_scalar_work_and_cancel_prefixes(scenario);
        }
        "admitted_source_valuation_and_grid_conversion_keep_legacy_exact_values" => {
            admitted_source_valuation_and_grid_conversion_keep_legacy_exact_values(scenario);
        }
        "source_scheduled_identity_copy_denies_the_original_retained_prefix" => {
            source_scheduled_identity_copy_denies_the_original_retained_prefix(scenario);
        }
        "source_clock_comparison_admits_its_operand_sizes" => {
            source_clock_comparison_admits_its_operand_sizes(scenario);
        }
        "source_capacity_growth_uses_original_prefix_before_changing_the_buffer" => {
            source_capacity_growth_uses_original_prefix_before_changing_the_buffer(scenario);
        }
        "source_capacity_growth_remains_geometric_and_preserves_legacy_none" => {
            source_capacity_growth_remains_geometric_and_preserves_legacy_none(scenario);
        }
        "source_intern_denies_node_capacity_before_mutating_the_index_or_queue" => {
            source_intern_denies_node_capacity_before_mutating_the_index_or_queue(scenario);
        }
        "builder_visits_stop_at_the_item_bound_exact_fit_and_one_over" => {
            builder_visits_stop_at_the_item_bound_exact_fit_and_one_over(scenario);
        }
        _ => return false,
    }
    true
}
