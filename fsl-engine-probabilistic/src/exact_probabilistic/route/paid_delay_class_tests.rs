// SPDX-License-Identifier: AGPL-3.0-or-later
//! The existing declaration classifier on its original item and storage.

use super::*;
use crate::exact_probabilistic::item::fixture::{item as fixture_item, LIMITS};
use crate::exact_probabilistic::item::ItemExec;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::ProductStop;
use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, CancelCause};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

/// A leaked item whose builder storage holds `builder_bytes`.
fn limited_item(cancel: Cancel, builder_bytes: u64) -> &'static mut ItemExec<'static> {
    let bounds: &'static Bounds = Box::leak(Box::new(Bounds::new(LIMITS, cancel)));
    Box::leak(Box::new(ItemExec::new(
        EvalContext::route_root(
            bounds,
            StorageLimits {
                pending_bytes: 1 << 30,
                builder_bytes,
            },
            StorageSettings {
                builder: "exact_prob.storage_bytes",
                pending: "exact_prob.storage_bytes",
            },
        ),
        u64::MAX,
    )))
}

#[trace("FR-204-AC-45")]
fn paid_delay_class_preserves_the_existing_owner<'model, S: Scenario<'model>>(scenario: &mut S) {
    for (index, expected) in [
        (0, DelayClass::Free),
        (1, DelayClass::Mixed),
        (2, DelayClass::Given),
    ] {
        let (request, claim, _) = scenario.fixture(index);
        let mut item = fixture_item();
        let system = ModelSystem::new(request, item.ctx_mut()).expect("the system admits");
        assert_eq!(delay_class(&system, claim), Some(expected));
        let mut admission = scenario.operations().admission(&mut item);
        assert_eq!(
            delay_class_with_admission(&system, claim, &mut admission).unwrap(),
            Some(expected)
        );
    }
}

#[trace("FR-204-AC-45", "FR-203-AC-41")]
fn paid_delay_class_cannot_reset_spent_work_storage_or_cancellation<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    for case in 0..3 {
        let (request, claim, _) = scenario.fixture(case);
        let cancel = Cancel::new();
        match case {
            0 => cancel.cancel(CancelCause::Requested),
            2 => cancel.cancel(CancelCause::Deadline),
            _ => {}
        }
        // PORT-JUDGEMENT: the old test spent 19 bytes of a 19-byte prefix
        // before the first reservation. The storage is now the item's own
        // builder budget, so case 1 gives the item 19 bytes and the first
        // node reservation of the classifier cannot fit.
        let builder_bytes = if case == 1 { 19 } else { 1 << 20 };
        let item = limited_item(cancel, builder_bytes);
        let mut setup = fixture_item();
        let system = ModelSystem::new(request, setup.ctx_mut())
            .expect("the system admits");
        let mut admission = scenario.operations().admission(item);
        let result = delay_class_with_admission(&system, claim, &mut admission);
        match (case, result) {
            (0, Err(super::super::ProductRefusal::Stopped(ProductStop::Record(record))))
                if record.cause == StopCause::Cancelled => {}
            (1, Err(super::super::ProductRefusal::Stopped(ProductStop::Record(record))))
                if record.cause == StopCause::StorageLimit && record.bound == Some(19) => {}
            (2, Err(super::super::ProductRefusal::Stopped(ProductStop::Record(record))))
                if record.cause == StopCause::Deadline => {}
            _ => panic!("the declaration classifier must retain the original interrupted phase"),
        }
        drop(admission);
        // PORT-JUDGEMENT: the cumulative prefix `storage == 19` is gone; the
        // equivalent is that the stopped view holds no lease once dropped.
        assert_eq!(item.storage().live(), 0);
    }
}

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "paid_delay_class_preserves_the_existing_owner" => {
            paid_delay_class_preserves_the_existing_owner(scenario);
        }
        "paid_delay_class_cannot_reset_spent_work_storage_or_cancellation" => {
            paid_delay_class_cannot_reset_spent_work_storage_or_cancellation(scenario);
        }
        _ => return false,
    }
    true
}
