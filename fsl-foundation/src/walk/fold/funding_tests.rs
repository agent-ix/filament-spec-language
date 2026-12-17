// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native shared-walk/Fold component controls; no private Task work claim.

extern crate std;

use super::{fold, fold_with_funding, Entered, Fold, Kids};
use alloc::vec::Vec;
use core::cell::{Cell, RefCell};
use filament_exact::{ValueFundingError, ValueFundingRequest};
use ix_trace_rs::trace;

struct NativeTree {
    entered: Vec<u8>,
    exited: Vec<u8>,
    stop_at: Option<u8>,
}
impl NativeTree {
    fn new() -> Self {
        Self {
            entered: Vec::new(),
            exited: Vec::new(),
            stop_at: None,
        }
    }
}
impl Fold for NativeTree {
    type Node = u8;
    type Frame = u8;
    type Out = u64;
    type Err = u8;
    fn enter(&mut self, node: u8, kids: &mut Kids<'_, '_, u8>) -> Result<Entered<u8, u64>, u8> {
        self.entered.push(node);
        if self.stop_at == Some(node) {
            return Err(node);
        }
        if node == 0 {
            kids.try_push(1).map_err(|_| 99)?;
            kids.try_push(2).map_err(|_| 99)?;
            kids.try_push(3).map_err(|_| 99)?;
            Ok(Entered::Open(node))
        } else {
            Ok(Entered::Done(u64::from(node)))
        }
    }
    fn exit(&mut self, node: u8, kids: &mut [u64]) -> Result<u64, u8> {
        self.exited.push(node);
        Ok(kids.iter().sum())
    }
}

#[trace("FR-226-AC-9", "FR-226-AC-13")]
#[test]
fn funded_native_fold_preserves_actual_child_order_and_result() {
    let mut original = NativeTree::new();
    assert_eq!(fold(&mut original, 0), Ok(6));
    let mut actual = NativeTree::new();
    let events = RefCell::new(Vec::new());
    let result = fold_with_funding(
        &mut actual,
        0,
        &|event| {
            events.borrow_mut().push(event);
            Ok::<_, u8>(())
        },
        &|| 91,
    );
    assert!(matches!(result, Ok(Ok(6))));
    assert_eq!(actual.entered, original.entered);
    assert_eq!(actual.entered, [0, 1, 2, 3]);
    assert_eq!(actual.exited, original.exited);
    assert!(events
        .borrow()
        .iter()
        .any(|event| matches!(event, ValueFundingRequest::Reserve { bytes } if *bytes != 0)));
    assert!(events.borrow().iter().any(|event| matches!(event, ValueFundingRequest::InitializePayload { retention: filament_exact::ValueRetention::Kept, initialized_bytes } if *initialized_bytes != 0)));
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn every_native_fold_event_denial_preserves_original_error_and_stops_callbacks() {
    let events = Cell::new(0usize);
    let mut complete = NativeTree::new();
    let result = fold_with_funding(
        &mut complete,
        0,
        &|_| {
            events.set(events.get() + 1);
            Ok::<_, usize>(())
        },
        &|| usize::MAX,
    );
    assert!(matches!(result, Ok(Ok(6))));
    let total = events.get();
    for denied in 0..total {
        let events = Cell::new(0usize);
        let refused = Cell::new(false);
        let mut actual = NativeTree::new();
        let result = fold_with_funding(
            &mut actual,
            0,
            &|_| {
                assert!(
                    !refused.get(),
                    "no later callback after the original refusal"
                );
                let event = events.get();
                events.set(event + 1);
                if event == denied {
                    refused.set(true);
                    Err(denied)
                } else {
                    Ok(())
                }
            },
            &|| usize::MAX,
        );
        assert!(matches!(result, Err(ValueFundingError::Policy(original)) if original == denied));
        assert_eq!(events.get(), denied + 1);
        assert!(complete.entered.starts_with(&actual.entered));
        assert!(complete.exited.starts_with(&actual.exited));
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_fold_site_error_precedes_later_result_initialization() {
    let mut actual = NativeTree::new();
    actual.stop_at = Some(2);
    let events = Cell::new(0usize);
    let result = fold_with_funding(
        &mut actual,
        0,
        &|_| {
            events.set(events.get() + 1);
            Ok::<_, u8>(())
        },
        &|| 91,
    );
    assert!(matches!(result, Ok(Err(2))));
    assert_eq!(actual.entered, [0, 1, 2]);
    assert!(actual.exited.is_empty());
    let prefix = events.get();
    let mut repeated = NativeTree::new();
    repeated.stop_at = Some(2);
    let calls = Cell::new(0usize);
    let result = fold_with_funding(
        &mut repeated,
        0,
        &|_| {
            let index = calls.get();
            calls.set(index + 1);
            if index >= prefix {
                Err(17)
            } else {
                Ok(())
            }
        },
        &|| 91,
    );
    assert!(matches!(result, Ok(Err(2))));
    assert_eq!(calls.get(), prefix);
    assert_eq!(repeated.entered, actual.entered);
}
