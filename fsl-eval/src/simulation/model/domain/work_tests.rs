// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original fixed-width helper bodies and their real caller-work seam.

use super::{arrangements_impl, combinations_impl};
use ix_trace_rs::trace;
use std::cell::Cell;

#[trace("FR-120-AC-26", "FR-120-AC-28", "FR-226-AC-13")]
#[test]
fn original_combinatorics_body_preserves_full_width_results_and_each_first_refusal() {
    for (base, count, repeat, expected) in [
        (5, 2, false, 10),
        (2, 3, true, 4),
        (u128::MAX, 0, false, 1),
        (u128::MAX, 2, false, u128::MAX),
        (120, 2, false, 7140),
    ] {
        let events = Cell::new(0usize);
        let actual = combinations_impl::combinations_with_work(base, count, repeat, &mut || {
            events.set(events.get() + 1);
            Ok::<_, usize>(())
        })
        .expect("original helper with all permits");
        assert_eq!(actual, expected);
        assert_eq!(actual, combinations_impl::combinations(base, count, repeat));
        let complete = events.get();
        assert!(complete > 0);
        for denied in 0..complete {
            let calls = Cell::new(0usize);
            let refused = Cell::new(false);
            let result =
                combinations_impl::combinations_with_work(base, count, repeat, &mut || {
                    assert!(!refused.get(), "no later native arithmetic action/callback");
                    let at = calls.get();
                    calls.set(at + 1);
                    if at == denied {
                        refused.set(true);
                        Err(denied)
                    } else {
                        Ok(())
                    }
                });
            assert_eq!(result, Err(denied));
            assert_eq!(calls.get(), denied + 1);
        }
    }
    for (base, length, expected) in [(5, 2, 20), (3, 4, 0), (u128::MAX, 2, u128::MAX)] {
        let events = Cell::new(0usize);
        let actual = arrangements_impl::arrangements_with_work(base, length, &mut || {
            events.set(events.get() + 1);
            Ok::<_, usize>(())
        })
        .expect("original arrangements with all permits");
        assert_eq!(actual, expected);
        assert_eq!(actual, arrangements_impl::arrangements(base, length));
        for denied in 0..events.get() {
            let calls = Cell::new(0usize);
            let result = arrangements_impl::arrangements_with_work(base, length, &mut || {
                let at = calls.get();
                calls.set(at + 1);
                if at == denied {
                    Err(denied)
                } else {
                    Ok(())
                }
            });
            assert_eq!(result, Err(denied));
            assert_eq!(calls.get(), denied + 1);
        }
    }
}
