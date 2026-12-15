// SPDX-License-Identifier: AGPL-3.0-or-later
//! A model cannot author a window aggregate. Exercise the actual selector
//! on completed readings without injecting outcomes into either producer.
use super::{select_reading, Reading, TemporalOutcome};
use fsl_eval::temporal::{TemporalPosition, WindowLimitReached};
use ix_trace_rs::trace;

#[trace("FR-941-AC-16")]
#[test]
fn a_completed_window_limit_yields_to_the_next_refutation() {
    let mut selected = None;
    let at = TemporalPosition::new(0);
    let reading = |value| Reading {
        evaluation: Ok(value),
        undefined: None,
    };
    let limit = TemporalOutcome::WindowLimitReached(WindowLimitReached {
        limit: 1,
        value: 2,
        setting: "monitor.max_window_values",
        position: TemporalPosition::new(1),
    });
    assert!(!select_reading(&mut selected, 0, reading(limit), vec![]));
    assert!(matches!(
        &selected,
        Some((
            0,
            Reading {
                evaluation: Ok(TemporalOutcome::WindowLimitReached(_)),
                ..
            },
            _
        ))
    ));
    assert!(select_reading(
        &mut selected,
        1,
        reading(TemporalOutcome::Violated { at }),
        vec![]
    ));
    assert!(
        matches!(selected,Some((1,Reading{evaluation:Ok(TemporalOutcome::Violated{at:found}),..},_)) if found==at)
    );
}
