// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204-AC-38: a time-window measure path is concrete evidence only when
//! its stated delays reach the product keys that price it.

use fsl_replay::ProbabilisticCounterexample;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use super::{is_refuted, ratio, settle, settle_witness_tampered, PROFILES};
use crate::timed_world::{self, World};

fn window_measure() -> World {
    let body = format!(
        "{}\
         pre First using v on M::Call::first {{ self.phase = 0 }}\n\
         post FirstDone using v on M::Call::first {{ self.phase = 1 }}\n\
         delay M::Call::first ~ discrete {{ 1 ms: 1 }};\n\
         pre Third using v on M::Call::third {{ self.phase = 1 }}\n\
         post ThirdDone using v on M::Call::third {{ self.phase = 2 }}\n\
         delay M::Call::third ~ discrete {{ 1 ms: 1 }};\n\
         workload All on M {{ weight Call::first = 1; weight Call::third = 1; }}\n\
         probabilistic Claim using ev on M over (c: M::Call) under All on origin \
         {{ probability <= 0.5 [ steps from holds(c.phase = 0) until \
         holds(c.phase = 2) within 4 ms <= 2 ] }}\n",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("first", &["phase"]), ("third", &["phase"])]),
        PROFILES,
        &body,
    )
}

fn lengthen_positive_delays(witness: &mut ProbabilisticCounterexample) {
    for path in &mut witness.paths {
        for step in &mut path.steps {
            if step.elapsed != ratio(0, 1) {
                step.elapsed = fixture_add(&step.elapsed, &ratio(1, 1));
            }
        }
    }
}

/// The valid path keeps the existing time-window replay behavior.
#[trace("FR-204-AC-38")]
#[test]
fn honest_time_window_measure_path_replays() {
    let record = settle(&window_measure(), "Claim");
    assert!(is_refuted(&record), "{record:#?}");
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation retains its reproduced witness");
    assert!(!witness.evidence().paths.is_empty());
}

/// The same key sequence is priceable, but the stated delays no longer reach
/// its post-keys. It must not be returned as reproduced evidence.
#[trace("FR-204-AC-38")]
#[test]
fn time_window_measure_path_with_unrealised_delays_is_not_reproduced() {
    let record = settle_witness_tampered(&window_measure(), "Claim", lengthen_positive_delays);
    assert!(!is_refuted(&record), "{record:#?}");
    assert!(
        record.probabilistic_counterexample.is_none(),
        "unrealised path evidence must not be retained"
    );
}
