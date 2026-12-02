// SPDX-License-Identifier: AGPL-3.0-or-later
//! Mixed class kernels, complete given support and source-only progress.

use super::super::{
    is_refuted, objective_mismatch, relabelled, settle_limited, settle_witness_tampered,
};
use super::{model, parity, proof, quantile, ratio, refutation, skew_with_prefix};
use crate::timed_world::{self, World};
use ix_trace_rs::trace;

fn race(claims: &str) -> World {
    model(
        &timed_world::document(
            &["x"],
            &[
                ("start", &["phase", "inflight", "x"]),
                ("a", &["phase", "late"]),
                ("b", &["phase", "late"]),
            ],
        ),
        "pre Start using v on M::Call::start { self.phase = 0 }\n\
         post Started using v on M::Call::start { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         delay M::Call::start ~ discrete { 0 ms: 1 };\n\
         pre A using v on M::Call::a { self.phase = 1 }\n\
         post AFinished using v on M::Call::a { self.phase = 2 and self.late = true }\n\
         delay M::Call::a ~ discrete { 1 ms: 1, 3 ms: 1 };\n\
         pre B using v on M::Call::b { self.phase = 1 and self.x >= 1 ms }\n\
         post BFinished using v on M::Call::b { self.phase = 2 and self.late = true }\n\
         time invariant Racing when { self.phase = 1 } { self.x <= 3 ms }\n\
         workload All on M { weight Call::start = 1; weight Call::a = 1; weight Call::b = 1; }\n",
        claims,
    )
}

#[trace("FR-877-AC-20")]
#[test]
fn mixed_elapsed_quantile_uses_the_complete_conditioned_race_kernel() {
    let world = race(
        &(quantile("Lower", "0.5", "<= 1 ms")
            + &quantile("Upper", "0.5", ">= 1 ms")
            + &quantile("Refuted", "0.75", "<= 1 ms")),
    );
    proof(&world, "Lower", ratio(0, 1), "lower");
    proof(&world, "Upper", ratio(-1, 2), "upper");
    let witness = refutation(&world, "Refuted", ratio(1, 2));
    assert!(!witness.scheduler.is_empty());
}

#[trace("FR-877-AC-19", "FR-877-AC-20", "FR-877-AC-22")]
#[test]
fn mixed_elapsed_workload_retains_residual_transform_optimization() {
    let claims = (quantile("Lower", "0.5", "<= 1 ms") + &quantile("Upper", "0.5", ">= 1 ms"))
        .replace("under every scheduler", "under All");
    let world = race(&claims);
    for (name, value, kind, expected, other) in [
        (
            "Lower",
            ratio(0, 1),
            "lower",
            "workload-minimum",
            "workload-maximum",
        ),
        (
            "Upper",
            ratio(-1, 2),
            "upper",
            "workload-maximum",
            "workload-minimum",
        ),
    ] {
        let doc = proof(&world, name, value, kind);
        assert_eq!(doc["objective"]["optimization"], expected);
        for spelling in ["workload", other] {
            assert!(objective_mismatch(
                &world,
                name,
                &relabelled(&doc, spelling)
            ));
        }
    }
}

#[trace("FR-877-AC-9", "FR-877-AC-22")]
#[test]
fn omitting_one_given_branch_cannot_refute_a_mixed_elapsed_quantile() {
    let world = race(&quantile("Refuted", "0.75", "<= 1 ms"));
    let mut witness = refutation(&world, "Refuted", ratio(1, 2));
    assert_eq!(witness.paths.len(), 2, "the complete two-draw policy tree");
    witness.paths.pop();
    parity(&settle_witness_tampered(&world, "Refuted", |offered| {
        *offered = witness.clone();
    }));
}

#[trace("FR-877-AC-9", "FR-877-AC-22")]
#[test]
fn a_compact_mixed_elapsed_refutation_keeps_whole_public_actions() {
    let world = race(&quantile("Refuted", "0.75", "<= 1 ms"));
    let record = settle_limited(&world, "Refuted", |limits| limits.max_witness_paths = 0);
    assert!(is_refuted(&record), "{record:#?}");
    let reproduced = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the compact policy replays independently");
    assert_eq!(*reproduced.mass().expect("replayed mass"), ratio(1, 2));
    let witness = reproduced.evidence();
    assert!(witness.paths.is_empty());
    assert!(witness.subsystem.is_some());
    assert!(!witness.scheduler.is_empty());
}

#[trace("FR-877-AC-21")]
#[test]
fn a_given_prefix_preserves_the_dense_elapsed_skew_suffix() {
    let claims = quantile("Lower", "0.4", "<= 1.5 ms")
        + &quantile("Upper", "0.6", ">= 1.5 ms")
        + &quantile("LowerRefuted", "0.4", "<= 1 ms")
        + &quantile("UpperRefuted", "0.4", ">= 1.5 ms");
    let world = skew_with_prefix(&claims, true);
    proof(&world, "Lower", ratio(1, 10), "lower");
    proof(&world, "Upper", ratio(-1, 10), "upper");
    refutation(&world, "LowerRefuted", ratio(1, 1));
    refutation(&world, "UpperRefuted", ratio(1, 2));
}

#[trace("FR-877-AC-16", "FR-877-AC-21")]
#[test]
fn a_mixed_race_crossing_the_private_tick_keeps_inactive_divergence() {
    let claims = quantile("Upper", "0.5", ">= 1.5 ms");
    let world = model(
        &timed_world::document(
            &["x"],
            &[
                ("pulse", &["x"]),
                ("go", &["phase", "inflight", "x"]),
                ("done", &["phase", "late"]),
            ],
        ),
        "pre Pulse using v on M::Call::pulse { self.phase = 0 and self.x >= 1.5 ms }\n\
         post Pulsed using v on M::Call::pulse { self.x = 0 ms }\n\
         delay M::Call::pulse ~ discrete { 1.5 ms: 1 };\n\
         pre Go using v on M::Call::go { self.phase = 0 and self.x >= 1 ms }\n\
         post Went using v on M::Call::go { self.phase = 1 and self.inflight = true and self.x = 0 ms }\n\
         pre Done using v on M::Call::done { self.phase = 1 }\n\
         post Finished using v on M::Call::done { self.phase = 2 and self.late = true }\n\
         delay M::Call::done ~ discrete { 2 ms: 1 };\n\
         time invariant Before when { self.phase = 0 } { self.x <= 2 ms }\n\
         time invariant During when { self.phase = 1 } { self.x <= 2 ms }\n",
        &claims,
    );
    proof(&world, "Upper", ratio(0, 1), "upper");
}
