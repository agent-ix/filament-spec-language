// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, routes R-46 to R-48 (hybrid certificate, exact replay,
//! static replay): evidence forged for a hybrid claim is not accepted by the
//! core's own checks, and the claim never settles `proved` on it.

use fsl_replay::{
    DisagreementCause, HybridTraceDisagreement, InconclusiveCause, StaticCheck, StaticReplay,
    TerminalValue,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{settle_on, world};
use crate::hybrid_requests::{
    braking, claim, entry_answer, first_item, hybrid_fixture, interval, point_trace, refuted_entry,
};

/// R-46: `Braking` starts at `v = 20` and brakes at `a` in `[1, 2]`, so
/// `always holds(h.v < 15)` is false at the first state.
///
/// Hand derivation: the invariant box `Moving: v in [0, 20], a in [1, 2]`,
/// `Stopped: v in [0, 0], a in [1, 2]` is a genuine inductive enclosure of
/// the model (it contains the initial `v = 20`, the flow `v' = -a` cannot
/// leave `[0, 20]` inside the mode invariant, and the jump at `v = 0` lands in
/// `Stopped`), the one the neighbour claim `v < 30` is proved with. Offered
/// as the proof of `v < 15` it fails rule d at the `Moving` box: `v` ranges
/// over `[0, 20]`, which does not lie below 15, so the obligation is not
/// true over the box. The claim is then `inconclusive` with the cause
/// `certificate-rejected`, never `proved`.
#[trace("FR-1051-AC-16")]
#[test]
fn r46_an_enclosure_forged_for_a_false_bound_is_rejected_by_rule_d() {
    let unit = braking(&claim("TooSmall", "always holds(h.v < 15)"));
    let entry = json!({"request_index": 0, "result": "proved", "certification": "uncertified",
        "basis": {"type": "inductive-solver", "method": "inductive-enclosure"},
        "certificate": {"type": "inductive-enclosure", "boxes": {
            "Moving": {"v": interval("0", "20"), "a": interval("1", "2")},
            "Stopped": {"v": interval("0", "0"), "a": interval("1", "2")}}}});
    let (_, item) = first_item(
        "hybrid-1051-r46",
        &unit,
        json!([{"claim": "TooSmall", "backend": "hybrid-fixture"}]),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &entry)],
    );
    assert_eq!(item["record"]["result"], "inconclusive", "{item}");
    assert!(item["record"].get("certification").is_none(), "{item}");
    assert_eq!(
        item["record"]["cause"],
        json!({"kind": "certificate-rejected", "rule": "d", "at": "/certificate/boxes/Moving"}),
        "{item}"
    );
    assert_eq!(item["certificate"]["accepted"], false, "{item}");
    assert_eq!(item["certificate"]["rule"], "d", "{item}");
}

/// R-47: `SlowEnough` (`always [0, 10] holds(h.v < 30)`) is true: `v` starts
/// at 20 and only falls.
///
/// Hand derivation: the provider's trace is an honest run of the model
/// (`Moving` from `v = 20` at rate `-2`, the jump to `Stopped` at time 10 with
/// `v = 0`), which is the refutation of `Positive` (`v > 0`) but never
/// reaches `v >= 30`. Offered as the refutation of `SlowEnough`, exact replay
/// does not reproduce a violation, so each settlement is `inconclusive` with
/// `ReplayParity` and the disagreement `NotReproduced`, carrying the
/// provider's own counterexample. The claim is never `proved` on it.
#[trace("FR-1051-AC-16")]
#[test]
fn r47_an_honest_run_forged_as_a_refutation_is_not_reproduced() {
    let world = world();
    for record in settle_on(&world, 0, entry_answer(refuted_entry(point_trace("0")))) {
        let TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
            DisagreementCause::HybridTrace(HybridTraceDisagreement::NotReproduced {
                counterexample,
            }),
        )) = record.value()
        else {
            panic!("the forged refutation is not reproduced: {record:?}");
        };
        assert_eq!(counterexample.trace.jumps.len(), 1, "{record:?}");
    }
}

/// R-48: the same true claim `SlowEnough`.
///
/// Hand derivation: the provider answers `inconclusive` (`solver-inconclusive`)
/// carrying a trace that starts at `v = 25`. `Moving`'s invariant is
/// `v <= 20` and its only initial state is `v = 20`, so `start` meets no
/// initial entry: static check 1 (`Initial`) is definitely false at `/start`.
/// The core records `Inconsistent { at: /start, check: Initial }` and keeps
/// the result `inconclusive`; the forged trace is never taken for a
/// refutation and the claim never settles `proved`.
#[trace("FR-1051-AC-16")]
#[test]
fn r48_a_trace_starting_off_the_initial_state_is_statically_inconsistent() {
    let world = world();
    let mut trace: Value = point_trace("0");
    trace["start"]["enclosure"]["v"] = interval("25", "25");
    let unknown = json!({"result": "inconclusive",
        "cause": {"type": "solver-inconclusive", "trace": trace}});
    for record in settle_on(&world, 0, entry_answer(unknown)) {
        let TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive {
            replay: Some(replay),
            ..
        }) = record.value()
        else {
            panic!("the forged trace is recorded, not refuted: {record:?}");
        };
        let StaticReplay::Inconsistent { at, check } = &replay.static_outcome else {
            panic!("static replay finds the start inconsistent: {replay:?}");
        };
        assert_eq!(*check, StaticCheck::Initial, "{replay:?}");
        assert!(format!("{at:?}").contains("/start"), "{at:?}");
    }
}
