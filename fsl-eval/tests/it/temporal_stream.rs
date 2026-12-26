// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-820 "Equality": the streaming evaluator, advanced one position at a
//! time, gives after every position the outcome the batch evaluator gives
//! over the trace of the positions read so far, for each scan family and its
//! dual, under the closed (event-position) and prefix (infinite-trace)
//! readings, `on origin` and `on each`.

use fsl_eval::temporal::{
    evaluate, ClauseStream, StreamStop, TemporalOutcome, TemporalOutcomeView, TemporalPosition,
    TemporalRefusal, TemporalTrace,
};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::runtime_value_path::semantic_incomplete_equal;
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

use crate::temporal_trace::{counters, fixture, Fixture, Forced, Letters, EVENT, INFINITE};

fn assert_stream_matches_batch(
    actual: Result<TemporalOutcomeView, TemporalRefusal>,
    expected: Result<TemporalOutcome, TemporalRefusal>,
) {
    match (actual, expected) {
        (Ok(TemporalOutcomeView::Owned(actual)), Ok(expected)) => {
            crate::temporal_laws::assert_temporal_outcome(&actual, &expected);
        }
        (
            Ok(TemporalOutcomeView::FamilyIncomplete(actual)),
            Ok(TemporalOutcome::FamilyIncomplete(expected)),
        ) => {
            let mut owner = OutputAdmission::new(OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            });
            assert!(semantic_incomplete_equal(
                &actual,
                &expected,
                crate::shared_bounds(),
                &crate::support::route::builder(1 << 24),
                &mut owner
            )
            .expect("finite retained-cause comparison funding"));
        }
        (
            Err(TemporalRefusal::ConditionRefused { at: actual }),
            Err(TemporalRefusal::ConditionRefused { at: expected }),
        ) => assert_eq!(actual, expected),
        _ => panic!("stream and batch outcomes differ"),
    }
}

/// Every `c.level` sequence over 0, 1, 2 of `len` positions.
fn sequences(len: u32) -> Vec<Vec<i64>> {
    let total = 3_usize.pow(len);
    (0..total)
        .map(|mut code| {
            (0..len)
                .map(|_| {
                    let level = i64::try_from(code % 3).expect("a small level");
                    code /= 3;
                    level
                })
                .collect()
        })
        .collect()
}

/// The batch outcome of `fixture` over `levels`.
fn batch(
    fixture: &Fixture,
    levels: &[i64],
    forced: &[(u64, &'static str, Forced)],
) -> Result<TemporalOutcome, TemporalRefusal> {
    let mut letters = Letters::new(fixture, counters(levels));
    letters.forced = forced.to_vec();
    let mut meter = crate::ctx();
    let len = u64::try_from(levels.len()).expect("a short trace");
    evaluate(
        &fixture.clause,
        TemporalTrace::Finite { len },
        &mut letters,
        &mut meter,
    )
}

/// Advance a stream of `fixture` over `levels`, asserting after each
/// position that its outcome is the batch outcome over that prefix, and
/// return the most residuals it held after any position.
fn agree(fixture: &Fixture, levels: &[i64], forced: &[(u64, &'static str, Forced)]) -> u64 {
    let mut meter = crate::ctx();
    let mut stream = ClauseStream::open(&fixture.clause, &mut meter)
        .expect("the profile is a position profile")
        .expect("an unlimited meter");
    let mut letters = Letters::new(fixture, counters(levels));
    letters.forced = forced.to_vec();
    let mut held = 0;
    for (index, _) in levels.iter().enumerate() {
        let at = TemporalPosition::new(u64::try_from(index).expect("a short trace"));
        stream
            .push(&fixture.clause, &mut letters, at, &mut meter)
            .expect("an unlimited meter");
        held = held.max(stream.held());
        let prefix = &levels[..=index];
        assert_stream_matches_batch(stream.outcome(&mut meter), batch(fixture, prefix, forced));
    }
    held
}

/// Every sequence of `len` positions over `body` under `profile` and
/// `activation`.
fn corpus(profile: &str, activation: &str, body: &str, len: u32) {
    let fixture = fixture(profile, "c: Counter", activation, body);
    for levels in sequences(len) {
        agree(&fixture, &levels, &[]);
    }
}

const ORIGIN: &str = "on origin";
const EACH: &str = "on each (q: Counter)";

#[test]
#[trace("FR-820-AC-9", "FSpec-FR-114-AC-6", "FSpec-FR-114-AC-7")]
fn positional_breach_tracking_carries_the_open_activations_through_finish() {
    for (profile, activation, body, levels, calls, finished) in [
        (
            INFINITE,
            ORIGIN,
            "always holds(c.level <= 1)",
            [0, 2, 2],
            [vec![], vec![1], vec![2]],
            vec![],
        ),
        (
            EVENT,
            ORIGIN,
            "always[0,3] (holds(c.level = 1) implies eventually[0,1] holds(c.level = 2))",
            [1, 0, 1],
            [vec![], vec![0], vec![]],
            vec![2],
        ),
        (
            EVENT,
            EACH,
            "eventually[0,1] holds(c.level = 2)",
            [1, 0, 1],
            [vec![], vec![0], vec![1]],
            vec![2],
        ),
    ] {
        let fixture = fixture(profile, "c: Counter", activation, body);
        let mut ctx = crate::ctx();
        let mut stream = ClauseStream::open(&fixture.clause, &mut ctx)
            .expect("a positional profile")
            .expect("an unlimited meter");
        stream.track_breaches();
        let mut letters = Letters::new(&fixture, counters(&levels));
        for (index, expected) in calls.into_iter().enumerate() {
            let at = TemporalPosition::new(index.try_into().expect("small position"));
            stream
                .push(&fixture.clause, &mut letters, at, &mut ctx)
                .expect("admitted observation");
            assert_eq!(stream.take_breaches(), expected, "{body}, call {index}");
            let state = stream
                .to_state()
                .expect("checkpoint after draining breaches");
            stream = ClauseStream::from_state(&fixture.clause, &state, &mut ctx)
                .expect("opening completes")
                .expect("the tracked state reads back");
            assert_eq!(stream.to_state().as_deref(), Some(state.as_slice()));
        }
        assert_eq!(
            stream.finish_breaches(&mut ctx).unwrap(),
            finished,
            "{body}"
        );
    }
}

/// FR-820-AC-1, "Equality": `eventually` and its dual `always`, bounded,
/// shifted and open, nested and under `implies`.
#[test]
#[trace("FR-820-AC-1", "TC-2320")]
fn eventually_and_always_stream_equal_the_batch_run() {
    let bounded = [
        "eventually[0,2] holds(c.level = 2)",
        "always[1,3] holds(c.level <= 1)",
        "always[0,4] (holds(c.level = 1) implies eventually[1,2] holds(c.level = 2))",
        "eventually[0,3] always[0,1] holds(c.level = 1)",
        "not always[0,2] holds(c.level >= 1)",
    ];
    for body in bounded {
        for activation in [ORIGIN, EACH] {
            corpus(EVENT, activation, body, 6);
            corpus(INFINITE, activation, body, 6);
        }
    }
    let open = [
        "always holds(c.level <= 1)",
        "eventually holds(c.level = 2)",
        "always (holds(c.level = 1) implies eventually holds(c.level = 2))",
        "always eventually[0,1] holds(c.level = 0)",
        "eventually[2,*] holds(c.level = 1)",
        "always[1,*] holds(c.level > 0)",
    ];
    for body in open {
        for activation in [ORIGIN, EACH] {
            corpus(INFINITE, activation, body, 6);
        }
    }
}

/// FR-820 "Summarized positions": an obligation carried over a long trace
/// holds a residual per distinct obligation, not per position.
#[test]
#[trace("FR-820-AC-2", "TC-2320")]
fn a_long_trace_holds_a_bounded_number_of_residuals() {
    let levels: Vec<i64> = (0..300).map(|index| index % 3).collect();
    for (profile, activation, body) in [
        (INFINITE, ORIGIN, "always holds(c.level <= 2)"),
        (
            INFINITE,
            EACH,
            "always (holds(c.level = 1) implies eventually holds(c.level = 2))",
        ),
        (
            INFINITE,
            ORIGIN,
            "always (holds(c.level = 2) implies once[1,2] holds(c.level = 0))",
        ),
        (EVENT, EACH, "eventually[0,2] holds(c.level = 2)"),
    ] {
        let fixture = fixture(profile, "c: Counter", activation, body);
        let held = agree(&fixture, &levels, &[]);
        assert!(held <= 8, "{body}: {held} residuals");
    }
}

/// FR-820 "Equality": a position whose atom is undefined, refused or short of
/// data is read as the batch run reads it, the positions after it unknown.
#[test]
#[trace("FR-820-AC-1", "TC-2320")]
fn stopped_readings_stream_equal_the_batch_run() {
    let body = "always[0,5] (holds(c.level = 1) implies eventually[0,2] holds(c.level = 2))";
    for forced in [Forced::Undefined, Forced::Refused, Forced::ShortOfData] {
        for at in 0..4 {
            for profile in [EVENT, INFINITE] {
                for activation in [ORIGIN, EACH] {
                    let fixture = fixture(profile, "c: Counter", activation, body);
                    for levels in sequences(5) {
                        agree(&fixture, &levels, &[(at, "holds(c.level = 2)", forced)]);
                    }
                }
            }
        }
    }
}

/// A cancelled caller context stops the push with its original cause, and the
/// same position then enters the unchanged stream under a live context.
#[test]
#[trace("FR-820-AC-2", "TC-2320")]
fn a_cancelled_position_preserves_its_stop_and_leaves_the_stream_unchanged() {
    let fixture = fixture(INFINITE, "c: Counter", ORIGIN, "always holds(c.level <= 2)");
    let mut meter = crate::ctx();
    let mut stream = ClauseStream::open(&fixture.clause, &mut meter)
        .expect("a position profile")
        .expect("the live context opens the stream");
    let before = stream
        .to_state()
        .expect("the initial stream has a state form");
    let mut letters = Letters::new(&fixture, counters(&[0]));
    let cancelled = crate::support::route::cancelled(filament_exact::CancelCause::Requested);
    let stopped = stream.push(
        &fixture.clause,
        &mut letters,
        TemporalPosition::new(0),
        &mut crate::support::route::root(&cancelled),
    );
    let Err(StreamStop::Incomplete(incomplete)) = stopped else {
        panic!("expected cancellation stop, got {stopped:?}");
    };
    assert_eq!(incomplete.cause, StopCause::Cancelled);
    assert_eq!(stream.to_state().as_deref(), Some(before.as_slice()));
    stream
        .push(
            &fixture.clause,
            &mut letters,
            TemporalPosition::new(0),
            &mut crate::ctx(),
        )
        .expect("the live context accepts the same position");
}

/// FR-820-AC-1, "Equality": `once` and its dual `historically`, closed
/// windows reading before the origin, open windows reading from 0, and a
/// future scan inside a past one.
#[test]
#[trace("FR-820-AC-1", "TC-2320")]
fn once_and_historically_stream_equal_the_batch_run() {
    let bodies = [
        "always[0,5] (holds(c.level = 2) implies once[1,2] holds(c.level = 0))",
        "historically[0,2] holds(c.level <= 1)",
        "always[0,5] historically[1,3] holds(c.level >= 1)",
        "once[0,3] eventually[0,1] holds(c.level = 2)",
        "eventually[0,3] once[2,4] holds(c.level = 1)",
        "always[0,5] not once[0,1] historically[0,1] holds(c.level = 0)",
    ];
    for body in bodies {
        for activation in [ORIGIN, EACH] {
            corpus(EVENT, activation, body, 6);
            corpus(INFINITE, activation, body, 6);
        }
    }
    for body in [
        "always (holds(c.level = 2) implies once holds(c.level = 0))",
        "always historically[1,*] holds(c.level >= 1)",
        "always[0,5] once holds(c.level = 1)",
        "always[0,5] historically[1,*] holds(c.level <= 1)",
        "always once eventually holds(c.level = 1)",
    ] {
        for activation in [ORIGIN, EACH] {
            corpus(INFINITE, activation, body, 6);
        }
    }
}

/// FR-820-AC-1, "Equality": `until` and its dual `release`, bounded, shifted
/// and open.
#[test]
#[trace("FR-820-AC-1", "TC-2320")]
fn until_and_release_stream_equal_the_batch_run() {
    let bodies = [
        "holds(c.level <= 1) until[0,3] holds(c.level = 2)",
        "holds(c.level = 1) release[0,3] holds(c.level >= 1)",
        "always[0,4] (holds(c.level = 0) implies (holds(c.level <= 1) until[1,2] holds(c.level = 2)))",
        "(eventually[0,1] holds(c.level = 1)) until[0,3] holds(c.level = 2)",
        "holds(c.level >= 1) release[2,4] (holds(c.level = 0) until[0,1] holds(c.level = 1))",
    ];
    for body in bodies {
        for activation in [ORIGIN, EACH] {
            corpus(EVENT, activation, body, 6);
            corpus(INFINITE, activation, body, 6);
        }
    }
    for body in [
        "holds(c.level <= 1) until holds(c.level = 2)",
        "holds(c.level = 1) release holds(c.level >= 1)",
        "always (holds(c.level = 0) implies (holds(c.level >= 0) until[1,*] holds(c.level = 2)))",
        "(eventually holds(c.level = 1)) until holds(c.level = 2)",
    ] {
        for activation in [ORIGIN, EACH] {
            corpus(INFINITE, activation, body, 6);
        }
    }
}

/// FR-820-AC-1, "Equality": `since` and its dual `triggered`, closed windows
/// reading before the origin and open windows reading from 0.
#[test]
#[trace("FR-820-AC-1", "TC-2320")]
fn since_and_triggered_stream_equal_the_batch_run() {
    let bodies = [
        "always[0,5] (holds(c.level = 2) implies (holds(c.level >= 1) since[0,3] holds(c.level = 0)))",
        "always[0,5] (holds(c.level = 2) implies (holds(c.level >= 1) triggered[1,3] holds(c.level = 0)))",
        "holds(c.level <= 1) since[0,2] holds(c.level = 1)",
        "eventually[0,2] (holds(c.level = 1) since[0,2] eventually[0,1] holds(c.level = 2))",
    ];
    for body in bodies {
        for activation in [ORIGIN, EACH] {
            corpus(EVENT, activation, body, 6);
            corpus(INFINITE, activation, body, 6);
        }
    }
    for body in [
        "always (holds(c.level = 2) implies (holds(c.level >= 1) since holds(c.level = 0)))",
        "always (holds(c.level = 1) triggered[0,*] holds(c.level >= 1))",
        "always[0,5] (holds(c.level = 1) since[1,*] holds(c.level = 0))",
        "always[0,5] (holds(c.level = 1) triggered holds(c.level >= 1))",
    ] {
        for activation in [ORIGIN, EACH] {
            corpus(INFINITE, activation, body, 6);
        }
    }
}

/// A stream restored from its state form after two positions reads the rest
/// of the trace to the outcome the uninterrupted stream gives.
#[test]
#[trace("FR-820-AC-3", "TC-2320")]
fn a_stream_restored_from_its_state_form_reads_on_as_the_original() {
    for body in [
        "eventually[0,2] holds(c.level = 2)",
        "always (holds(c.level = 1) implies eventually holds(c.level = 2))",
        "once[0,2] holds(c.level = 1)",
        "holds(c.level = 0) since holds(c.level = 1)",
    ] {
        let fixture = fixture(INFINITE, "c: Counter", EACH, body);
        for levels in sequences(4) {
            let mut meter = crate::ctx();
            let mut letters = Letters::new(&fixture, counters(&levels));
            let mut whole = ClauseStream::open(&fixture.clause, &mut meter)
                .expect("a position profile")
                .expect("an unlimited meter");
            let mut resumed = ClauseStream::open(&fixture.clause, &mut meter)
                .expect("a position profile")
                .expect("an unlimited meter");
            for index in 0..4_u64 {
                let at = TemporalPosition::new(index);
                whole
                    .push(&fixture.clause, &mut letters, at, &mut meter)
                    .expect("an unlimited meter");
                if index == 2 {
                    let state = resumed.to_state().expect("a state form");
                    resumed = ClauseStream::from_state(&fixture.clause, &state, &mut meter)
                        .expect("opening the stream completes")
                        .expect("the state form reads back");
                }
                resumed
                    .push(&fixture.clause, &mut letters, at, &mut meter)
                    .expect("an unlimited meter");
            }
            let resumed_outcome = resumed.outcome(&mut meter);
            let whole_outcome = whole.outcome(&mut meter);
            match (resumed_outcome, whole_outcome) {
                (
                    Ok(TemporalOutcomeView::Owned(resumed)),
                    Ok(TemporalOutcomeView::Owned(whole)),
                ) => {
                    crate::temporal_laws::assert_temporal_outcome(&resumed, &whole);
                }
                (
                    Ok(TemporalOutcomeView::FamilyIncomplete(resumed)),
                    Ok(TemporalOutcomeView::FamilyIncomplete(whole)),
                ) => {
                    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
                        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                    });
                    assert!(semantic_incomplete_equal(
                        &resumed,
                        &whole,
                        crate::shared_bounds(),
                        &crate::support::route::builder(1 << 24),
                        &mut owner
                    )
                    .expect("finite retained-cause comparison funding"));
                }
                _ => panic!("resumed and uninterrupted stream outcomes differ"),
            }
        }
    }
}

#[test]
#[trace("FR-820-AC-3", "TC-2320")]
fn restoring_a_stream_preserves_a_deadline_during_open() {
    let fixture = fixture(EVENT, "c: Counter", ORIGIN, "once[1,2] holds(c.level = 0)");
    let stream = ClauseStream::open(&fixture.clause, &mut crate::ctx())
        .expect("a supported position profile")
        .expect("the live context reads the pre-origin positions");
    let state = stream.to_state().expect("the stream has a state form");
    let cancelled = crate::support::route::cancelled(filament_exact::CancelCause::Deadline);
    let mut ctx = crate::support::route::root(&cancelled);

    assert!(matches!(
        ClauseStream::from_state(&fixture.clause, b"{", &mut ctx),
        Ok(None)
    ));
    let Err(StreamStop::Incomplete(record)) =
        ClauseStream::from_state(&fixture.clause, &state, &mut ctx)
    else {
        panic!("restoring the valid stream must report the deadline");
    };
    assert_eq!(record.cause, StopCause::Deadline);
}
