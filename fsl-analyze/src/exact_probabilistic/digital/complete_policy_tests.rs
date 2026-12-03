// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete original Given policies through the native due frontier.

use super::*;
use filament_exact::{CancelCause, WorkScope};
use ix_trace_rs::trace;

fn native_ready(
    stop: Option<u8>,
    consume: impl FnOnce(&mut Builder<'_, '_, '_>, usize, &DState, &Trajectory, &[Window]),
) {
    let world = crate::timed_world::mixed_due_draw_world_with(
        crate::timed_hand_models::PROFILES,
        false,
        3,
        "delay M::Call::c ~ discrete { 0 ms: 1, 1 ms: 1 };\n",
    );
    let system = world.system();
    let claim = world
        .package
        .graph()
        .probabilistic_model()
        .claim("Law")
        .unwrap();
    let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
    let initial = timed.initial().remove(0);
    let fire = timed.delay(&initial, &one()).unwrap().unwrap();
    let cancel = Cancel::new();
    let work = WorkScope::new(system.meter_limits());
    let mut meter = work.meter();
    let mut storage = 19;
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
    )
    .unwrap();
    let local = builder
        .local(fire.discrete())
        .unwrap_or_else(|_| panic!("native Fire"));
    let clocks = builder
        .digital(fire.clocks())
        .unwrap_or_else(|_| panic!("native clocks"));
    let enabled = builder
        .enabled(&local, fire.discrete(), &clocks)
        .unwrap_or_else(|_| panic!("the original A law is complete"));
    let a = enabled
        .iter()
        .find(|action| action.identity.operation.contains("Call/a"))
        .unwrap();
    let [post] = a.draws[0].posts.as_slice() else {
        panic!("native A has one post")
    };
    let mut ready = DState {
        model: builder
            .copy_model(&post.model)
            .unwrap_or_else(|_| panic!("native post copy")),
        activation: None,
        clocks: post.clocks.clone(),
        corner: None,
        deadline: None,
        tail: Tail::Running,
        tied: Vec::new(),
        residual: None,
        window: None,
    };
    let truths = match builder
        .truths_at(&mut ready, 0, &[])
        .unwrap_or_else(|_| panic!("constant original P"))
    {
        Ok(truths) => truths,
        Err(_) => panic!("P is defined"),
    };
    let key = builder
        .key_of(&ready, 0, None, None)
        .unwrap_or_else(|_| panic!("original Ready key"));
    let root_state = builder
        .copy_state(&ready)
        .unwrap_or_else(|_| panic!("Ready root"));
    let at = builder
        .intern(
            Target {
                key,
                state: root_state,
                truths,
                resolution: None,
                trace_step: None,
            },
            None,
            None,
            0,
        )
        .unwrap_or_else(|_| panic!("original root"));
    let trajectory = builder
        .trajectory(&ready)
        .unwrap_or_else(|_| panic!("native delay trajectory"));
    let windows = builder
        .windows(&trajectory)
        .unwrap_or_else(|_| panic!("window discovery retains partial positive draws"));
    if let Some(stop) = stop {
        if stop == 1 {
            cancel.cancel(CancelCause::Deadline);
            cancel.cancel(CancelCause::Requested);
        }
        builder.caller_admission = Some(Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            19,
            &cancel,
        ))));
        builder.working_bytes = None;
    }
    consume(&mut builder, at, &ready, &trajectory, &windows);
    drop(builder);
    if stop.is_some() {
        assert_eq!(storage, 19, "the failed search cannot refund its prefix");
    }
}

#[trace("FR-204-AC-20", "FR-196-AC-29", "FR-202-AC-8")]
#[test]
fn complete_tick_policy_searches_every_positive_given_row_beyond_candidate_zero() {
    native_ready(None, |builder, at, _, trajectory, windows| {
        let b = windows
            .iter()
            .find(|window| window.identity.operation.contains("Call/b"))
            .unwrap();
        let c = windows
            .iter()
            .find(|window| window.identity.operation.contains("Call/c"))
            .unwrap();
        assert_eq!(b.delays.iter().copied().collect::<Vec<_>>(), vec![0, 1, 2]);
        let original = vec![b.identity.clone(), c.identity.clone()];
        let free = vec![(
            builder
                .schedule_key(&b.identity)
                .unwrap_or_else(|_| panic!("B key")),
            &b.identity,
            b.delays.iter().copied().collect(),
        )];
        for given in [0, 1] {
            let drawn = vec![(c.identity.clone(), given)];
            let row = builder
                .first_complete_tick_row(trajectory, &original, &drawn, &free)
                .unwrap_or_else(|_| panic!("a later native completion exists"));
            assert_eq!(row.given, drawn);
            assert_eq!(row.free[0].1, fsl_replay::FreeDelay::Tick(given + 1));
        }
        let racers = vec![(
            c,
            vec![
                (0, Rational::new(1_u64.into(), 2_u64.into()).unwrap()),
                (1, Rational::new(1_u64.into(), 2_u64.into()).unwrap()),
            ],
        )];
        let planned = builder
            .free_delays_moves(at, trajectory, racers, windows)
            .unwrap_or_else(|_| panic!("whole original Given policies complete"));
        assert!(!planned.is_empty());
        for edge in planned {
            let taken = edge.step.as_ref().unwrap();
            let Some(ProductAction::FreeDelays(rows)) = &taken.choice else {
                panic!("full policy receipt")
            };
            assert_eq!(
                rows.len(),
                2,
                "both positive original Given tuples are covered"
            );
            assert_eq!(rows[0].given[0].1, 0);
            assert_eq!(rows[1].given[0].1, 1);
            for row in rows {
                let fsl_replay::FreeDelay::Tick(ticks) = row.free[0].1 else {
                    panic!("native Tick family")
                };
                assert!(
                    ticks > row.given[0].1,
                    "positive mixed B never wins or ties C"
                );
            }
        }
    });
}

#[trace("FR-204-AC-45", "FR-877-AC-10", "FR-196-AC-29")]
#[test]
fn complete_tick_policy_preserves_typed_stop_before_trying_another_assignment() {
    for stop in [0, 1] {
        native_ready(Some(stop), |builder, _, _, trajectory, windows| {
            let b = windows
                .iter()
                .find(|window| window.identity.operation.contains("Call/b"))
                .unwrap();
            let c = windows
                .iter()
                .find(|window| window.identity.operation.contains("Call/c"))
                .unwrap();
            let original = vec![b.identity.clone(), c.identity.clone()];
            let free = vec![(Vec::new(), &b.identity, b.delays.iter().copied().collect())];
            let result = builder.first_complete_tick_row(
                trajectory,
                &original,
                &[(c.identity.clone(), 0)],
                &free,
            );
            match (stop, result) {
                (
                    0,
                    Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
                        limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                        value: 19,
                    }))),
                ) => {}
                (
                    1,
                    Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Cancelled(
                        CancelCause::Deadline,
                    )))),
                ) => {}
                _ => panic!("a typed first stop is not a disabled assignment"),
            }
        });
    }
}
