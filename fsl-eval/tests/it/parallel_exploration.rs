// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1417 worker checks through the checked parallel and ordinary serial entries.

use std::cell::{Cell, RefCell};
use std::convert::Infallible;
use std::num::NonZeroU64;

use filament_eval::{FrameRecord, StopAtStep, StorageLimits};
use filament_exact::{CancelCause, NodeKey, Stop, StorageLease, ValueType};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::{EvalContext, ROUTE_STORAGE_SETTINGS};
use fsl_eval::simulation::{
    explore_request, explore_request_parallel, CheckedParallelSubject, Expansion, ExpansionFailure,
    Exploration, ExplorationLimits, InitialStream, Limit, NotSimulated, Outcome, ParallelAction,
    ParallelDeclaredStop, ParallelDescription, ParallelEffect, ParallelExploration, ParallelRule,
    ParallelStorage, ParallelSubjectRefusal, ParallelWorkspace, Plain, StateKey, TransitionSystem,
};
use fsl_foundation::stop_record::{RoutePosition, StopCause, StopNeeded, StopRecord, StopUnit};
use ix_trace_rs::trace;

use crate::support::route;

const DOMAINS: &[(NodeKey, &ValueType)] = &[];

fn empty_types() -> TypeEnvironment {
    crate::support::kernel::type_environment([], []).expect("an empty type environment admits")
}

fn assign(id: u32, from: u32, target: u32) -> ParallelRule {
    ParallelRule {
        id,
        from: from..=from,
        effects: Vec::new(),
        action: ParallelAction::Assign {
            state: target,
            finding: Some(id),
        },
    }
}

fn chain() -> ParallelDescription {
    ParallelDescription {
        last_state: 200,
        initial: vec![0],
        rules: vec![
            ParallelRule {
                id: 1,
                from: 0..=199,
                effects: Vec::new(),
                action: ParallelAction::Add {
                    delta: 1,
                    finding: Some(42),
                },
            },
            assign(2, 0, 2),
        ],
    }
}

fn wide() -> ParallelDescription {
    ParallelDescription {
        last_state: 6,
        initial: vec![0],
        rules: vec![
            assign(4, 0, 4),
            assign(3, 0, 3),
            assign(2, 0, 2),
            assign(1, 0, 1),
            assign(5, 1, 5),
            assign(6, 2, 6),
        ],
    }
}

fn stopped(storage: ParallelStorage) -> ParallelDescription {
    let mut data = wide();
    data.rules[4].effects = vec![
        ParallelEffect::EnterFrame,
        ParallelEffect::Dispatch,
        ParallelEffect::Acquire {
            slot: storage,
            bytes: 4,
        },
        ParallelEffect::Dispatch,
        ParallelEffect::Resize {
            slot: storage,
            bytes: 7,
        },
        ParallelEffect::Release { slot: storage },
        ParallelEffect::LeaveFrame,
    ];
    data.rules[5].action = ParallelAction::Stop(ParallelDeclaredStop::UnavailableObservation);
    data
}

fn parallel(
    subject: &CheckedParallelSubject,
    limits: ExplorationLimits,
    workers: usize,
    buffer: &mut [u8],
    poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<ParallelExploration, NotSimulated> {
    explore_request_parallel(
        subject,
        DOMAINS,
        &empty_types(),
        100,
        limits,
        None,
        workers,
        &mut ParallelWorkspace::from_buffer(buffer),
        poll,
        ctx,
    )
}

/// An eager reference over an ordinary TransitionSystem. It reads rule data
/// directly and applies each operation in place. There is no staged record.
struct Eager<'a> {
    description: &'a ParallelDescription,
    refusal: RefCell<Option<StopRecord>>,
}

impl Eager<'_> {
    fn effect(
        operation: ParallelEffect,
        builder: &mut Option<StorageLease>,
        pending: &mut Option<StorageLease>,
        context: &mut EvalContext<'_>,
    ) -> Result<(), Stop> {
        if !matches!(operation, ParallelEffect::Dispatch) {
            context.bounds().poll()?;
        }
        match operation {
            ParallelEffect::Dispatch => {
                context.begin_dispatch()?;
            }
            ParallelEffect::EnterFrame => context.push_frame(FrameRecord {
                callee: None,
                site: None,
            }),
            ParallelEffect::LeaveFrame => context.pop_frame(),
            ParallelEffect::Acquire { slot, bytes } => match slot {
                ParallelStorage::Builder => *builder = Some(context.builder().reserve(bytes)?),
                ParallelStorage::Pending => *pending = Some(context.pending().reserve(bytes)?),
            },
            ParallelEffect::Resize { slot, bytes } => {
                let lease = match slot {
                    ParallelStorage::Builder => builder,
                    ParallelStorage::Pending => pending,
                };
                lease
                    .as_mut()
                    .expect("reference owns the lease")
                    .resize(bytes)?;
            }
            ParallelEffect::Release { slot } => match slot {
                ParallelStorage::Builder => *builder = None,
                ParallelStorage::Pending => *pending = None,
            },
        }
        Ok(())
    }
}

impl TransitionSystem for Eager<'_> {
    type State = u32;
    type TransitionId = u32;
    type Key = u32;
    type Finding = u32;
    type InitialError = Infallible;

    fn initial_iter(&self) -> impl InitialStream<u32, Infallible> + '_ {
        Plain(self.description.initial.iter().copied().map(Ok))
    }

    fn key(&self, state: &u32) -> u32 {
        *state
    }

    fn successors(
        &self,
        state: &u32,
        context: &mut EvalContext<'_>,
    ) -> Result<Expansion<u32, u32, u32>, ExpansionFailure> {
        let mut successors = Vec::new();
        let mut findings = Vec::new();
        for rule in &self.description.rules {
            if !rule.from.contains(state) {
                continue;
            }
            let mut builder = None;
            let mut pending = None;
            let previous_height = context.frame_height();
            if !rule.effects.is_empty() {
                // The diagnostic fixture's only effectful node is state 1,
                // which is also discovery index 1.
                context.set_position(RoutePosition {
                    kind: "state",
                    index: u64::from(*state),
                });
            }
            for effect in &rule.effects {
                if let Err(stop) = Self::effect(*effect, &mut builder, &mut pending, context) {
                    let at = context.stop_record(Some(&stop), None);
                    self.refusal.replace(
                        context
                            .portable_stop(stop.clone(), Some(&at))
                            .ok()
                            .map(|r| *r),
                    );
                    while context.frame_height() > previous_height {
                        context.pop_frame();
                    }
                    return Err(ExpansionFailure::from_stop(stop));
                }
            }
            let (target, finding) = match rule.action {
                ParallelAction::Assign { state, finding } => (state, finding),
                ParallelAction::Add { delta, finding } => (
                    state
                        .checked_add_signed(delta)
                        .expect("valid reference target"),
                    finding,
                ),
                ParallelAction::Stop(reason) => {
                    let cause = match reason {
                        ParallelDeclaredStop::IncompletePopulation => {
                            CatalogCode::new("incomplete_population", "incomplete-scope")
                        }
                        ParallelDeclaredStop::UnavailableObservation => {
                            CatalogCode::new("unavailable_observation", "missing-required-artifact")
                        }
                    };
                    return Err(ExpansionFailure::fault(cause));
                }
            };
            successors.push((rule.id, target));
            findings.extend(finding);
        }
        Ok(Expansion {
            successors,
            findings,
        })
    }
}

fn eager(
    data: &ParallelDescription,
    limits: ExplorationLimits,
    poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
) -> (Exploration<u32>, Option<StopRecord>) {
    let system = Eager {
        description: data,
        refusal: RefCell::new(None),
    };
    let run = explore_request(
        &system,
        DOMAINS,
        &empty_types(),
        100,
        limits,
        IdentityLimits::default(),
        None,
        poll,
        ctx,
    )
    .expect("eager reference");
    (run, system.refusal.into_inner())
}

fn assert_same(left: &Exploration<u32>, serial: &Exploration<u32>) {
    assert_eq!(left.outcome, serial.outcome);
    assert_eq!(left.findings.len(), serial.findings.len());
    for (actual, expected) in left.findings.iter().zip(&serial.findings) {
        assert_eq!(actual.state, expected.state);
        assert_eq!(actual.depth, expected.depth);
        assert_eq!(&*actual.findings, &*expected.findings);
    }
}

fn key(text: &str) -> StateKey {
    StateKey::from_canonical_bytes(text.as_bytes().to_vec())
}

#[test]
#[trace("TC-1417", "FR-101-AC-16")]
fn parallel_rules_match_the_eager_route_over_201_reachable_states() {
    let data = chain();
    let subject = CheckedParallelSubject::admit(data.clone()).expect("checked rule data");
    let bounds = route::bounds();
    let limits = ExplorationLimits::default();
    let (serial, _) = eager(&data, limits, || false, &mut route::root(&bounds));
    assert!(matches!(&serial.outcome, Outcome::Exhaustive(stats) if stats.states == 201));
    assert_eq!(serial.findings.len(), 200);
    for workers in [1, 2, 4, 8, 64] {
        let mut buffer = vec![0; subject.workspace_bytes_per_slot() * workers];
        let output = parallel(
            &subject,
            limits,
            workers,
            &mut buffer,
            || false,
            &mut route::root(&bounds),
        )
        .expect("parallel exploration");
        assert_same(&output.exploration, &serial);
    }
}

#[test]
#[trace("TC-1417", "FR-101-AC-20")]
fn parallel_hash_probe_preserves_collisions_and_full_key_coalescence() {
    use fsl_eval::simulation::{with_seen_set_probe, SeenSetProbe};

    thread_local! {
        static HASH_CALLS: Cell<usize> = const { Cell::new(0) };
    }
    fn observed_hash(value: u64) -> u64 {
        HASH_CALLS.set(HASH_CALLS.get() + 1);
        value
    }

    let data = ParallelDescription {
        last_state: 99,
        initial: vec![0, 1, 1],
        rules: vec![
            ParallelRule {
                id: 1,
                from: 0..=98,
                effects: Vec::new(),
                action: ParallelAction::Add {
                    delta: 1,
                    finding: Some(1),
                },
            },
            assign(2, 0, 1),
        ],
    };
    let subject = CheckedParallelSubject::admit(data.clone()).expect("checked finite rules");
    let bounds = route::bounds();
    let limits = ExplorationLimits::default();
    let run = || {
        parallel(
            &subject,
            limits,
            4,
            &mut vec![0; 4 * subject.workspace_bytes_per_slot()],
            || false,
            &mut route::root(&bounds),
        )
        .expect("the checked scalar route")
        .exploration
    };
    let reference = run();
    assert!(
        matches!(&reference.outcome, Outcome::Exhaustive(stats) if stats.states == 100 && stats.transitions == 100)
    );
    assert_eq!(reference.findings[0].state, key("0"));
    assert_eq!(reference.findings[1].state, key("1"));
    assert_eq!(reference.findings[0].depth, 0);
    assert_eq!(reference.findings[1].depth, 0);
    let hashes: [fn(&[u8]) -> u64; 3] = [
        |_| observed_hash(0),
        |bytes| observed_hash(bytes.len() as u64),
        |bytes| observed_hash(bytes.iter().map(|byte| u64::from(*byte)).sum()),
    ];
    for hash in hashes {
        HASH_CALLS.set(0);
        let actual = with_seen_set_probe(
            SeenSetProbe {
                hash: Some(hash),
                ..SeenSetProbe::default()
            },
            run,
        );
        assert!(HASH_CALLS.get() >= 100);
        assert_same(&actual, &reference);
    }
}

#[test]
#[trace("TC-1417", "FR-101-AC-22")]
fn parallel_and_opaque_explorers_retain_native_states_in_both_modes() {
    use fsl_eval::simulation::{
        observe_explorer_retention, with_seen_set_probe, Packing, RetentionCounts, SeenSetProbe,
    };

    let data = wide();
    let subject = CheckedParallelSubject::admit(data.clone()).expect("checked finite rules");
    let limits = ExplorationLimits::default();
    let bounds = route::bounds();
    let run = |packing| {
        with_seen_set_probe(
            SeenSetProbe {
                hash: None,
                packing,
            },
            || {
                let (native, serial_counts) = observe_explorer_retention(|| {
                    eager(&data, limits, || false, &mut route::root(&bounds)).0
                });
                let (checked, scalar_counts) = observe_explorer_retention(|| {
                    parallel(
                        &subject,
                        limits,
                        4,
                        &mut vec![0; 4 * subject.workspace_bytes_per_slot()],
                        || false,
                        &mut route::root(&bounds),
                    )
                    .expect("the checked scalar route")
                    .exploration
                });
                assert_eq!(
                    serial_counts,
                    RetentionCounts {
                        serial_native: 7,
                        ..RetentionCounts::default()
                    }
                );
                assert_eq!(
                    scalar_counts,
                    RetentionCounts {
                        scalar_native: 7,
                        ..RetentionCounts::default()
                    }
                );
                assert_same(&checked, &native);
                checked
            },
        )
    };
    assert_same(&run(Packing::Auto), &run(Packing::Off));
}

#[test]
#[trace("TC-1417", "FR-101-AC-17", "FR-101-AC-18")]
fn parallel_zero_worker_refusal_and_stopped_frontiers() {
    let data = wide();
    let subject = CheckedParallelSubject::admit(data.clone()).expect("checked rule data");
    let bounds = route::bounds();
    let limits = ExplorationLimits::default();
    let mut ctx = route::root(&bounds);
    let error = parallel(
        &subject,
        limits,
        0,
        &mut [],
        || panic!("zero never polls"),
        &mut ctx,
    )
    .expect_err("zero workers");
    assert_eq!(error, NotSimulated::Workers);
    assert_eq!(
        error.catalog_code(),
        Some(CatalogCode::new("invalid_runtime_input", "invalid-value"))
    );

    for limit in [limits.with_max_states(5), limits.with_max_transitions(4)] {
        let (serial, _) = eager(&data, limit, || false, &mut route::root(&bounds));
        for workers in [1, 2, 4, 64] {
            let mut buffer = vec![0; subject.workspace_bytes_per_slot() * workers];
            let actual = parallel(&subject, limit, workers, &mut buffer, || false, &mut ctx)
                .expect("parallel exploration");
            assert_same(&actual.exploration, &serial);
            assert_eq!(
                actual.exploration.findings.len(),
                1,
                "head finding is absent"
            );
            let Outcome::Bounded {
                stats,
                frontier,
                limit,
            } = actual.exploration.outcome
            else {
                panic!("the search stops at the limit");
            };
            assert_eq!(stats.states, 5);
            let mut expected = ["1", "2", "3", "4"].map(key).to_vec();
            if limit == Limit::States(5) {
                expected.push(key("5"));
            }
            assert_eq!(frontier, expected);
        }
    }
}

#[test]
#[trace("TC-1417", "FR-101-AC-18")]
fn parallel_first_denial_has_eager_diagnostic_and_releases_caller_storage() {
    let bounds = route::bounds();
    let limits = ExplorationLimits::default();
    for slot in [ParallelStorage::Builder, ParallelStorage::Pending] {
        let data = stopped(slot);
        let subject = CheckedParallelSubject::admit(data.clone()).expect("checked rule data");
        let checked_storage = StorageLimits {
            builder_bytes: 6,
            pending_bytes: 6,
        };
        let new_ctx = || EvalContext::route_root(&bounds, checked_storage, ROUTE_STORAGE_SETTINGS);
        let (serial, expected) = eager(&data, limits, || false, &mut new_ctx());
        let expected = expected.expect("eager resize denial");
        for workers in [1, 2, 4, 64] {
            let mut buffer = vec![0; subject.workspace_bytes_per_slot() * workers];
            let mut context = new_ctx();
            let actual = parallel(
                &subject,
                limits,
                workers,
                &mut buffer,
                || false,
                &mut context,
            )
            .expect("parallel exploration");
            assert_same(&actual.exploration, &serial);
            let detail = actual.stop.expect("canonical effect detail");
            assert_eq!(detail.state, key("1"));
            assert_eq!(detail.rule, Some(5));
            assert_eq!(detail.effect, Some(4));
            let record = detail.record.expect("canonical diagnostic");
            assert_eq!(record, expected);
            assert_eq!(record.steps, Some(2));
            assert_eq!(record.bound, Some(6));
            assert_eq!(
                record.needed,
                Some(StopNeeded {
                    amount: filament_exact::Needed::Exact(7),
                    unit: StopUnit::Bytes,
                })
            );
            assert_eq!(record.call_stack.len(), 1);
            assert_eq!(record.cause, StopCause::StorageLimit);
            assert_eq!(
                record.setting,
                Some(match slot {
                    ParallelStorage::Builder => ROUTE_STORAGE_SETTINGS.builder,
                    ParallelStorage::Pending => ROUTE_STORAGE_SETTINGS.pending,
                })
            );
            assert_eq!(context.builder().live(), 0);
            assert_eq!(context.pending().live(), 0);
            assert_eq!(context.frame_height(), 0);
        }
    }
}

#[test]
#[trace("TC-1417", "FR-101-AC-18")]
fn parallel_first_declared_stop_wins_over_the_later_rule() {
    let mut data = wide();
    data.rules[4].action = ParallelAction::Stop(ParallelDeclaredStop::IncompletePopulation);
    data.rules[5].action = ParallelAction::Stop(ParallelDeclaredStop::UnavailableObservation);
    let subject = CheckedParallelSubject::admit(data.clone()).expect("checked rule data");
    let bounds = route::bounds();
    let limits = ExplorationLimits::default();
    let (serial, _) = eager(&data, limits, || false, &mut route::root(&bounds));
    let mut buffer = vec![0; subject.workspace_bytes_per_slot() * 4];
    let actual = parallel(
        &subject,
        limits,
        4,
        &mut buffer,
        || false,
        &mut route::root(&bounds),
    )
    .expect("parallel exploration");
    assert_same(&actual.exploration, &serial);
    let detail = actual.stop.expect("rule detail");
    assert_eq!(detail.rule, Some(5));
    assert!(detail.effect.is_none());
    assert!(detail.record.is_none());
}

#[test]
#[trace("TC-1417", "FR-101-AC-19")]
fn poll_is_coordinator_only_and_preserves_the_original_cancellation_handle() {
    let data = wide();
    let subject = CheckedParallelSubject::admit(data.clone()).expect("checked rule data");
    let bounds = route::bounds();
    let original = (bounds.cancel().cause(), bounds.cancel().tripped());
    let limits = ExplorationLimits::default();
    let coordinator = std::thread::current().id();
    let mut polls = 0;
    let mut context = route::root(&bounds);
    let mut buffer = vec![0; subject.workspace_bytes_per_slot() * 4];
    let actual = parallel(
        &subject,
        limits,
        4,
        &mut buffer,
        || {
            assert_eq!(std::thread::current().id(), coordinator);
            polls += 1;
            polls == 3
        },
        &mut context,
    )
    .expect("parallel exploration");
    polls = 0;
    let (serial, _) = eager(
        &data,
        limits,
        || {
            polls += 1;
            polls == 3
        },
        &mut route::root(&bounds),
    );
    assert_same(&actual.exploration, &serial);
    assert!(actual.stop.is_none());
    assert_eq!(
        (bounds.cancel().cause(), bounds.cancel().tripped()),
        original
    );
    assert!(context.begin_dispatch().is_ok());
    let again = parallel(&subject, limits, 4, &mut buffer, || false, &mut context)
        .expect("the workspace and caller context are reusable");
    assert!(matches!(again.exploration.outcome, Outcome::Exhaustive(_)));
}

#[test]
#[trace("TC-1417", "FR-101-AC-19")]
fn named_dispatch_interrupts_the_canonical_head_before_its_resize() {
    let data = stopped(ParallelStorage::Builder);
    let subject = CheckedParallelSubject::admit(data.clone()).expect("checked rule data");
    let bounds = route::bounds();
    let start = || {
        route::root(&bounds).stopping_at(StopAtStep {
            step: NonZeroU64::new(2).expect("positive dispatch"),
            cause: CancelCause::Requested,
        })
    };
    let limits = ExplorationLimits::default();
    let (_, expected) = eager(&data, limits, || false, &mut start());
    let mut buffer = vec![0; subject.workspace_bytes_per_slot() * 4];
    let mut context = start();
    let actual = parallel(&subject, limits, 4, &mut buffer, || false, &mut context)
        .expect("canonical interruption is an outcome");
    assert!(
        matches!(&actual.exploration.outcome, Outcome::Cancelled { frontier, .. }
        if frontier.as_slice() == ["1", "2", "3", "4"].map(key))
    );
    let stop = actual.stop.expect("canonical effect detail");
    assert_eq!(stop.rule, Some(5));
    assert_eq!(stop.effect, Some(3));
    let record = stop.record.expect("dispatch stop record");
    assert_eq!(Some(&record), expected.as_ref());
    assert_eq!(record.steps, Some(2));
    assert_eq!(record.call_stack.len(), 1);
    assert_eq!(context.builder().live(), 0);
    assert_eq!(context.frame_height(), 0);
    assert_eq!(bounds.cancel().cause(), None);
}

#[test]
#[trace("TC-1417", "FR-101-AC-24")]
fn valid_data_is_admitted_and_typed_subject_refusals_name_the_bad_input() {
    assert!(CheckedParallelSubject::admit(wide()).is_ok());
    let mut data = wide();
    data.initial.push(7);
    assert_eq!(
        CheckedParallelSubject::admit(data).expect_err("out-of-domain initial"),
        ParallelSubjectRefusal::InitialOutsideDomain { index: 1 }
    );
    let mut data = wide();
    data.rules[0].from = 0..=7;
    assert_eq!(
        CheckedParallelSubject::admit(data).expect_err("out-of-domain guard"),
        ParallelSubjectRefusal::InvalidRange { rule: 4 }
    );
    let mut data = wide();
    data.rules[1].id = 4;
    assert_eq!(
        CheckedParallelSubject::admit(data).expect_err("duplicate identity"),
        ParallelSubjectRefusal::DuplicateRule { rule: 4 }
    );
    let mut data = wide();
    data.rules[0].action = ParallelAction::Add {
        delta: -1,
        finding: None,
    };
    assert_eq!(
        CheckedParallelSubject::admit(data).expect_err("out-of-domain target"),
        ParallelSubjectRefusal::SuccessorOutsideDomain { rule: 4 }
    );
    let mut data = wide();
    data.rules[0].effects.push(ParallelEffect::Acquire {
        slot: ParallelStorage::Builder,
        bytes: 2,
    });
    assert_eq!(
        CheckedParallelSubject::admit(data).expect_err("unreleased lease"),
        ParallelSubjectRefusal::InvalidEffect { rule: 4, effect: 1 }
    );
}

struct ReadsCallerBudget(Cell<Option<u64>>);

impl TransitionSystem for ReadsCallerBudget {
    type State = u32;
    type TransitionId = u32;
    type Key = u32;
    type Finding = ();
    type InitialError = Infallible;

    fn initial_iter(&self) -> impl InitialStream<u32, Infallible> {
        Plain(std::iter::once(Ok(0)))
    }

    fn key(&self, state: &u32) -> u32 {
        *state
    }

    fn successors(
        &self,
        _state: &u32,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<u32, u32, ()>, ExpansionFailure> {
        self.0.set(Some(ctx.builder().live()));
        Ok(Expansion {
            successors: Vec::new(),
            findings: Vec::new(),
        })
    }
}

#[test]
#[trace("TC-1417", "FR-101-AC-24")]
fn the_serial_entry_still_exposes_the_actual_caller_budget() {
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let _lease = ctx.builder().reserve(3).expect("three bytes fit");
    let system = ReadsCallerBudget(Cell::new(None));
    let result = explore_request(
        &system,
        DOMAINS,
        &empty_types(),
        100,
        ExplorationLimits::default(),
        IdentityLimits::default(),
        None,
        || false,
        &mut ctx,
    )
    .expect("ordinary serial transition system");
    assert!(matches!(result.outcome, Outcome::Exhaustive(_)));
    assert_eq!(system.0.get(), Some(3));
}

#[test]
#[trace("TC-1417", "FR-101-AC-25")]
fn one_admitted_slot_covers_a_wider_later_head_and_short_space_refuses() {
    let mut data = wide();
    data.rules.extend((10..16).map(|id| assign(id, 1, id - 10)));
    let subject = CheckedParallelSubject::admit(data.clone()).expect("checked rule data");
    let bounds = route::bounds();
    let limits = ExplorationLimits::default();
    let (serial, _) = eager(&data, limits, || false, &mut route::root(&bounds));
    let needed = subject.workspace_bytes_per_slot();
    let mut exact = vec![0; needed];
    let mut ctx = route::root(&bounds);
    let actual = parallel(&subject, limits, 64, &mut exact, || false, &mut ctx)
        .expect("one slot covers every head");
    assert_same(&actual.exploration, &serial);

    for workers in [1, 2, 4, 64] {
        let mut short = vec![0xff; needed - 1];
        let live = (ctx.builder().live(), ctx.pending().live());
        let error = parallel(&subject, limits, workers, &mut short, || false, &mut ctx)
            .expect_err("one byte below the first slot");
        let available = u64::try_from(needed - 1).expect("small fixture");
        let needed_bytes = u64::try_from(needed).expect("small fixture");
        assert_eq!(
            error,
            NotSimulated::ParallelWorkspace {
                available,
                needed: needed_bytes
            }
        );
        assert_eq!(
            error.catalog_code(),
            Some(CatalogCode::new(
                "resource_exhausted",
                "insufficient-next-charge"
            ))
        );
        let fields = error
            .catalog_fields()
            .expect("typed staging refusal fields");
        assert_eq!(fields["available"], available.to_string());
        assert_eq!(fields["needed"], needed_bytes.to_string());
        assert_eq!(short, vec![0xff; needed - 1], "no job touched the buffer");
        assert_eq!((ctx.builder().live(), ctx.pending().live()), live);
    }
}

#[test]
#[trace("TC-1417", "FR-101-AC-25")]
fn empty_and_horizon_runs_do_not_need_staging() {
    let bounds = route::bounds();
    let limits = ExplorationLimits::default();
    let mut data = wide();
    data.initial.clear();
    let empty = CheckedParallelSubject::admit(data).expect("empty initial family");
    let outcome = parallel(
        &empty,
        limits,
        4,
        &mut [],
        || panic!("no candidate"),
        &mut route::root(&bounds),
    )
    .expect("empty exploration");
    assert!(matches!(outcome.exploration.outcome, Outcome::Exhaustive(stats) if stats.states == 0));
    let subject = CheckedParallelSubject::admit(wide()).expect("checked rule data");
    let outcome = explore_request_parallel(
        &subject,
        DOMAINS,
        &empty_types(),
        100,
        limits,
        Some(0),
        4,
        &mut ParallelWorkspace::from_buffer(&mut []),
        || panic!("horizon takes precedence over poll and staging"),
        &mut route::root(&bounds),
    )
    .expect("zero-depth exploration");
    assert!(matches!(
        outcome.exploration.outcome,
        Outcome::BoundReached { depth: 0, .. }
    ));
}
