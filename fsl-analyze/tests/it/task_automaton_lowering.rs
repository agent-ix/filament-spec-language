// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-249-AC-7 to AC-9 (TC-3008): a task automaton lowers to a timed subject
//! that carries the declared periods and deadlines, EN-7 checks the retimed
//! three-task set `BReduced`, EN-6 agrees on its work-4 fixed-priority miss, and an
//! unschedulable set refutes with a replayed counterexample whose first
//! deadline miss is exact. The source uses a minimal dense-time model with
//! one always-enabled, no-op `fire_*` operation per task, each releasing its
//! task.

use filament_exact::{Cancel, ValueLimits};
use fsl_analyze::zone_check::{explore_task_symbolic, SymbolicStop, ZoneCheckLimits};
use fsl_eval::simulation::model::{
    TaskAutomaton, TaskProductState, TaskProductSystem, TimedSystem,
};
use fsl_foundation::stop_record::StopCause;
use fsl_foundation::task_transition::TaskTransitionAction;
use fsl_foundation::Setting;
use fsl_replay_base::test_support::prelude::FixtureCheckedCopy;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, analyze_under, label, request_over, Run, Workspace};
use crate::analyze_family_support::rpc_snapshot;

/// One always-enabled operation per task, each releasing that task of `set`.
fn sources(set: &str, tasks: &[&str]) -> String {
    tasks
        .iter()
        .map(|task| {
            format!(
                "post Fire_{task} using v on M::Call::fire_{task} {{ self.phase = pre(self.phase) }}\n\
                 release {set}.{task} on M::Call::fire_{task};\n"
            )
        })
        .collect()
}

fn run(name: &str, tasks: &[&str], declarations: &str, items: Value) -> Run {
    analyze(&request_for(name, tasks, declarations, items))
}

fn request_for(name: &str, tasks: &[&str], declarations: &str, items: Value) -> std::path::PathBuf {
    let ws = Workspace::new(name);
    let model_document = task_document(tasks);
    let body = format!("{}{}", crate::timed_world::DENSE, declarations);
    let unit = crate::timed_world::unit_text(
        crate::timed_world::PACKAGE,
        crate::zone_search::TIMED,
        &body,
    );
    request_over(
        &ws,
        &unit,
        &model_document,
        &[rpc_snapshot()],
        json!({"items": items}),
    )
}

pub(crate) fn task_document(tasks: &[&str]) -> Vec<u8> {
    let operations: Vec<(String, &[&str])> = tasks
        .iter()
        .map(|task| (format!("fire_{task}"), &["phase"][..]))
        .collect();
    let extra: Vec<(&str, &[&str])> = operations
        .iter()
        .map(|(name, fields)| (name.as_str(), *fields))
        .collect();
    crate::timed_world::document(&[], &extra)
}

/// `Pair`: `a` periodic 4 ms, deadline 3 ms; `b` sporadic 6 ms, deadline
/// 5 ms; both fixed-work.
const PAIR: &str = "taskset Pair {\n\
     task a periodic 4 ms deadline 3 ms bcet 1 ms wcet 1 ms priority 1 lo;\n\
     task b sporadic 6 ms deadline 5 ms bcet 2 ms wcet 2 ms priority 2 lo;\n\
     }\n\
     schedulable PairFp on Pair under fixed_priority;\n";

/// Task set `B`, `(C, T = D)` of `(1, 4)`, `(2, 6)` and
/// `(third, 10)` ms, priorities by period, every task fixed-work.
pub(crate) fn task_set_b(third: u32) -> String {
    format!(
        "taskset B {{\n\
         task t1 periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms priority 1 lo;\n\
         task t2 periodic 6 ms deadline 6 ms bcet 2 ms wcet 2 ms priority 2 lo;\n\
         task t3 periodic 10 ms deadline 10 ms bcet {third} ms wcet {third} ms priority 3 lo;\n\
         }}\n\
         schedulable BFp on B under fixed_priority;\n\
         schedulable BEdf on B under edf;\n{}",
        sources("B", &["t1", "t2", "t3"])
    )
}

/// FR-249-AC-3: concrete scheduler progress stops at active task events.
/// t1 completes at 1, t2 completes before the next t1 release at 4, and the
/// first deadline miss is t3#0 at 10 with exactly three units of service.
#[trace("FR-249-AC-3")]
#[test]
fn task_scheduler_stops_at_completion_and_release_boundaries() {
    let model_document = crate::zone_search::rpc_document_with(&[
        ("fire_t1", &["phase"]),
        ("fire_t2", &["phase"]),
        ("fire_t3", &["phase"]),
    ]);
    let body = format!("{}{}", crate::timed_world::DENSE, task_set_b(4));
    let world = crate::timed_world::world(&model_document, crate::zone_search::TIMED, &body);
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let model = world.system();
    let timed = TimedSystem::new(&model, "M", &exec).expect("dense timed model");
    let product = TaskProductSystem::new(timed, "BFp", &exec).expect("checked task product");
    let mut state = product
        .initial(&mut exec)
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .next()
        .expect("initial state");

    for task in ["t1", "t2", "t3"] {
        state = product
            .source_steps(&state, &mut exec)
            .expect("source transitions")
            .into_iter()
            .find(|step| {
                step.activations
                    .iter()
                    .any(|activation| activation.task == task)
            })
            .expect("the task release is enabled")
            .state;
    }
    let take_action = |state: &mut TaskProductState,
                       action: TaskTransitionAction,
                       task: &str,
                       exec: &fsl_eval::context::EvalContext<'_>| {
        let step = product
            .scheduler_steps(state, exec)
            .expect("scheduler transitions")
            .into_iter()
            .find(|step| step.identity.action == action && step.identity.task == task)
            .expect("the expected scheduler action is enabled");
        *state = step.state;
    };

    take_action(&mut state, TaskTransitionAction::Dispatch, "t1", &exec);
    state = product
        .delay(&state, &crate::zone_support::exact(1, 1), &mut exec)
        .expect("source admits time")
        .expect("t1 reaches its completion boundary at 1");
    take_action(&mut state, TaskTransitionAction::Complete, "t1", &exec);
    take_action(&mut state, TaskTransitionAction::Dispatch, "t2", &exec);
    state = product
        .delay(&state, &crate::zone_support::exact(2, 1), &mut exec)
        .expect("source admits time")
        .expect("t2 reaches its completion boundary at 3");
    take_action(&mut state, TaskTransitionAction::Complete, "t2", &exec);
    take_action(&mut state, TaskTransitionAction::Dispatch, "t3", &exec);
    assert_eq!(state.now(), &crate::zone_support::exact(3, 1));

    state = product
        .delay(&state, &crate::zone_support::exact(1, 1), &mut exec)
        .expect("source admits time")
        .expect("stop at t1's next periodic release at 4");
    assert_eq!(state.now(), &crate::zone_support::exact(4, 1));
    state = product
        .source_steps(&state, &mut exec)
        .expect("source transitions")
        .into_iter()
        .find(|step| {
            step.activations
                .iter()
                .any(|activation| activation.task == "t1")
        })
        .expect("t1 releases its next job at 4")
        .state;
    take_action(&mut state, TaskTransitionAction::Preempt, "t3", &exec);
    take_action(&mut state, TaskTransitionAction::Dispatch, "t1", &exec);
    state = product
        .delay(&state, &crate::zone_support::exact(1, 1), &mut exec)
        .expect("source admits time")
        .expect("t1's second job completes at 5");
    take_action(&mut state, TaskTransitionAction::Complete, "t1", &exec);
    take_action(&mut state, TaskTransitionAction::Resume, "t3", &exec);
    state = product
        .delay(&state, &crate::zone_support::exact(1, 1), &mut exec)
        .expect("source admits time")
        .expect("reach t2's next release at 6");
    state = product
        .source_steps(&state, &mut exec)
        .expect("source transitions")
        .into_iter()
        .find(|step| {
            step.activations
                .iter()
                .any(|activation| activation.task == "t2")
        })
        .expect("t2 releases its next job at 6")
        .state;
    take_action(&mut state, TaskTransitionAction::Preempt, "t3", &exec);
    take_action(&mut state, TaskTransitionAction::Dispatch, "t2", &exec);
    state = product
        .delay(&state, &crate::zone_support::exact(2, 1), &mut exec)
        .expect("source admits time")
        .expect("t2's second job completes at 8");
    take_action(&mut state, TaskTransitionAction::Complete, "t2", &exec);
    state = product
        .source_steps(&state, &mut exec)
        .expect("source transitions")
        .into_iter()
        .find(|step| {
            step.activations
                .iter()
                .any(|activation| activation.task == "t1")
        })
        .expect("t1 releases its third job at 8")
        .state;
    take_action(&mut state, TaskTransitionAction::Dispatch, "t1", &exec);
    state = product
        .delay(&state, &crate::zone_support::exact(1, 1), &mut exec)
        .expect("source admits time")
        .expect("t1's third job completes at 9");
    take_action(&mut state, TaskTransitionAction::Complete, "t1", &exec);
    take_action(&mut state, TaskTransitionAction::Resume, "t3", &exec);
    state = product
        .delay(&state, &crate::zone_support::exact(1, 1), &mut exec)
        .expect("source admits time")
        .expect("reach t3's first deadline at 10");
    state = product
        .source_steps(&state, &mut exec)
        .expect("source transitions")
        .into_iter()
        .find(|step| {
            step.activations
                .iter()
                .any(|activation| activation.task == "t3")
        })
        .expect("t3 releases its next job at 10")
        .state;
    let miss = product
        .scheduler_steps(&state, &exec)
        .expect("scheduler transitions")
        .into_iter()
        .find(|step| step.identity.action == TaskTransitionAction::DeadlineMiss)
        .expect("t3's first missed deadline is explicit");
    assert_eq!((miss.identity.task.as_str(), miss.identity.job), ("t3", 0));
    assert_eq!(
        &*miss.state.jobs()[0].service,
        &crate::zone_support::exact(3, 1)
    );
}

fn rational(value: &Value) -> (String, String) {
    (
        value["numerator"].as_str().unwrap_or("-").to_owned(),
        value["denominator"].as_str().unwrap_or("-").to_owned(),
    )
}

fn whole(value: i64) -> (String, String) {
    (value.to_string(), "1".to_owned())
}

#[trace("TC-3008", "FR-249-AC-7")]
#[test]
fn a_two_task_set_lowers_with_its_declared_periods_and_deadlines() {
    let declarations = format!("{PAIR}{}", sources("Pair", &["a", "b"]));
    let run = analyze(&request_for(
        "task-product-timing",
        &["a", "b"],
        &declarations,
        json!([{"claim": "PairFp", "backend": "en-6", "temporal": {"limits": {"max_check_work": crate::task_product_producer::TASK_PRODUCT_CORRECTNESS_WORK_BOUND}}}, {"claim": "PairFp"}]),
    ));
    assert_eq!(run.exit, 0, "{}", run.document());
    let item = run.item(0);
    assert_eq!(item["request"]["candidates"]["backends"], json!(["en-6"]));
    // Unnamed, FR-962 narrows the release-backed `[en-6, en-7]` to EN-7.
    assert_eq!(
        run.item(1)["request"]["candidates"]["backends"],
        json!(["en-7"])
    );
    assert_eq!(label(&item), "proved", "{item}");
    let rows = item["certificate"]["task_product"]["queue_bounds"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let read: Vec<_> = rows
        .iter()
        .map(|row| {
            (
                row["taskset"].as_str().unwrap_or("-").to_owned(),
                row["task"].as_str().unwrap_or("-").to_owned(),
                row["arrival"].as_str().unwrap_or("-").to_owned(),
                rational(&row["interarrival"]),
                rational(&row["relative_deadline"]),
                rational(&row["max_jitter"]),
                rational(&row["work_lower"]),
                rational(&row["work_upper"]),
                row["max_jobs"].clone(),
            )
        })
        .collect();
    assert_eq!(
        read,
        vec![
            (
                "Pair".to_owned(),
                "a".to_owned(),
                "periodic".to_owned(),
                whole(4),
                whole(3),
                whole(0),
                whole(1),
                whole(1),
                json!(2)
            ),
            (
                "Pair".to_owned(),
                "b".to_owned(),
                "sporadic".to_owned(),
                whole(6),
                whole(5),
                whole(0),
                whole(2),
                whole(2),
                json!(2)
            ),
        ],
        "{item}"
    );
    // The lowered subject's task-timing rows are the same rows, in order.
    let model_document =
        crate::zone_search::rpc_document_with(&[("fire_a", &["phase"]), ("fire_b", &["phase"])]);
    let body = format!(
        "{}{PAIR}{}",
        crate::timed_world::DENSE,
        sources("Pair", &["a", "b"])
    );
    let world = crate::timed_world::world(&model_document, crate::zone_search::TIMED, &body);
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    let model = world.system();
    let timed = TimedSystem::new(&model, "M", &exec).expect("dense timed model");
    let product = TaskProductSystem::new(timed, "PairFp", &exec).expect("checked task product");
    let plan = product.plan();
    let lowered: Vec<_> = plan
        .task_set
        .tasks()
        .iter()
        .zip(&plan.tasks)
        .map(|(task, slots)| {
            let (kind, interarrival) = match task.arrival() {
                filament_checked::model::task::Arrival::Periodic { period } => {
                    ("periodic", period.fixture_copy())
                }
                filament_checked::model::task::Arrival::Sporadic { min_interarrival } => {
                    ("sporadic", min_interarrival.fixture_copy())
                }
            };
            (
                plan.task_set.name().to_owned(),
                task.name().to_owned(),
                kind,
                interarrival,
                task.deadline().fixture_copy(),
                task.jitter().fixture_copy(),
                match task.wcet() {
                    filament_checked::model::task::Wcet::Single(work) => Some(work.fixture_copy()),
                    filament_checked::model::task::Wcet::Dual { lo, .. } => Some(lo.fixture_copy()),
                },
                slots.max_jobs,
            )
        })
        .collect();
    let exact = crate::zone_support::exact;
    assert_eq!(
        lowered,
        vec![
            (
                "Pair".to_owned(),
                "a".to_owned(),
                "periodic",
                exact(4, 1),
                exact(3, 1),
                exact(0, 1),
                Some(exact(1, 1)),
                2
            ),
            (
                "Pair".to_owned(),
                "b".to_owned(),
                "sporadic",
                exact(6, 1),
                exact(5, 1),
                exact(0, 1),
                Some(exact(2, 1)),
                2
            ),
        ]
    );
    // Without a release the claim is not release-backed: naming EN-6 leaves
    // no candidate.
    let bare = run_bare();
    assert_eq!(bare["request"]["candidates"]["backends"], json!([]));
    assert_eq!(label(&bare), "unsupported", "{bare}");
}

fn run_bare() -> Value {
    run(
        "task-product-bare",
        &[],
        PAIR,
        json!([{"claim": "PairFp", "backend": "en-6"}]),
    )
    .item(0)
}

/// The request remains release-backed even when its checked release cannot
/// occur; its proof uses the source closure rather than fixed-work regions.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-14")]
#[test]
fn an_unreachable_checked_release_proves_with_the_source_certificate() {
    let declarations = format!(
        "taskset N {{ task t periodic 4 ms deadline 4 ms bcet 1 ms wcet 2 ms priority 1 lo; }}\n\
         schedulable NFp on N under fixed_priority;\n\
         pre Blocked using v on M::Call::fire_t {{ self.phase = 3 }}\n{}",
        sources("N", &["t"])
    );
    let run = run(
        "unreachable-task-release",
        &["t"],
        &declarations,
        json!([{"claim":"NFp", "backend":"en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["certificate"]["accepted"], true, "{item}");
    assert_eq!(
        item["certificate"]["task_product"]["time_progress"]["method"],
        "closed-no-release-product/v1",
        "{item}"
    );
    assert!(item["record"].get("task_search").is_none(), "{item}");
    let bare = run_bare();
    assert_eq!(bare["request"]["candidates"]["backends"], json!([]));
    assert_eq!(label(&bare), "unsupported", "{bare}");
}

fn task_set_b_reduced(third: u32) -> String {
    task_set_b(third)
        .replace("taskset B", "taskset BReduced")
        .replace("on B under", "on BReduced under")
        .replace("release B.", "release BReduced.")
        .replace("periodic 4 ms deadline 4 ms", "periodic 6 ms deadline 6 ms")
        .replace(
            "periodic 10 ms deadline 10 ms",
            "periodic 8 ms deadline 8 ms",
        )
}

fn reduced_en7(third: u32, claim: &str) -> Value {
    run(
        &format!("b-reduced-{third}-{claim}-en7"),
        &["t1", "t2", "t3"],
        &task_set_b_reduced(third),
        json!([{"claim": claim, "backend": "en-7"}]),
    )
    .item(0)
}

/// Run the EN-6 task-product symbolic pass under a real value bound and keep
/// its typed stop record. The ordinary CLI parity check below has no borrowed
/// execution-context parameter, so this uses the same checked task subject
/// through EN-6's public bounded API.
fn assert_reduced_en6_value_stop(third: u32, claim: &str) {
    let model_document = crate::zone_search::rpc_document_with(&[
        ("fire_t1", &["phase"]),
        ("fire_t2", &["phase"]),
        ("fire_t3", &["phase"]),
    ]);
    let body = format!("{}{}", crate::timed_world::DENSE, task_set_b_reduced(third));
    let world = crate::timed_world::world(&model_document, crate::zone_search::TIMED, &body);
    let model = world.system();
    let setup_root = crate::route::TestRoot::new();
    let setup_exec = setup_root.exec();
    let timed = TimedSystem::new(&model, "M", &setup_exec).expect("dense timed model");
    let product = TaskProductSystem::new(timed, claim, &setup_exec).expect("checked task product");
    let automaton = TaskAutomaton::new(&product, &setup_exec).expect("checked task automaton");

    let value = ValueLimits {
        integer_bits: 1,
        ..crate::route::value_limits()
    };
    let cancel = Cancel::new();
    let bounded_root = crate::route::TestRoot::with_limits(value, &cancel);
    let mut bounded_exec = bounded_root.exec();
    let stop = explore_task_symbolic(
        &automaton,
        ZoneCheckLimits::default(),
        &mut bounded_exec,
        <fsl_replay::TaskTransitionTemplate as fsl_replay::TaskTransitionTemplateWire>::same_identity,
    )
    .expect_err("the integer-bit limit stops symbolic scaling");
    let SymbolicStop::Stopped(record) = stop else {
        panic!("the bounded EN-6 pass carries its kernel stop: {stop:?}");
    };
    assert_eq!(record.cause, StopCause::ValueLimit, "{record:?}");
    assert_eq!(
        record.setting,
        Some(Setting::ValueIntegerBits.name()),
        "{record:?}"
    );
    assert_eq!(record.bound, Some(1), "{record:?}");
}

fn reduced_en6_native_outcome(third: u32, claim: &str) {
    let item = run(
        &format!("b-reduced-{third}-{claim}-en6"),
        &["t1", "t2", "t3"],
        &task_set_b_reduced(third),
        json!([{"claim": claim, "backend": "en-6"}]),
    )
    .item(0);
    eprintln!(
        "BReduced work {third} {claim} EN6: {}, cause {}",
        label(&item),
        item["record"]["cause"]
    );
    match label(&item) {
        "proved" => {
            assert_eq!(item["certificate"]["accepted"], true, "{item}");
            assert_eq!(label(&item), label(&reduced_en7(third, claim)), "{item}");
        }
        "incomplete" => {
            assert!(item.get("certificate").is_none(), "{item}");
            assert_reduced_en6_value_stop(third, claim);
        }
        other => panic!(
            "EN6 must produce its own accepted proof or native typed limit, got {other}: {item}"
        ),
    }
}

#[trace("TC-3008", "FR-249-AC-8")]
#[test]
fn b_reduced_work_three_fixed_priority_has_a_native_en6_outcome() {
    reduced_en6_native_outcome(3, "BFp");
}

#[trace("TC-3008", "FR-249-AC-8")]
#[test]
fn b_reduced_work_three_edf_has_a_native_en6_outcome() {
    reduced_en6_native_outcome(3, "BEdf");
}

#[trace("TC-3008", "FR-249-AC-8")]
#[test]
fn b_reduced_work_four_edf_has_a_native_en6_outcome() {
    reduced_en6_native_outcome(4, "BEdf");
}

#[trace("TC-3008", "FR-249-AC-8")]
#[test]
fn b_reduced_work_three_fixed_priority_is_schedulable_on_en7() {
    let item = reduced_en7(3, "BFp");
    assert_eq!(label(&item), "proved", "{item}");
}

#[trace("TC-3008", "FR-249-AC-8")]
#[test]
fn b_reduced_work_three_edf_is_schedulable_on_en7() {
    let item = reduced_en7(3, "BEdf");
    assert_eq!(label(&item), "proved", "{item}");
}

#[trace("TC-3008", "FR-249-AC-8")]
#[test]
fn b_reduced_work_four_fixed_priority_agrees() {
    let run = run(
        "b-reduced-4-fixed-priority",
        &["t1", "t2", "t3"],
        &task_set_b_reduced(4),
        json!([
            {"claim": "BFp", "backend": "en-7"},
            {"claim": "BFp", "backend": "en-6"}
        ]),
    );
    let closed = run.item(0);
    let zone = run.item(1);
    assert_eq!(label(&closed), "refuted", "EN-7: {closed}");
    assert_eq!(label(&zone), label(&closed), "EN-6: {zone}");
    assert_eq!(zone["replay"]["reproduced"], true, "{zone}");
}

#[trace("TC-3008", "FR-249-AC-8")]
#[test]
fn b_reduced_work_four_edf_is_schedulable_on_en7() {
    let item = reduced_en7(4, "BEdf");
    assert_eq!(label(&item), "proved", "{item}");
}

#[trace("TC-3008", "FR-249-AC-9")]
#[test]
fn an_unschedulable_set_refutes_with_its_first_missed_deadline() {
    let run = run(
        "task-set-b-miss",
        &["t1", "t2", "t3"],
        &task_set_b(4),
        json!([{"claim": "BFp", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true);
    let counterexample = &item["counterexample"]["counterexample"];
    let loop_steps = counterexample["loop"]
        .as_array()
        .expect("a time-divergent continuation is carried");
    assert!(!loop_steps.is_empty(), "the miss alone is not a refutation");
    let prefix = counterexample["prefix"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let misses: Vec<&Value> = prefix
        .iter()
        .map(|step| &step["transition"])
        .filter(|identity| {
            identity["type"] == "task-transition" && identity["action"] == "deadline-miss"
        })
        .collect();
    let first = misses.first().expect("a deadline-miss step");
    let miss_position = prefix
        .iter()
        .position(|step| {
            let identity = &step["transition"];
            identity["type"] == "task-transition" && identity["action"] == "deadline-miss"
        })
        .expect("the prefix carries the first missed deadline");
    assert_eq!(counterexample["trace_position"], json!(miss_position));
    assert_eq!(misses.len(), 1, "the first miss is latched across the loop");
    let timeline: Vec<_> = prefix
        .iter()
        .map(|step| {
            format!(
                "{}:{}@{}",
                step["transition"]["action"].as_str().unwrap_or("source"),
                step["transition"]["task"].as_str().unwrap_or("-"),
                step["delay"]["numerator"].as_str().unwrap_or("0")
            )
        })
        .collect();
    assert_eq!(first["task"], "t3", "timeline={timeline:?}");
    let completed: Vec<_> = prefix
        .iter()
        .map(|step| &step["transition"])
        .filter(|identity| {
            identity["type"] == "task-transition" && identity["action"] == "complete"
        })
        .map(|identity| identity["task"].as_str().unwrap_or("-"))
        .collect();
    assert_eq!(
        completed.iter().take(2).copied().collect::<Vec<_>>(),
        ["t1", "t2"],
        "the scheduler must stop at t1's completion before source@4, then finish t2 before t3's first miss; timeline={timeline:?}"
    );
    let t1_second_release = prefix
        .iter()
        .position(|step| {
            let identity = &step["transition"];
            identity["type"] == "task-transition"
                && identity["action"] == "activate"
                && identity["task"] == "t1"
                && identity["job"] == 1
        })
        .expect("source@4 releases t1's second job");
    let t2_first_completion = prefix
        .iter()
        .position(|step| {
            let identity = &step["transition"];
            identity["type"] == "task-transition"
                && identity["action"] == "complete"
                && identity["task"] == "t2"
                && identity["job"] == 0
        })
        .expect("t2 completes its first job");
    assert!(
        t2_first_completion < t1_second_release,
        "t2's first job must complete before source@4: {timeline:?}"
    );
    assert_eq!(first["job"], 0);
    assert_eq!(rational(&first["demand"]), whole(4));
    let last_transition = &prefix.last().expect("non-empty counterexample")["transition"];
    assert_eq!(
        last_transition["action"], "activate",
        "timeline={timeline:?}, trace_position={}",
        counterexample["trace_position"]
    );
    assert_eq!(last_transition["task"], "t3");
    assert_eq!(last_transition["job"], 1);
    // Least-delay concretisation: every task activates at 0, so t3's
    // absolute deadline is 10.
    assert_eq!(
        rational(&first["deadline"]),
        whole(10),
        "{}",
        item["counterexample"]
    );
    let loop_delay_sum: i64 = loop_steps
        .iter()
        .map(|step| {
            assert_eq!(rational(&step["delay"]).1, "1");
            rational(&step["delay"])
                .0
                .parse::<i64>()
                .expect("fixture delays are exact integers")
        })
        .sum();
    assert_eq!(loop_delay_sum, 60, "the queue repeats after 60 ms");
    assert!(loop_steps.iter().all(|step| {
        let identity = &step["transition"];
        identity["type"] != "task-transition" || identity["action"] != "deadline-miss"
    }));
    // The earliest miss of the product, whatever order the search explores:
    // declaring the sources in reverse reports the same miss.
    let reversed = format!(
        "{}{}",
        task_set_b(4).split("post Fire_").next().unwrap_or_default(),
        sources("B", &["t3", "t2", "t1"])
    );
    let again = self::run(
        "task-set-b-miss-reversed",
        &["t3", "t2", "t1"],
        &reversed,
        json!([{"claim": "BFp", "backend": "en-6"}]),
    )
    .item(0);
    let again_counterexample = &again["counterexample"]["counterexample"];
    let miss = again_counterexample["prefix"]
        .as_array()
        .and_then(|prefix| {
            prefix
                .iter()
                .map(|step| step["transition"].clone())
                .find(|identity| identity["action"] == "deadline-miss")
        })
        .unwrap_or(Value::Null);
    assert_eq!((&miss["task"], &miss["job"]), (&json!("t3"), &json!(0)));
    assert_eq!(rational(&miss["deadline"]), whole(10), "{again}");
    let reversed_loop: i64 = again_counterexample["loop"]
        .as_array()
        .expect("reversed declarations retain the loop")
        .iter()
        .map(|step| {
            assert_eq!(rational(&step["delay"]).1, "1");
            rational(&step["delay"])
                .0
                .parse::<i64>()
                .expect("fixture delays are exact integers")
        })
        .sum();
    assert_eq!(reversed_loop, loop_delay_sum);
}

/// FR-249-AC-11/FR-237: a one-shot release settles through a replayed
/// positive-delay terminal-stutter loop after the missed job completes.
#[trace("TC-704", "FR-249-AC-11", "FR-940-AC-61")]
#[trace("FSpec-FR-181-AC-21")]
#[test]
fn one_shot_miss_refutes_with_terminal_stutter_replay() {
    let run = run_once(
        "task-product-terminal-stutter",
        json!([{"claim": "OnceFp", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
    let counterexample = &item["counterexample"]["counterexample"];
    let prefix = counterexample["prefix"].as_array().expect("prefix");
    let mut reference_steps = 0;
    for step in prefix {
        let transition = &step["transition"];
        for source in [
            transition,
            &transition["release"],
            &transition["source_transition"],
        ] {
            if source["type"] == "transition" {
                reference_steps += 1;
                assert_eq!(
                    source["receiver"]["object_type"],
                    json!({"owner_effective_type": null, "original": {
                        "package": "test/timed", "node": "ix://test/timed/Call"}}),
                    "{source}"
                );
            }
        }
    }
    assert!(
        reference_steps > 0,
        "the replayed task prefix contains its source release"
    );
    assert_eq!(
        prefix.last().expect("completion step")["transition"]["action"],
        "complete"
    );
    assert_eq!(counterexample["trace_position"], 2);
    let looped = counterexample["loop"].as_array().expect("terminal loop");
    assert_eq!(looped.len(), 1);
    assert_eq!(looped[0]["transition"]["type"], "terminal-stutter");
    assert!(
        rational(&looped[0]["delay"])
            .0
            .parse::<i64>()
            .unwrap_or_default()
            > 0
    );
}

const BAD_SET: &str =
    "taskset Bad { task command periodic 4 ms deadline 1 ms bcet 2 ms wcet 2 ms priority 1 lo; }\n\
     schedulable BadFp on Bad under fixed_priority;\n";

/// FR-249-AC-2: a periodic overrun (period 4, deadline 1, wcet 2) misses in
/// every period, so the product closes a positive-delay lasso and the miss
/// settles `refuted` with that replayed loop, never a bare prefix.
#[trace("FR-249-AC-2")]
#[test]
fn a_periodic_overrun_settles_refuted_with_its_replayed_lasso() {
    let declarations = format!("{BAD_SET}{}", sources("Bad", &["command"]));
    let run = run(
        "task-product-periodic-overrun",
        &["command"],
        &declarations,
        json!([{"claim": "BadFp", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    let counterexample = &item["counterexample"]["counterexample"];
    assert!(
        counterexample["loop"]
            .as_array()
            .is_some_and(|steps| !steps.is_empty()),
        "the refutation carries its lasso: {item}"
    );
    assert!(
        counterexample["prefix"]
            .as_array()
            .is_some_and(|steps| steps
                .iter()
                .any(|step| step["transition"]["action"] == "deadline-miss")),
        "{item}"
    );
}

/// FR-246-AC-5, FR-075-AC-23, FR-962-AC-6: a release makes the `schedulable`
/// claim release-backed, so EN-6 matches it; unnamed, the `[en-6, en-7]`
/// tie narrows to EN-7 and never settles `ambiguous-backend`.
#[trace("TC-3009", "FR-246-AC-5")]
#[trace("TC-3009", "FR-075-AC-23")]
#[trace("TC-3009", "FR-962-AC-6")]
#[test]
fn a_release_backed_claim_routes_to_en_6_only_when_named() {
    let backed = format!("{PAIR}{}", sources("Pair", &["a", "b"]));
    let items = json!([{"claim": "PairFp"}, {"claim": "PairFp", "backend": "en-6", "temporal": {"limits": {"max_check_work": crate::task_product_producer::TASK_PRODUCT_CORRECTNESS_WORK_BOUND}}}]);
    let with = run("release-backed", &["a", "b"], &backed, items.clone());
    assert_eq!(with.exit, 0, "{}", with.document());
    let unnamed = with.item(0);
    assert_eq!(
        unnamed["request"]["candidates"]["backends"],
        json!(["en-7"])
    );
    assert_eq!(
        unnamed["record"]["basis"]["type"], "closed-form",
        "{unnamed}"
    );
    assert_eq!(
        with.item(1)["request"]["candidates"]["backends"],
        json!(["en-6"])
    );
    let without = run("not-release-backed", &[], PAIR, items);
    assert_eq!(
        without.item(0)["request"]["candidates"]["backends"],
        json!(["en-7"])
    );
    assert_eq!(label(&without.item(1)), "unsupported");
}

/// FR-246-AC-5: releases back schedulable claims, never response claims.
#[trace("TC-3009", "FR-246-AC-5", "FR-075-AC-23")]
#[test]
fn a_release_does_not_make_a_response_claim_release_backed() {
    let declarations = format!(
        "{PAIR}{}response PairAResponse on Pair.a <= 3 ms under fixed_priority;\n",
        sources("Pair", &["a"])
    );
    let run = run(
        "release-does-not-back-response",
        &["a", "b"],
        &declarations,
        json!([{"claim": "PairAResponse", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(
        item["request"]["candidates"]["backends"],
        json!([]),
        "{item}"
    );
    assert_eq!(label(&item), "unsupported", "{item}");
}

/// A caller registering only EN-6 still resolves an unnamed release-backed
/// claim in that provider's bounded mode, including default request items.
#[trace("TC-3009", "FR-246-AC-5", "FR-075-AC-23")]
#[test]
fn an_en6_only_registry_keeps_unnamed_schedule_requests_bounded() {
    use filament_checked::model::capability::Capability;
    use fsl_analyze::analyze::document::{
        resolve_items, ItemSelection, ResolvedItem, SubjectSelection,
    };
    use fsl_analyze::analyze::DeadlineSupply;
    use fsl_analyze::analyze::{AnalyzeLimits, Engines, SubjectBinding};
    use fsl_route::request::ExtentClassification;

    let model =
        crate::zone_search::rpc_document_with(&[("fire_a", &["phase"]), ("fire_b", &["phase"])]);
    let body = format!(
        "{}{PAIR}{}",
        crate::timed_world::DENSE,
        sources("Pair", &["a", "b"])
    );
    let world = crate::timed_world::world(&model, crate::zone_search::TIMED, &body);
    let request = world.request();
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: request.packages,
        snapshots: request.snapshots,
        initial: request.initial,
        universes: request.universes,
    };
    let engines = Engines::fsl().expect("linked manifests");
    let en6 = engines
        .registrations()
        .find(|descriptor| descriptor.id().as_str() == "en-6")
        .expect("EN-6 is registered");
    assert!(en6
        .advertises()
        .any(|pair| pair == (Capability::Schedulability, fsl_route::Mode::Bounded)));
    let mut registry = fsl_route::Registry::new();
    registry
        .register(en6.clone())
        .expect("the real EN-6 descriptor");
    let selections = vec![ItemSelection {
        claim: Some("PairFp".to_owned()),
        ..ItemSelection::default()
    }];
    let named = vec![ItemSelection {
        claim: Some("PairFp".to_owned()),
        backend: Some("en-6".to_owned()),
        ..ItemSelection::default()
    }];
    for (selections, backend_named) in [
        (Some(selections.as_slice()), false),
        (Some(named.as_slice()), true),
        (None, false),
    ] {
        let resolved = resolve_items(
            &world.package,
            &SubjectSelection::default(),
            selections,
            &registry,
            &[world.package.checker_record().source().clone()],
            &binding,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &mut crate::route::TestRoot::new().exec(),
        );
        let claims: Vec<_> = resolved
            .iter()
            .filter_map(|item| match item {
                ResolvedItem::Claim(claim) if claim.claim_name == "PairFp" => Some(claim),
                _ => None,
            })
            .collect();
        assert_eq!(claims.len(), 1, "one resolved schedule claim");
        let item = &claims[0].item;
        assert_eq!(item.extent, ExtentClassification::Bounded);
        assert_eq!(item.candidates.len(), 1);
        assert_eq!(item.candidates[0].id().as_str(), "en-6");
        assert_eq!(item.backend.is_some(), backend_named);
    }
}

/// FR-249-AC-4: a mixed-criticality product with unequal budgets is outside
/// the exact gate, so it never settles `proved`.
#[trace("TC-704", "FR-249-AC-4")]
#[test]
fn an_unequal_budget_product_never_proves() {
    let declarations = format!(
        "taskset Mixed {{ task h periodic 10 ms deadline 10 ms bcet 3 ms wcet 2 ms priority 1 hi wcet_hi 3 ms; }}\n\
         schedulable MixedFp on Mixed under fixed_priority;\n{}",
        sources("Mixed", &["h"])
    );
    let run = run(
        "task-product-unequal-budgets",
        &["h"],
        &declarations,
        json!([{"claim": "MixedFp", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_ne!(label(&item), "proved", "{item}");
}

/// FR-249-AC-11's `Once` model: a `time dense` model whose one operation `go`
/// is enabled until it fires, releasing the one-shot task `s` whose demand
/// exceeds its deadline.
fn run_once(name: &str, items: Value) -> Run {
    use crate::timed_world::{document, unit_text, PACKAGE};
    let body = once_body();
    let ws = Workspace::new(name);
    analyze(&request_over(
        &ws,
        &unit_text(PACKAGE, crate::zone_search::TIMED, &body),
        &document(&[], &[("go", &["phase"])]),
        &[rpc_snapshot()],
        json!({"items": items}),
    ))
}

pub(crate) fn once_body() -> String {
    use crate::timed_world::DENSE;
    format!(
        "{DENSE}\
         pre GoReady using v on M::Call::go {{ self.phase = 0 }}\n\
         post GoFired using v on M::Call::go {{ self.phase = 1 }}\n\
         taskset Once {{ task s sporadic 10 ms deadline 2 ms bcet 3 ms wcet 3 ms priority 1 lo; }}\n\
         release Once.s on M::Call::go;\n\
         schedulable OnceFp on Once under fixed_priority;\n"
    )
}

/// FSpec FR-331: the `task_search` evidence EN-6 writes is read, unchanged, by
/// the planner's result-entry reader (state keys are unpadded base64url).
#[trace("TC-704", "FR-249-AC-12")]
#[test]
fn the_written_task_search_evidence_round_trips_through_the_planner_reader() {
    let declarations = format!(
        "taskset Over {{ task t periodic 1 ms deadline 1 ms bcet 2 ms wcet 2 ms priority 1 lo; }}\n\
         schedulable OverFp on Over under fixed_priority;\n{}",
        sources("Over", &["t"])
    );
    let run = run(
        "task-product-queue-evidence-round-trip",
        &["t"],
        &declarations,
        json!([{"claim": "OverFp", "backend": "en-6"}]),
    );
    let item = run.item(0);
    let record = &item["record"];
    assert!(record["task_search"].is_object(), "{item}");
    let read = fsl_replay::planner::read_result_entry(
        &planner_entry(record),
        0,
        fsl_replay::planner::ProviderParty::FirstParty,
        &fsl_replay_base::test_support::FixtureContext::new().exec(),
    )
    .expect("the bounded planner entry read completes")
    .unwrap_or_else(|refusal| panic!("the planner reader refused {refusal:?}: {item}"));
    let evidence = read.task_search.expect("the evidence is retained");
    assert_eq!(
        evidence.nodes.len(),
        record["task_search"]["nodes"]
            .as_array()
            .map_or(0, Vec::len)
    );
    assert!(evidence
        .frontier
        .iter()
        .any(|row| row.reason == "unresolved-choice"));
}
/// FSpec FR-331: a stop at a full job queue settles `incomplete` with
/// `bounded-search-incomplete{reason: unresolved-dynamics}` and `task_search`
/// evidence that carries no limit and an `unresolved-choice` frontier row.
#[trace("TC-704", "FR-249-AC-5")]
#[test]
fn a_queue_overflow_stop_settles_unresolved_dynamics_with_task_search_evidence() {
    let declarations = format!(
        "taskset Over {{ task t periodic 1 ms deadline 1 ms bcet 2 ms wcet 2 ms priority 1 lo; }}\n\
         schedulable OverFp on Over under fixed_priority;\n{}",
        sources("Over", &["t"])
    );
    let run = run(
        "task-product-queue-overflow",
        &["t"],
        &declarations,
        json!([{"claim": "OverFp", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    assert_eq!(item["counterexample"], Value::Null, "{item}");
    let cause = &item["record"]["cause"];
    assert_eq!(cause["kind"], "bounded-search-incomplete", "{item}");
    assert_eq!(cause["reason"], "unresolved-dynamics", "{item}");
    let evidence = &item["record"]["task_search"];
    assert_eq!(evidence["type"], "task-search-frontier", "{item}");
    assert!(evidence.get("limit").is_none(), "{item}");
    assert!(
        evidence["frontier"]
            .as_array()
            .is_some_and(|rows| rows.iter().any(|row| row["reason"] == "unresolved-choice")),
        "{item}"
    );
    let read = fsl_replay::planner::read_result_entry(
        &planner_entry(&item["record"]),
        0,
        fsl_replay::planner::ProviderParty::FirstParty,
        &fsl_replay_base::test_support::FixtureContext::new().exec(),
    )
    .expect("the bounded planner entry read completes")
    .unwrap_or_else(|refusal| panic!("the planner reader refused {refusal:?}: {item}"));
    let found = read.task_search.expect("the evidence is retained");
    assert!(found.stop.is_none());
    assert_eq!(
        found.nodes.len(),
        evidence["nodes"].as_array().map_or(0, Vec::len),
        "the planner reader preserves every task-search node: {item}"
    );
    assert!(
        found
            .frontier
            .iter()
            .any(|row| row.reason == "unresolved-choice"),
        "the planner reader preserves the unresolved frontier: {item}"
    );
}

/// The FSpec FR-331 result entry of an analyze item `record`: its cause under
/// the entry's `type` spelling and its `task_search` member as written.
fn planner_entry(record: &Value) -> Value {
    let mut cause = record["cause"].clone();
    let kind = cause
        .as_object_mut()
        .and_then(|members| members.remove("kind"))
        .expect("the cause names its kind");
    cause["type"] = kind;
    json!({
        "request_index": 0,
        "backend": record["backend"],
        "kind": "schedulability",
        "result": "incomplete",
        "cause": cause,
        "task_search": record["task_search"],
    })
}

/// FR-249-AC-12: `task_product.max_steps` bounds the concrete search. Stopped
/// before it reaches the miss, the item runs on to the symbolic pass, which
/// certifies nothing for an unschedulable set, and settles the reached limit
/// with its open frontier.
#[trace("TC-704", "FR-249-AC-12")]
#[test]
fn a_task_product_step_bound_stops_the_concrete_search() {
    let request = request_for(
        "task-product-step-bound",
        &["t1", "t2", "t3"],
        &task_set_b(4),
        json!([{"claim": "BFp", "backend": "en-6"}]),
    );
    let run = analyze_under(&request, &[(Setting::TaskProductMaxWork, 16)]);
    let item = run.item(0);
    assert_eq!(run.exit, 22, "{item}");
    assert_eq!(label(&item), "incomplete", "{item}");
    assert_eq!(item["counterexample"], Value::Null, "{item}");
    let record = &item["record"];
    assert_eq!(record["cause"]["kind"], "limit-reached", "{item}");
    assert_eq!(record["cause"]["limit"], "max_steps", "{item}");
    assert_eq!(record["cause"]["setting"], "task_product.max_steps");
    assert_eq!(record["cause"]["value"], 16, "{item}");
    assert_eq!(item["accounting"]["limits"]["max_steps"], 16, "{item}");
    assert!(item["accounting"]["reached"]
        .as_array()
        .expect("the reached limit is accounted")
        .iter()
        .any(|name| name == "max_steps"));
    let evidence = fsl_replay::planner::read_result_entry(
        &planner_entry(record),
        0,
        fsl_replay::planner::ProviderParty::FirstParty,
        &fsl_replay_base::test_support::FixtureContext::new().exec(),
    )
    .expect("the bounded planner entry read completes")
    .unwrap_or_else(|refusal| panic!("the planner reader refused {refusal:?}: {item}"))
    .task_search
    .expect("the open frontier is written");
    assert!(evidence
        .frontier
        .iter()
        .any(|row| row.reason == "work-limit"));
    assert_eq!(evidence.stop.expect("the reached limit").bound, Some(16));
}

/// FR-249-AC-12: the step bound limits only the concrete search, so a
/// schedulable set stopped by it still proves from the symbolic pass.
#[trace("TC-704", "FR-249-AC-12")]
#[test]
fn a_task_product_over_its_step_bound_still_proves() {
    let declarations = format!("{PAIR}{}", sources("Pair", &["a", "b"]));
    let request = request_for(
        "task-product-step-bound-proved",
        &["a", "b"],
        &declarations,
        json!([{"claim": "PairFp", "backend": "en-6", "temporal": {"limits": {"max_check_work": crate::task_product_producer::TASK_PRODUCT_CORRECTNESS_WORK_BOUND}}}]),
    );
    let run = analyze_under(&request, &[(Setting::TaskProductMaxWork, 1)]);
    let item = run.item(0);
    assert_eq!(run.exit, 0, "{item}");
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["certificate"]["accepted"], true, "{item}");
    assert!(item["accounting"]["reached"]
        .as_array()
        .expect("the concrete search's bound is accounted")
        .iter()
        .any(|name| name == "max_steps"));
}

/// FR-249-AC-20: two states after a miss that differ only in a sporadic
/// task's time since arrival are both kept, so the loop from the earliest
/// miss closes.
#[trace("TC-704", "FR-249-AC-20")]
#[test]
fn a_loop_after_a_miss_closes_on_exact_arrival_times() {
    use crate::timed_world::{document, unit_text, DENSE, PACKAGE};
    let body = format!(
        "{DENSE}\
         pre FirstReady using v on M::Call::go0 {{ not self.late and self.c <= 0 ms }}\n\
         post FirstDone using v on M::Call::go0 {{ self.late }}\n\
         pre TickReady using v on M::Call::tick {{ self.c >= 5 ms }}\n\
         post Ticked using v on M::Call::tick {{ self.c = 0 ms and self.inflight }}\n\
         pre SecondReady using v on M::Call::go1 {{ self.inflight and self.c = 1 ms }}\n\
         post SecondDone using v on M::Call::go1 {{ not self.inflight }}\n\
         time invariant Cycle when {{ true }} {{ self.c <= 5 ms }}\n\
         time invariant Start when {{ not self.late }} {{ self.c <= 0 ms }}\n\
         taskset S {{ task a sporadic 2 ms deadline 1 ms bcet 2 ms wcet 2 ms priority 1 lo; }}\n\
         release S.a on M::Call::go0;\n\
         release S.a on M::Call::go1;\n\
         schedulable SFp on S under fixed_priority;\n"
    );
    let ws = Workspace::new("task-product-loop-after-miss");
    let run = analyze(&request_over(
        &ws,
        &unit_text(PACKAGE, crate::zone_search::TIMED, &body),
        &document(
            &["c"],
            &[
                ("go0", &["late"]),
                ("tick", &["inflight", "c"]),
                ("go1", &["inflight"]),
            ],
        ),
        &[rpc_snapshot()],
        json!({"items": [{"claim": "SFp", "backend": "en-6"}]}),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
    let miss = item["counterexample"]["counterexample"]["prefix"]
        .as_array()
        .expect("a finite prefix")
        .iter()
        .map(|step| &step["transition"])
        .find(|identity| identity["action"] == "deadline-miss")
        .expect("a deadline-miss step");
    assert_eq!(miss["job"], 0, "{item}");
    assert_eq!(miss["deadline"]["numerator"], "1", "{item}");
}

/// FR-249: a closed task-product search with no accepted FR-418 certificate
/// settles `incomplete` with `bounded-search-incomplete{reason:
/// certificate-unchecked}` and no `task_search` evidence, never a limit.
#[trace("TC-704", "FR-249-AC-8")]
#[test]
fn a_closed_search_without_a_certificate_settles_certificate_unchecked() {
    let declarations = format!(
        "taskset Calm {{ task t periodic 10 ms deadline 10 ms bcet 1 ms wcet 1 ms priority 1 hi wcet_hi 1 ms; }}\n\
         mode Calm hi on M::Call::fire_t;\n\
         schedulable CalmFp on Calm under fixed_priority;\n{}",
        sources("Calm", &["t"])
    );
    let run = run(
        "task-product-certificate-unchecked",
        &["t"],
        &declarations,
        json!([{"claim": "CalmFp", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    let cause = &item["record"]["cause"];
    assert_eq!(cause["kind"], "bounded-search-incomplete", "{item}");
    assert_eq!(cause["reason"], "certificate-unchecked", "{item}");
    assert!(item["record"].get("task_search").is_none(), "{item}");
    let mut entry = planner_entry(&item["record"]);
    entry.as_object_mut().expect("entry").remove("task_search");
    let read = fsl_replay::planner::read_result_entry(
        &entry,
        0,
        fsl_replay::planner::ProviderParty::FirstParty,
        &fsl_replay_base::test_support::FixtureContext::new().exec(),
    )
    .expect("the bounded planner entry read completes")
    .unwrap_or_else(|refusal| panic!("the planner reader refused {refusal:?}: {item}"));
    assert!(read.task_search.is_none());
}

/// FR-418-AC-21: a dual-WCET set with a mode switch (equal budgets, so the
/// product closes) has no certificate the checker can check: it settles
/// `incomplete` / `certificate-unchecked`, never `proved`, with no
/// certificate member.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-21")]
#[test]
fn a_dual_wcet_mode_switch_set_settles_certificate_unchecked() {
    let declarations = format!(
        "taskset Calm {{ task t periodic 10 ms deadline 10 ms bcet 1 ms wcet 1 ms priority 1 hi wcet_hi 1 ms; }}\n\
         mode Calm hi on M::Call::fire_t;\n\
         schedulable CalmFp on Calm under fixed_priority;\n{}",
        sources("Calm", &["t"])
    );
    let run = run(
        "task-product-dual-wcet-mode",
        &["t"],
        &declarations,
        json!([{"claim": "CalmFp", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    assert_eq!(
        item["record"]["cause"],
        json!({"kind": "bounded-search-incomplete", "reason": "certificate-unchecked"}),
        "{item}"
    );
    assert!(item.get("certificate").is_none(), "{item}");
}

/// FR-418: the fixed-work single task that the dual-WCET set above shares its
/// shape with proves through an accepted certificate, and the item carries
/// FR-621's `certificate` members with the `task_product` part beside them.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-20")]
#[test]
#[trace("FR-621-AC-37", "FSpec-FR-331-AC-85")]
fn a_fixed_work_single_task_set_proves_with_its_accepted_certificate() {
    let declarations = format!(
        "taskset Calm {{ task t periodic 10 ms deadline 10 ms bcet 1 ms wcet 1 ms priority 1 lo; }}\n\
         schedulable CalmFp on Calm under fixed_priority;\n{}",
        sources("Calm", &["t"])
    );
    let run = run(
        "task-product-calm-proved",
        &["t"],
        &declarations,
        json!([{"claim": "CalmFp", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    let certificate = item["certificate"].as_object().expect("a certificate");
    let mut members: Vec<_> = certificate.keys().map(String::as_str).collect();
    members.sort_unstable();
    assert_eq!(
        members,
        ["accepted", "checker", "identity", "task_product"],
        "{item}"
    );
    assert_eq!(certificate["accepted"], true);
}

/// FR-418: a concrete refutation bypasses the symbolic pass and carries its
/// replayed counterexample.
#[trace("FSpec-TC-371")]
#[test]
fn a_refutable_set_refutes_before_the_symbolic_pass() {
    let run = run(
        "task-product-refutable-through-symbolic-pass",
        &["command"],
        &format!("{BAD_SET}{}", sources("Bad", &["command"])),
        json!([{"claim": "BadFp", "backend": "en-6"}]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

/// One task of period 2, worst-case execution time 1 and deadline 2, with its
/// release, so EN-6 runs the task-product pass.
fn one_task(name: &str, items: Value) -> std::path::PathBuf {
    let declarations = format!(
        "taskset One {{ task t periodic 2 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo; }}\n\
         schedulable OneFp on One under fixed_priority;\n{}",
        sources("One", &["t"])
    );
    request_for(name, &["t"], &declarations, items)
}

fn assert_symbolic_stop(item: &Value, limit: &str, value: u64) {
    assert_eq!(label(item), "incomplete", "{item}");
    let cause = &item["record"]["cause"];
    assert_eq!(cause["kind"], "limit-reached", "{item}");
    assert_eq!(cause["limit"], limit, "{item}");
    assert_eq!(cause["value"], json!(value), "{item}");
    assert_eq!(cause["setting"], format!("zone_check.{limit}"), "{item}");
    assert!(item.get("certificate").is_none(), "{item}");
}

/// FR-239-AC-9: `analyze` accepts `--limit zone_check.max_symbolic_states=2`
/// and the bound stops the task product, whose quotient holds more than two
/// symbolic states: no job, a released job and a running job differ.
#[trace("FR-239-AC-9")]
#[test]
fn a_caller_symbolic_state_bound_stops_the_task_product() {
    let request = one_task(
        "task-product-caller-states",
        json!([{"claim": "OneFp", "backend": "en-6"}]),
    );
    let run = analyze_under(&request, &[(Setting::ZoneCheckMaxSymbolicStates, 2)]);
    assert_symbolic_stop(&run.item(0), "max_symbolic_states", 2);
    assert_eq!(run.exit, 22);
}

/// FR-239 "Budget sources": an item's own `max_states` and `max_transitions`
/// bound the task product's symbolic states and edges, named as those bounds.
#[trace("FR-239-AC-9")]
#[test]
fn an_item_states_the_task_product_symbolic_bounds() {
    for (member, limit) in [
        ("max_states", "max_symbolic_states"),
        ("max_transitions", "max_symbolic_transitions"),
    ] {
        let request = one_task(
            &format!("task-product-item-{member}"),
            json!([{"claim": "OneFp", "backend": "en-6", "temporal": {"limits": {member: 1}}}]),
        );
        let run = analyze(&request);
        assert_symbolic_stop(&run.item(0), limit, 1);
    }
}

/// FR-255 "Two sources of one bound": an item member and the caller's setting
/// for the same bound are refused before any item runs.
#[trace("FR-239-AC-9")]
#[test]
fn a_symbolic_bound_stated_twice_is_refused() {
    let request = one_task(
        "task-product-twice",
        json!([{"claim": "OneFp", "backend": "en-6", "temporal": {"limits": {"max_states": 5}}}]),
    );
    let run = analyze_under(&request, &[(Setting::ZoneCheckMaxSymbolicStates, 2)]);
    assert_eq!(run.exit, 20);
}

/// FR-418-AC-20: with `zone_check.max_check_work` below the work the check
/// needs the item settles `incomplete` / `limit-reached` naming `max_check_work`
/// and its setting, never `proved`.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-20")]
#[test]
#[trace("FR-621-AC-37", "FSpec-FR-331-AC-85")]
fn a_small_max_check_work_settles_limit_reached() {
    let declarations = format!(
        "taskset Calm {{ task t periodic 10 ms deadline 10 ms bcet 1 ms wcet 1 ms priority 1 lo; }}\n\
         schedulable CalmFp on Calm under fixed_priority;\n{}",
        sources("Calm", &["t"])
    );
    let run = run(
        "task-product-check-work",
        &["t"],
        &declarations,
        json!([{
            "claim": "CalmFp",
            "backend": "en-6",
            "temporal": {"limits": {"max_check_work": 3}}
        }]),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "incomplete", "{item}");
    let cause = &item["record"]["cause"];
    assert_eq!(cause["kind"], "limit-reached", "{item}");
    assert_eq!(cause["limit"], "max_check_work", "{item}");
    assert_eq!(cause["setting"], "zone_check.max_check_work", "{item}");
    assert!(item.get("certificate").is_none(), "{item}");
    assert_eq!(item["accounting"]["limits"]["max_check_work"], 3);
    assert!(item["accounting"]["reached"]
        .as_array()
        .expect("actual checker stop")
        .iter()
        .any(|name| name == "max_check_work"));
}

/// FR-239 "Budget sources": the caller's `zone_check.max_check_work` bounds
/// the task product's pass.
#[trace("FR-239-AC-9")]
#[test]
fn a_caller_work_bound_stops_the_task_product() {
    let request = one_task(
        "task-product-caller-work",
        json!([{"claim": "OneFp", "backend": "en-6"}]),
    );
    let run = analyze_under(&request, &[(Setting::ZoneCheckMaxCheckWork, 2)]);
    assert_symbolic_stop(&run.item(0), "max_check_work", 2);
    assert_eq!(run.exit, 22);
}

/// FSpec FR-418-AC-20: a zone byte bound the proof pass reaches is named with
/// its value and setting.
#[trace("FSpec-TC-371", "FSpec-FR-418-AC-20")]
#[test]
fn a_small_zone_byte_bound_names_itself() {
    let request = one_task(
        "task-product-zone-bytes",
        json!([{"claim": "OneFp", "backend": "en-6"}]),
    );
    let run = analyze_under(&request, &[(Setting::ZoneCheckMaxZoneBytes, 64)]);
    let item = run.item(0);
    assert_symbolic_stop(&item, "max_zone_bytes", 64);
    assert!(item["accounting"]["reached"]
        .as_array()
        .expect("the reached limit is accounted")
        .iter()
        .any(|name| name == "max_zone_bytes"));
    assert_eq!(run.exit, 22);
}
