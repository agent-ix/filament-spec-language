// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-246 (TC-701): S3 checks a unit's task sets and the claims over them,
//! converts every time value exactly into the task set's unit (FSpec FR-142),
//! refuses each defect with its code at its span, and reports every defect in
//! a fixed order. Run over TC-458's `ConfigVersion` fixture package
//! (`crate::model_operations`).

use filament_checked::model::task::{ScheduleClaim, SchedulingPolicy, Wcet};
use filament_exact::{Integer, Rational};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckCause, TaskSetDefect, TemporalCause, TimedConstruct};
use ix_trace_rs::trace;
use serde_json::json;

use crate::model_operations::{
    admit_and_assemble_with_body, admit_and_assemble_with_profiles,
    attempt_update_modifies_version_number, config_unit_with_profiles, config_version_document,
};

const PROFILES: &str = "profile t = \"filament.temporal.complete/v1\";\n";

const UNITS: &str = "dimension Time;\n\
     dimension Length;\n\
     unit s : Time = rational(1, 1);\n\
     unit ms : Time = rational(1, 1000) * s;\n\
     unit us : Time = rational(1, 1000000) * s;\n\
     unit m : Length = rational(1, 1);\n";

/// ADR-026 section 12's `Ctl`, `(C, T = D)` of `(1, 4)`, `(2, 6)` and
/// `(5, 12)` ms, priorities by period.
fn ctl(third_wcet: u32) -> String {
    format!(
        "taskset Ctl {{\n\
         task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
         task b periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
         task c periodic 12 ms deadline 12 ms wcet {third_wcet} ms priority 3 lo;\n\
         }}\n"
    )
}

fn document() -> Vec<u8> {
    config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    )
}

fn unit_text(declarations: &str) -> String {
    format!("{UNITS}{declarations}")
}

fn check(
    declarations: &str,
) -> Result<SourceCheckedGraph, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    admit_and_assemble_with_profiles(&document(), PROFILES, &unit_text(declarations))
        .expect("S2 keeps the task-set forms")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
}

fn checked(declarations: &str) -> SourceCheckedGraph {
    check(declarations).unwrap_or_else(|refusals| panic!("{declarations}: {refusals:?}"))
}

/// One reported refusal: its code, cause, the names it carries and the text
/// of its span.
#[derive(Debug, Eq, PartialEq)]
struct Reported {
    code: Code,
    cause: &'static str,
    names: Vec<String>,
    at: String,
}

fn reported(declarations: &str) -> Vec<Reported> {
    let text = config_unit_with_profiles(&document(), PROFILES, &unit_text(declarations)).0;
    check(declarations)
        .expect_err("S3 refuses")
        .iter()
        .map(|refusal| {
            let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
                panic!("a temporal refusal: {refusal:?}");
            };
            let span = cause.span();
            let names = match &**cause {
                TemporalCause::InvalidTaskSet {
                    task_set, tasks, ..
                } if tasks.is_empty() => vec![task_set.clone()],
                TemporalCause::InvalidTaskSet { tasks, .. } => tasks.clone(),
                TemporalCause::DuplicateTask { task, .. } => vec![task.clone()],
                TemporalCause::UnknownResponseTask { task, .. } => vec![task.clone()],
                _ => Vec::new(),
            };
            Reported {
                code: cause.code(),
                cause: cause.tag(),
                names,
                at: text[span.start..span.end].to_owned(),
            }
        })
        .collect()
}

fn invalid(names: &[&str], at: &str) -> Reported {
    Reported {
        code: Code::InvalidTimedModel,
        cause: "invalid-task-set",
        names: names.iter().map(|name| (*name).to_owned()).collect(),
        at: at.to_owned(),
    }
}

fn int(value: i64) -> Rational {
    crate::kernel::whole(Integer::from(value))
}

/// FR-246-AC-1 (the check and routing halves; identity needs FR-454's node,
/// which the checked-package model has no form for yet): `Ctl` checks, and its
/// two claims check with their policies and the `schedulability` kind.
#[trace("TC-701")]
#[test]
fn ctl_checks_and_its_claims_carry_the_schedulability_kind() {
    let graph = checked(&format!(
        "{}schedulable CtlFp on Ctl under fixed_priority;\nschedulable CtlEdf on Ctl under edf;\n",
        ctl(5)
    ));
    let sets = graph.checked().task_sets();
    let [set] = sets.task_sets() else {
        panic!("one task set: {:?}", sets.task_sets());
    };
    assert_eq!(set.name(), "Ctl");
    assert_eq!(set.unit(), Some("ms"));
    let [a, b, c] = set.tasks() else {
        panic!("three tasks");
    };
    assert_eq!(
        (a.priority(), b.priority(), c.priority()),
        (Some(1), Some(2), Some(3))
    );
    assert_eq!(*c.wcet(), Wcet::Single(int(5)));
    assert_eq!(*c.bcet(), int(0));
    assert_eq!(*c.deadline(), int(12));
    assert_eq!(*c.jitter(), int(0));
    let [fp, edf] = sets.claims() else {
        panic!("two claims: {:?}", sets.claims());
    };
    assert_eq!(fp.name(), "CtlFp");
    assert_eq!(
        *fp.claim(),
        ScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority)
    );
    assert_eq!(
        *edf.claim(),
        ScheduleClaim::Schedulable(SchedulingPolicy::Edf)
    );
    for claim in [fp, edf] {
        assert_eq!(
            fsl_semantics::check::schedule_claim_requirements(claim).kind(),
            filament_checked::model::capability::Capability::Schedulability
        );
        assert!(matches!(
            fsl_semantics::check::schedule_claim_requirements(claim).extent(),
            fsl_semantics::family::ClaimExtent::Bounded
        ));
    }
}

#[trace("TC-704", "FSpec-FR-419-AC-6")]
#[test]
fn fixed_work_requires_bcet_to_equal_the_applicable_budget() {
    let graph = checked(
        "taskset Ctl {\n\
         task lo periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms lo;\n\
         task hi periodic 4 ms deadline 4 ms bcet 2 ms wcet 2 ms hi wcet_hi 2 ms;\n\
         task variable periodic 4 ms deadline 4 ms bcet 1 ms wcet 2 ms lo;\n\
         }\n",
    );
    let [lo, hi, variable] = graph.checked().task_sets().task_sets()[0].tasks() else {
        panic!("three checked task rows");
    };
    assert_eq!(fsl_semantics::check::task_fixed_work(lo), Some(&int(1)));
    assert_eq!(fsl_semantics::check::task_fixed_work(hi), Some(&int(2)));
    assert_eq!(fsl_semantics::check::task_fixed_work(variable), None);
}

/// FR-246-AC-2: each defect refuses with its catalog code, naming the task
/// (the task set for the empty one, both tasks for a clash), at its span.
#[trace("TC-701", "FR-246-AC-2")]
#[test]
fn each_defect_refuses_with_its_code_naming_its_task() {
    let set = |body: &str| format!("taskset Ctl {{ {body} }}\n");
    let task = "task c periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;";
    let with = |claim: &str, body: &str| format!("{}{claim}\n", set(body));
    let fp = "schedulable S on Ctl under fixed_priority;";
    let cases: Vec<(String, Vec<Reported>)> = vec![
        (set(""), vec![invalid(&["Ctl"], "taskset Ctl {  }")]),
        (
            set("task c periodic 0 ms deadline 4 ms wcet 1 ms priority 1 lo;"),
            vec![invalid(&["c"], "0 ms")],
        ),
        (
            set("task c periodic 4 ms deadline 0 ms wcet 1 ms priority 1 lo;"),
            vec![invalid(&["c"], "0 ms")],
        ),
        (
            set("task c periodic 4 ms deadline 4 ms wcet 0 ms priority 1 lo;"),
            vec![invalid(&["c"], "0 ms")],
        ),
        (
            set("task c periodic 4 ms deadline 4 ms bcet -1 ms wcet 1 ms priority 1 lo;"),
            vec![invalid(&["c"], "-1 ms")],
        ),
        (
            set("task c periodic 4 ms deadline 4 ms bcet 2 ms wcet 1 ms priority 1 lo;"),
            vec![invalid(&["c"], "2 ms")],
        ),
        (
            set("task c periodic 4 ms deadline 4 ms bcet 4 ms wcet 2 ms hi wcet_hi 3 ms;"),
            vec![invalid(&["c"], "4 ms")],
        ),
        (
            set("task c periodic 4 ms deadline 4 ms wcet 1 ms priority 1 jitter -1 ms lo;"),
            vec![invalid(&["c"], "-1 ms")],
        ),
        (
            set("task c periodic 4 ms deadline 4 ms wcet 1 ms priority 1 blocking -1 ms lo;"),
            vec![invalid(&["c"], "-1 ms")],
        ),
        (
            set("task c sporadic 0 ms deadline 4 ms wcet 1 ms priority 1 lo;"),
            vec![invalid(&["c"], "0 ms")],
        ),
        (
            set("task c periodic 4 ms deadline 4 ms wcet 3 ms priority 1 hi wcet_hi 2 ms;"),
            vec![invalid(&["c"], "3 ms")],
        ),
        (
            set("task c periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo wcet_hi 2 ms;"),
            vec![invalid(&["c"], "2 ms")],
        ),
        (
            with(fp, "task c periodic 4 ms deadline 4 ms wcet 1 ms lo;"),
            vec![invalid(&["c"], "c")],
        ),
        (
            with(
                fp,
                "task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo; \
                 task b periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;",
            ),
            vec![invalid(&["a", "b"], "b")],
        ),
        (
            with(
                "schedulable S on Ctl under edf;",
                "task c periodic 4 ms deadline 4 ms wcet 1 ms priority 1 blocking 1 ms lo;",
            ),
            vec![invalid(&["c"], "1 ms")],
        ),
        (
            with(
                "schedulable S on Ctl under edf;",
                "task c periodic 4 ms deadline 4 ms wcet 1 ms priority 1 jitter 1 ms lo;",
            ),
            vec![invalid(&["c"], "1 ms")],
        ),
        (
            with(
                "schedulable S on Ctl under amc;",
                "task a periodic 4 ms deadline 4 ms wcet 1 ms lo; \
                 task b periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo; \
                 task d periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;",
            ),
            vec![invalid(&["a"], "a"), invalid(&["b", "d"], "d")],
        ),
        (
            with(
                "response R on Ctl.c <= 12 ms under fixed_priority;",
                "task c periodic 4 ms deadline 4 ms wcet 1 ms lo;",
            ),
            vec![invalid(&["c"], "c")],
        ),
        (
            with(
                "response R on Ctl.c <= 12 ms under fixed_priority;",
                "task c periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo; \
                 task d periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;",
            ),
            vec![invalid(&["c", "d"], "d")],
        ),
        (
            with(
                "schedulable S on Ctl under amc;",
                "task c periodic 4 ms deadline 5 ms wcet 1 ms priority 1 lo;",
            ),
            vec![invalid(&["c"], "5 ms")],
        ),
        (
            with(
                "schedulable S on Ctl under fixed_priority;",
                "task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo; \
                 task a periodic 4 ms deadline 4 ms wcet 1 ms priority 2 lo;",
            ),
            vec![Reported {
                code: Code::ConflictingDeclaration,
                cause: "duplicate-declaration",
                names: vec!["a".to_owned()],
                at: "a".to_owned(),
            }],
        ),
        (
            with("response R on Ctl.zz <= 5 ms under fixed_priority;", task),
            vec![Reported {
                code: Code::MissingDeclaration,
                cause: "missing-name",
                names: vec!["zz".to_owned()],
                at: "zz".to_owned(),
            }],
        ),
        (
            set("task c periodic 4 ms deadline 3 m wcet 1 ms priority 1 lo;"),
            vec![Reported {
                code: Code::IllTyped,
                cause: "type-mismatch",
                names: Vec::new(),
                at: "3 m".to_owned(),
            }],
        ),
    ];
    for (declarations, expected) in cases {
        assert_eq!(reported(&declarations), expected, "{declarations}");
    }
    // The same priority clash and a task with no priority under `edf` check.
    checked(
        "taskset Ctl { task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo; \
         task b periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo; \
         task c periodic 4 ms deadline 4 ms wcet 1 ms lo; }\n\
         schedulable S on Ctl under edf;\n",
    );
}

/// FR-246's unit rule (FR-246-AC-3's unit halves): the task set's unit is the
/// unit of the first time quantity of the first task in canonical task-name
/// order, every value and the `response` bound converted exactly into it.
#[trace("TC-701", "FR-246-AC-3")]
#[test]
fn the_unit_is_the_first_task_s_and_every_value_converts_into_it() {
    let default = checked(&format!(
        "{}schedulable CtlFp on Ctl under fixed_priority;\nresponse R on Ctl.c <= 12 ms under fixed_priority;\n",
        ctl(5)
    ));
    assert_eq!(
        default.checked().task_sets().task_sets()[0].unit(),
        Some("ms")
    );

    let graph = checked(&format!(
        "{}schedulable CtlFp on Ctl under fixed_priority;\nresponse R on Ctl.c <= 12 ms under fixed_priority;\n",
        ctl(5).replace("task a periodic 4 ms", "task a periodic 4000 us")
    ));
    let sets = graph.checked().task_sets();
    let set = &sets.task_sets()[0];
    assert_eq!(set.unit(), Some("us"));
    assert_eq!(
        *set.tasks()[0].arrival(),
        filament_checked::model::task::Arrival::Periodic { period: int(4000) }
    );
    assert_eq!(*set.tasks()[0].deadline(), int(4000));
    assert_eq!(*set.tasks()[0].bcet(), int(0));
    assert_eq!(*set.tasks()[0].wcet(), Wcet::Single(int(1000)));
    assert_eq!(set.tasks()[0].priority(), Some(1));
    assert_eq!(
        set.tasks()[0].criticality(),
        filament_checked::model::task::Criticality::Lo
    );
    assert_eq!(*set.tasks()[0].jitter(), int(0));
    assert_eq!(*set.tasks()[0].blocking(), int(0));
    assert_eq!(
        *set.tasks()[1].arrival(),
        filament_checked::model::task::Arrival::Periodic { period: int(6000) }
    );
    assert_eq!(*set.tasks()[1].deadline(), int(6000));
    assert_eq!(*set.tasks()[1].bcet(), int(0));
    assert_eq!(*set.tasks()[1].wcet(), Wcet::Single(int(2000)));
    assert_eq!(set.tasks()[1].priority(), Some(2));
    assert_eq!(
        set.tasks()[1].criticality(),
        filament_checked::model::task::Criticality::Lo
    );
    assert_eq!(*set.tasks()[1].jitter(), int(0));
    assert_eq!(*set.tasks()[1].blocking(), int(0));
    assert_eq!(
        *set.tasks()[2].arrival(),
        filament_checked::model::task::Arrival::Periodic {
            period: int(12_000)
        }
    );
    assert_eq!(*set.tasks()[2].deadline(), int(12_000));
    assert_eq!(*set.tasks()[2].bcet(), int(0));
    assert_eq!(*set.tasks()[2].wcet(), Wcet::Single(int(5000)));
    assert_eq!(set.tasks()[2].priority(), Some(3));
    assert_eq!(
        set.tasks()[2].criticality(),
        filament_checked::model::task::Criticality::Lo
    );
    assert_eq!(*set.tasks()[2].jitter(), int(0));
    assert_eq!(*set.tasks()[2].blocking(), int(0));
    let response = sets
        .claims()
        .iter()
        .find(|claim| claim.name() == "R")
        .expect("the response claim");
    assert_eq!(
        *response.claim(),
        ScheduleClaim::Response {
            task: "c".to_owned(),
            bound: int(12_000)
        }
    );
    let schedulability = sets
        .claims()
        .iter()
        .find(|claim| claim.name() == "CtlFp")
        .expect("the fixed-priority claim");
    // Listing the tasks in another order leaves the unit and every value
    // unchanged (FSpec FR-482).
    let reordered = checked(
        "taskset Ctl {\n\
         task c periodic 12 ms deadline 12 ms wcet 5 ms priority 3 lo;\n\
         task b periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
         task a periodic 4000 us deadline 4 ms wcet 1 ms priority 1 lo;\n\
         }\n\
         schedulable CtlFp on Ctl under fixed_priority;\n\
         response R on Ctl.c <= 12 ms under fixed_priority;\n",
    );
    let reordered_sets = reordered.checked().task_sets();
    let reordered_set = &reordered_sets.task_sets()[0];
    assert_eq!(reordered_set.unit(), Some("us"));
    for name in ["a", "b", "c"] {
        let task = set
            .tasks()
            .iter()
            .find(|task| task.name() == name)
            .expect("the original task exists");
        let reordered_task = reordered_set
            .tasks()
            .iter()
            .find(|task| task.name() == name)
            .expect("the reordered task exists");
        assert_eq!(reordered_task, task, "all checked values for task {name}");
    }
    assert_eq!(
        reordered_set.unit(),
        set.unit(),
        "the complete unit value is unchanged"
    );
    let reordered_response = reordered_sets
        .claims()
        .iter()
        .find(|claim| claim.name() == "R")
        .expect("the reordered response claim");
    let reordered_schedulability = reordered_sets
        .claims()
        .iter()
        .find(|claim| claim.name() == "CtlFp")
        .expect("the reordered fixed-priority claim");
    assert_eq!(
        response.occurrence(),
        reordered_response.occurrence(),
        "the response claim occurrence is unchanged by task order"
    );
    assert_eq!(
        schedulability.occurrence(),
        reordered_schedulability.occurrence(),
        "the schedulability claim occurrence is unchanged by task order"
    );
}

/// FR-246's several-defect order (FR-246-AC-3's refusal halves).
#[trace("TC-701", "FR-246-AC-3")]
#[test]
fn every_defect_is_reported_in_the_stated_order() {
    let tasks = "taskset Ctl {\n\
         task t1 periodic 4 ms deadline 4 ms wcet 1 ms jitter -1 ms lo;\n\
         task t2 periodic 6 ms deadline 6 ms wcet 2 ms blocking -1 ms lo;\n\
         }\n\
         schedulable CtlEdf on Ctl under edf;\n";
    assert_eq!(
        reported(tasks),
        vec![
            invalid(&["t1"], "-1 ms"),
            invalid(&["t2"], "-1 ms"),
            invalid(&["t1"], "-1 ms"),
            invalid(&["t2"], "-1 ms"),
        ]
    );
    let duplicates = reported(
        "taskset Ctl {\n\
         task a periodic 4 ms deadline 4 ms wcet 1 ms lo;\n\
         task a periodic 4 ms deadline 4 ms wcet 1 ms lo;\n\
         task z periodic 0 ms deadline 4 ms wcet 1 ms lo;\n\
         }\n",
    );
    assert_eq!(duplicates.len(), 2);
    assert_eq!(
        (duplicates[0].code, duplicates[0].cause),
        (Code::ConflictingDeclaration, "duplicate-declaration")
    );
    assert_eq!(duplicates[1], invalid(&["z"], "0 ms"));
    assert_eq!(
        reported("taskset Empty { }\nresponse R on Empty.c <= 12 ms under fixed_priority;\n"),
        vec![
            invalid(&["Empty"], "taskset Empty { }"),
            Reported {
                code: Code::MissingDeclaration,
                cause: "missing-name",
                names: vec!["c".to_owned()],
                at: "c".to_owned(),
            }
        ]
    );
}

/// The temporal causes S3 refuses `declarations` with.
fn causes(declarations: &str) -> Vec<TemporalCause> {
    check(declarations)
        .expect_err("S3 refuses")
        .into_iter()
        .map(|refusal| match *refusal.cause {
            CheckCause::Temporal(cause) => cause.into_inner(),
            other => panic!("a temporal refusal: {other:?}"),
        })
        .collect()
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    crate::kernel::rational(Integer::from(numerator), Integer::from(denominator))
        .expect("a denominator")
}

/// The three declarations are timed: without `filament.temporal.complete/v1`
/// each is refused as `unsupported_construct`, at the declaration's name.
#[trace("TC-701")]
#[test]
fn each_task_set_declaration_needs_the_temporal_complete_layer() {
    for (body, construct, at) in [
        (
            "taskset S { task a periodic 4 ms deadline 4 ms wcet 1 ms lo; }\n",
            TimedConstruct::Taskset,
            "S",
        ),
        (
            "schedulable C on S under edf;\n",
            TimedConstruct::Schedulable,
            "C",
        ),
        (
            "response R on S.a <= 4 ms under fixed_priority;\n",
            TimedConstruct::Response,
            "R",
        ),
    ] {
        let refusals = admit_and_assemble_with_body(&document(), &unit_text(body))
            .expect("S2 retains the declaration")
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::reward_evaluator::ZeroRewardEvaluator,
            )
            .expect_err("S3 requires the temporal facet");
        let [error] = refusals.as_slice() else {
            panic!("{body}: one error expected: {refusals:?}");
        };
        let CheckCause::Temporal(cause) = error.cause.as_ref() else {
            panic!("{body}: {error:?}");
        };
        assert!(
            matches!(&**cause, TemporalCause::TimedFacetRequired { construct: found, owner, .. }
                if *found == construct && owner == at),
            "{body}: {cause:?}"
        );
        assert_eq!(cause.code(), Code::UnsupportedConstruct, "{body}");
    }
}

/// A claim on a task set the unit does not declare, and a second task set of
/// one name, are refused (an extension of FR-246's list, which is silent).
#[trace("TC-701")]
#[test]
fn a_claim_on_an_unknown_set_and_a_repeated_set_name_are_refused() {
    let set = "taskset S { task a periodic 4 ms deadline 4 ms wcet 1 ms lo; }\n";
    let unknown = causes("schedulable C on Nope under edf;\n");
    let [missing] = &unknown[..] else {
        panic!("one refusal: {unknown:?}");
    };
    assert_eq!(missing.code(), Code::MissingDeclaration);
    assert_eq!(missing.tag(), "missing-name");
    assert!(matches!(
        missing,
        TemporalCause::MissingTaskSet { claim, name, .. } if claim == "C" && name == "Nope"
    ));
    let text = format!("{set}{set}schedulable C on S under edf;\n");
    let found = causes(&text);
    let [repeated] = &found[..] else {
        panic!("one refusal: {found:?}");
    };
    assert_eq!(repeated.code(), Code::ConflictingDeclaration);
    assert_eq!(repeated.tag(), "duplicate-declaration");
    assert!(matches!(
        repeated,
        TemporalCause::DuplicateTaskSet { name, first, span } if name == "S" && first.start < span.start
    ));
}

/// A priority past the largest natural number S3 holds is refused once, at
/// the priority, naming its task.
#[trace("TC-701")]
#[test]
fn a_priority_past_the_largest_natural_number_is_refused() {
    let found = causes(
        "taskset S {\n\
         task a periodic 4 ms deadline 4 ms wcet 1 ms priority 99999999999999999999999 lo;\n\
         }\n",
    );
    let [TemporalCause::InvalidTaskSet {
        task_set,
        tasks,
        defect,
        ..
    }] = &found[..]
    else {
        panic!("one refusal: {found:?}");
    };
    assert_eq!(task_set, "S");
    assert_eq!(tasks, &["a".to_owned()]);
    assert_eq!(*defect, TaskSetDefect::PriorityOutOfRange);
    assert_eq!(found[0].code(), Code::InvalidTimedModel);
}

/// Exact conversion over fractions and decimals (FSpec FR-142), and a zero
/// denominator.
#[trace("TC-701")]
#[test]
fn fractional_and_decimal_values_convert_exactly() {
    let graph = checked(
        "taskset S {\n\
         task a periodic 1 ms deadline rational(3, 2) us wcet 0.5 ms lo;\n\
         task b periodic 2500 us deadline 1.25 ms wcet rational(1, 3) ms jitter rational(1, 2000) s lo;\n\
         }\n",
    );
    let set = &graph.checked().task_sets().task_sets()[0];
    assert_eq!(set.unit(), Some("ms"));
    let [a, b] = set.tasks() else {
        panic!("two tasks");
    };
    assert_eq!(*a.deadline(), ratio(3, 2000));
    assert_eq!(*a.wcet(), Wcet::Single(ratio(1, 2)));
    assert_eq!(*b.deadline(), ratio(5, 4));
    assert_eq!(*b.wcet(), Wcet::Single(ratio(1, 3)));
    assert_eq!(*b.jitter(), ratio(1, 2));
    let found =
        causes("taskset S { task a periodic 4 ms deadline 4 ms wcet rational(1, 0) ms lo; }\n");
    assert!(
        matches!(&found[..], [TemporalCause::ZeroDenominator { .. }]),
        "{found:?}"
    );
}
