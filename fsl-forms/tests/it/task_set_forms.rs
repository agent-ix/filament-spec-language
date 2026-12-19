// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-419's `taskset-decl`, `task`, `signed-quantity` and
//! `schedulability-clause` productions: S2 builds each as written and defers
//! every meaning check (sign, emptiness, the `lo` task's `wcet_hi`, units,
//! names and policy) to S3, run on real source through `fsl_cst::parse` and
//! `build_unit`.

use fsl_forms::IntegerLiteral;
use fsl_forms::{
    build_unit, ArrivalForm, CriticalityForm, DeclarationForm, ExactValueKind, PolicyForm,
    SignedQuantityForm,
};
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile t = \"filament.temporal.infinite-trace/v1\";\n";

fn build(declarations: &str) -> (String, fsl_forms::ParsedUnit) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}\n");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).unwrap_or_else(|failure| panic!("{text}: {failure:?}"));
    (text, unit)
}

/// The magnitude as written, its sign and its unit.
fn quantity(form: &SignedQuantityForm) -> (bool, u64, &str) {
    assert_eq!(form.quantity.magnitude.kind, ExactValueKind::Natural);
    (
        form.negative,
        form.quantity
            .magnitude
            .first
            .to_u64()
            .expect("a small magnitude"),
        form.quantity.unit.name.as_str(),
    )
}

#[trace("TC-701")]
#[test]
fn s2_builds_task_sets_and_claims_as_written() {
    let (text, unit) = build(
        "taskset Ctl {\n\
         task a periodic 4 ms deadline 4 ms bcet 1 ms wcet 1 ms priority 1 lo;\n\
         task b sporadic 6 ms deadline 5 ms wcet 2 ms priority 2 jitter 1 ms blocking 3 ms hi wcet_hi 3 ms;\n\
         }\n\
         schedulable CtlFp on Ctl under fixed_priority;\n\
         schedulable CtlEdf on Ctl under edf;\n\
         schedulable CtlAmc on Ctl under amc;\n\
         response R on Ctl.b <= 12 ms under fixed_priority;",
    );
    let forms: Vec<_> = unit.forms().iter().map(|form| form.form()).collect();
    let [DeclarationForm::Taskset(set), DeclarationForm::Schedulable(fp), DeclarationForm::Schedulable(edf), DeclarationForm::Schedulable(amc), DeclarationForm::Response(response)] =
        forms[..]
    else {
        panic!("a task set and four claims: {forms:?}");
    };
    assert_eq!(set.name.name, "Ctl");
    assert_eq!(&text[set.name.span.start..set.name.span.end], "Ctl");
    let [a, b] = &set.tasks[..] else {
        panic!("two tasks: {:?}", set.tasks);
    };
    assert_eq!(a.name.name, "a");
    assert_eq!(a.arrival, ArrivalForm::Periodic);
    assert_eq!(quantity(&a.interval), (false, 4, "ms"));
    assert_eq!(quantity(&a.wcet), (false, 1, "ms"));
    assert_eq!(
        quantity(a.bcet.as_ref().expect("explicit bcet")),
        (false, 1, "ms")
    );
    assert_eq!(
        a.priority.as_ref().map(|p| p.value.clone()),
        Some(IntegerLiteral::from(1_i64))
    );
    assert_eq!(a.criticality, CriticalityForm::Lo);
    assert!(a.jitter.is_none() && a.blocking.is_none() && a.wcet_hi.is_none());
    assert_eq!(b.arrival, ArrivalForm::Sporadic);
    assert_eq!(quantity(&b.deadline), (false, 5, "ms"));
    assert_eq!(
        quantity(b.jitter.as_ref().expect("jitter")),
        (false, 1, "ms")
    );
    assert_eq!(
        quantity(b.blocking.as_ref().expect("blocking")),
        (false, 3, "ms")
    );
    assert_eq!(b.criticality, CriticalityForm::Hi);
    assert_eq!(
        quantity(b.wcet_hi.as_ref().expect("wcet_hi")),
        (false, 3, "ms")
    );
    assert_eq!(
        &text[b.span.start..b.span.end],
        "task b sporadic 6 ms deadline 5 ms wcet 2 ms priority 2 jitter 1 ms blocking 3 ms hi wcet_hi 3 ms;"
    );

    assert_eq!(
        (fp.name.name.as_str(), fp.task_set.name.as_str()),
        ("CtlFp", "Ctl")
    );
    assert_eq!(fp.policy, PolicyForm::FixedPriority);
    assert_eq!(
        &text[fp.policy_span.start..fp.policy_span.end],
        "fixed_priority"
    );
    assert_eq!(edf.policy, PolicyForm::Edf);
    assert_eq!(amc.policy, PolicyForm::Amc);
    assert_eq!(response.name.name, "R");
    assert_eq!(response.task_set.name, "Ctl");
    assert_eq!(response.task.name, "b");
    assert_eq!(response.bound.unit.name, "ms");
}

/// The grammar admits an empty task set, a negative value and a `lo` task
/// with a `wcet_hi`; S2 keeps each as written for S3 to refuse.
#[trace("TC-701")]
#[test]
fn s2_keeps_what_s3_refuses() {
    let (_, unit) = build(
        "taskset Empty { }\n\
         taskset Odd { task t periodic 4 ms deadline 3 m wcet 1 ms jitter -1 ms lo wcet_hi 2 ms; }",
    );
    let forms: Vec<_> = unit.forms().iter().map(|form| form.form()).collect();
    let [DeclarationForm::Taskset(empty), DeclarationForm::Taskset(odd)] = forms[..] else {
        panic!("two task sets: {forms:?}");
    };
    assert!(empty.tasks.is_empty());
    let [task] = &odd.tasks[..] else {
        panic!("one task");
    };
    assert_eq!(quantity(&task.deadline), (false, 3, "m"));
    assert_eq!(
        quantity(task.jitter.as_ref().expect("jitter")),
        (true, 1, "ms")
    );
    assert_eq!(task.criticality, CriticalityForm::Lo);
    assert!(task.wcet_hi.is_some());
}

/// The member words are contextual (FSpec FR-419), so a task may be named by
/// one and S2 still reads each member by its position.
#[trace("TC-701")]
#[test]
fn a_task_named_by_a_member_word_keeps_its_members() {
    let (_, unit) = build(
        "taskset Ctl {\n\
         task lo periodic 4 ms deadline 5 ms wcet 1 ms lo;\n\
         task hi sporadic 6 ms deadline 6 ms wcet 2 ms hi wcet_hi 3 ms;\n\
         task wcet_hi periodic 8 ms deadline 8 ms wcet 1 ms priority 3 lo;\n\
         task periodic periodic 9 ms deadline 9 ms wcet 1 ms lo;\n\
         }",
    );
    let forms: Vec<_> = unit.forms().iter().map(|form| form.form()).collect();
    let [DeclarationForm::Taskset(set)] = forms[..] else {
        panic!("one task set: {forms:?}");
    };
    let names: Vec<_> = set
        .tasks
        .iter()
        .map(|task| task.name.name.as_str())
        .collect();
    assert_eq!(names, ["lo", "hi", "wcet_hi", "periodic"]);
    let [lo, hi, wcet_hi, periodic] = &set.tasks[..] else {
        panic!("four tasks");
    };
    assert_eq!(lo.criticality, CriticalityForm::Lo);
    assert_eq!(quantity(&lo.deadline), (false, 5, "ms"));
    assert_eq!(hi.criticality, CriticalityForm::Hi);
    assert_eq!(
        quantity(hi.wcet_hi.as_ref().expect("wcet_hi")),
        (false, 3, "ms")
    );
    assert_eq!(
        wcet_hi.priority.as_ref().map(|p| p.value.clone()),
        Some(IntegerLiteral::from(3_i64))
    );
    assert_eq!(periodic.arrival, ArrivalForm::Periodic);
    assert_eq!(quantity(&periodic.interval), (false, 9, "ms"));
}

#[trace("TC-704")]
#[test]
fn s2_builds_a_release_declaration_as_written() {
    let (text, unit) = build(
        "release Ctl.a on Config::ConfigVersion::sample;\n\
         release Other.z on ConfigVersion::command;",
    );
    let forms: Vec<_> = unit.forms().iter().map(|form| form.form()).collect();
    let [DeclarationForm::Release(first), DeclarationForm::Release(second)] = forms[..] else {
        panic!("two release declarations: {forms:?}");
    };
    assert_eq!(first.task_set.name, "Ctl");
    assert_eq!(first.task.name, "a");
    assert_eq!(first.operation.name, "Config::ConfigVersion::sample");
    assert_eq!(
        &text[first.span.start..first.span.end],
        "release Ctl.a on Config::ConfigVersion::sample;"
    );
    assert_eq!(&text[first.task.span.start..first.task.span.end], "a");
    // S2 resolves no name: an undeclared set and task still build.
    assert_eq!(second.task_set.name, "Other");
    assert_eq!(second.task.name, "z");
    assert_eq!(second.operation.name, "ConfigVersion::command");
}

#[trace("TC-704", "FR-249-AC-16")]
#[test]
fn s2_builds_a_mode_switch_declaration_as_written_beside_hybrid_modes() {
    let (text, unit) = build(
        "mode MC hi on C::go_hi;\n\
         hybrid Motion using t { mode Rest invariant { x >= 0 } flow { x' = 0; } }\n\
         mode Other hi on Plant::Valve::open;",
    );
    let forms: Vec<_> = unit.forms().iter().map(|form| form.form()).collect();
    let [DeclarationForm::ModeSwitch(first), DeclarationForm::Hybrid(hybrid), DeclarationForm::ModeSwitch(second)] =
        forms[..]
    else {
        panic!("two mode switches around a hybrid declaration: {forms:?}");
    };
    assert_eq!(first.task_set.name, "MC");
    assert_eq!(
        &text[first.task_set.span.start..first.task_set.span.end],
        "MC"
    );
    assert_eq!(first.operation.name, "C::go_hi");
    assert_eq!(
        &text[first.span.start..first.span.end],
        "mode MC hi on C::go_hi;"
    );
    assert_eq!(hybrid.modes.len(), 1);
    // S2 resolves no name: an undeclared task set and operation still build.
    assert_eq!(second.task_set.name, "Other");
    assert_eq!(second.operation.name, "Plant::Valve::open");
}
