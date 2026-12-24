// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-owned bounds and cancellation on actual lifecycle operations.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

use filament_exact::{Cancel, CancelCause};
use fsl_foundation::diagnostic::{LimitExceeded, LimitKind, Locus, RequestKind, StageFailure};
use fsl_foundation::{Setting, SettingLimits, SourceIdentity};
use fsl_replay::spine::{
    self, CheckedUnit, DependencyInput, FrontEndFailure, PackageEmissionLimits, ParseRequest,
    ParsedUnitSource, SpineLimits,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function f using v(): Integer pure { 1 + 1 + 1 }\n";

fn parse(
    text: &str,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<ParsedUnitSource, FrontEndFailure> {
    spine::parse(
        &ParseRequest {
            source: &SourceIdentity::new("agent-ix", "lifecycle-boundaries"),
            path: "lifecycle-boundaries.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        cancel,
    )
    .map(|parsed| parsed.into_value())
}

fn check(
    parsed: &ParsedUnitSource,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<CheckedUnit, FrontEndFailure> {
    check_after_select(parsed, limits, cancel, || {})
}

/// `check`, calling `after_select` once model selection has finished and the
/// check proper is about to begin.
fn check_after_select(
    parsed: &ParsedUnitSource,
    limits: SpineLimits,
    cancel: &Cancel,
    after_select: impl FnOnce(),
) -> Result<CheckedUnit, FrontEndFailure> {
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let models = spine::select(
        parsed,
        &packages,
        limits.model,
        fixture.bounds(),
        fixture.storage(),
    )?
    .into_value();
    after_select();
    spine::check(
        parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "lifecycle-boundaries".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            fixture.bounds(),
            fixture.storage(),
        ),
    )
    .map(|checked| checked.into_value())
}

fn checked() -> CheckedUnit {
    checked_under(&Cancel::new())
}

/// The checked unit of an operation that goes on to emit it: the source-use
/// owner the check prepares is bound to this handle, so E4 takes the same one.
fn checked_under(cancel: &Cancel) -> CheckedUnit {
    let parsed = parse(UNIT, SpineLimits::default(), cancel).expect("source parses");
    check(&parsed, SpineLimits::default(), cancel).expect("sum checks")
}

fn limit(failure: FrontEndFailure) -> LimitExceeded {
    match failure {
        StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => limit,
        other => panic!("expected a reached caller limit: {other:?}"),
    }
}

#[test]
#[trace("FR-255-AC-3")]
fn changing_one_compile_setting_preserves_other_bounds_and_emit_rejects_source_settings() {
    let original = SpineLimits::default();
    let rows = original.bounds();
    let baseline: BTreeMap<_, _> = rows.iter().copied().collect();
    assert_eq!(
        rows.len(),
        baseline.len(),
        "each compiler setting has one owner"
    );
    assert!(baseline.contains_key(&Setting::S1InputBytes));
    assert!(baseline.contains_key(&Setting::S3Nodes));
    assert!(baseline.contains_key(&Setting::EmitOutputBytes));

    for &setting in baseline.keys() {
        for bound in [0, 7, baseline[&setting]] {
            let mut changed = original;
            assert!(
                changed.set_bound(setting, bound),
                "{} is owned",
                setting.name()
            );
            let mut expected = baseline.clone();
            expected.insert(setting, bound);
            let actual: BTreeMap<_, _> = changed.bounds().into_iter().collect();
            assert_eq!(actual, expected, "only {} changes", setting.name());
        }
    }
    let mut maximum_sequence = original;
    assert!(maximum_sequence.set_bound(Setting::ModelSequenceMaximum, u64::from(u32::MAX)));
    let mut expected = baseline;
    expected.insert(Setting::ModelSequenceMaximum, u64::from(u32::MAX));
    assert_eq!(
        maximum_sequence
            .bounds()
            .into_iter()
            .collect::<BTreeMap<_, _>>(),
        expected
    );
    let original_emit = PackageEmissionLimits::default();
    let mut unchanged_emit = original_emit;
    assert!(!unchanged_emit.set_bound(Setting::S1InputBytes, 0));
    assert_eq!(unchanged_emit, original_emit);
}

#[test]
#[trace("FR-255-AC-1", "FR-277-AC-1")]
fn source_byte_ceiling_counts_utf8_bytes_and_accepts_the_exact_bound() {
    let text = format!("{UNIT}// café ☃\n");
    let bytes = u64::try_from(text.len()).expect("small input");
    assert!(text.chars().count() < text.len());
    let mut below = SpineLimits::default();
    assert!(below.set_bound(Setting::S1InputBytes, bytes - 1));
    let denied = limit(parse(&text, below, &Cancel::new()).expect_err("one missing byte refuses"));
    assert_eq!(denied.setting(), Setting::S1InputBytes);
    assert_eq!(denied.kind(), LimitKind::InputBytes);
    assert_eq!(denied.configured_bound(), bytes - 1);
    assert_eq!(denied.actual(), u128::from(bytes));
    let mut exact = below;
    assert!(exact.set_bound(Setting::S1InputBytes, bytes));
    let admitted = parse(&text, exact, &Cancel::new()).expect("the byte ceiling is inclusive");
    check(&admitted, exact, &Cancel::new()).expect("the complete UTF-8 source checks");
}

#[test]
#[trace("FR-255-AC-2", "FR-277-AC-1")]
fn the_fifth_expression_node_names_its_s3_setting_and_source_locus() {
    let parsed = parse(UNIT, SpineLimits::default(), &Cancel::new()).expect("source parses");
    let mut four = SpineLimits::default();
    assert!(four.set_bound(Setting::S3Nodes, 4));
    let denied = limit(check(&parsed, four, &Cancel::new()).expect_err("five nodes exceed four"));
    assert_eq!(denied.setting(), Setting::S3Nodes);
    assert_eq!(denied.kind(), LimitKind::NodeCount);
    assert_eq!(denied.configured_bound(), 4);
    assert_eq!(denied.actual(), 5);
    let Some(Locus::Region(region)) = denied.locus() else {
        panic!("the denied expression has an authored source locus: {denied:?}");
    };
    let last_literal = UNIT
        .rfind('1')
        .expect("the independent fifth expression node");
    assert_eq!(
        usize::try_from(region.start()).expect("small source"),
        last_literal
    );
    assert_eq!(
        usize::try_from(region.end()).expect("small source"),
        last_literal + 1
    );
    let rendered = denied.to_string();
    assert!(
        rendered.contains("S3 node limit 4 reached (5)"),
        "{rendered}"
    );
    assert!(rendered.contains("--limit s3.nodes="), "{rendered}");
    let mut five = four;
    assert!(five.set_bound(Setting::S3Nodes, 5));
    check(&parsed, five, &Cancel::new()).expect("the exact five-node bound admits");
}

#[test]
#[trace("FR-255-AC-1", "FR-277-AC-1")]
fn package_output_ceiling_is_inclusive_and_never_returns_a_truncated_artifact() {
    let cancel = Cancel::new();
    let checked = checked_under(&cancel);
    let complete = spine::package(&checked, PackageEmissionLimits::default(), &cancel)
        .expect("the real checked source emits")
        .into_value();
    let bytes = complete.package().bytes();
    let length = u64::try_from(bytes.len()).expect("small package");
    let denied = limit(
        spine::package(
            &checked,
            PackageEmissionLimits::default().with_output_bytes(length - 1),
            &cancel,
        )
        .expect_err("one byte below the actual canonical artifact denies emission"),
    );
    assert_eq!(denied.setting(), Setting::EmitOutputBytes);
    assert_eq!(denied.kind(), LimitKind::InputBytes);
    assert_eq!(denied.configured_bound(), length - 1);
    assert_eq!(denied.actual(), u128::from(length));
    let exact = spine::package(
        &checked,
        PackageEmissionLimits::default().with_output_bytes(length),
        &cancel,
    )
    .expect("the exact byte bound admits the whole artifact")
    .into_value();
    assert_eq!(exact.package().bytes(), bytes);
    let value: serde_json::Value = serde_json::from_slice(bytes).expect("complete JSON artifact");
    assert!(
        value
            .get("semantic_graph")
            .and_then(|graph| graph.get("nodes"))
            .and_then(serde_json::Value::as_array)
            .is_some_and(|nodes| !nodes.is_empty()),
        "the complete artifact retains its semantic graph"
    );
}

fn cancelled(cause: CancelCause) -> Cancel {
    let cancel = Cancel::new();
    cancel.cancel(cause);
    cancel
}

/// A handle cancelled before the call makes the operation return its cancelled
/// failure with the handle's own cause, before any checkpoint polls: a trip is
/// the cause a poll saw, and no poll ran (FR-276-AC-1).
fn assert_cancelled_before_any_poll<T: std::fmt::Debug>(
    result: Result<T, FrontEndFailure>,
    cancel: &Cancel,
    cause: CancelCause,
) {
    assert!(
        matches!(result, Err(StageFailure::Cancelled(found)) if found == cause),
        "expected Cancelled({cause:?}) with no output: {result:?}"
    );
    assert_eq!(cancel.cause(), Some(cause));
    assert_eq!(cancel.tripped(), None, "the operation did no work to poll");
}

#[test]
#[trace("FR-276-AC-1")]
fn pre_cancelled_parse_never_returns_recovered_or_partial_forms() {
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = cancelled(cause);
        let result = parse(UNIT, SpineLimits::default(), &cancel);
        assert_cancelled_before_any_poll(result, &cancel, cause);
    }
}

#[test]
#[trace("FR-276-AC-1")]
fn pre_cancelled_check_never_returns_a_checked_unit() {
    let parsed = parse(UNIT, SpineLimits::default(), &Cancel::new()).expect("source parses");
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = cancelled(cause);
        let result = check(&parsed, SpineLimits::default(), &cancel);
        assert_cancelled_before_any_poll(result, &cancel, cause);
    }
}

#[test]
#[trace("FR-276-AC-1")]
fn pre_cancelled_emission_produces_no_package() {
    let checked = checked();
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = cancelled(cause);
        let result = spine::package(&checked, PackageEmissionLimits::default(), &cancel)
            .map(|staged| staged.into_value());
        assert_cancelled_before_any_poll(result, &cancel, cause);
    }
}

#[test]
#[trace("FR-276-AC-2")]
fn a_deadline_stops_two_hundred_thousand_declarations_without_a_checked_unit() {
    let mut text = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n"
        .to_owned();
    for index in 0..200_000 {
        use std::fmt::Write;
        writeln!(text, "enum E{index} {{ A, B }}").expect("String writes are infallible");
    }
    assert_deadline_stops_check(&text, CheckPoll::First);
}

#[test]
#[trace("FR-276-AC-2")]
fn a_deadline_stops_record_lowering_before_later_enums_are_checked() {
    let mut text = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n"
        .to_owned();
    for index in 0..5_000 {
        use std::fmt::Write;
        writeln!(text, "record R{index} {{ datum: Integer; }}")
            .expect("String writes are infallible");
    }
    for index in 0..5_000 {
        use std::fmt::Write;
        writeln!(text, "enum E{index} {{ A, B }}").expect("String writes are infallible");
    }
    assert_deadline_stops_check(&text, CheckPoll::Middle);
}

/// Which of the check's own cancellation polls the deadline is released at.
#[derive(Clone, Copy)]
enum CheckPoll {
    /// The first poll the check makes after model selection.
    First,
    /// The poll halfway through the polls a complete check makes.
    Middle,
}

/// A live handle that cancels itself with `Deadline` at its `at`th poll.
/// `polls` counts every poll made under it.
struct DeadlineAt {
    cancel: Cancel,
    polls: Arc<AtomicUsize>,
    at: Arc<AtomicUsize>,
    /// The cell the observer reaches the handle through, held weakly so the
    /// handle does not own itself.
    _slot: Arc<OnceLock<Cancel>>,
}

impl DeadlineAt {
    fn new() -> Self {
        let polls = Arc::new(AtomicUsize::new(0));
        let at = Arc::new(AtomicUsize::new(usize::MAX));
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let observed_slot = Arc::downgrade(&slot);
        let cancel = Cancel::observing({
            let (polls, at) = (Arc::clone(&polls), Arc::clone(&at));
            move || {
                let this_poll = polls.fetch_add(1, Ordering::SeqCst) + 1;
                if this_poll == at.load(Ordering::SeqCst) {
                    if let Some(cancel) =
                        observed_slot.upgrade().and_then(|slot| slot.get().cloned())
                    {
                        cancel.cancel(CancelCause::Deadline);
                    }
                }
            }
        });
        assert!(slot.set(cancel.clone()).is_ok());
        Self {
            cancel,
            polls,
            at,
            _slot: slot,
        }
    }

    fn polls(&self) -> usize {
        self.polls.load(Ordering::SeqCst)
    }
}

/// Check `text` under a deadline released at a poll inside the check itself
/// (FR-276-AC-2): the check returns `Cancelled(Deadline)` and no checked unit,
/// and a poll saw the cancellation.
fn assert_deadline_stops_check(text: &str, release: CheckPoll) {
    let source_bytes = u64::try_from(text.len()).expect("input length");
    let mut limits = SpineLimits::default();
    for (setting, bound) in [
        (Setting::S1InputBytes, source_bytes),
        (Setting::S1Tokens, source_bytes + 1),
        (Setting::S1Nodes, source_bytes * 4),
        (Setting::S1WorkUnits, 1_000_000_000),
        (Setting::S3Nodes, 4_000_000),
        (Setting::S3InputBytes, source_bytes),
    ] {
        assert!(limits.set_bound(setting, bound));
    }
    let parsed = parse(text, limits, &Cancel::new()).expect("the declared input provision fits");

    let checks_after_selection = match release {
        CheckPoll::First => 1,
        CheckPoll::Middle => {
            let live = DeadlineAt::new();
            let mut selected = 0;
            check_after_select(&parsed, limits, &live.cancel, || selected = live.polls())
                .expect("the live check completes");
            let in_check = live.polls() - selected;
            assert!(
                in_check >= 2,
                "a complete check polls repeatedly: {in_check}"
            );
            in_check / 2
        }
    };

    let deadline = DeadlineAt::new();
    let result = check_after_select(&parsed, limits, &deadline.cancel, || {
        deadline
            .at
            .store(deadline.polls() + checks_after_selection, Ordering::SeqCst);
    });
    match result {
        Err(StageFailure::Cancelled(CancelCause::Deadline)) => {}
        Err(other) => panic!("checking did not retain the deadline: {other:?}"),
        Ok(_) => panic!("checking returned a checked unit after the deadline"),
    }
    assert_eq!(deadline.cancel.tripped(), Some(CancelCause::Deadline));
    assert!(
        deadline.polls() >= deadline.at.load(Ordering::SeqCst),
        "the deadline was released at a poll of the check"
    );
}

/// FR-255-AC-2 / TC-720 step 2: the five-node function `f` checked with
/// `s3.nodes` at 4 renders its full message, locus included, per request
/// kind: native-run/1 names only `--limit`, replay also names `stage_limits`.
#[test]
#[trace("TC-720", "FR-255-AC-2")]
fn the_fifth_node_message_is_request_aware_with_its_locus() {
    let parsed = parse(UNIT, SpineLimits::default(), &Cancel::new()).expect("source parses");
    let mut four = SpineLimits::default();
    assert!(four.set_bound(Setting::S3Nodes, 4));
    let denied = limit(check(&parsed, four, &Cancel::new()).expect_err("five nodes exceed four"));
    let locus = denied.locus().expect("the denied node has a locus");
    assert_eq!(
        denied.render(RequestKind::NativeRun).to_string(),
        format!("S3 node limit 4 reached (5) at {locus}; raise it with `--limit s3.nodes=<n>`")
    );
    assert_eq!(
        denied.render(RequestKind::Replay).to_string(),
        format!(
            "S3 node limit 4 reached (5) at {locus}; raise it with `--limit s3.nodes=<n>` or \
             the replay request's `stage_limits` entry `s3.nodes`"
        )
    );
}
