// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-owned bounds and cancellation on actual lifecycle operations.

use std::collections::BTreeMap;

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
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let packages = fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("empty domain provision");
    let models = spine::select(
        parsed,
        &packages,
        limits.model,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("a pure-value source needs no model")
    .into_value();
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
    let parsed = parse(UNIT, SpineLimits::default(), &Cancel::new()).expect("source parses");
    check(&parsed, SpineLimits::default(), &Cancel::new()).expect("sum checks")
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
    let checked = checked();
    let complete = spine::package(&checked, PackageEmissionLimits::default(), &Cancel::new())
        .expect("the real checked source emits")
        .into_value();
    let bytes = complete.package().bytes();
    let length = u64::try_from(bytes.len()).expect("small package");
    let denied = limit(
        spine::package(
            &checked,
            PackageEmissionLimits::default().with_output_bytes(length - 1),
            &Cancel::new(),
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
        &Cancel::new(),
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

#[test]
fn pre_cancelled_parse_never_returns_recovered_or_partial_forms() {
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = cancelled(cause);
        let result = parse(UNIT, SpineLimits::default(), &cancel);
        assert!(matches!(result, Err(StageFailure::Cancelled(found)) if found == cause));
        assert_eq!(cancel.tripped(), Some(cause));
    }
}

#[test]
fn pre_cancelled_check_never_returns_a_checked_unit() {
    let parsed = parse(UNIT, SpineLimits::default(), &Cancel::new()).expect("source parses");
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = cancelled(cause);
        let result = check(&parsed, SpineLimits::default(), &cancel);
        assert!(matches!(result, Err(StageFailure::Cancelled(found)) if found == cause));
        assert_eq!(cancel.tripped(), Some(cause));
    }
}

#[test]
fn pre_cancelled_emission_produces_no_package() {
    let checked = checked();
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = cancelled(cause);
        let result = spine::package(&checked, PackageEmissionLimits::default(), &cancel);
        assert!(matches!(result, Err(StageFailure::Cancelled(found)) if found == cause));
        assert_eq!(cancel.tripped(), Some(cause));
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
    assert_deadline_stops_check(&text);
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
    assert_deadline_stops_check(&text);
}

/// Check `text` with a caller deadline; cancellation yields no checked unit.
fn assert_deadline_stops_check(text: &str) {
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
    let cancel = cancelled(CancelCause::Deadline);
    let result = check(&parsed, limits, &cancel);
    match result {
        Err(StageFailure::Cancelled(CancelCause::Deadline)) => {}
        Err(other) => panic!("checking did not retain the deadline: {other:?}"),
        Ok(_) => panic!("checking returned a package after the requested deadline"),
    }
    assert_eq!(cancel.tripped(), Some(CancelCause::Deadline));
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
