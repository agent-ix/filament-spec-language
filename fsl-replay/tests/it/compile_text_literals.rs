// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1052 step 7: explicit Text literals check and evaluate through the
//! source compile spine under their selected text profile.

use filament_contract_model::{
    CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult,
};
use filament_eval::FamilyOutcome;
use filament_exact::{admit_text, Outcome, TextPayload, TextProfile, TextType, Value};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_replay::spine::{self, ParseRequest, SpineLimits};
use fsl_replay::{
    compile_admitted, CompileRequest, CompileUnit, DependencyInput, ReplayLimits, SourceIdentity,
    StageLimits,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureContext};
use fsl_replay_spine::route::{route_ctx, test_bounds};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";

#[trace("TC-415", "FR-093-AC-3", "FR-093-AC-6")]
#[test]
fn authored_text_symmetry_distinguishes_the_wrong_comparison() {
    let verify = include_str!("../fixtures/text_mvp/symmetric.native");
    let mutant = include_str!("../fixtures/text_mvp/wrong_comparison.native");
    assert_eq!(verify.replace("= (b = a)", "= (a = a)"), mutant);

    for (source, unequal_result) in [(verify, true), (mutant, false)] {
        let checked = compile(source);
        let fixture = FixtureContext::new();
        let compiled = compile_admitted(
            CompileRequest::new(
                CompileUnit {
                    source: SourceIdentity::new("a", "text-symmetry"),
                    package_name: "fixture".to_owned(),
                    path: "text-symmetry.native",
                    bytes: source.as_bytes(),
                },
                &Default::default(),
                &DependencyInput::default(),
                StageLimits::default(),
                ReplayLimits::default(),
            ),
            &fixture.exec(),
        )
        .expect("the checked predicate emits");
        let emitted = compiled.shared_emission();
        let read = CheckedPackageV2::read(
            emitted.package().bytes(),
            CheckedPackageReadLimits::bounded(),
            emitted.evidence(),
        );
        assert!(
            matches!(read, CheckedPackageV2ReadResult::Admitted(_)),
            "{read:?}"
        );
        let wire: serde_json::Value = serde_json::from_slice(emitted.package().bytes()).unwrap();
        let operations: Vec<_> = wire["semantic_graph"]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|node| node["body"].get("operation"))
            .collect();
        assert!(operations
            .iter()
            .any(|op| op["identity"] == "filament.op.boolean.eq"));
        let text_operations: Vec<_> = operations
            .into_iter()
            .filter(|op| op["identity"] == "filament.op.text.eq")
            .collect();
        assert_eq!(text_operations.len(), 2);
        for operation in text_operations {
            assert_eq!(
                operation["mode"],
                serde_json::json!({"kind": "text_profile", "value": "nfc"})
            );
            assert!(operation["laws"]
                .as_array()
                .unwrap()
                .iter()
                .any(|law| law["role"] == "text_profile"));
        }
        let evaluate =
            |args: &[&str]| evaluate_bool(&checked, "text_symmetric", args, TextProfile::Nfc);
        assert!(evaluate(&["é", "e\u{301}"]));
        assert_eq!(evaluate(&["e\u{301}", "x"]), unequal_result);
    }
}

fn compile(source: &str) -> spine::CheckedUnit {
    let identity = SourceIdentity::new("a", "text-literals");
    let limits = SpineLimits::default();
    let cancel = filament_exact::Cancel::new();
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "text-literals.native",
            bytes: source.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("source parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &Default::default(),
        limits.model,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("models select")
    .into_value();
    spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            fixture_bounds(),
            fixture_storage(),
        ),
    )
    .expect("source checks")
    .into_value()
}

fn text_value(value: &str, profile: TextProfile) -> Value {
    let text_type = TextType::new(0, 8, profile).expect("the fixture Text type is valid");
    let payload = TextPayload::construct(
        value,
        Some(&format!("{value:?}")),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the fixture source text admits");
    let text = admit_text(&payload, &text_type, fixture_bounds(), fixture_storage())
        .completed()
        .expect("the supplied fixture Text value is admitted");
    Value::Text(text)
}

fn evaluate_bool(
    compiled: &spine::CheckedUnit,
    function: &str,
    arguments: &[&str],
    profile: TextProfile,
) -> bool {
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, filament_eval::StorageLimits::default());
    let evaluation = compiled
        .package()
        .call(
            &QualifiedName::unqualified(function, fixture_bounds(), fixture_storage())
                .expect("the fixture function name is valid"),
            arguments
                .iter()
                .map(|argument| text_value(argument, profile))
                .collect(),
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .expect("the admitted function runs");
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) => value,
        outcome => panic!("{function}({arguments:?}) returned {outcome:?}"),
    }
}

fn evaluate_text(compiled: &spine::CheckedUnit, function: &str) -> filament_exact::Text {
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, filament_eval::StorageLimits::default());
    let evaluation = compiled
        .package()
        .call(
            &QualifiedName::unqualified(function, fixture_bounds(), fixture_storage())
                .expect("the fixture function name is valid"),
            Vec::new(),
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .expect("the admitted function runs");
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Text(value))) => value,
        outcome => panic!("{function} returned {outcome:?}"),
    }
}

#[trace("FR-056-AC-51", "TC-1052")]
#[test]
fn explicit_text_bodies_evaluate_with_profile_normalization_and_equality() {
    let source = format!(
        "{HEADER}\
         function nfc_composed using v(): Text[1, 1; nfc] pure {{ Text(\"\\u00e9\") }}\n\
         function nfc_decomposed using v(): Text[1, 1; nfc] pure {{ Text(\"e\\u0301\") }}\n\
         function scalars_composed using v(): Text[1, 1; unicode-scalars] pure {{ Text(\"\\u00e9\") }}\n\
         function scalars_decomposed using v(): Text[2, 2; unicode-scalars] pure {{ Text(\"e\\u0301\") }}\n\
         function binary_composed using v(): Text[2, 2; binary-utf8] pure {{ Text(\"\\u00e9\") }}\n\
         function binary_decomposed using v(): Text[3, 3; binary-utf8] pure {{ Text(\"e\\u0301\") }}\n\
         function nfc_eq_composed using v(x: Text[0, 8; nfc]): Boolean pure {{ x = Text(\"\\u00e9\") }}\n\
         function nfc_eq_decomposed using v(x: Text[0, 8; nfc]): Boolean pure {{ x = Text(\"e\\u0301\") }}\n\
         function scalars_eq_composed using v(x: Text[0, 8; unicode-scalars]): Boolean pure {{ x = Text(\"\\u00e9\") }}\n\
         function scalars_eq_decomposed using v(x: Text[0, 8; unicode-scalars]): Boolean pure {{ x = Text(\"e\\u0301\") }}\n\
         function binary_eq_composed using v(x: Text[0, 8; binary-utf8]): Boolean pure {{ x = Text(\"\\u00e9\") }}\n\
         function binary_eq_decomposed using v(x: Text[0, 8; binary-utf8]): Boolean pure {{ x = Text(\"e\\u0301\") }}"
    );
    let compiled = compile(&source);

    for (function, expected) in [
        ("nfc_composed", "é"),
        ("nfc_decomposed", "é"),
        ("scalars_composed", "é"),
        ("scalars_decomposed", "e\u{301}"),
        ("binary_composed", "é"),
        ("binary_decomposed", "e\u{301}"),
    ] {
        assert_eq!(
            evaluate_text(&compiled, function).retained(),
            expected,
            "{function}"
        );
    }

    let composed = "é";
    let decomposed = "e\u{301}";
    let empty = "";
    for (function, profile, matches_composed, matches_decomposed) in [
        ("nfc_eq_composed", TextProfile::Nfc, true, true),
        ("nfc_eq_decomposed", TextProfile::Nfc, true, true),
        (
            "scalars_eq_composed",
            TextProfile::UnicodeScalars,
            true,
            false,
        ),
        (
            "scalars_eq_decomposed",
            TextProfile::UnicodeScalars,
            false,
            true,
        ),
        ("binary_eq_composed", TextProfile::BinaryUtf8, true, false),
        ("binary_eq_decomposed", TextProfile::BinaryUtf8, false, true),
    ] {
        assert_eq!(
            evaluate_bool(&compiled, function, &[composed], profile),
            matches_composed,
            "{function} with composed input"
        );
        assert_eq!(
            evaluate_bool(&compiled, function, &[decomposed], profile),
            matches_decomposed,
            "{function} with decomposed input"
        );
        assert!(
            !evaluate_bool(&compiled, function, &[empty], profile),
            "{function} with empty input"
        );
    }
}
