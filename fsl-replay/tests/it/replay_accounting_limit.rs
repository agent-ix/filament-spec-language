// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay request admission and stage recompile-limit behavior.

use crate::input_replay_fixture::request_with_value;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::diagnostic::Code;
use fsl_replay::spine::SpineStage;
use fsl_replay::{ReplayLimits, ReplayRefusal, ReplayRequest, ReplayRequestWire, WitnessValue};
use ix_trace_rs::trace;

mod function_observation;

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(x: Int[0, 9]): Boolean pure { x < 5 and x >= 0 and x != 8 }\n";

const S3_LIMIT_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function small using v(x: Int[0, 9]): Boolean pure { x < 5 }\n\
    function flag using v(b: Boolean): Boolean pure { b }\n\
    function id using v(x: Int[0, 9]): Int[0, 9] pure { x }\n\
    function lt using v(a: Int[0, 9], b: Int[0, 9]): Boolean pure { a < b }\n\
    function maybe using v(t: Option<Boolean>): Boolean pure { true }\n\
    function f using v(x: Int[0, 9]): Integer pure { x + 1 }\n\
    function p using v(x: Int[0, 9]): Boolean pure { f(x) > 3 }\n";

const RATIONAL_LIMIT_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    dimension Length;\n\
    unit m : Length = rational(1, 1);\n\
    function p using v(x: Int[0, 9]): Boolean pure { x < 5 and 255 m <= 3 m }\n";

const DECIMAL_SCALE_LIMIT_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    dimension Length;\n\
    unit m : Length = rational(1, 1);\n\
    unit cm : Length = decimal(1, 2) * m;\n\
    function p using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";

const DECIMAL_LITERAL_LIMIT_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(x: Decimal[0, 1000; 0, 3; exact]): Boolean pure {\
        x = decimal(123, 3) and x = decimal(1000, 3) }\n";

fn request(source_text: &str, function: &str, argument: i64) -> ReplayRequestWire {
    request_with_value(
        source_text,
        function,
        WitnessValue::Integer(i128::from(argument)),
    )
}

fn execute_as_source(
    request: ReplayRequest,
    limits: ReplayLimits,
) -> Result<fsl_replay::ReplayResult, ReplayRefusal> {
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: u64::MAX,
        },
    );
    let result = fsl_replay::replay(fsl_replay::ReplayJob::new(
        Ok(request),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits,
        &mut owner,
    ));
    assert_eq!(
        owner.work_units(),
        0,
        "job mismatch must precede observation admission: {result:?}"
    );
    result
}

#[trace("FR-071-AC-7")]
#[test]
fn replay_rejects_an_admission_over_the_job_limit_without_an_s1_override() {
    let wire = request(SOURCE, "p", 3);
    assert!(wire.stage_limits.is_empty());
    let request =
        fsl_replay::decode_replay_request(wire, ReplayLimits::default()).expect("admitted");
    let other = request.clone();
    assert!(fsl_replay::replay(fsl_replay::ReplayJob::new(
        Ok(other),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        ReplayLimits::default(),
        &mut OutputAdmission::new(OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: u64::MAX
        }),
    ))
    .is_ok());
    let larger = ReplayLimits::default().with_input_bytes(u64::MAX);
    assert!(matches!(
        execute_as_source(request.clone(), larger),
        Err(ReplayRefusal::Request(
            fsl_replay::ReplayRequestRefusal::AdmissionMismatch
        ))
    ));
    let result = execute_as_source(request, ReplayLimits::default().with_input_bytes(1));
    assert!(
        matches!(
            result,
            Err(ReplayRefusal::Request(
                fsl_replay::ReplayRequestRefusal::BoundExceeded(_)
            ))
        ),
        "{result:?}"
    );
}

#[trace("FR-071-AC-5", "FR-850-AC-1")]
#[test]
fn replay_rejects_a_package_only_provision_on_the_source_route() {
    let mut wire = request(SOURCE, "p", 3);
    wire.byte_provision.clear();
    let limits = ReplayLimits::default();
    assert!(matches!(
        fsl_replay::decode_replay_request(wire.clone(), limits),
        Err(fsl_replay::ReplayRequestRefusal::IncompleteByteProvision { .. })
    ));
    let request =
        fsl_replay::decode_replay_request_package_route(wire, limits).expect("package admission");
    let result = execute_as_source(request, limits);
    assert!(
        matches!(
            result,
            Err(ReplayRefusal::Request(
                fsl_replay::ReplayRequestRefusal::AdmissionMismatch
            ))
        ),
        "{result:?}"
    );
}

/// TC-737's replay route maps each reached S1/S3 setting to its named
/// recompile limit. The `s1.diagnostics` row is intentionally exercised
/// separately below: raising it exposes the syntax error rather than
/// recompiling, so FR-263-AC-2 names `s1.diagnostics` as cutting the report.
#[trace("FR-263-AC-2", "FR-263-AC-4")]
#[test]
fn replay_recompile_applies_each_s1_s3_setting_and_omitted_defaults() {
    let make_request = |source: &str, function: &str| {
        if source == DECIMAL_LITERAL_LIMIT_SOURCE {
            request_with_value(
                source,
                function,
                WitnessValue::Decimal {
                    coefficient: filament_exact::Integer::from(123_i64),
                    scale: filament_exact::Integer::from(3_i64),
                },
            )
        } else {
            request(source, function, 3)
        }
    };
    let stage_cases = [
        (
            "s1.input_bytes",
            SOURCE,
            "p",
            1,
            512 * 1024,
            SpineStage::Source,
            161,
        ),
        ("s1.tokens", SOURCE, "p", 0, 100_000, SpineStage::Source, 1),
        ("s1.nodes", SOURCE, "p", 0, 50_000, SpineStage::Source, 1),
        (
            "s1.work_units",
            SOURCE,
            "p",
            0,
            1_000_000,
            SpineStage::Source,
            1,
        ),
        ("s3.nodes", SOURCE, "p", 0, 100_000, SpineStage::Check, 1),
        (
            "s3.input_bytes",
            SOURCE,
            "p",
            1,
            16_777_216,
            SpineStage::Check,
            385,
        ),
        (
            "s3.work_units",
            S3_LIMIT_SOURCE,
            "small",
            0,
            16_777_216,
            SpineStage::Check,
            15,
        ),
        (
            "s3.rational_bits",
            RATIONAL_LIMIT_SOURCE,
            "p",
            1,
            65_536,
            SpineStage::Check,
            8,
        ),
        (
            "s3.decimal_scale",
            DECIMAL_SCALE_LIMIT_SOURCE,
            "p",
            1,
            4_096,
            SpineStage::Assembly,
            2,
        ),
        (
            "s3.decimal_literal_scale",
            DECIMAL_LITERAL_LIMIT_SOURCE,
            "p",
            1,
            65_535,
            SpineStage::Check,
            3,
        ),
        (
            "s3.decimal_literal_scale_total",
            DECIMAL_LITERAL_LIMIT_SOURCE,
            "p",
            4,
            1_048_576,
            SpineStage::Check,
            6,
        ),
    ];

    for (setting, source, function, bound, raised, stage, actual) in stage_cases {
        let mut tight = make_request(source, function);
        tight.stage_limits.insert(setting.to_owned(), bound);
        let refused = crate::replay_with_model_input(tight, ReplayLimits::default())
            .expect_err("the request must refuse at its configured stage bound");
        let ReplayRefusal::Recompile { refusal, .. } = &refused else {
            panic!("{setting} must be a recompile refusal, got {refused:?}");
        };
        assert_eq!(refusal.stage(), stage, "{setting}");
        assert_eq!(refusal.code(), Code::StageLimitExceeded, "{setting}");
        let limit = refusal
            .limit()
            .unwrap_or_else(|| panic!("{setting} refusal carries a limit"));
        assert_eq!(limit.setting().name(), setting);
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(limit.actual(), actual, "{setting}");

        let mut fits = make_request(source, function);
        fits.stage_limits.insert(setting.to_owned(), raised);
        assert!(
            crate::replay_with_model_input(fits, ReplayLimits::default()).is_ok(),
            "raising {setting} to {raised} lets the same source recompile"
        );
    }

    let invalid = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function p using v(x: Int[0, 9]): Boolean pure { x < 5 } $\n";
    let mut diagnostic_limit = request(SOURCE, "p", 3);
    diagnostic_limit.byte_provision[0].2 = invalid.as_bytes().to_vec();
    diagnostic_limit
        .stage_limits
        .insert("s1.diagnostics".to_owned(), 0);
    let refused = crate::replay_with_model_input(diagnostic_limit.clone(), ReplayLimits::default())
        .expect_err("the diagnostic ceiling is reached");
    let ReplayRefusal::Recompile { refusal, .. } = &refused else {
        panic!("expected a parser refusal, got {refused:?}");
    };
    assert_eq!(refusal.stage(), SpineStage::Source);
    assert_eq!(refusal.code(), Code::InvalidSyntax);
    assert_eq!(refusal.cause(), Some("diagnostic-list-cut"));
    assert!(
        refusal.limit().is_none(),
        "the parser returns a syntax diagnostic without typed reached-limit data"
    );
    let diagnostic_message = refusal.to_string();
    assert!(
        diagnostic_message.contains("diagnostic list was cut after 0 syntax errors"),
        "{diagnostic_message}"
    );
    assert!(
        diagnostic_message.contains("raise s1.diagnostics"),
        "{diagnostic_message}"
    );

    diagnostic_limit
        .stage_limits
        .insert("s1.diagnostics".to_owned(), 100);
    let raised = crate::replay_with_model_input(diagnostic_limit, ReplayLimits::default())
        .expect_err("raising the diagnostic ceiling reveals the syntax error");
    let ReplayRefusal::Recompile { refusal, .. } = &raised else {
        panic!("expected the same source's syntax refusal, got {raised:?}");
    };
    assert_eq!(refusal.stage(), SpineStage::Source);
    assert_eq!(refusal.code(), Code::InvalidSyntax);
    assert_eq!(refusal.cause(), Some("invalid-token"));

    assert!(
        crate::replay_with_model_input(request(SOURCE, "p", 3), ReplayLimits::default()).is_ok(),
        "a request with no stage entries recompiles at the published defaults"
    );
}
